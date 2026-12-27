import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s35559 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 774708755769425936) (lf 57349) (lf 57349)) (node (lf 95119098552453) (lf 7084333437505344225310) (lf 95119098552453) (lf 95119098552453)) (node (lf 57729796874249) (lf 13288824902) (lf 57729796874249) (lf 57729796874249)) (node (lf 140753462198504) (lf 7969741114352389636108) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 9740205138888510980100) (lf 11274879011) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 130304812884133) (lf 810743595270570030) (lf 130304812884133) (lf 130304812884133)) (node (lf 8117540287063797563540) (lf 138001057775664) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1711438234930479164) (lf 7969885233938512265236) (lf 1711438234930479164) (lf 1711438234930479164))) (node (node (lf 783713206178758790) (lf 1008913531800387648) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 9002839869819446395028) (lf 1130534357481406472) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 15101304989) (lf 1153059506604736582) (lf 15101304989) (lf 15101304989)) (node (lf 3326245) (lf 135253084520516) (lf 3326245) (lf 3326245))) (node (node (lf 14429642887) (lf 7896161305839299887120) (lf 14429642887) (lf 14429642887)) (node (lf 12685058205) (lf 1130533258372415502) (lf 12685058205) (lf 12685058205)) (node (lf 7449944167) (lf 140746616209416) (lf 7449944167) (lf 7449944167)) (node (lf 3473749) (lf 1098987168514752560) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1597587) (lf 963849490866397200) (lf 1597587) (lf 1597587)) (node (lf 1035923583082487970) (lf 8265105202209998159902) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 7449665551) (lf 16509747227) (lf 7449665551) (lf 7449665551)) (node (lf 7852564533) (lf 8560262104693537964044) (lf 7852564533) (lf 7852564533))) (node (node (lf 9597722763) (lf 878297596391964716) (lf 9597722763) (lf 9597722763)) (node (lf 61026049810471) (lf 8265006135112823734324) (lf 61026049810471) (lf 61026049810471)) (node (lf 12618104419557713788950) (lf 135250333057072) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 2105537) (lf 972859988790083606) (lf 2105537) (lf 2105537))) (node (node (lf 10035389090457605750792) (lf 6641530507245635469328) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 4362543157) (lf 1130494775330652172) (lf 4362543157) (lf 4362543157)) (node (lf 141302345474257) (lf 1130531064315183192) (lf 141302345474257) (lf 141302345474257)) (node (lf 3244337) (lf 130856380121176) (lf 3244337) (lf 3244337))) (node (node (lf 118759605059732) (lf 92369446305820) (lf 118759605059732) (lf 118759605059732)) (node (lf 1153027620231151800) (lf 891797948303196180) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16577781959) (lf 7674737322161552801800) (lf 16577781959) (lf 16577781959)) (node (lf 3318163) (lf 8781623057767711047736) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13221568645) (lf 954848888547205148) (lf 13221568645) (lf 13221568645)) (node (lf 1044928033423917192) (lf 105564391145536) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 15101206673) (lf 1130522264732368932) (lf 15101206673) (lf 15101206673)) (node (lf 135805928259798) (lf 130851414065166) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 95118293049483) (lf 878307492130979886) (lf 95118293049483) (lf 95118293049483)) (node (lf 35737416605713) (lf 137997836312584) (lf 35737416605713) (lf 35737416605713)) (node (lf 53332287348809) (lf 891820483057057819) (lf 53332287348809) (lf 53332287348809)) (node (lf 3547567) (lf 129753378816036) (lf 3547567) (lf 3547567))) (node (node (lf 14161191059) (lf 783718703803252752) (lf 14161191059) (lf 14161191059)) (node (lf 1414163271698956314) (lf 1062934733606715404) (lf 1414163271698956314) (lf 1414163271698956314)) (node (lf 1876131) (lf 1099008061853302892) (lf 1876131) (lf 1876131)) (node (lf 3375425) (lf 8781478931584518651940) (lf 3375425) (lf 3375425))) (node (node (lf 10478020865789331144716) (lf 8264925057125391384604) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 97926681115941660810297348) (lf 747682760361295894) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1908905) (lf 9445777875628221857800) (lf 1908905) (lf 1908905)) (node (lf 3260777) (lf 9445795923012080205892) (lf 3260777) (lf 3260777)))) (node (node (node (lf 2617434119) (lf 107212987498526) (lf 2617434119) (lf 2617434119)) (node (lf 26941055131685) (lf 7084360466799689891884) (lf 26941055131685) (lf 26941055131685)) (node (lf 46734814781461) (lf 1130512369261789222) (lf 46734814781461) (lf 46734814781461)) (node (lf 16443449529) (lf 9445705821332718682126) (lf 16443449529) (lf 16443449529))) (node (node (lf 3154239499) (lf 963869282075697204) (lf 3154239499) (lf 3154239499)) (node (lf 31339638464533) (lf 85221278351368) (lf 31339638464533) (lf 31339638464533)) (node (lf 1827037) (lf 1153029267149291588) (lf 1827037) (lf 1827037)) (node (lf 3391773) (lf 16509747248) (lf 3391773) (lf 3391773))) (node (node (lf 14295408773) (lf 783705504831881232) (lf 14295408773) (lf 14295408773)) (node (lf 9224227824150015983770) (lf 1130493675953225742) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 7315693637) (lf 8559928836122088685576) (lf 7315693637) (lf 7315693637)) (node (lf 3342663) (lf 8781623047872106397734) (lf 3342663) (lf 3342663))) (node (node (lf 999903581552459918) (lf 774711505488019486) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 57729259987013) (lf 1130537656955863062) (lf 57729259987013) (lf 57729259987013)) (node (lf 909415) (lf 91268860657676) (lf 909415) (lf 909415)) (node (lf 3506557) (lf 9076770976141740277840) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 1106053) (lf 810737552788455440) (lf 1106053) (lf 1106053)) (node (lf 99517413499013) (lf 8264925058224903012382) (lf 99517413499013) (lf 99517413499013)) (node (lf 7315529797) (lf 14496235547) (lf 7315529797) (lf 7315529797)) (node (lf 140753327947984) (lf 7231952416195958210572) (lf 140753327947984) (lf 140753327947984))) (node (node (lf 9731907719) (lf 116559508168788) (lf 9731907719) (lf 9731907719)) (node (lf 1062952877763674276) (lf 864786790799114286) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 9003002018649834291348) (lf 138001997414448) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 8658018415) (lf 101165136543766) (lf 8658018415) (lf 8658018415))) (node (node (lf 44531361898509) (lf 117660831105096) (lf 44531361898509) (lf 44531361898509)) (node (lf 7986421811) (lf 1153059502443986952) (lf 7986421811) (lf 7986421811)) (node (lf 14967038111) (lf 1130531063778312272) (lf 14967038111) (lf 14967038111)) (node (lf 3309863) (lf 127556637229126) (lf 3309863) (lf 3309863))) (node (node (lf 10134659209) (lf 6346391615862070296604) (lf 10134659209) (lf 10134659209)) (node (lf 12819226783) (lf 1107970730014720014) (lf 12819226783) (lf 12819226783)) (node (lf 7986864231) (lf 882780298319101960) (lf 7986864231) (lf 7986864231)) (node (lf 3424599) (lf 1044953867785797680) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1409359877) (lf 878288799225069596) (lf 1409359877) (lf 1409359877)) (node (lf 101716168335525) (lf 94569274867756) (lf 101716168335525) (lf 101716168335525)) (node (lf 183625824387086) (lf 17181925504) (lf 183625824387086) (lf 183625824387086)) (node (lf 16443662517) (lf 82472901722126) (lf 16443662517) (lf 16443662517))) (node (node (lf 7453250302387237781643) (lf 864785690750451747) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11142328842871013457934) (lf 7896161325630509187124) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 135804250415303) (lf 891813891691561016) (lf 135804250415303) (lf 135804250415303)) (node (lf 3187075) (lf 7969885235038023893014) (lf 3187075) (lf 3187075))) (node (node (lf 114908697059465) (lf 7895909104260166680592) (lf 114908697059465) (lf 114908697059465)) (node (lf 12416622761) (lf 1130504670935449612) (lf 12416622761) (lf 12416622761)) (node (lf 1153045214564942040) (lf 1130538760896692312) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3424565) (lf 130857453863016) (lf 3424565) (lf 3424565))) (node (node (lf 1269787) (lf 6420241642551826022428) (lf 1269787) (lf 1269787)) (node (lf 1597507) (lf 1130522263658627092) (lf 1597507) (lf 1597507)) (node (lf 1621353597059760200) (lf 9002902895471056437256) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3490145) (lf 8560181070686570725444) (lf 3490145) (lf 3490145)))) (node (node (node (lf 11074183301) (lf 1008892084880957468) (lf 11074183301) (lf 11074183301)) (node (lf 1400875) (lf 116559507521608) (lf 1400875) (lf 1400875)) (node (lf 5704933395) (lf 1130533259848810532) (lf 5704933395) (lf 5704933395)) (node (lf 16577896633) (lf 972855590743572494) (lf 16577896633) (lf 16577896633))) (node (node (lf 95118293049477) (lf 954858784151855150) (lf 95118293049477) (lf 95118293049477)) (node (lf 1466419) (lf 698134917183275016) (lf 1466419) (lf 1466419)) (node (lf 1549291054346960968) (lf 1130517868833275972) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 3293449) (lf 107763280150566) (lf 3293449) (lf 3293449))) (node (node (lf 29139004465157) (lf 954855489643642896) (lf 29139004465157) (lf 29139004465157)) (node (lf 1548443) (lf 1098963530625744908) (lf 1548443) (lf 1548443)) (node (lf 1892515) (lf 1130538762373087342) (lf 1892515) (lf 1892515)) (node (lf 3506497) (lf 9076689887159191650340) (lf 3506497) (lf 3506497))) (node (node (lf 990878240020267148) (lf 7896017197248293535772) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1026937276495052932) (lf 1130511268676403222) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16040943819) (lf 6051171644292049518604) (lf 16040943819) (lf 16040943819)) (node (lf 3285391) (lf 9445669823322025230406) (lf 3285391) (lf 3285391)))) (node (node (node (lf 10134560903) (lf 963877533244899358) (lf 10134560903) (lf 10134560903)) (node (lf 33538393350181) (lf 8264952087519248678956) (lf 33538393350181) (lf 33538393350181)) (node (lf 64327403610133) (lf 1130522264866586662) (lf 64327403610133) (lf 64327403610133)) (node (lf 15638143161) (lf 118757188632596) (lf 15638143161) (lf 15638143161))) (node (node (lf 87420906365067) (lf 1008905279020490804) (lf 87420906365067) (lf 87420906365067)) (node (lf 93089501971846011145191444) (lf 1130511267736879112) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1810587) (lf 972886381565771846) (lf 1810587) (lf 1810587)) (node (lf 3522845) (lf 114361557975096) (lf 3522845) (lf 3522845))) (node (node (lf 117110136348821) (lf 7084360451406527102992) (lf 117110136348821) (lf 117110136348821)) (node (lf 4362575901) (lf 1130504671069667342) (lf 4362575901) (lf 4362575901)) (node (lf 6778560549) (lf 7305586267904576503816) (lf 6778560549) (lf 6778560549)) (node (lf 3457357) (lf 972878680487821360) (lf 3457357) (lf 3457357))) (node (node (lf 352291) (lf 92369580523550) (lf 352291) (lf 352291)) (node (lf 44535120453641) (lf 16845668388) (lf 44535120453641) (lf 44535120453641)) (node (lf 131407344877742) (lf 108861046964236) (lf 131407344877742) (lf 131407344877742)) (node (lf 3408255) (lf 9076843038133824847960) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 1597573) (lf 878307490117713936) (lf 1597573) (lf 1597573)) (node (lf 8412526037914533249156) (lf 8264952079822667284510) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 182526178623556) (lf 16846225512) (lf 182526178623556) (lf 182526178623556)) (node (lf 16443662515) (lf 7969876222341210996748) (lf 16443662515) (lf 16443662515))) (node (node (lf 92918464454789) (lf 117659019165763) (lf 92918464454789) (lf 92918464454789)) (node (lf 1062952877763625100) (lf 963865983540854830) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 48934106488855) (lf 127553751547952) (lf 48934106488855) (lf 48934106488855)) (node (lf 25636634734) (lf 127553416003606) (lf 25636634734) (lf 25636634734))) (node (node (lf 26939175837705) (lf 1008922871206674499) (lf 26939175837705) (lf 26939175837705)) (node (lf 3422871575) (lf 1130484879725854732) (lf 3422871575) (lf 3422871575)) (node (lf 193522637217880) (lf 1130534362313244752) (lf 193522637217880) (lf 193522637217880)) (node (lf 3375405) (lf 135253218738246) (lf 3375405) (lf 3375405))) (node (node (lf 14563860617) (lf 711654507863588892) (lf 14563860617) (lf 14563860617)) (node (lf 70922862534705) (lf 16845537300) (lf 70922862534705) (lf 70922862534705)) (node (lf 6912794663) (lf 1152996279987863560) (lf 6912794663) (lf 6912794663)) (node (lf 3211609) (lf 1108004263508508720) (lf 3211609) (lf 3211609)))) (node (node (node (lf 2483134469) (lf 783715955829489692) (lf 2483134469) (lf 2483134469)) (node (lf 128105521160359) (lf 864786797241565230) (lf 128105521160359) (lf 128105521160359)) (node (lf 663569) (lf 137999715532836) (lf 663569) (lf 663569)) (node (lf 1103514964915290292) (lf 90169483231246) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 24740957921293) (lf 94562832375852) (lf 24740957921293) (lf 24740957921293)) (node (lf 1071961176664260774) (lf 963875879145504832) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 8191327264458147414166) (lf 972878684984377400) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3285391) (lf 9445705825730765193238) (lf 3285391) (lf 3285391))) (node (node (lf 114358941237388) (lf 6420178585559972954128) (lf 114358941237388) (lf 114358941237388)) (node (lf 12953526441) (lf 1130512367516958732) (lf 12953526441) (lf 12953526441)) (node (lf 843877) (lf 1130534363923857512) (lf 843877) (lf 843877)) (node (lf 3522871) (lf 135255768875116) (lf 3522871) (lf 3522871))) (node (node (lf 1286299) (lf 7822194192156302082076) (lf 1286299) (lf 1286299)) (node (lf 1614019) (lf 1130533258775068692) (lf 1614019) (lf 1614019)) (node (lf 197919140266056) (lf 8560226073697495678984) (lf 197919140266056) (lf 197919140266056)) (node (lf 3195235) (lf 9445669822222513602628) (lf 3195235) (lf 3195235)))) (node (node (node (lf 1105927) (lf 774708756708950046) (lf 1105927) (lf 1105927)) (node (lf 90068884478223274941366282) (lf 1008922876038611028) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14430150867) (lf 1130538757407031332) (lf 14430150867) (lf 14430150867)) (node (lf 16577798361) (lf 8560172033800502018062) (lf 16577798361) (lf 16577798361))) (node (node (lf 774704907479523466) (lf 1008901980485607470) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 16308936883) (lf 698140414741495816) (lf 16308936883) (lf 16308936883)) (node (lf 15101272279) (lf 1130531062973005892) (lf 15101272279) (lf 15101272279)) (node (lf 3162383) (lf 140748629475366) (lf 3162383) (lf 3162383))) (node (node (lf 12147925139) (lf 6641602564839673528336) (lf 12147925139) (lf 12147925139)) (node (lf 1564827) (lf 1153006726154289164) (lf 1564827) (lf 1564827)) (node (lf 1990819) (lf 76974940848136) (lf 1990819) (lf 1990819)) (node (lf 3195205) (lf 9445705833427346587684) (lf 3195205) (lf 3195205))) (node (node (lf 1288046537603203086) (lf 7896071240443822080028) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 127008023044231) (lf 1130517865746268182) (lf 127008023044231) (lf 127008023044231)) (node (lf 7315742765) (lf 8559928838321111941132) (lf 7315742765) (lf 7315742765)) (node (lf 3449251) (lf 9445705852119044259910) (lf 3449251) (lf 3449251)))) (node (node (node (lf 11208351879) (lf 94569275613228) (lf 11208351879) (lf 11208351879)) (node (lf 59926403915789) (lf 8265006130714777223212) (lf 59926403915789) (lf 59926403915789)) (node (lf 12544308436063486623764) (lf 1130533259983028262) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 1108019664322756792) (lf 140747421515796) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 96217938927759) (lf 107215269199936) (lf 96217938927759) (lf 96217938927759)) (node (lf 99517816152213) (lf 1130517864806744072) (lf 99517816152213) (lf 99517816152213)) (node (lf 1826971) (lf 1062958374113345606) (lf 1826971) (lf 1826971)) (node (lf 3473695) (lf 140749837434936) (lf 3473695) (lf 3473695))) (node (node (lf 2080563219) (lf 8264952072126085890064) (lf 2080563219) (lf 2080563219)) (node (lf 499765) (lf 1130512367651176462) (lf 499765) (lf 499765)) (node (lf 16443613413) (lf 101164197019656) (lf 16443613413) (lf 16443613413)) (node (lf 3408207) (lf 972885277557686320) (lf 3408207) (lf 3408207))) (node (node (lf 1400995) (lf 6420241643651337650206) (lf 1400995) (lf 1400995)) (node (lf 48933703852101) (lf 1269808) (lf 48933703852101) (lf 48933703852101)) (node (lf 17248936169) (lf 129751768203276) (lf 17248936169) (lf 17248936169)) (node (lf 3539327) (lf 9445831962804215513176) (lf 3539327) (lf 3539327))))) (node (node (node (node (lf 1597575) (lf 954852740864573456) (lf 1597575) (lf 1597575)) (node (lf 96218610196615) (lf 8265006123018195828766) (lf 96218610196615) (lf 96218610196615)) (node (lf 182526178525196) (lf 15973179502) (lf 182526178525196) (lf 182526178525196)) (node (lf 9224480056519836713138) (lf 7969885229540465754124) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1138699) (lf 123158389915744) (lf 1138699) (lf 1138699)) (node (lf 26941189316623) (lf 8265105211006091182126) (lf 26941189316623) (lf 26941189316623)) (node (lf 65426781003799) (lf 130852286480432) (lf 65426781003799) (lf 65426781003799)) (node (lf 1056833) (lf 7305649325995941199894) (lf 1056833) (lf 1056833))) (node (node (lf 10035244958226898321416) (lf 1008923977362178134) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 1396180759429398566) (lf 16845471756) (lf 1396180759429398566) (lf 1396180759429398566)) (node (lf 141302345490649) (lf 1130538760359821392) (lf 141302345490649) (lf 141302345490649)) (node (lf 3522861) (lf 130855843250256) (lf 3522861) (lf 3522861))) (node (node (lf 14564139157) (lf 774711505353801756) (lf 14564139157) (lf 14564139157)) (node (lf 1441222253865304112) (lf 137998641790996) (lf 1441222253865304112) (lf 1441222253865304112)) (node (lf 15638257831) (lf 8560172030501967134728) (lf 15638257831) (lf 15638257831)) (node (lf 3440987) (lf 7674728341350577111096) (lf 3440987) (lf 3440987)))) (node (node (node (lf 4630814725) (lf 864776894858919964) (lf 4630814725) (lf 4630814725)) (node (lf 128104447385737) (lf 1008901985317683246) (lf 128104447385737) (lf 128104447385737)) (node (lf 6510223433) (lf 1130511269615927332) (lf 6510223433) (lf 6510223433)) (node (lf 974951) (lf 108861181181966) (lf 974951) (lf 974951))) (node (node (lf 3020136461) (lf 1008900880973979692) (lf 3020136461) (lf 3020136461)) (node (lf 8781505959233624260750) (lf 8265105220901695832128) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 9076798001593970114710) (lf 1130534360702631992) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3416479) (lf 108862657576996) (lf 3416479) (lf 3416479))) (node (node (lf 1543675923) (lf 7822131135164449013776) (lf 1543675923) (lf 1543675923)) (node (lf 499755) (lf 1130522263121756172) (lf 499755) (lf 499755)) (node (lf 1892581) (lf 1130538761970434152) (lf 1892581) (lf 1892581)) (node (lf 3473723) (lf 140753863966836) (lf 3473723) (lf 3473723))) (node (node (lf 1286173) (lf 7084333436405832597532) (lf 1286173) (lf 1286173)) (node (lf 1613893) (lf 10066550806) (lf 1613893) (lf 1613893)) (node (lf 15638257833) (lf 9076770936559321677832) (lf 15638257833) (lf 15638257833)) (node (lf 3342691) (lf 9002983993249698086980) (lf 3342691) (lf 3342691)))) (node (node (node (lf 4764803079) (lf 864780749256523806) (lf 4764803079) (lf 4764803079)) (node (lf 11745452171) (lf 783720897994670124) (lf 11745452171) (lf 11745452171)) (node (lf 1744981) (lf 1130504672680280102) (lf 1744981) (lf 1744981)) (node (lf 17248985305) (lf 9076689875064563744782) (lf 17248985305) (lf 17248985305))) (node (node (lf 25840603766799) (lf 98960878764067) (lf 25840603766799) (lf 25840603766799)) (node (lf 31339638579221) (lf 738675560167014408) (lf 31339638579221) (lf 31339638579221)) (node (lf 15101272277) (lf 1130534361507938372) (lf 15101272277) (lf 15101272277)) (node (lf 3522835) (lf 13959299120) (lf 3522835) (lf 3522835))) (node (node (lf 10537312389) (lf 7895981161854204739600) (lf 10537312389) (lf 10537312389)) (node (lf 2056371) (lf 1130485979371716622) (lf 2056371) (lf 2056371)) (node (lf 7852597349) (lf 78074452492296) (lf 7852597349) (lf 7852597349)) (node (lf 3162439) (lf 9445615762534310641702) (lf 3162439) (lf 3162439))) (node (node (lf 122606218043535) (lf 1008892084880998428) (lf 122606218043535) (lf 122606218043535)) (node (lf 1035945575395639430) (lf 1130531059885998102) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15906676909) (lf 82472767504396) (lf 15906676909) (lf 15906676909)) (node (lf 3391869) (lf 8560262142076933308496) (lf 3391869) (lf 3391869)))) (node (node (node (lf 13356032135) (lf 107214062026798) (lf 13356032135) (lf 13356032135)) (node (lf 90673421238057828838834188) (lf 7896161321232462676012) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 119311307415701) (lf 1107976778201088038) (lf 119311307415701) (lf 119311307415701)) (node (lf 2056427) (lf 7231952420594004721684) (lf 2056427) (lf 2056427))) (node (node (lf 711647915559436422) (lf 963877535526600768) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 134702322458773) (lf 1130531058946473992) (lf 134702322458773) (lf 134702322458773)) (node (lf 2056395) (lf 1098987171132375110) (lf 2056395) (lf 2056395)) (node (lf 3195173) (lf 127556503011396) (lf 3195173) (lf 3195173))) (node (node (lf 10671546515) (lf 8265006115321614434320) (lf 10671546515) (lf 10671546515)) (node (lf 12953559221) (lf 1130522263255973902) (lf 12953559221) (lf 12953559221)) (node (lf 16443547813) (lf 118756383326216) (lf 16443547813) (lf 16443547813)) (node (lf 3342675) (lf 1153029265336860720) (lf 3342675) (lf 3342675))) (node (node (lf 10773348927599370608674) (lf 7822194193255813709854) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 48933166948361) (lf 13153894427) (lf 48933166948361) (lf 48933166948361)) (node (lf 15906709713) (lf 7674584201973245181964) (lf 15906709713) (lf 15906709713)) (lf 734173610343907344))))) (node (node (node (node (node (lf 155655) (lf 774698305241579536) (lf 155655) (lf 155655)) (node (lf 125905692598437) (lf 783713201413275678) (lf 125905692598437) (lf 125905692598437)) (node (lf 57730333745161) (lf 16845946950) (lf 57730333745161) (lf 57730333745161)) (node (lf 130857723298000) (lf 8707610877302113878028) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 1188989884648439812) (lf 11275624520) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 130303739076749) (lf 7822230230848925761582) (lf 130303739076749) (lf 130303739076749)) (node (lf 9003002018649834406036) (lf 107762541953072) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 208915800162364) (lf 8560181044298291658772) (lf 208915800162364) (lf 208915800162364))) (node (node (lf 1187857) (lf 116553870278723) (lf 1187857) (lf 1187857)) (node (lf 9002857884217955877012) (lf 1130537656016338952) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14832803997) (lf 972891879123910736) (lf 14832803997) (lf 14832803997)) (node (lf 3162407) (lf 140750642741316) (lf 3162407) (lf 3162407))) (node (node (lf 118208171532435) (lf 8265096187314162008080) (lf 118208171532435) (lf 118208171532435)) (node (lf 12684992669) (lf 1071941932995690510) (lf 12684992669) (lf 12684992669)) (node (lf 7986815079) (lf 7305649318299359805448) (lf 7986815079) (lf 7986815079)) (node (lf 3539285) (lf 1107994367903711280) (lf 3539285) (lf 3539285)))) (node (node (node (lf 7158066364012550996100) (lf 1008885487811190800) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8486285992611741450374) (lf 783720904437121068) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 183625824469062) (lf 16510050422) (lf 183625824469062) (lf 183625824469062)) (node (lf 7852433461) (lf 8707836057283482812428) (lf 7852433461) (lf 7852433461))) (node (node (lf 13624254603) (lf 810742501865848876) (lf 13624254603) (lf 13624254603)) (node (lf 61026049777679) (lf 954862082686779444) (lf 61026049777679) (lf 61026049777679)) (node (lf 12618104419007622332438) (lf 138005219033136) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 17248821441) (lf 1107967979624464406) (lf 17248821441) (lf 17248821441))) (node (node (lf 10035389090457605734408) (lf 7084252365015470014480) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 171528109367348) (lf 85221546786828) (lf 171528109367348) (lf 171528109367348)) (node (lf 141302345441489) (lf 1130533263338471512) (lf 141302345441489) (lf 141302345441489)) (node (lf 3309873) (lf 135254426697816) (lf 3309873) (lf 3309873))) (node (node (lf 972878684649324680) (lf 954855490448949276) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 140750441922748) (lf 1130512368053829652) (lf 140750441922748) (lf 140750441922748)) (node (lf 16577781927) (lf 7969885227341442498568) (lf 16577781927) (lf 16577781927)) (node (lf 3375457) (lf 8781695115361749106744) (lf 3375457) (lf 3375457)))) (node (node (node (lf 10000375941) (lf 963856087936163868) (lf 10000375941) (lf 10000375941)) (node (lf 8560118005452542083208) (lf 954868685393788992) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 15034097808) (lf 1044925283906158628) (lf 15034097808) (lf 15034097808)) (node (lf 17249001717) (lf 135249460641806) (lf 17249001717) (lf 17249001717))) (node (node (lf 86321394720901) (lf 95668450951214) (lf 86321394720901) (lf 86321394720901)) (node (lf 1369129474381430828) (lf 137999715434523) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 53332287332425) (lf 891820488761327684) (lf 53332287332425) (lf 53332287332425)) (node (lf 3178761) (lf 135250937036836) (lf 3178761) (lf 3178761))) (node (node (lf 7748434236364146507923) (lf 810740301567524880) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1564861) (lf 1130533258238197772) (lf 1564861) (lf 1564861)) (node (lf 1925351) (lf 1130537662727225452) (lf 1925351) (lf 1925351)) (node (lf 3408193) (lf 9445615761434799013924) (lf 3408193) (lf 3408193))) (node (node (lf 103914386137229) (lf 7084360458003596869660) (lf 103914386137229) (lf 103914386137229)) (node (lf 125358554259650) (lf 85222217875478) (lf 125358554259650) (lf 125358554259650)) (node (lf 7449976939) (lf 9445795890026731372552) (lf 7449976939) (lf 7449976939)) (node (lf 3309929) (lf 7969930297422576746566) (lf 3309929) (lf 3309929)))) (node (node (node (lf 4764917767) (lf 954849988058832926) (lf 4764917767) (lf 4764917767)) (node (lf 26941055131661) (lf 810742495758942252) (lf 26941055131661) (lf 26941055131661)) (node (lf 64327135158293) (lf 936839992360697894) (lf 64327135158293) (lf 64327135158293)) (node (lf 17248887001) (lf 9445777878926756741134) (lf 17248887001) (lf 17248887001))) (node (node (lf 2080497671) (lf 963877534721294388) (lf 2080497671) (lf 2080497671)) (node (lf 64325255864357) (lf 137997836484616) (lf 64325255864357) (lf 64325255864357)) (node (lf 1810643) (lf 1153059506470518852) (lf 1810643) (lf 1810643)) (node (lf 3440925) (lf 17180917808) (lf 3440925) (lf 3440925))) (node (node (lf 14295670933) (lf 7822203192758487072784) (lf 14295670933) (lf 14295670933)) (node (lf 1548349) (lf 747682759824424974) (lf 1548349) (lf 1548349)) (node (lf 7315693605) (lf 7305577260705321746440) (lf 7315693605) (lf 7315693605)) (node (lf 3375437) (lf 9445705834526858215462) (lf 3375437) (lf 3375437))) (node (node (lf 8191210140077751713934) (lf 783718704742776862) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 40136939708425) (lf 1130538756467507222) (lf 40136939708425) (lf 40136939708425)) (node (lf 909359) (lf 9395634188) (lf 909359) (lf 909359)) (node (lf 3539325) (lf 9445705857616602398800) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 1138821) (lf 810727102260609040) (lf 1138821) (lf 1138821)) (node (lf 125906229502117) (lf 7084360459103108497438) (lf 125906229502117) (lf 125906229502117)) (node (lf 5436383245) (lf 14496784472) (lf 5436383245) (lf 5436383245)) (node (lf 7986913395) (lf 7305739392490930634764) (lf 7986913395) (lf 7986913395))) (node (node (lf 92918464454791) (lf 116561320149076) (lf 92918464454791) (lf 92918464454791)) (node (lf 1062944631225090188) (lf 7822284274044454305838) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1761367) (lf 114359611818032) (lf 1761367) (lf 1761367)) (node (lf 210015311806574) (lf 107762206408726) (lf 210015311806574) (lf 210015311806574))) (node (node (lf 26939175854089) (lf 123158389325896) (lf 26939175854089) (lf 26939175854089)) (node (lf 3825524759) (lf 698136016963354636) (lf 3825524759) (lf 3825524759)) (node (lf 1843297) (lf 1062963871671484496) (lf 1843297) (lf 1843297)) (node (lf 3326247) (lf 129755660517446) (lf 3326247) (lf 3326247))) (node (node (lf 12416376981) (lf 6420178592157042720796) (lf 12416376981) (lf 12416376981)) (node (lf 105565935485086) (lf 1130538755930636302) (lf 105565935485086) (lf 105565935485086)) (node (lf 7449927751) (lf 891787497708060680) (lf 7449927751) (lf 7449927751)) (node (lf 3473751) (lf 1062968266563715120) (lf 3473751) (lf 3473751)))) (node (node (node (lf 2483101701) (lf 92369916755996) (lf 2483101701) (lf 2483101701)) (node (lf 92919941079177) (lf 963864889532268588) (lf 92919941079177) (lf 92919941079177)) (node (lf 1712209) (lf 747687708499165220) (lf 1712209) (lf 1712209)) (node (lf 16443547861) (lf 7305586271203111387150) (lf 16443547861) (lf 16443547861))) (node (node (lf 1155085) (lf 864785690951942188) (lf 1155085) (lf 1155085)) (node (lf 131404458746023) (lf 8265096207105371308084) (lf 131404458746023) (lf 131404458746023)) (node (lf 119311441649815) (lf 1130512370469748792) (lf 119311441649815) (lf 119311441649815)) (node (lf 3195139) (lf 8560181045397803286550) (lf 3195139) (lf 3195139))) (node (node (lf 114908697043081) (lf 8264843985735028801552) (lf 114908697043081) (lf 114908697043081)) (node (lf 12416622761) (lf 882790748511567884) (lf 12416622761) (lf 12416622761)) (node (lf 1153045214564942032) (lf 1062977065811017832) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3522869) (lf 134155988795496) (lf 3522869) (lf 3522869))) (node (node (lf 237595) (lf 6641602571436743295004) (lf 237595) (lf 237595)) (node (lf 565315) (lf 1044920335634071572) (lf 565315) (lf 565315)) (node (lf 197919140266084) (lf 9076689871766028861448) (lf 197919140266084) (lf 197919140266084)) (node (lf 3514795) (lf 9445624786226239815748) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13221666949) (lf 1008913529384468508) (lf 13221666949) (lf 13221666949)) (node (lf 3154485291) (lf 117659019165768) (lf 3154485291) (lf 3154485291)) (node (lf 7718232147) (lf 1071946881670430756) (lf 7718232147) (lf 7718232147)) (node (lf 17249001705) (lf 1152999578522746894) (lf 17249001705) (lf 17249001705))) (node (node (lf 6346382602072256233604) (lf 963865983540813870) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 434227) (lf 1130480481410842632) (lf 434227) (lf 434227)) (node (lf 123709622509781) (lf 972885282054144068) (lf 123709622509781) (lf 123709622509781)) (node (lf 3326217) (lf 108862791794726) (lf 3326217) (lf 3326217))) (node (node (lf 46732801187861) (lf 963862688898400272) (lf 46732801187861) (lf 46732801187861)) (node (lf 2056381) (lf 1130537656284774412) (lf 2056381) (lf 2056381)) (node (lf 1990891) (lf 1153059509289091182) (lf 1990891) (lf 1990891)) (node (lf 3522881) (lf 9445624768634053771300) (lf 3522881) (lf 3522881))) (node (node (lf 990895282651873428) (lf 8264952078723155656732) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1630279) (lf 891797948437413910) (lf 1630279) (lf 1630279)) (node (lf 9224444023324234301610) (lf 7231763265011608305676) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3482023) (lf 8560262136579375169606) (lf 3482023) (lf 3482023)))) (node (node (node (lf 11208302727) (lf 1008893184392323102) (lf 11208302727) (lf 11208302727)) (node (lf 26941055082509) (lf 864785691287486508) (lf 26941055082509) (lf 26941055082509)) (node (lf 64327135043605) (lf 1044926383417786406) (lf 64327135043605) (lf 64327135043605)) (node (lf 1153056760913527000) (lf 127553281785876) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 96216999387275) (lf 1008913530995081268) (lf 96216999387275) (lf 96216999387275)) (node (lf 93091568025198314593337380) (lf 891797947497889800) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1827027) (lf 1130522267014070342) (lf 1827027) (lf 1827027)) (node (lf 3359007) (lf 118759604551736) (lf 3359007) (lf 3359007))) (node (node (lf 117110136283269) (lf 810727102596153360) (lf 117110136283269) (lf 117110136283269)) (node (lf 532541) (lf 882790748645785614) (lf 532541) (lf 532541)) (node (lf 15906709733) (lf 7969669054559328321544) (lf 15906709733) (lf 15906709733)) (node (lf 3490125) (lf 1071957873766367280) (lf 3490125) (lf 3490125))) (node (node (lf 417827) (lf 954855490583167006) (lf 417827) (lf 417827)) (node (lf 57730333745223) (lf 11141341222) (lf 57730333745223) (lf 57730333745223)) (node (lf 16040960233) (lf 114358605185036) (lf 16040960233) (lf 16040960233)) (node (lf 3441023) (lf 9445777919608686968920) (lf 3441023) (lf 3441023))))) (node (node (node (node (lf 1138823) (lf 89619861930000) (lf 1138823) (lf 1138823)) (node (lf 8412526040113556504708) (lf 864777994706092062) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 182524299477004) (lf 15838576667) (lf 182524299477004) (lf 182524299477004)) (node (lf 16577880275) (lf 8560172032700990390284) (lf 16577880275) (lf 16577880275))) (node (node (lf 11342520453) (lf 117660831776854) (lf 11342520453) (lf 11342520453)) (node (lf 1433647) (lf 1008901980485648430) (lf 1433647) (lf 1433647)) (node (lf 65426915254295) (lf 138004279394352) (lf 65426915254295) (lf 65426915254295)) (node (lf 25636552814) (lf 134150485868566) (lf 25636552814) (lf 25636552814))) (node (node (lf 44531361882121) (lf 1008922877850550356) (lf 44531361882121) (lf 44531361882121)) (node (lf 7986372631) (lf 698140415009931276) (lf 7986372631) (lf 7986372631)) (node (lf 193522637217872) (lf 1098992668690514000) (lf 193522637217872) (lf 193522637217872)) (node (lf 3391789) (lf 140750776959046) (lf 3391789) (lf 3391789))) (node (node (lf 14564139159) (lf 7822131141761518780444) (lf 14564139159) (lf 14564139159)) (node (lf 1441187618913452080) (lf 738675560972320788) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 16040927463) (lf 7305793433487435923464) (lf 16040927463) (lf 16040927463)) (node (lf 3277145) (lf 1153040260453302320) (lf 3277145) (lf 3277145)))) (node (node (node (lf 4630618117) (lf 783712101566103580) (lf 4630618117) (lf 4630618117)) (node (lf 128104447402121) (lf 95668786495534) (lf 128104447402121) (lf 128104447402121)) (node (lf 6510223433) (lf 828752501791981604) (lf 6510223433) (lf 6510223433)) (node (lf 2023543) (lf 9529851918) (lf 2023543) (lf 2023543))) (node (node (lf 1946296333) (lf 107213927022636) (lf 1946296333) (lf 1946296333)) (node (lf 1071952929991475342) (lf 1008911876090298432) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 9076798002144061571222) (lf 1130522266074546232) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3293443) (lf 9076843001849941131286) (lf 3293443) (lf 3293443))) (node (node (lf 114358941237384) (lf 6641539514444890226704) (lf 114358941237384) (lf 114358941237384)) (node (lf 1581241) (lf 936833944040112140) (lf 1581241) (lf 1581241)) (node (lf 942183) (lf 1099005862830047336) (lf 942183) (lf 942183)) (node (lf 3277113) (lf 140753327095916) (lf 3277113) (lf 3277113))) (node (node (lf 1302683) (lf 7895981168451274506268) (lf 1302683) (lf 1302683)) (node (lf 1630403) (lf 1130534358286712852) (lf 1630403) (lf 1630403)) (node (lf 197919140249672) (lf 9445669789237164769288) (lf 197919140249672) (lf 197919140249672)) (node (lf 3228003) (lf 8560262135479863541828) (lf 3228003) (lf 3228003)))) (node (node (node (lf 1006706695) (lf 774706001822973982) (lf 1006706695) (lf 1006706695)) (node (lf 11745468587) (lf 1008923975550238806) (lf 11745468587) (lf 11745468587)) (node (lf 14295916691) (lf 1153011674963247140) (lf 14295916691) (lf 14295916691)) (node (lf 16577798329) (lf 9445615749340171108366) (lf 16577798329) (lf 16577798329))) (node (node (lf 774704907278172292) (lf 1008913530592428078) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 16308920467) (lf 1130485978969063432) (lf 16308920467) (lf 16308920467)) (node (lf 15101272279) (lf 1062957274601717828) (lf 15101272279) (lf 15101272279)) (node (lf 3408145) (lf 12348489776) (lf 3408145) (lf 3408145))) (node (node (lf 14295408787) (lf 7084324422609508073488) (lf 14295408787) (lf 14295408787)) (node (lf 2056383) (lf 1153059502712422412) (lf 2056383) (lf 2056383)) (node (lf 8929278100447367282850) (lf 7231754255613330292744) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3260741) (lf 828753594659766310) (lf 3260741) (lf 3260741))) (node (node (lf 157232243359766) (lf 8265006121918684200988) (lf 157232243359766) (lf 157232243359766)) (node (lf 126458200121538) (lf 972862741730230294) (lf 126458200121538) (lf 126458200121538)) (node (lf 893029) (lf 8707502790911056789516) (lf 893029) (lf 893029)) (node (lf 3187075) (lf 9003056051943247773766) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13355835527) (lf 107213927809068) (lf 13355835527) (lf 13355835527)) (node (lf 90671650296583557193433100) (lf 954857684640268332) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 12544308434414017740820) (lf 1071947981182058534) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1153056760108089528) (lf 7231862348601457147924) (lf 1153056760108089528) (lf 1153056760108089528))) (node (node (lf 96217938911371) (lf 954868679756505152) (lf 96217938911371) (lf 96217938911371)) (node (lf 101716973625493) (lf 972862740790706184) (lf 101716973625493) (lf 101716973625493)) (node (lf 1728715) (lf 1130533262130511942) (lf 1728715) (lf 1728715)) (node (lf 3490079) (lf 108864805060676) (lf 3490079) (lf 3490079))) (node (node (lf 47830836371475) (lf 864770298124697616) (lf 47830836371475) (lf 47830836371475)) (node (lf 4094009373) (lf 936833944174329870) (lf 4094009373) (lf 4094009373)) (node (lf 15906676933) (lf 107761266884616) (lf 15906676933) (lf 15906676933)) (node (lf 3457359) (lf 1044942872669356080) (lf 3457359) (lf 3457359))) (node (node (lf 1466531) (lf 6641602572536254922782) (lf 1466531) (lf 1466531)) (node (lf 57729796874309) (lf 2056240) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040927441) (lf 135249326424076) (lf 16040927441) (lf 16040927441)) (node (lf 13087604771) (lf 9445831973799331790956) (lf 13087604771) (lf 13087604771))))) (node (node (node (node (lf 1204363) (lf 954842291477438480) (lf 1204363) (lf 1204363)) (node (lf 127005338443943) (lf 954849988058873886) (lf 127005338443943) (lf 127005338443943)) (node (lf 7449747527) (lf 16846274670) (lf 7449747527) (lf 7449747527)) (node (lf 2007157) (lf 8560181039900245147660) (lf 2007157) (lf 2007157))) (node (node (lf 1006739467) (lf 783720896249823267) (lf 1006739467) (lf 1006739467)) (node (lf 61026184060967) (lf 864790089333997620) (lf 61026184060967) (lf 61026184060967)) (node (lf 65426780905495) (lf 138004682096688) (lf 65426780905495) (lf 65426780905495)) (node (lf 8657838145) (lf 7969732112650693017622) (lf 8657838145) (lf 8657838145))) (node (node (lf 10035389073414974177288) (lf 756690508969115664) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 1396180759429398550) (lf 738675560435449868) (lf 1396180759429398550) (lf 1396180759429398550)) (node (lf 141302345490641) (lf 1153035862406725659) (lf 141302345490641) (lf 141302345490641)) (node (lf 3457327) (lf 135253889826896) (lf 3457327) (lf 3457327))) (node (node (lf 14564139145) (lf 783718704608559132) (lf 14564139145) (lf 14564139145)) (node (lf 1441222253865271344) (lf 1130504671472320532) (lf 1441222253865271344) (lf 1441222253865271344)) (node (lf 16577847527) (lf 8781532959386884407304) (lf 16577847527) (lf 16577847527)) (node (lf 3473755) (lf 7969876246530466807864) (lf 3473755) (lf 3473755)))) (node (node (node (lf 9463472261) (lf 878307490923020316) (lf 9463472261) (lf 9463472261)) (node (lf 128105521160329) (lf 98967321378868) (lf 128105521160329) (lf 128105521160329)) (node (lf 5436416017) (lf 891802896575283236) (lf 5436416017) (lf 5436416017)) (node (lf 974935) (lf 114358739402766) (lf 974935) (lf 974935))) (node (node (lf 80999653353768227677749252) (lf 810743593928343587) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 35737416622125) (lf 1008922871206674504) (lf 35737416622125) (lf 35737416622125)) (node (lf 1777753) (lf 1130537659237564472) (lf 1777753) (lf 1777753)) (node (lf 3449251) (lf 114360215797796) (lf 3449251) (lf 3449251))) (node (node (lf 5570224147) (lf 7895918111459421437968) (lf 5570224147) (lf 5570224147)) (node (lf 499739) (lf 1044920335097200652) (lf 499739) (lf 499739)) (node (lf 1925349) (lf 1153059508886437992) (lf 1925349) (lf 1925349)) (node (lf 3506491) (lf 140753998184566) (lf 3506491) (lf 3506491))) (node (node (lf 1279038238836817932) (lf 783712101901647900) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 5704851525) (lf 16845553686) (lf 5704851525) (lf 5704851525)) (node (lf 1908965) (lf 9445705818034183798792) (lf 1908965) (lf 1908965)) (node (lf 3178857) (lf 9076770969544670511172) (lf 3178857) (lf 3178857)))) (node (node (node (lf 1543626759) (lf 864777994370547742) (lf 1543626759) (lf 1543626759)) (node (lf 15772016811) (lf 7822203208151649861676) (lf 15772016811) (lf 15772016811)) (node (lf 48933972369477) (lf 882796796832153638) (lf 48933972369477) (lf 48933972369477)) (node (lf 17248985273) (lf 8560262105793049591822) (lf 17248985273) (lf 17248985273))) (node (node (lf 2080514063) (lf 98960878886964) (lf 2080514063) (lf 2080514063)) (node (lf 64325255864371) (lf 1130493675550572552) (lf 64325255864371) (lf 64325255864371)) (node (lf 1777877) (lf 1130537660042870852) (lf 1777877) (lf 1777877)) (node (lf 3195157) (lf 14496235568) (lf 3195157) (lf 3195157))) (node (node (lf 12147990677) (lf 8264916043329066860560) (lf 12147990677) (lf 12147990677)) (node (lf 1400987) (lf 10403037198) (lf 1400987) (lf 1400987)) (node (lf 7047258181) (lf 7231763262812585050120) (lf 7047258181) (lf 7047258181)) (node (lf 3211591) (lf 7969885243834116915238) (lf 3211591) (lf 3211591))) (node (node (lf 855771350710796430) (lf 7896161312436369653788) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1035945575395639430) (lf 1130533258909286422) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 130307833233580) (lf 7231799293808627335180) (lf 130307833233580) (lf 130307833233580)) (node (lf 3416479) (lf 8707836094666878156880) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1122313) (lf 98967322124340) (lf 1122313) (lf 1122313)) (node (lf 90673421238059478307602444) (lf 8265096202707324796972) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 121510330671253) (lf 1130538757541249062) (lf 121510330671253) (lf 121510330671253)) (node (lf 8658002029) (lf 7305739396888977145876) (lf 8658002029) (lf 8658002029))) (node (node (lf 783705509597364358) (lf 1008911876090232867) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 6936804533563976614036) (lf 1062934733338279944) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1663131) (lf 1130537660177088582) (lf 1663131) (lf 1663131)) (node (lf 3227941) (lf 129755526299716) (lf 3227941) (lf 3227941))) (node (node (lf 14429642899) (lf 954842291477479440) (lf 14429642899) (lf 14429642899)) (node (lf 12953559213) (lf 1044920335231418382) (lf 12953559213) (lf 12953559213)) (node (lf 15369543845) (lf 127552476479496) (lf 15369543845) (lf 15369543845)) (node (lf 3375445) (lf 972886377069330480) (lf 3375445) (lf 3375445))) (node (node (lf 10773348923200854310916) (lf 7895981169550786134046) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 57729259970569) (lf 13154607172) (lf 57729259970569) (lf 57729259970569)) (node (lf 17248919761) (lf 8707601870102859120652) (lf 17248919761) (lf 17248919761)) (lf 711647910458277904))))) (node (node (node (node (node (lf 155659) (lf 783715955024183312) (lf 155659) (lf 155659)) (node (lf 99517145063557) (lf 7822203200455068467230) (lf 99517145063557) (lf 99517145063557)) (node (lf 15772246155) (lf 13959913552) (lf 15772246155) (lf 15772246155)) (node (lf 140753462198480) (lf 972854491231944716) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 1188989885118226438) (lf 11274879043) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 130304812884109) (lf 7896017207143898185774) (lf 130304812884109) (lf 130304812884109)) (node (lf 9002984002601856041108) (lf 138001863180336) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 208915800096828) (lf 9445705824631253565460) (lf 208915800096828) (lf 208915800096828))) (node (node (lf 9346855575561) (lf 116561319460936) (lf 9346855575561) (lf 9346855575561)) (node (lf 9002857885867424645268) (lf 1107970729612066824) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 15101321431) (lf 1130522267685158992) (lf 15101321431) (lf 15101321431)) (node (lf 3211559) (lf 114362497499206) (lf 3211559) (lf 3211559))) (node (node (lf 118208171532423) (lf 8265105194513416765456) (lf 118208171532423) (lf 118208171532423)) (node (lf 12953575599) (lf 1130534357884059662) (lf 12953575599) (lf 12953575599)) (node (lf 7047274567) (lf 9445471630853560107016) (lf 7047274567) (lf 7047274567)) (node (lf 3359063) (lf 1153030364848504880) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1089541) (lf 1008913528579162128) (lf 1089541) (lf 1089541)) (node (lf 1035920284480454790) (lf 810742502201393196) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 183623811121166) (lf 16846340214) (lf 183623811121166) (lf 183623811121166)) (node (lf 13724904574675183108148) (lf 9445705820233207054348) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 11476787339) (lf 810742495423397932) (lf 11476787339) (lf 11476787339)) (node (lf 11142049619144025096206) (lf 963869282075738164) (lf 11142049619144025096206) (lf 11142049619144025096206)) (node (lf 119311441748167) (lf 140754333728816) (lf 119311441748167) (lf 119311441748167)) (node (lf 17248821441) (lf 9445615753738217619478) (lf 17248821441) (lf 17248821441))) (node (node (lf 79724190736521) (lf 702640711539064848) (lf 79724190736521) (lf 79724190736521)) (node (lf 12953526453) (lf 137998104920076) (lf 12953526453) (lf 12953526453)) (node (lf 9445746397716005191888) (lf 1130534362850115672) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3326257) (lf 140751984918616) (lf 3326257) (lf 3326257))) (node (node (lf 118759605059720) (lf 963862689703706652) (lf 118759605059720) (lf 118759605059720)) (node (lf 140750441922744) (lf 936833944576983060) (lf 140750441922744) (lf 140750441922744)) (node (lf 15503777959) (lf 8560181037701221892104) (lf 15503777959) (lf 15503777959)) (node (lf 3408225) (lf 7674737355146901635140) (lf 3408225) (lf 3408225)))) (node (node (node (lf 11074117765) (lf 963877533110681628) (lf 11074117765) (lf 11074117765)) (node (lf 1044936279962468488) (lf 963875884648546368) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1728595) (lf 1130531060825522212) (lf 1728595) (lf 1728595)) (node (lf 16577896681) (lf 140747018862606) (lf 16577896681) (lf 16577896681))) (node (node (lf 95117487743109) (lf 95662344003630) (lf 95117487743109) (lf 95117487743109)) (node (lf 1369121227842879504) (lf 138001057775643) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 1549291054346977364) (lf 1130512371275055172) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 3211529) (lf 140748495257636) (lf 3211529) (lf 3211529))) (node (node (lf 1220629) (lf 864783497096069136) (lf 1220629) (lf 1220629)) (node (lf 1548467) (lf 1071941932861472780) (lf 1548467) (lf 1548467)) (node (lf 1990887) (lf 1153059509154873452) (lf 1990887) (lf 1990887)) (node (lf 3440961) (lf 7969885242734605287460) (lf 3440961) (lf 3440961))) (node (node (lf 121506572181645) (lf 810733699665920028) (lf 121506572181645) (lf 121506572181645)) (node (lf 116561454579844) (lf 1130504671606538262) (lf 116561454579844) (lf 116561454579844)) (node (lf 1630363545496281130) (lf 9445831918823750402056) (lf 1630363545496281130) (lf 1630363545496281130)) (node (lf 3342697) (lf 8560226107782356140102) (lf 3342697) (lf 3342697)))) (node (node (node (lf 4765048839) (lf 954870333990141982) (lf 4765048839) (lf 4765048839)) (node (lf 59926672416811) (lf 7822230229749414133804) (lf 59926672416811) (lf 59926672416811)) (node (lf 64327403610181) (lf 1130517866820010022) (lf 64327403610181) (lf 64327403610181)) (node (lf 17248886969) (lf 107762072190996) (lf 17248886969) (lf 17248886969))) (node (node (lf 3154370575) (lf 1008905279020367907) (lf 3154370575) (lf 3154370575)) (node (lf 64325255864341) (lf 1130504670667014152) (lf 64325255864341) (lf 64325255864341)) (node (lf 1810635) (lf 936857584546742342) (lf 1810635) (lf 1810635)) (node (lf 3473693) (lf 107764488110136) (lf 3473693) (lf 3473693))) (node (node (lf 99516339626117) (lf 7895990169053459496976) (lf 99516339626117) (lf 99516339626117)) (node (lf 4362575925) (lf 1130494775464869902) (lf 4362575925) (lf 4362575925)) (node (lf 7852564549) (lf 7969660047360073564168) (lf 7852564549) (lf 7852564549)) (node (lf 3391821) (lf 882806686598234160) (lf 3391821) (lf 3391821))) (node (node (lf 303139) (lf 810740302507048990) (lf 303139) (lf 303139)) (node (lf 48933703852103) (lf 1153059503383511062) (lf 48933703852103) (lf 48933703852103)) (node (lf 16040943791) (lf 101164465455116) (lf 16040943791) (lf 16040943791)) (node (lf 3359103) (lf 9445777915210640457808) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 1204357) (lf 864780748316999696) (lf 1204357) (lf 1204357)) (node (lf 6641602578041397330052) (lf 810734799177547806) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 7315529741) (lf 16846094424) (lf 7315529741) (lf 7315529741)) (node (lf 7986896979) (lf 8707691942095406694412) (lf 7986896979) (lf 7986896979))) (node (node (lf 11342520455) (lf 117659019165731) (lf 11342520455) (lf 11342520455)) (node (lf 1062952877763674252) (lf 7896071250339426730030) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 48934106587207) (lf 138002668585008) (lf 48934106587207) (lf 48934106587207)) (node (lf 210015311806574) (lf 108861718052886) (lf 210015311806574) (lf 210015311806574))) (node (node (lf 44531361898505) (lf 963886874261880899) (lf 44531361898505) (lf 44531361898505)) (node (lf 7986421799) (lf 1130481581190922252) (lf 7986421799) (lf 7986421799)) (node (lf 1585337444088873040) (lf 1130533262801600592) (lf 1585337444088873040) (lf 1585337444088873040)) (node (lf 3244331) (lf 130855172161606) (lf 3244331) (lf 3244331))) (node (node (lf 14563860629) (lf 6641539521041959993372) (lf 14563860629) (lf 14563860629)) (node (lf 1581121) (lf 1153059502846640142) (lf 1581121) (lf 1581121)) (node (lf 7449927719) (lf 972852292208689160) (lf 7449927719) (lf 7449927719)) (node (lf 3490135) (lf 1071975465952673840) (lf 3490135) (lf 3490135)))) (node (node (node (lf 4630585349) (lf 107213659275292) (lf 4630585349) (lf 4630585349)) (node (lf 128104447402149) (lf 1008900885806055468) (lf 128104447402149) (lf 128104447402149)) (node (lf 663625) (lf 1130494776941264932) (lf 663625) (lf 663625)) (node (lf 16443547829) (lf 7969669057857863204878) (lf 16443547829) (lf 16443547829))) (node (node (lf 15944059559947) (lf 878307491996762156) (lf 15944059559947) (lf 15944059559947)) (node (lf 131403384938639) (lf 8265105214304626065460) (lf 131403384938639) (lf 131403384938639)) (node (lf 135804116066455) (lf 936849887965347896) (lf 135804116066455) (lf 135804116066455)) (node (lf 3219847) (lf 7969930271034297679894) (lf 3219847) (lf 3219847))) (node (node (lf 79724123619464) (lf 756691608480759824) (lf 79724123619464) (lf 79724123619464)) (node (lf 1515701) (lf 1130511268005314572) (lf 1515701) (lf 1515701)) (node (lf 1153045214564909264) (lf 1130533264412213352) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3359031) (lf 135255500439656) (lf 3359031) (lf 3359031))) (node (node (lf 253979) (lf 7084324429206577840156) (lf 253979) (lf 253979)) (node (lf 581699) (lf 1130531059751780372) (lf 581699) (lf 581699)) (node (lf 1621353597059760200) (lf 9445624753240890982408) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3539297) (lf 7969930296323065118788) (lf 3539297) (lf 3539297)))) (node (node (node (lf 13221798021) (lf 92369916772382) (lf 13221798021) (lf 13221798021)) (node (lf 7181017131) (lf 123156577386568) (lf 7181017131) (lf 7181017131)) (node (lf 5839151123) (lf 1130534359360454692) (lf 5839151123) (lf 5839151123)) (node (lf 17249001689) (lf 7305793436785970806798) (lf 17249001689) (lf 17249001689))) (node (node (lf 702640716170477700) (lf 1008901980485435427) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 942131) (lf 698136016694919176) (lf 942131) (lf 942131)) (node (lf 14564384981) (lf 1130522266879852612) (lf 14564384981) (lf 14564384981)) (node (lf 3457291) (lf 118758396592166) (lf 3457291) (lf 3457291))) (node (node (lf 10182981059645083369476) (lf 1008898685172187152) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1564851) (lf 1107970729880502284) (lf 1564851) (lf 1564851)) (node (lf 1925283) (lf 1153055653616320539) (lf 1925283) (lf 1925283)) (node (lf 3547567) (lf 8560262117887677497380) (lf 3547567) (lf 3547567))) (node (node (lf 990895282651873420) (lf 864776895194464284) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 5839069255) (lf 1130512368188047382) (lf 5839069255) (lf 5839069255)) (node (lf 1941613) (lf 7305550241306580729868) (lf 1941613) (lf 1941613)) (node (lf 3277173) (lf 8707836089169320017990) (lf 3277173) (lf 3277173)))) (node (node (node (lf 13355786375) (lf 1008893184392585246) (lf 13355786375) (lf 13355786375)) (node (lf 59926672416805) (lf 7822284272944942678060) (lf 59926672416805) (lf 59926672416805)) (node (lf 12544308436063486623812) (lf 1130531060959739942) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 1153056760913526968) (lf 134150351650836) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 87420906365063) (lf 105564055601216) (lf 87420906365063) (lf 87420906365063)) (node (lf 93091568025198314593337364) (lf 1130512367248523272) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1827019) (lf 1044943975603830854) (lf 1827019) (lf 1827019)) (node (lf 3408159) (lf 127555697705016) (lf 3408159) (lf 3408159))) (node (node (lf 7822230220957683957892) (lf 7822230214356251344912) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4094074925) (lf 1130511268139532302) (lf 4094074925) (lf 4094074925)) (node (lf 15638241477) (lf 9445408580458776805384) (lf 15638241477) (lf 15638241477)) (node (lf 3539277) (lf 891820483057057840) (lf 3539277) (lf 3539277))) (node (node (lf 1351843) (lf 963862689837924382) (lf 1351843) (lf 1351843)) (node (lf 48933166964745) (lf 16845684774) (lf 48933166964745) (lf 48933166964745)) (node (lf 17248936173) (lf 118756651761676) (lf 17248936173) (lf 17248936173)) (node (lf 3473791) (lf 9445795934007196483672) (lf 3473791) (lf 3473791))))) (node (node (node (node (lf 1204359) (lf 79169669586960) (lf 1204359) (lf 1204359)) (node (lf 1368103) (lf 7822284265248361283614) (lf 1368103) (lf 1368103)) (node (lf 1495254455284170764) (lf 15838961772) (lf 1495254455284170764) (lf 1495254455284170764)) (node (lf 16577880243) (lf 8707745985290935238668) (lf 16577880243) (lf 16577880243))) (node (node (lf 11342585993) (lf 123156577386531) (lf 11342585993) (lf 11342585993)) (node (lf 26941189349415) (lf 7896161322331974303790) (lf 26941189349415) (lf 26941189349415)) (node (lf 65426781003847) (lf 129752774836272) (lf 65426781003847) (lf 65426781003847)) (node (lf 2105473) (lf 135249997512726) (lf 2105473) (lf 2105473))) (node (node (lf 44533509398541) (lf 1008923970718318627) (lf 44533509398541) (lf 44533509398541)) (node (lf 7986274327) (lf 1130485979237498892) (lf 7986274327) (lf 7986274327)) (node (lf 1585337444088873040) (lf 1130537660848177232) (lf 1585337444088873040) (lf 1585337444088873040)) (node (lf 3457325) (lf 118761215164496) (lf 3457325) (lf 3457325))) (node (node (lf 12416360585) (lf 7895918118056491204636) (lf 12416360585) (lf 12416360585)) (node (lf 11806492703664571351088) (lf 1130493676355878932) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 16577798375) (lf 7674728314962298044424) (lf 16577798375) (lf 16577798375)) (node (lf 3359067) (lf 1108016358136594480) (lf 3359067) (lf 3359067)))) (node (node (node (lf 2483200005) (lf 878297595318222876) (lf 2483200005) (lf 2483200005)) (node (lf 101716168319113) (lf 954858789789138990) (lf 101716168319113) (lf 101716168319113)) (node (lf 5436416017) (lf 1130504672546062372) (lf 5436416017) (lf 5436416017)) (node (lf 7986896983) (lf 101164599672846) (lf 7986896983) (lf 7986896983))) (node (node (lf 3020038157) (lf 954857684640227372) (lf 3020038157) (lf 3020038157)) (node (lf 1071961176664260750) (lf 7896161332227578953792) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 9076770979996205891734) (lf 1130531062167699512) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3326211) (lf 11006246948) (lf 3326211) (lf 3326211))) (node (node (lf 114358941221000) (lf 7084261372214724771856) (lf 114358941221000) (lf 114358941221000)) (node (lf 1515689) (lf 1130517865075179532) (lf 1515689) (lf 1515689)) (node (lf 843843) (lf 1130537662458789992) (lf 843843) (lf 843843)) (node (lf 3359035) (lf 135255903092846) (lf 3359035) (lf 3359035))) (node (node (lf 1269907) (lf 8264916049926136627228) (lf 1269907) (lf 1269907)) (node (lf 1663171) (lf 1130537656821645332) (lf 1663171) (lf 1663171)) (node (lf 1908967) (lf 8560262102494514708488) (lf 1908967) (lf 1908967)) (node (lf 3260771) (lf 8707836088069808390212) (lf 3260771) (lf 3260771)))) (node (node (node (lf 1543577607) (lf 878296495940796446) (lf 1543577607) (lf 1543577607)) (node (lf 11611234443) (lf 6641611587432091074604) (lf 11611234443) (lf 11611234443)) (node (lf 16309215443) (lf 91269867372582) (lf 16309215443) (lf 16309215443)) (node (lf 16577667257) (lf 7969885230639977381902) (lf 16577667257) (lf 16577667257))) (node (node (lf 774704907479523460) (lf 864790095440904244) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 1089970077883973778) (lf 10402988040) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 1777879) (lf 1130533261996294212) (lf 1777879) (lf 1777879)) (node (lf 3457297) (lf 13153894448) (lf 3457297) (lf 3457297))) (node (node (lf 99516339626131) (lf 774698305577123856) (lf 99516339626131) (lf 99516339626131)) (node (lf 1466539) (lf 698139315632504846) (lf 1466539) (lf 1466539)) (node (lf 1876069) (lf 7305541231908302716936) (lf 1876069) (lf 1876069)) (node (lf 3293509) (lf 882796790993518630) (lf 3293509) (lf 3293509))) (node (node (lf 157232243359758) (lf 954848888547246108) (lf 157232243359758) (lf 157232243359758)) (node (lf 117661100425350) (lf 1130522263792844822) (lf 117661100425350) (lf 117661100425350)) (node (lf 892973) (lf 7305577262904345001996) (lf 892973) (lf 892973)) (node (lf 3219847) (lf 9076843028238220197958) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11208417415) (lf 95668787241006) (lf 11208417415) (lf 11208417415)) (node (lf 90673421184014633310388236) (lf 963864884029227052) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 117112149942421) (lf 1130534359494672422) (lf 117112149942421) (lf 117112149942421)) (node (lf 1153055660596461752) (lf 7969732111551181389844) (lf 1153055660596461752) (lf 1153055660596461752))) (node (node (lf 96217938911367) (lf 954870336271843392) (lf 96217938911367) (lf 96217938911367)) (node (lf 134702591025317) (lf 1130522262853320712) (lf 134702591025317) (lf 134702591025317)) (node (lf 2056403) (lf 1071965573368102982) (lf 2056403) (lf 2056403)) (node (lf 3522847) (lf 114362363281476) (lf 3522847) (lf 3522847))) (node (node (lf 5838659603) (lf 7822284257551779889168) (lf 5838659603) (lf 5838659603)) (node (lf 499757) (lf 1130517865209397262) (lf 499757) (lf 499757)) (node (lf 15906676901) (lf 108860778528776) (lf 15906676901) (lf 15906676901)) (node (lf 3539279) (lf 1062957271447273520) (lf 3539279) (lf 3539279))) (node (node (lf 1351717) (lf 7084324430306089467934) (lf 1351717) (lf 1351717)) (node (lf 44535120437257) (lf 12349300792) (lf 44535120437257) (lf 44535120437257)) (node (lf 17248936145) (lf 140746884644876) (lf 17248936145) (lf 17248936145)) (lf 734172510832263184)))) (node (node (node (node (lf 1335435) (lf 963849490866135056) (lf 1335435) (lf 1335435)) (node (lf 127004935774343) (lf 1008893184392626206) (lf 127004935774343) (lf 127004935774343)) (node (lf 5436399631) (lf 16375513115) (lf 5436399631) (lf 5436399631)) (node (lf 7852679253) (lf 8707754992490189996044) (lf 7852679253) (lf 7852679253))) (node (node (lf 2885804043) (lf 783720904101576748) (lf 2885804043) (lf 2885804043)) (node (lf 61026184060943) (lf 7822284277342989189172) (lf 61026184060943) (lf 61026184060943)) (node (lf 12618104419557713788998) (lf 134150821412912) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 8657838145) (lf 9076536757075279380502) (lf 8657838145) (lf 8657838145))) (node (node (lf 82209907429028706310520840) (lf 6346382602065745772560) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 1396180759026647062) (lf 1130493675819008012) (lf 1396180759026647062) (lf 1396180759026647062)) (node (lf 123709890961617) (lf 1153059507275825232) (lf 123709890961617) (lf 123709890961617)) (node (lf 3178801) (lf 140751448047696) (lf 3178801) (lf 3178801))) (node (node (lf 101165137297544) (lf 810740302372831260) (lf 101165137297544) (lf 101165137297544)) (node (lf 106115624304824) (lf 882790749048438804) (lf 106115624304824) (lf 106115624304824)) (node (lf 16040911047) (lf 9076680864566774104072) (lf 16040911047) (lf 16040911047)) (node (lf 3490139) (lf 7674737348549831868472) (lf 3490139) (lf 3490139)))) (node (node (node (lf 10000343173) (lf 85766739353628) (lf 10000343173) (lf 10000343173)) (node (lf 828755251310133384) (lf 954862088324022324) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 6510223377) (lf 1130512369127571492) (lf 6510223377) (lf 6510223377)) (node (lf 16577880279) (lf 118756785979406) (lf 16577880279) (lf 16577880279))) (node (node (lf 86321394720907) (lf 864786796906020910) (lf 86321394720907) (lf 86321394720907)) (node (lf 26941189365777) (lf 1008923970718318664) (lf 26941189365777) (lf 26941189365777)) (node (lf 53332287348821) (lf 1130538758749208632) (lf 53332287348821) (lf 53332287348821)) (node (lf 3482023) (lf 118758262374436) (lf 3482023) (lf 3482023))) (node (node (lf 82814444134824463330082835) (lf 8264852992934283558928) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 417835) (lf 1130531059214909452) (lf 417835) (lf 417835)) (node (lf 1990885) (lf 1071986464089030764) (lf 1990885) (lf 1990885)) (node (lf 3522875) (lf 8781397866791225835556) (lf 3522875) (lf 3522875))) (node (node (lf 1279055281468424212) (lf 7822203199355556839452) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 6778691653) (lf 738675561106538518) (lf 6778691653) (lf 6778691653)) (node (lf 15638241449) (lf 8781695088973470040072) (lf 15638241449) (lf 15638241449)) (node (lf 3211625) (lf 9445705851019532632132) (lf 3211625) (lf 3211625)))) (node (node (node (lf 2617368583) (lf 878307491057238046) (lf 2617368583) (lf 2617368583)) (node (lf 15771984011) (lf 7895990184446622285868) (lf 15771984011) (lf 15771984011)) (node (lf 64327403610195) (lf 1130511269750145062) (lf 64327403610195) (lf 64327403610195)) (node (lf 16443580633) (lf 8781623034677966864398) (lf 16443580633) (lf 16443580633))) (node (node (lf 3154255887) (lf 107214463893556) (lf 3154255887) (lf 3154255887)) (node (lf 29140480991253) (lf 747682759421771784) (lf 29140480991253) (lf 29140480991253)) (node (lf 1843417) (lf 1107993270875504708) (lf 1843417) (lf 1843417)) (node (lf 3277077) (lf 15570108464) (lf 3277077) (lf 3277077))) (node (node (lf 14295474325) (lf 6641611572038928285712) (lf 14295474325) (lf 14295474325)) (node (lf 2056363) (lf 16845488142) (lf 2056363) (lf 2056363)) (node (lf 7047258149) (lf 7305550239107557474312) (lf 7047258149) (lf 7047258149)) (node (lf 3260743) (lf 9445624769733565399078) (lf 3260743) (lf 3260743))) (node (node (lf 999886538786652302) (lf 8265096193911231774748) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 44535120453701) (lf 1071941933532561430) (lf 44535120453701) (lf 44535120453701)) (node (lf 1957999) (lf 9445408582657800060940) (lf 1957999) (lf 1957999)) (node (lf 3441021) (lf 8781623070961850581072) (lf 3441021) (lf 3441021)))) (node (node (node (lf 1188959098322862084) (lf 105564391891008) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 95119232770189) (lf 8265105209906579554348) (lf 95119232770189) (lf 95119232770189)) (node (lf 134704470204565) (lf 1153059504457252902) (lf 134704470204565) (lf 134704470204565)) (node (lf 7852630077) (lf 7969822183543728963604) (lf 7852630077) (lf 7852630077))) (node (node (lf 783713206245908618) (lf 1008911880586788928) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 9002857885867424759972) (lf 1130533257969762312) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9224371956932425629850) (lf 1107994370387132486) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3260709) (lf 130855037943876) (lf 3260709) (lf 3260709))) (node (node (lf 10671546503) (lf 963849490866438160) (lf 10671546503) (lf 10671546503)) (node (lf 12953559197) (lf 1130531059349127182) (lf 12953559197) (lf 12953559197)) (node (lf 9003074085041038983332) (lf 134149546344456) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3391829) (lf 1044943972181000240) (lf 3391829) (lf 3391829))) (node (node (lf 10773348927598900822020) (lf 8264916051025648255006) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 57730333810761) (lf 16845930564) (lf 57730333810761) (lf 57730333810761)) (node (lf 17248886993) (lf 7231871351402665394188) (lf 17248886993) (lf 17248886993)) (lf 92369916657680))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 783705504496336912) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 125906229469349) (lf 7895990176750040891422) (lf 125906229469349) (lf 125906229469349)) (node (lf 128656485138570) (lf 16846028880) (lf 128656485138570) (lf 128656485138570)) (node (lf 140753462165712) (lf 1152998479011119116) (lf 140753462165712) (lf 140753462165712))) (node (node (lf 1188989885118226436) (lf 13087604808) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 846771849111306380) (lf 8264952088618760306734) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 9003002017000365523092) (lf 108862053597232) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 208914994790460) (lf 9445831925420820168724) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 26939175854093) (lf 117653516124227) (lf 26939175854093) (lf 26939175854093)) (node (lf 3825623079) (lf 1130538755527983112) (lf 3825623079) (lf 3825623079)) (node (lf 15101321375) (lf 1044949473161969744) (lf 15101321375) (lf 15101321375)) (node (lf 3227943) (lf 118760544075846) (lf 3227943) (lf 3227943))) (node (node (lf 963857191810515078) (lf 756691609286066204) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 12953575583) (lf 1098963530759962638) (lf 12953575583) (lf 12953575583)) (node (lf 7047274535) (lf 9445480638052814864392) (lf 7047274535) (lf 7047274535)) (node (lf 3408215) (lf 972891874627551280) (lf 3408215) (lf 3408215)))) (node (node (node (lf 872488965) (lf 711654507528044572) (lf 872488965) (lf 872488965)) (node (lf 1035923583015338118) (lf 864785697729937452) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 183625824469006) (lf 17181139072) (lf 183625824469006) (lf 183625824469006)) (node (lf 16443662549) (lf 9445795892225754628108) (lf 16443662549) (lf 16443662549))) (node (node (lf 13624270987) (lf 878300894926897196) (lf 13624270987) (lf 13624270987)) (node (lf 11142328842871013457958) (lf 1008905279020531764) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 122610110881991) (lf 1130511270958104632) (lf 122610110881991) (lf 122610110881991)) (node (lf 3162371) (lf 7674737329858134196246) (lf 3162371) (lf 3162371))) (node (node (lf 114908697059469) (lf 7822122127965194256400) (lf 114908697059469) (lf 114908697059469)) (node (lf 12953526453) (lf 828747552983023628) (lf 12953526453) (lf 12953526453)) (node (lf 1013431976714764496) (lf 1130537661385048152) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3391797) (lf 129757942218856) (lf 3391797) (lf 3391797))) (node (node (lf 118759605043336) (lf 1008898685977493532) (lf 118759605043336) (lf 118759605043336)) (node (lf 140750441906360) (lf 1130517865612050452) (lf 140750441906360) (lf 140750441906360)) (node (lf 1908841) (lf 8707754990291166740488) (lf 1908841) (lf 1908841)) (node (lf 3473761) (lf 7969885260326791331908) (lf 3473761) (lf 3473761)))) (node (node (node (lf 13221601413) (lf 1008895937198424092) (lf 13221601413) (lf 13221601413)) (node (lf 1044936279962452104) (lf 1008911880922333248) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 5839167571) (lf 1062939682415673380) (lf 5839167571) (lf 5839167571)) (node (lf 16577896665) (lf 882783596853985294) (lf 16577896665) (lf 16577896665))) (node (node (lf 95118293082253) (lf 107214061240366) (lf 95118293082253) (lf 95118293082253)) (node (lf 1369129474381430800) (lf 138001863180315) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 1549287205854937160) (lf 936856485035114564) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 3227913) (lf 11140464678) (lf 3227913) (lf 3227913))) (node (node (lf 29139004465171) (lf 92368640999440) (lf 29139004465171) (lf 29139004465171)) (node (lf 1548459) (lf 1130534357749841932) (lf 1548459) (lf 1548459)) (node (lf 1892547) (lf 1130537662861443182) (lf 1892547) (lf 1892547)) (node (lf 3473729) (lf 8560181053094384680996) (lf 3473729) (lf 3473729))) (node (node (lf 846763051944411276) (lf 7822230220953321111580) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 125357547602052) (lf 882790749182656534) (lf 125357547602052) (lf 125357547602052)) (node (lf 16040960235) (lf 78074720927756) (lf 16040960235) (lf 16040960235)) (node (lf 3506539) (lf 9076734941847163109446) (lf 3506539) (lf 3506539)))) (node (node (node (lf 9597689991) (lf 963857187447791646) (lf 9597689991) (lf 9597689991)) (node (lf 59926403964941) (lf 7896017206044386557996) (lf 59926403964941) (lf 59926403964941)) (node (lf 48933972254741) (lf 972868789379727398) (lf 48933972254741) (lf 48933972254741)) (node (lf 17248755897) (lf 108861583835156) (lf 17248755897) (lf 17248755897))) (node (node (lf 81604190059559036492267526) (lf 1008905283517022260) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 64324987297813) (lf 882790748243132424) (lf 64324987297813) (lf 64324987297813)) (node (lf 2056413) (lf 1130517868967493702) (lf 2056413) (lf 2056413)) (node (lf 3490077) (lf 108863999754296) (lf 3490077) (lf 3490077))) (node (node (lf 117108525670533) (lf 8264925050528321617936) (lf 117108525670533) (lf 117108525670533)) (node (lf 4362575917) (lf 85221681004558) (lf 4362575917) (lf 4362575917)) (node (lf 7852564517) (lf 8559955857719852957704) (lf 7852564517) (lf 7852564517)) (node (lf 3440973) (lf 891813885987192880) (lf 3440973) (lf 3440973))) (node (node (lf 319523) (lf 864783498035593246) (lf 319523) (lf 319523)) (node (lf 57729796874311) (lf 11007123492) (lf 57729796874311) (lf 57729796874311)) (node (lf 16040911023) (lf 107761535320076) (lf 16040911023) (lf 16040911023)) (node (lf 3383707) (lf 8707908156658962727000) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1335429) (lf 864770297789153296) (lf 1335429) (lf 1335429)) (node (lf 8412490009117514285188) (lf 7822230222052832739358) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 7315431437) (lf 15570526312) (lf 7315431437) (lf 7315431437)) (node (lf 16577896691) (lf 7305793435686459179020) (lf 16577896691) (lf 16577896691))) (node (node (lf 9731907717) (lf 117659019796566) (lf 9731907717) (lf 9731907717)) (node (lf 8707709974640019669132) (lf 8265006131814288850990) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 65426915254343) (lf 138003205521456) (lf 65426915254343) (lf 65426915254343)) (node (lf 25636634742) (lf 118757322850326) (lf 25636634742) (lf 25636634742))) (node (node (lf 44533509398543) (lf 963886881576763476) (lf 44533509398543) (lf 44533509398543)) (node (lf 7986421783) (lf 698139315498287116) (lf 7986421783) (lf 7986421783)) (node (lf 193520556769360) (lf 1071971070926241872) (lf 193520556769360) (lf 193520556769360)) (node (lf 3326251) (lf 134153707094086) (lf 3326251) (lf 3326251))) (node (node (lf 12416376969) (lf 7084261378811794538524) (lf 12416376969) (lf 12416376969)) (node (lf 35738222010417) (lf 1130485979774369812) (lf 35738222010417) (lf 35738222010417)) (node (lf 7986798663) (lf 1044909887320358920) (lf 7986798663) (lf 7986798663)) (node (lf 3539287) (lf 1098997064119550000) (lf 3539287) (lf 3539287)))) (node (node (node (lf 1409392645) (lf 774704902311346204) (lf 1409392645) (lf 1409392645)) (node (lf 101716168335497) (lf 810743601713020974) (lf 101716168335497) (lf 101716168335497)) (node (lf 794705) (lf 90170355744804) (lf 794705) (lf 794705)) (node (lf 16443416757) (lf 9076473702282449567758) (lf 16443416757) (lf 16443416757))) (node (node (lf 1946263563) (lf 94568939323436) (lf 1946263563) (lf 1946263563)) (node (lf 855780147877691534) (lf 954868679756546112) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 9076798002144061571270) (lf 1130517868027969592) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3260675) (lf 8560262110191096102934) (lf 3260675) (lf 3260675))) (node (node (lf 936828446616682632) (lf 6346391609265000529936) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 12953526441) (lf 891797947766325260) (lf 12953526441) (lf 12953526441)) (node (lf 1153045214430691536) (lf 1071984265065775208) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 3424567) (lf 140753058660456) (lf 3424567) (lf 3424567))) (node (node (lf 221203) (lf 774704902646890524) (lf 221203) (lf 221203)) (node (lf 680003) (lf 1062934734143586324) (lf 680003) (lf 680003)) (node (lf 1621353597059760200) (lf 7969930263337716285448) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3162467) (lf 8560226106682844512324) (lf 3162467) (lf 3162467)))) (node (node (node (lf 7231862348606289805445) (lf 107213659291678) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 3154468875) (lf 963886879764824148) (lf 3154468875) (lf 3154468875)) (node (lf 102158438002440724053245970) (lf 1130537657895387172) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 17249001657) (lf 7969876223440722624526) (lf 17249001657) (lf 17249001657))) (node (node (lf 774698310208405636) (lf 1008901984982138926) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12148170899) (lf 1130481580922486792) (lf 12148170899) (lf 12148170899)) (node (lf 14564384981) (lf 1044942876092203076) (lf 14564384981) (lf 14564384981)) (node (lf 3195149) (lf 135251071254566) (lf 3195149) (lf 3195149))) (node (node (lf 10537312403) (lf 6420241635954756255760) (lf 10537312403) (lf 10537312403)) (node (lf 1564843) (lf 1130538755796418572) (lf 1564843) (lf 1564843)) (node (lf 1990851) (lf 5239505895649074839560) (lf 1990851) (lf 1990851)) (node (lf 3178821) (lf 9076770951952484466724) (lf 3178821) (lf 3178821))) (node (node (lf 8117414155484147122316) (lf 7822284264148849655836) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 98531217821732469624815622) (lf 936833944711200790) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 893035) (lf 7969633027961332547596) (lf 893035) (lf 893035)) (node (lf 3252619) (lf 9002983994349209714758) (lf 3252619) (lf 3252619)))) (node (node (node (lf 10134610055) (lf 1008913529518686238) (lf 10134610055) (lf 10134610055)) (node (lf 59926672416781) (lf 7896071249239915102252) (lf 59926672416781) (lf 59926672416781)) (node (lf 12544182333624451366932) (lf 1062940781927301158) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 1153056760913395896) (lf 135249863294996) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 96216999387271) (lf 105557948653632) (lf 96216999387271) (lf 96216999387271)) (node (lf 93091568025196665124454420) (lf 936833943771676680) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 2056415) (lf 1130531063107223622) (lf 2056415) (lf 2056415)) (node (lf 3440927) (lf 135252279214136) (lf 3440927) (lf 3440927))) (node (node (lf 1237015) (lf 7896017190651223769104) (lf 1237015) (lf 1237015)) (node (lf 4094074909) (lf 891797947900542990) (lf 4094074909) (lf 4094074909)) (node (lf 15638241445) (lf 9127198728) (lf 15638241445) (lf 15638241445)) (node (lf 3359055) (lf 936856480001851440) (lf 3359055) (lf 3359055))) (node (node (lf 1368227) (lf 1008898686111711262) (lf 1368227) (lf 1368227)) (node (lf 57729259986953) (lf 393243) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040960209) (lf 127552744914956) (lf 16040960209) (lf 16040960209)) (node (lf 3506559) (lf 9076870059731589120088) (lf 3506559) (lf 3506559))))) (node (node (node (node (lf 1335431) (lf 107212047974416) (lf 1335431) (lf 1335431)) (node (lf 10847144907794593103878) (lf 7896071241543333707806) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 182526178623500) (lf 16846258284) (lf 182526178623500) (lf 182526178623500)) (node (lf 16309182643) (lf 9445615748240659480588) (lf 16309182643) (lf 16309182643))) (node (node (lf 756683911430455428) (lf 123156577935456) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 61026184060971) (lf 8265096203806836424750) (lf 61026184060971) (lf 61026184060971)) (node (lf 47834326425623) (lf 138004547862576) (lf 47834326425623) (lf 47834326425623)) (node (lf 1056865) (lf 140747555733526) (lf 1056865) (lf 1056865))) (node (node (lf 44533509398537) (lf 1008923970718318659) (lf 44533509398537) (lf 44533509398537)) (node (lf 1396146674166186006) (lf 10403020812) (lf 1396146674166186006) (lf 1396146674166186006)) (node (lf 123710025179345) (lf 1107999867945271376) (lf 123710025179345) (lf 123710025179345)) (node (lf 3506477) (lf 127557308317776) (lf 3506477) (lf 3506477))) (node (node (lf 14563844233) (lf 8264852999531353325596) (lf 14563844233) (lf 14563844233)) (node (lf 1441222253865304120) (lf 1130494775867523092) (lf 1441222253865304120) (lf 1441222253865304120)) (node (lf 15638257863) (lf 7969876220142187741192) (lf 15638257863) (lf 15638257863)) (node (lf 3391835) (lf 7305793459875714990136) (lf 3391835) (lf 3391835)))) (node (node (node (lf 4630683653) (lf 864780749122306076) (lf 4630683653) (lf 4630683653)) (node (lf 128105521160357) (lf 963865989043896366) (lf 128105521160357) (lf 128105521160357)) (node (lf 6510223377) (lf 882795697320525860) (lf 6510223377) (lf 6510223377)) (node (lf 974963) (lf 107761669537806) (lf 974963) (lf 974963))) (node (node (lf 1946263557) (lf 963864884029186092) (lf 1946263557) (lf 1946263557)) (node (lf 1071961176664227982) (lf 8265096213702441074752) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 9076798002144061472918) (lf 1130533261190987832) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3350935) (lf 107763145932836) (lf 3350935) (lf 3350935))) (node (node (lf 1204243) (lf 711647910793822224) (lf 1204243) (lf 1204243)) (node (lf 499763) (lf 972862741059141644) (lf 499763) (lf 499763)) (node (lf 106994141370981130044981282) (lf 1108013062084804712) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3391803) (lf 135256305746036) (lf 3391803) (lf 3391803))) (node (node (lf 1269899) (lf 6641611578635998052380) (lf 1269899) (lf 1269899)) (node (lf 1728707) (lf 1130538756333289492) (lf 1728707) (lf 1728707)) (node (lf 15638257833) (lf 8707836055084459556872) (lf 15638257833) (lf 15638257833)) (node (lf 3309923) (lf 8781623064364780814404) (lf 3309923) (lf 3309923)))) (node (node (node (lf 2617319431) (lf 810734798842003486) (lf 2617319431) (lf 2617319431)) (node (lf 15772000427) (lf 7084333445201925619756) (lf 15772000427) (lf 15772000427)) (node (lf 14430134419) (lf 828753601303609382) (lf 14430134419) (lf 14430134419)) (node (lf 17248985321) (lf 8560181040999756775438) (lf 17248985321) (lf 17248985321))) (node (node (lf 1171471) (lf 864790088998453300) (lf 1171471) (lf 1171471)) (node (lf 1482805) (lf 16845438984) (lf 1482805) (lf 1482805)) (node (lf 15101272277) (lf 1071964473856475204) (lf 15101272277) (lf 15101272277)) (node (lf 3522833) (lf 13288128560) (lf 3522833) (lf 3522833))) (node (node (lf 117108525670547) (lf 7822194185559232315408) (lf 117108525670547) (lf 117108525670547)) (node (lf 1466523) (lf 698140415144149006) (lf 1466523) (lf 1466523)) (node (lf 7315726437) (lf 7969624018563054534664) (lf 7315726437) (lf 7315726437)) (node (lf 3342661) (lf 7969876236634862157862) (lf 3342661) (lf 3342661))) (node (node (lf 105014031999119) (lf 963856087936204828) (lf 105014031999119) (lf 105014031999119)) (node (lf 126457193447558) (lf 1044920335768289302) (lf 126457193447558) (lf 126457193447558)) (node (lf 15906726061) (lf 9445399575458545303564) (lf 15906726061) (lf 15906726061)) (node (lf 3375485) (lf 9445804931310846591046) (lf 3375485) (lf 3375485)))) (node (node (node (lf 13355901063) (lf 95668786454574) (lf 13355901063) (lf 13355901063)) (node (lf 90673421238059478307651596) (lf 1008900880974020652) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 134704738771141) (lf 1130537658029604902) (lf 134704738771141) (lf 134704738771141)) (node (lf 2056435) (lf 8560027921910960783380) (lf 2056435) (lf 2056435))) (node (node (lf 6420178585566483398790) (lf 963875879145463872) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 103915996881045) (lf 1044920334828765192) (lf 103915996881045) (lf 103915996881045)) (node (lf 1728667) (lf 1130534361642156102) (lf 1728667) (lf 1728667)) (node (lf 3178789) (lf 118760409858116) (lf 3178789) (lf 3178789))) (node (node (lf 5838725143) (lf 7896071233846752313360) (lf 5838725143) (lf 5838725143)) (node (lf 499741) (lf 972862741193359374) (lf 499741) (lf 499741)) (node (lf 16443547845) (lf 114358336749576) (lf 16443547845) (lf 16443547845)) (node (lf 3277139) (lf 1098986069003108400) (lf 3277139) (lf 3277139))) (node (node (lf 10773132750418740527108) (lf 774706002158518302) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 57730333745221) (lf 16845832248) (lf 57730333745221) (lf 57730333745221)) (node (lf 17248919785) (lf 7305649320498383061004) (lf 17248919785) (lf 17248919785)) (lf 702640711203520528)))) (node (node (node (node (lf 1597579) (lf 963859940119330832) (lf 1597579) (lf 1597579)) (node (lf 783718705347707014) (lf 8265096195010743402526) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 7449747471) (lf 16846323828) (lf 7449747471) (lf 7449747471)) (node (lf 7852679221) (lf 9445624755439914237964) (lf 7852679221) (lf 7852679221))) (node (node (lf 9813857012692421804043) (lf 783720897659125804) (lf 9813857012692421804043) (lf 9813857012692421804043)) (node (lf 25841409253391) (lf 7896071253637961613364) (lf 25841409253391) (lf 25841409253391)) (node (lf 12617969311018801217558) (lf 138005084799024) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 2105569) (lf 891795194289455126) (lf 2105569) (lf 2105569))) (node (node (lf 10035389090457605750796) (lf 6420169578360718196752) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 1515577) (lf 747682759690207244) (lf 1515577) (lf 1515577)) (node (lf 141302345474265) (lf 1044953871208480856) (lf 141302345474265) (lf 141302345474265)) (node (lf 3211569) (lf 127557845188696) (lf 3211569) (lf 3211569))) (node (node (lf 118757323341960) (lf 864783497901375516) (lf 118757323341960) (lf 118757323341960)) (node (lf 1153027620231151800) (lf 1130511268542185492) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16040911015) (lf 9445615746041636225032) (lf 16040911015) (lf 16040911015)) (node (lf 3539291) (lf 7969930289725995352120) (lf 3539291) (lf 3539291)))) (node (node (node (lf 11074084997) (lf 107212853280796) (lf 11074084997) (lf 11074084997)) (node (lf 1044936279962468516) (lf 1008905283852566580) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 53331750363153) (lf 972867689868099620) (lf 53331750363153) (lf 53331750363153)) (node (lf 16577781975) (lf 127552879132686) (lf 16577781975) (lf 16577781975))) (node (node (lf 95117487743115) (lf 864786790463569966) (lf 95117487743115) (lf 95117487743115)) (node (lf 35737416622097) (lf 8265105231896812109908) (lf 35737416622097) (lf 35737416622097)) (node (lf 48934106603593) (lf 1153059505665212472) (lf 48934106603593) (lf 48934106603593)) (node (lf 3514795) (lf 127554355527716) (lf 3514795) (lf 3514795))) (node (node (lf 10134659219) (lf 774711504548495376) (lf 10134659219) (lf 10134659219)) (node (lf 352283) (lf 1062926485121359884) (lf 352283) (lf 352283)) (node (lf 1876163) (lf 1130534364192292972) (lf 1876163) (lf 1876163)) (node (lf 3350935) (lf 9445480653445977653284) (lf 3350935) (lf 3350935))) (node (node (lf 1279055281468424204) (lf 7895990175650529263644) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 5704818693) (lf 1130493676490096662) (lf 5704818693) (lf 5704818693)) (node (lf 15638241449) (lf 9076842994153359736840) (lf 15638241449) (lf 15638241449)) (node (lf 3228009) (lf 9445777908613570691140) (lf 3228009) (lf 3228009)))) (node (node (node (lf 4764852231) (lf 86866250981406) (lf 4764852231) (lf 4764852231)) (node (lf 1417261) (lf 8264925065921484406828) (lf 1417261) (lf 1417261)) (node (lf 48933972369429) (lf 891803996086911014) (lf 48933972369429) (lf 48933972369429)) (node (lf 16443580601) (lf 9076770939857856561166) (lf 16443580601) (lf 16443580601))) (node (node (lf 2080497675) (lf 954862082686738484) (lf 2080497675) (lf 2080497675)) (node (lf 64324987412501) (lf 1130494775062216712) (lf 64324987412501) (lf 64324987412501)) (node (lf 23220338714) (lf 1130538759554515012) (lf 23220338714) (lf 23220338714)) (node (lf 3375389) (lf 15838576688) (lf 3375389) (lf 3375389))) (node (node (lf 12147925125) (lf 7084333429808762830864) (lf 12147925125) (lf 12147925125)) (node (lf 2056347) (lf 738675560569667598) (lf 2056347) (lf 2056347)) (node (lf 7852630117) (lf 7969633025762309292040) (lf 7852630117) (lf 7852630117)) (node (lf 3293511) (lf 7969930279830390702118) (lf 3293511) (lf 3293511))) (node (node (lf 999903581552459926) (lf 8265105201110486532124) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 48933166964805) (lf 1130534358420930582) (lf 48933166964805) (lf 48933166964805)) (node (lf 909419) (lf 90169349013516) (lf 909419) (lf 909419)) (node (lf 3473789) (lf 9002983999846767853648) (lf 3473789) (lf 3473789)))) (node (node (node (lf 9740205138888510980100) (lf 107215269986368) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 103915460010125) (lf 7084360467899201519662) (lf 103915460010125) (lf 103915460010125)) (node (lf 9003002018649834406084) (lf 101158828245019) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 208915800162412) (lf 8560117993903508357140) (lf 208915800162412) (lf 208915800162412))) (node (node (lf 783713206245908614) (lf 1008911876090257472) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 9002857885867424759956) (lf 1071941932593037320) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 15101305045) (lf 1130538759688732742) (lf 15101305045) (lf 15101305045)) (node (lf 3309861) (lf 134153572876356) (lf 3309861) (lf 3309861))) (node (node (lf 14429708439) (lf 1008885487811231760) (lf 14429708439) (lf 14429708439)) (node (lf 12685058221) (lf 1062934733740933134) (lf 12685058221) (lf 12685058221)) (node (lf 1892455) (lf 135249057988616) (lf 1892455) (lf 1892455)) (node (lf 3424597) (lf 1062958370958917680) (lf 3424597) (lf 3424597))) (node (node (lf 99517413531813) (lf 6641611579735509680158) (lf 99517413531813) (lf 99517413531813)) (node (lf 48933703852041) (lf 13288128539) (lf 48933703852041) (lf 48933703852041)) (node (lf 1153052362330144976) (lf 7305658327697637818380) (lf 1153052362330144976) (lf 1153052362330144976)) (lf 107213659176976))))))
set_option maxRecDepth 524288 in
private def p35559 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x458603b9160a2e7165c1ebc3b300da0f5a8b8c56d09b61f628b7c56508d61892368c7d30da145b638182c4a2d704048b4c2930589459e00d8100a29f15b423c914e8e6b1f9c39a8340a29b04e42338037029941a60f3914c891307bc8344485890a138c244516581d6008a1e4c3b10791458e28181c8a2b313cc27684ae8e3b0d5415747038e3a1c0a3c8c3b122b11d463a884670faa1e4426451618b2e1c028afc5470a92008a8aec29301f5456e1d9856b22b3011c1e3515780b245223d8c7d50f6214da043c1ef044902160428001010d45561d5802d0781453e1d8914ea2a71b8437650e3a1c61d420e1c1c302d9454601684b6a29f012c1e450a98b3242a28a6c299042d452e1498100a2930eb42c7848f079d1f163dd85ac8e171f1438551478aae16ba8a2c59b0c82152c2f45143a19a1eea8a0c29b042d12de1d5856508ca0f0225ac4b509d612da89fc079210544f6267913b88a212ca89cc60f0aee154a89bc467078144d62bb84770fb140661d890188f8b1cfc3e285aa9bf300ac0138df8a267163c24d83cea263446402c912f8f8644b6041912b8f421b221ecc5a100da0f62894c03b024a441a864c1e521910f4e1d983d2860b01cc1eb4301860a0d14180506980f241a2893c17f0a1212ca892c15d0a06120a891c4a907a544861b5837514c1447e00980cea23b02d485f85d504ee446e3ef87158f961c5238cc74d0e3144662c285ae8553092c15451178af6084a23ac47509f9032e05080caa22b1a7c29651138eca1f6c3b851118e7e1f120fdc1e5006209c40fd510f8662443635083a4a217028407d5109814203da883c0a1019d089e0f785a3044d4416351852c8a5f0cc41d2452d8a5e138429651038fe21cf61a0874d0e79440618d90ff8fd61cbe3e8872ea1fb0a241488255019907360d881cca1f7028406650f9836e06c406650f7814203e287ac1f104aa008a879c385073943c600b8552a1df0eb403283ce8f9b1f243e650ed86920d6c14350eb83de167c2a950e981fe1b0a873c0670261439604086f98df2438e3ea86c4a1c31efc390c7cf0e41437e2d690dd842e436e07f87ba8e3b1f4c38e47598eb21f4c36150d988020f9c57650d799760b845da50d588da434e3ee877f8fa21dfa3ecc3b100820f22309c5530cee184c27e46b98fb21ae43d28510a1a30da41cb50cf8dee43363e98758a19707940fd50c985c2157401a81fca18f156c1fb85aea18b094c05280f6a187430c08a81071c75430e6e3810f1bd503560bf850903c50346068800b01a943060d680e503a942fe1ba85d50d0942f61b590bb8a260e6485cc7a90f561d220efc1b303bd42de261850c83c313a427081e0837b06ac288846903790e9e0f6803f0af20bd411a8210874b0e9c1a183a4a16b012c1e246ad8d8a1aae00386ad0d5542ce2e4840687b701dc1ed50b18a2642be34890ad8fca1e8a1edc3b3095a16841ed50ab8ada0f0a854c1ef04620892763c05902223b1c76b50a78aba07ea380c3b30e013b1e088805700a2420c76350a58b0216c2851c62f0ce11e4e1b583988d631ac43c984c68e671f2439943d587660f52850c3b103da0134011509fa13a16ba395c253050d000e00180010e551b6e3ea86da970b2e145c184fca13b42643de509b8af601341e347558f421d52395c14d0e56131a84cc7d50df10f5625583d4a12f165c848470189560f6235bc6b70e0102a60db80a8a12b1f243c9509387660f52848c3b307ad423e2ce908d8b4a0ac2841c3b32105422e1008022a0f70d1c15a46eba0f61baa844c5dd0569421e21290858d7a1bc280ac7a30a251dce80a8772a10716941eb50818b46089283fc1ef044d3fee2808ffaa0fb0e0c0e5476f884a144c3b7907b8fce1e8a83cc16702ae008a83bc15302c2008a83ac2530569072e28181caa0e70ecc1ed5071876616941ed506f83de1694113506d86fa0e8a830c1b120c1416e3f3876e8ea705343a986dd8f921b72395d05b0db51b06360872aa0d71f543a850698b4a08923c2c7e70f09419e37087a48d7b1af43b947138fb61c4a832d00d0f49418e3c287e70fad1e363d5878c8d771aec3c4506186fa073282fc7550f421bfa82ec4c70ea2416e3ea8790a0b31ca43e886e2a0af05fc0d250558b5e414e3a887d50f7941460d981b701f1413e39487d10fb9413612982b0a0971afc3f050498156173481f50478fca1f5a822c37b0739410e192900285730d5415c504183e207cc1b0503f84a60a3281ec067012e002c07c503ba0460e5a81cc7430dc31f6c3705037a0460e5281ac1ff20670dfc143503181ea0782817c7430e4f1f6c393502d876a0edc27e502b888e1282814c1450c36120a813c25306fe0d82812c1ab0379408e8068742a0430e0480fc15b1fed40760728936a0370b2c18d50198aee0f2280bc6f701ff1f4c38140fd81fa004c07f47af8fe20e543a5c6c10e951aa635487af0a6d40563e587ec8e371f2c38d5013827e008a808c1b303c1403e2288482a01b1f6c3ec500b8e8240263f386eaa00f1fbc379c7ab0de51f963f387e4a00b02ac146500386f20e72800c37f05113ffe1cc8ffd8fca1f9c3a04ffb87060732373c36903560aec1cc80b10e9206fc35fc6bf0dcd3fe608f86d38dc21f6c36941cb836205740e54ff78362072a7fac1ab06d206f20e9c1ad03a5) (ReplayFast.packedGroup 6 0x1eac89982cb06da0a7c388c7350e2209da933c02907f247d2932c045041d07de17081f6a4c744ac04052618ace0b9c03e925f8df207f2918c0492461497609980d08387010c0e1525b809215e417c8210a4b31e1c24e5257808e0f1292ac55d242949162bd9244a4a747040425251a3820202927c743072d49362c283ef0056492e2ae84a6a49300b404151c1a2564702923c55d0b02427c90a5111a22246260138053231141c62559070a48b01341e444a7a2220202252c4a7094a13f2921d12b0f864292920c55b247148fe23c90b4a47b15a4865825f220d48ee2b6879088fb012c23e52398782111c91bc417246b1da439d5233845a47ba8a0c58d228148c611b856f245f0bcc108522d80f2425a915c58d0f5148961719224a45301dc84b52278b2e0c12910c58d004e041491052258ace07f2911c58d00ae0434910c2a3243f02048748216a43b01d48f7521b8b4a088a90cc3e70b59485e03381250142457290ac03104d6432a909c03705c207f2908c4ab2355483e238877f0eed48362bc8210a3f700e41f091fb03f9438616290e10b61482e27084b2a41314e4848520786fe40fa902c17b0285480e14c8a32a40308e48ffc06b23dd47f62b7820ea3f742643de9118a3f300e42b491f505c247de3ab86b703f947d623383c0a3e718bc24251f1a13e1e728f7c599010d47b62bd8210a3d70d3c146475d8af6083a358c6b10eb947a686491e78aba427a8f2c06d012d478e86491e1a1321ef42d551df8082025a8eec31f0341476e01c855d0b5a1ef484c90cb23b3097c89451d78aba16ba86dc58721b5475602b9184a2bb164403280ff22ba085a8e9c2ad1d3b167c83f47d3855a1f4a74dce9b09223a728c1c0632305474628891cf8e1e1e9212dc25b0aa53d260a180229d333d2474c51cd870e0e8a8e5c34703991d463a8874ca39313fc24050dba1b644da2d9c5b3226d471e3de85b0a38b1eec88c51c38b8e1e828e0c7c30b6116ce07f85b2a37f41ac3de90c6a37b15642d751bb8aca0f028dcc55b0f8d46de02091b58ada0f1a8d9c37d1fed3d3e1c381da9d3b126c7a74e9b9d36123c74e50df89b60f227a4c49109263d22718d0df1c6146c61e383c50aee120a2d9c7bb0b6316cc29885b0a35f141c0ee51ad827200bc04d86aaa1bf46ac86f8eba88fb11f480c51ab80da424a3e7c06d0f9d46a661d8c3d09f946063598708a1b7436c8985139a262156c01b87bd20d60f0289bc05d230144ce2c38216a263156c2d6511d8cea183c33950df883a3ae286ec5590b6542f62b983c6a14f02f401150318a0e40423f3c6a307491f6e28081c88fab13ac24147d38b3e088a3e8c55b22311b762ab85aa800f1b7400347cf8b2e41ca3e5c3ef22611f2634e90bc8f8f161c86f47b98b0e43723dbc5870b611ed61ba911c8f670fac8bc47ab80a646023d4c05720d11e861d891388f3f0eb4899479d83ca429a3cdc42f082507560d681d483f307940fc41f783ca07da0fec1e503f906fe0d581be838306ac0e041bb835606ea0e8c1ad03a10f3e1d683ce842f079c10b4799871240c23a6c3f7226d04f63a6813c8e631d3439846f58e9a1bd2374c74d0dd11b5e3a686d68e6f1eac39b476b8f561ea239fc7ab0ed51abe39f86ae8d6b1cfc35a47258e7e1c92365c73f0d951ace3d086b28ebf1e843af409f8f96027a3b4c7cb0ed11b563e586d48e531f44394470f8fb61c3a366c7db0d991d963ed87648e731f9c39c472d8fce1cb2386c7c90e1909463e782508d9f1f5436746a78fa61a9a2e2c7c70b8914de3dc85368f2f1edc29b47958f6a14da3bcc7b30a6d137e3cf84de8eef1e6426f473b8f36137a39cc79509bd1cde3ce84de8e1f1e5c26f444f8ef2113a386c777089d0d0639d83408db31ce41a046cd8e6e0d02128c70d04a11abe3878250827b1b6409e409f8d9a027a003c6af000d1a9e35380068d671acc00346b58d6a001a8b1c1b122c5455e1f69156860b0ecc182511783da445a0fdc56303f503560d980d4a1670ed485950b5876242d2822c38520890f5603b83d4a1570ec4855470180ee1c027fdc1b11ff5050e0da81428c3319dc30c422383de088a110c1ef0441101e1da8406838f06c40e341c9836207220e7c1b1039d084e0f68212842307b4108420f83da083a10fc1ef043d0f161d883c48b9719e42e542d583e60b52106c1ed041907760d981dc83c706cc0f141db8366076a8d3c3770d050f1e1d883c687870ec41e151a580ea4202854c0752151468e03c906ea1370ec484d51a182f2008a8c9c3f723250a46307864085170a2c1a38290a26f00dc89b519f80da46762ce909087b30ecc25483d8a33715cc3c8519980d608960f7859f0449465e3d2850ea32b138c25750dd83ce429414d90dca1bf079c14d90dea32700dc8639053226d1e2626f87890941464686d85aea31f07bc2d18220a10307bc84051238b42448a8c6c7a50efb1f6c3be518b85ae053289bc3ab0ab644da8c1c3ad230511ee03c90708283050427e447588f611d21e0c3ab078146260828080a30f01d411351858052020a8c1c491079d45060f391408f131e243e88798a303161c83440a3814613f28bfc07320e545f62ad85810b5945ee0888080a2f3156488c51118d9644442d65177a2221b2a871d0e3010545d6874807c8d931b2416287a10e45)) (q (ReplayFast.packedGroup 6 0x2e44504d0b80ca16440db81b30e121f0c89b821724322dfc1498d0b1a8304a407b4baf8762334c1d98cf107c2169c637806500662bec122811105e60bd40408baf1a821b1483591baa77706d40db81ef00460ec41d9853f27762d046698cf100664efc623820f045608b457d8d2b02220fec02c85852783156c25353bf8762334c135840b1a164e942f98d2aa77b0ec4669856904d600cc1d98cf110e608cc57d83e327794e961d98cf107624e9466953bb87620ecc939826d0ac64eec5958b2f00724efc59d858507c247c29dfc3b127762cac20485f316654eee1d88031081e103466393bb0be6333a9dec05925094eee13683b30762330c2b18585277347843ce52738a7e0ecc1d8927304de103c61b8cc3041e08ac1168ae7199e0fbc459527396562cbc58d8561041e08ac1168ac924e62cea9d3c34906b60a345a08b23168a4e9c9dbcb451682155c1a4835b051a2c8c0da8351036e2c7c158829b276a09b458d81ed2142008c59583b3165e01941f087c6a76b06d40db88a1113a008a9d3c557036a06dc0f7802307622cac9d893a7276709b458d53b1836e06d48508b2b0b0207bc9d68023076614fc597820f07c2108411585ad16162b243e1802d00b244ac04093af820641429d6c1b7036a42845958025007e2b241fd85ad27571f0c89593a9836e06cc0428311020603e458553a787662cbc9d2c3e111651ac624786b122914e8e05c81bea743058c19481a2a73f179c848539d866a17040d18049048d4e6e21780b9037e4a8c20b53998d3a4e5e81d8684862f0c5c1cb87458e5e1d122e4c6790b9213f29cac1f103de0aba8f9c503014e028427e834b039905ae0b591f2a727060c0c28022a72306ac387538f84b20ad29c6c50902fe07729c5c50902fe077a9c4c43727064e1e8338512a70b13cc27684b28673075413dc6eb0a2109d613d833904e94d9e2679366a7070dcc05881bea7033ebc6d883e31f894dfe1fa83f31b814df67d88d9f08023efa94cd299267d4dee26a81a6a6f3056c180536b86ce0aec9b55377812a04d29bac54b0c614dce2bc8212856f086411e42b3856e0d3c159537182ba458a9b7c623155d4d361c0934ca6db4b8485f536b849609da9b4c4470e714d9e0ae8480a6cb1d2c26f53638a0240829b0c7eb0d1d4d7e7fe868ea6bb1a7c294535b8ed21bc29acc0ab038d1ed612582bd0f694d5e31182eca6ab115c0a15353870a0df419986a307414d1631d9344a6a30de49a1534f80e2087a997d32f0fb94d360ad81c6a697051497a5349870a410a9a3c3732566188c37487e3267d1c461258710a68b05dc349900703a1422606b9088a6870c9c1d0534180ea087a16ec2dd0381413e82782eaa55313fc954533388564cca99fc5d50d0d098619e826105d54cf631192d2a67715e43385339812a0cd499bc5c1048d4cd626e8528a667141429553318bba1a42997c77f08e14cb62ec85d70aa54b2635092c8a6570dc43118682a65307fc16782faa64f0e0c06381c7029e0564044809521ea4c0a990c0c526414c9626e9314a64707fc17d5321817e008a98fc57307914c7639b87e0a6371b043c15319a0461a1298bd29d082143fe87f868ea62b1a7c97653138d2a4bb2988c16309054c3e2808ffb1fee010c060814f00454b4e1b892d30d054c3639786eea61715dc1e353098b3e0882982c3832609114e2298142a60f1ba43c153058a024a5a981c0c7038e0a341438159260315d410852ff86ee173434252fd82b60bfa97dc1ff05f94be61bd92bca5ef114425852f58c360bfa979c0c7038d4bc635092e2a5df0ccc3f352ed888214b2975c14506014ba60b182fea5cf01c401152e5811a091a971c33307494b863f0876b0a194b7e07281d0a10b421421342a78e360a9a95fc63b05964afa957c389255d4b76347900703a94b6e2d083d2a5b303942f184270ee21dd435e870f0dea1fb40e884990d254b5e2f18690a5ab05dc1e6908703a14b2e9658422a5a7413c17652d18d221dcc21352cf86aa0a22966c3b92136104c055828aa5971dcc34952c9864e0e92963c73f0fdd4b1639b87eea5871dfc23652c18a0a134429452bfa2061a4a95ec38507454aee28091b2a57318ec34752b785961cd2954c50525514ad69518412a5670db405c92b182960702956c4d725594abe0789030a55b13fc29452aba5460702954c4cb0a514a9e07882b4a54b166411052a38ed21b923c6c78d0fdd4a862d083d6a53f18cc347529d8e7e1f8294dc5d5217e02e494cc7df0ed2105a94bc0c703994a5602590bca527012410652918a024182947c07721254a3636a86f08eb3015c1f6859101061d641e7528b8ad2485282fc56f0db300fc107431180a6042c03e4269a4261be404241758072489482f84b6813f07941d686c50d86426486690cb079e09a4130831102ea1b6404f86aaa02701bc8095289827e4282943c591042d4a1690a811121c94a0e8958084a3a701c48e9516780de459c0c35281805604448729254a4ff020c7638084a4fb161c8eb527b810244ac3e19118a4f30e441d28a40a4ef01cc8ce5275a1c612da86fc56f009a437a8ddc46b237549ce01687caa4e3109c937c6bd0e7549b62bd87908fa701c43e9526b8b0e16ba0e1c043038605b482090a6a4d30df41ce429f8aba00ac02986c50d86426407f879d03fa) (q (ReplayFast.packedGroup 6 0x21493f811716654f0e02c83cea77b171c87553b78ab61574641804d185d4ece2c185aea7630164041515f836a06dc8af53af96ce108464c53ad88422d9a678ccf1190d150e2a185daa74b17e425346b78d6e14da69ecc870836322a678cc8b083a2d9a428cd3d03f5129e5f884a718291dd602a807c894f1dd4253885115aa33c402093a4a73f167c9cf8222a74f30041f08c0e99e300945648041007e2cac9d98b1b274e33c459d53a78ac21e7484c87bd233a2cbc1f0911890a3214458b511180b206dc0d98101055a2c7c2c88d0a90a3129c3ba8025022221449d38059222249ec5bd8c9505260ab46358591042e342c38283e32132333c0fd804d188549ee02c855707de49ea888c05902220094888840f199e013462181fb1a83350437f51118aae0fbc2c29110a74f4674088826f19da4e9c382871f058a0a4c64a8b6f226e3a7462f53a789f606d427884e909ee06dc84c81fb235242842078cc29a7b1bfc895927e90a304442538775004a21442b192150dfe44ac9d38d3d00b201f269ec563242a1bfc8958111004a01f4029840d1a794e9e2f984a6a4e749cc67283ff19d149ce1f483ed1a0534f65b9927719c921462538851094e06d40db90a119e317cc9e24cd3836e06cc156810090a317cc2068eba894f0d6c1a88851056a0a4c3ba81b70366129c678802519a62b24020803f16564ecc58d8561058a432c695d0990e3d334e13782c50e3e426420781fb19a601340208ad899a72b9c01f8c36894f0d6c1a8885105620ad41498775004a334c9d984a70ac6432c37d8721058a0d6c1a893af0569334e1ad835110a20ac415a877506920a340db81b319a633c608180f899a701240db81b521420a4c0128cd31a5634f4678826f058a1c8c6a0d12b00f933c659583e319e134f60db81b52142020436286c720d61c84162826f16562c3c2b0926723762cdc5a493b10cba2cea695cb45081e335a669c1b7036a428402c8cd319e322845974cd3881e330c450c5a50609129e01284fb09e213a427b93b31636044425382c50e4644ac03e805919a5214642888a117cd334e18291a8894f15fc2d285991876310c02c855707de129a623d17701012286450885118324ecc0fd86fb0e422bec0db81b302022d6a450c8a10eea214460c93b3004a2c6c564856321961bdc07f8c47163e31be02b9140988f2c6c2b18025219642643de8c471676166483f4c478b0216b41f791a3165d22864508b16975f06dc0d98d4091431dd4020885118324ecc0db81b3114207ec37d8721081e4f1457d8d4116d52bee14e810705892286020840f186d214660c81b7036a42843ba803f004a0d241ad828d11422bec5958ac90ac2214458f82230afe16649d68b3a95f7103c1378ae715f6316c11185a50b32330c66783ef14512bee14d8a22914300fc0db81b521420094450826f081e2b9c0888afb18b60a6c2c68057058a1c0c10b4afb836e06d4850822d199e160457d9147168345dc93f4afb87de468c66148a1807e06dc0da90a1004a2cac564856110a22c7c1168b3b0b024eb2428c1b703660a6c2c68057042e1c24895810106222c2a3bac34906b60a340da8351036e1dd45d781ed03ea428442888a100460ecc6238afb04de49cc5a28b2b165e2c7c9db82b105362cec11c8ac907c6231a57dc3b306b606c41a88b411a7a334c6788afb056231bc14d80b910692bee2c58033045608b457d8d2b02220f8c02c93c0988f30541a4835b051a06dc0da8baf03da008c45081f50eea0d4493982b127852ebe3ba834906b60a340da8351036e2ebc9de82b103de008c1d88c47278a4f1c5a293a7167617f45a886890cf62d343228b48a78f0ec49d2c40f17f5311e9d98b41274a311a9ded3b3036a06dc9da93c7278634f4623829b18de07bc01193a5a74a4ef469553c3a76a06dc0d98101036a06dc9dd81ef00460ec49e153c7a76a06dc0d98b45053a040458553b3a78e4ecc5a053c784d609bc62353bba7760a7414c8c72a77713ec27884e909ee2d8c14d8b84992b06dc0d981008eeb1dd45d7cc95164606d40db840f175e320a450cb23192a06d40db90a1081e320a428c1b5036e21423bac8a10baa1dd2685c1b70366040482882930206487a42ad0e90101214610781ed0a7e008a3bac34906b60a349dd88a11a1621449e2842b01ae17740da81b703664efc9e381ed0046215421387750dea07529e3c1b5036e4f2401193c710e54f2643893c78be609029e2d3c5081a102459553c59666103c66353bf836a06dc5bf93c500464efc45953c5915e4efe2168c0490a30d6c0da8351036e06cc15793b52786008c9df8850a78706cc42a93bf81ca2dac2078b0a9a1706dc0da8baf8762008c2a083c696ff04a482848a186920d6c14693bb036a06dc45080230a822dfc1e38cd296ff31bc0f68c471682152494586f701fe2dfc8488cf096ff06dc0d9859100ca2dfa450c34906b60a349dd8c6f168217740db81b307620ecc6698cf10066164403288a1188e09ac2b490cb175e1bda450cc6f076633c403285910762334c019853f036e06cc1078213114234ac11c8afb02220f8c04086c3175f03fc5bfd069042e452c5bf48a198de0ecc67880650b220ec4669803306b606a40d8835107c2156c5d78d0b0eaa1d7c1e0840b079e111c3878771084e035c14c82af106a) (ReplayFast.packedGroup 6 0x13c427484f7165e09ac8d444b9980a02ec5f884a7172612e457b8d178ae601041e34aff96f60a646354ac998560a645af44b997e22e4c1a8835b055e1b241a48ac9050e12e42a4889d04d6424461d44b9980a2fc45c9811506a20d6c15786c9017606d40db84b915fe008a689c94f0122288a623c1b5036e0ec4020802297270d441ad82af0d92301405d8bf1165e2c7c585810f05322bfc5bbd15f21212bfe57f842d12c12bfe048842d14651b263648c05083a2d6a573c41d16bd1b26573834906b62b241438c0501762fc42538aff15a22e4c5bb86c89757249405c895496ef06d40db804100462ddc457826b17cd2dde1a4835707ce0f9498f8c431a3e11dc23c826b1a662eac18182e711452b461ad835115a12bfe1e58b1f16362bfc59d85eb22212bfe2c88065036e06cc1f3927d0f7603fc8a5821695cf0d245648c0517e2129c278835109d20ec45738b2b163e2c6c1ee80650b2200e420d8b450bd617b459d91310f7a1eec84c80ff0f3a085c15d842f074614ac4804ae795ce0d241ad8ac9050e0ec40088c0501762fc49df840b15d709ac61b4ae7876230145758ae695ef2bdc2058c5a95ef0a642058b6a95d7102c20e8b6a95cf10745854ac9980a2c5c0db81b521421b262058bfa89730ecc60040bb86b60d440db81b315ce311c3648ce522d6343c05d82b1020210845b940bb95ce1b245778c4719ca016457f8bf120de2ccc05d8af706b606d41a481b703de2bac1438ebb04d612e41188cad1a262ddc01183b1198e0f8c5644b7780b22ddc02583e3198d344e6568ba51a8207da25ccebb04d633940f781b509e213dc0db88730046344c854908109722f3c68b849b1455344e75d826b19ca01641a48357195a2ddc939865d1a260bf46fcc2e314492dde1358081250a1b142b49099198e07dc5bb4aeb97e22b9c05d8c4715ee16648b5835b06a208b411193cd05691b265758aff17e202ec5738c4715ee129c21686c91bf2102c597907122211b265758aff085a2fc4573906f0176311c57b84a709f606d427884e909ee06dc85085eb22221b248d48cf504d6448c391912b27891b2627d84f109d213dc0db81b300b2106c20e8c4b170a09ac080808105261b22888d111165d2bfe0da81b70d9e42845664aeb988e2bac8b5841b15fd45ae5f884a701762b9c62385eb15ed448e0db81b315f60b148a58b6ea223106c5a25071883a44445854df9998617ac66e4ce199ae2dac3e98c5a99bb106c66b4af796762bdc6838ced20de01641f48027036a06dc0d9840b199e4284621826b01021b1c390841d22d62dea623c0bb212e303a61fc08121d245025c9c5eb094d2dde0258ba4961f015c8ba9140960b343c1fa8cd695e704b44a04ae781764e946074ad998e6317c2108b6295a30ac464a4acd804e00b45954ac98ad24a12367c02b004e2c6a05dc4a7017617bc367489ba33a226c1fd83ef27a5226e57583e115cd1b3e25380bb0b8e311c1ad81b5069206dc38f857321420a1c2ed40bb988e06d40db80bb0d9e428438fc71f07f61004663471f95de0fcc57346cf8176311c5f881b703661b3c5648aff15b22bbc1359255022a1bec3908afb058a2b34149813501ed1b3e201840107de41bc6818b331bf2343c75d8ce504d6495437d86ff0e4244ac162829b18c641c43ba8bce8177311c5f884a706b60d24568828715e6100c1fd83ef01762cdc58d8b2b165e00ac2b99295078642345878477279e2c2c5a4805324c102ee56e8c19211a1c7c05d8c3f0d9e2dda38fcc370d9e2daa05dd08d06920d5c2b990bd00960f0c23b830301762e4c5aa86cf84d649546958afa81770d6c1a8908d056a169c0d880bb04d62d7c14e80b9278e266a05dc111004e1c7c367909924aa2d7c04d8053053a02ec44d889f14aa051c355471f8222009c362871f0eea2bec1628b5720e24eea56ec4fb09e213a427b91a915ba33d2579cad117e22b2457f8ad915bb16042ae91e124a92b4662381b5036e428466e8ae707c20fdc5758af30766448c1ea9091160a2b442d2831515b933760db81b52142129c20183fb07de332c66b8cc30bf633841d991230d123372846c35b06a206dc0d98101211a0c129ecc6c500f94f5e2108b6aa7ab014c02a8b770e022d5a9e9d19d19854f1e8418240a75749dc09753a99986493461b4c47988e129c5f88ad5278e41bc9d593d3076606d40db81ed0aea42840118b2b004a012458793a90d8a44ac83587c3237645f48988b49168a160c2c385c7169a2c7c30790eaa7a706d40db8b2f27a2161402c90a11656490e01693c0a0df045c0888b32988f2b545f8906f188e044458b4c47894e17bc5f884fb09e213a427b8c4727a2490c8d4924719e9490e0138059249a02049218c4aa7a32c6c597924d80b24932623c4a70bde06d40db90a127a22cac5a28b2f005a45f402c8c46a7a306dc0da90a127a6335c67a858527a14f4e0db81b5214216045fd93d1804e44c43e1912b2737020402c8c00a0df2b542d384a70bde2fc42e6939b20a22fc41ad8351056a4f3c4b0906f27754f3e085811116154e6e0d9835b03620d440db84412122457c2d282b102024eec4dd8a33152609041028201150229641b7939aa79b04d482853cb95d62bfc20d8aeea79301943e34b41804e2d029d5cb1b00564eac2d853c7a38249fe013927ea78b)))) (q (q (ReplayFast.packedGroup 6 0x2ec03d8241043a01d425c80510d9e30540b88add01021b0c86686c52132005c6488c4316762dec5eb928b250a10843cf8ccf0ace34bc69b91c31a652b7605d800922462d5c6768b2f080233942f78adc95d743b40b880bb001230540d98aeb162e2bcc5ab8af716de2d445114b5787de0f8c85e8cce95e712e40b88aeb09f613c403d84e909ee2bcc9e98b1721da02ec02884b9036630cc940826b16a22dea58bd3af190d2bae03d93dc854717bc60a4171897202ec03d8c1500f201cc0b88241054604bc6298c46854701ec05d807902e209041a8807306b60abc0288009182a17bc85e82a318d630ac62a8b1f15d6316a151c0bb00a20a8c64c8d2f18962d1466b8aeb87f64a02151c6cf21da02ec02884b9162e1c24895808116ae0a8c5118b8315d60fec8374b8399220fec6414b178b1a450410b8aff85462d9a0b8c0bb00e601e403b8051097230540b885ef21362bfc64c8c8318aa2d9c6488b2307f6488257fcaff162e2e0c5bd8b6323722daa58bcb170d8644ac07f87c317121eac9158d2e971331ac639917d18b52bfe84d8acd16ae2bfc1fd8c5b178e1eac384912b0ee92bfe5ab8acd16762f5c6358aff17112d5e5bd83fb16d505c603d80bb00f20d44039835b055e01dc02884b9025e2f0c5ab817116f610045b94171993a10045e78b3318c6009c04d829902e1327659d8bd718d62bfc0138b89813605c60b886c30ee92d5e039807700f201445ab8b3b17ae2dec6358aff27692d5e03c807316ae4eec4b04b8796e62f3c5998c63162e009c04d8299274d2d5e00b8c150b8e15d400c859d0aa601cc03b807900a232745b18b571616161c013808122561f0c18a85ad171215643078b86993b01e458b86c301fe44dc5f54b17a3122c5a5e1c0bb00e601e403b8017182a31545b38c9116462f0c6458587004e10049119189193244ac2e3859d0f86102c18a8c8319421e848de8c9ca7bb30542f7812f18a5341e210841d1a5e17bc68353db8bde322a9e8c04527a12bbe8388aeea7a72dfc8d453d18aea0a0c1074d13995a344c2108d0ea79f41449e6c125017533f618a8cfca78f002401d80baa78b019c6458d1316cd4f0605d806700da33c29dfc66905fd4ed6013918901364e9e0b886c2a74b011c87c539f86b60d240d881b7019a03440228288a4fb04ac01d8096a4e706d40db81ef00f2008a872c56900721a9e87290ca8a6b0bcc241417183ce1b4407f821701ce14d40b886a6a43710746004c9580e632528f3c71f2782331a8bacc8b1a1e4504631516d86ee1a128b5d00b072d452e09a80fca24732441f78c86a22328cc07289e8a0e3344c6564d4180f2486a695c7430725347e38a87469a27107c66ec41d19e932b627d84f109d213dc5b98b8508362dba629c5ed09720d241a88c53129a309c1d1869d1289314e2f684f109d214aa623c1b3125a13ec1ad84f106a213a427b82b5128203945b38b73170a4eec20d807916dd30ce9e88b3a975f495469582c496a303944f048c78532288a0a6c29b22da4502003c0070299220e39a87a2906b12443ac44b981762fc458b810702222d6c0338ad4894f23c416088b2817712e4253834906b602ec41a803f050e17bc68b888317e20d4458b8c1916a20ad4158908d046633844634b51807e2f9c1358baf16b6041c14e8d12918f303c58b8be7248e3062456c8c7115a0f841fb8ce8918f330c66783eb199522b666e8cec906b129c25c85f9162e06dc0da8b5100460ecc25380bb0972345c4418bf106920d4446385ef0bf620d4117822b073e22b45758af704d6310c6198c5307c20e4447848ad8d9222b25bfcc4b08422d7a41ac35b03620d441588baf277620d405c93b4918f2c5c0db81b516a2008c1d984a7017612e468b888317e20d6c1a4835104be0a1c1158b7f118e330c2f782b119ae2ebc9eb4b7f8bde0ecc676835b06a20ac46978baf08422dea463c3b306b60d442f782b1175e4eec46383e118be2dbc67a91370e062bea5a8c4a7017612e468b8bf106b60d240d8835103da07bc14385ef0bf217ec1588baf27764ed4461883115d602e459d8b4516a20f841fb8689165e2cdc1ec8b4c910732b425c80bb17e20d6c1a48c4703da0a1c4388aeb110609ac5bf81ef163e0d449ca8b0b053221d2441c54903da42446a08882988f0d241ad80bb1a3e00fc1438cad188e2fc48388b1717f609ac92a86fb0e4228a49d3919d211a306457d8b5aa0e300fc5f34d1f836e06d468f80229a830f8461d4d1f8766311c4438ce1a74e2fea66ec3df1a3d32b66078c47a74a12e62538cdd19c212e42f58d06897312e466e859f010e02ec25c81ef188e3384663855b16662fc41ad81b5069206dc117822b050e350475d921521321ef46568023076633943e8c3e10fa132b675d8cad069206c41ab803d01222e9417d82e1135602cc4a84ce1817612e40f78c4717e206d40db8b1719c208cc11590710766024c0115071a0e2420c2058cc3186e1614850d1e724a9420e1f383f31985338684184b919ba177405d81ef188e08548508cc3083a3382850c40b162d420e25c939f19b941c62058cce99bb301405d84b903de311c841911108163374661506f967609ac6214d41966609ac75d4aeb95d62caa5facc0518022e4e20d8c188d93309c1c88bf4897312e456884b90d9249dc6004af789f6) (ReplayFast.packedGroup 6 0x13a42ad83b90b6605c41d980e700f60d6c1a882b102e6315464c8057164e0114120908d15fe28ca593c1b5036206dc87c802301a6040c0f6825f21ca30ba0b9c4fb277605cc0298b1b1647042c0404b1b8d8644ac07f87c322662e220b9cb6302e62c4e02b87c689f701ec06b905102e6040c093858118c6015c8f344e98b6605c41d980e700f249cc02184fb02062fc408584e920a22d52274caf30206169403c810b02e613a42c087c3227244ac233808320a24f52579c07923391b3e0858b7289f705c41d9927301ce011458580790b6601ec0d880850d8a426427d8cd305463aec3ce825f24b913ee03c835b06a213ec15a91a289f7035c274d17d02e713ec27884e909ee2e140b98d0e8b67039c2d980090d9e494a575cc370aba335c2c08ae7961616b2367c1b30206045c08690f716cd16ce0b883b324e616cc07381b1036e034c87c825f02061b3c3ce86ff2256020456ec05717d51b3e87c8103182a06dc0d880d305060ecc9398c2f1856015c04086c301fe1eac56e91328b6705c41d980e7182a06c40db802500561b3c939811701a6097c1418c2b0b66438456ecadd052632523aacc37173a15d49e8828304260bcc122417181ce30540b8875515ce0094016802b036206dc0698283233630da573c1b1036e2bac573810301992b9e5738aeb15e6016404086c5213230540d881b701a6097c141879d0bde3aea579cc15036206dc67290f9024e034c5b7825f0506014c61d80810df21e72573caeb022e2b9c362939a95cf045c0558c1509f606c427884e909ee06dc835909915e62fec069825f05061e7457391a895e7466c60a4aeb95d60114004825f018a2bcc84c879d17cd2bce57986c501052bce0db81b300b2015c0298c5f16de0ab407b4aeb808a010c02380ab036203440818aeb0d8a0212575d3a920d6156c5738ba1187609a48dd874d195233e43308ce895cf06a402c858501021b0c89590cd0f862c4c1e74755982a06c40db8c8700b21d5436780810d8a44ac84c87c315ce034c9db911895cf305412f82830f3a30ba367c1b1036e1b3a3aac059036206dc0818755004a03323aac103036206dc06681030b0a02ac0d481b1008e01146418c2f01a2097c3ce86f70dfe43343aa83cf086249020b8c0e702e2040c5738c871932016487c80250b0a02ac0d481b1008e01146418c2f0836034412f879d0dee1bfc866875515d52b9e08184fb09e213a427b810b022e2b9c5798b8521f200248284af38b0a06c457990f901a20094023804504be30dc2ae91f095e7161402c80ab035200b48be87bd0f7641ac8668aeba4820f3a573c1b119ea43e49d280d1004a0114661825f187645f484e879c82e3039c0b881ef15e62b9c67a858115d645f4585d2830f852bae60a81b5036e330c1d8804700462bac028924a95cf30540d881b700b2161404086c50d8644ac8359099219a1f0c1e78b0b16362b9c3ce8b1f84be034a589c58516252c6e2c280ab0352011c66b8b138ab6486491c4b0b982a108420d917d249a2c2c023804527512c2e0d881b715ba0334069812705063aea579c1ef182a06d40d881b7004a00b40158ae715d6108456e807100460ec424b93a895d713ec0d884f109d213dc0db849723512b9e0d881b7092e312a56ec1b1036e125c5af46cf804a1b3a0b9c12720a105c6073835b06a20ac40b88c87193210840b98b668d9f00ac61784978506034a0b9c1b31a7a049c07e417182e2039c60c8057036206dc8a0814d0e12097c8958081004a034a0b8c0e7182a06c40db8c5f249a30ac141804501a5039e60a80bb09720024028817101ce01c40b986cf092e2c7c013808122561f0c85e8b88892f02ec073807102e630540b886cf15ba01bc24b802716462cbc5898aeb168a4f241858559164e19245a444978b0e02ec02880090972305404086c3225603fc3e19133092e0a6c85e91311905125e05d80510b0e12e404086c3219a0d6c1a88071056201bc06b807b035206cc67a8bdd079e125c07e8135085649c256ec0bb00a212e46488b3b18d634bc0138c3e8d9f02ec0048add0d9e2d5c67646cf87de1b3a0b9cc150b8e02ec073806f00e205c40288009097217bc5798b0b02e62b9c1498b57097202ec028817101ce01c4037817316362cec58f8aeb0b0a44cc30780ff16921eec8de4b1b8176014425c802701021b0c07f80bb01ce01c40288c0f22662faa585c0bb01ce01c40b88017003212e403d8c150362154c2ba85d915ba090461989a1017228a2579c59b15e6317c67e8bca95e72bac0138af318d62f5c18a8d3695e70fbc9284aeb96262c7c18a8b4c95cf039c60a85ef00f606cc8a5417399da2cbc672802708024942073c17101ce05cc6768b6f165e1b3c8e091888da340744a3821912c11b3e1fd909b198505ce0b98c150d9e009c5858421083a2d142f78b328d9f02ec1f780510972494210ec5910f5105ce5bd8d071829039e0b880bb00a212e460a835b06a206cc87686cf15ba020436286c32132433457383ad043a0a4c15780750432039c6488c4316762dec5eb81e5250a09ac04d86ab0a6227840b983ce81cf12e405d80510d9e020436186d1219a16141e78aeb16be2c6c5de809b02ee039a575c4b924992b9e6768c8715ee1e7461d421d95d612e410e8ae7249a2dfa573cc150bde49345738eba843b)) (q (ReplayFast.packedGroup 6 0x156c3e544f1805615743e544e980ae44ca24bc55b20aa45421abc0390ad20f02151c06b210106de17381fc8353464410b40e780de061a05dc55b07ee1f1a028c0e715aa06a402880672799014660a8051036e02ec0368d1706a102ee9e380bb22be0a8c8cd909106ae33a467283f119850d5e1ab8ccb07ca331a1abc3df07ba340a1a8cbfb18160f7c60041b783524f1c0da81b7011202ec1518b5b180a0d4401183b324350d465f88b5b06a207bc9ca88c305322faa0d4c05106ae02ec25c81a900da305424b808d128d125e68b88ac83530d5c05d806d09e213dc028806909620d44035835b00ce0abc25c8c150bd606a49dd8497047225020d4c06d0351125e05d806d00ce0d44035835b055e12e49dd84e912c225941e68af686af4f1c87c43498ad200e436440518b66014403693c716ed05c604b819b047d01460738ad502e201446008c05083a4f3c5ad405182e24f1c3678c1506b60d241a88357036601ac03382af092e014462f8ce516de44dc14c810f0e0e1b443909083058a15cc89a87d92336097c57b8479041e084c11a82fe80a3019c5ad86cf02e2125c1a8806b06b6019c157806900a24f1c0d881b703661c7c88886d10116033425c471f875a30541f083e7198e318c5e785730fb2466c0f3913708f22ccc38291ad17491b46888808b203a258224bc06719e105c69e38171182a0d6c1a88d170546125c05d806b00ce0abc38f86d117e11c7e0338b5a8da301ac6708beb24060a6404589608d9f05c460746c9a3760b9c8fb45b381ce2b52274c4b906b60d244a7894104720a1a151c12b21f10a7e01c8569219506a66438c9900ce4eb20b8c5b5182a17ac2fb85f901ce05c405d829f035243e401d93ca853f2b4458b8ad106b60d4415880bb036a0d240db93cb277600ec1d1829f04761b2445e88c100450a7e0da81b710ea21e401141a9a79602ec1ad8351024a08cc15a822282e330542f585f90bee039c004817121f206a4035807115dd06a60d493c515c106a61ad835105624f2c03393bb06920d4404583a30cd21b245184171982a17ac1a885f901ce0d6c25c8ad500ce01ac15793c12776439c4b084e9085a343a073cc1501ce05c40d482a30bf242f414f44e9836603f48388cad0842339224bc10321f212e2151c3b302e249cc24b80bb182a039c03b81a9217a0a8c62d8bc107f2319c328866918f20c3c62b42a381ce2fc40d483b302e249cc24b84b9017601dc0398c1506a20d6c15785eb217a0a8c2cb93bb09e213dc27485b30ca612cc1e945b38b660fe45878cd68b672f4c1858cb089d312e403d834906a2198c334839f025a1b244af449781ce489c60a80e70bd606a460a919b0f562c1460283f5083e2daa0d4cc1501ce17e40d48c0109d22fc40b880e7182a0ecc939915b092e16cc828810315ba2fec0db81b1005a02043638721192a0a4c069825f058916ce1d9817124e616cc02b805316c516ce1d9817124e62fc40db81b5092e008c0f684e901ce30548ad85eb0b65125e27480e7182a456c1d9817124e62fc40d881b700a201cc2f584970b671b3c2d981b1036e312c66b8b1f21c916ce0d881b7163e053461590e518b513a60b88bf1035202ec25c84e900a20064672927300ee01cc5c344e98176006425c8bf102e23054073807b06b60d44274927300e60abc09789610bd64eea274c0bb00a212e40d48bf101ce3054597802701021b0c07f85eb00a233d48a08c5f00e241c20d4c171182a06a4151c02b005a06c40db90bd159a125c61b41a980b205c460a81b1036e1b4427481a9217a43e409380d30206097c1418b7f21ca16ca0d4c4e90da20f2c5f8817101ce0a8c6898c150e3e07bc05581b5036e06cc03890f70046040c1d88b9300b2020436190cd0d8a41ac0d48d0f198e3aec2c5856924720f3a38fc22d27a10a8e02c835b06a206cc15882a301fa040c04086c301fe1c7a151c3cb195a41c41518c628d9f045c3674755803243c2368c0590972020436180ff01762fc4073807b182a17ac3d58755079612e405d81b3025e1ea43688cac8f5730542fc80e68f530f2c56c93bb250d1d56038871f983245045f545b3a7ae335a27dc173225a1bfa0b8cc1501ce05c427485f917e913a607385eb18290a8e02b82150216020436180ff228233748ba429f853e0f8c1fa8ce4853f330c1f48cc684d315a413441738ad2484a0b8c009212e039e03d8c1506b60d44073817123362e0c60783ef07f61c7c66181730012009444d8cd7211a0ad45b5810b161e468c62d4173876630540d881b724e643e40698c5b024e097c141858716d630dc3d4802b202e1e720b8cc0f01ce01ec60a8171076605cc012802d005600a4939919b0ea905ce2d9817101ce30540b9829f09d20a8c60a83b324e6011c2f78cc689d3039c0b88173053e0ecc2749273008e01146418aeb0206042c8288b6a89d3039c0b885b302e60a7c60a919b18b613ec02b8c8316d6042c0408c8327762c6a14fcc15015606a40d881b70012014403c807301a643e41418103217a30dc0408c5b053e2daa0b9c5b302e2039c60a81b1036e0ee427481730012014403987ab0bde43e4069810304be0a0c04090e5185e2b2458d47ab99161eac631417389d216cc60a8173054717bc631805715fe161c1518d0b0f572dcc08588550f552bfe9ed8c1482e7) (q (ReplayFast.packedGroup 6 0xa8450488cf059138b63eb87e311a72c1462f48cf82b6315c1b586ed201240343a08681190e0e62164c36b138243948ba81d507321bb464386e11c5a051481242a182320dac15f87930e864034467815b0d020a8406c89ee85430dac15f87930e864034467815b0d020dfc08c86850d06186c5c9937905920d5430d85cd057e1e4c3a386d50e821f941b588d30c66456c84d84d50cde19c42f885b5051a088405582a1023e0c342048f5491a74b744f748cf857e1e4c3a186e102320dac46786cf2265233e15f87930e861b843a0900906d6233c0a290252105233e15f87930e8640341b587410d06186c81586810fca040c8ad84d5218504661bf811901ae454446788d321ca4d3480f80c1019213840ee918982fa4682872c36b138245d41cc8c87020e07fc71690e50b822dfc12386e9032e1f8c8afccf90ce1454608c80d706fe0dac15f87930e8640348a8815b203e13848088683069a4bd28a8c2bf0f261d0c37087410fca046406b836b22a2051481292b9271a277a08cc37f06d6457c0ad907d269a02ac8c48a970232321c0ff868105f62a4c3ef885508760eec3b485cd082904661b583990e821d1c3f286d52572046454c807b26f546269a680c9018202ac0ad836b057e1e4c3a18747201a1b5434186810232186c03d8b93033a07cc167817d1132008a8afc36b22be27048ba8399190e07fc87285c1048e38b40a28197204a19c437487e319f138b634087e10d7e38b28bac7430dc21b3a8afc36b057e1e4c3a186e1201a45440a2902519f21a142e687ab134d454615f87930e8640343a087e506fe0dac081868119f240ac17f834d22a2456e95c8a52a2a303540bf84d50346452e03380968d030dfc0ff8680a267265c06c89c0a24731548125117841618b41805111a70629f2878c9fd2706265a229c17908a543b621a83cd0849439e22186068d030bec18088550c36173434050e58b82436e0ff90c525ca089a862c5c103fe08fa861c1a7034201a404b508d899e1144892508383aa265a838d00d0d0941be8088045220d41a60da82cf204d417e1bb8f532049414631686709a0f03d4683502b8412057c180501da17e3dae94e8c6695bb0d5456e47318e621f8a7a9d04b234d38b636789c098ff082487d42a19ed631fc7a982a10e69324680880a11921088e03a82229a7b05540b280229a6f315c4fe4d33a0160752633c5d518cd34be22384de9a274e4c0ef4d0f8f261d0480490c084b70d541a3835b04b5342e1aa834705f9341e07980229a0705440114cfd85a218623e5c0290f9533e630d868299eb094c1bf904d056a481c14481ef014201c49cf81ff0412021c813854719e30b3c0114ced88123c72674c37f204e4104168855299cb0af438bc24b06ea175405a82770e2e1cfc6314ce18fbe1da46314cdd843203d41594cd7858228b2669c2b119960ad2181c15b0605096e820825b06c1333e15f82c114bd332e0388086998f07347fb8043220d330e1608c4a99630cac5234cada186378c76c81091c6532a68629109206932860898de2993b0b441b04c9981b2075264ac0dd01b62822648c1df202201bc07d4c8b8f7a42640fc4c87857e28e2641c06b043d31e60b481ce98e70afc3c94c6b81ba10c40904b338a062cca633c0b518c710c420b42778baa09da62fc74b072d316e30d848498af036c0ea4c558dc2314e3a1839898970dac85f8c478fc61d2c1cc47158e2a4daa621c2570b9530fe37a84de987705dc0e94c3786fe07fc42a83029867058c242461d8c3a1ec213bc0b504ed30be29c864098571cfc38b4c1597e21802607c3811fed302e1bf820b17eb094c1444bf18bca179c2a94beb95b24c9a5f3c03524c1125e201849697bb161c8a34bd7836247ca5e9c36b27312f3e02b808297970fb49d8485180622142130c36d04c12f1e2b491fa9787161490c4bc1845a48725dec3f321b51d461fb8750974b15dc1e14aeb8a062baa0dbc567036d2e862289366973b10bc20b477580521dd25c9c38125f92e261bf92fa970f100c8ea41f7806a07da5c2c03723e906be02e9068827b06bc09e470d875e1c32227c3af089d1abe0f486ae84a307a41284b8386e64e8a456c4db11592dfe1bb81be96f701b493e4b7780ca4a1a5b9c3f922a12dbe01b91ba96d70dd499f4b6787064a5a3cfc0630f3d2d8e1c390308f3306cc3cc4b5f86fa072a141c57505051d76026875c96b708e482f4b57809a445a5aad0090fca2d325a8c38727152d3634781d30c6605bc2594b498a0e13642944b45a136466c1434b339fee07340509078965f059c0e74b278fae1f8c80487e50e960754348829d0f252c7e1bb86e1201a40949a591a696370ddc8124b1786ce0b041c94b05a0121f9457fc1d315ef0c3c3474aef8d361442575c1690c5e120a570c383261d2b5656a85530cee0b448134add859e1f6256cc0c726992b5610d85e7209918460ad832906020bec30882cf0aa6179c3ec4ad196722cdc27e4acd869e0d0c1444ac98702072a003c09b005e001a461c511118342b434748bd897a40aa456c4e109d6226e317931090ab0d541a281ff05111f6615882b501424b9a3d5c37f065607fc96792fa8f53123c716471f81662732368c071044d1b3e05981be867b07fc12342a5867a0e4c18382a48d93178c5484283808a0a0c10945b3805a) (ReplayFast.packedGroup 6 0xad29a8d33f00ea0aba189c68f0626074a64ec67719394d2e021804506014cfe15a8225055d1c5e99f87169963002407d47178e2e0464658533f864e1c5a97dcffd252f0d9c1cc47178e2e4bec94b933e82d318bc2818168a4cb46ec93282faa67f4bec0aa87170d2a1a84667879314e14bee38b86a102322a3a8ddc2fb0af20bfa38bd1bb02aa0e9466791e70e2d1e4e8ea87928e2f05541d28ccf0e2e29c28ddc155074a333c8dd8a8e999f333c97d8a8e82d305a4967486f8bba21ba13ac0b50baa09d2993c7ef0d254c465c9834d26a14c3e11f824700d641fa97ec0b51bc51cfe39f8416a5f70afc15e8a70a5eb1f943474d3782be34da973c699073109ce1258272a59f13348075023a046469a94bc6950f69400e1c39002a50f1afc3f746ad8d5a020a7a9cf53270549ce1c39042a4a31ba4928527189ea139c240521b834e067426a8186823f10c408f46d3a0720e5a08fc0dd023d048e3698122990f321c52351f386fe08248f94b8986fe082490d45d7870e0e820c2c509030a078a0ddc0b3037505560aa832b24e505562eb8155070a04641a7834d06fe49cc0ff8b8905f6186c938504589da030405442a389aa12240d182a324c139061bb86ce82ab04649648cb106fe175c1a6927303fe0bec1a7903500860a245c4861b208a04649648a8f11fa240434689d302aa0304011807100d6091c2f580dd0bc63902938c1ff06fe056c93889d30dd20ddc3f186870b9a0a22939c1192592291a938c14502b62c6c4e9504582324b246588119259243145234cfd82b60672654c4550c7a18a467e45d7a08a046447e89011952175c5234ed19da20c3477845d784a60dfc0ff82890b9a01442eb526189aa12d2925c3e11b4141161939045195304649258ca9148d49761dd8fbc99530cac65452518fc61a1a925c327195149060ef806f202148ae1bf81650192071a911c7d724431f9495c4e298b6e154a654c119244207fc911837f073a2a3c8d18ca9048e166483f807100ea076c50c80d91ab238cc71c81111b8e48ec71b83e3156532a6911806b23ee488411991a306fe0e745478103156648ac50c8ca901b238e47218e3f1c6a0c3c1f58e29032238f2915ce9d23ee2a3c9c58ab90c76178c79a5223a18a48861bf839d148d211e95c8177108d0bc61788360a0d3186c834521d82de05dc0d184d515711a361bb85cd0d1a1a1a90dc03b050d486612982af209a035c2ee91f503a9484e15a9199055d480e035808695ab38146c681051c91175e60585d715a947ee123823f23ef01ac1134e9d80d63a728fad0070d21409e1c490269817176460551f381920a1a8f3c36b23cd31e62818c78a3cf1a641cc91d58e82470e3f292d68c73103434246378c6e18e435487c4a31f463c8d1821f00ea12d28ddc6991dc546e61b58682a35b035c10a82b283c30cb40f051a1869a32428c8c4d502fe06828bac62f02c60c028afc1ff0515081e31682070601456e62a86cea2a3454c36751338c660c62888d15318ad34de102830082330cb408c4611808e1202164c06700de067a150cc5f0fe1046634c82a10c2204641b581030592078488882c113fa170471680db25ba18cc31d8d3714f9444608181190c220a8416481e10d320dac1cc87410e8640243f2900d2572170462b868f144218cc69bc4d522bd07860ad81e1012608140d393790cba091a164c69906d6040c66b83990e821d0c804900d0592312c69b50f1891212d280fc629172507861c08389269a407c88381e0a1cb1d04837d00918ad2b761a68adc99f307d430d937885431a641504847a00e074a150c6110542211c160836b21ca1b7c37487e50fc64ae467c906f14f9439630882a1108e0b044da908986d61b3a423c36b07321d0c8068cf9108d420e1c480d4908f0dac1cc87430dc21d043f292b9108e41be34786330b8241a626a8670854318441504cf58dc20b04629486f8b821802423d11113bd0a8666b82a08c231a64308468183e633c2308c1190206211c0ad825306fe0dac67a81ff206a1a049bc828905f603243eb87e30ae2175c0f9834d0fca1d2c3088397160a4ae4437938b123133d61b58897113240ac4f78e2d0d0633d430d834d172533d60ad88970d0a1a0c2e6861b18162e4c1ac82d119e940ae1bf8389269a407c06080c909c2139c3cc906900453256348908903a9211e129837f06d632540ff9035051202ac2e685d70bb2014434287d70fc21f8c35f874b16fe0e5c4258847160a2b541c48996992b0dac4d39175192a0e5c3f486ed2572294c8158aff13dd40ae26a838902fe1a3c34886330bba12d4244904c99eb1a0444c868517e2173467a4f55a0962dfa64ad00d0dc22dfc342874781561734903468d8fc21afc36741218cf2095c1b041198d32046466781211896297a090c119199e0dac1cc8743201a040c09082c9192a333c1b583990e8240240ea87b513f90b261c0934d203e1384341861b17264de41a6906e82430464667836b07321d0c37087412012048464c90f0824303741648119199e0dac1cc87430dc204840a290250d1904861b583990e86403467c87410fca4ae43a386d50dc20484346c7b5136904862e093830d0a29f42e6817f09aa068c338807b0c660484346842b119f177430142c98232333c150c36b07321d0c3708a2d2706269a08cc6990232))))) (q (q (q (ReplayFast.packedGroup 6 0x43ea63cc38118f134f669e8ff6a8ef02aca3ac369037d51bea378fb307c63f2aa39c1f1051151c61f08da2a8df0fbc1fd8fa6a88351044f352e786d64b9aa20d441125951b62ba85daa8d74d2c88354698b9a0142902c4572409519ea3389ad057e26a2a33c2c1057a26e2a32d0bf125d518e84d83c3216a15dc18050ffa1fe0c72a30c871058221f2a22c38102ca011c0e34ca1a88a3282a2fc32d034d51761b583969f8705bc13d4d779aee3c5c782924d1d7522760f68fc29003227440282bb1001227616082bf1139516e19380d2a8b315d436c5205859e48122a1c5390a85515e151810b021e35daa2ac94714660afc520545390ea0aec43854519db63c547668f1f1c7a2ef477b4d038086340a7e1c1ef047936be7e18fd907de36baa27c00f01a5512e2b983c2a89300f4681404f82be013a6f5c10b020e3542089c1132892512c6f5544d82ee09eaa25c1051aed5126084810d1aa1511e036803f012d044e71d8dc702263562151ce3305463b6213dc27b03a550ee01f914aa86350eca185445a88a37ac0888d76a88b045408b8d5099433b646508d6ea887011c145544185822782513c2bd151924fe49f8a2699e341046788360a86327d450082bd1269289e5189431144d3d8614e82991ec124fea16893ea87f01bc03381a2988f0dac62391b8a87b24b44f382bf13c550eea1d89f1057e24baa1dc2bb058224c2375c5130dd60752a1cc0a10076033aa1bc43d125950d63da89f4a86704445875431857a2512a17c4e3028524fe49f8940a85b0b0415f8a22a8570dd452b52998baa0dd494c493f857624faa14d33122a630ea66bc015001205b2313c62719ad509e04a8132a84b0a340249300a6af0ddc370900d16fe1a140559356a8471cbc18c53f9a08e1a125d0c2cb27f11be62818ba089f700b427d40f781061be486540e781ee039aa10ca3f0642291a103c32b040d507e2818480a83b03240ac81c6a837378c6b781051c6532c60058cb0a833063c0ef46158016002407c40f78036005407b4213842601240d342d58c2a0b529fac0dd27e94ac61b792b0a82f0cd40d25415843e320c03a819ca82706ac0d689968f5f1ebc95c541186d60c84a07d03726554ba631792e8a81b05dc0a4540b8302019c0d24d138a12344a9d7c37b070a4eba597c5030706032459754098a1244ea176c36505d9501e0248286a80b0c84543540386d61a1231ec63d08aa12baa00cd8d1b1e0fac6c553ff8c7a18fc99653fd852e1cd29fdc4cd0c61184e2d08612a7f3092c1b686cca39b0df48e653f78c46287a9fac5e327a54fce1b886868e8b0b2c1cb8745063145468a88c56a7374e6c81253f184060a2a714c5bd1c514fbe19a93ed8b8209129f5c01b002a03ea9abc5cd051541661b7933120b24d5a9f4d0490e85185e30b845705a90ba60a282e885d70b2c17553e78bde0a2a30cc64d0c310c5e1658316852319cc14886748c33196430c53e58902120c31583c6a7c7317c348431786420c5a169c67705a60d829f0c01b001a033264ad0090fca325296ed3ad25b94f7e052828ca2b70da48ad53c1a04a469c0a293c0a7bb4cc4825932aa26744cc3384c5f86ee317a100c2010126091a9edd04b1c81317e3f487f12752317a9ebc1ed03de08fa9eac2030c614f4e2188426a79f0e1c9e6c37b074546061d69180a797136c0d153c784ce1cd213ac34704e94dce11f937304894f162cb8552a30301948c08b76a783186c9674ed3a7523b4a9ddc5dd0b9a18029d4c37727514dce01f9372829318ec88092b8828f051c0a486b4a76f094c81f8289008a4ed62b78210a75f094c82487e90dda32529d6c6330ce54ea6370900d204a0b948d3535782964d5a665c59919954e6e17391a6a70718ac33a533186de052c812530d82964cf2824c3770dc240345bf90490d094a7e3f2929ea4a3165432051ed8dc2409288fc04d23d943ce0bb831b261a074a67cc06701f5335e3158552962f0ddc9288b7e95bb0a34144804524191c5e00e800f01990c9e022804305f50a8e0868d6e84eb0ad4158807121ed07860098009019d055658286de823304640aa832b148e0c9c0aac2a30e2e09d40aa810302322b7458b81e113a52c5e1518155023229c49c186e50ed2319a56ec2a30232291a389d11b007e0bea13ac275063e1c4c0aa832b19ae2b7458b8a190d32312a58bc31f148e439458b4add82aa29c44fe836b21ca0e4a389c32704e9105620a929d217d0a8e38b837921e509d60aa93312752046450c871704ea0a8c168834d02b6046413a820711fa24040aa8a71269a1c5c9cd8bf11a6e2b72151c15b040e29c42ea8a1906ea23f4480838117260bec30d86290d0e1f5c8048bf1054509d608c815514e24d340ad810319ae447c0b781d30dda1c4c806827519f22daa9d4d331070243cc38b511f833a00ec88f8096a663055499890430e2e05541c29331823229c450c933113a54bae30d92ea99af335c52353a78bba035c15953a58d3240729d1ca71273f3dac5b5539b85a20d540f9861b120218b45f882b501ae0754376900d16d54e661508690a43b1a6448042a383aa074c06b816f02ee48741598ab904560a8a9cac1f103de0ac288dc2fb2376083a13cd11b04f14dee10d82b2a6cf18ec3495331a2224e0a124c7e5266206b480487e503aa0c4c06b87350492) (ReplayFast.packedGroup 6 0x2cec59f8dc900820f1c6e385551c3a380c2c28bdc9b9337a41f08de69b8f155c8cf8dc71bfe161c5ee4dc78b0a0f841f58de7094a38045eec70b226d2cfe6e683e107d6372c2528dce96771104068842b1676157459f8587165616b46e987bd04da42645ee4b3f8aba380c6ff826d0b0a427c5ee4b3b9676380c6e98dfb1656426c2ad8e149677155c59d8dff1b9a2cae02e8b2a9677371c2ab805f1bc22cae14c81a88587467c22080d11bc617cc2f785f523a62ce459d82c31bbe1614068842b0aba16b43de87bb0f8241ac84c90cd212a2f741368b3f1ba6017c1e78b2b007248e2595c50b165638547118041078a11642644bdd935e07e4865829f06de00d4955841285872ce470f8e1d1b9a37dc13685b112aa28a43df80dd045e1c84705839105852cee0358bdd09760fac1fb8b3b1c1d2f760358de907c22cac7088b3b80820f1c8ef8577045e19d259cc06b007e08ac04b4b2b965601046f34b2b89b20f146f344a5808213641e242bd888203446f18dc9088203442f985ef08561774252805916562ce42c28b3b021637c415e8de09677161402c807b01a22554492894706e6090484d9243082638543b6927b0dd200a40e042bd8aae2f740d487bb057a43347ae90ee967311042f98b3781a237ba595c3ef1bdd129622080d10be638346f4859d233a0f4c00980090a0a42cc5958b3d1676129471083f91f56384a252c51d09492cae1fd8403166e147426583c5165a2cac2524b378a0a384459c8b371f570f141e384751f3b15dc8074e0d888203442158e0d12aa24942ea84170eda1ba45c14e0d821637a493b8dc69b931104068913f1bd211040688de3088217d42f785f301a237bc1f7858508561774706810b1b9237c42ab85ad0f7643349e18f5d05820af46e382ad0fce2a226e4cdf102160fbc2c285dd0aae16b43dd90cd27863d746e482290fa6371a7aec9af27a606ac3b886e10eca1c3c0dd8413088e44e26e4c26d23a63722706c3ef249a251c4aa8e0d045217546fd4e0d87de01ec123909b0fce25cc706927b005a385c1c88e089c1b389c1c88e0c9eb31a6c3474f5186fa071a7a5c5930b3e09020d4c58703513d0e86085e30de64c9a758caef21720e5a743c0db086e1baa742c7430e923716370900d0ed6370e0de91a69b5b141c1c381de9b2300b42b083c081ef09b407b4d87805a161489791309b0b1214228818908fe138497b4a3da986361c6d646258b8228f2299c5330c4928f62ca8ea50012021c32586511f3a3a9451e804b00821914329804d0602011c01280091d0e17e42f9828b1d6236147428dc51b863644171826d14493a167a183ed00b23fc47c98e851c4a04445f34f439f0a3d7470f94331fad3a1e74383db03453a1e7438f431fa20fa47f14f4387da0ffc7e44e879b7636cc1f28dac9b0b36147a883ed1e9528f675280090b2a19443258a3d212235b67d88fc91f560fc47e84a3d9d4a35b401d85f9007e0a2c3228653007a0c04328848500123e743258eb11e863d6451e82e105c63a1a51eca3d144a09b47e04f599f263e141ef8f789d6316548484d6d8b2a3a9400486510c96530c6b690911b0d3a962dd864b0ca252fc8da8f9d298e35b46c3848907b63ac47ac830b1d493ac61fc8eb09b0f3eac1fc8fd09adb192c6d6922d0c96361c7ce83db061635b2a63c3c7298553160389232a987530c6dd83e31f79530e1ef83ed1b3d52fe328864b236a52fc79294c187be3c0a381c0650536450438182c29f633ec47de83dd1fc53ec61e583e51f613d0e7a18f50a97f165432583d71e2552f643e832110f545ee013917aa97700ac04054b980ae0202877c59121dd3e7632586531de13e667ce83df1f313ec67d883df1f913fce13681f89ec74d7c9734eb19d620c2c7b14d8b89fe11fa6c4cd8907be362a7f6c50525ed3f067f98fed08ca3f027dccfb91f7a19ec7da54b789fe11fca5ac4eb0a513d0e7a583df1e8552ce8c6850e9a270e1c689500f89fe132c80754b18a1a41948d354af89ba44128a9cb1b22a6074aa56cd33073552ae1b585130f461e943d687e5201a1d2c3478683072e18cc30d831f0ce152a61908394a94f035c1e58424a94b165c1e954a381ca4212997d32b0c464cbaa50c36f2049521ea4383fb07de3db2988c3252621431619590c4979700ac5e54d37865234da2ebc37d0bad114e0a98452969313fc5a441b7806a06da04fc065013d48f601c923c8fb34e543ec530387064c0a9cec09327391b4e1b486d285a706d416950afa15e1442a4fca4109822912a4ec47d05f5526e1ba8682a9330dcc0df54979c5a42faa4ad0bf1359524e9028909097a2412027c209009d41c61b59070a92313548395175865a45d2a47c0130012034a902c4c10986243a369c6d3037d412e0a89204a00b412c85f4b1f963e2dfc1aa9004a91b42fc4a9548b908e2a32a44c5a50aa5520e4238a6ea8371b7c37090090f4a075408785129bd7506c6f58d590222371a56acad51abf520c6af81111b9d515e8d284ae85470a8ca2b8d59022e38ea12ec25d0b95521e7b983e31ef918661688618a8e351bca38548586d242eaa38cd9728e236d26c7cd8f1b120f846c55483820e042c6ab54819182144aa3fc15b034d51f605a9298a8f7006c00680cea8e707b4a394c7f86fe0a2463f828ca8f3426c242534ba696)) (q (ReplayFast.packedGroup 6 0x8b460842f987de16c417c83ef0f8644ac02c8083004e49b458c42f98b660be2323c7d10b8b414c5ba42f98b8a336c1f7858500b20be432393c285f31d843af86cb0f86020c93f914700522cb466a8b9f05f20a0a323c48b0b8a336c04083ef00b2191c5e48b5719be455c66685b10f8644ac0418029031a2e7a5abc6770f6f168c320464789221e7c666864719bd17165fe83ef00b245e43e1912b1a7102065f68dd515ae020407f87bb0e0a41ac7d58e0b16ae426c2e2867705ea15e431884590f6e2dd62ad83fb22a91ede66684030f6d2d5e84d8e0b0cc2020407f87bb1f5617162c383230b55020602b8fab1c1602041fd83ef0656171230ecc8d226e450430e45c596ae17146424b57a28217146628fc119b117162e28b568c3b3444673927716e91716026835d06963ec2040cfab1c16171430e80810f6d18760168f628b8b3eac5c38fc90102171460f408180ae382c7d58b8717e61f0c895917b0f76450489b84e9052633645b68b2d0142187418a8bc900de1cfc662915d0206062c0408029173d1cfe33c8dd68c3b336433c8dd319bd17167d58b871f921ef483583230b0e079c1d591550c3a3eac5c38bf31f921f0c895802d2972045c02b917b09d20a548a085cf0e7e17127e4c32324d53d8e2ad867705ea15e431884590782414c9354b8797e6015c7d591411f922e1c6888e27822e494a6e3c5ad22ee52e25c3cfab0b623eac7058057226e3f246e3859b1fae13a414991c11fc60c548bd87bb219a43bc5c3848b06563eac70582371fe2389c5868f6309493fc65ea8f631629389e11b8dd509de0d4c8b3818b1c4e040c6488ca09c4f02040148e2717523d8e1418f629fc7346408b80849faf371c2cd859d226e2dc467f8ce7062a045c5e691c100de015c8bd8081166200a4050928917453f2602b91411f921f0c895917b1fae382c1ae834b0bde49b4146832b16ad2e1e2c39183170e455c5f1818b176d3f5e2bd8791168d3f262d88faa9f8319e41ae83530b3a49dc15785e89f6349b485e828c9f57382c11b8c109ec7199c3044f5d8cf219dc1d993c49c4f009c0148b109c1737549f64d3987f64922254c057076619e433b81ed1b8e154c2aa85791c4e34e470586410952161c18585af17922f845ea8f5d0f7934e671386771a72334469a8641005a020c25486c51a423d768358b729c4f19dc7138d3919a219041fc84a91a41389e33b840307f6337c6668e238952190270fc3ef07f6331270ec6991ec5385669083ef15e938067008ccd07e63412706ccb307d632aa705c30b17c538061fb83fd199137566ea8235045637665fb8bbb06162fb26eace0b07aa38046ea8e0b07b6376411a822b1bfe0fdc5fe4e0b9baa382c6ec4df79bee300a705ce0117fa38261f08c029c07380c1f383f31989380e67383e11991380601f857b078d37fe6348cb3061a34a26fdcdfb07c20fac6664dfb99d60fdc6624df787d630326eecd171a85376611c8c109bab08e46fd8dd51bb233ba6eacdfb0472375407f822b18da324c866806516ee43bc8a082931bba122c8a28d309bb337ec11c8dd501fe08d465a822b18da324c1858bd90cee37645be81af061a15fc7048d389bb308e411582351bf60ecc65a8c6d06162f6433c835d09f20d7c277835309ce07b46fb82b11bb237fc18686131a7137fe2ba86029bef0f6c6fb4dfb9baa433407f82350cf22fcc6fd8e030b0e44dc7008dff0cee13bc27a8bc516b20c345f18e0b179a12c403286412282166c5ef4e0b8b420c12700ce01178a382c1868be29c170f645e6806516ee43bc8a08293091645145ef4e018b0e19e46ffc06106160c5410b9141197232f41498dd29bf708ac2d887bd20d637ec2bf85871bfe2cda6fdcdd517e619dc6fd8e031bba38042d08e09895a1902700d0cd01fe450410b82930cee3804320859b1835380633c848b079e38026eec2351bb9380e1158bec9bff08ac1d986790cee07b46e3855318ba15e463b8b6f03122e5a6fdcdfb07b637fa700cdd319ed37fe1158c0300ca2fb26fecc6500ca339a6fdc22b046a37745f64df7846a48441d982390cf219dc0f6859d2676154a6eecbf71bb70c346124dd9825203f49c5928e9baf16742f44dd584721eec2d88c109ba7166c2f44dc78cf219dc0f683b10af6154a59dc3b30cf219dc0f68b3b0aa615fc2ce9131214a33626a8cd3f22fa335259dc5750af22cec2c390dd18ed2cee8a391bd1a852cde2c2858718c11cce68b8cf28993345c69144a598d2323c89b8b788647156c2ac8cda858716440d79017053d0af62f982bd08822cda15ec2bd088203446a8844101a2378c2f985ef0bea142c8cf82c31676019c2528dc70992389c7018e150ab6137419144c981a2371c03384a50aae132470f8e170b0a16b43de87bb20d6433439984dd1c491cce5c291831bae06246ee44c98aae03446e38067094a142c26e8de1064703442c385ad0f7a1eec3e0906b0e66425419184c91c1e38645c281951ba913268668587031e37b48c18dd8864703441d28ded1bca13241c8832314d64d1c4e64dc780ce12946e38dff07c237f26e3cb3f1bd20f846e34dc984da432a6e3c1910336376c1858e08967f2cfc1f083eb1c212cfe70783f71c31129684d8041078e0f148ef84a50aee13fc11f8195296a120a59dc2c3233e11040688de30bde) (q (ReplayFast.packedGroup 6 0x85c8778293091645142f18bb2911b12ec1e583ad0cf219dc27784f50c66123c18684af112622345cb90eb1766177c31b43238c6a16141d0802f010219dc0f6832316f2336c2d787bb219a460c5e48b5908d22e7c0c48ae922ae4f0c66f848b185e2b125bcc635074216cc2c2802f16f211942338b03176a06248638be10f7643348c14b7987422d6625d84f509ce11fc017808114911ac617a92710c61000e24780030d610e861d08c0c892b1a645bc43a1892a10ac01780810742148c34a8a4d0a1a1e8c3f28f590cfb1a8452043a18cfa00bc040834b06a60e84614869914812c2682d93f48f13111c3c44ac780b24612562c0ff0cf219dc44385530b46166c62e8cd90bc62dda33ec495184a195424a8bd91a4234a42c286491a4e3334690802f0cfa2ea4017808109ce13d492d82f308fe349c44aca490c4628ea33ec55b1589125624a867d17fa2f640c98894958b41545b74ac18cf634ea44acc11005e163c2ad85a90f7643343cf8bba8cfb00bc04084ef079618cc27a84af0c76292a24acc0d092a18d65ec8c10892b2b1c2ad858f08560eb4017808122621ef43dd90cd0f3e19f45628bc503222b949e184950e721e8c287863519c632fc2fd85f50a4632dc65c88950b861ec233ec02f0b1e44c43dd90cd0f3e0c343e1912b16121a24614858f005e44c43e1912b0f7643343cf830d16121a24560842b075a17ec2918b590cf92b060c88bba8cfb00bc89887bd0ab602045608afd0cfa19645814b5980b2361a584cce3161217d460d4b09805e02046a58be518fa06443e98ca516122e345ac802d1645338e017808106960d4c34a869907422902563c02f01020d2c1a98ca7158e338c1cf8c851bfb0e445204b798d2e291a563cbd919a23334563858f08560eb401780810d2a17ec2fa852319aa33642ab91470f7a19f432c8cda8cfb170c30587b103d207ac33e889496b30164031805f16f22b3c0c88b589baf04a4a1d4d39809248ba441c34b06a60e7233ec67d1106143265acd4724b62eca5ecc0810ade00bc33c867703da2da644383a696cb2fb456bc29b1465165660d842116b900be2ca8b690102447c922802f1a722d948a78c0315ae0fb46064b69805e34e46018ad707c62ff25b2c34b09ce0d6427a862f277e120a2cac5951821226e70f8aed07c22ba22cacd39005e14d660183ef15ad082e86c8af107de339a017cd39010200fc017820b276a447c29a8cef1bf601ac0348bcd18c2066c1858caa8a6b0204105911f007e4ed4017806900d62ff41f083df1a42066c44d43a78b6a154a105c02f00d201ac00c8d390cf219dc0f6820b18c22f341d38cef0ade154c2ca831519fd0e9e01780691a722f340358c61061632ac0cd83a6841700bc034806b04160fac1f08b65063e2da4185834b06b22f5429a8bc896d30d2c1ac8c6918ba14d60cb853496cb0d2c1ac83a70336065c6538535a26a0bfa1d3cd3909ce13d46fd8e0d248a0e9c29a420b805e019c034806b041630442ca8593065a2d945ef842116b12d965ec8b6506162da25eccbd918b20c3c63d4bd988420c2c65c489b97b231b41858cb484170d4c1ae802f00ce01ac15780890032020433c867703da154c2b7820b1926410c49f402f807e34e4040835d069600bc1d8853f041e084444d927d051a375c6fd85f91a4233bc1ef8cd09baf0d2c1ac8e0b0cba304470483b117f9226e1a583591f62380c705865d041b33bc66883dd1a1100be040803f012e0d7427c834b06b200bc09b820d1136375c88f420d89f20d74040803f012e00bc09b801b1a720d2c1ac81ed1f62065c0cd8dfd264249941064dfd810200fc69c84f906ba025c01781371f62066c0cb8e03020619e433b834b06b207b405480eb1f564d3c38991bb04be154c6fe8bfd07ba300a6fecd09191a31946fe8593029a344209bd27d025202a2017c081007e025c69c867906ba13e433b834b09de0d4c273835909ea07b401181371ec6226c93e81291f560b5ca248143031e1c4c8dd933f051a154ca0a8d171bf600bc6758d21191e2b446668b7918d2164c7b080330136079c8c0402f805e31845988b71198a2e8c0f3805d0756119c003402f87be2cb45b68c5d190a2e7c017809b03ce0a648c0489b810234e427384f51f62447c44d92449f633ec47e48ceb07ba34127e4c3f107be339a7d8ccc519920f946664fab81020d741a5820d042215d41464f638322065c0a14d399a72426c5fe4dd7a26a382a69cc3b30cf213e41af84ef09ce07b46eb83fb1a72374c3098f6300ee01b45698adf062a2c1a7b1cdd707f607b469c8dd307ee0fcc7b18adf0cf20ecc27784e709f20d7c3098b0715ea0f5418a8ad29ec707b433b86790766154c2ce8dd301020d7427c835909ea00fca23820f04be3d8c0c881970336050c0119321015204a46328bd1061632ba7b1c1031a0a34940948b79191e31a4711c05d0299382e0cb819b05fd34e66eb83f707f6482403b807900da2b4c56f8af5062a34e45834dd79baa30425d6c1e705ae0eac1ae84f906b213d4094812b16fa2cf4054805d0046512409b8143175a001c0c884671a4137560f6856f1eb934e633b85a11c450be602a8d388103020489f82f91805374e33c86770766522217ccdd505f22b5a5c3c5e315191d7e20d8b010b3e19e420e85e9055a2b3a17cc2f90102) (ReplayFast.packedGroup 6 0x6a62d186708103460c5e2403386ee40ec8b6402f8836326a001d09b06be44fc040835f1baa000c019802f0646155c1cf8c8518ba015c0d487c705261cfc66c439f80661024040432388123342179c587022e371a040c08106be000c6ea8d2d006600bc7138c9681030d7c6ea83b3000600cc01780810cee07b49e8857505e64cb46e9859d0646102c59e8b47164a2c842ad8b12864707b41af85751ba63754001802f19a20c8c6428c5d00ae1ee217ad13f18e1000e019800305ea3754662839f081233ca1cfc0031baa3314019808127a2102c59842f585ea0d7a17cc66719d50bd6019808105f20e7c17a8afd15d24f442058aca85eb0bd41918c17076600cc04086790cee07b49e885750aa616742058b4686470ecc33c867703da335466c85750b3a154a17ac033005e02040f682f519aa4f442ba82f3165a374c642825f18ba045414d90e085eb1604019802f0102156c1ec85a90f7a41ac20584970e9a0bd4588925b0645125e04084f909de139c27a856485eb00bc2c080330ab616a43de906b081601b401f83b3010207b425b800105ea4f442ba8dd3164a02ec59042f58696139c5a182f5083e2e021ecc08107b206442448bbb17da0e8618a8c24873f0be401980811a5a33449e8840b16790be65fe840900650bd609280a121f6008c0a78ff680670bd4001803317b233ba019c2f51baa324c0198d31005e02041ae83530b260e84636403385ea37546038033076619e433b81ed0b3a154c2bc85f5158234d217acc070066000c01786790aae18d417a8cc519b20be42ce8ae90bd20a4c0d4859318b90bd631a82f50006300c17c861316010be68cf8c1a85eb18d4603803300060be467b839f05ea33ec33d85f51a010e7e0018cf7005e02041a58353195617d4644839f1bfa340217cc635180e00cc2ab802f01020be417a84a91a8e0eac2ab848918ea079c2c384971a4a19546a485cf0c6d12a633c859d0bd20a4c2c9802f17da06a602b81a885f318d417c86130b4e020465c86470e0212245ef8c75061e12a2323c5a50b4231d41868d4885f318d4603802f01021efc2c38583111a41ac2d887c32256191c6348d2905f246945ea488d805e471a3dfc033005e1efc83587bd228d1efe0198557005e16b43e1912b0c8e184c6924647805e00b45b9874d179e307c04081ed0af2496c32342f5810219dc2bc925b05e91d3e14d84e88d630a4c14d8d4115bd18d6040802f0c6a0d7a323cdd3172d18d61ae83530bba178c89f82b114650d7e0018c028067000c0198cc519e602049e88b310bf233bc64485ef19ee0d7c576945904be00bc8be87bf0e422bec6eb8b7086bf17e4677802f06be45f42f78cf686bf02049e88b31005e2d02019c02f010219e433b81ed076637541af8cd11a5a4f442ba8b3d1ba6154c649803318da15fc2ce8d31053618d457c803f00da511c5d682108c6b044402b921e86bf0d7c309d13f1f8117168df84b686bf0d7c017808106ba0d4c0f68cd519b232142ba8dd318ba0e861588ad686bf00bc0f6835f1aa215d46e98b3a86bf0ecc33c84f906be13bc27381ed0742326c64b85750c26328c2fd868919490e863de906b076600bc040867909f20d7c27784e703da0e8469f93d10aea2d1c6e98613006631d46a4831517be0f54692874d096e32d21d0c3a10b27020424443a186ba0d4c158802f01022d9217ac6610d610bce33c946c80072ff41d084090b2615bc1d0856105e600dc0a282f5005e02042e2800308b249c41e0874f0eae433436593b115e206443288bd10f3e3462001c6770c62197432282d71a0a346423380028b8b051427384f5090e2b1468a45938742173417982f5005e164c2c2913908ce11ac30484091a0a196468a459387420bd41dfc4091a110e8617982f5005e02041a5835303da0e846868575191a0efc68485852272119c2358d051a2a198432c8635195d0efe33c867716d10e861798145005e02040f683a124e20efc2bc85930b8a119c52445c58cf219dc5b48d208b27020427c84ef09ce13d42c291930816159669193d115a10efe1798145074249c401780811492119c2358d2687430bcc017808107420efc2058b1108d629221dfc02f01020d2c1a986610cb2102c1df8cb71a8a164c64b43bf805e02041a5835327a22ca45a9859316490e86040802f085e135c52642f39126102c44983a1077e1024040925b161a159433c85c51a720bcc29c8575252634b412f8c9717861efc390841b1a7e10c48b485e88b8b020492d8b11161a116444685c515fa191c69645c5805e02049e88acb0b8a2cf2588c0811a864f445a545658ab6159469a4b0d810201240b193b48b8b17148bc4ac59492119433d8d050cc634721dfc3bf11270bd460346359a3a164e1cf8dfc877f0e84204840b077e02042b7802f0cf219dc0f6863527a2106c69f8593110e154a31acb430bd6106c5a343bf88161024040802f0c6a29241df888d11262cf456580590fa21f0c218926291270204449488d810206244498b29162a0c2c20d888d16421f4c5a34893a7a2305a446c41d161918d6040925b005e34e41798575112a350a1d0c2f5174e0204204840b06472ec49e88b1085eb00bc0408677074212ec31a8585064615e492d92710c620bd45fe855b218e464c3dd8b9b01fe43348c18b8f111a2edc8d28b9700ca)))) (q (q (ReplayFast.packedGroup 6 0x3c4a5b9c50716cb14042944b3f829a0ecc59f8ee707622d661ef8ee4967f0e441d88b3f07be3b5259fc3b31dad1fce0a687f310f30ecc1ef83f11e091fce1d983b11ada053443987f30a3e05341d983b1031e065432f8653096a121429688248fe71fcc1c88f6d07ca3dba439c3b3076221cc7d483fd1f4921ce1f583e51f5d1fce1d983b11f320f947cb414d829a17045ac46b784da0a7a2a3c38927150ea62708ff6829b2cfc00880190a3e025c08183a90d6e2d6429f82110a8e0cb45b283dd029a1fcc5ac86b70be621e20a6c0110032147c04b810307521adc5ac853f04220cb45b283dd041e097c032814d10e63e7c2f98fa090e71adc00880190a3e025c081853f16b201941d4820f04be0534108832d16ca0f741868b7310e63a925b9cfe10be63fba5b2c53f0022083c2a3825f00320ec47cd80871eae01940a68fb7061a17ac2f88fbb0c8a3ee25acc3b11dee2cfc1f08f1e967f0ecc78346b787660ec435b8b591ef51ade00880190a3e025c1d983b11ef61adc09485f31c9210847c643a987663c1c1d883a9167e2d667c483e11ee12cfe1d483b10d6e006428f83b124fa17e47028f71081e3e2a35bcf8707ba3dc21d4c0110032147c04b83b307620ea435b85f90bee35b4439d3150d2e226235bc3b11e3e0f8477b43a98032147c1d883a90d6e49f4145887307660ec45ac83e1167e09bc7da4b599e9a09b47f343a9875217cc5ac83dd1e292d6600880190a3e025c1d88fad08724c5444c47f3810e3d7a35bc6b71f5a0f847ec46b787ce0f747d943a98022006428f809707521804301842b24fa0a2c43986b70882226235bc69526d90ea63f983a9076221e4302869f0cae1994325889916b21adc21c8fac8d6f162c1ee8ebb1fb63f7c7cf8fe1007215a42e192250c161ada5accfdd07ba3eda43cc0110032147c04b85470252021c15988791ec2178c72e473f8e7e3dc2453d18d08dd2236a3783ed08060fe47d4488b87be0fac6cc4825a40a246425f89128a430f345c3451f8762147c29083ed07be35ca2c9c3f71b49148628f852107660ec41fc8ef28a430ecc6ba451f87660ec477b8f0707c635e228ec4d5224d146e1c490108a2f106c79a43b586a2110440b85010a2e00641da83b70a3613f42c985071c8a036c430435187660ec41a8451987660ec4291888b06a3209428f851906a230041ee851c8a3f0ecc60183e107ba2da46084519911a20941da83b70a36148428c851f09f914861d98b5916d20f0228dc3b5076e146c29084fc911b20941d98f1316960f7c28e8f24904b22341d983b117fa3c0c7798bfb07ca209477b488b8a46151c1d983b116ca2da44458ef31df20fbc1f58d731dee066c0c88ee51d160c2c76492030762222c1d98ef30a462d945b48ef907d62de428a87a50dc22c6c1f78d731dee2dcc806916d234e186c0cd8ee503223a2c1858ec905ca05141158ed526ae0c0413788a696f3222c1d883b31de6148c5b28b691df20fbc6b98b790ea62e0604a889896f3222c1d883b31de6148c5b28b691df20fac77b93dd09b6244a5b9c88b07620ecc779852316ca2da477c83eb1dee0fbc6b98ef516fe379c37086e902561e943f181970a2a469c732819b0ea60b94772488b8a462d945b4888b07c60f7c1f08f171e3e35ec0cd8eed16e602ac0958b7f032e1b843748e6b0f4a1f8c28a91a705ca1d4a5b9c52311160f845b28b691e2e3cbc6f7840f0bf63c9a445c52307662d945b48f091e260fec6ba83f71e0e0ecc32686670cb23c447738f0f16e6065c26d8e6708d6222a5b9c60b07662dcc75c822b1d960ecc0c8830b1d192dce1d9803905c6489437e87cd22de065c7334b6987662da478285fd1e252da65b483e307be2dcc7928d810c4a19a479d8ef103220c3c74b4b7396d20f7c33185fd1e292da61d88f030bfa3bd25b2c52307660ec45a58b530cc62d6477983e51ded2d661f883dd1e0d2d4e1d983b116a63bcc1f38ef896a70f741f98f0896970ecc1d88f0307ba3c4a5a0c3fb24952cee8028b8296532c447204b1783d207ac366446188c21ce228ec51d180a301c4128f1c962302cc95a488d95f622341d8851b0a422ff45fd902c95f70ec477a48258a3e14648164753904a0464475452395f6242c2918b110ea62c563d28b13885e144a588c52307623bdc58887a50dc240345bf840f22d92c4657d851112152bee291931515f52c3630d814520bd2bee40b852306ee06e400883b1003e02cc36780cd0dd21f8c8d3861b15f6241434f8e171126389257dc3b1076e362a291c4dd0a4612ec0d5890b0a221e94387844709b62412291c4bb03562424268890b0a221e94370900d1636469c3878463099e241228ec523184e145e29185170a3a30a48164ad7a4421e8a562c5cd01562b067aa916c91271194233905e911b0ec478147bf81562c5a3a9d00d0dc20ec48d38b1b0c360514234848512091cfe1f18f7a81ef158c07b46a79f22126c750464780aa191a32ac05900561a9a323c02b010518de44e887c8c6b11ac5b782e50ea516a61be92bc8b27140487b85798a0e14a22b2cedb1af2042c71e4527a90e363a1e0c3c11e3e3c541f38f06896f12dc74684931e2112de248848f1d2912a620e8e42892f158c6e443d989b612121e0c39f1e2e0fac782439f87fa0f94784435f89fe149a191c0390781) (ReplayFast.packedGroup 6 0x1e8c0a6801f00220d4434d83b3107e064c288882d09761ffa1d9c351003e240400843b187660d4400f80110fca3d6431990090762074c0b79261035a1a6c0a68909092612648e843b1876e21840a6c3b7029a135426d88450f46226443483b70762219244cc351003e004442287a30d36213e3d6874b06d62c141cb4845829a136c26a801f00220d4434d882c90770b0494b43b7876e22641a84519886e42ea1dbc83b076e007c0088697105a1e8c3f28519108920ee42784bb003e00441db86970a221e8c3d287e5201a20ec48286670cb2198c48988f1121e4cac95c88e291e3007c810934d172613841a69011024e110a41dc01f00221a5c1db92b912110ec622383b307620eec1e68cc10e71129e3bf876686a34bc41a888f1029a137463e4351a5e20d4447c84d5094d0d46978883b032623d41a880111a3b12f45a548c1918214321a8d2f106a223c241dcd1d1075348683787a29a3b007c63e483ba5e220ea680d1c30f45338e57790b921a1337e078838920e933162f190ae997f0e249534cb98a12146a5a5c63b118524165a58904996b38ec78c84211e0932be1c2904c994b031c1434ca3a01a326e34b90be921f4ae44874c93992a405263ec697002131d635c86848b2b16546014c338d424732613c5e301ba4b42602c0031d7609b46464ba786ba2e9a600c3e70802364a5fdd047217d2f960ea810f07312f660018286803f137400f45a98d4216a25e8c09527dd2f2634d90b0978b142c221451b81e2146a5d9d3f90d212eb63709498974f000c1444b81a6fe4df25a9c37304de06fa48cc00306ba0d2c144491396a60ecc1d88ef51e0a0f8478b49058762241478143f187060fc2485c3ef1b29143e8e7850e92031a7428c47a78ed21e9a475c3cd084521ce34e91b89097402461d483b8a3220ea3a9c0870565153e06e93d28a7f194c30444718c5e136c61943f1818e40fa0c9c15d09b6064a1dbc3b3076e1354284887280334cc49838470802300643a9890107e2242c26d89130022212c90e8518802323ac00883b102b60eec73243f187e2242a00cc2d70ea62404008853f0a9e006444c84d51216244c31889190c4639b40c68bac9133136c00c47538d420e94198889883270ec41db941e8023064c5c0884f1216135448c83b3076200441e68ef28023213c008890b09b6244c978890107660ec423587530cba19645a98905174e0e442934ba79dce35c41f78eec802300444274b9787c635ea3a9c3b3076235f45d38f0e8327213c3a98011972e0b5c0c9853f00220ec426a84db0cc20cd448c890b12262eb4108846b05ce3ada5cbc32d11d51d4e4278b9703221d4c42784db1226242c26a89190a7e153c16b86310c462eb61d983b11d263bfc78783e109363cac3288f36974f0f8c77f4b9792164bc448083b307621d4c1908d711dca0f8c7734b8f8666069a5c6c371281d2da681c9024967f10bc9b64afb870e4d0a482c3b31e262da41f08f2e91bb07fc18048b38f4a1d942084887863e19b243fd3d320b61b7a43cc7d72655213e0a6801925e223c2422d2b91089205e34a92e28033007c0a6881700321a744854817902e053446e4817803e05341d883b712161a7428c87ff107e21e4416890500431e94806932a8033006428c814d107d006619687ff0042006400883b715d60e040ad8817109e186c9bc8b93069a3fdc0d381a1269a13840c39011024a441c0ff8096909f1ffc8dc87e10ed620b6a4985108fff1ffc40bc01f029a242a3ffc14d0ffe205c19088dc902f0dac0a683b3076e205a3ffc36b029a0ecc1db87ff102f0e5c3a090090fca3d643199127096a05bc0e988608fff0dac28c88170d0a46e430d832d029a1ffc41f937903fe175445947ff865a14fc008882d02b64de48c8820f109e2b6458287ff0f4620a621e8512902f1f5c3f1874b072e1f941d983b7160a3d6431984af224e138481088289023103c23581c08a4742b428644a7829a23c21dac2390421033e21892d8803f1a7c0a6801f066a221a00fc14d102214b44788441102e033c00f8ffb107e02cc253401f8a5a1104008801f21f20334280852909de1a641da44a79ff620fc2918de307223792067c441102e004400f80cf1166129c97e481190221f9a42ec6310ce91a9e3538f7a904b14142584811829a0cc444347f3865e1f9a0a6d2f10299147e1c380d4829b0fc40a683b10a3e240426084c311f223d437c883b0d2e146228fc82507e221fc1f8882515f605341f583df0fe6147c1d9801900220ec41db801f0962110404b881102fe217407c80db0b82394257dc50510ff0f3447c487382fe12c2412c87f10e61fcc4128afa90ff21cc1f885c110fd2bee2fe83a490e70ec41d988731de521e60ae941e90e705341fb8b968fe7053443c83b3171a05341f28afa87e31fcc34a814d167e0f941f88b8f16d221ca5c7c14d167e0fac1f887f3076217f477c4b8d87623bca59fc3b107e20ecc77943f18fe61a540a683df07ee0fc41d98b691e11209628f823b10491fce0a687f3171e2e344128b3e973f0e4476b4b8d973e2e32412c51f00320654008818f012e05341d983b10cbe194c2208485096a20925cfc3f707be2e5e1d98f08971f053428f83b3167e08ec5c683df07ee3c225c6c3b307623be41f58ef2967f2cfc0a683b31e260ec4a604b79a982)) (q (ReplayFast.packedGroup 6 0x30a402f85b10c9600ba2d8c66318510e86331865705f2192c0c482d7005d04060018c8118620b8c64f402f802213d427784b30f9e0d4c0ef834b073a000c33c835d0cee17c42fb85fd0b7617042da8cd30512480c2a98755003a040471883a1005e32221d0c3a1297a316217cc00305f230d462782e51729129653188a31eba3ec217cd0d705c60b9c5cd42f5800621a46188b2504e2325a120c5990466480a073c00318a20b845db405f80be1994608405f80be2fcc0738c290cb6193c33388af0482100c17c8d2918d2184c2c18d250e161d3a120cc2900be2fcc001866501ce01ec12082f50bea0d741a982b11466129433e44c980ae52ea252c34b057628a42fd8ba681cf017c5f982f50cca30a407386130006196c32788af094a16c42648b4f18f61d7c62844c98c2622bc1ae83530562000c2c185ab0f7a132484c8905185913262c1835d0696000c14388af0c261ef43dd909901fe0c542fd886909921ac492a90cb168e00048a046b183ce000c6268c4f0536170c305889f0f6116c619a8b7a8993063c5ed44a5915e0d741a982b100062b7c1208b0716022c0c0f385870d62182c2d588770f7a1ec42fd85c315f9039e5f9805f05ea30a407384c90cb6199c45788f11bf62cdc0018041094a30f463085ab0f7a1eec84c80ff24aa44dc5988b710256441a252cb37000613e427784e709ea0fac6208c690b561ef43dd909901fe49545bb84a515a20a4c03385b0826f000c620826d026d13262e288f4826f13246fd40e797e6017c17a866518522cdc00184ef06a613d432d864f0cce22bc25788990f7a1eec84c80ff219a04dc5838c7b18a234a467f913716ee49548c18b8b05262d3c5f181291922039a09bc4f509de12bc09b84f509de12bc44c87bb0f3e318418a818f17991e7e866879f1212063c5ea4909891e0cd45254905a4aa2c8209bc00304822bb457a848f1495017e17a842b1852000c3278137227e241456d8b0715da07942ae8583075a23c432d866722322c0c57a87bd0f76182c24790cd0f620f3c02f85df25a12416614913f05f230a4327866700062fa46128c03181a15748ab9143276523c64788aec85f3100c1f782f891e30fac47841378c9e065409b819b184a30345c88bfd0b06464a47ac6671bf504de008822f032a01ac0f7835d09f20d6427a804123be063c09b8f48915f000c2ae8559189d226693585af0b0631ea17ac2f517e50836701820c8ebf495437dc58723c10efe47c8c1b1822491c58c42f5877e0bd402081950336139c27a91b08b6313bc1a98125115d0bd61df85c50cca30a400182f50aae22642d88ebb188a2b6c61e84011452180c120841d11ea2d822d8c0030df6082c51482410b621ef484c879d00562bc43af8aec920316148eb46fb9a1234b457c8cef022e158c32ac3e90ca9155e0018557233617b437d8ebb187a106c62646fb84d62cf459a8acb1662045c926455780061bec46381170aae3124696924d19e5155e4638117000609b46228c3d0802155c5858bc291eb19e42cf861d855a17a217ac3bf0cca30a400188990c3a231c17a8c4504da34b2463c00315b609b457e42f5985219941df88990c3a1bec0018401118e31242ae802b05e60bd2463c6fb0802000c2ab826d227e30b4595860324ee2d8237dcc051a191876001861d0df63aec578855d00561e7484c87bd0b56160c48246fb91321bec93b86028df718742e288990df644fc567800306ba0d4c12082af118e2b7a37dc401022e255430192770265187630e8899000631146848d2d15f2158c08b802b21961bec39082c50022011c2e2834b078e0f142a0853911ea2df403980a11666034a47ac293053231b403c907e8c3b226430e8d091a5a103459e461d913221a42e2861d11ea240456548f58802045c47a490190d2045447a840107fa23c2434c003120221a4624490184da09ac5a148f58c064eac4aa461d8796000c75d8af1166a044492a83510dee0a4c07f861d2346319230ec0570c3922662e286790ae6176a2e2c00306ba0d2c143919b174d0efe3328c11077e30a4001867911ea3aec66480390bda34442c089091132176c2b88d150b8a2402484c0031d76332401c825f0f3a42643de917d1c020fec0cd8af0920b193c68c49018cce341247ac3bf18522ff42f68c1b11ea23e60018be891eb16041f9855b0cf2475c3de9099053e097c2ed857110ca307a478c66715e922bea0c9108877f19946148003077e22bc32d857c915f334444c801119a2000c61c8cd504da158c664835d06960a2433c8677115e28a420686030aa63d2c59690eb225231745958b6c9133199c70043bf8cca30a400188990ac223c42be88f5077e102475d8c0500724ee247ac0110cf219dc2bf8553077e07bc2c3840918c923c632d8c2891c7158401c826d23e122666868d2d07e6196c0088d2d000619e433b857d1a8622642bf85870aa607bc63848998006312401c85c50cce348a332c665185121a61378b1c87430e845ef886917b500be0178c8c90d30a6c1368a2290cb00e483590990646188c0fe48618aee374a422c10706a120fe519801f13d120b61b481bf0dc2506c62947ff88a2132c23f43b798e6402c64c43b380220a3414480a121150ec61aa834705f50d461358bae8327004406190a6829b056c991401fa5ae401c86040118762) (q (ReplayFast.packedGroup 6 0xd4c15a80cb0b4e000c123819700be0d2c0018359000230a432c82fd05f21a7c008802f000244fc33b867903de154c25d85a70c0615cc996820d154e2cfc53140cb8b4e000c1238659115e0d2c2738129032e0be47fb85fb0b5615f45fa87bd0082426406582f503f22fa209bd13f23a630a42fa8c03180e10745ae410180820f12073c5830b023522000c101227e0002040c4a517d100060088175010204dc08081ef005e169c02f80030cf213e433b84ef09ce13d400091a90b0a039c0d481fd0b46154c3d0855505f244643dd90cd23064f0c5df818915b507f600884f509f2000c27784e72352039c0f786790cee12bc52586710aee43ac2a98c4d04361b220d4c10102ea000427a84f9000613bc27391a901ce017c0178081026e169c1a58359035218cc2578aa5293a19c20d4c011020205d400084f509f2000c27784e72352039c0178585075a017c040813703de085433c867706960d6462885a30aa61e842aa857305fa446462488d9154a1eec258816f230e2fd453190ff0ba20b3435440e78006122c2478b5718a10006008805f005e0404040813703de000c33c8677069613bc1ac84f50aba06a42bb847d0aa60bec2bf85a30b5e12bc3de909900022a940fe80350c762eda000c011005e157402f8101026e19dc33c81ef010206a42bb85530afe16bc3dd90cd0f7a426423e84f509de168c257861b02ea039c1219149091e0004525879d0436526c548824da3861f5a121ccab05c22e8a073c0e7197906a6008802f00be040404081ef0b4e19e433b82430ae606a42a9424380be00bc2ae8101026e169c1218cb719e6350c2c2911905c61ef43dd9099219a19c40fe8001079e122c5ab424380be00bc2ae8175026e090c1d382f90b0a44643dd87c3219a44ac8c18bf705c62f2c5f081891605090e00183590696017c17e802f026e169c338863304862e9c5314243826e30a413686a115364bec3474175810204dc017805f000613e427784e709ea3104659855d05b633ac88c87bd213243245d4847d1a4e15ac91281f900622b448cd8174810304dc080802f00be0204666913f000631042ae867719d62f1c88c82d70ad61ef4835909906460a7c22c86310ae205d6691826d191d020609b802f00be30a416d88f917fa05d465585850aba16cc88c919315ca1eec5cd8189219a02020bac55d02ea090c1d085b319f60e7401c855d0cee41ac84c8323053e07f422c82d70c6215c41268cf28743157433b8aed16062f1c88c82d70f7a41ac84c8323053e116431885710baa2bf2121c24318050e763de93b30c8633fa121d1f902ea157433b8585178e446416b87bd0f7641ac8668323230611641ce8bb50c8618c42b88242873b06245dd42dba27e0402121cbb117322edc2c188e2826f0404017839d1852017c01781010486186c001855905b631042b5913f19d616148f08ceb0b4e38540018c4103f204dc64742db8486186c001855908060fac1fe913f187a16c45768ce71a2e33cc2fa8cf70b021b743de909903f209361368c88848707bc1218cb31c1a32ec1fb8dd30aee329a121c24d048607bc16d83eb07ee17141d086130cfa374c3998dfa8cfb15dc2b88cd48c27377466d45c587ee0fac0f785c51ba619f42bb86131a8d19f63098cd88b8b004433c86771bf633ec67b857721d50e8616d83eb0006160489f8dfb19f630f423e8ba30dba427486442db9a4e0b6c1ced13f1bf50b6e0088003188215740f786790cee15dc23e8553175215fc8f1424d83de100c1f783fb1a4e33ac4308ccc848707bc57a8b0307d60fdc576886115d10406017805f073a040412682431966100c572424d95be100c634424384862bd41f583a115da0f6c1858ad28487100c1f78ceb1bfe0f6c1858bd4820300bc2d3805f00060e74121834b09ce0d6427a8881110a19f417e88af0ce228ec31982f902020dc435888950c3e11fc2e28a29049a000c61a826d252a32da126c00305c60b6c5618adb185a161c02b926b0f721ef434587b10fe2093439e46b1915e000c5818c4f18ee00ac9359177179d19f601785a700be000c1ce82430cfa290402f802f0b4e000c1ce82430c362fdc19081a7147605140ad905f134119f602f8882873b00bc02f839d1bb237dc5f68bf707b6376a1cec35300be0d2c1ce8003005e169c11f8a410cfa06246ec467d86d6017c001834b06b20bec51d82f90c3646e43f186658e9618de19083968b6315ac1f583a68ad732cc1718d26894b2fdc1718c1e874f33ec1718caa87432c1c572830d15bd00be6088c29005e198c33b8c2900be0e8432b80030cf20d741a584e709ea16c41d3856d0ad611fc14484a5191e327c0808ae3190a11941fc8aa2894b13d4273847f000618dc25286651882313c61c83f91129129627a84e708fe32ec25288948ccb19941368d2319aa350c1fc81748ccb28a451282e319b60fe4693463780062b9456d88c71bf22c0a1d3c6770cf216c41d0800306ba0d2c1a985f1074e4e542fb86a105121994a2986368ccb52f464043a7802219dc33c83a68b63004444e8e28894b32cc65383f915c90e86001834b06b20e82017cc1100be30a4001834b06b200bc1d0c65705f900be614805f182200bc33191b700220d2c33b83a1000619e41ae84e70bee17f42dd85b5051212940c4855305ea3fdc00e944e805f) (ReplayFast.packedGroup 6 0x4ae22a6c6210c3e14da2a4c87f109902c600b8adf11ce02c418f889881631a74058412389821442058c36903da2cec45788a2803b186c51140178aa2134c44e8551001e0cb40f684d30a0a122c56f81f1262a1a7c2968529112a138c38b84af0c6602c48198017003a03e438b842b06d207bc0f685491002153405981231bbe37b46f08de900561d622a6c7f91e862012091c0b3024606fa2a4c1ef056502c62a685490bd217cc2f7920727ae02c415e4ae183e207cc60c8c1b06c122760bf931511392a969ab86ec90f721ec438886586fe2a92058c0b10ff9154656f8865063e1a6400781ed154a2b8c30d8301028a2c6c370874325ce2b842a485510c812b8e0078699154a15242a88c470c822b86007837f068613740f781f1264a1a7c40086730a5a17cc1584aa583e607b417e8b0d05f5223e0a291ec90cb2b7c432800f154a0cac4474aa5801e2b7c1b481ed0d322a94975864c90cb1a641b48865072d2b7e3fa882a95b70e5c3a090090fca2a8a569c32115a30dac81d8682959f3b4479d4acb8b9a500a432d2210e8109be432826f1be12b0ea0187e3103f1d2c40f839684df09bc6ef826d1bc52a968118396954707549d38690946705bc24f4a23828a403a482c1ef03e20e2448249138e921dac414490f8bc603949a249098fd24b5a482c0f1055d23e60f881f306f651cca34836091eb111c00c48f186e2454246cc2bb0a81231e34f8b72913b141c00b801d235e077c1c480fa91133bf47798885884238da32dc16f0291003e3fa800f03da21ec44e88c710561a7c444865b1d8a3bc417088849113137434f8549002e3c949ee888916924aa4426888f0e161a3c839848f1e25231e44e87f5001e1a7c26e85010206005c00e8579109a03e406d8e44913b1fd434c8813a5de21f2404c321115d1fd619a887e8cb70cd4199887c801f003c99292ef101916c619a85b0801f4c940074541a3aa0e52007c6990cb61fe428384dd0fea150400780170d3e4ab440980970792225451e47f58cb61fe428384dd0a82154419a869f0b824ab442e465b8cb64c9440487f5118d207e18f887e9033025444e465b8cb64c943fac3211011196e26e865b264a3bac2a0800f112a3b9c40983c716b1196e1b593250e8640343a09009101230ec40f88d90fea140496086950cb64cac846881891b340343709331103213fc95486952781231e1b888c38d320e5a457d357249d226e31d90f2913321fc43d48958a92005c848488585c6417a292c4ff09ae1492441c4b71e0e3c8c24d8e8e91033a6c74c8f4490ff17049eb48778d9a34aa434c1051b0121961378ec104d63b7a137c27104de3ad2058c871016220aa430c2b505ea0aba41fc11912fd1f664458d928fab0ad49ca839c8f73004c00480cc8f4345ac0e9479f88e2426c8ba47998456480a35cc01300121ae23afc0b30da51d561c490308e6721fc367470b86d21fa43f787f10dc21bcc3a581bf03aa041c1cc46c9871203c40ed45d18712174235cc507074e03b40ee424d849a4caa067c1ad019d0c8e808924106451ac622b818309651aa61b5931907311a061b480b119ea526233ec6b9265519e634d88c28cef0cb40d0464d86d22da486846438a0e1e62313c5e32161184e15f91e6876f1a641db45d18a0e40c400881de8b8b1b848068b1b20521a0a2d8c095034d168ea5190c08033052c00c40438142010c0084595a022160e1a181cc8afb171c2ed456b80a62c8a2abc0732125043678d8e43021a35fa003cb1b000e2dfa2aac447093d154e95684d70fa914d609391068023004480945338022344a273c0111a7912960088680890f004467843bf8022340a1dac0110c4d0e9e0089188874300449ff439d8022341a1acc01119d1096e008825a86970044815432380222cca17cc0110fb10bd600893bc85b7004457042cd80224cb2121c01117e1088e0088c14841b00449c941fd802241da0e1c01120f106a600881c282eb0044990413780222faa073c01121e9032e00885528047004401140818252452a02fc5590a6646f2017c03f0769000602f802f000230a45f68bf7061a1934612402f805e169c02f800301ce091c06581370446167c0408a330bc6306a09bc02f0b4e017c00180e7048e020406584ef06a6087c03881e3107d039e04080cb005e44fc2d3806b01ce04dc0ba910b0b2905d61df8bf281cf01ac04a821e8103000c02f800118521964040802f01ce44fc0ba40e7985200bc0008659115e19342fa85fb01ce16ac3de909900062fcc5f48ff3182d05d660183e7180d032e008800118521964017913f0cf219dc06581a903fa43ac0ba8bf28417111c99741fd805e30a4000864d01ce017c1a58659115e000c1ac82fd0b561ef483581fd113628ec60f8bfd0c462dd44328ada83fb30a402f83530696000c1ac80010cb20bf41ae81fd05f211e402583c90a72334a0fec02f0a6a28ea0d4c01106a6032c1ac8001185219640f7835d09ea01ac0cb9199056a06a40c880410286459404b41a98696139c0358001032e017c17c800306b20bf4614802f227e169c27a8487035217ec1068a3a83530d2c01785a700060d74144860324fa0bd45328a6307762ff20bac5a700060d741a585ed0bea0a242be820b0aae28a2065c0111852017c01780010cee19e40f7821b0aa6193409b80e706ba)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x35fc0328f11244e467c7968f3505e61e7437b909901fe1ef444e917d1d2a0fdc9088f2285e7097c13594391be502ee0328f11013e35fc03681f5042a01741798df300762264081919f1e6a425c796817101763c8a44cc09f1afe0194788806d11323c6c5de88fda12e3cb244cc09f1afe0bcc6f9805d0532035c1dc80651e2208548cf812b1e6a0acc8a089610e0a426414f825f01a20eec4b186f923550bce02e809f1afe0194788928b0dee03fc8a081fba33e3cd204fc2f31e5a027c780802b00ca3c440fd87c5a44e390a0fdc10b03f50bce04f8f010ad200ac02b858707f6238c3e382f31e623cd4298c5ef1e35027e02b80651e22027c7968531228244dc79a92771c8514c601587052132495424b82179be6466c798409f8056015c04f87c51c860a642b586c50d86426407f8497042e3cc4298919b242a37ca3e2c0650e03489c788409f8e023c8c1ff809f1e351c060328f110b2e1c0474a84e9861619a477741fb853207ec24b8f3109d23cb42f585f91e6a3c6c1fa889889d3161c1fd84e901fe1f1211dc6691e4507ee02b86f70dfe03fc8959141226e15ac79a8f2d07ea06be2f98f1a813f019478892271c8645cc91d8deb1be609ac71181ae80cb027c03281fb1afe00ac1f483e31e363c0491d8df3022235fc2f98b0f1e6907ee03281fb1e020f7c791819b04763bba264d099244a0b0e32e8f3684770c2c0c88e9483f746dc04f4065813e01942648d7f04763c6c47e8f011a2e48ec7988df303f60b0c37b48fd813e13246bf83cb11fa2a940c78eee899313245728f1a899300ac04f841b022e3cd426486c521322b7a572c02b013e2b9437b8ae9892e2b9e2fc8f3095cb0194161c0ff228206be2f98f34813f0194796855d035e0b0c6bf802b05e60b6404f8f1a85873cb40d7859104763c6c8508ae4835f3cb42c881f5042a0fbc1f383e107d635fc78d8f011e460b0c572804102e2495403386f71c8603fc0d74ae59e5a07d410a8df3013e0fbc1f083eb1afe3c0479182c3007605c43dc81e124ae140c1c184791fed027e6f9855d0b2201946108ae51afe00ac3e280ff043a13a47218293024e028407d806f1d2a027c04147c58aba1f12572c55d238a2b8607f9217226e390a11dc591083a390c11d8f2d0aba2f0c85087bb242e37ca11dc41d1c86019c5708df30076485c09286f7247a3c048cd91df1e6208ec2b1849704da3bbc01a81f91cde0b8c571c47d1e6d2b8620591b71e012b7e24b85eb1e610b0e2c8812b025237cc721826b006206bc16187051e0242648db879d1e592b0e20d84211e3604a47214aa5831239bc1a491f91e6e197479148eda2e623f40348191012e3c8c11d818911da3bba47ec8fd0476066c7918919896a12dc52548fd9d2a23e61858eee91db47e473748d580da07d410a91731e5a025c2ae87c7047e063c0308e94915f390c038841b212e3c4244cc4c921d231ba2c0c581022e1004573488ba3063a5243dc1891cdd21962dd938290b3002484944158baa105241bc66f0c4a19d22c1c1dd03b613842c14831805a0fe493a481fa01a46e238bc3650e2d206656c93028aab12f42aa437986f22bea402c1b3204d1ffe1f6888a8e8b0fcc5a046dd80ae45ea358c5810db915be28486b0866f13fc3ff425b869e096a017c56f005d0a9619b82a48e2f0c843a245ed86de4e6a2a4c1ad25b1139e1c084e6862f1a64623430386ca0c5a13bc37504ed0b8634c8b2685b300c49424285865a4ba212dc35d04b507ce8ba875d08e102c635291cc80a34bc447c81f103da0144a399001070602c40f69473070620dc0f89001001e23f49ab87a50e2d02c60588adf03da2022028c54911f20a14028834303e207b414380ab0b9a07cc16c836b0d0a1f8c40f887485b30afc3fe836b158507ce0f881ed14462b0456f40518b9a07c40f6805114462b7c56080ab050e0dfc40480b080a31734028830307060b62028c1f303e20144000880506c20e0c41842d995be0da40d585cd03de07b48b680330fae1f8418f86bf10ca2c6c05882d905c21cd414a82971e7e17b479e4805900a20360598ac0850b23e4142881886071734028904103de2fb4614829b0bda2b82142c285015617345608837018e0c0c40648198b9a23e40f881ed050e0e0c41b93570f4a21ec406932511fa1c5e476867f8872144a2a4c8f90a92206442c81f103da203433f947320020e0c41b93570f4a003c41488fc8cff20340f881ed0b9a21ec14380ab0e2e0c0e67081f303da1a1433f83710c360c0c46a487b86c60e0c34293db106d206647c81ef195e226440c891890b307b40f88a23120a20dc42c81ef03da4d5c3f486ed154520662f68c288a9323e40f781ed0a92241457188af063e2064426887b154a317c55148af86d207b44574ae383da07c45118ade8a931524571480986d22022571c1ed15be0da40f781f10e2e0a2c14385cd06860ac415785dd0bd6035c571831f00652b8e9eb87330ff915261b5838328e617342a48e2d280515262e693970b9a152483887e88a930c7c0f781f10d22177415883890a91288e1c18ca491f31fd443848e783aa0a7434848a38596503244ec06122820c5479a42ed86420b2c176410986d252141cc81091a6522661c288f8912b0da4891487f86de1b3a400c69b21751fe62f782b2816302c446a45518d2e) (ReplayFast.packedGroup 6 0xfd405d807f1dde09a476194c51e3647fc05d8d7f0052021478040bb9e3635fc08b8ee080ff47fc6bf90a91d2a01540148f0107ea00ac737803700fe1b148358b6f007100ae0158f1b00523c042048f310bd63cd420f805f80523c042048f310bd622bc79a40318176390a015c02b1e46197479b85f91e62198c11b402b821e35fc0148f010056122c23d8f1107c617e479881ef096e01d491980311d86390c428805e821f00ac24581970f9e3c8c0c484b6821b00a478085f91dc21adc79840398cbe3cda015c0291e0247fc6bf802b00723c6c086808587ea04cc4a340398056390c018c10f010900ae8ff8d7f00523c0403887d324663b8479a8ec300563c6c91385f91e223cc41f180590b161adc86783ce80571f4c79a841b010900a60158d7f00623cb401482411d9d00a6770802900623cb40158d7f03123a5401c8ec303b348c447c40a78472075a015c0311e5a07e474a802b24523c42015c02900623cb40158ec31846012c0fc8e9517823b3c09f914f1e4607b461282111c8601bc02180111be6029c01387590916061c0ec8475248908460158ec300623cb401481f91d2a2f04767914f1e460fb4770821d02164a0c38441f9805200c4796914f00563b0c918807b02de06920b8c30b1d9d00ae0188f2d00563c4491681ae805700a40188f2d229e3c8c1f68059005605c474a80830d8a1b0c84c90cd2306162c79a8adf1dc105c60328ecf005200c4796914f1e4642a4777817115c507de02591b482e3159c0158bcb05c6497a07bce950086390a02fc0431be500c6014804b08fa3cdc2ac80f702e200c46bf81f71d8600ac91290990f7a017c98f8f310d623cd4108911903f108461f781f995e63c4202fc1f71d8603dc014847d1e6e00c46bf802b244a42643de86fd0f9a0b8c22c847900be100c79141f7805211f407b831f0b4e491423c8670806305c4014804b00623b0c2bd92450456058c108403183ee3c8c0b880f7005211f479b8559042e00a423e8f3705c648940fc80311be6466c11f8ee0842f42643de87b3010907de91f802882e33b3c014817108f249140ebc0651d8505c607b831f0b4e00a423e867081ef00a423e8f370ab23bbc07b8ec303da49140b8845908f208d41148f231dc235fc767840300ae49ac3e387bb0f821f0c79a80ff212a44ac89b86dd1c8637cc93b8043096e131a07bceef00ca3b3c0eb822f1afe00ac77081f70052062c74a8055250203dc10b41f783ae06bc1178d7f07de02120ebc0651d9e075c0fb8d7e846f19ec79d41f789e2122478841d7832a00a20d7c0651d9d05c62bd8d38805300a47704077a27e3b3a01ac7bd0d6100a6014909b1d8500a603b8e4300523cb473780350aba05c46bf81d71e6215cc0d787bd213249543ce8df304be011c29a857d1e36160479a41af9afe3cb40fb81af1e2107de01c88a11d9d075e6bf80391d9e3cb401a849721321ef40d788a11e2106be1f7890082e300e47678f2d035e42643de88a102e23c420d7d2550f3a47646f94077a1363b0c01c8ecf1cde00d403b8f31092e42643de80291e5a02140b8c55d0b0a16aa03bd09b1d8600e476780291e5a39bc01a8077053a3cd42cf82930ae60f1c004907e80ef00e476788451be601dc042d13f1e2101de2c2855d23363cc48f08496809b0c2c74a40299cde02147218ee102e23c448b98d7f0052042c9168ecf00723b0c0269097248a01dc22c8e9502720c2c3ba8eef0d8a08dc36d918b276905c60428e4302e2043c78d4171810a12a2087c5f30177108479a40859cde0214037806700e601c474a8d7f1e223b3c014883509d23c8a042c0851d8602ec86f8f228177425c7888ee1010a3b0c05d8d7f184648cc7678e6f0052015c25d8c25106a1d641f68e950916020c36180ff18de3cd40d7805701061b0c07f8b770526459c0ec81d70bd60134215810f046e069a087c0ff16ee0a4c8fe93b506fe043c8ae8c9127bd043e1bf813501d209f424340bb8976013411c802f2296491419691731e222b0c79a85f10c5e19ba042ce6f00ca3b3c77080851e3648ec9138df31e2202ec6bf82330082020205dc26b006a044402c8be700fa3cdc362909903ee197c777408580ca3b3c770856d010a3c8c8b88d7f022e47bc11880bb08ee0f0a05dce6f1afe3cdc5f38059033a458478840859cde019476780851dc202ec6bf823323bd02ee25d807b022e0ffc4a38231034d021605d8f231dc202146bf823322e61f4c28b8f10810b040c215803500f60ffc09a808523361b147989099092d02ee081842b1dc245c46bf8135233648b47988f110ac609b432a409f84763bba032cee100730194788809f1afe45cc796810f1c8649dc79a829b0072040c09283511be500e601c8f01013e35fc0328f11021e390c93b8f3501763c6c8b98f2d008201b40fa821502e223541fe8f22821f027c6bf80651e2200e478091731e5a02ec78d8299226e211408787071be61c848cd82c5047f09b479840bb813e35fc0328f1122e63cb42c3855d01762f7472140bb813e35fc0328f1100723c048b9804103ea08540408335047d00e604f8d7f0176390c1798f1b025200e2179c0bb1c86019478882f324ee3cd2179c0bb1c86027c6bf858d05e6102c6f9803b024a476c4768f2c85e70194788809f1afe01b41f988fc807302ec7218039013e)) (q (ReplayFast.packedGroup 6 0x88e0ea86ed0de21d9436a86bd0826046c1f18424843b045c8e580a8842f053c08b42118ab21f2a106c26704ca07f662a81be83f710dc31341f986ce20020f8c83f154d07be1c181cc83db0b2c99e41e7869a0ae20ecc63b0cf1075e26e8578838704ac01d806700ee43ea0d7c2391bad010e2ae85aa801f003c0214193801e1ae20bac00f0ba105c60078322827b003c1d94117801e064a087c00f0a65043600784e681ff003c1df40f7801e0ed2070c00f074d032e00783a08177003c1ce40a7801e0d2a04fc00f059902660078242810b003c1114083801e0832040c00f03f901fe00781c280f3003c0ba4077801e0b6a032c00f0195008e007802280c717344674061838e07241a1805f89c2077a028c3651001003e3fa800e802f141c5a484d90bfa0d7a007c06325e221f4007806110e1003e978887d00c6003c3fe80511895003e03192f110fa003c0f881ed002e20ac511887100be312a00bc1b900c64bc443e800f03da005c030889710e2017c94b8eb500a61d0c1388bac80c74bc434c887c80a30b04028400f909a003c44b806325e221f2031c69d00c221c434e836b1c5a326a030c36b03da097c02886a9073217343a1947326ae0e0c415400f801e204a02fc87110fa518415d87fd120a21d2007c00f26c6005a02ed37d17023f941fd8db280b34b84995405785961b32029c69d0d51013622884cb0965012672288691be900e62449456806f181c2e3860880631a7c960402b84121292014c30d002300c4777802b00523c040088f2d07c23c441fb8f2307f635fc0c88e95061601da018c0111e5a00a4780802b07f635fc1fb819b1e4500b61d481de805700c477087c322561eec07f80371e2200a4780802b1afe00b40088f2d0ad6390c93b83051e6a16943a78ece806f00a4780802b1afe00442d98f2c806300a478080111e5a156c88c85af1e220044796858700ed00ae01b802b032e39bc77080311e22004479680291e021f443de906b16de3cdc33086591dde49e479d402b9dc2004479680311e2216140158ecf045608bc7618eef007247a443d403984563b0c74a806300223cb42c280291e02238c61087d10f7a1eec8359099219a0d5c92a829f079e111c6f9825f225212a491b403780223cb40188f110b0a00ac76780291e023c8c01b822b045e3b0c77791f90fa239bc3dd8189219a222a01bcf2300223cb40188f110b0a00a478089190312464c737403180ee00ae0158f3100223cb40148f010ab63b840188f1127923cd429880111e5a00a4780855b17861eec2058ae11be500c677080370062390a01bc0291e020044796855b00ba1f1c0fd40319dc2004479680291e02156c93b8f350f8e45f403087bd1d2a41ac9088f23170a21ea015c0651d8607b40088f2d0b0e00a4780855b0b5a1ef43dd906b01fe103c6f9802b1e2200c411a8ee11dde44dc1858e431d2a010c0c88e6f0e9a3c8a018c0111e5a00a4780944716f6049478d8ee1177a390a015c0291e02004479685870ab616b42078df30f762b84770401180563b3c0eb80391e4619a40088d7f00723c8c0c88e95009239bc09c80291e0200dc0188eef0c6a0b0a024c0111afe00e479181911d2a00ac0ec8ece807300ac76780111afe45cc7888591005e0b5c01880291e0200e40348e9523061d6c36d914d03b239ba01cc0111afe00bc5ad803f006200e40148f01012e04dc9788471065a3b8477789a1148229241c88892806300e40088d7f00523c040188f2307be45cc7884039802235fc01580a71d9d00c60088d7f00623c440368597292100c60088d7f00a63b0c01f80291e020f7478d85f3010200c2008c0111dde00a4780802b1d9e012402b88310071012604f801180563b3c02b80291e0200b40248011225a1c22024c0291e0200ac76783e307f23c447919161009900460158ecf00ae00a4780802d21c60044788804924523a52024c02b02e100460158ecf00ae00a4780802d00221d843658082802300ac767830716ee0c2c0298ec321de004479885eb1e6a31bc770401180ae00a4780802d03ce364400886c5179d004674a81ed00523c041d58c21088e0ef43bb86bb09422e14737805900921aac04c80e10022390a02cc449027a137a029c1af005700a4780802b046608b41188d7f1d863b84777802d00a60f8c1fc8f111e46489c721831109921b12029c0531cde00a4780802b045a3b0c2b482331afe00b477081ef00be3c4402c82d91be601fc3629099092e01e47988f1b0bd6145a03fc0291e0200b42b5864701ed01e60148f01005608b47618ee1046635fc0168ae880bf00a4780802b046635fc01682311dde3b841168ec300f21b1436390990e42125c9128f311e6e195c2f58f3b1e6a0e44086802b1dc208cc78d80bb00be0a74163407980523c0401582331afe00b4770856b0f89014e0148f01005608cc6bf802d04623bbc770822d1d8605cc37f912b0622390c38083e3158d00ae77080791d86014c8ff8d7f00523c040158e6f0216390c9138f1107c6016427d834900723bba03cc05323fe35fc770810b298a390a029d1ff1afe00a4780802b1cde00dc7708ccb1c86014c3ab86cb0621014e03f8ae723fe35fc6658e4300a600ac73780291e0215849338f230cba3cdc5b78be707c63b0c7888079246501fe8ff8d7f00523c040158e6f1e36) (q (ReplayFast.packedGroup 6 0x56c0a78159028a08b423b886d11d2125c163862303161a5417685d711fd11de0ad814f02b205141d6855502de125c34b8476892f03a42c1441b845a106c48842cd845a0ebc1d684971222218c1668f51038e0184479838302de1a7445a849f20c642fa166c0c3017a0b342504497845a125c43684a9018602f425182cd11fd12a611683ab075e4d340e388e90706188c45c84a788da434c5b544a3845a0eac05580c3017a031c07088b90d921754468841918564daa24bc497075e0eb4250934d038e0e0c2518787093e05bc030885b10ae1a7416344a387560ebc3be900d08da188c46b88a50d3a42fa250c0ab018602f406382db01c21b24250440b8c76102a250c3ab090e22ac44f869d0f364b1c96b44878756121a16dc3ab10b6214c34e82da892f0eac7a880ab018602f406382cd10a6121e2ea84190ed21f7c64d42cd81c20b32171c1ad05c511e61d58349115508fe1168911047e23a2074c0ed01d2008a23bc3af10c64cbc42b44158d3a105223ac3ab08ea08fc3118bf92032307223ac3ab075e235c8d9814508de10dca594449871202ec0ed443b8d3223fa11fc3ab075e188c11f441b8c761a5c2054415875e06b48e8440b875e0eb424e86bb26c10efe1b58eb086f714443d3841286af1a548e643498baa106203fc07f22c505c61be838702e10b361c3805f23650b0e34d8396853f0eac1d78f51028a1a5c237918d0a1909b61d583af058508ee0a5846e845b0d2411d835703560dec11684bf059908b6116878704da217c6d6816f053d0dee11d8357035608b41de4357847609b41a483ab075e0dec0d683570ec61d9c3c2877f077e140405891b310be051425f846e877f09b41a483af075a20f441384bf146636b21abc3bf06ae09b41d58411082617540559291105e4f3c413437b877e0d5c13683ab07421d8c20884130b9a17540559291105e0dec204d1eb279908ee11d8409108608ec13680b110ce06b494880ab06ae0eac1d782b888130efc1ab826d04760eb40d5822d0ee2109421180d70bba178c465838520f64af21dfc6a304d90d5e21594af04d90b3631d835684db0d2411d826d075e0eb447788f7097e0efc42d863b093a1e1c35d87eb0d1e1a54204842b059a4e4441c440984da08ec47b83bf10b60d2447784bf075e0eb431d849d0d761fac9b3878b0d7a10942f180d70eaa22fa1dfc26d035a08ec47b834911de12fc171c17705c50e861d7873886af0ebc1d683a086930d5c136834911e620e4136823b11ee135c47783bf10b606b498a880f01b6102487643bf89ae231a1a4c3570d460d2428380b1255a21021a4c3570692218c5af882686931a8ca57842b077e14045af906d0692240a1dfc42b06ae0eb4205842501b60efa205c1ad081308b43b84357a5de0d5a1a4c38506910f3e27f83c38d3e075a1abc1ab04da0ebc26f86e91c820d5a1dec6ed18750d5e992880e8477134411d42c38826129c23742718d22107c0ea423b847614149ae826d11de140441c9315101e10ec1de423b8a0a08ec3518b6484770eac11d82710d463c9478192a921560f14797804108063602138c271047620f459d88b106ae0dec3528815257a309c46242718856441211dc5050d2a2d9411d82c316a21a541d793130fee1fec0d587390dbe09c45c192f910050efe22087f685872d441de82c3104d0ef61d58b28874f14049ae439d8156104a1abc6a325d90b8e1d783ad05c5007680686e1163600748d3404d8a0a0132191c4930d1d0c461e990930a7200241e342718622201a136c39d04da09c49b8907d01560eac34c832310be214c216841486470eac1d781ad0e6e1cec3f08769217e104c21688b084e30c8c1de827086470c8c413883d262a06b41d7873b0ed21c3c37687370e920eac3fb843b079d09c634c83af03560e9c1ab82710e6e1fbc57b43b38e9643421cec50704da13fc191935c85e70ebc179417587063fec0608ff7019205d2136c26d06461a7c34c83ab075a3ef47e883c50786002490442c787560ebc995862321a909b613683b3058e12fc1de850706461a7c5b9852909c610241ce83bf1041102642183bfa71a05fc1dad127096218fc18242c7877a205434f832316e614b441e842b058d0ece136832307664c5440d43b392060c8c1ce88c7108109b61d9826d10c6240c1919315076909b613683be879f0754209810725cd09b6136850110be12fc34f92c110cd0efe19183bd077e0f3c1d3c3a710bd0f3e0d583af0e7209c436f816f26623fd4844880b028a19da1dfc3af104e1fdc0d6870f0dda315a1dec32326290ed640d843b0587036c16143b38d3e0c8c1d4c6991e490e9e1ce87fa874308b492c439d88760b1a191c4d709a21a6434f83ab075a3c4c1918f0286af06b41d7834ba6ca51721a4c8c901ca4b54960890c864721641e2431181ca0b0a186c63b00210bce96292d685c708b43c3849e85b742fc2ea82d98fbe1da420c42cd8a0e140429542c787562c4484442c3875a421c0ea42b9a46a104a14fc3af075a18ec2514271835a0ebc26f86f503a509b634c836b048706b41d7870f048509a615f915a84871fa437687430d1e074c1878396847f4b0c3bb423b885614b211cc50925ed08de10185bd048d08d6832887283c702ec0f1423384960d9c43b4231a0121f94473422f8d2e20a2116c3af0e1d) (ReplayFast.packedGroup 6 0x43c48b870f0779043e0b88695045a028c11f891102ca21b40d683af021e23a498e932a821f08b40518849021e12ec1218119104505c611680a3047e24440b2886d035a043c25d83af02e21c3c3eb87e925c623fc1b5869926561a0c34788e90c3618cc196866e82e306b41d04165845a028c11f8911109207140b288ff04da07240e384e107060e0445c88e905b20c8405a88230a3605c4468426d828a08b4051823f1222212413b826d02b623a213bc22d014610ec0b2c0a3045a21240e2823f12220e1c7a8906109c240440ef813f06ae051411680a3109209b44748165053d071611680a3047e24444248277028a071416388ff070e408483688e90d2a09b2163c22d0146212413b81c5028a08fc48883ab075e4084474862308e64c6c1764277814608b442480ab047e244408784bb04ee138c27082d91172032406080e100be07741a68143058d0b6611683ab0baa10643b487df217e2dac34a862311d20de421d4277814608b442483ab1fee303c1c188e91172188c2ea82d916d508fe11680a31092140c13b91b311fe0c3c41181c90d3208fa187c22d014621242818277236623fc0e58383274a22e214fc22d075a035c05d829f11a109de051822d02ba2122051c0a304ee0c3c40b8277814609dc219883c84ef028c17188430a261e8c82d827701ae1f9405183af25ae1ce441981ad2106209a171cad70a250b6e0e5834327150b361b5869d17ca144a136c3ab075e188c99590d308e5028e08780a304da1304166907d26e202ac24388b0859b09b426084bd12050b260e59371068a0d0c06180bd05c509b6136833b121909b6261890681471a5c1d780a316be072c83e9371211a0d0c1b180ab0c364e2c34187d70e7206b416d40a38d2e043c25d80a304da05fc9c5938d00c20d0c1c4833f059201cc07d80a1039a138c89386330d1e1fa43f7900d0ed64cac414880a85931a5c1d783ad096a18cc34787e917fe1c3a163c0a1033e0b2401d802284db130c25d826d20421384271885f0d2e0ebc0d6870f0fd21bb45a6426d84da06b442f426d8d2e0ebc39c87d72656236a121c15b20964d3408b81810112067a030c061271a05640a780e881471a5c1d78903014623cc5a88863035a1ce43d1867e81471a5c1b580a30486218a051d38b067e0e2446f88c90642178c9cc40838a12114428181b103ba40442ca808306a6028a087c26d059a043c1638697075e474426a8c0886970e0c97943498d2e2cfa030c17f27164e34030834d068603b47fb942f022d0c962f1842f25a10b1e34b832511c20b1c1b8890d18ea175483e88b6867741f49b880ab090e22da192c697075e4744288833b0f4a31d480685cd0baa1a0c45b861b064a2b244864325864a051461b8890864b0eac1d788a70a21043e166826d021d08fe11680ab018e0efc1a4417186d61a6446c410fa5e208b448b810f11fe05c44368321067e23a20b8c22d122e043c0b887d706d61a640d6822d075e007c46884df217e1a1437a88b90b9a315c1f8882282e31a64582410f845a043c436817111fe06b41d78699069505c6116810f10da06b45af823f064a1354775410f845a043c5a888fe821f043c0a2822d0d320dac1cb87430efa05c40ae891082e30eac1d7846e821f08b408788ff02e2244434c836b058e0e5c47487430702046480681c710461a1406383bf8baa22e2087c50907560eb428f83871ea202840ef810f008e3bdc2558ef282e3142411683bf02e223fa1dfc503259e186c34c8ad0867f05fc26a815b0ced0c3e34e8838859b08b44248697059a20e4116884904da210c1d791d1035a2d4441342cd845a212420a882704da210c1d7867923a20efc0bf830f17710a7e2f192d70ee610a213bc3ad084909b6205826d045a1a5c424426d859a09b414f8277067e203c34e842f075614349b687a50836200a19fc3ab067e10f434b850d26da1e94455841b8eca0e0c9ac8412867f0ebc1d6869d15de0efc3d18785093a0c3c24f4277853e08b41d583af104623fc20d88b90baa02d416084190eda1da438c8277067e1cea20dc22d20fa24441168699058e0464474434987560b64a01429f84da08b41d58f5101560a7c4118349081310c42094349845a2d7c48883ab075e1d8c3b387e50efe11b430d862311d24c4434a92b8853f09b47a880ab075610bc2098765232d09b61d583af028a05640ae815b08120d2414f80ab038a09b420d843d08261d8c3b287390f4a06b4286835710c5106e136838d08e909b61168911086209b2204c15b02ba08b4204891111d223fc34c82c6881305740ad8159028a0eac1d7840911e61a748e883c517f110261d583af08de1df43d28697058e143421e880a853f0a7c1a4c15b02ba08b4411881b10161a5c163429f86fa056c0ae8145045a0eac1d7829f122223a423782c70c461dfc34a87dd16d64fcc45c85cd08110a7e83084e102ba0ebc21e8349053e06b4287429f853e218a1a4c38703be062c93442cd859a2d7c83e81cb26e20d141a180c3017a0b8c055822d07560ebc1a4886d117206b42ea87390ec610621a4c0ab075e12840d684150e721d8c23c42e388a603a407081da859b0b8c166814f02b205141d583af083611bc3bd87810f061e143b486c108ee02ac06384a30692214a251c0c7017a02ac07480e11e9e1284251847888ef)))) (q (q (ReplayFast.packedGroup 6 0x186c3119125156901be5589363153e140426e852b20fa01dc0f783c5156a188c1dd8e471eee01bc0e18557034a197c2934067823a285c033841388e62742033c11d142e137434f8ab101b64074537852b20fa01dc72583c500ce01cc51e411d89ba141c1c4901101ae10c4298869516e62d244e88ab506ee02cc55883bb08261db436b86e9023a4ac40e0807b153e0514a2f45318a62274434f80b316922ac47038ab50776495c7bc453182ea407453744a1894214c40a385338d32456a298c4a1015a051c2988613137d14c618784f1828e1a7c07e869909e1075e2808a8d09ba1a7c0eb852d1562132c2158b8727a633943b88a6f0eca41f40f78ab501560eec20944a1828e12844e88377151a2e1c06e8732894302b428081470d3e075c07e84cb1c650b7e87292e6815b14c42508533028e1a6448a836b052604649738aad0e821d0c3f286e1201a1a4499585e10bbe2afc29a89df03561a045bf8b1b234e02b416f80a30d5e1cd229ad07d198629f2299c5310942479c54c45318942147c0a3452b8706507228fc69d06d6146227dd0472655128697884c888f311e425044c989f6132228bc5130a1f419485f44fb9572051c0538a17087a1a5c28987a320de051a053c69710521e94370900d1c8242fc4e88a6f0706029c0e58a9f26562ad2278c4cb1c8913a63708b1e89cf17049f791870ce50fc61f88ab88997036c06e8a0689934bc420ac4151571131e34f8ee282eb14040ba44b7a3aa31ca051c0a30a99001e05180068957028c35644a981461ad2251c0a30ef112860518796893b028c3d8448781461e5223cc0a30d6511de05186aa88eb315c9ad8c6688e70ddc8a8446f8c0e16d4669446d8c464fca229cff916fd10ee0ea928d023510a692b90b50fb5106e2f0868b0b1e108a20cc697203910561f8814683f30b040fc440b8b82428a1f8c69703f62a321dfd3f50ee64b5a1dec69703f50ebe3db9372875b0b0421b81f887571a744898c728743186c2e687ab150904264168109070b041c08a86ea86c70b04513435787121d540ef817901750cee94e8b9c858f170486d8672828f051c34c897725de0b1a189c42f218203942f19084858f261434b814684930cb488b4147828e24ec1248985058e24a4187c50107850b1e0a3893b0492261434f84dd16923c944c0889327ba3c0c4b7832d28c509de1b392d705763ffa124c0a3103a0be4124897706d60d4c589842f0f461e945e488010fca40342ef85e10d1e21cca01860b0abe14dc39282c484932c4c3d187e525ae09244b2406398ea018c85742498b5209244ac892906260c3c350896512ee0cec3d283630f5909261248313125209dc163434581320ad2189c92906260d144bb82490a260d5c3d287ad12ca0d8e370900d0e96412458d91a721a20dfc172896e86af24a41bb81ab10022f2428982970f461e944a587350dc240349ab81ff1636469c16f896e86a710bc2f18bc8868b0c4c0a393cf12750c4e189895886770924289431392524b8c4bb824904ef0dcc40085130f4a1b848068276861f178c12490b085f342fc16cd06516250926219897c847f0aec6874147828e007c4b241c5835a0b620a3c147038a256412485a912ee252c11f896f06ea06b42e08e2d06420b2c995839715b60cd44c087410e86085426d87350e4e1c5c13082f58c66186c338423fa69225dc1ba9496838b051c11f896f06e209240e289771c5a4cac83e898084db136ca3c41c5838a4d4c4c2423f849208fc4a54249925209244bb836905ea2564129826d12de0be482493a90686434464a874085f31d0c31b42f5925209244bb8369035a0a7c80487e51c5a0c4c8b6820d0e6909b6136894a849324a41c28377275e2564124829f8dbe1f5c13bcb5322d9051e14f814704ee0bd44b7897705e61a7c4c242f592de25dc1b283990e821f9434885dd0e86403417a83830d52173430085c1276d0bd685f895885e70d941cc87410fca1a4480481d5083e1f2213bc5a9028d07161c28253192a07120a3c29f12de2074494836f04ee25dc1cc874120121f940e981d50d1e1a4402d858901460dbc1cc87430dc2311c3548b7f1636170c04d81470a9909de13b89850d4a3b8a13bc29f12de24a41798977112a311c9f182e504ee52b2179c6a11dc50a7e14f82f326c62612179d34912ee1f24973874104e340243f28270853f24a414f895905e64d244bb42f386e606b494b86a90e82083416cd0090fca0c4c39a42c78d4225da14fc37f269225dc1b493e9073109de20f948484db0dfc12981ff206a2b145fa41558da60554a3a423f870607fc5fa825323e640d40ad832906020bec1a682cf05a215c490c82f505f108b606b938c838b1e8c58941718dbe1e8c3eb8b7f0c72144a0b2c1ff267104be35093ce821f025409740a381460ddc051810f02e21ba40df8165075e4e443d2851303561cdc3f0863882e3028c0d583af09bd059634b810f82ca08b405192f111fe0da40d583af0e721b7c3a087d7234e1a1485f85cd117205c443690d1021e06fc81288d101560b9490388e882e308b497888ff01460ebc0d587390dbe422441187d702ca42fc45c87370fde1a442ee82f319be23420b2c22d25e210ea087c0a3045a4bc447f836903560ebc39c873709be1d043f786f511ce0e62051c3af045a028c0b2886d035a) (ReplayFast.packedGroup 6 0x2840288451099a05fc1da9127047218fc9509091002600242858443019a044a028c4370a16110c02842c38b6a17cc6694269a48a0a2a028c05127160e2425b405189aa4e342a380a100a205fc13484c30a2a3ab43d6874b09e20c54368854c84d309a41b289130a260b0c1c293a90f4901460bf836b00a22f2428982bf0bba1e8c3d687e50e961a3c1618633096a44fc2c08389209916061908a80876b05fc28483b48a4f18c43354269950609a44e34051900201441b489c4870b52ac63985c113350b3637690090e82149a084c109059a4f747428a0d070a0e62166c9c5059a2642084c9d50212286a2bec1c3139d15ee55789cd27ba2a6a2bcc1c3139913c618f84f08ae70204241456d8ada15cc1f08b968ae73c241fd8d748adb3bcc77c83ef1ae515367af830b1f3d0c5675684b51fc20c5489f8f5e839f0e0c11180e702b2073a255c321128505360ff90008143104c050854d029a12ac597853a8ad715a458944ab89560dac71685690a2610e44bd932b12d515a63d187ad160a1d2c161456386d62bbc2b18eb0829b0284016814d05e1159e111828c8a9b104c050897312d20dc421c85130f4a40342a686830c3642322b1cb050f45158649b84c3127112ae49c84ab1265156e4af842f0c4d155620f85128a9b25d499589688a7714ec37c454389c6482a29dd30b211914de170932a8a6b133411c42f1928225144a385e308662f22001c00305e114c69c0874512163e920f1c38903c512de0fd84b689e30dac16144cb818205ea15bc32903fe023415b42cda6561f5c3f087e320121dac3a582cc89930d9431b417b830205ea111c0c10445028674380a0898f144c42787a2896f29fc25b8a8a830714241c4901103be060c05d40a18142104c26a84c7141610f4a5585c113c9131e26a83830396131c26485c1086e52aa264d43713d600860108512898f285425bd32b20ca20a2050c4130706072c016814d014212dc0fd8a2e896f12dc51a84ab8642188c568445f887242da0bdc17b004511560728324883305ec0a781a0882748ac209441581ce0d82209c15b20964d34060802303020fc626a867685b7030405484e503dd02861d7852b271a13549c5834f07060b6c32791912816053c01180a101960a3216dc52b029a13549c6817f0a120b6c8c881a52816053c01180a103de138c8f284b0875f1354295938d02fe49842b7912700e6138c01180a103dd0b6e18f814d067e13549c5834f05b60e0c1d783f10c922b74893857108aa18c21f8c2cb087a0efc545862300b24cac6a692d30fae117c39c43af877e29fa0a6c4d50a564e340bf8509066a46440d2940b029e008c05081ef09c612c495084b2827b0e0c0a640fb82fe135419a81a501264e34a0581a127160d3c1a180fb0036028409e9035019650240b643a1a4660aca0fec36903f9088e064802283af3b1c25540a78f5a02161b2866480cf019c0a380a703ae4bbc11183a109ba1a7c2e0833506c6447433a86730c5a02142a18640874328ac1608a4486c7170419a911d0cea0ebc339422386c610520ebc0a725de075c053814707e20dac26e869f0742088c209841922a227b220cc69f09ba170419a86730c661062250c6990e161a3a20cc69921124a1c3474413932a269434c80db0b820cd496e42238742137434f80771ff614b4055842b043227b41118a4a8433086404693ee8743137434f8507005a0e245a487550a5a077c079842b01c208044d28a4f0742292a100c5c1066a08021f8c0a703ae051c1f88a1708261a7c26e8ffb0a5a02ac2158ab10447036c11143f18d3e13740168b490a5a274455a842b15620e861dd8b2883af051c03380a708320fc419a84dd0d3e170433a861b0ce618cc10081d70742142c250859b01fa132c2f4853b078e131c34c8a8d1e86285a263d05f1cc639843a88e528943170434f868d0c010fc634f84dd16920fc220cca45057e28da1f8c3350b8219cc1638675223a4f548fd43a193a20afc4df41d78d3e13740a381d716e613c21c2d41b070a2dfa053d2f1014d08be2e094aa814f029c0a384c906d608bc5108119155a315c80487410642230a117c1470992029c34e83a10d3a0dac4f6822f0f46234c3d6422982b62372053c067028e029c1f8822908320b044d981c314f9106655c8a6f13a21a5c9c442298712128420c89df14a6046434c8aad18be4f743488abf0bba413466e9075042a03cc0408303101205bc11582292795106634b8419098d0ece3d287ad27520eca293d3a921a1131e1b589a510521e943d6900d0e9621cca0182c30c36173419087ab1391128655c81c313a1106641487a50dc239021f8c36307e2105652e82bf14dd0fc61f882bf137e2a6451b869d10521e943d693570e9607fc86893a91509070e7209067045d029e0338147014e0b0420c8ab8814f070c0168147014e29f45158697074310dc41487a5201a500c2e690b10bba17042218602805b0e2412983830a5600b422480bb01c24114808402d82f2053c01640a7814e2ae20e1c067028e0d8c20a82bf1532297451b869d20fa2a5411787a5201a21cca01932b074106fe58486de823b0dbc0df40ad8f7243da037c2cb2619019e05692ef015a12840a380670d32131a033c11d142e019c34a841309ba14049b18529153e14b4275842b01b601bc53780b52532)) (q (ReplayFast.packedGroup 6 0x34c04086108e2b03ac9c7470ba6be4342384c42d13b11c1e15d8a388e030b2c51f46ff82ee18ec8809366854f0a9c3f646ada6ce1dcc35646f7876a4e3236ec34d06aa0b4443046db82ee2af236bc5e3257d03be12980ef10311aee12986ba892f031c074849702fa02a20f5c32903d503be1c1852b018e071c2c3814f01dd1b460ac81c883d707ac0a885b28d9702fc03c817b0112069211dc44704751b1e22392c526cd1b16165832128191b0e0a8819c82cf4a7c0b346c18dd24ac235dc6c9071203c40bc817d0c4a01e42c342eb86420baa0f5c25303d5161e04a812c88ef11dc9ec42b782a2057c01141eb856e161a0f4c1e903d61cd235cd11318cd1ade06d93448d6b4da43eb46b18baa1ac485f46b3a44642fa358c7150fbd0986130873c8d5b10b4475456181ba0ddc2b046ab8fd21a363768afe890713fc241468ba7d2517233bc5bb0bb2182200cc623003117161bb85c486c307fc81a8361161a0ec2118c6df0dc208c462946698c76019a332c66507a5199e165889a85a70d9c34c949684670aec19082cb04650a86150868e851f491414742ab85560b4c03c46658aae1672330d471111a1f6232fc4bf24b916762ce913f0565001e09c80068cab0c7ca2e404d82de0132323c2590045190685f89a88c730dfc1298bd9100918de1aa834705fd18d64a98b831245189e56b88288c4b03c49a886c8841b0a7c1b58e2d038a08348b6429f8e820a7c94b46178886018a305c36706ca2542302c205048d029e0538b128a2f10f428b45f78bce4dea2f8d00d28c9059e3f2900903a62a8c0b790f082af059c0ab80ef81d603bc01145ed877610420b8c37702e117ae06b83248baf130c02c433ba17e175405c833a8a47148c34545d1a0da0d3c964852f06fa031c51194251ea1171e8338b128b87111439c42838506180a054c0e70151109e34d948085ef10bc213400385ee000a2dec501266916ce1bf9328827b0ca409e4229865208a22d7c4bd0a2116b634d8ce28b57014403345a78d3a52aa2d2c367206d165e25e88c08b230ddc742458f87121f522a9c4ff0aa511e634b8c7480c70dac03140afa34e182c5bf916d016e02bc2e785d308f1101e12a8257080d014e15d85d500a516361bf84e881070aec94b407f8a1211440418bd701da049c03f458b86d623622c3c0792069020e28185090106030c2ca45858a464b5a202c0b514ad0976202825c8b070dc489045818c9e199c25a457d8f4a13a680684e88af7178c4a044e9a5fe13a220ac2d5082915e684d8b45051115d611093090b3218022b0c5e30e65156e65890fa8a9b0cbc122451586aa050c07344f7808200f424044f580d201b497b405180a213d41d2833300a112ce2599229095d13d63508050830713dc0c143a18dda4024370900d0f46370a1b0c1ff1a1640d216dc44305450b1e88e885c845f194c30041bb851a15d4143418389ea185c1b040a98046088c054416b84aa0b6a028c69700a1033682793f281430cac163408786ee0e82028c051019a06ec043837f014205ac117892320922c520b5c4cd04a614241c49011030605ac63f40cd8376014404380cd12ea0284491837f20921e9428883c1898625ca066c087086e028428584430af2033426a8f1483c714240bf81e2837701443cf81ba87431fa46e287ee8377021c2ad80a1010e10dc28987a30f4a1b843b281fb151606ec4dc438581b6037450042f188561baa07dc25306fe481c1448c7f0c021ee41d04087810e03ec0288ca9181602645e282358c0e18142da809e810f13541c282f100a20cb404380cb0bee428c338861b06d621cc3f0876b0a2238b42b0408780a20cb407d8c0b1952026412980a106fe481c0a6828918fe1ee41598087246618fc30186710856186c11a851282d70dfc0b542f18142014407d8c0b1952026412983850a120e240c19011209a08245c48c7f0bf617dc04f85a5085e35da07dc4d500a203ec196850b0f3e518c78182f101963ccc2218cec85e30cb433985c1231e2b3a07dc051065a0e1407d864b21b60bc207dc051070a142c22180a105e20cb4825837f03fe43142e080fb04024b9487e91a30ce203f407380230b9a0f048ac861b01521efc492440b8656102a242cf1f1dee2f1c783416b968a05aa1c2c38510521e94230c6e121110e1605088290f4a40347438051070a46e4a01861b0b9a1eac4c3438580a232a405088290f4a40341c282530712302c04c82b5159631fa1c2c8290f5a1d2c21e84d507090e3e2178424837706ac05981bb08c21e6a18ac2bf0731044e053882880a302842858051022625cc4b489230866144c3d286e1266225d426786e1266225d4a508145201a0dbc2f686830c361214221909b1d75044e21780a100a2044c28987a32012074c3d6874b0f4a1b84264816f12420da47fa8397028a13548ee4113814201440898109035624cc28987a50dc251d47fa81450156144c3d2900d12d646e4a01861b0b9a0c541c784cd09e3121425bd09b05150e3e4b6846323a10c5628484bb098625b40bf913d0c4a52aa089c9210213029c2894051886e04240508051022608be74381c3131d044e2668e870a261e943709089295617044c34109886e1354050850b00a2110c78a81131db23c5448984f11dd20e3c08484c3045e3a1c4f541138af60336261857c80a3) (q (ReplayFast.packedGroup 6 0x76a1d0c0910c090e76323933e86db0d549324313987e4b7a178c53d185d099e825815b269a02f4061811702f602240ce4051a592014212ac4330b09014e2e0867480a305a4031805100ce0954029869d08a9014e02989fb02ca27b212ac313142d01460b4806306a61a5c22a805100b61e7c4c78249942a090e0d5842f25ae16143f4900d0e1e11748d3405180a250d449a41d986ee0e820e2c9f9098627da0dec181056d05a60b182550d3a058c12a806302c627fc0b481c5037a26dc4258170838b018c0b189ff1d0e25720b4c06302c627fc0b488bb0b5606f44db836902e240240e981d5038a171c00341c580c6058c4ff81690b5606f44db81ad1502130c22f84390f4a52c43708b1b0387118c38741bd82d2018c0b189ff018e04dc096813501ae0bc20b4c16305f229520b1d2f100c61a5c0de8169038607640e2832d02c60dfc27487e90dda1d0c104c1d315ee51720b1cad9137a058c8ba8471049208241e341d9908e16aa0e2c1d915b20dac0e285691376130c57741c586fe0cb4043859128ba13a434641c380c61a5c0de8169038628148ba81ff13c5070e34b832d03862b644c581c50986280a0e1c36b0d2e0cb449885ab097a147c0e28479287a262c2e68855027905a634b8a0103862a2c45684db291605a422889b916aa05c20e1c24315b226e4043869106fe0cb427486ed0f4a070a121c051291507661ce85aa838b0dfc2be8aee837b1e7c0ec81c504ce06f412188471529090e1ce866f0ac506f626a8243037a296c10689bc837b0dac1b689a90ad238b42c890d110e62c1436f81bc86db158c261820d1375099e0ec81c5035a0eb41b6826700cd0eb652d83ad12c50db60e283bd06da253a1dec56309860eb44b041c594ae07145458ac9167626e20e2d42b14ae06b40e28a8d04cf16bc22391ce838b0ef426a8243137207142618a88838b11e428887a30f4a0714370826716fd0ef6743895e83b3018c50089f1077a0764502843da2ea136c238875d04c7102c5e88095230e4e820ecc06304c60764503426386d61354121898b0356021c2c8829f1eb2434494b830904c50ef650089312862147a1cec4bd2899098e39a826504c62b0202dc4d50485001e02d800720490c8e15b81a6838715540ea4123a0121f9419181d280c7018c09181c304aa4bc434b854d151a0e7495c87ef0ed614342198a88873b153454684c11511070e0318123038609569788a7e838749cc4af832d04aa03240e1425592be295c12a81c3838626e212ac95f087a0e040e5833f1516019c34b84bd26d9048e34b82550246018c1de834b25e20e721ded2f10246018c2f58a60873b270c24b839d153d0cc62428ebc84ab018c09182550a461a5c19883bc8a47048c031910d04a90ef60fd894284ab0ef44b4412380c6048c939869704aa165c1cec5e325ae1fa43f686bd0c7610bc142852284ab1a5c2a6859725ae1fa43708765201a0ddc8b691a70b9a198c1bf879f04aa2ad421788110739198e2a68c9b14dd165e34b80ff0a9a274431d879f085e165c4e74123a4e6018c34b866300ce07ec96b87ef0ed6048c4b9466380a207ec4a985eb8b7e4b5a246cad70a190a169c8848d0845018e393835300c60a144db806106962a143318a54850b1c9c1a985eb150a1a6c14245eb8d3605fc9c680d7085e109c3b786330796498224bc5eb27190d2e1a58b670a56053c27284968507474c141472786a6018c2a680ff0f3e1c9c4df89bd03b312f40ec47278d3a1c9c19687330b1a1e7c0d58b3b02e24da452d47338fd24ae2393cb3b14ba059451b41dd86fe0772337c4c3152109ce1b382bb04e507f61b481fd0d52103485d461788ae03a22a8cbfb25ad153626a814281ff40849a680c3017a03fa0a1c14302be050c0bf808f033d10fe31d92b90f1a22f21d5c69b0d01045604392b880c7018c1d5843f14aa16ac34e895d0a16147c51785c1022a26dc1c181cb150612f430b411592ba16ac34e92b90c761fa421386e1022a51d221fc06307560eb44ae43ab8d3a0eac19680c906fe16ac21f854d123d10fe1d5832d019216ac1968551137618ec21f84268aa30dfc27487e90aa1153695c84e90fd10eae34e83ab129e153403386638aa216fe65187e88a9b253c19f8b3b123d0eae1b680670a3e0b0431d8427087e29621b6c4d50a3e50b416ec5c1086e169a031c2dd06da0eac34e85ab00c634744b640638b56250c2e0869d09b6169c2158063098225aa1b6c3ab05ba1a5c2d58d1d065a03241bf85ab06da249c27487a5024625ea1b6c5ab22ea07fc48d8285a5721f940b841dd865a136c31782850cde19d416892508193056c9a68c0f0192030427080e103ba33e40ce42dd87561a743c982bb0bc642c42198954847b51ac9a64213865e153411e85bf0cc6084a069c0d3025909e61b680b904f242fc3eb87e10e6a1afc16e4725853e00cc9e386d287470e1c35083a3068e189213cc5d5017209e485f449d8bbe178424e45db801a00240c3459b9b6236bc1f58da08ae3012c1e345158ae24dd42ed44fd8b360192147d44b051d101e20384fc84ab0a2c1468209069e095407081df03b613ac07682b70a29050e9c6904b01d103fe07084e309c2077c0ee834d01da03a407f81428e43178c3564719a16a3bda36bc36d04961b5a040d48f010118462ce90908103) (ReplayFast.packedGroup 6 0x2d2a041c3210e490146043811d03524bc40d580630106081c0288a8a840f018c190938b069a05fc9c6864d19c6051425d9355040e067a041c0630356083c545808314d9083e0d5820914f208cc54a4209a5723ff426441a9810e04744de89b104ee4bc44e7411d810e000c2a381510d9203c40b781a9041204cc096842b0156144c833811c84130b8c55441a9938e276c165863b029243fc1908215139e268c109852e810f021c0d493dd00c5081e04780e883534bc40438d1d041e06a4261938d01ae0c944dd41a993a226fc13b89b2810f054407882070412021c0d48133266210ac9c34209840e151c078815104c6082412d85c72661096e001833b14cd08262d787a50dc251dc09642078006082412d82068413151c07881510006081c10480a713a10b764d687b5137109ce15d821186421eba0d4cb51070e06cc001806314ce054428d86c901e213bc0be8179025a06a41088b3e810f09cc0a5808684e7018c364816f087d098e08a82730006098c16e8a6f092e295a16ec1ab25661b7c37487e50d1e1a443198b8709be111428e42738006098c0d5854714de02e4959842f0dbe1b9437087390ed21e943cd845b0a19098e0318547153d096e1c381b302a2146c36480f109de05f40bc8133025a10ac0d48059042312ec5c7420f885e14343d2900d0b0a1902105c3210b15082625e813308561232103c0630a8e34744e441c3a5e225d20afc4bd00cd021e25e820a80a3014448440838dae2ad2028cba114d9011612d85ca800701140af808305ae000c0288063167e12ec04384bd040d011616b800300c6020c978815f00a2058c0e18ad70a2216bc260820722ea31e40fa80ab008a284a103c4c11435070e16b800300c6020c978943102be01440b18b4b0976130425e81c303e6102c3198e1d1425070e50a89390dce264a0afc15f01060b5c001805100c6058c0e1843d13f1070e68085ae82bf0b5c001808300c64bc44fa94310a3e24ba043c26303e5020e16b8003108e0142022c0831a3e09ca001c79f0006021c1c0815b02be0cb40e1805b040e143c28884bb28fe068404a8044840f27e468e89fa8387000c0af81c300ce2b5c2d78513086e24e20e1c1c3040e0d9c1c6800302be08241079441073220a42f88742841f070c26a85c1085e169a104c7a50f5a40343a5883b28c9081e0e1800302be27e449782071a3a019a103c4d505ba27820e1c00302be4bc44fa85171269057e043815b0702057c9a680bd01860cb40e180950112129438941c3834e067425d8fc282bf057c16992f103863a1c1e0897483874bc428887a5201a083ca46415f82be019ca268e870385057e26a815f1626059c3d1415f810e32a426a815b25e2057c2e082070132082406b86eb03aa10ac3768603201a2b2a104c08702b6081c19683810bee063412d81a3068a05bc1a681d317261bb430d881e831b081c2fb825b01320d14159834d0f320bea0afce8712a5021e001818d010e27e40e2898906ee14443d286e1201a40940af81d988c64e42043c18d010e26c49a489ad06d615a457784c3135d021e0c683770422021c29e8a72810f0634108808703b216441044211a69229b404381d90d1e2a8c0e9863302de30ec1088a6e8387255c2618954800f0ddc0d68511067209ec3d286e1201a2c5c812800703861a0a0c6c18d0691084689f9260831b000c1088b3b031908469a48b3b06ea08444e7853d13a9084659d84c305a64d244e6420f9a4214420c6c993098626420afd1a72936262202fc2c1133101162ed911b069a0b3c2ed8187223650fc03a871c800706cc1c480450d9205f40a8832d00be057c0d382b704b2000c99c415f87121b240be938b065a054423c9073031a081c2e0845f0ac636047388f131e5e084479c405f808a054419686c902fa05e41c480f100be069c0af839c80bf01140a8832d0d920e24078818d26a20d1c02f41518d9205f40bc80f10712023c04a839c80bf4d441b6812c80bb03cc07a8322808b0e2416b805d269a056c810938b09c2017c808910722520114a22832d28d6069c32c865d1e063b14797928f178e3c4a02ec389065a01741ea8151034205e4107809301c202ec12c8207055e0d1411586290601083e02e815107aa0e249c58067065a07cc10783311e4a12f42aa415182a2057c224433185ae0e249c5806703e60f5402e861b0c5a195c36c833107620544224c18908910ec616b83892716019c196805d07aa07cc30d86570c5a1b641988629013206841d881790b1d0cc602091ab0662130428543d587124e2c242806680bb0e2419681b30a7e01740d381a502be038412c8003266d017629f832d00ba34dc2be818d07aa164c79c8d811ce23c4c2e082111e5d164e0c682070ac515f636184488ac734dc196838902f2063405d86370afa404202ed349065a017229fc3892716019c1968485034e06940a8815f02fa02ec1ce450b897a14fa02ec62f0c36142c25d86590cba144422194630f4a01742b1457d868a13ac30c420f860200fc10791fd05e219c22b1d00d234e21cc4e645558c4e252229fc97b13aa3d4c539453d8ad219fa291d4710cc222343ff859289d3193c29f448589762d2a171c42f05c511e610d85b9048911c6171806688bf18b4314825b013232fa22ec3e91f950ef66dc8d6b0936368a1d6c38926a2))))) (q (q (q (ReplayFast.packedGroup 6 0x13540f14083885e020ca4f850c80f300040018021037201e421780830a1a07f43f686bd0fd202fc5448ab10bc60a1205fc7ed0d7a1fa43b280bf0982035c5c3812d084602ac1ef879a81071e8c3f281fc80f3135437b938b271a142408980e309c613cc22b8343069e03b40418079280d07f6348868f0c762e1a0b4c02103fa0d4c0b441e38dee185c9c640cd942628040668a168037006c10540e382fe067a04dc09b08ed037e07180df0e7212a424c860d089d02fe1c7852105ed008600180bf026e031c09a812d0856035c375802082134b5455a4021800602fc09b80c7026a10ac83e8ad90696042450d8021141904260f18003017e41f456c834b0212282c1038a1483c7000c05f838320fa031c0e38137026a04b406b842b028a03bc1a586eb03c60c940b441e3864a078a105c329056e16ca05fc20b0006087404a8bd104020cd411b85c1227e0f1c2b689bb017e11544c840bf80060874100820b137602540018325198a035c25d812d028202fc070421d841608744c38455133508764d0820b0006018c103899b1346178c35681131349082e00186bb25e2082c04a8bd104020cd411b85c1227e0f1c2b689cd043a2642105c9a125e2267c21c84c70415087621784c6842710e485b83bb1165082e00186bb130d078e502932b0c461f7439482ec827f161c19a85b10282031409f86ca81932b6406441d7a4ae0a3a0e2c36505d5058e1b294a882131a842e840af82d22a1a053c2d702c5009e01381d680c71aec031400fa6ee003ca134003a5e2000a02cc1410b6205bc0a2915280a3036c876400380b20be40018a61015e01441078a6d05b24caa028c05905f20144a4189f480b3029c084836b09aa016417c80af0006083c531820b14c9042617c8059038a078c0848a7483c70be402c86c5038b000c53381e314c5016602882f9042627ec028800313e602bc4fb820f038a10e402c89f884270144001820913e5082e26183bb0e32082a108c4390776130c1bd420f82ba1be48b180470a75082e13d8eb102de4772103c4330bad07e61a1827482e305a49988a8a82830254a0b40af83f2050410381ad067622a4589842f02e21e94375948121621ce480486e1201a038c2c481d3027602ba103c14105f226b20fcc0510282263c19d89f483c71304a2641418282078c1b4856a83c7050400181f88283014400181e3028207f61d98b1283f3160c29e81ad000626bc4e282f309920b2c19087430d9a09945e941e380a2000c4c68991021310cc08441c3859a43020d4d009035106d62e093ac83531d042644141967627ca041c16d036a0502028c05105c6020c033850902fe44f431984cf08a212c41e5938d01ae1a3c3f686bd071d052616583210291057e16583210cb5045626d815d0a064494240862b0f21021e275901081070144089815f010e018c16481a903560dc4165808314ba4bc4537817127c64ff40fe40838356018c0418279049604520d4c9b30aa226fa0afd2f1010e4ae43f4900d035242fc02882c903861fb435e815f14ad070e97894948353021c10480628227133c089415f998a178c2178284810f01441c4851b0d9203c4043815109d613840be817909b604cc096808100161c541ce85e70bca17d42f9833501ee19d2089c4510ded0336260825480a303340288113038630cc0f1843703f2057a066c0510226018c0e180cd12ae258c96b85e30fda1c6c6198975057606a4154822d00cd078e54587b514d9044e0898437019a151c2384113819a070c2a380670226255a0e1c0cd03c6070c0338051271a4e2c1a18cc709c6018c28e863303f713ec34741c3838610dc25e805900c5078e066854700ce12f40e1854700ce10dc24641c3897a070c911932a8387000c59f8950819b03340e181e325e229b20f1c051019a070c2f5808725e22a2a0e1c0cd00a2021c0318d1d049a021c0308115a5e22a32066c051010e018c0308365019a045452d8a7925ae18ec19282cb064208443f5829928450456043806300c204541058a94822b021c031811503530aec08ec3650421045695c863b05960c843f5872f146a0c6410a8bd0819b0144043806300c2033468e824d14b90336028808700c60d9421782cb0642188c5c685d5253209ac06641138b7e4ae2043c51b0d9203c427084ed02fa05e408b821d0da2008a028c11d16a2045404380510352000c1d5811314c9014608e8b5100a20454043800312ae25b44ba808386e606ac1658082823b0454043811d271220a456b8a7883534e24536411d823a021c02881c2823b014408e806682bf07ec52d411d822a021c001811d07560824532411d810e0144001820912d9045604380511362249c08a8b51139e20ec3a4876b1052249a08ac08713b601443138926810f0144043811d27ba04540018b5112d24e2453041158006057c08a938914cd057e08a8146823b021c0d58051023a018c99886df0dc21f943d285af00ce3d6457786330976170c893411d810e014468e806727ba05fc001815f0d0210dc213863309aa15bc08e8a2482bf000c0af84c312d5057e26a817f0b5a19e425586330ade04769ce81e2810f0474043806300a206a416e8b5102be19f20d4c923123e178c5a8815f215d0476043806306ca0e34028811d28ce146208ec91d04ee247a043c0510a8e019c2a3805102be) (ReplayFast.packedGroup 6 0x18c2148079014e1a6404140a78d323c9478181230e8220ec53283bb14c501e64a8893312d601e44b64077810e0124013817500ee086405389e480a3021c0248501004e25a40848a610786282c0288a9a82131374245838304a641f454e81d7153619941164083a03a27ca024c087004e4d4c04384dd0a02009c24583c30d3e16f427580630852081c041810906c608441198243212646ac2ab869903c20122119c4bf07510846119862304210426124810912ae1a643594109891619940844249849224da084c4bf021109261698954848708cc34c8b791e4908ce9d28a72842328a4160831682130f3434c8fd08107081c043869f0b7a13ac26e852d00c610ac28083c30422042450989f5142a12fc22380828213122c1198aaf01b60422119c4470c4651f411940518d720142119c1ad14d649bc028421192a624d44ba897300f317540d68078840f021c34f85bd09d6137403184290a020f0c013848b070601dc7fb82190cca051410386990642228c0f689ea840f08441038a13142a08b61dd84bf079a3e9a103c1ad01b6075437686f10d7a43b41038aae842324d40d682108427141c1ab40878006009c04385a915421a640018087004e084c10ec8471421084e0018971005a40745344087804e16a404341fd80060dc452880cd8c4605a2043c0cd0d32033401381fd04261b1410e800306e240740b48623145a021c53d421d80061acc4fe421380060dc401686c502d241f49fb41fd80060334165832103fa082e359895a83fb000c013802d281a24f20b8d06f0fad036616085a5217d03360018979019a29c4001939f0c36188c55b84db0d661a545238053866a014a066c00312f2009c1c1802d1432036406686230415033600181770c760b2c1b881690d2a03342e093b72842173418d873127e503662ee86b6819b05dc16586010b9a4fcc3eb90090e5a07548d6831c80af1bb4378900d0d7a4fcc9dd93d2804f015c0139363019a257406c80b116be27fc54181ad088e05dc06d8c3f03a10366013936300ae03342808a7f014e0f0c4ff40cda5e2009c28083c3004e4d8c02b80cd121e184c50540cd804e4d8c02b890f1265009e0018057004e02bc4b380c980060462013d2f1004e0364196934d0192408405584e1023a03340b8861b23422e4a0b8c36b0d3205a69118682819b000c066411d800625e44ad86990d610366001805712e2184c55040278006015c013811900ae009c001893d02ee0e040e58983088e05c2013c00312e223945088aa102ee06b406c82bf03a21bc480486f30dea1b5438d86bd0e820a941b58341049e137c08f805118d6113401341158686331a02bc057061e000c08a896702d22a3c34c811d25720b043f48a5f201a41f49958a9682d330cc02b4115822a05a434c82bf023905a6001811506e21a6431d827325ea256c3eb907d019d04560018057186605a44bc40cfa656260a066cce514e1015e02b80cf022a137434f85bd09d6018c2148699019a281432f8a02819b015c06781150d3e16f427584dd00c607f421482bf01fa39147928f03188e119406641fd8b7a13ac031842909ba24e434c865f126d045602b86990006033c5048057143a000c49e82bf02c6037408a8740819f015c053c699108d015e02b92ef00ae1a7c26e85bd0a5a03f42758063085207f410980a7043a033c545421d8856188c0678a57080a4a62053c42903fa14041c18ff7028a029a109c95f12e625d425f83bb01ca393a0fec0fd126a284c50a838503f9029e0d68211019e2a2c0538a88842325cc4ba80a7897e111c0534057a5e2000c50c805712f1076622384bb014d015e0018a8f01b206b41b881d914e2092c02b86ed03a90766001820b00062a3c22381d8841741f455b4207888e1c3a0fec3bb097e393a0edc38903b6077c07980f509d613842b941e98686077a015c25306fe18e4015828681bf1f9480481d503a61a3c0f480de83c7170433840358412019a001c69705c6000a003c49d0069000e34b8003000e16aa0ecc17702e10336066893882e306b418941698bc64fd43b99366810f0cd40e584db02ba4dc41a181a72252021c0314115a0b643b2076c0db0875038e8fd930f0ce619b42a2853927f5033606e8a04817f424c947807303b500662238018814f188c90740838776188c2534079a6d21d8c2f64063822a4dc2010d10f0745001e97880070006094c0318021085e144c3d290490686324a003c00700c6008421785130f461e9480486e100f243040b84079804210bc28987a5201a1b8400184db06ee469c3428b1b16fe186c2e68145015613c2003c063085e008428987ad0e96434418f87a50dc23fd40a287a32012074c0b781a109760ecc00340638006018c35d8079085e284c0418a150bae084c10887471415020e00180630d7601e4010879f14162c4c3d286e1201a4d5ca5091a72136051430d83d8800b1c3439a80050d5d01e6031802100061aec21785130f4a1b848068ff500f241248d3837f07660764507407980421b847fa8145201a000c26d9357234e426c62d406380f2000c16b8063014e00843cf8353049101e6010800302d201e450092d7198a178c192842f04861fa43f684bb01ae28543b2900d0d7a45b48d38423142603342e6861b07960f7c3cd80ab025a0a2c84d8d8480f301e404a808f0106)) (q (ReplayFast.packedGroup 6 0x4640e7431b8d32082a021c55d0576322c021431987ee41743a6431382ee0872187cf1f09223c22058c0b10315007634c801c8007000c38442fb80061b6a17cc0030e010bde001870683e3000c0f842f380065082176c00328250bae001940485c7000c64342dd8006259a16dc00314bd0b66001897885ab000c26242cf80062aea163c00313050ade0018a1e8553000c55b42a5800629f214cc00315790a3e0018a20850f000c4ef428580062ae213dc00310d509e60018a1c84eb000c4cb427380062842132c0031431098e001893c84c3000c47d425b80062aca12ac00314d109460018970849f000c555424d80062a82124c00312b5090e00189fc847b000c53842338006294a116c003147108a60018a2c843b000c4f74211800626d2105c00313a5081e00189d883fb000c4e541fb800627720fcc003125507be0018a5083db000c4d341e3800629320f0c003138107660018a8e83af000c4bf41cf80062a9a0e3c003152501360018a76803b00743f486ed0d1e074c319804c838310c42168924837717649f841b18d321b4a0cec7b924f9062e2809021014d060e05980b5133105c60018979064225c209ec34323d50306081802d004e0ca409e815b00ce0b3c9a6852b0182088c0bd808d033905868b98ee682a7000c0378ab9010228644878a8e8293052c0d581d88103000c0378ab900062a844e981490d760e24078851b02a229c409684eb09c22acc9a386ad156e177426d8715010105260018a8f0006178c3568ab2819b0aec388406f80064c9404e81492842000c34c813b019a054c0378abe82a71a640fe40cd80061a641b589df019a27720a4c003012a4ce45e885c1248a11ec2b68abd154e276455d869903561ad499541218c4612fc47a4119800627649ee8aba81db000c10e8aac813b4c9426d80ed02320da40d581210276054c0018a530d32052404e4153871203c428d81510d76189409684eb09c20964040409d8006233454986b305964ae40b483cd0d5a10b43f487ed0c3e18842f085df0d9a1af42518425013a09420a4c0030e42293209dc003147d04861b484db0b62025419a814502a60584074812d0156070436f86e90fca1f8c34c868f234e18cc30d81e28233000c26d81191442284434c814902de05044f741198006136c02c94210d320da40d5845901bf43443d086d30e8202dc39c813b01bd045606b81d481db000c992869913be272c26d814902de05044d3400f8b62003c0a040a9804e019c26a80a90093000c053802700ce00b44ad8699217e1f5c3f2869125ae17744b385470092072c0fc93708093000c4b889830c460c8402440a7804e019c26a80a90006029c016802700ce29c455080ed041e2ada076c5d51ed611b2067c02700ce4e3408a938a814f009c03384d5015200b40138067014e4e2c1a1938d09aa331c065c4e30769029e016802700ce029c065908c814f000c05389fd1422287c16081b0814f1a6400180a68197000c30d93a306d6186c065869902e21a0a065c003274a27f2053c17118ae40243a0883b14d24cac53d4087800640745384049800625c44bc860b12b624f40538983035a1f743f18b8d05961ca4130402f805e000c667402f800625e44ad82bb12cd00b69788023804e019c26a80a9004e019c024802d04a614ac1c181cb09aa021c319863f019e032c81f8289015603049228023088613a2011c003004e019c0bd8419034a008c22183d7167201ec046914b005e27bc5269451073e03b2067c00312e225e44c1869903f5021e01380670706072c26a8087024205140a7818b032a033c2a181cd0446046416d41218a560e0c7fb81c70996150a043c02700ce012429582530706072c26a8419010e03040f781c70a8605140c480cf207e06ec65085fb0bf20b1a067c00312e225e41908182810f13540bd802324c206941e883d68093000c043863300920c3c090831f066a05ac64381090d32033a0b5c003129904860138067010e0124065938b069e4e349f5838309aa502c2b340cf86d64d7c1ca4049804e019c26a8049015314141d34049804e019c043838b019618fc29583830396135407e816b02f6012419a864f0ca6048406780a91fee071c0cf84e109622dec27441b18d325042090c3830362005416a81210bd2110c2ff40498006009c033817b083206840d28023028a0234a108183190e0122043c02700ce0ebc07e802700ce14ac26a816b02f6150c018802700ce0ebc295816b02f6498426a8543270a0e0c7fb808700da069419a831f039605140e781828093012408441cf800604244f783b71471060e001897112f2260c34c81ec8247000c4b8896712f224f44c186990a6d04660c0807324c104260018a4680931a6402440cf870606c40ac814f010e13e420a40a98706138c22b81cf030501261cd90e50091029e00180cf12e1021e0ac814f0151020e62180648093000c1df8a08804f009c024934900a101e6001820a80a301249b1815b004e0cb40288077269a4084270807907124044894823d034e18b432c865d0132439a03cc05100924d34a3d81e100ee0cb4013815b0702486c894803b031a025a03bc32d05a2407a028c00300924d8c08c800300924d8c4bc836b0d3205a430d822912990126013808726a6021c26e80490a02014403b83c30d3e16f429684eb0856) (q (ReplayFast.packedGroup 6 0xe34193884680e3037c1c6854d05320c9c95c87e9201a01c435d90bf009901c606f854d053218ec0e381e302ca2f4499c8071009a41fc11382bb0b3e178c7ca40df81be073c1c68119053201bc164834b059e013422386230baa01e46098515183904660308113064e046206fc1e304f2073c1c685c117a20cd499c821503ea0c9c06f8717038a0bec3199068813b0e3408982c9013906ce268852682e345444b9416b86d21b3c3708743062a1b7c3f280b302064ae40aa84c900ce28342a38a8082bf34bc558414d827607b447a81ee825f13b42944001840e000497789cc800304bc49280010c2626ea000c14d1322151c000414d93421a64103800106d638b4268869f00a6186c8dc400193ae1a6400088471321000634c812f124a0efc4dd814d040e141c4eb869f0002057c2924001840e1a7c34c812f124a0efc4dd8389038206cc0a689d713aa111c000815f82be08244e2415f84a60e240d9869906d60dfc6058c9d013218ec0b4904d01f60a8430d87b70bf2221a000c2070d3e000468d867703ce1ce42a2854b10f20d644e2414d825e24949d280ca825f4c941034023a60a4d8c01140f5878e3e741e240e782660a8c00d40df84b60c0c0e74079a63a2daa015c2f5234d006e06f8079025e07e403c82d906d21a64015831f02e205ac2e08201218a07fc16892e50036039c0a685cd013e1a1410d82310fad00ae0fc80df05b21a641b481ab00560944165930d058e136c07a82dd25ae1fa43f587f1201a1b34397874b2372058c30d82e3052a0cd42e0913281eb1a641b4838901ea186c0b4826281eb136c34c854702be076a015c1f901be01e416c869906d206cc1bf832d04da0e241298c0b0a8e327404c814720ea05a407a80f30c364d2c015426d85b21a641b482dd25ae1fa43f8900d0e9646e48b683950c3617343d582e284631f9496b82dc80f3037c11892f105b20e2434c807904c5057e0af814684c74e2c033423183f209241b981ab064a0b74124824b05b200bc34c92d70fd21fc4366874b072a0c2418385e302470a9c34940dfa5e20b6413181f902460b7434c8b3b0492037c196837f0b1a1aac34540df85b21a641b481ab04a205c49ee80de824707e4131829705260b641b482e10d3208c48b691a702d651d47fa85cd0c3602ac0a2915f051609b40914297849202e408e426186ee06ac05984df086248dc15c86e91021067e269819e84b30dac1ba823c840b0814126836903f908161b2836f041507160e2902f0991034e13288f1041501d6132824d041650a41544071840a07fc1948095002601c403a8cfd01a508e607f86bb02a203c41d6812d06aa0d1c12c945a846b04f415741e78cee026411a41df849a0b0412a418d822e04b2090c0c910fe093208fc1ab01661b0426f4039831a499401c81e6800b001416c80c9014d0016002869505fa082c27182d901920934165811f0552416499882f30dbe1ba43f287e308da1734090828509aa449c319886f0d250486154824d0242096a08fc4e104160ddc16c86cf0dbe416c08f8285099a4fd421881d9071205fc06a94a70471047e10582d906ee1b3c37287690daa1b7c39687e50dd202cc064824d059606ac130843109be318c22585d3023e07641c4901103be18ec9b380d702de1274229811b063a1c14637411fa0b64adc08f82970a9d0bf616c826508e6082a028d11126610016002828500a2082c1bb82d901471b3c91086de800b014416c848b04160ddc0d582610192088c126845901661b3c59d8ac10dbe1ba42e785d30fca416c3f186830c3e10c41df84df08360b2c0518005090d088e06482fc80a30b64053837900a20a14825815b07e206041118086869f16741eb434d869a0d4c1a783571b450e16847909086f7095459d81fc867f009c19f806686f3040c9a680a686db38647e6840f1f4d02d605a8baa86c7465429443278d32096a05ac0b3016a032a144c1ff0512215419380e68633119c18c42e385c605aa1adc69904790bf6126820b27ba0aa2168c37f05a218a417e435786a60f9c6da4353869a0d3c1fe83e51b490d3e20083ff08b90d362cd8daf08060fb47e243499dd238d420e8ee6868b123c2488eb286770cec298874518010d060d881ec82db03940e885e323e9005684b9229002a00240d2819f065a05b219dc53106760fd41ee8da4867736641f48fa886730d6c203426986d21e840e9831f0dda223c0d3405d84261d54049805c842f18ec9654193832636246c641938e7e0fe41f68f6c82b350040ac8f7b08063df20acc3ed07de3e22074c1930a0e140410b815901d21652108d44b04d103de2e480f6836b11044a940cb868208440da898906724e3406583c286730cec4d981b51312084419c92b90fd2403499583cf13610d0626e82108673084434f8339135a084434c836b036a262428392ad13620d144d98341036a262496b854713510d0634c87e9201a0d048dc43458d320d040b44339935606d44c482110d460de20dac1b50d3e08420dac21109ba0cec19c89ad264a24741b58c5720121bcc3a087ef28ba0e6418f805f036a1a3a1a0c21109ba186c31189ab065a20dc4d7433b86721a644d6433984221a94297899886631a9495e43258d4214bc0b5432384661acc1144149850a136c0a482a8818b098c06493dd04e5013e062804e8233) (ReplayFast.packedGroup 6 0x37c10b41c98dda40242c687410ca906e633a86730392181a091c5e30c76048a0cac6990551051e00d8505028e06540dc40b98172175420b41d3827a41d20dcc0271245065600d8507126a14140a3817706ee06e400d819512ea135c283893509d6074c8a986ed028a1b843b2900d2392120c5bf861b0d0e173431a840d2599065600d8507126a06b42828147088e08e401389230d3e14b40e2842b003a1cec3bb854905721da43bf895f015602e4208819512a6173490389688473137400d41c98c1e13f20cac01d0475063e054818f0336065498a81c88463150c960422f845e3c2478f817d1df1072634f82272356019c44186490ca6154c0e48101045d03d602080f4845f08bc0cc81d71de508be78381851ded089e96084e30a864a84412421b9c7a38e40be8e3684231c2c4a242078a0a12c42c084e30a5107e6159893e83e313fc9f2412f89ca04ba0f3cf731efa05f47c441e39ee206647b641c9861e3a42092c613015d033662b827481530ccc084832d019a012418f81ed003602cc05440cd8666042419682f90276063c0cd831f019a07b40b48699261a07bc22890d10e161d0c31985430b8903361968333021204ec1b282f9031e065409b82290baa078c27184eb1fee07241a1834703d202ac092821d242606b4066822c83c704dc11485d5065a04ec03181ef003a11b43ef876902b61042000c3f90001076e1fd800083af0fdc00041cf87e600020e3c3ff0001071625f800083830fbc00041b587da00020ccc3eb0001064e1f38000831b0f94000418b87c600020c2c3e1000105f61ef800082f30f74000411d8806000208bc11d022d03c684780f082434224090417586ba0ce20b8c1b5047905ae07f833e829f495c108404f811e013a074c14f01d105a61c6806e80930e3402440b1820602c20afc1030315029e08180a682b300040c990ab02b1031613a80c5056d056e216800082a30bdc1144057a48a015a08fc6a70922123c751411d868a3abc24d8fe882333a7c35384931f05045e7558fcb09263f5206dc0db01ba278a086c50506c503ee21a800080f3111c03c40f387060a32078c47b22fe0aba06fc3cd000102d61c4908f070a1994182818481530d04084408185e24142038d399041501761a68000804300843648cb901e24a3c0008151025a01c402e82390102495c2e0856c810303c40388389115a404203bc56d000101c665c86c9255e03c40a8817902fa0634040405d80ba32e436492af01e205e40be83290b0e045c040405da55e03c41c4938b02a21b24096817902fa045c040832d0471015e19d80008073148c00040318192006a00ec3bb0001006e02b832500ba092416c836b003600c41c0801d02b60cb403b84d5269a40841f881a70156138c27091290baa04745d982dd0bba00e202ec0310036104c00e4057864a1a6416c4031864a0b64024801a803b006c0138146800300c4000837725e2007412d805d00ae00c4000869f255a141c0b88a1280bb4bc400e805712e6096c018800103562abc02e8ab1088e01c41bb80a902d21a54296842b0e3e51f408f8a6b15361b1c91b85dd0bc6173407d8a88815300749788aaf00ba2ac4223805712e600c4130800080e34bc400e84dd04b50176978801d00ba284c2a3801d25e200c4000805712e61584544405d806200041bb801d25e2015c0b8404d896619ca018c04d00ba00c402b801d12e610c454485e327ea0efc2d186bd0d2a284c3f68b7309a219a43494057a64a0132018c04d264a0174026801d12e614040388a6b070605d41298a130af206b462b80db0dda1bd438784450d3e00c4282815f155e135c575847f1536186c02b85c1148100c6026801d0d3e05d450981ad0a0200c40af92ad155d01c600e805d12e601c423a8a1280e30074218804d0a02141c321875501e651f480e810d0d2a2a6c956936e80bb30cc02686a500ba14bc4f4405d80e2013402e85010d4a243c2f185a32666019a038c04d0fce0174619837d066203f435292910156280c4b080db18ae391437686f10eca1af49e985dd0d12004463185cd045d0176026844125761a9429681990749013600e825b0d4214bc0f1401d80ba02d434c801d00e2255449b804d041a0002026c071009a02a49b1896a815301c41c682d7015102d634c801d00e201341c6805d12aa09dc4b080b50a02190c3aa80f3021a02a202ec05d016b1a6400e8071009a1a7c06880b51be901760268071071a062a00ec699009a0e3400e80230001007600e807100ba05ac2e081b906fe0cac862833d06c201ac05593e115821734144405d80ba28ec00e81b906d601c4026838d06fe037c1cc94551816412434f87e92572019c6548099101a173407d40df803a0286230874280bb00741c6804d00e2062c000869906421d7a01accb12295007602e82d700e21a64026802d00024f744bd84ff078624dc00e803480bb01c4026896b01be24dc08c831f128e1a7c26e805d01410466038804d12d64d8c000869921a206c40198741015617343f2920725ae258206fc04d00e225ac9b180010d320dac716916d234e173430d87ab128d01c6992804d809a0e340eb80c9014e000402681f10642075c1c683270ebd0136038827901be0cb41b5838d02320a641338001064e38b48dc9403041a186c2e6804d0f56078a08cc07104f2)))) (q (q (ReplayFast.packedGroup 6 0x92c15d80d3064207b40fe8bd10a9a0854091828681a702e410580bf003600840f082bb06ce1504060c0b9063502fe05c831b019207f405c820b0642036205cd10f03d902c605c820a815b2e0c95180b8814b17042218608813f3c1477a81851e2d020e0e280df093d01ce0f381e3030a075c7bd405f8192029a01ac09f010500ce01980350926126c72a40358f5238aa019ce591cbe1244717402f806a00cc056802f020640f46564035815a3284019c0bf005e00d4015803302be02b405880f700be17cc2fc8073014a041c06080d31b2e103c6db40d39ae605f42078da68183122491382b301a6356a052c0730236122491382b301b6353a039c111021601cc00081a9244e372a039c1111abe3844913819a80bf02c402f811100e606440c1407380020474709405f8162040c09080c100be03f406d80dc80bf1224081810524ee01cc0d880f9014a06fc15885fb027a017a0dfcdc103ae367a082c14f020906c693b83050b4206c43448dbf03ae36720d8cd9b03ae36f2090c1210306365c0c28da2824304840d481b0824306640be81208363364c0eb8da48353044400081b51c1d066e0c58e18832304440ed8e10830738840888db4824336640888e1281bb356c0eb8d60817f040c017903d006a00ac019815f015a02c405f893f020a0d3c0d440bf8056040c017903d006a00cc0af80ad016204842f785f901ba053406d819b017d03762fc8103207a511c59c87f901b60372090c103005e40f401a828b288e2ce40a780db043502c608180b1207a0482058c05f2136040c14580b121790536395834320e904860818d1723be01ac25b8105820624fc1598183057903de09080ad006a03dc0a68105021606420a6c14d01ee00d40d4c241045d066e06882bf0166266a0c8cad5020a06d40888dcc829b03dc09080ad005600cc0af802f029a041c06d82b3057a053e3fc82530469053601a821a820b2b5408d81071aba05f46ad40f7805600cc056812101ee00bc06d842b02be041207bc48909fe12e4332859d0566141422880f7066d048606b842b005600cc0af802f0209046e6a98d5502fa355a082c10301a204144c3869906d6211c716868300ce186c19b4105a11202cc36f86e520b61b543b4811b0812062c21240d1933e11cc4f3405f8206510402f8473133d017e02f836b22a102b6015803302be00bc08180ad005600cc0af810301a200ec3dc809681bb03747278e55030a396a06ec0dd1c9a075c72b40dd82fa066472840d3803a0482068c0dd005600cc0af8035005e040c3dc80db0c22042c08180d101a635e4078cd7502fa35ca06ec02b0066057c01a81031ab21ee406e80f1000206d408e8e4d212e3942078ce4f03b6062c72d90971ca9037691d87910a72424406e8e5b0382395206ec1b5023a395a069c2530af21ee41a1933e817f372c6e781d71ba100ce977802ba5e2001e05f8699020600c40538205006a00bc015800703520332003c02f006a040c01880a7040a00ac069821d04f6170419a832115a64e640198eed0abe187c00340d3859a315a015c103006209cc0fe813b0942170419a8e2d005502fe0818031049a029c01780d2806b4bc401a408d804e019a01ac4dd006901ee122824708f6491403b405788f6015a01ac08d017e00d419a93ef09aa136c11b85c1040211ec1e4807b1ae635ec0c28d74811b00bc08180bf0062029c01a81df066a4fbc26a84db08f6019c03d808d1ae102fe26e81030062029c25d84d509b6019c05f81ef0c4604ea05fc10300620532058c6151bd500d626e80350206066c0c8802f0162135403340b1820600c417983131d1102361908074806b040c26a8067011a424c06f84dd020600c4053819b0322065c0178e671d1a3b9c26a84db00ce02c477980351e260e4410582a902960932058d1351e1e0b940bb8272806b00c40cd819709b619647338ee71e1e0b94235824e805f00bc26e80f1005e02fc08180b116c61fcc01a40b181e202c40498105005e17048d5822f079e0f12058c103005e041403380f1016202fc06e82bf133602cc88a819d2356053a06ec0bf146200bc058899f0166040c082806701e202fc06e81b1033a46ac06f80351b9906c688a802e8243290c15f8a34820b00bc078817f0d3e089a07dc335031d03c6078802f016202fc08184dd066a1a7c1e18b4909c6041437b8067038a03042ad856481e300bc05f84dd0d3e069427380bf005e13740d3869f0a5a2d240d290b501e24a3c3f3810300ce4d0411785f301f60afc51a8699038a3c9207dc93f04be290c0e28ecd1e421c0c78340f189a6415a060cd79022237b2017d2f101e2040c05f802f05c6030415f820b037e0482078c0bf020600bc17180c9018207640f0869905d61d7a05fc1b101f60e249c580b10206019c07880bf020603440c1814f81be37a2078c69f09ba14b41c4938b0426094c0788249029e0b0c11742498a0e136400b8b4906be08bc2fd909b288506c607d83892716084c04984dd0d3e170419a84790521035610481fc81770e240bf80d509aa4e741da8457017504e61e4822e81f7040c2a38067071202fc07d80df08863c1203dc07b0b82091c92281391df2062c78441398382076c779410586660cb4053831f1486268c05981b0813704e402a8105013508ee29c83d6847346ac2ab8132842f) (q (ReplayFast.packedGroup 6 0x8ba037c1030149018e66b9090800304740008fbe80bf06fc6dd405b8422246a02cd2ef003500de01b81b880ab134c1134051928215ec2d14043817e52da013c44100864bc401380550856000c056835a80874bc4013844100aa10ac021823d0baa0144154807108221d8c3b487df08da02ec0b58265035a4da402d828480a34bc4220804308560144132802100fe02f410b828480a34bc4220804300a2083c1424051a5e2010c22081ad00aa08f42ea842b0a92076403b876300b21ce2021c699004f009c978805108820154081804302e2017c04e879f00a1017e16d810302e2090c02f800303861e7c1bd405f81ca06b4215820f054a037c21287710e1e01662228062808711049788027008615440ec4043804e1104028805504ee010c2ea90bf00061aa43f18ac9010a017a013c4410856015402892f1004201bc03e8003004e42fc10687df0ed202c2013c00308560084037810302e2009c3cf84cf04aa016426481670e8101f6220842b00aa0144978802100de040c564807d02e20954362820f054901f602885d5217e1f7c3b480778a0610ac2088417077202ac8b181cd02ae0d0c1a3812d056a17bc06e406f84b2099403782430006175485f8ac90fba1f7c3f182730e521da43a583210596105c0b180ab04d60ba48b1406fa536090a028c42b00aa1104028807700dd01461148051217e175498b4077812a135403ac5c117a24ce489f809080df110402a8323066a17040574055816e01bc03a85fb00a901d603780b700fa44fc03a85f50bfa01dc84d828b159a049c83a407580de015405b406f819e02dc061807d00ea1104094812b0152023c0709201018a481c0e9920d0bea01bc33a40c5825601f405b812901c2480484d808f088201d40678003018a030c2e685d905024c0436e8377015244fc117819705fe186c343821d0212125471640e1a7ce0532067c0ef016d031603e913f00ea0084952821f0442320c0048539078e01da061c07d00ea44fc35092f9254a087c6418575001242f403b407d80fa02de03a8441085608b497884950bc64b5c96887ed01ae039435e821d08464e3406f823280fb01f402a81290256053a03ec5f50bf64134159812702790156220807501de000c010829325e2097c081821d092a04246c08ee3058a1c8c895884702aa08cc05b84d500fa01541344091a13600e2037c00309aa01bc0a4824c80eb01d42fa852f00ea17cc2f78441012a4ce45e88165213644fc2cf803909aa024409682ad0c3a054c12b80f281234ce4101816517a2031c13f827d02a6026410c82aa80eb01d42e0807b025606ec04883c704be04a408180c31dae3c246f48f0d1c720a7471183511d9608ac75c40c3818606144428efc81873ca42108e3e80f701d42e09339066a426c01c84db09aa01ea05ec5e303b102ee34c824c80eb025489f93ee80a300740f740319ffe1a3a015c32d15b2099c0b5802704861acc147402786d638b442394030baa0a9200cc031004e006c053802b0006014405e807505520b2c82c82f3003202ec03340bd8a660932028c01b00620144018801b014e081400180750552088c998814b0c460b2c34a86e320b21ca418f82f305de170400c81f501c6019a03ac0310036029c001802b0a650146092824c8033071400c40278062006c013806700ea014413286990189014602882a900560b7a028c00300a2093434c802b09aa0c5c44a84691db50146028800280eb029c00d4027804e122c03a8699041203b203ac03100e902be04a807a80f33d9c5cf8f8480c30254054405f815e0aec12a402d823e0462011cc33005a008c2838501019e03a43ed8ff7018602f407081e8805b30cc016805f00c203c400d40619866017c00d82c901fe01845f7813b03de08a4119862300f103c6010815118660422016c34b02d600b2075c1b5033205f46b78edd236e3b5206ec5f3233e3bec79381851e15036e7bc8f8502fa3e4a06ccf751efe05f47c540d59f1e3e040be8f76819b03c400081b51de5032e7758d7100023b92060cf651ece05f47b440bf8cd6154c17885708173495c0808134813f027c05c8ef902f23c2205cc1cf03263bca00fc21d0d32007c116404d89c2138c0264071803a0aa2027c1510211010e59d82da8007000c0b78071019a0a1c26a814103d9000e060804304ea000c0b681e0800702e4105807106d6010c13a80c1019a0a1c26a82ed017e032c06a80d701d6074437686f10de61bd43b2900d0d7a1fbc00186830d0a1a3c26f84250c361734319844507964b3425784b509c205ec23f804f03f64cac0fe40d580e2033414384d5017e032c09f81ec819b02e41058071008609d405f80cb0916243c0b481e103d607b2021c0b9063601c401081e10bc602e410592d703da033406a87e9201a02fc065804303fa4cac04e81fa8087170416b81ff0656431498782471d3a15fc7d180431e81033603880bf019602e4105832101990356038802103c24b5c3f8874b03da02e410580bf0196058c066c16503f901c605c831b0036032410281fd017e032c105861303c2035419084c9050e0a8403887410e8618cc2ee9009201a033499583890a1207ec82684cd042a44ec0b78302817f02e410580bf05a609d2069d13f00b9020e0bb80830f1e1bd461d4083888e020a05fc0bf003602e4105802103c2) (ReplayFast.packedGroup 6 0x45cc0c7801300de000c030863d02f60624322801f006a00fc49f8301009a030200ac023000e017401080650ca6005403040658042032c03e92f10be617e42dd85b50b82006c0108011009a32a4032825d034a06f40d3404d8956251200dc01b00d2001c0108023006200dc03580530b820cd45d2804d07b600e2035c02f000e00dc0118031003601a40c0802100d601b4038d09107b6151429c804d065a01c2036c01b00460084003803102b101ae0108007004600c402e801502b1006e0348007004200640c483cb0036020c030806b005e01b42fc864501aa036c33d80d880db0f2c039406b879617041174069800e000c01081a5000e017a031c69901a1017e196802300ba0084018807f00f6021431f806280ab037c4448de9081e3c2a022c00f00e900f66b28d670332358a01dc03b1b5606646df403b836a04747ea400180be00047f581db1f7900ae23e81a680530cbc0c74019805200640498021078e0f1411d80548053006401483350042001c0408673095a08ba014c5c10031007e03280990089006600f806b0042008c034806d00ee138c00c8087045d007e035818f0042022401e801f005239ec73c8e7d22e6075c73f4029891600a477283191dd500a60b08eec803f00840c78089007a068401f806b0916007c24484ad22e600ac01d808b005205cc37e90951e3e119c16a4029863200a4766408b80523b2201dce6b1cd2075c732402b805639cc73b81d71ce900ae75b8ebf06323af200fc03d1cce0084008806b003e00ec01e8ef300563c1c6f48467134602cc4a440898042004404b401f80460084008801f08a213d427b809680d701ac01080110112063c773406b80420044020818f2186008400880890312477c0358e8d06163b2a044c04123c9021e32584b48027002c009809680fb008403ac0070035007600e81c51ded015603e8451031201d2001c0550005010e0218002810b067c001408381ea000a040c227000501fe103800280fb3fb4001407b8462000a03bc825000501d60f8800280e306cc001406f825e000a030c10d000501762de8002802f005c00140578eaa000a027cb49000501268188002806f4b040014031a55a000a015c7db0005008e282800280431344001401f89fe000a00dc52d00050066294800280234c54001400f89ba000a003c69f000500160668d791e0e062c77b4003a5e2003c34c801f000e0044002801b004e003c00c81d501ae509c099813105e602241a780ab00421b7c5bf800280431f941388aa3044a32d200cc0050036006400f800f000a006c1798021000700ac0014021a0120a7c0e48228803f001c002801b004e003c1b5801f00c20e5c3a081332012045200fc0070022001400d8027001e0dac1cb87412012075406b8133069e0d22003c007043a001400c801a8023001400d8011003e02540088021003f001c10e4011801e1a64002801b004e003c1b58007002200c4011800307321d043a190090dc20754a3a80d70156043c00f4031800a006c0078037012a00c201bc00f004200c6114823f04590086002807b00350046002801b0022013c00cc09500f5004600780050036009c008802302d2135401080188047031c09b81348033003c003801e8023003c00380050036059400f400f800a006c013800704ca003c00c80110046116401b81d501ae039c0078285000e09940bb8005003600440118459006e009c0ea890f03b218ec8d580df0062056c10b4037800e0994007828502ee18ec37786f30e5e1fbc3478049049a0bcc80d40318bba035c20f82b31d4e46947e34023800e0994007828501060aa2008c027012a17045e880112671008604a807480330064007c0050036009c26a800f02110066142863b00320aa40038265050a05dc0d681c50f110066002801b000e099448781d901de08f456481cb02ba09341a183470d66136c16586950b62009c23782f30bba1bfa008c0d309b6015a003c00709b60062003c021000a006c00c865100221704003854d0c7608ca010c0050036001c2a68027047202e404f401980320cb40034019800e001400d80270042006401183a10062468c02e808b23ee41fc29c840b027100c60118019000a006c04a82448047001400d80070032009c0a18081006e1a5411980050036008c0018377000e400c0108109257218ec3f480310b1a013a00cc0050036008400385c100464a9400181ab06ee00640a1823300de071476d8ecd045a0a6c14a830722064d9a037c0050036001c801802104660124037864b061901be771804f03ba07ba024c695032a07740f94019809200647754049800a006c0138ee8803306340e381611ae1001e0038005003617040138019009204cc09a82450506091a024c005003602540034019866a001e17c813b0046000c002801b00424bc40a982f3022641640f74005a5e2001c0028108800f0014017836b01920bcc1c9810301420124001400580de1a5400c8003000a001c8ad4019800a03240818048800b0324002824d00de1a540038335014e000c1328c571da61bb2002c06f0206001434a801900e21424228817f010e0efc0ba8535016a0762038c06f0d2a029c0018103049a0dc4051806680df1704081801909b60cd4029867310ca186c31780a70006081403785cd0d0e1f8435f8b1b028a069c04992a1078e))) (q (ReplayFast.packedGroup 4 0xbc009c0030002529400d8ed6800f005400280070006063c0228001294a17e42fe80270026006403c801b81d63b6a00cc007008a00042fc8027085624fc145813d035e0124028943c800b000c00094a500090056001804500025294013808d033a0012009c14701be00c41b681c512e9001e014910c8003000c0038013000219cc33a92db005600e2000c013000601140138067000e023418f8333065a0cd400a803900024b6c1e9866b0a8a14e4318804f00c624b43338942802b004c0018045004e019c003808d0622005400c804307890066335909b066a0cb400480470096420406f801b003204747e78f451d023d6c2ac86fb036d00666c1803d1aaa00646d4401b9d063d1c70d8fd300330b9c4a180b313390056188909b004e192423e8577174a1e441e3804f004a18542ed8033022e220400a81c103320ef200ac1e5022e00546d18e811c32026c7544015807604742498d68802703ec0038675002601049854013800646ac11740118b3216dc0fc40038046001c018801b0046001c02e80210022000c8558ba500a619d43358059063e18cc4a2869900b5000e0098007004200dc001805f0349000e0108003002600e4003818100e1004e001802100320f2c117400380fa006c00380210022008c2e085b50b7617e42f992f1002a) (q (ReplayFast.packedGroup 2 0x17e484d923b051600348db81f70006529400381870346194c01640078b8217cc01392f100221d4c49f400580021704009802f000a000c0228027011a067400094a50be617e4003903d00a9001e0228027000a000c046819d000e00042f985f9002e015c1c48241035e4134137801d12ad001e00085c1000e) (ReplayFast.packedGroup 0 0x78045004e000c0338045000200148da800b004e42ac00b800901f2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35559 : (runProg 6 (evenMask 217) (s35559,get4 s35559 0) p35559).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.H4 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [20, 12] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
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
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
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
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3910 := (m.poolC true [19] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4289 := (m.poolC true [19, 42] [16] 0 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4291 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4429 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [42, 47] [16] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [12, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [27] [12, 60] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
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
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 53] [12] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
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
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6233 := (m.poolC false [10, 15] [12] 0 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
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
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 53] [12] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 57] [12] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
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
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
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
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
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
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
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
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [12] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [57, 63] [12] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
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
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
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
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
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
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h20 h27 h38 h39 h62 h63 h76 h80 h88 h91 h100 h102 h103 h120 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u29 := Z1466
  have u93 := Z1467
  have u31 := (R u63 (R u29 (R u27 Z1566 27) 29) 63)
  have u45 := Z2295
  have u109 := Z2296
  have u46 := (R u62 (R u45 (R u38 Z2337 38) 45) 62)
  have u47 := (R u63 (R u45 (R u39 Z2396 39) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u126 := (R u62 Z3158 62)
  have u127 := (R u63 Z3211 63)
  have u37 := (R u45 (R u39 (R u38 Z1873 38) 39) 45)
  have good : Claims4 f s35559 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3990,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z921,Z5224,Z921,Z921⟩,⟨Z1837,(R (R Z6314 u16 16) u80 80),Z1837,Z1837⟩,⟨(R u120 (R Z2888 u88 88) 120),Z6964,(R u120 (R Z2888 u88 88) 120),(R u120 (R Z2888 u88 88) 120)⟩⟩,⟨⟨(R Z164 u20 20),(R (R Z4273 u20 20) u100 100),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1139,(R Z5511 u100 100),Z1139,Z1139⟩,⟨Z2184,(R Z6452 u88 88),Z2184,Z2184⟩,⟨(R u62 (R Z3180 u61 61) 62),Z7258,(R u62 (R Z3180 u61 61) 62),(R u62 (R Z3180 u61 61) 62)⟩⟩,⟨⟨(R Z352 u103 103),Z4536,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1357,Z6016,Z1357,Z1357⟩,⟨(R u109 Z2359 109),Z6600,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3496,(R (R Z7451 u16 16) u80 80),Z3496,Z3496⟩⟩,⟨⟨(R u76 Z547 76),Z4883,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u93 Z1532 93),Z6152,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2576 49),(R (R Z6792 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3712,(R Z7657 u88 88),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4027,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z984 u91 91),Z5298,(R Z984 u91 91),(R Z984 u91 91)⟩,⟨(R u39 Z1996 39),(R (R Z6341 u16 16) u80 80),(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u62 Z2964 62),Z7016,(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨(R u65 Z221 65),Z4316,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1161,Z5603,Z1161,Z1161⟩,⟨(R Z2212 u47 47),(R Z6486 u88 88),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u124 (R u120 Z3308 120) 124),(R Z7336 u88 88),(R u124 (R u120 Z3308 120) 124),(R u124 (R u120 Z3308 120) 124)⟩⟩,⟨⟨(R Z378 u16 16),Z4755,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u27 Z1414 27),Z6052,(R u27 Z1414 27),(R u27 Z1414 27)⟩,⟨Z2475,Z6632,Z2475,Z2475⟩,⟨Z3547,(R (R Z7470 u16 16) u80 80),Z3547,Z3547⟩⟩,⟨⟨(R (R u76 Z614 76) u80 80),(R (R Z5078 u20 20) u100 100),(R (R u76 Z614 76) u80 80),(R (R u76 Z614 76) u80 80)⟩,⟨(R Z1655 u80 80),Z6198,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2615 113),Z6848,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3756,Z7714,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4163,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1038 u88 88),(R (R Z5363 u20 20) u100 100),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u120 Z2076 120),Z6376,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R (R Z3051 u91 91) u127 127),(R (R Z7078 u16 16) u80 80),(R (R Z3051 u91 91) u127 127),(R (R Z3051 u91 91) u127 127)⟩⟩,⟨⟨Z281,Z4380,Z281,Z281⟩,⟨Z1215,Z5874,Z1215,Z1215⟩,⟨Z2247,Z6533,Z2247,Z2247⟩,⟨Z3339,(R (R Z7406 u16 16) u80 80),Z3339,Z3339⟩⟩,⟨⟨(R u65 Z441 65),(R Z4785 u20 20),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R (R u29 Z1483 29) u31 31) u61 61),Z6082,(R (R (R u29 Z1483 29) u31 31) u61 61),(R (R (R u29 Z1483 29) u31 31) u61 61)⟩,⟨(R u113 Z2510 113),Z6678,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3614,Z7518,Z3614,Z3614⟩⟩,⟨⟨(R Z696 u46 46),Z5110,(R Z696 u46 46),(R Z696 u46 46)⟩,⟨Z1736,Z6242,Z1736,Z1736⟩,⟨(R u124 (R u120 Z2672 120) 124),Z6873,(R u124 (R u120 Z2672 120) 124),(R u124 (R u120 Z2672 120) 124)⟩,⟨Z3797,Z7762,Z3797,Z3797⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4216 u100 100),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1096,Z5432,Z1096,Z1096⟩,⟨Z2145,Z6416,Z2145,Z2145⟩,⟨(R u124 Z3094 124),Z7157,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R u39 Z316 39),Z4447,(R u39 Z316 39),(R u39 Z316 39)⟩,⟨Z1321,(R Z5982 u88 88),Z1321,Z1321⟩,⟨(R u109 Z2313 109),Z6566,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3452,(R (R (R Z7432 u16 16) u80 80) u88 88),Z3452,Z3452⟩⟩,⟨⟨(R u76 Z500 76),(R Z4816 u100 100),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u93 Z1499 93),Z6116,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2528 49),Z6742,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3651,Z7614,Z3651,Z3651⟩⟩,⟨⟨(R Z774 u80 80),(R Z5193 u20 20),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1821,Z6284,Z1821,Z1821⟩,⟨(R u63 (R u39 Z2804 39) 63),(R (R Z6933 u16 16) u80 80),(R u63 (R u39 Z2804 39) 63),(R u63 (R u39 Z2804 39) 63)⟩,⟨Z3878,Z7801,Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3998,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z926,Z5230,Z926,Z926⟩,⟨(R u38 Z1936 38),(R (R Z6321 u16 16) u80 80),(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R u120 (R Z2892 u88 88) 120),Z6982,(R u120 (R Z2892 u88 88) 120),(R u120 (R Z2892 u88 88) 120)⟩⟩,⟨⟨(R u76 Z172 76),(R Z4286 u20 20),(R u76 Z172 76),(R u76 Z172 76)⟩,⟨(R Z1143 u88 88),(R Z5532 u100 100),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2188,(R Z6460 u88 88),Z2188,Z2188⟩,⟨(R u63 Z3216 63),(R (R Z7296 u16 16) u80 80),(R u63 Z3216 63),(R u63 Z3216 63)⟩⟩,⟨⟨Z357,(R Z4568 u100 100),Z357,Z357⟩,⟨(R u27 Z1364 27),Z6028,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u109 Z2421 109),Z6608,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3505,(R (R Z7455 u16 16) u80 80),Z3505,Z3505⟩⟩,⟨⟨(R u76 Z593 76),Z5058,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u93 Z1593 93),Z6162,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2586 49),(R Z6819 u88 88),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3719,(R Z7667 u88 88),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4124,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1017,(R (R Z5317 u20 20) u100 100),Z1017,Z1017⟩,⟨(R (R u39 (R Z2003 u37 37) 39) u47 47),(R (R Z6348 u16 16) u80 80),(R (R u39 (R Z2003 u37 37) 39) u47 47),(R (R u39 (R Z2003 u37 37) 39) u47 47)⟩,⟨(R u124 Z2976 124),(R (R Z7053 u16 16) u80 80),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z244,Z4325,Z244,Z244⟩,⟨(R Z1172 u31 31),Z5632,(R Z1172 u31 31),(R Z1172 u31 31)⟩,⟨Z2223,Z6498,Z2223,Z2223⟩,⟨Z3318,Z7363,Z3318,Z3318⟩⟩,⟨⟨Z386,Z4762,Z386,Z386⟩,⟨(R u76 Z1453 76),Z6060,(R u76 Z1453 76),(R u76 Z1453 76)⟩,⟨(R Z2484 u80 80),Z6648,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3566,(R (R Z7475 u16 16) u80 80),Z3566,Z3566⟩⟩,⟨⟨Z618,Z5088,Z618,Z618⟩,⟨Z1659,Z6208,Z1659,Z1659⟩,⟨(R (R Z2649 u56 56) u60 60),Z6853,(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩,⟨Z3762,Z7735,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4171,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1042,(R (R Z5375 u20 20) u100 100),Z1042,Z1042⟩,⟨(R u45 Z2090 45),Z6384,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u124 Z3082 124),(R Z7111 u88 88),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨Z290,Z4395,Z290,Z290⟩,⟨Z1254,Z5954,Z1254,Z1254⟩,⟨(R (R Z2268 u12 12) u60 60),Z6540,(R (R Z2268 u12 12) u60 60),(R (R Z2268 u12 12) u60 60)⟩,⟨Z3357,(R (R Z7413 u16 16) u80 80),Z3357,Z3357⟩⟩,⟨⟨Z476,(R Z4792 u20 20),Z476,Z476⟩,⟨(R u93 Z1487 93),Z6090,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2514 113),Z6696,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3618,Z7537,Z3618,Z3618⟩⟩,⟨⟨(R Z719 u80 80),Z5121,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R Z1762 u100 100),Z6256,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2719 113),Z6887,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3823,Z7775,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4232,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1106,Z5438,Z1106,Z1106⟩,⟨Z2152,Z6424,Z2152,Z2152⟩,⟨(R u124 Z3098 124),(R (R Z7195 u16 16) u80 80),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨Z328,Z4451,Z328,Z328⟩,⟨Z1328,Z5992,Z1328,Z1328⟩,⟨(R u109 Z2317 109),Z6574,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3458,(R (R Z7436 u16 16) u80 80),Z3458,Z3458⟩⟩,⟨⟨Z504,Z4827,Z504,Z504⟩,⟨(R u29 Z1503 29),Z6128,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2532 49),Z6770,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3675,(R Z7636 u88 88),Z3675,Z3675⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5198 u20 20) u100 100),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1825,(R (R Z6296 u16 16) u80 80),Z1825,Z1825⟩,⟨(R (R Z2839 u103 103) u127 127),(R (R Z6937 u16 16) u80 80),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩,⟨Z3882,Z7821,Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4008,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z933,Z5242,Z933,Z933⟩,⟨(R (R u38 (R Z1945 u37 37) 38) u46 46),(R (R Z6328 u16 16) u80 80),(R (R u38 (R Z1945 u37 37) 38) u46 46),(R (R u38 (R Z1945 u37 37) 38) u46 46)⟩,⟨(R u113 Z2928 113),Z6994,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z179,(R Z4291 u20 20),Z179,Z179⟩,⟨(R Z1147 u88 88),(R Z5545 u100 100),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2198,(R Z6470 u88 88),Z2198,Z2198⟩,⟨(R u63 (R (R (R Z3235 u31 31) u47 47) u61 61) 63),(R (R Z7301 u16 16) u80 80),(R u63 (R (R (R Z3235 u31 31) u47 47) u61 61) 63),(R u63 (R (R (R Z3235 u31 31) u47 47) u61 61) 63)⟩⟩,⟨⟨Z365,Z4655,Z365,Z365⟩,⟨(R u27 Z1374 27),Z6036,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R (R (R Z2458 u16 16) u46 46) u47 47),Z6616,(R (R (R Z2458 u16 16) u46 46) u47 47),(R (R (R Z2458 u16 16) u46 46) u47 47)⟩,⟨Z3527,(R (R Z7459 u16 16) u80 80),Z3527,Z3527⟩⟩,⟨⟨(R u76 Z600 76),(R Z5063 u100 100),(R u76 Z600 76),(R u76 Z600 76)⟩,⟨Z1624,(R (R Z6176 u16 16) u80 80),Z1624,Z1624⟩,⟨(R u49 Z2591 49),(R Z6828 u88 88),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3726,(R Z7671 u88 88),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4134,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1024,(R Z5329 u20 20),Z1024,Z1024⟩,⟨(R u39 (R u38 Z2034 38) 39),(R Z6356 u88 88),(R u39 (R u38 Z2034 38) 39),(R u39 (R u38 Z2034 38) 39)⟩,⟨(R Z2997 u126 126),(R (R Z7068 u16 16) u80 80),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z261,(R Z4331 u100 100),Z261,Z261⟩,⟨(R Z1196 u88 88),(R Z5711 u100 100),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2237,Z6506,Z2237,Z2237⟩,⟨Z3324,Z7382,Z3324,Z3324⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z4770,(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨(R u124 Z1457 124),Z6068,(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u49 Z2490 49),Z6660,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3579,(R (R Z7481 u16 16) u80 80),Z3579,Z3579⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5095,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6216,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R (R Z2653 u20 20) u56 56) u60 60),Z6857,(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R (R Z2653 u20 20) u56 56) u60 60)⟩,⟨Z3767,Z7747,Z3767,Z3767⟩⟩⟩,⟨⟨⟨Z88,Z4194,Z88,Z88⟩,⟨Z1065,(R Z5398 u20 20),Z1065,Z1065⟩,⟨(R u109 Z2110 109),Z6396,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u124 Z3086 124),Z7131,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R Z297 u102 102),Z4403,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u93 Z1287 93),Z5966,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u124 Z2274 124),Z6548,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z3382,(R (R Z7422 u16 16) u80 80),Z3382,Z3382⟩⟩,⟨⟨(R u76 Z488 76),Z4800,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u93 Z1491 93),Z6098,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2519 113),(R (R Z6716 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3633,Z7551,Z3633,Z3633⟩⟩,⟨⟨(R (R Z746 u16 16) u47 47),Z5142,(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,⟨Z1811,Z6264,Z1811,Z1811⟩,⟨(R u62 Z2743 62),Z6895,(R u62 Z2743 62),(R u62 Z2743 62)⟩,⟨Z3861,Z7781,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4254 u20 20),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1114,Z5459,Z1114,Z1114⟩,⟨(R Z2159 u46 46),Z6432,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u124 Z3102 124),(R (R Z7201 u16 16) u80 80),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨Z334,(R Z4516 u100 100),Z334,Z334⟩,⟨Z1341,Z6000,Z1341,Z1341⟩,⟨(R u109 Z2321 109),Z6582,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3464,(R (R Z7443 u16 16) u80 80),Z3464,Z3464⟩⟩,⟨⟨(R u27 Z524 27),Z4833,(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R u62 (R u29 Z1507 29) 62),Z6136,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u113 Z2553 113),(R (R Z6782 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3682,(R Z7645 u88 88),Z3682,Z3682⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5208,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1829,(R (R (R Z6302 u16 16) u80 80) u88 88),Z1829,Z1829⟩,⟨(R u120 Z2871 120),(R (R Z6941 u16 16) u80 80),(R u120 Z2871 120),(R u120 Z2871 120)⟩,⟨Z3886,Z7831,Z3886,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4022,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z968,Z5263,Z968,Z968⟩,⟨(R (R u38 (R Z1949 u37 37) 38) u46 46),(R (R Z6334 u16 16) u80 80),(R (R u38 (R Z1949 u37 37) 38) u46 46),(R (R u38 (R Z1949 u37 37) 38) u46 46)⟩,⟨Z2942,Z7002,Z2942,Z2942⟩⟩,⟨⟨Z194,(R Z4296 u20 20),Z194,Z194⟩,⟨Z1154,Z5572,Z1154,Z1154⟩,⟨Z2205,(R Z6478 u88 88),Z2205,Z2205⟩,⟨(R u63 (R u62 Z3268 62) 63),Z7311,(R u63 (R u62 Z3268 62) 63),(R u63 (R u62 Z3268 62) 63)⟩⟩,⟨⟨(R Z374 u16 16),Z4676,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R (R u27 Z1382 27) u31 31),(R (R Z6044 u16 16) u80 80),(R (R u27 Z1382 27) u31 31),(R (R u27 Z1382 27) u31 31)⟩,⟨Z2467,Z6624,Z2467,Z2467⟩,⟨Z3534,(R (R Z7464 u16 16) u80 80),Z3534,Z3534⟩⟩,⟨⟨(R u76 Z607 76),(R Z5073 u20 20),(R u76 Z607 76),(R u76 Z607 76)⟩,⟨(R (R Z1630 u16 16) u31 31),(R Z6188 u88 88),(R (R Z1630 u16 16) u31 31),(R (R Z1630 u16 16) u31 31)⟩,⟨(R u113 Z2605 113),Z6842,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3737,Z7689,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4147,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1031,(R Z5335 u20 20),Z1031,Z1031⟩,⟨(R u38 Z2041 38),Z6364,(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨(R u63 (R u27 Z3017 27) 63),(R (R Z7073 u16 16) u80 80),(R u63 (R u27 Z3017 27) 63),(R u63 (R u27 Z3017 27) 63)⟩⟩,⟨⟨(R u38 Z267 38),Z4351,(R u38 Z267 38),(R u38 Z267 38)⟩,⟨Z1200,Z5738,Z1200,Z1200⟩,⟨Z2241,Z6520,Z2241,Z2241⟩,⟨Z3331,(R (R Z7402 u16 16) u80 80),Z3331,Z3331⟩⟩,⟨⟨(R u1 Z408 1),Z4777,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1470 29),Z6076,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u113 Z2506 113),Z6668,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3594,(R (R Z7487 u16 16) u80 80),Z3594,Z3594⟩⟩,⟨⟨Z671,Z5104,Z671,Z671⟩,⟨Z1712,(R (R Z6233 u16 16) u80 80),Z1712,Z1712⟩,⟨(R u124 Z2663 124),Z6867,(R u124 Z2663 124),(R u124 Z2663 124)⟩,⟨Z3774,Z7751,Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4210,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u93 Z1082 93),(R Z5421 u100 100),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z2136,Z6408,Z2136,Z2136⟩,⟨(R u124 Z3090 124),Z7143,(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨Z308,(R Z4429 u100 100),Z308,Z308⟩,⟨Z1310,Z5974,Z1310,Z1310⟩,⟨(R u76 Z2281 76),Z6556,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3410,(R (R (R Z7426 u16 16) u80 80) u88 88),Z3410,Z3410⟩⟩,⟨⟨(R u76 Z496 76),Z4807,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R u93 Z1495 93),Z6108,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2524 49),(R (R Z6733 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3642,Z7596,Z3642,Z3642⟩⟩,⟨⟨Z768,(R Z5152 u100 100),Z768,Z768⟩,⟨(R Z1815 u100 100),Z6272,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u120 Z2773 120),(R (R Z6917 u16 16) u80 80),(R u120 Z2773 120),(R u120 Z2773 120)⟩,⟨Z3874,Z7797,Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4260 u20 20),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1120,Z5488,Z1120,Z1120⟩,⟨Z2177,Z6442,Z2177,Z2177⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7238,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z348 u103 103),Z4532,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1353,Z6008,Z1353,Z1353⟩,⟨(R u109 Z2325 109),Z6590,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3489,(R (R Z7447 u16 16) u80 80),Z3489,Z3489⟩⟩,⟨⟨(R u76 Z539 76),Z4854,(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u93 Z1527 93),Z6144,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2557 113),(R (R Z6786 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3706,(R Z7651 u88 88),Z3706,Z3706⟩⟩,⟨⟨(R Z905 u20 20),Z5215,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1833,(R (R Z6309 u16 16) u80 80),Z1833,Z1833⟩,⟨(R u120 Z2878 120),Z6951,(R u120 Z2878 120),(R u120 Z2878 120)⟩,Z3982⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3991,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z922,(R Z5225 u100 100),Z922,Z922⟩,⟨Z1838,(R (R Z6316 u16 16) u80 80),Z1838,Z1838⟩,⟨(R u120 (R Z2889 u88 88) 120),Z6966,(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩,⟨⟨(R (R Z165 u12 12) u20 20),(R (R Z4274 u20 20) u100 100),(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z1140,Z5514,Z1140,Z1140⟩,⟨Z2185,(R Z6454 u88 88),Z2185,Z2185⟩,⟨(R u62 (R (R Z3181 u46 46) u61 61) 62),Z7259,(R u62 (R (R Z3181 u46 46) u61 61) 62),(R u62 (R (R Z3181 u46 46) u61 61) 62)⟩⟩,⟨⟨Z353,(R Z4563 u100 100),Z353,Z353⟩,⟨Z1358,Z6020,Z1358,Z1358⟩,⟨(R u109 Z2362 109),Z6602,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3498,(R (R Z7452 u16 16) u80 80),Z3498,Z3498⟩⟩,⟨⟨Z551,Z4884,Z551,Z551⟩,⟨(R u93 Z1534 93),Z6154,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2577 49),Z6797,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3715,(R Z7658 u88 88),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4031,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z985,(R Z5313 u20 20),Z985,Z985⟩,⟨(R (R u39 (R Z1998 u37 37) 39) u47 47),(R (R Z6342 u16 16) u80 80),(R (R u39 (R Z1998 u37 37) 39) u47 47),(R (R u39 (R Z1998 u37 37) 39) u47 47)⟩,⟨(R u62 Z2965 62),Z7017,(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨(R u65 Z227 65),Z4318,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1167,(R Z5610 u100 100),Z1167,Z1167⟩,⟨(R Z2215 u47 47),(R Z6488 u88 88),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u124 Z3309 124),(R Z7341 u88 88),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩,⟨⟨(R Z379 u16 16),Z4757,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R (R (R Z1439 u12 12) u20 20) u60 60),(R Z6054 u88 88),(R (R (R Z1439 u12 12) u20 20) u60 60),(R (R (R Z1439 u12 12) u20 20) u60 60)⟩,⟨Z2478,Z6636,Z2478,Z2478⟩,⟨Z3550,(R (R Z7472 u16 16) u80 80),Z3550,Z3550⟩⟩,⟨⟨(R u76 Z615 76),(R Z5081 u20 20),(R u76 Z615 76),(R u76 Z615 76)⟩,⟨(R (R Z1656 u80 80) u88 88),Z6200,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2616 113),Z6849,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3758,Z7719,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4167,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1039,(R Z5366 u20 20),Z1039,Z1039⟩,⟨(R (R (R Z2078 u100 100) u102 102) u103 103),Z6378,(R (R (R Z2078 u100 100) u102 102) u103 103),(R (R (R Z2078 u100 100) u102 102) u103 103)⟩,⟨(R u124 Z3079 124),(R (R Z7080 u16 16) u80 80),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z284,(R Z4382 u100 100),Z284,Z284⟩,⟨(R (R Z1223 u20 20) u56 56),Z5898,(R (R Z1223 u20 20) u56 56),(R (R Z1223 u20 20) u56 56)⟩,⟨Z2253,Z6534,Z2253,Z2253⟩,⟨Z3351,(R (R Z7409 u16 16) u80 80),Z3351,Z3351⟩⟩,⟨⟨Z455,(R Z4786 u20 20),Z455,Z455⟩,⟨(R u93 Z1484 93),Z6084,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2511 113),Z6680,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3615,Z7530,Z3615,Z3615⟩⟩,⟨⟨Z714,Z5116,Z714,Z714⟩,⟨(R (R Z1759 u100 100) u102 102),(R Z6246 u88 88),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u49 Z2682 49),Z6877,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3799,Z7769,Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4227,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1098,(R Z5433 u100 100),Z1098,Z1098⟩,⟨Z2146,Z6418,Z2146,Z2146⟩,⟨(R u124 Z3095 124),Z7162,(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨(R u39 Z318 39),Z4448,(R u39 Z318 39),(R u39 Z318 39)⟩,⟨Z1322,(R Z5984 u88 88),Z1322,Z1322⟩,⟨(R u109 Z2314 109),Z6568,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3454,(R (R (R Z7433 u16 16) u80 80) u88 88),Z3454,Z3454⟩⟩,⟨⟨(R u76 Z501 76),Z4819,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨Z1500,Z6118,Z1500,Z1500⟩,⟨(R u49 Z2529 49),Z6755,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3671,Z7617,Z3671,Z3671⟩⟩,⟨⟨Z776,(R Z5194 u20 20),Z776,Z776⟩,⟨Z1822,Z6288,Z1822,Z1822⟩,⟨(R u63 (R u39 Z2807 39) 63),(R (R (R Z6934 u16 16) u80 80) u88 88),(R u63 (R u39 Z2807 39) 63),(R u63 (R u39 Z2807 39) 63)⟩,⟨Z3879,Z7802,Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3999,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z927,Z5236,Z927,Z927⟩,⟨(R u38 Z1937 38),(R (R Z6322 u16 16) u80 80),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u49 Z2895 49),Z6983,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z173,(R Z4288 u20 20),Z173,Z173⟩,⟨(R Z1144 u88 88),Z5535,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2189,(R Z6462 u88 88),Z2189,Z2189⟩,⟨(R u63 (R (R Z3232 u47 47) u61 61) 63),(R (R Z7297 u16 16) u80 80),(R u63 (R (R Z3232 u47 47) u61 61) 63),(R u63 (R (R Z3232 u47 47) u61 61) 63)⟩⟩,⟨⟨Z359,(R Z4572 u100 100),Z359,Z359⟩,⟨(R u27 Z1368 27),Z6030,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨Z2435,Z6610,Z2435,Z2435⟩,⟨Z3506,(R (R Z7456 u16 16) u80 80),Z3506,Z3506⟩⟩,⟨⟨(R u76 Z594 76),Z5059,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R (R Z1604 u91 91) u127 127),Z6164,(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨(R u49 Z2587 49),(R Z6820 u88 88),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3721,(R Z7668 u88 88),Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4126 u20 20),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1018,(R Z5321 u20 20),Z1018,Z1018⟩,⟨Z2030,Z6350,Z2030,Z2030⟩,⟨(R u124 Z2986 124),Z7059,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z247,Z4327,Z247,Z247⟩,⟨Z1192,Z5633,Z1192,Z1192⟩,⟨Z2224,Z6500,Z2224,Z2224⟩,⟨Z3319,Z7364,Z3319,Z3319⟩⟩,⟨⟨Z392,Z4763,Z392,Z392⟩,⟨(R u124 Z1454 124),Z6062,(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨(R Z2485 u80 80),Z6654,(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3570,(R (R Z7476 u16 16) u80 80),Z3570,Z3570⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5089,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6210,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R (R Z2650 u20 20) u56 56) u60 60),Z6854,(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R (R Z2650 u20 20) u56 56) u60 60)⟩,⟨Z3763,Z7740,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4172,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u29 Z1044 29),(R (R Z5376 u20 20) u100 100),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u45 Z2095 45),Z6386,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R u124 Z3083 124),(R Z7117 u88 88),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z294,Z4399,Z294,Z294⟩,⟨(R u29 (R u27 Z1255 27) 29),Z5956,(R u29 (R u27 Z1255 27) 29),(R u29 (R u27 Z1255 27) 29)⟩,⟨Z2269,Z6542,Z2269,Z2269⟩,⟨Z3359,(R (R Z7414 u16 16) u80 80),Z3359,Z3359⟩⟩,⟨⟨Z478,(R Z4793 u20 20),Z478,Z478⟩,⟨(R u93 Z1488 93),Z6092,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2515 113),Z6700,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3619,Z7538,Z3619,Z3619⟩⟩,⟨⟨(R Z720 u80 80),Z5122,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1765,Z6258,Z1765,Z1765⟩,⟨Z2731,Z6891,Z2731,Z2731⟩,⟨Z3830,Z7776,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4233,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1107,(R Z5454 u100 100),Z1107,Z1107⟩,⟨Z2156,Z6426,Z2156,Z2156⟩,⟨(R u124 Z3099 124),(R (R Z7196 u16 16) u80 80),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨Z329,Z4452,Z329,Z329⟩,⟨Z1329,Z5994,Z1329,Z1329⟩,⟨(R u109 Z2318 109),Z6576,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3460,(R (R Z7437 u16 16) u80 80),Z3460,Z3460⟩⟩,⟨⟨Z505,(R Z4828 u100 100),Z505,Z505⟩,⟨(R u62 (R u29 Z1504 29) 62),Z6130,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u113 Z2549 113),Z6772,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3677,(R Z7639 u88 88),Z3677,Z3677⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5201 u20 20),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1826,(R (R Z6298 u16 16) u80 80),Z1826,Z1826⟩,⟨(R u120 Z2867 120),(R (R Z6938 u16 16) u80 80),(R u120 Z2867 120),(R u120 Z2867 120)⟩,⟨Z3883,Z7822,Z3883,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4010 u100 100),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z934,(R Z5258 u100 100),Z934,Z934⟩,⟨(R (R u38 (R Z1946 u37 37) 38) u46 46),(R (R Z6329 u16 16) u80 80),(R (R u38 (R Z1946 u37 37) 38) u46 46),(R (R u38 (R Z1946 u37 37) 38) u46 46)⟩,⟨(R u113 Z2933 113),Z6995,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u76 Z181 76),(R Z4292 u20 20),(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1148,(R Z5546 u100 100),Z1148,Z1148⟩,⟨Z2199,(R Z6472 u88 88),Z2199,Z2199⟩,⟨(R u63 (R (R (R Z3237 u31 31) u47 47) u61 61) 63),(R (R Z7304 u16 16) u80 80),(R u63 (R (R (R Z3237 u31 31) u47 47) u61 61) 63),(R u63 (R (R (R Z3237 u31 31) u47 47) u61 61) 63)⟩⟩,⟨⟨Z366,Z4656,Z366,Z366⟩,⟨(R u27 Z1376 27),Z6038,(R u27 Z1376 27),(R u27 Z1376 27)⟩,⟨(R (R (R Z2459 u16 16) u46 46) u47 47),Z6618,(R (R (R Z2459 u16 16) u46 46) u47 47),(R (R (R Z2459 u16 16) u46 46) u47 47)⟩,⟨Z3528,(R (R Z7460 u16 16) u80 80),Z3528,Z3528⟩⟩,⟨⟨(R u76 Z601 76),Z5066,(R u76 Z601 76),(R u76 Z601 76)⟩,⟨(R (R Z1627 u16 16) u31 31),Z6178,(R (R Z1627 u16 16) u31 31),(R (R Z1627 u16 16) u31 31)⟩,⟨(R u113 Z2602 113),Z6839,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3729,(R Z7672 u88 88),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4135,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1025,(R (R Z5330 u20 20) u100 100),Z1025,Z1025⟩,⟨(R u39 Z2035 39),Z6358,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨Z2999,(R (R (R Z7070 u16 16) u80 80) u88 88),Z2999,Z2999⟩⟩,⟨⟨(R u38 Z262 38),(R Z4332 u100 100),(R u38 Z262 38),(R u38 Z262 38)⟩,⟨(R Z1197 u88 88),(R Z5712 u100 100),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2238,Z6508,Z2238,Z2238⟩,⟨Z3325,Z7386,Z3325,Z3325⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z4771,(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨(R u124 (R u76 Z1458 76) 124),Z6070,(R u124 (R u76 Z1458 76) 124),(R u124 (R u76 Z1458 76) 124)⟩,⟨(R u49 Z2496 49),Z6662,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3585,(R (R Z7482 u16 16) u80 80),Z3585,Z3585⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5096,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6220,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R (R Z2654 u20 20) u56 56) u60 60),Z6862,(R (R (R Z2654 u20 20) u56 56) u60 60),(R (R (R Z2654 u20 20) u56 56) u60 60)⟩,⟨Z3769,Z7748,Z3769,Z3769⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4195,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u93 Z1070 93),(R Z5403 u20 20),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u109 Z2116 109),Z6398,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u124 Z3087 124),Z7136,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R Z298 u102 102),Z4404,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u93 Z1299 93),Z5968,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u76 Z2275 76),Z6550,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3393,(R (R (R Z7423 u16 16) u80 80) u88 88),Z3393,Z3393⟩⟩,⟨⟨(R u76 Z489 76),Z4802,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u93 Z1492 93),Z6100,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2521 113),Z6721,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3637,(R Z7567 u88 88),Z3637,Z3637⟩⟩,⟨⟨(R (R (R Z747 u16 16) u31 31) u47 47),Z5143,(R (R (R Z747 u16 16) u31 31) u47 47),(R (R (R Z747 u16 16) u31 31) u47 47)⟩,⟨(R (R Z1812 u100 100) u103 103),Z6266,(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u62 (R u38 Z2751 38) 62),Z6896,(R u62 (R u38 Z2751 38) 62),(R u62 (R u38 Z2751 38) 62)⟩,⟨Z3866,Z7784,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4256 u20 20),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1116,(R Z5466 u100 100),Z1116,Z1116⟩,⟨(R Z2161 u46 46),Z6434,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u124 Z3103 124),Z7205,(R u124 Z3103 124),(R u124 Z3103 124)⟩⟩,⟨⟨Z340,Z4527,Z340,Z340⟩,⟨Z1347,Z6002,Z1347,Z1347⟩,⟨(R u109 Z2322 109),Z6584,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3465,(R (R Z7444 u16 16) u80 80),Z3465,Z3465⟩⟩,⟨⟨Z525,(R Z4849 u100 100),Z525,Z525⟩,⟨(R u29 Z1508 29),Z6138,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2554 113),(R (R Z6783 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3684,(R Z7646 u88 88),Z3684,Z3684⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5209,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1830,(R (R (R Z6304 u16 16) u80 80) u88 88),Z1830,Z1830⟩,⟨(R u120 Z2872 120),(R (R Z6944 u16 16) u80 80),(R u120 Z2872 120),(R u120 Z2872 120)⟩,⟨(R Z3910 u20 20),Z7847,(R Z3910 u20 20),(R Z3910 u20 20)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4023,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z969,(R Z5270 u100 100),Z969,Z969⟩,⟨(R u39 Z1983 39),(R (R Z6336 u16 16) u80 80),(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨Z2946,Z7003,Z2946,Z2946⟩⟩,⟨⟨(R u1 Z195 1),Z4313,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1155,(R Z5598 u100 100),Z1155,Z1155⟩,⟨Z2209,(R Z6480 u88 88),Z2209,Z2209⟩,⟨(R u63 Z3274 63),Z7313,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R Z375 u16 16),(R Z4752 u20 20),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R (R u27 Z1383 27) u31 31),Z6046,(R (R u27 Z1383 27) u31 31),(R (R u27 Z1383 27) u31 31)⟩,⟨Z2469,Z6625,Z2469,Z2469⟩,⟨Z3540,(R (R Z7466 u16 16) u80 80),Z3540,Z3540⟩⟩,⟨⟨(R u76 Z611 76),(R Z5074 u20 20),(R u76 Z611 76),(R u76 Z611 76)⟩,⟨(R (R Z1631 u16 16) u31 31),Z6192,(R (R Z1631 u16 16) u31 31),(R (R Z1631 u16 16) u31 31)⟩,⟨(R u113 Z2612 113),Z6844,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3738,Z7690,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4148,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1035,(R (R Z5342 u20 20) u100 100),Z1035,Z1035⟩,⟨(R u38 Z2043 38),Z6366,(R u38 Z2043 38),(R u38 Z2043 38)⟩,⟨(R u63 (R u27 Z3018 27) 63),(R (R Z7074 u16 16) u80 80),(R u63 (R u27 Z3018 27) 63),(R u63 (R u27 Z3018 27) 63)⟩⟩,⟨⟨Z268,Z4369,Z268,Z268⟩,⟨Z1203,(R Z5769 u100 100),Z1203,Z1203⟩,⟨Z2242,Z6524,Z2242,Z2242⟩,⟨Z3333,(R (R Z7403 u16 16) u80 80),Z3333,Z3333⟩⟩,⟨⟨(R u1 Z421 1),Z4778,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u29 Z1471 29),Z6078,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u113 Z2507 113),Z6672,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3595,(R (R Z7488 u16 16) u80 80),Z3595,Z3595⟩⟩,⟨⟨(R (R Z693 u16 16) u46 46),(R Z5105 u100 100),(R (R Z693 u16 16) u46 46),(R (R Z693 u16 16) u46 46)⟩,⟨(R u38 Z1723 38),(R (R Z6236 u16 16) u80 80),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u124 (R u120 Z2665 120) 124),Z6868,(R u124 (R u120 Z2665 120) 124),(R u124 (R u120 Z2665 120) 124)⟩,⟨Z3793,Z7752,Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4211,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u93 Z1083 93),Z5424,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z2138,Z6410,Z2138,Z2138⟩,⟨(R u124 Z3091 124),Z7152,(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨(R u39 Z309 39),(R Z4431 u100 100),(R u39 Z309 39),(R u39 Z309 39)⟩,⟨Z1311,Z5976,Z1311,Z1311⟩,⟨(R u124 (R u76 Z2284 76) 124),Z6560,(R u124 (R u76 Z2284 76) 124),(R u124 (R u76 Z2284 76) 124)⟩,⟨Z3413,(R (R (R Z7427 u16 16) u80 80) u88 88),Z3413,Z3413⟩⟩,⟨⟨(R u76 Z497 76),Z4808,(R u76 Z497 76),(R u76 Z497 76)⟩,⟨(R u93 Z1496 93),(R (R Z6110 u16 16) u80 80),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2525 49),Z6738,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3644,Z7598,Z3644,Z3644⟩⟩,⟨⟨(R Z771 u80 80),Z5172,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R Z1817 u103 103),Z6276,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R (R Z2785 u102 102) u126 126),Z6922,(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩,⟨Z3875,Z7798,Z3875,Z3875⟩⟩⟩,⟨⟨⟨Z141,(R Z4262 u20 20),Z141,Z141⟩,⟨Z1121,Z5489,Z1121,Z1121⟩,⟨Z2180,Z6444,Z2180,Z2180⟩,⟨(R u62 Z3169 62),Z7239,(R u62 Z3169 62),(R u62 Z3169 62)⟩⟩,⟨⟨(R Z349 u103 103),Z4533,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1354,Z6010,Z1354,Z1354⟩,⟨(R u109 Z2326 109),Z6592,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3491,(R (R Z7448 u16 16) u80 80),Z3491,Z3491⟩⟩,⟨⟨(R u76 Z542 76),(R Z4861 u100 100),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u93 Z1528 93),Z6146,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2558 113),(R (R Z6787 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3707,(R Z7653 u88 88),Z3707,Z3707⟩⟩,⟨⟨(R Z906 u20 20),Z5216,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1834,(R (R Z6310 u16 16) u80 80),Z1834,Z1834⟩,⟨(R u120 Z2880 120),Z6954,(R u120 Z2880 120),(R u120 Z2880 120)⟩,Z3983⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3994,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z923,Z5228,Z923,Z923⟩,⟨(R u109 Z1917 109),(R (R Z6318 u16 16) u80 80),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u120 (R Z2890 u88 88) 120),(R Z6975 u88 88),(R u120 (R Z2890 u88 88) 120),(R u120 (R Z2890 u88 88) 120)⟩⟩,⟨⟨(R (R Z166 u12 12) u20 20),(R (R Z4275 u20 20) u100 100),(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨Z1141,Z5515,Z1141,Z1141⟩,⟨Z2186,(R Z6456 u88 88),Z2186,Z2186⟩,⟨(R u62 (R (R Z3182 u46 46) u61 61) 62),Z7277,(R u62 (R (R Z3182 u46 46) u61 61) 62),(R u62 (R (R Z3182 u46 46) u61 61) 62)⟩⟩,⟨⟨Z354,(R Z4564 u100 100),Z354,Z354⟩,⟨Z1359,Z6022,Z1359,Z1359⟩,⟨(R u109 Z2409 109),Z6604,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3500,(R (R Z7453 u16 16) u80 80),Z3500,Z3500⟩⟩,⟨⟨Z556,Z4889,Z556,Z556⟩,⟨(R u93 Z1581 93),Z6156,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2578 49),Z6805,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3716,(R Z7659 u88 88),Z3716,Z3716⟩⟩⟩,⟨⟨⟨Z35,Z4032,Z35,Z35⟩,⟨(R Z986 u91 91),(R Z5314 u20 20),(R Z986 u91 91),(R Z986 u91 91)⟩,⟨(R (R u39 (R Z1999 u37 37) 39) u47 47),(R (R Z6344 u16 16) u80 80),(R (R u39 (R Z1999 u37 37) 39) u47 47),(R (R u39 (R Z1999 u37 37) 39) u47 47)⟩,⟨(R Z2970 u60 60),Z7021,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u65 Z232 65),Z4319,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1169 u31 31),(R Z5611 u100 100),(R Z1169 u31 31),(R Z1169 u31 31)⟩,⟨Z2217,(R Z6492 u88 88),Z2217,Z2217⟩,⟨(R u120 Z3310 120),Z7361,(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩,⟨⟨Z380,(R Z4758 u100 100),Z380,Z380⟩,⟨(R u76 Z1451 76),(R Z6056 u88 88),(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨Z2482,Z6640,Z2482,Z2482⟩,⟨Z3551,(R (R Z7473 u16 16) u80 80),Z3551,Z3551⟩⟩,⟨⟨(R (R u76 Z616 76) u80 80),(R Z5082 u20 20),(R (R u76 Z616 76) u80 80),(R (R u76 Z616 76) u80 80)⟩,⟨(R (R Z1657 u80 80) u88 88),Z6202,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2617 113),Z6850,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3759,Z7733,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4168,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1040 u88 88),(R Z5367 u20 20),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z2083,Z6380,Z2083,Z2083⟩,⟨(R u124 Z3080 124),(R (R Z7081 u16 16) u80 80),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z285,(R Z4383 u100 100),Z285,Z285⟩,⟨(R (R Z1224 u20 20) u56 56),Z5910,(R (R Z1224 u20 20) u56 56),(R (R Z1224 u20 20) u56 56)⟩,⟨(R (R Z2265 u12 12) u60 60),Z6536,(R (R Z2265 u12 12) u60 60),(R (R Z2265 u12 12) u60 60)⟩,⟨Z3352,(R (R Z7410 u16 16) u80 80),Z3352,Z3352⟩⟩,⟨⟨Z459,(R Z4788 u20 20),Z459,Z459⟩,⟨(R u93 Z1485 93),Z6086,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2512 113),Z6688,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3616,Z7532,Z3616,Z3616⟩⟩,⟨⟨Z715,(R Z5117 u100 100),Z715,Z715⟩,⟨(R (R Z1760 u100 100) u102 102),Z6252,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R (R Z2705 u37 37) u61 61),Z6882,(R (R Z2705 u37 37) u61 61),(R (R Z2705 u37 37) u61 61)⟩,⟨Z3800,Z7770,Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4228,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1099,Z5436,Z1099,Z1099⟩,⟨Z2150,Z6420,Z2150,Z2150⟩,⟨(R u124 Z3096 124),(R (R Z7192 u16 16) u80 80),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨(R u39 Z320 39),Z4449,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1323,Z5988,Z1323,Z1323⟩,⟨(R u109 Z2315 109),Z6570,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3455,(R (R Z7434 u16 16) u80 80),Z3455,Z3455⟩⟩,⟨⟨Z502,Z4820,Z502,Z502⟩,⟨(R u29 Z1501 29),Z6120,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2530 49),Z6757,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3672,(R Z7633 u88 88),Z3672,Z3672⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5195 u20 20),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1823,Z6292,Z1823,Z1823⟩,⟨(R u120 Z2817 120),(R (R Z6935 u16 16) u80 80),(R u120 Z2817 120),(R u120 Z2817 120)⟩,⟨Z3880,Z7807,Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4006,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z930,(R Z5237 u100 100),Z930,Z930⟩,⟨(R u38 Z1940 38),(R (R Z6324 u16 16) u80 80),(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R u49 Z2907 49),Z6987,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R u76 Z175 76),(R Z4289 u20 20),(R u76 Z175 76),(R u76 Z175 76)⟩,⟨(R Z1145 u88 88),Z5536,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2191,(R Z6464 u88 88),Z2191,Z2191⟩,⟨(R u63 (R (R Z3233 u31 31) u61 61) 63),(R (R Z7298 u16 16) u80 80),(R u63 (R (R Z3233 u31 31) u61 61) 63),(R u63 (R (R Z3233 u31 31) u61 61) 63)⟩⟩,⟨⟨Z360,Z4651,Z360,Z360⟩,⟨(R u27 Z1369 27),Z6032,(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨(R (R Z2456 u46 46) u47 47),Z6612,(R (R Z2456 u46 46) u47 47),(R (R Z2456 u46 46) u47 47)⟩,⟨Z3521,(R (R Z7457 u16 16) u80 80),Z3521,Z3521⟩⟩,⟨⟨(R u76 Z595 76),Z5060,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1606,Z6168,Z1606,Z1606⟩,⟨(R u49 Z2588 49),(R Z6822 u88 88),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3722,(R Z7669 u88 88),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4128 u20 20),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1019,(R Z5322 u20 20),Z1019,Z1019⟩,⟨(R u39 (R u38 Z2031 38) 39),Z6352,(R u39 (R u38 Z2031 38) 39),(R u39 (R u38 Z2031 38) 39)⟩,⟨(R u124 Z2987 124),Z7061,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z249,Z4328,Z249,Z249⟩,⟨Z1193,Z5638,Z1193,Z1193⟩,⟨Z2235,Z6502,Z2235,Z2235⟩,⟨Z3320,Z7370,Z3320,Z3320⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R Z4768 u20 20),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R u124 (R u76 Z1455 76) 124),Z6064,(R u124 (R u76 Z1455 76) 124),(R u124 (R u76 Z1455 76) 124)⟩,⟨(R Z2486 u80 80),Z6656,(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3572,(R (R Z7477 u16 16) u80 80),Z3572,Z3572⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5091,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6212,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2651 u20 20) u56 56),Z6855,(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩,⟨Z3764,Z7741,Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4190 u20 20),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u29 Z1051 29),(R (R Z5377 u20 20) u100 100),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R u45 Z2096 45),Z6388,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R u124 Z3084 124),Z7128,(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨(R Z295 u102 102),Z4401,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u29 (R u27 Z1267 27) 29),Z5958,(R u29 (R u27 Z1267 27) 29),(R u29 (R u27 Z1267 27) 29)⟩,⟨(R u124 Z2271 124),Z6544,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨Z3366,(R (R Z7416 u16 16) u80 80),Z3366,Z3366⟩⟩,⟨⟨(R Z483 u12 12),(R Z4794 u20 20),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u93 Z1489 93),Z6094,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2517 113),Z6705,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3620,Z7546,Z3620,Z3620⟩⟩,⟨⟨(R Z721 u80 80),(R Z5138 u100 100),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u39 Z1770 39),Z6260,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨Z2734,Z6892,Z2734,Z2734⟩,⟨Z3847,Z7777,Z3847,Z3847⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4235,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1108,Z5457,Z1108,Z1108⟩,⟨(R Z2157 u46 46),Z6428,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u124 Z3100 124),(R (R Z7199 u16 16) u80 80),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨Z331,(R Z4514 u100 100),Z331,Z331⟩,⟨Z1330,Z5996,Z1330,Z1330⟩,⟨(R u109 Z2319 109),Z6578,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3462,(R (R Z7438 u16 16) u80 80),Z3462,Z3462⟩⟩,⟨⟨Z510,Z4831,Z510,Z510⟩,⟨(R u29 Z1505 29),Z6132,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2551 113),Z6778,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3679,(R Z7643 u88 88),Z3679,Z3679⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5202 u20 20),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1827,(R (R Z6300 u16 16) u80 80),Z1827,Z1827⟩,⟨(R u120 Z2868 120),(R (R Z6939 u16 16) u80 80),(R u120 Z2868 120),(R u120 Z2868 120)⟩,⟨Z3884,Z7826,Z3884,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4011 u100 100),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z936,Z5261,Z936,Z936⟩,⟨(R u38 (R Z1947 u37 37) 38),(R (R Z6330 u16 16) u80 80),(R u38 (R Z1947 u37 37) 38),(R u38 (R Z1947 u37 37) 38)⟩,⟨(R u113 Z2934 113),Z6996,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u76 Z184 76),(R Z4293 u20 20),(R u76 Z184 76),(R u76 Z184 76)⟩,⟨Z1149,Z5566,Z1149,Z1149⟩,⟨Z2203,(R Z6474 u88 88),Z2203,Z2203⟩,⟨Z3264,(R (R Z7305 u16 16) u80 80),Z3264,Z3264⟩⟩,⟨⟨Z369,Z4673,Z369,Z369⟩,⟨(R u27 Z1380 27),Z6040,(R u27 Z1380 27),(R u27 Z1380 27)⟩,⟨(R (R Z2460 u16 16) u47 47),Z6620,(R (R Z2460 u16 16) u47 47),(R (R Z2460 u16 16) u47 47)⟩,⟨Z3531,(R (R Z7461 u16 16) u80 80),Z3531,Z3531⟩⟩,⟨⟨(R u76 Z605 76),Z5067,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R Z1628 u31 31),Z6180,(R Z1628 u31 31),(R Z1628 u31 31)⟩,⟨(R u113 Z2603 113),Z6840,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3733,(R Z7683 u88 88),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4136,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1029,(R Z5333 u20 20),Z1029,Z1029⟩,⟨(R u39 Z2037 39),Z6360,(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨(R u63 Z3011 63),(R (R Z7071 u16 16) u80 80),(R u63 Z3011 63),(R u63 Z3011 63)⟩⟩,⟨⟨(R u38 Z263 38),Z4343,(R u38 Z263 38),(R u38 Z263 38)⟩,⟨(R Z1198 u88 88),Z5732,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2239,Z6512,Z2239,Z2239⟩,⟨Z3327,(R (R (R Z7399 u16 16) u80 80) u88 88),Z3327,Z3327⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z4773,(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨(R u124 (R u76 Z1459 76) 124),Z6072,(R u124 (R u76 Z1459 76) 124),(R u124 (R u76 Z1459 76) 124)⟩,⟨(R u49 Z2497 49),Z6664,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3589,(R (R Z7484 u16 16) u80 80),Z3589,Z3589⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5097,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6224,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u124 (R u120 Z2659 120) 124),Z6863,(R u124 (R u120 Z2659 120) 124),(R u124 (R u120 Z2659 120) 124)⟩,⟨Z3771,Z7749,Z3771,Z3771⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4196,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u93 Z1076 93),Z5418,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u109 Z2121 109),(R Z6402 u88 88),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u124 Z3088 124),Z7138,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R Z299 u102 102),Z4426,(R Z299 u102 102),(R Z299 u102 102)⟩,⟨(R Z1304 u91 91),(R (R Z5970 u16 16) u80 80),(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨(R u124 (R u76 Z2278 76) 124),Z6552,(R u124 (R u76 Z2278 76) 124),(R u124 (R u76 Z2278 76) 124)⟩,⟨Z3395,(R (R (R Z7424 u16 16) u80 80) u88 88),Z3395,Z3395⟩⟩,⟨⟨Z491,(R Z4803 u100 100),Z491,Z491⟩,⟨(R u93 Z1493 93),Z6102,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2522,Z6722,Z2522,Z2522⟩,⟨Z3639,(R Z7568 u88 88),Z3639,Z3639⟩⟩,⟨⟨(R (R (R Z748 u16 16) u31 31) u47 47),(R Z5150 u100 100),(R (R (R Z748 u16 16) u31 31) u47 47),(R (R (R Z748 u16 16) u31 31) u47 47)⟩,⟨(R (R Z1813 u100 100) u103 103),Z6268,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u62 (R u38 Z2754 38) 62),Z6908,(R u62 (R u38 Z2754 38) 62),(R u62 (R u38 Z2754 38) 62)⟩,⟨Z3868,Z7785,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4258 u20 20),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1118,(R Z5467 u100 100),Z1118,Z1118⟩,⟨Z2171,Z6436,Z2171,Z2171⟩,⟨(R u124 Z3104 124),Z7208,(R u124 Z3104 124),(R u124 Z3104 124)⟩⟩,⟨⟨Z343,Z4528,Z343,Z343⟩,⟨Z1348,Z6004,Z1348,Z1348⟩,⟨(R u109 Z2323 109),Z6586,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3467,(R (R Z7445 u16 16) u80 80),Z3467,Z3467⟩⟩,⟨⟨(R u27 Z528 27),Z4852,(R u27 Z528 27),(R u27 Z528 27)⟩,⟨(R u62 (R u29 Z1509 29) 62),Z6140,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u113 Z2555 113),(R (R Z6784 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3688,(R Z7647 u88 88),Z3688,Z3688⟩⟩,⟨⟨Z883,Z5211,Z883,Z883⟩,⟨Z1831,(R (R Z6306 u16 16) u80 80),Z1831,Z1831⟩,⟨(R u120 Z2874 120),(R (R Z6945 u16 16) u80 80),(R u120 Z2874 120),(R u120 Z2874 120)⟩,Z3978⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4025,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z972,(R Z5272 u100 100),Z972,Z972⟩,⟨(R u39 Z1984 39),(R (R Z6337 u16 16) u80 80),(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u62 Z2952 62),Z7004,(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨(R u1 Z206 1),Z4314,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1158,Z5601,Z1158,Z1158⟩,⟨(R Z2210 u47 47),(R Z6482 u88 88),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u62 Z3280 62),Z7318,(R u62 Z3280 62),(R u62 Z3280 62)⟩⟩,⟨⟨Z376,Z4753,Z376,Z376⟩,⟨(R (R u27 Z1386 27) u31 31),Z6048,(R (R u27 Z1386 27) u31 31),(R (R u27 Z1386 27) u31 31)⟩,⟨Z2472,Z6628,Z2472,Z2472⟩,⟨Z3545,(R (R Z7467 u16 16) u80 80),Z3545,Z3545⟩⟩,⟨⟨(R (R u76 Z612 76) u80 80),(R Z5075 u20 20),(R (R u76 Z612 76) u80 80),(R (R u76 Z612 76) u80 80)⟩,⟨(R (R Z1653 u80 80) u88 88),Z6194,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2613 113),Z6846,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3739,Z7697,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4151 u100 100),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1036 u88 88),(R Z5345 u20 20),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u38 Z2045 38),Z6368,(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R u124 Z3028 124),(R (R Z7075 u16 16) u80 80),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z275,Z4378,Z275,Z275⟩,⟨Z1204,(R Z5774 u100 100),Z1204,Z1204⟩,⟨Z2243,Z6528,Z2243,Z2243⟩,⟨Z3335,(R (R Z7404 u16 16) u80 80),Z3335,Z3335⟩⟩,⟨⟨Z429,Z4779,Z429,Z429⟩,⟨(R u29 Z1477 29),Z6080,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 Z2508 113),Z6674,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3596,Z7497,Z3596,Z3596⟩⟩,⟨⟨(R (R Z694 u16 16) u46 46),Z5108,(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,⟨(R u38 Z1729 38),Z6238,(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R u120 Z2667 120),Z6870,(R u120 Z2667 120),(R u120 Z2667 120)⟩,⟨Z3794,Z7753,Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4212,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u93 Z1088 93),Z5425,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z2139,Z6412,Z2139,Z2139⟩,⟨(R u124 Z3092 124),Z7154,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R u39 Z310 39),(R Z4432 u100 100),(R u39 Z310 39),(R u39 Z310 39)⟩,⟨Z1315,Z5978,Z1315,Z1315⟩,⟨(R u124 (R u76 Z2287 76) 124),Z6562,(R u124 (R u76 Z2287 76) 124),(R u124 (R u76 Z2287 76) 124)⟩,⟨Z3417,(R (R (R Z7428 u16 16) u80 80) u88 88),Z3417,Z3417⟩⟩,⟨⟨(R u76 Z498 76),Z4813,(R u76 Z498 76),(R u76 Z498 76)⟩,⟨(R u93 Z1497 93),(R (R Z6112 u16 16) u80 80),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2526 49),Z6739,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3647,Z7604,Z3647,Z3647⟩⟩,⟨⟨(R Z772 u80 80),Z5173,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1819,Z6278,Z1819,Z1819⟩,⟨Z2787,Z6931,Z2787,Z2787⟩,⟨Z3876,Z7799,Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R Z4270 u20 20),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z1127,Z5494,Z1127,Z1127⟩,⟨Z2182,Z6448,Z2182,Z2182⟩,⟨(R u62 Z3176 62),Z7241,(R u62 Z3176 62),(R u62 Z3176 62)⟩⟩,⟨⟨(R Z350 u103 103),Z4534,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1355,Z6012,Z1355,Z1355⟩,⟨(R u109 Z2328 109),Z6594,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3493,(R (R Z7449 u16 16) u80 80),Z3493,Z3493⟩⟩,⟨⟨(R u76 Z543 76),(R Z4862 u100 100),(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u93 Z1529 93),Z6148,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨Z2574,(R (R Z6790 u16 16) u80 80),Z2574,Z2574⟩,⟨Z3708,(R Z7654 u88 88),Z3708,Z3708⟩⟩,⟨⟨(R Z907 u20 20),Z5217,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1835,(R (R Z6312 u16 16) u80 80),Z1835,Z1835⟩,⟨(R u120 Z2883 120),Z6961,(R u120 Z2883 120),(R u120 Z2883 120)⟩,(R Z3986 u20 20)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3995,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z924,Z5229,Z924,Z924⟩,⟨(R (R Z1920 u102 102) u103 103),(R (R Z6320 u16 16) u80 80),(R (R Z1920 u102 102) u103 103),(R (R Z1920 u102 102) u103 103)⟩,⟨(R u120 (R Z2891 u88 88) 120),(R Z6981 u88 88),(R u120 (R Z2891 u88 88) 120),(R u120 (R Z2891 u88 88) 120)⟩⟩,⟨⟨(R (R Z167 u12 12) u20 20),(R (R Z4276 u20 20) u100 100),(R (R Z167 u12 12) u20 20),(R (R Z167 u12 12) u20 20)⟩,⟨(R Z1142 u88 88),Z5516,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2187,(R Z6458 u88 88),Z2187,Z2187⟩,⟨(R u62 (R (R Z3183 u46 46) u61 61) 62),Z7291,(R u62 (R (R Z3183 u46 46) u61 61) 62),(R u62 (R (R Z3183 u46 46) u61 61) 62)⟩⟩,⟨⟨Z356,(R Z4567 u100 100),Z356,Z356⟩,⟨(R u27 Z1362 27),Z6024,(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u109 Z2412 109),Z6606,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3501,(R (R Z7454 u16 16) u80 80),Z3501,Z3501⟩⟩,⟨⟨(R Z564 u91 91),(R Z5057 u20 20),(R Z564 u91 91),(R Z564 u91 91)⟩,⟨(R u93 Z1582 93),Z6158,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2579 49),Z6817,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3718,(R Z7660 u88 88),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4123,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z988 u91 91),(R Z5316 u20 20),(R Z988 u91 91),(R Z988 u91 91)⟩,⟨(R (R u39 (R Z2001 u37 37) 39) u47 47),(R (R Z6346 u16 16) u80 80),(R (R u39 (R Z2001 u37 37) 39) u47 47),(R (R u39 (R Z2001 u37 37) 39) u47 47)⟩,⟨(R u124 Z2975 124),Z7030,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u65 Z233 65),Z4320,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1170 u31 31),(R Z5612 u100 100),(R Z1170 u31 31),(R Z1170 u31 31)⟩,⟨Z2220,Z6496,Z2220,Z2220⟩,⟨Z3317,Z7362,Z3317,Z3317⟩⟩,⟨⟨Z383,Z4761,Z383,Z383⟩,⟨(R u124 Z1452 124),Z6058,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R Z2483 u80 80),Z6644,(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3564,(R (R Z7474 u16 16) u80 80),Z3564,Z3564⟩⟩,⟨⟨(R (R u76 Z617 76) u80 80),(R Z5083 u20 20),(R (R u76 Z617 76) u80 80),(R (R u76 Z617 76) u80 80)⟩,⟨(R (R Z1658 u80 80) u88 88),Z6204,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨Z2628,Z6851,Z2628,Z2628⟩,⟨Z3761,Z7734,Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4170,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1041 u88 88),(R Z5368 u20 20),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u45 Z2084 45),Z6382,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u124 Z3081 124),(R Z7108 u88 88),(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩,⟨⟨Z287,(R Z4384 u100 100),Z287,Z287⟩,⟨(R (R Z1226 u20 20) u56 56),Z5914,(R (R Z1226 u20 20) u56 56),(R (R Z1226 u20 20) u56 56)⟩,⟨(R (R Z2266 u12 12) u60 60),Z6538,(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,⟨Z3353,(R (R (R Z7411 u16 16) u80 80) u88 88),Z3353,Z3353⟩⟩,⟨⟨Z465,(R (R Z4789 u20 20) u100 100),Z465,Z465⟩,⟨(R u93 Z1486 93),Z6088,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2513 113),Z6692,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3617,Z7533,Z3617,Z3617⟩⟩,⟨⟨(R Z718 u80 80),Z5120,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R (R Z1761 u100 100) u102 102),Z6254,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u113 Z2708 113),(R (R Z6886 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3808,Z7774,Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4231,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1105,Z5437,Z1105,Z1105⟩,⟨Z2151,Z6422,Z2151,Z2151⟩,⟨(R u124 Z3097 124),(R (R Z7193 u16 16) u80 80),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨Z321,Z4450,Z321,Z321⟩,⟨Z1327,Z5990,Z1327,Z1327⟩,⟨(R u109 Z2316 109),Z6572,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3456,(R (R Z7435 u16 16) u80 80),Z3456,Z3456⟩⟩,⟨⟨Z503,Z4821,Z503,Z503⟩,⟨(R u29 Z1502 29),(R Z6122 u88 88),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2531 49),Z6758,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3674,(R Z7634 u88 88),Z3674,Z3674⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5197 u20 20),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1824,(R (R Z6294 u16 16) u80 80),Z1824,Z1824⟩,⟨(R u120 Z2820 120),(R (R Z6936 u16 16) u80 80),(R u120 Z2820 120),(R u120 Z2820 120)⟩,⟨Z3881,Z7818,Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4007,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z932,Z5240,Z932,Z932⟩,⟨(R u38 Z1943 38),(R (R Z6326 u16 16) u80 80),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u113 Z2921 113),Z6992,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u76 Z178 76),(R Z4290 u20 20),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1146,Z5537,Z1146,Z1146⟩,⟨Z2197,(R Z6468 u88 88),Z2197,Z2197⟩,⟨(R u63 (R (R (R Z3234 u31 31) u47 47) u61 61) 63),(R (R Z7300 u16 16) u80 80),(R u63 (R (R (R Z3234 u31 31) u47 47) u61 61) 63),(R u63 (R (R (R Z3234 u31 31) u47 47) u61 61) 63)⟩⟩,⟨⟨Z363,Z4652,Z363,Z363⟩,⟨(R u27 Z1370 27),Z6034,(R u27 Z1370 27),(R u27 Z1370 27)⟩,⟨(R (R (R Z2457 u16 16) u46 46) u47 47),Z6614,(R (R (R Z2457 u16 16) u46 46) u47 47),(R (R (R Z2457 u16 16) u46 46) u47 47)⟩,⟨Z3525,(R (R Z7458 u16 16) u80 80),Z3525,Z3525⟩⟩,⟨⟨(R u76 Z599 76),Z5062,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1617,Z6172,Z1617,Z1617⟩,⟨(R u49 Z2589 49),(R Z6823 u88 88),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3724,(R Z7670 u88 88),Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4131,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1023,(R Z5327 u20 20),Z1023,Z1023⟩,⟨(R u39 (R u38 Z2032 38) 39),(R Z6354 u88 88),(R u39 (R u38 Z2032 38) 39),(R u39 (R u38 Z2032 38) 39)⟩,⟨(R u124 Z2988 124),Z7066,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R u38 Z256 38),(R Z4330 u100 100),(R u38 Z256 38),(R u38 Z256 38)⟩,⟨(R Z1195 u88 88),(R Z5710 u100 100),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2236,Z6504,Z2236,Z2236⟩,⟨Z3323,Z7377,Z3323,Z3323⟩⟩,⟨⟨(R Z402 u88 88),Z4769,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u76 Z1456 76),Z6066,(R u76 Z1456 76),(R u76 Z1456 76)⟩,⟨(R Z2487 u80 80),Z6658,(R Z2487 u80 80),(R Z2487 u80 80)⟩,⟨Z3575,(R (R Z7478 u16 16) u80 80),Z3575,Z3575⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R Z5092 u100 100),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6214,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2652 u20 20) u60 60),Z6856,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩,⟨Z3765,Z7742,Z3765,Z3765⟩⟩⟩,⟨⟨⟨Z87,(R Z4192 u20 20),Z87,Z87⟩,⟨(R u29 Z1056 29),(R Z5397 u20 20),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z2107,Z6392,Z2107,Z2107⟩,⟨(R u124 Z3085 124),Z7130,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R Z296 u102 102),Z4402,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u93 Z1286 93),Z5960,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u76 Z2272 76),Z6546,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3373,(R (R Z7421 u16 16) u80 80),Z3373,Z3373⟩⟩,⟨⟨(R u76 Z486 76),Z4799,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R u93 Z1490 93),Z6096,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2518 113),Z6713,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3632,Z7550,Z3632,Z3632⟩⟩,⟨⟨Z722,Z5141,Z722,Z722⟩,⟨Z1789,Z6262,Z1789,Z1789⟩,⟨(R u62 (R u38 Z2742 38) 62),Z6894,(R u62 (R u38 Z2742 38) 62),(R u62 (R u38 Z2742 38) 62)⟩,⟨Z3854,Z7779,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4236,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1111,Z5458,Z1111,Z1111⟩,⟨(R Z2158 u46 46),Z6430,(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u124 Z3101 124),(R (R Z7200 u16 16) u80 80),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨Z332,(R Z4515 u100 100),Z332,Z332⟩,⟨Z1332,Z5998,Z1332,Z1332⟩,⟨(R u109 Z2320 109),Z6580,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3463,(R (R Z7442 u16 16) u80 80),Z3463,Z3463⟩⟩,⟨⟨Z512,Z4832,Z512,Z512⟩,⟨(R u29 Z1506 29),Z6134,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2552 113),(R (R (R Z6781 u16 16) u80 80) u88 88),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3680,(R Z7644 u88 88),Z3680,Z3680⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5203 u20 20),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1828,(R (R (R Z6301 u16 16) u80 80) u88 88),Z1828,Z1828⟩,⟨(R u120 Z2869 120),(R (R Z6940 u16 16) u80 80),(R u120 Z2869 120),(R u120 Z2869 120)⟩,⟨Z3885,Z7828,Z3885,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4012 u100 100),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z959 u20 20),Z5262,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R (R u38 (R Z1948 u37 37) 38) u46 46),(R (R Z6332 u16 16) u80 80),(R (R u38 (R Z1948 u37 37) 38) u46 46),(R (R u38 (R Z1948 u37 37) 38) u46 46)⟩,⟨(R u113 Z2939 113),Z7000,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z190 u100 100),(R Z4294 u20 20),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1152,Z5567,Z1152,Z1152⟩,⟨Z2204,(R Z6476 u88 88),Z2204,Z2204⟩,⟨(R u63 (R u62 Z3267 62) 63),(R (R Z7306 u16 16) u80 80),(R u63 (R u62 Z3267 62) 63),(R u63 (R u62 Z3267 62) 63)⟩⟩,⟨⟨Z372,Z4675,Z372,Z372⟩,⟨(R (R u27 Z1381 27) u31 31),(R (R Z6042 u16 16) u80 80),(R (R u27 Z1381 27) u31 31),(R (R u27 Z1381 27) u31 31)⟩,⟨Z2466,Z6622,Z2466,Z2466⟩,⟨Z3533,(R (R Z7462 u16 16) u80 80),Z3533,Z3533⟩⟩,⟨⟨(R u76 Z606 76),Z5068,(R u76 Z606 76),(R u76 Z606 76)⟩,⟨(R (R Z1629 u16 16) u31 31),Z6184,(R (R Z1629 u16 16) u31 31),(R (R Z1629 u16 16) u31 31)⟩,⟨(R u113 Z2604 113),Z6841,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3735,Z7688,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4146,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1030,(R Z5334 u20 20),Z1030,Z1030⟩,⟨(R u39 Z2039 39),Z6362,(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨(R u63 (R u27 Z3012 27) 63),(R (R Z7072 u16 16) u80 80),(R u63 (R u27 Z3012 27) 63),(R u63 (R u27 Z3012 27) 63)⟩⟩,⟨⟨(R u38 Z265 38),Z4347,(R u38 Z265 38),(R u38 Z265 38)⟩,⟨(R Z1199 u88 88),Z5733,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2240,Z6516,Z2240,Z2240⟩,⟨Z3328,(R (R Z7401 u16 16) u80 80),Z3328,Z3328⟩⟩,⟨⟨Z406,(R Z4774 u100 100),Z406,Z406⟩,⟨(R u29 Z1469 29),Z6074,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u49 Z2505 49),Z6666,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3591,(R (R Z7486 u16 16) u80 80),Z3591,Z3591⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5102,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6228,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u120 Z2661 120),Z6864,(R u120 Z2661 120),(R u120 Z2661 120)⟩,⟨Z3773,Z7750,Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4203,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u93 Z1077 93),Z5420,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u109 Z2122 109),Z6406,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u124 Z3089 124),Z7139,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z300,Z4427,Z300,Z300⟩,⟨Z1307,(R (R Z5972 u16 16) u80 80),Z1307,Z1307⟩,⟨(R u124 Z2280 124),Z6554,(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨Z3399,(R (R (R Z7425 u16 16) u80 80) u88 88),Z3399,Z3399⟩⟩,⟨⟨Z492,Z4806,Z492,Z492⟩,⟨(R u93 Z1494 93),Z6106,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2523 49),Z6724,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3641,Z7590,Z3641,Z3641⟩⟩,⟨⟨Z767,(R Z5151 u100 100),Z767,Z767⟩,⟨(R (R Z1814 u100 100) u103 103),Z6270,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u120 Z2764 120),Z6916,(R u120 Z2764 120),(R u120 Z2764 120)⟩,⟨Z3873,Z7793,Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4259 u20 20),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1119,(R Z5468 u100 100),Z1119,Z1119⟩,⟨Z2176,Z6440,Z2176,Z2176⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7209,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z347,Z4531,Z347,Z347⟩,⟨Z1350,Z6006,Z1350,Z1350⟩,⟨(R u109 Z2324 109),Z6588,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3488,(R (R Z7446 u16 16) u80 80),Z3488,Z3488⟩⟩,⟨⟨(R u27 Z531 27),Z4853,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u62 (R u29 Z1510 29) 62),Z6142,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u113 Z2556 113),(R (R Z6785 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3703,(R Z7649 u88 88),Z3703,Z3703⟩⟩,⟨⟨(R Z904 u20 20),(R Z5212 u100 100),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1832,(R (R Z6308 u16 16) u80 80),Z1832,Z1832⟩,⟨(R u120 Z2877 120),Z6950,(R u120 Z2877 120),(R u120 Z2877 120)⟩,Z3979⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4026,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z983 u91 91),Z5293,(R Z983 u91 91),(R Z983 u91 91)⟩,⟨(R u39 Z1987 39),(R (R Z6340 u16 16) u80 80),(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u62 Z2953 62),Z7008,(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨(R Z218 u37 37),Z4315,(R Z218 u37 37),(R Z218 u37 37)⟩,⟨Z1160,Z5602,Z1160,Z1160⟩,⟨(R Z2211 u47 47),(R Z6484 u88 88),(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨(R u124 (R u120 Z3307 120) 124),(R Z7334 u88 88),(R u124 (R u120 Z3307 120) 124),(R u124 (R u120 Z3307 120) 124)⟩⟩,⟨⟨(R Z377 u16 16),Z4754,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1413,Z6050,Z1413,Z1413⟩,⟨Z2473,Z6630,Z2473,Z2473⟩,⟨Z3546,(R (R Z7468 u16 16) u80 80),Z3546,Z3546⟩⟩,⟨⟨(R (R u76 Z613 76) u80 80),(R Z5077 u20 20),(R (R u76 Z613 76) u80 80),(R (R u76 Z613 76) u80 80)⟩,⟨(R Z1654 u88 88),Z6196,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2614 113),Z6847,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3741,Z7705,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4152 u100 100),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1037 u88 88),(R Z5347 u20 20),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z2048,Z6374,Z2048,Z2048⟩,⟨(R u124 Z3033 124),(R (R Z7076 u16 16) u80 80),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z276,Z4379,Z276,Z276⟩,⟨Z1209,Z5838,Z1209,Z1209⟩,⟨Z2244,Z6532,Z2244,Z2244⟩,⟨Z3337,(R (R Z7405 u16 16) u80 80),Z3337,Z3337⟩⟩,⟨⟨(R u65 Z434 65),(R Z4784 u20 20),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1480 29),Z6081,(R u29 Z1480 29),(R u29 Z1480 29)⟩,⟨(R u113 Z2509 113),Z6676,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3613,Z7500,Z3613,Z3613⟩⟩,⟨⟨(R (R Z695 u16 16) u46 46),Z5109,(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,⟨(R u38 Z1730 38),Z6240,(R u38 Z1730 38),(R u38 Z1730 38)⟩,⟨(R u124 Z2669 124),Z6872,(R u124 Z2669 124),(R u124 Z2669 124)⟩,⟨Z3795,Z7758,Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4215 u100 100),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1095,Z5426,Z1095,Z1095⟩,⟨Z2140,Z6414,Z2140,Z2140⟩,⟨(R u124 Z3093 124),Z7156,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R u39 Z315 39),Z4443,(R u39 Z315 39),(R u39 Z315 39)⟩,⟨Z1317,Z5980,Z1317,Z1317⟩,⟨(R (R (R (R u45 (R Z2312 u37 37) 45) u46 46) u47 47) u61 61),Z6564,(R (R (R (R u45 (R Z2312 u37 37) 45) u46 46) u47 47) u61 61),(R (R (R (R u45 (R Z2312 u37 37) 45) u46 46) u47 47) u61 61)⟩,⟨Z3451,(R (R (R Z7429 u16 16) u80 80) u88 88),Z3451,Z3451⟩⟩,⟨⟨(R u76 Z499 76),Z4815,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u93 Z1498 93),Z6114,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2527 49),Z6741,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3649,Z7605,Z3649,Z3649⟩⟩,⟨⟨(R Z773 u80 80),Z5178,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1820,Z6280,Z1820,Z1820⟩,⟨(R u63 (R u39 Z2801 39) 63),(R (R Z6932 u16 16) u80 80),(R u63 (R u39 Z2801 39) 63),(R u63 (R u39 Z2801 39) 63)⟩,⟨Z3877,Z7800,Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4272 u20 20),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1138,Z5510,Z1138,Z1138⟩,⟨Z2183,(R Z6449 u88 88),Z2183,Z2183⟩,⟨(R u62 (R (R Z3179 u46 46) u61 61) 62),Z7242,(R u62 (R (R Z3179 u46 46) u61 61) 62),(R u62 (R (R Z3179 u46 46) u61 61) 62)⟩⟩,⟨⟨(R Z351 u103 103),Z4535,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1356,Z6014,Z1356,Z1356⟩,⟨(R u109 Z2356 109),Z6596,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3495,(R (R Z7450 u16 16) u80 80),Z3495,Z3495⟩⟩,⟨⟨(R u76 Z545 76),(R Z4863 u100 100),(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u93 Z1531 93),Z6150,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2575,(R (R Z6791 u16 16) u80 80),Z2575,Z2575⟩,⟨Z3710,(R Z7655 u88 88),Z3710,Z3710⟩⟩,⟨⟨Z920,Z5222,Z920,Z920⟩,⟨Z1836,(R (R Z6313 u16 16) u80 80),Z1836,Z1836⟩,⟨(R u120 Z2887 120),Z6962,(R u120 Z2887 120),(R u120 Z2887 120)⟩,(R Z3988 u20 20)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35559 ok35559)
