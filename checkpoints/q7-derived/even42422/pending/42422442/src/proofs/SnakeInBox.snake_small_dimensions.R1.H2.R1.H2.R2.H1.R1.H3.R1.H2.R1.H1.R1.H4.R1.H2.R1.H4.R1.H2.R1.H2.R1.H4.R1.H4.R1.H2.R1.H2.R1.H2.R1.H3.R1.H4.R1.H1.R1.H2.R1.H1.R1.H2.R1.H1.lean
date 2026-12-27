import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s38106 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326217) (lf 96766553096206) (lf 57349)) (node (lf 1368103) (lf 810742501865848876) (lf 1368103) (lf 1368103)) (node (lf 12953575599) (lf 100066161770526) (lf 12953575599) (lf 12953575599)) (node (lf 6376054815) (lf 1130534358286712852) (lf 6376054815) (lf 6376054815))) (node (node (lf 1140924423) (lf 3375425) (lf 7674638250666331865110) (lf 1140924423)) (node (lf 90673421238059478307651596) (lf 1144019869408149568) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 57729259987013) (lf 7379562416274619760686) (lf 57729259987013) (lf 57729259987013)) (node (lf 16443613413) (lf 1130531060825522212) (lf 16443613413) (lf 16443613413))) (node (node (lf 26939175837705) (lf 3195245) (lf 135253218738246) (lf 26939175837705)) (node (lf 3691421747) (lf 783720896249823248) (lf 3691421747) (lf 3691421747)) (node (lf 130306960629901) (lf 7822338327135587500096) (lf 130306960629901) (lf 130306960629901)) (node (lf 1957999) (lf 1044942876092203076) (lf 1957999) (lf 1957999))) (node (node (lf 3825393685) (lf 116559171977232) (lf 1153030368606601272) (lf 3825393685)) (node (lf 106115288719541) (lf 94568469331996) (lf 106115288719541) (lf 106115288719541)) (node (lf 134704470204565) (lf 738675560435449868) (lf 134704470204565) (lf 134704470204565)) (node (lf 17249001717) (lf 1153003977105915912) (lf 17249001717) (lf 17249001717)))) (node (node (node (lf 1597579) (lf 3391773) (lf 82473304375316) (lf 1597579)) (node (lf 11879637157) (lf 864786796906020910) (lf 11879637157) (lf 11879637157)) (node (lf 1441187618913452080) (lf 123155906297886) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 23623114832) (lf 936833944711200790) (lf 23623114832) (lf 23623114832))) (node (node (lf 7453250302387237781643) (lf 3293511) (lf 91270471270436) (lf 7453250302387237781643)) (node (lf 8707709976289488486564) (lf 1144026466477916236) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14027399367) (lf 123156980039726) (lf 14027399367) (lf 14027399367)) (node (lf 7986798631) (lf 1130517866820010022) (lf 7986798631) (lf 7986798631))) (node (node (lf 14161207443) (lf 3342709) (lf 17181818990) (lf 14161207443)) (node (lf 64325255864357) (lf 11677319184) (lf 64325255864357) (lf 64325255864357)) (node (lf 16040681671) (lf 117661166649416) (lf 16040681671) (lf 16040681671)) (node (lf 7986896979) (lf 1071965573368102982) (lf 7986896979) (lf 7986896979))) (node (node (lf 1269899) (lf 878297595318222876) (lf 9002947965552190685254) (lf 1269899)) (node (lf 516123) (lf 100066027552796) (lf 516123) (lf 516123)) (node (lf 135804116164807) (lf 698139315632504846) (lf 135804116164807) (lf 135804116164807)) (node (lf 1908921) (lf 1153018270757289992) (lf 1908921) (lf 1908921)))) (node (node (node (lf 10000343173) (lf 3162407) (lf 1153018271562596372) (lf 10000343173)) (node (lf 12416589961) (lf 954862087988478004) (lf 12416589961) (lf 12416589961)) (node (lf 1614019) (lf 7379517379178834346028) (lf 1614019) (lf 1614019)) (node (lf 942147) (lf 16845832248) (lf 942147) (lf 942147))) (node (node (lf 95118293049477) (lf 3424597) (lf 130853024677926) (lf 95118293049477)) (node (lf 91277957943850287122169894) (lf 14362001475) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 5167996939) (lf 109963242962996) (lf 5167996939) (lf 5167996939)) (node (lf 1621353597059760200) (lf 891809493645049904) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 117110136348821) (lf 3506557) (lf 9076680879959936892964) (lf 117110136348821)) (node (lf 9002857885867424645268) (lf 918839882200645648) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1513254010118275088) (lf 698134917183275016) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 13724904574675183108148) (lf 1071984265065775208) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 10551960982613777399830) (lf 1144000075715338268) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 2056363) (lf 117658213859356) (lf 2056363) (lf 2056363)) (node (lf 123159665344712) (lf 1130517865209397262) (lf 123159665344712) (lf 123159665344712)) (node (lf 141304358953151) (lf 9076734907762302648328) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 4764852231) (lf 3244337) (lf 127553416003606) (lf 4764852231)) (node (lf 11611234443) (lf 1008906383028650038) (lf 11611234443) (lf 11611234443)) (node (lf 7822338331541218279556) (lf 9371909854331165917228) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 8929278100447367282850) (lf 16375832692) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 9961376916589078724614) (lf 3490145) (lf 114361557975096) (lf 9961376916589078724614)) (node (lf 8781505959783715618958) (lf 864776894657298448) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 12248998395249496195084) (lf 7379562420672666271798) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 7315742797) (lf 891813891691561016) (lf 7315742797) (lf 7315742797))) (node (node (lf 47832447049751) (lf 94562496643088) (lf 9076626843361478115376) (lf 47832447049751)) (node (lf 135802102669463) (lf 17046683664) (lf 135802102669463) (lf 135802102669463)) (node (lf 8929188018558074372242) (lf 1130512367248523272) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 13798700558169410289718) (lf 78074452492296) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 1351717) (lf 918821190502998046) (lf 1351717) (lf 1351717)) (node (lf 12953559197) (lf 7527055295275178770462) (lf 12953559197) (lf 12953559197)) (node (lf 1728667) (lf 738675560972320788) (lf 1728667) (lf 1728667)) (node (lf 3187075) (lf 129751768203276) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162383) (lf 130851414065166) (lf 77978150488493595035746308)) (node (lf 10847144912193109418018) (lf 878301994438541356) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 12819292319) (lf 105563719991326) (lf 12819292319) (lf 12819292319)) (node (lf 15101321375) (lf 10403102742) (lf 15101321375) (lf 15101321375))) (node (node (lf 13490004103) (lf 3506497) (lf 7305793441184017317910) (lf 13490004103)) (node (lf 95119232770189) (lf 963880284506996808) (lf 95119232770189) (lf 95119232770189)) (node (lf 57729259986953) (lf 9371810776238875213870) (lf 57729259986953) (lf 57729259986953)) (node (lf 16443547813) (lf 1098968479434702884) (lf 16443547813) (lf 16443547813))) (node (node (lf 10035244958226898321416) (lf 3211631) (lf 134154378182736) (lf 10035244958226898321416)) (node (lf 12282405043) (lf 900814488306286608) (lf 12282405043) (lf 12282405043)) (node (lf 8707854109071898132620) (lf 8265096213702441074752) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1648386740300103726) (lf 1071964473856475204) (lf 1648386740300103726) (lf 1648386740300103726))) (node (node (lf 153933104447496) (lf 123151745310736) (lf 7674737355146901635140) (lf 153933104447496)) (node (lf 12953526455) (lf 7895990175650529263644) (lf 12953526455) (lf 12953526455)) (node (lf 65426780905495) (lf 1130504670935449612) (lf 65426780905495) (lf 65426780905495)) (node (lf 17249001705) (lf 101164197019656) (lf 17249001705) (lf 17249001705)))) (node (node (node (lf 1089541) (lf 3522845) (lf 91269397528596) (lf 1089541)) (node (lf 12416589991) (lf 918841538044854318) (lf 12416589991) (lf 12416589991)) (node (lf 141300197695665) (lf 6715398563727063498796) (lf 141300197695665) (lf 141300197695665)) (node (lf 15101305041) (lf 1130533258909286422) (lf 15101305041) (lf 15101305041))) (node (node (lf 42333143932939) (lf 3293515) (lf 108862657576996) (lf 42333143932939)) (node (lf 8707709976289488437388) (lf 1008922875703066708) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 128106595147913) (lf 7896026217641687826484) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638257863) (lf 1130533259983028262) (lf 15638257863) (lf 15638257863))) (node (node (lf 3556941843) (lf 3252619) (lf 7231871364596804927524) (lf 3556941843)) (node (lf 93091568025198314593337364) (lf 900818886352863248) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16040648847) (lf 117661435084876) (lf 16040648847) (lf 16040648847)) (node (lf 16443662547) (lf 1130538759688732742) (lf 16443662547) (lf 16443662547))) (node (node (lf 1279055281468424212) (lf 864780749122306076) (lf 9003056057440805912656) (lf 1279055281468424212)) (node (lf 1548467) (lf 9371810766343270563868) (lf 1548467) (lf 1548467)) (node (lf 135804116066455) (lf 16845488142) (lf 135804116066455) (lf 135804116066455)) (node (lf 2056427) (lf 8560117987306438590472) (lf 2056427) (lf 2056427)))) (node (node (node (lf 11074117765) (lf 3309863) (lf 8560172037099036901396) (lf 11074117765)) (node (lf 828759099600830600) (lf 12080021539) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1613893) (lf 100067101294636) (lf 1613893) (lf 1613893)) (node (lf 1990885) (lf 13288128539) (lf 1990885) (lf 1990885))) (node (node (lf 774704907278172292) (lf 3408215) (lf 101166881374256) (lf 774704907278172292)) (node (lf 97318524477583) (lf 15033172035) (lf 97318524477583) (lf 97318524477583)) (node (lf 13758980235) (lf 8265060178308352278580) (lf 13758980235) (lf 13758980235)) (node (lf 1908967) (lf 1044931880975925296) (lf 1908967) (lf 1908967))) (node (node (lf 954862087049461892) (lf 3408255) (lf 8781695104366632828964) (lf 954862087049461892)) (node (lf 34638441930791) (lf 918844280247222288) (lf 34638441930791) (lf 34638441930791)) (node (lf 15101206729) (lf 698139315229851656) (lf 15101206729) (lf 15101206729)) (node (lf 16443416757) (lf 1130538761970434152) (lf 16443416757) (lf 16443416757))) (node (node (lf 999903581552459926) (lf 878297595452440606) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4362575925) (lf 139648446742556) (lf 4362575925) (lf 4362575925)) (node (lf 1558297153620230170) (lf 1130533258372415502) (lf 1558297153620230170) (lf 1558297153620230170)) (node (lf 140204310388927) (lf 81373255860236) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 9597689991) (lf 3506485) (lf 17181098006) (lf 9597689991)) (node (lf 8633859947400709554314) (lf 1144014371850010678) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1630279) (lf 7527082325669036064814) (lf 1630279) (lf 1630279)) (node (lf 7047258181) (lf 16846340214) (lf 7047258181) (lf 7047258181))) (node (node (lf 11745222795) (lf 3195235) (lf 135252279214136) (lf 11745222795)) (node (lf 26941189365777) (lf 10469212176) (lf 26941189365777) (lf 26941189365777)) (node (lf 114912724082829) (lf 109963377180726) (lf 114912724082829) (lf 114912724082829)) (node (lf 7315693613) (lf 1130531062167699512) (lf 7315693613) (lf 7315693613))) (node (node (lf 118209782145171) (lf 98966985670672) (lf 8560226095687728234544) (lf 118209782145171)) (node (lf 7010591510958326464662) (lf 7084261378811794538524) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1531270608053633044) (lf 1062934733338279944) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 16577880247) (lf 6789068426640514777096) (lf 16577880247) (lf 16577880247))) (node (node (lf 88255274414894044026257412) (lf 963859941058854942) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1564735) (lf 9371729702649489375262) (lf 1564735) (lf 1564735)) (node (lf 15101305045) (lf 1130500273425743892) (lf 15101305045) (lf 15101305045)) (node (lf 3318163) (lf 6125057699778824273932) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1335429) (lf 3490065) (lf 6125057700878335901710) (lf 1335429)) (node (lf 12282355879) (lf 918841537910636588) (lf 12282355879) (lf 12282355879)) (node (lf 17114325151) (lf 9371846796239801221150) (lf 17114325151) (lf 17114325151)) (node (lf 2089183) (lf 1130494776001740822) (lf 2089183) (lf 2089183))) (node (node (lf 1006739467) (lf 3195205) (lf 8560181045397803286550) (lf 1006739467)) (node (lf 130304007577765) (lf 1144024269602144328) (lf 130304007577765) (lf 130304007577765)) (node (lf 57729796874249) (lf 7822338317239982850094) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449944167) (lf 792724804284579878) (lf 7449944167) (lf 7449944167))) (node (node (lf 10035389090457605734408) (lf 3309935) (lf 130857453863016) (lf 10035389090457605734408)) (node (lf 16308953267) (lf 11543085072) (lf 16308953267) (lf 16308953267)) (node (lf 16040730827) (lf 117660629778496) (lf 16040730827) (lf 16040730827)) (node (lf 16040943791) (lf 1107993270875504708) (lf 16040943791) (lf 16040943791))) (node (node (lf 1269787) (lf 548880) (lf 8560226106682844512324) (lf 1269787)) (node (lf 1515701) (lf 7379508363183486566428) (lf 1515701) (lf 1515701)) (node (lf 14430134471) (lf 936833944040112140) (lf 14430134471) (lf 14430134471)) (node (lf 2023609) (lf 127552476479496) (lf 2023609) (lf 2023609)))) (node (node (node (lf 4630585349) (lf 3473695) (lf 108861583835156) (lf 4630585349)) (node (lf 15637880999) (lf 11678277678) (lf 15637880999) (lf 15637880999)) (node (lf 1153027620231151792) (lf 8264925065921484406828) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1153045214564942032) (lf 1130538756467507222) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 42334217707533) (lf 3490125) (lf 130852890460196) (lf 42334217707533)) (node (lf 26941189316623) (lf 14227767363) (lf 26941189316623) (lf 26941189316623)) (node (lf 15638012101) (lf 7379562419573154644020) (lf 15638012101) (lf 15638012101)) (node (lf 16040911015) (lf 1130537658029604902) (lf 16040911015) (lf 16040911015))) (node (node (lf 3557007381) (lf 3449251) (lf 8560081973902582349860) (lf 3557007381)) (node (lf 134702591025317) (lf 1144013269854748688) (lf 134702591025317) (lf 134702591025317)) (node (lf 1071978771065159822) (lf 117661971955796) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 9224480056519836713138) (lf 1130531063778312272) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 846763051944411276) (lf 918841536836894748) (lf 1153056758496673872) (lf 846763051944411276)) (node (lf 1564851) (lf 9371846795140289593372) (lf 1564851) (lf 1564851)) (node (lf 1761493) (lf 792718756098211854) (lf 1761493) (lf 1761493)) (node (lf 208914994790460) (lf 8560172030501967134728) (lf 208914994790460) (lf 208914994790460)))) (node (node (node (lf 13221798021) (lf 3457325) (lf 9002947938064399990804) (lf 13221798021)) (node (lf 1044936280432230536) (lf 1144013272338382900) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 97926681115943859833552900) (lf 9371810775139363586092) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990887) (lf 16846028880) (lf 1990887) (lf 1990887))) (node (node (lf 7527046286980775231620) (lf 3391835) (lf 127555160834096) (lf 7527046286980775231620)) (node (lf 131403384971431) (lf 17046986878) (lf 131403384971431) (lf 131403384971431)) (node (lf 44535388921925) (lf 8265096207105371308084) (lf 44535388921925) (lf 44535388921925)) (node (lf 7449976939) (lf 1098975076504469552) (lf 7449976939) (lf 7449976939))) (node (node (lf 2080563219) (lf 107214463729699) (lf 7674674288259443916838) (lf 2080563219)) (node (lf 30239992635415) (lf 1008918473160097808) (lf 30239992635415) (lf 30239992635415)) (node (lf 7718215763) (lf 16845438984) (lf 7718215763) (lf 7718215763)) (node (lf 69826975260727) (lf 1130537662727225452) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 303139) (lf 819741998096760862) (lf 303139) (lf 303139)) (node (lf 4094074925) (lf 7379472335485979164702) (lf 4094074925) (lf 4094074925)) (node (lf 2056413) (lf 1130537656418992142) (lf 2056413) (lf 2056413)) (node (lf 9445881521099197104318) (lf 90169349013516) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 10134610055) (lf 3211577) (lf 7231862349700968775702) (lf 10134610055)) (node (lf 59926403964941) (lf 918839888039215168) (lf 59926403964941) (lf 59926403964941)) (node (lf 98531217821732469624815622) (lf 9371756733043346669614) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7315693605) (lf 1130494776941264932) (lf 7315693605) (lf 7315693605))) (node (node (lf 11745353871) (lf 3342691) (lf 127556503011396) (lf 11745353871)) (node (lf 1369121227842879504) (lf 810734797835190288) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 130306155323589) (lf 116560447045686) (lf 130306155323589) (lf 130306155323589)) (node (lf 130307900154029) (lf 1098979474550980664) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 118209782145159) (lf 107214597963792) (lf 1153035865627951152) (lf 118209782145159)) (node (lf 9076653869361651826838) (lf 8264852999531353325596) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14295916693) (lf 1130537656016338952) (lf 14295916693) (lf 14295916693)) (node (lf 16577781943) (lf 8559955857719852957704) (lf 16577781943) (lf 16577781943))) (node (node (lf 12148056197) (lf 10603749406) (lf 12148056197) (lf 12148056197)) (node (lf 8523358271) (lf 8264952079822667284510) (lf 8523358271) (lf 8523358271)) (node (lf 14832803997) (lf 891797948303196180) (lf 14832803997) (lf 14832803997)) (node (lf 3449251) (lf 8560027917512914272268) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1335431) (lf 3408153) (lf 8560027918612425900046) (lf 1335431)) (node (lf 15503515783) (lf 1144008874291871788) (lf 15503515783) (lf 15503515783)) (node (lf 11806208975238779568176) (lf 116558836432926) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 193520556818512) (lf 882790749182656534) (lf 193520556818512) (lf 193520556818512))) (node (node (lf 11476770955) (lf 3162439) (lf 9002947939163911618582) (lf 11476770955)) (node (lf 103915460010125) (lf 13690830883) (lf 103915460010125) (lf 103915460010125)) (node (lf 114912455614661) (lf 116559910174766) (lf 114912455614661) (lf 114912455614661)) (node (lf 7986864231) (lf 1130511269750145062) (lf 7986864231) (lf 7986864231))) (node (node (lf 10134659219) (lf 3178869) (lf 134156257230956) (lf 10134659219)) (node (lf 29140480991253) (lf 864786790262095888) (lf 29140480991253) (lf 29140480991253)) (node (lf 14027382927) (lf 139650862661696) (lf 14027382927) (lf 14027382927)) (node (lf 17114718383) (lf 1044943975603830854) (lf 17114718383) (lf 17114718383))) (node (node (lf 221195) (lf 711654507528044572) (lf 1153035866970128452) (lf 221195)) (node (lf 499755) (lf 9371756723147742019612) (lf 499755) (lf 499755)) (node (lf 14967038103) (lf 1130534357749841932) (lf 14967038103) (lf 14967038103)) (node (lf 2007225) (lf 135249057988616) (lf 2007225) (lf 2007225)))) (node (node (node (lf 2483200005) (lf 3195173) (lf 134150351650836) (lf 2483200005)) (node (lf 15637815461) (lf 864790095440904244) (lf 15637815461) (lf 15637815461)) (node (lf 565315) (lf 7822230229749414133804) (lf 565315) (lf 565315)) (node (lf 876647) (lf 16845684774) (lf 876647) (lf 876647))) (node (node (lf 81000834017446539126980612) (lf 3195219) (lf 96768163708966) (lf 81000834017446539126980612)) (node (lf 61026049810471) (lf 1008923970718318659) (lf 61026049810471) (lf 61026049810471)) (node (lf 128107132035209) (lf 105565196386356) (lf 128107132035209) (lf 128107132035209)) (node (lf 9076870068535266164902) (lf 828759092217905179) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 99516339626131) (lf 3391869) (lf 8560118002699601379364) (lf 99516339626131)) (node (lf 9002857885867424759972) (lf 954863182198259728) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 53331750395977) (lf 9371954913417183887446) (lf 53331750395977) (lf 53331750395977)) (node (lf 64329148440629) (lf 1098992668690514000) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 8117414155484147122316) (lf 10940022812) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1466539) (lf 8265096193911231774748) (lf 1466539) (lf 1466539)) (node (lf 15101239497) (lf 1130511268139532302) (lf 15101239497) (lf 15101239497)) (node (lf 1720444884563509310) (lf 8560181037701221892104) (lf 1720444884563509310) (lf 1720444884563509310)))) (node (node (node (lf 2617319431) (lf 3457327) (lf 101165136543766) (lf 2617319431)) (node (lf 3154468875) (lf 954863187500105782) (lf 3154468875) (lf 3154468875)) (node (lf 125908377247941) (lf 7896125292435443646508) (lf 125908377247941) (lf 125908377247941)) (node (lf 1925315) (lf 15838961772) (lf 1925315) (lf 1925315))) (node (node (lf 25839664226315) (lf 3375457) (lf 135251742343216) (lf 25839664226315)) (node (lf 7010555477762724118670) (lf 774704900767711248) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 59928820162629) (lf 9371909858729212428340) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040943819) (lf 140749299908635) (lf 16040943819) (lf 16040943819))) (node (node (lf 5838725143) (lf 107212852920336) (lf 8560226090190170095654) (lf 5838725143)) (node (lf 93694038668630720082395158) (lf 1144030862041055248) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 16309199059) (lf 1130504670667014152) (lf 16309199059) (lf 16309199059)) (node (lf 69826975031351) (lf 1130538762373087342) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1351843) (lf 878307491057238046) (lf 1351843) (lf 1351843)) (node (lf 499757) (lf 9371720695450234617886) (lf 499757) (lf 499757)) (node (lf 2056415) (lf 1130485979774369812) (lf 2056415) (lf 2056415)) (node (lf 141304358772929) (lf 107761535320076) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 13355901063) (lf 3473723) (lf 9002749780780306956310) (lf 13355901063)) (node (lf 59927477723173) (lf 1008911880586788928) (lf 59927477723173) (lf 59927477723173)) (node (lf 14430036103) (lf 7822239238048180518958) (lf 14430036103) (lf 14430036103)) (node (lf 15906709733) (lf 882795697320525860) (lf 15906709733) (lf 15906709733))) (node (node (lf 44531361898509) (lf 3309929) (lf 114362497499206) (lf 44531361898509)) (node (lf 12953460911) (lf 918821190502694928) (lf 12953460911) (lf 12953460911)) (node (lf 130306155323533) (lf 139650191573046) (lf 130306155323533) (lf 130306155323533)) (node (lf 1067481769849749676) (lf 891820488761327684) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 963870385950048390) (lf 109962102112272) (lf 7674728341350577111096) (lf 963870385950048390)) (node (lf 3825655861) (lf 6641602571436743295004) (lf 3825655861) (lf 3825655861)) (node (lf 14832803989) (lf 698139315498287116) (lf 14832803989) (lf 14832803989)) (node (lf 135805995245751) (lf 7231799291609604079624) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 125906229502117) (lf 783720896249823267) (lf 125906229502117) (lf 125906229502117)) (node (lf 4228243487) (lf 7379517371482252951582) (lf 4228243487) (lf 4228243487)) (node (lf 6510338135) (lf 1044920335634071572) (lf 6510338135) (lf 6510338135)) (node (lf 3178761) (lf 6051207674188580175886) (lf 3178761) (lf 3178761)))))) (node (node (node (node (node (lf 90117) (lf 3522827) (lf 101164599672846) (lf 90117)) (node (lf 30239724199943) (lf 810742495423397932) (lf 30239724199943) (lf 30239724199943)) (node (lf 12953575583) (lf 9371765731446508404766) (lf 12953575583) (lf 12953575583)) (node (lf 8523603999) (lf 1098963531162615828) (lf 8523603999) (lf 8523603999))) (node (node (lf 1140924421) (lf 3408193) (lf 7305739397988488773654) (lf 1140924421)) (node (lf 90673421238059478307602444) (lf 918844288233209928) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 40136939708425) (lf 7822284274044454305838) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906676933) (lf 1062939682415673380) (lf 15906676933) (lf 15906676933))) (node (node (lf 44531361882121) (lf 3244397) (lf 17181491270) (lf 44531361882121)) (node (lf 7717953587) (lf 810742494416699408) (lf 7717953587) (lf 7717953587)) (node (lf 8707854109071898132676) (lf 7896125303430559924288) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 69826438324271) (lf 1130531062973005892) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 3825393673) (lf 116553870237712) (lf 8560226100085774745656) (lf 3825393673)) (node (lf 12416639157) (lf 9371720694350722990108) (lf 12416639157) (lf 12416639157)) (node (lf 9003002017000365523092) (lf 747682759690207244) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16577896681) (lf 90169080578056) (lf 16577896681) (lf 16577896681)))) (node (node (node (lf 1335443) (lf 3440925) (lf 7305586274501646270484) (lf 1335443)) (node (lf 12416508069) (lf 900827139535339566) (lf 12416508069) (lf 12416508069)) (node (lf 106115691389105) (lf 9371954882630858309662) (lf 106115691389105) (lf 106115691389105)) (node (lf 15101321425) (lf 1130517865746268182) (lf 15101321425) (lf 15101321425))) (node (node (lf 1155085) (lf 3342663) (lf 96768029491236) (lf 1155085)) (node (lf 8707655931444491223180) (lf 1144026463994478659) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 114912455614601) (lf 9371954891426951331886) (lf 114912455614601) (lf 114912455614601)) (node (lf 6912794663) (lf 1044926383417786406) (lf 6912794663) (lf 6912794663))) (node (node (lf 7748434236364146507923) (lf 3162487) (lf 135256305746036) (lf 7748434236364146507923)) (node (lf 64325255864341) (lf 1144009971319816208) (lf 64325255864341) (lf 64325255864341)) (node (lf 13624729743) (lf 123158724870216) (lf 13624729743) (lf 13624729743)) (node (lf 7986896947) (lf 1130534361642156102) (lf 7986896947) (lf 7986896947))) (node (node (lf 1286173) (lf 810737553593761820) (lf 9076734941847163109446) (lf 1286173)) (node (lf 417835) (lf 7527136358968959959068) (lf 417835) (lf 417835)) (node (lf 118211661586583) (lf 698140415144149006) (lf 118211661586583) (lf 118211661586583)) (node (lf 1153056760913526968) (lf 7231952413996934955016) (lf 1153056760913526968) (lf 1153056760913526968)))) (node (node (node (lf 11074084997) (lf 3211559) (lf 7674674278363839266836) (lf 11074084997)) (node (lf 15637881009) (lf 1008905283517022260) (lf 15637881009) (lf 15637881009)) (node (lf 1630403) (lf 7527091331768779194412) (lf 1630403) (lf 1630403)) (node (lf 106994141370981130044981282) (lf 13153894427) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 112710479093893) (lf 3473749) (lf 134151559610406) (lf 112710479093893)) (node (lf 91277957880799342247591950) (lf 14362894422) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 12175328511995280900106) (lf 9371846808334429126708) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 1621353597059760200) (lf 1130512369932877872) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 810733704834072708) (lf 3539325) (lf 8560181053094384680996) (lf 810733704834072708)) (node (lf 1499191) (lf 954868679756480528) (lf 1499191) (lf 1499191)) (node (lf 1513262256791027728) (lf 1130480481410842632) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 16443662517) (lf 1130534363923857512) (lf 16443662517) (lf 16443662517))) (node (node (lf 10551960982613777399822) (lf 774708756708950046) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 2056347) (lf 9371909845535072895004) (lf 2056347) (lf 2056347)) (node (lf 778323) (lf 1044920335231418382) (lf 778323) (lf 778323)) (node (lf 141304358887647) (lf 1153035862943596552) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 2617434119) (lf 3195187) (lf 130851950936086) (lf 2617434119)) (node (lf 15772000427) (lf 12215148598) (lf 15772000427) (lf 15772000427)) (node (lf 8412634141899923931268) (lf 123156845821996) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1876069) (lf 16846323828) (lf 1876069) (lf 1876069))) (node (node (lf 9961448974183116652550) (lf 3514795) (lf 127555697705016) (lf 9961448974183116652550)) (node (lf 8781505959233624260750) (lf 900805692213133328) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12249124497688531386380) (lf 8265006136212335362102) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 7315742765) (lf 1130512370469748792) (lf 7315742765) (lf 7315742765))) (node (node (lf 84023517546408279781031942) (lf 107213926793232) (lf 1153022671488221232) (lf 84023517546408279781031942)) (node (lf 100617327796375) (lf 6346391615862070296604) (lf 100617327796375) (lf 100617327796375)) (node (lf 1744981) (lf 936833943771676680) (lf 1744981) (lf 1744981)) (node (lf 13798732086115580952630) (lf 5534689829625983565832) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 10773348927599370608674) (lf 918841536971112478) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 12685058221) (lf 7822203200455068467230) (lf 12685058221) (lf 12685058221)) (node (lf 2056395) (lf 1130493676355878932) (lf 2056395) (lf 2056395)) (node (lf 3195139) (lf 134149814779916) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1106053) (lf 3211535) (lf 134149948997646) (lf 1106053)) (node (lf 10847144907794593103878) (lf 864785697394393132) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 17114325175) (lf 9371810767442782191646) (lf 17114325175) (lf 17114325175)) (node (lf 1827031) (lf 16845553686) (lf 1827031) (lf 1827031))) (node (node (lf 13490004101) (lf 3522881) (lf 7674728322658879438870) (lf 13490004101)) (node (lf 130303739125925) (lf 13423108168) (lf 130303739125925) (lf 130303739125925)) (node (lf 57729796874309) (lf 7822320302841473335342) (lf 57729796874309) (lf 57729796874309)) (node (lf 15369543845) (lf 1130537657895387172) (lf 15369543845) (lf 15369543845))) (node (node (lf 10035389073414974177288) (lf 3244399) (lf 135253889826896) (lf 10035389073414974177288)) (node (lf 12148170899) (lf 918828887084204048) (lf 12148170899) (lf 12148170899)) (node (lf 8707854107422429315212) (lf 116561118134336) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1648386740300070958) (lf 1130534361507938372) (lf 1648386740300070958) (lf 1648386740300070958))) (node (node (lf 153935386165268) (lf 123158389325840) (lf 8560181070686570725444) (lf 153935386165268)) (node (lf 1515703) (lf 8264925057125391384604) (lf 1515703) (lf 1515703)) (node (lf 12618104422856248672326) (lf 882790748511567884) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 2105591) (lf 107761266884616) (lf 2105591) (lf 2105591)))) (node (node (node (lf 872488965) (lf 3359007) (lf 96766955749396) (lf 872488965)) (node (lf 11879637129) (lf 963877534318641198) (lf 11879637129) (lf 11879637129)) (node (lf 869299194305118384) (lf 7379481350381815316524) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 17248821469) (lf 1071941933532561430) (lf 17248821469) (lf 17248821469))) (node (node (lf 24740152582149) (lf 3375437) (lf 114360215797796) (lf 24740152582149)) (node (lf 1433647) (lf 1008922871206674499) (lf 1433647) (lf 1433647)) (node (lf 14027399365) (lf 8264961099116549947444) (lf 14027399365) (lf 14027399365)) (node (lf 15638257831) (lf 1071947981182058534) (lf 15638257831) (lf 15638257831))) (node (node (lf 5704425491) (lf 3277175) (lf 7305658340891777351716) (lf 5704425491)) (node (lf 99517816152213) (lf 918833285130780688) (lf 99517816152213) (lf 99517816152213)) (node (lf 1071978771065159878) (lf 123158993305676) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 16577880275) (lf 140750777180230) (lf 16577880275) (lf 16577880275))) (node (node (lf 1279055281468424204) (lf 900827138327379996) (lf 9076843033735778336848) (lf 1279055281468424204)) (node (lf 1548459) (lf 7527172387765978988572) (lf 1548459) (lf 1548459)) (node (lf 9076798001593970114710) (lf 738675560569667598) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 25502318700) (lf 1153022668803866632) (lf 25502318700) (lf 25502318700)))) (node (node (node (lf 13221601413) (lf 3326247) (lf 7674737328758622568468) (lf 13221601413)) (node (lf 1044936280432230564) (lf 12080930868) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 46734412161093) (lf 9371765739143089799212) (lf 46734412161093) (lf 46734412161093)) (node (lf 1876163) (lf 13288824902) (lf 1876163) (lf 1876163))) (node (node (lf 918820095354028164) (lf 3424599) (lf 107763951239216) (lf 918820095354028164)) (node (lf 131403519221927) (lf 15033983072) (lf 131403519221927) (lf 131403519221927)) (node (lf 1925323) (lf 112162266251316) (lf 1925323) (lf 1925323)) (node (lf 15638241481) (lf 1130531061630828592) (lf 15638241481) (lf 15638241481))) (node (node (lf 7822230220957683957892) (lf 3441023) (lf 9076843009546522525732) (lf 7822230220957683957892)) (node (lf 31339772698647) (lf 954873077803057168) (lf 31339772698647) (lf 31339772698647)) (node (lf 123159329734856) (lf 1130484879457419272) (lf 123159329734856) (lf 123159329734856)) (node (lf 1103514964915290292) (lf 140754334580840) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 999903581552459918) (lf 810737553727979550) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 4362575917) (lf 6420241643651337650206) (lf 4362575917) (lf 4362575917)) (node (lf 1827037) (lf 1071941932995690510) (lf 1827037) (lf 1827037)) (node (lf 9445881521099734106334) (lf 7231790286609372577804) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 10134560903) (lf 3359031) (lf 6125057705276382412822) (lf 10134560903)) (node (lf 1417261) (lf 1144021519950659638) (lf 1417261) (lf 1417261)) (node (lf 12027736550504451858498) (lf 7822230230848925761582) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 7047258149) (lf 2097307) (lf 7047258149) (lf 7047258149))) (node (node (lf 96217938911367) (lf 3228003) (lf 17181376568) (lf 96217938911367)) (node (lf 35737416622097) (lf 1144000075715018768) (lf 35737416622097) (lf 35737416622097)) (node (lf 112713566560397) (lf 7896125297933001785398) (lf 112713566560397) (lf 112713566560397)) (node (lf 59930162339885) (lf 1130533261190987832) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 100615985488007) (lf 98960543219728) (lf 8707800048277673082928) (lf 100615985488007)) (node (lf 9076653869361651925158) (lf 7379409283991684235292) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1531287650685304852) (lf 1130533257969762312) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 17114783975) (lf 7231790284410349322248) (lf 17114783975) (lf 17114783975))) (node (node (lf 12148121765) (lf 1008895937332641822) (lf 12148121765) (lf 12148121765)) (node (lf 4362592311) (lf 7379508364282998194206) (lf 4362592311) (lf 4362592311)) (node (lf 15101305037) (lf 1130504671472320532) (lf 15101305037) (lf 15101305037)) (node (lf 3326211) (lf 7231862344203410636812) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1597573) (lf 3522833) (lf 6789140487533087719438) (lf 1597573)) (node (lf 11745419399) (lf 11544059948) (lf 11745419399) (lf 11745419399)) (node (lf 9371810785588483047582) (lf 7896125284738862252062) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1826975) (lf 792718756635082774) (lf 1826975) (lf 1826975))) (node (node (lf 5033287691) (lf 3227973) (lf 8560226081394077073430) (lf 5033287691)) (node (lf 103915728511117) (lf 954875284275494988) (lf 103915728511117) (lf 103915728511117)) (node (lf 12101424440460528091144) (lf 112161863598126) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 7986815079) (lf 1130500274633703462) (lf 7986815079) (lf 7986815079))) (node (node (lf 1204243) (lf 3342703) (lf 135255500439656) (lf 1204243)) (node (lf 8929043885775664726162) (lf 1144008871808172048) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 14027415695) (lf 9371909865326282195008) (lf 14027415695) (lf 14027415695)) (node (lf 17114718439) (lf 1130538759554515012) (lf 17114718439) (lf 17114718439))) (node (node (lf 237595) (lf 1597456) (lf 8707800059272789360708) (lf 237595)) (node (lf 1581241) (lf 7527082315773431414812) (lf 1581241) (lf 1581241)) (node (lf 16577650899) (lf 1044920335097200652) (lf 16577650899) (lf 16577650899)) (node (lf 17248985321) (lf 129751499767816) (lf 17248985321) (lf 17248985321)))) (node (node (node (lf 1409392645) (lf 3490079) (lf 114359142055956) (lf 1409392645)) (node (lf 15637733513) (lf 11677491246) (lf 15637733513) (lf 15637733513)) (node (lf 1153027620231119024) (lf 95669054717996) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 843877) (lf 11007123492) (lf 843877) (lf 843877))) (node (node (lf 24740957888517) (lf 3539277) (lf 134151425392676) (lf 24740957888517)) (node (lf 61026184060967) (lf 14228676692) (lf 61026184060967) (lf 61026184060967)) (node (lf 13490495625) (lf 7527136372163099492404) (lf 13490495625) (lf 13490495625)) (node (lf 16577781959) (lf 1107976778201088038) (lf 16577781959) (lf 16577781959))) (node (node (lf 5704491029) (lf 3187075) (lf 1153018272636338212) (lf 5704491029)) (node (lf 103915996881045) (lf 864791188308672528) (lf 103915996881045) (lf 103915996881045)) (node (lf 1071978771065127054) (lf 123159530176596) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 2007157) (lf 1062963871671484496) (lf 2007157) (lf 2007157))) (node (node (lf 990878240020267148) (lf 954852741669879836) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1564843) (lf 7822338307344378200092) (lf 1564843) (lf 1564843)) (node (lf 15101255881) (lf 1130500273023090702) (lf 15101255881) (lf 15101255881)) (node (lf 2089087) (lf 9076680864566774104072) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1105927) (lf 3522861) (lf 90170020102166) (lf 1105927)) (node (lf 1044936280432214152) (lf 864791194952532022) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 117111747322053) (lf 7527172396562072010796) (lf 117111747322053) (lf 117111747322053)) (node (lf 1892547) (lf 15570526312) (lf 1892547) (lf 1892547))) (node (node (lf 918828892453707908) (lf 3440987) (lf 129754184122416) (lf 918828892453707908)) (node (lf 131403384971407) (lf 17046683715) (lf 131403384971407) (lf 131403384971407)) (node (lf 44535388921869) (lf 116560312827956) (lf 44535388921869) (lf 44535388921869)) (node (lf 7449960523) (lf 1130537658700693552) (lf 7449960523) (lf 7449960523))) (node (node (lf 3691175955) (lf 1597475) (lf 1153022670817132582) (lf 3691175955)) (node (lf 65424633258023) (lf 13690830864) (lf 65424633258023) (lf 65424633258023)) (node (lf 5704933395) (lf 738675560167014408) (lf 5704933395) (lf 5704933395)) (node (lf 65428660084791) (lf 140754334613612) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 319523) (lf 878301993499017246) (lf 319523) (lf 319523)) (node (lf 4094074909) (lf 7527046288075924013086) (lf 4094074909) (lf 4094074909)) (node (lf 1810587) (lf 1107970730014720014) (lf 1810587) (lf 1810587)) (node (lf 9408965512754617893054) (lf 91268860657676) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 11208351879) (lf 3359035) (lf 7305649325995941199894) (lf 11208351879)) (node (lf 26941055082509) (lf 954868679756480547) (lf 26941055082509) (lf 26941055082509)) (node (lf 12027736550504384708614) (lf 7084369475098456277038) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7852564549) (lf 792723704772952100) (lf 7852564549) (lf 7852564549))) (node (node (lf 783713206178758790) (lf 3178857) (lf 129755526299716) (lf 783713206178758790)) (node (lf 1369129474381430800) (lf 819741997224149008) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 114912724033677) (lf 117659958689846) (lf 114912724033677) (lf 114912724033677)) (node (lf 130307497500845) (lf 1130537659237564472) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 819742003734659206) (lf 105564055535632) (lf 1153049059767681072) (lf 819742003734659206)) (node (lf 9076653868811560468630) (lf 86871887822876) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 117112149942421) (lf 1130538755527983112) (lf 117112149942421) (lf 117112149942421)) (node (lf 16577650871) (lf 9002677715489687502856) (lf 16577650871) (lf 16577650871))) (node (node (lf 15369412773) (lf 13087522846) (lf 15369412773) (lf 15369412773)) (node (lf 4228309039) (lf 98966650126366) (lf 4228309039) (lf 4228309039)) (node (lf 14832738461) (lf 1130512368053829652) (lf 14832738461) (lf 14832738461)) (node (lf 3482023) (lf 81373390077966) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1597575) (lf 3424537) (lf 9002749776382260445198) (lf 1597575)) (node (lf 100617059360903) (lf 1144021519279570988) (lf 100617059360903) (lf 100617059360903)) (node (lf 1441187619047702584) (lf 9371900839435329765406) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 193520556818512) (lf 1130511268676403222) (lf 193520556818512) (lf 193520556818512))) (node (node (lf 13624254603) (lf 3211591) (lf 9076734915458884042774) (lf 13624254603)) (node (lf 130304812884133) (lf 13691543628) (lf 130304812884133) (lf 130304812884133)) (node (lf 13490512069) (lf 9371900848231422787630) (lf 13490512069) (lf 13490512069)) (node (lf 7449927751) (lf 891803996086911014) (lf 7449927751) (lf 7449927751))) (node (node (lf 12013707411) (lf 3195253) (lf 135255768875116) (lf 12013707411)) (node (lf 64324987412517) (lf 900815587817930768) (lf 64324987412517) (lf 64324987412517)) (node (lf 16040845521) (lf 112163608428616) (lf 16040845521) (lf 16040845521)) (node (lf 1144045712696983726) (lf 1130531063107223622) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1286299) (lf 774708756574732316) (lf 1153049061109858372) (lf 1286299)) (node (lf 499739) (lf 7527091322972686172188) (lf 499739) (lf 499739)) (node (lf 16577650887) (lf 1098963530625744908) (lf 16577650887) (lf 16577650887)) (node (lf 2105577) (lf 17180983304) (lf 2105577) (lf 2105577)))) (node (node (node (lf 4630683653) (lf 3227941) (lf 135249863294996) (lf 4630683653)) (node (lf 12416491657) (lf 864790088998453300) (lf 12416491657) (lf 12416491657)) (node (lf 581699) (lf 7896017206044386557996) (lf 581699) (lf 581699)) (node (lf 942183) (lf 11812429872) (lf 942183) (lf 942183))) (node (node (lf 95118293049483) (lf 3277139) (lf 101166210285606) (lf 95118293049483)) (node (lf 61026049810447) (lf 1008923977362178134) (lf 61026049810447) (lf 61026049810447)) (node (lf 8560226109437932765320) (lf 9371810779537410097204) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1908841) (lf 1130504673351368752) (lf 1908841) (lf 1908841))) (node (node (lf 117108525670547) (lf 3416479) (lf 1153022670682914852) (lf 117108525670547)) (node (lf 9002857885867424759956) (lf 12214255632) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 44535388905489) (lf 139652339056726) (lf 44535388905489) (lf 44535388905489)) (node (lf 7852564565) (lf 1130537660848177232) (lf 7852564565) (lf 7852564565))) (node (node (lf 1302559) (lf 10469531676) (lf 1302559) (lf 1302559)) (node (lf 1466523) (lf 116558702215196) (lf 1466523) (lf 1466523)) (node (lf 1843413) (lf 891797947900542990) (lf 1843413) (lf 1843413)) (node (lf 1720444884026638398) (lf 9076689871766028861448) (lf 1720444884026638398) (lf 1720444884026638398)))) (node (node (node (lf 4764803079) (lf 3506479) (lf 107762206408726) (lf 4764803079)) (node (lf 7181033515) (lf 954863182198366262) (lf 7181033515) (lf 7181033515)) (node (lf 117111747289221) (lf 112161729380396) (lf 117111747289221) (lf 117111747289221)) (node (lf 1925283) (lf 16846258284) (lf 1925283) (lf 1925283))) (node (node (lf 25839664226311) (lf 3408225) (lf 17181311024) (lf 25839664226311)) (node (lf 8781505959783715651750) (lf 783712100156669968) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 44535388872717) (lf 123157382692916) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040943787) (lf 140754334122032) (lf 16040943787) (lf 16040943787))) (node (node (lf 5838921751) (lf 89620801110032) (lf 9002947947960004640806) (lf 5838921751)) (node (lf 93696104730989123407855654) (lf 14362001424) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14295916691) (lf 882790748243132424) (lf 14295916691) (lf 14295916691)) (node (lf 13798732086116386390102) (lf 1130538762775740532) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 1368227) (lf 900806791725080606) (lf 1368227) (lf 1368227)) (node (lf 499741) (lf 6641611579735509680158) (lf 499741) (lf 499741)) (node (lf 1826971) (lf 9932333076) (lf 1826971) (lf 1826971)) (node (lf 17248821441) (lf 108861046964236) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 13356032135) (lf 3506491) (lf 9076536757075279380502) (lf 13356032135)) (node (lf 59926403915789) (lf 12886237248) (lf 59926403915789) (lf 59926403915789)) (node (lf 8486466154191170060422) (lf 8264961095818015064110) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16443580645) (lf 891802896575283236) (lf 16443580645) (lf 16443580645))) (node (node (lf 26939175854089) (lf 3342697) (lf 127556637229126) (lf 26939175854089)) (node (lf 12953460909) (lf 954849988058529808) (lf 12953460909) (lf 12953460909)) (node (lf 130306960629957) (lf 7527172407557188288576) (lf 130306960629957) (lf 130306960629957)) (node (lf 130307833036972) (lf 1130512371275055172) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 963870386419851398) (lf 109964249595920) (lf 8560172056890246201400) (lf 963870386419851398)) (node (lf 4362543159) (lf 6715389547731715719196) (lf 4362543159) (lf 4362543159)) (node (lf 16443416773) (lf 698140415009931276) (lf 16443416773) (lf 16443416773)) (node (lf 140204310323383) (lf 7305586267904576503816) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 125905692565637) (lf 783720904101576748) (lf 125905692565637) (lf 125905692565637)) (node (lf 8523341871) (lf 7527091324072197799966) (lf 8523341871) (lf 8523341871)) (node (lf 8523620447) (lf 1130531059751780372) (lf 8523620447) (lf 8523620447)) (node (lf 3211529) (lf 7674521152677973508110) (lf 3211529) (lf 3211529)))))) (node (node (node (node (node (lf 90119) (lf 3195149) (lf 114358739402766) (lf 90119)) (node (lf 56628540203047) (lf 878300894926897196) (lf 56628540203047) (lf 56628540203047)) (node (lf 17114341567) (lf 7896071241543333707806) (lf 17114341567) (lf 17114341567)) (node (lf 1843423) (lf 1130537656821645332) (lf 1843423) (lf 1843423))) (node (node (lf 4899086345) (lf 3440961) (lf 7674674279463350894614) (lf 4899086345)) (node (lf 97318390292645) (lf 954873083104755784) (lf 97318390292645) (lf 97318390292645)) (node (lf 57729796874311) (lf 8265006131814288850990) (lf 57729796874311) (lf 57729796874311)) (node (lf 15906676901) (lf 1130533259848810532) (lf 15906676901) (lf 15906676901))) (node (node (lf 44533509398541) (lf 3309933) (lf 127557308317776) (lf 44533509398541)) (node (lf 3691405331) (lf 819749693805658128) (lf 3691405331) (lf 3691405331)) (node (lf 8117504253868195217548) (lf 112163071557696) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 69826438291503) (lf 1062957274601717828) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 3825377289) (lf 117658683621392) (lf 9002947957855609290808) (lf 3825377289)) (node (lf 12416639157) (lf 6715398554930970476572) (lf 12416639157) (lf 12416639157)) (node (lf 1761367) (lf 792718755963994124) (lf 1761367) (lf 1761367)) (node (lf 2023669) (lf 91268592222216) (lf 2023669) (lf 2023669)))) (node (node (node (lf 1597587) (lf 3473693) (lf 7674521155976508391444) (lf 1597587)) (node (lf 11208532105) (lf 918829986595848227) (lf 11208532105) (lf 11208532105)) (node (lf 141300197744817) (lf 139648580960286) (lf 141300197744817) (lf 141300197744817)) (node (lf 17248821471) (lf 1044920335768289302) (lf 17248821471) (lf 17248821471))) (node (node (lf 24740152582155) (lf 3457353) (lf 101166076067876) (lf 24740152582155)) (node (lf 8707709976289488486540) (lf 1144026468625399884) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 15638012103) (lf 139649654702126) (lf 15638012103) (lf 15638012103)) (node (lf 16040927463) (lf 1130531060959739942) (lf 16040927463) (lf 16040927463))) (node (node (lf 1220629) (lf 3211639) (lf 17181868148) (lf 1220629)) (node (lf 64324987297813) (lf 819754091852234768) (lf 64324987297813) (lf 64324987297813)) (node (lf 16040681615) (lf 139651399532616) (lf 16040681615) (lf 16040681615)) (node (lf 13651122103080490516530) (lf 1130537660177088582) (lf 13651122103080490516530) (lf 13651122103080490516530))) (node (node (lf 10478020865789331144716) (lf 819744752848519196) (lf 1153035867104346182) (lf 10478020865789331144716)) (node (lf 11584834534455200006170) (lf 8265006121918684200988) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 135804116164759) (lf 1130485979371716622) (lf 135804116164759) (lf 135804116164759)) (node (lf 2089211) (lf 7305739390291907379208) (lf 2089211) (lf 2089211)))) (node (node (node (lf 13221568645) (lf 3227943) (lf 7305793440084505690132) (lf 13221568645)) (node (lf 15637815433) (lf 1008905279020490804) (lf 15637815433) (lf 15637815433)) (node (lf 1663171) (lf 7896026213243641315372) (lf 1663171) (lf 1663171)) (node (lf 1892581) (lf 13154607172) (lf 1892581) (lf 1892581))) (node (node (lf 112711552835717) (lf 3490133) (lf 135251071254566) (lf 112711552835717)) (node (lf 91277957943850287122169870) (lf 1144031964036055126) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1679563) (lf 7822338320538517733428) (lf 1679563) (lf 1679563)) (node (lf 197919140266056) (lf 936845489918836784) (lf 197919140266056) (lf 197919140266056))) (node (node (lf 954848892909928580) (lf 3359103) (lf 8781541981979301953572) (lf 954848892909928580)) (node (lf 31339772796967) (lf 12885426192) (lf 31339772796967) (lf 31339772796967)) (node (lf 14027432137) (lf 698136016694919176) (lf 14027432137) (lf 14027432137)) (node (lf 16443547861) (lf 1099005862830047336) (lf 16443547861) (lf 16443547861))) (node (node (lf 855771350710796430) (lf 878296495940796446) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 9224227824150015983770) (lf 123155772080156) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 778315) (lf 1130531059349127182) (lf 778315) (lf 778315)) (node (lf 141304358887615) (lf 1153049057083326472) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 4764917767) (lf 3391797) (lf 134150485868566) (lf 4764917767)) (node (lf 11745452171) (lf 12214362166) (lf 11745452171) (lf 11745452171)) (node (lf 8412670170696942895236) (lf 139649520484396) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7315726437) (lf 16509747227) (lf 7315726437) (lf 7315726437))) (node (node (lf 96217938911371) (lf 3539297) (lf 129754720993336) (lf 96217938911371)) (node (lf 1450033) (lf 918820090991050768) (lf 1450033) (lf 1450033)) (node (lf 12249124497688531337228) (lf 105565330604086) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 59930564993069) (lf 936849887965347896) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 100615985488019) (lf 95660598910992) (lf 1153029268558086192) (lf 100615985488019)) (node (lf 135801968418967) (lf 6641539521041959993372) (lf 135801968418967) (lf 135801968418967)) (node (lf 64327135043605) (lf 1130517864806744072) (lf 64327135043605) (lf 64327135043605)) (node (lf 17114783987) (lf 81372987424776) (lf 17114783987) (lf 17114783987))) (node (node (lf 10773348923200854310916) (lf 954852741804097566) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12685058205) (lf 8264925058224903012382) (lf 12685058205) (lf 12685058205)) (node (lf 1663131) (lf 747682760227078164) (lf 1663131) (lf 1663131)) (node (lf 3219847) (lf 135249326424076) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1138821) (lf 3244303) (lf 135249460641806) (lf 1138821)) (node (lf 10847144912192639614982) (lf 900827139401121836) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 12819226783) (lf 7822320294045380313118) (lf 12819226783) (lf 12819226783)) (node (lf 17114587351) (lf 738675561106538518) (lf 17114587351) (lf 17114587351))) (node (node (lf 109960357789828) (lf 3547567) (lf 8560172038198548529174) (lf 109960357789828)) (node (lf 103915728511141) (lf 13422362691) (lf 103915728511141) (lf 103915728511141)) (node (lf 44535120437257) (lf 8265042160611307880494) (lf 44535120437257) (lf 44535120437257)) (node (lf 9003074085041038983332) (lf 1107975678689460260) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 10035389090457605750796) (lf 3260783) (lf 17181573200) (lf 10035389090457605750796)) (node (lf 16308936883) (lf 954857684640038928) (lf 16308936883) (lf 16308936883)) (node (lf 8707854109071898083468) (lf 9371900858127027437632) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 17114718443) (lf 1098986071620747332) (lf 17114718443) (lf 17114718443))) (node (node (lf 153935386165256) (lf 286736) (lf 9076689904751377694788) (lf 153935386165256)) (node (lf 12953526453) (lf 95667980976156) (lf 12953526453) (lf 12953526453)) (node (lf 12617996332616565440534) (lf 891797947766325260) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 17249001657) (lf 108860778528776) (lf 17249001657) (lf 17249001657)))) (node (node (node (lf 1409359877) (lf 3408159) (lf 101165002326036) (lf 1409359877)) (node (lf 15637815463) (lf 1008901984982138926) (lf 15637815463) (lf 15637815463)) (node (lf 9445602264933595545776) (lf 7527055302971760164908) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 141302345474257) (lf 1130534358420930582) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 24740957921293) (lf 3440973) (lf 127554355527716) (lf 24740957921293)) (node (lf 26941189349415) (lf 1008922877850550356) (lf 26941189349415) (lf 26941189349415)) (node (lf 128107132035269) (lf 100067638165556) (lf 128107132035269) (lf 128107132035269)) (node (lf 16577847527) (lf 1130534359494672422) (lf 16577847527) (lf 16577847527))) (node (node (lf 29139004465171) (lf 3309943) (lf 8560036937906308562980) (lf 29139004465171)) (node (lf 103916265447573) (lf 954862082686615568) (lf 103916265447573) (lf 103916265447573)) (node (lf 999913480043151502) (lf 9371954907919625748556) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 16577880243) (lf 140754334302278) (lf 16577880243) (lf 16577880243))) (node (node (lf 103914386137229) (lf 918823944650850332) (lf 1153049061915164752) (lf 103914386137229)) (node (lf 1548443) (lf 7822320292945868685340) (lf 1548443) (lf 1548443)) (node (lf 15101255893) (lf 747682759824424974) (lf 15101255893) (lf 15101255893)) (node (lf 25502318652) (lf 7305793433487435923464) (lf 25502318652) (lf 25502318652)))) (node (node (node (lf 11074183301) (lf 3309867) (lf 8560181044298291658772) (lf 11074183301)) (node (lf 1044931881714614408) (lf 12080144436) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 97926681079912863791333380) (lf 8265006130714777223212) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1876131) (lf 16845946950) (lf 1876131) (lf 1876131))) (node (node (lf 918828891447050372) (lf 3490135) (lf 108863462883376) (lf 918828891447050372)) (node (lf 131404458762415) (lf 1144037461594194016) (lf 131404458762415) (lf 131404458762415)) (node (lf 1663115) (lf 9371864822732938641460) (lf 1663115) (lf 1663115)) (node (lf 1908965) (lf 1062946279485440048) (lf 1908965) (lf 1908965))) (node (node (lf 954862087519248516) (lf 3506559) (lf 6789194543922755797030) (lf 954862087519248516)) (node (lf 65424767508519) (lf 963880277192015888) (lf 65424767508519) (lf 65424767508519)) (node (lf 1728595) (lf 1130485978969063432) (lf 1728595) (lf 1728595)) (node (lf 2023543) (lf 1071986464089030764) (lf 2023543) (lf 2023543))) (node (node (lf 8191210140077751713934) (lf 810734798842003486) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4362575901) (lf 6715389548831227346974) (lf 4362575901) (lf 4362575901)) (node (lf 1810643) (lf 1130534357884059662) (lf 1810643) (lf 1810643)) (node (lf 9445881521099734106302) (lf 82472767504396) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 11208302727) (lf 3408183) (lf 6493992586751244533782) (lf 11208302727)) (node (lf 59926672416811) (lf 900825483422752832) (lf 59926672416811) (lf 59926672416811)) (node (lf 12027664485213765386246) (lf 8264952088618760306734) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 7852630117) (lf 2097403) (lf 7852630117) (lf 7852630117))) (node (node (lf 10671480967) (lf 3260771) (lf 108864805060676) (lf 10671480967)) (node (lf 35737416605713) (lf 774706000279355408) (lf 35737416605713) (lf 35737416605713)) (node (lf 130305886871693) (lf 112162400469046) (lf 130305886871693) (lf 130305886871693)) (node (lf 7315497005) (lf 1071957876786708536) (lf 7315497005) (lf 7315497005))) (node (node (lf 118208171532423) (lf 100066497314832) (lf 9002947953457562779696) (lf 118208171532423)) (node (lf 9076653869361651925142) (lf 7526983236581629083676) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14295916741) (lf 1071941932593037320) (lf 14295916741) (lf 14295916741)) (node (lf 17114783959) (lf 7305577260705321746440) (lf 17114783959) (lf 17114783959))) (node (node (lf 11611185285) (lf 10603487262) (lf 11611185285) (lf 11611185285)) (node (lf 4362592303) (lf 7527082316872943042590) (lf 4362592303) (lf 4362592303)) (node (lf 15101304989) (lf 882790749048438804) (lf 15101304989) (lf 15101304989)) (node (lf 3350935) (lf 7305649320498383061004) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1138823) (lf 3391763) (lf 7231862345302922264590) (lf 1138823)) (node (lf 12282290311) (lf 11543273516) (lf 12282290311) (lf 12282290311)) (node (lf 1581121) (lf 112160789856286) (lf 1581121) (lf 1581121)) (node (lf 17114587295) (lf 1130500273559961622) (lf 17114587295) (lf 17114587295))) (node (node (lf 80396297311661228071944203) (lf 3293509) (lf 8707800033984021921814) (lf 80396297311661228071944203)) (node (lf 130304812916909) (lf 1008918473160097859) (lf 130304812916909) (lf 130304812916909)) (node (lf 12101532526851584983048) (lf 9371864819434403758126) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 7047274567) (lf 1130504672680280102) (lf 7047274567) (lf 7047274567))) (node (node (lf 1543675923) (lf 3482023) (lf 17181769832) (lf 1543675923)) (node (lf 1482805) (lf 810743593928343568) (lf 1482805) (lf 1482805)) (node (lf 14966988999) (lf 123158187999296) (lf 14966988999) (lf 14966988999)) (node (lf 140203773452463) (lf 936857584546742342) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 253979) (lf 139648916504592) (lf 9002947964452679057476) (lf 253979)) (node (lf 516157) (lf 8264952078723155656732) (lf 516157) (lf 516157)) (node (lf 14430134423) (lf 1062934733606715404) (lf 14430134423) (lf 14430134423)) (node (lf 2105589) (lf 130851011411976) (lf 2105589) (lf 2105589)))) (node (node (node (lf 2483134469) (lf 3522847) (lf 127553281785876) (lf 2483134469)) (node (lf 12416589989) (lf 13087653934) (lf 12416589989) (lf 12416589989)) (node (lf 1153027620096901296) (lf 9371729710346070769708) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 876645) (lf 16845668388) (lf 876645) (lf 876645))) (node (node (lf 42334217805837) (lf 3244369) (lf 135250937036836) (lf 42334217805837)) (node (lf 61026184060943) (lf 1144030864524427348) (lf 61026184060943) (lf 61026184060943)) (node (lf 128106595131529) (lf 7822284277342989189172) (lf 128106595131529) (lf 128106595131529)) (node (lf 16577781927) (lf 1130538757541249062) (lf 16577781927) (lf 16577781927))) (node (node (lf 5704687637) (lf 3219847) (lf 7231952429390097743908) (lf 5704687637)) (node (lf 134702322458773) (lf 900819985864507408) (lf 134702322458773) (lf 134702322458773)) (node (lf 1071978770662473870) (lf 139652204838996) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 7852679253) (lf 1071971070926241872) (lf 7852679253) (lf 7852679253))) (node (node (lf 990895282651873428) (lf 963859940924637212) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1564827) (lf 7896125283639350624284) (lf 1564827) (lf 1564827)) (node (lf 1843415) (lf 1130504671069667342) (lf 1843415) (lf 1843415)) (node (lf 1720444884563640414) (lf 1153029265873731592) (lf 1720444884563640414) (lf 1720444884563640414)))) (node (node (node (lf 1006706695) (lf 3359023) (lf 91269531746326) (lf 1006706695)) (node (lf 1400875) (lf 864791188510081078) (lf 1400875) (lf 1400875)) (node (lf 125907840344261) (lf 109962706092076) (lf 125907840344261) (lf 125907840344261)) (node (lf 1892515) (lf 16846225512) (lf 1892515) (lf 1892515))) (node (node (lf 1171471) (lf 3490139) (lf 130853695766576) (lf 1171471)) (node (lf 131403384938639) (lf 17047249022) (lf 131403384938639) (lf 131403384938639)) (node (lf 59928551710789) (lf 9371900851529957670964) (lf 59928551710789) (lf 59928551710789)) (node (lf 13355938164705535279146) (lf 1107982275759226928) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 5838659603) (lf 1335363) (lf 7674728331454972461094) (lf 5838659603)) (node (lf 65424633258007) (lf 1008922871206674448) (lf 65424633258007) (lf 65424633258007)) (node (lf 102158438002440724053245970) (lf 1130493675550572552) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 69826975162455) (lf 1130537662861443182) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 352291) (lf 864780749256523806) (lf 352291) (lf 352291)) (node (lf 499765) (lf 7895981169550786134046) (lf 499765) (lf 499765)) (node (lf 1827027) (lf 1130538755930636302) (lf 1827027) (lf 1827027)) (node (lf 17249067233) (lf 96766418878476) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 13355835527) (lf 3391803) (lf 8560027923010472411158) (lf 13355835527)) (node (lf 59926672416805) (lf 954868685058244672) (lf 59926672416805) (lf 59926672416805)) (node (lf 14430052551) (lf 7379517380278345973806) (lf 14430052551) (lf 14430052551)) (node (lf 7852564517) (lf 828752501791981604) (lf 7852564517) (lf 7852564517))) (node (node (lf 9346855575561) (lf 3211625) (lf 135253084520516) (lf 9346855575561)) (node (lf 11879702701) (lf 864777994168942608) (lf 11879702701) (lf 11879702701)) (node (lf 130306960662733) (lf 123157516910646) (lf 130306960662733) (lf 130306960662733)) (node (lf 130307833233612) (lf 1130538758749208632) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 963857191810515078) (lf 105557613084688) (lf 1153055656837546032) (lf 963857191810515078)) (node (lf 1515577) (lf 9371657643955939688476) (lf 1515577) (lf 1515577)) (node (lf 14832804037) (lf 140754333794312) (lf 14832804037) (lf 14832804037)) (node (lf 140204310421719) (lf 82472499068936) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 15369281669) (lf 1144003926154002462) (lf 15369281669) (lf 15369281669)) (node (lf 4228309023) (lf 9371756724247253647390) (lf 4228309023) (lf 4228309023)) (node (lf 1008927826794610844) (lf 936833944576983060) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3514795) (lf 6051198666989325418510) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1204363) (lf 3490073) (lf 9076536752677232869390) (lf 1204363)) (node (lf 127005875364007) (lf 819750793317302307) (lf 127005875364007) (lf 127005875364007)) (node (lf 1441187619047702576) (lf 117658348077086) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 23623114846) (lf 891797948437413910) (lf 23623114846) (lf 23623114846))) (node (node (lf 11476787339) (lf 3227975) (lf 1153035863883120662) (lf 11476787339)) (node (lf 130303739076749) (lf 13690830915) (lf 130303739076749) (lf 130303739076749)) (node (lf 128106595147973) (lf 8265105211006091182126) (lf 128106595147973) (lf 128106595147973)) (node (lf 7449927719) (lf 1130512369261789222) (lf 7449927719) (lf 7449927719))) (node (node (lf 14161191059) (lf 3277173) (lf 17181802604) (lf 14161191059)) (node (lf 64324987412501) (lf 918829986595848208) (lf 64324987412501) (lf 64324987412501)) (node (lf 14966988943) (lf 116561655005256) (lf 14966988943) (lf 14966988943)) (node (lf 1990771) (lf 1062958374113345606) (lf 1990771) (lf 1990771))) (node (node (lf 1302683) (lf 878296495806578716) (lf 8560226107782356140102) (lf 1302683)) (node (lf 516147) (lf 7896026204447548293148) (lf 516147) (lf 516147)) (node (lf 14430036119) (lf 1130537656284774412) (lf 14430036119) (lf 14430036119)) (node (lf 17248886969) (lf 7305658325498614562824) (lf 17248886969) (lf 17248886969)))) (node (node (node (lf 4630814725) (lf 3309861) (lf 17181081620) (lf 4630814725)) (node (lf 15637880997) (lf 900818892459933748) (lf 15637880997) (lf 15637880997)) (node (lf 614467) (lf 98967589650476) (lf 614467) (lf 614467)) (node (lf 843843) (lf 16845766704) (lf 843843) (lf 843843))) (node (node (lf 112710479093899) (lf 3375445) (lf 114360350015526) (lf 112710479093899)) (node (lf 61026049777679) (lf 14362001443) (lf 61026049777679) (lf 61026049777679)) (node (lf 1663051) (lf 7527172400960118521908) (lf 1663051) (lf 1663051)) (node (lf 1621353597059760200) (lf 882802294390292528) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 99516339626117) (lf 3441021) (lf 7305793448880598712356) (lf 99516339626117)) (node (lf 9002839869819446395028) (lf 1144014369366392848) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 53331750395921) (lf 139653010145376) (lf 53331750395921) (lf 53331750395921)) (node (lf 7852564533) (lf 1062977065811017832) (lf 7852564533) (lf 7852564533))) (node (node (lf 10551816850382935736334) (lf 13087506460) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 2056371) (lf 9371900838335818137628) (lf 2056371) (lf 2056371)) (node (lf 1745097) (lf 1130512367651176462) (lf 1745097) (lf 1745097)) (node (lf 14093884494345342271550) (lf 1153030365385375752) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 1543626759) (lf 3178801) (lf 108861718052886) (lf 1543626759)) (node (lf 90068884478223274941366282) (lf 963870386754863158) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 125907840311429) (lf 116559775957036) (lf 125907840311429) (lf 125907840311429)) (node (lf 1990851) (lf 15973179502) (lf 1990851) (lf 1990851))) (node (node (lf 25840603766799) (lf 3440993) (lf 107764488110136) (lf 25840603766799)) (node (lf 8781442908838841073806) (lf 810733698323546128) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 59928820162573) (lf 9371954894725486215220) (lf 59928820162573) (lf 59928820162573)) (node (lf 9224444023324234301610) (lf 882806692436803640) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 30238650327059) (lf 86865915133968) (lf 9076734924254977064998) (lf 30238650327059)) (node (lf 93696104730989123407855638) (lf 15033171984) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16309215443) (lf 1130511267736879112) (lf 16309215443) (lf 16309215443)) (node (lf 13798732086116386390070) (lf 76974940848136) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 1400995) (lf 900827138461597726) (lf 1400995) (lf 1400995)) (node (lf 12953559221) (lf 7084333437505344225310) (lf 12953559221) (lf 12953559221)) (node (lf 1728715) (lf 10403086356) (lf 1728715) (lf 1728715)) (node (lf 141304291655872) (lf 114358605185036) (lf 141304291655872) (lf 141304291655872)))) (node (node (node (lf 7305658333200028598407) (lf 3522875) (lf 7305658333195195957270) (lf 7305658333200028598407)) (node (lf 90671650296583557193433100) (lf 12885450816) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1646665) (lf 100067235512366) (lf 1646665) (lf 1646665)) (node (lf 15638241477) (lf 1130512369127571492) (lf 15638241477) (lf 15638241477))) (node (node (lf 44531361898505) (lf 3506539) (lf 129755660517446) (lf 44531361898505)) (node (lf 105564995961004) (lf 10603446288) (lf 105564995961004) (lf 105564995961004)) (node (lf 121509793800333) (lf 7896107289032050409536) (lf 121509793800333) (lf 121509793800333)) (node (lf 1067481769849749676) (lf 936856485035114564) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 7896026205551422750854) (lf 112155286855696) (lf 7674737348549831868472) (lf 7896026205551422750854)) (node (lf 4362543157) (lf 7527046286976412385308) (lf 4362543157) (lf 4362543157)) (node (lf 14295802005) (lf 10403020812) (lf 14295802005) (lf 14295802005)) (node (lf 140204310192311) (lf 7674521149379438624776) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 125906229436549) (lf 783720897659125804) (lf 125906229436549) (lf 125906229436549)) (node (lf 8523341855) (lf 7822239229252087496734) (lf 8523341855) (lf 8523341855)) (node (lf 6510338079) (lf 1130533258775068692) (lf 6510338079) (lf 6510338079)) (node (lf 3227913) (lf 90169483231246) (lf 3227913) (lf 3227913)))))) (node (node (node (node (node (lf 548871) (lf 3244301) (lf 127552879132686) (lf 548871)) (node (lf 10846928735012479320070) (lf 819749701120606252) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 12819292335) (lf 8265006123018195828766) (lf 12819292335) (lf 12819292335)) (node (lf 17114603743) (lf 1130538756333289492) (lf 17114603743) (lf 17114603743))) (node (node (lf 9740205138888510980100) (lf 3473729) (lf 1153022669743390742) (lf 9740205138888510980100)) (node (lf 97318390292621) (lf 954873077803057219) (lf 97318390292621) (lf 97318390292621)) (node (lf 44535120453641) (lf 105564793733166) (lf 44535120453641) (lf 44535120453641)) (node (lf 16443547845) (lf 1071946881670430756) (lf 16443547845) (lf 16443547845))) (node (node (lf 44533509398537) (lf 3162479) (lf 129756331606096) (lf 44533509398537)) (node (lf 92487031301390908245950482) (lf 864785690750451728) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 8707800064226900869260) (lf 9371864829330008408128) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1648378493627318318) (lf 1130533261996294212) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 1261038683465875464) (lf 123156241842192) (lf 1153049060304551992) (lf 1261038683465875464)) (node (lf 12953526455) (lf 7822203199355556839452) (lf 12953526455) (lf 12953526455)) (node (lf 65426781003799) (lf 828747552983023628) (lf 65426781003799) (lf 65426781003799)) (node (lf 16577896633) (lf 96766150443016) (lf 16577896633) (lf 16577896633)))) (node (node (node (lf 7158066364012550996100) (lf 3490077) (lf 90169885884436) (lf 7158066364012550996100)) (node (lf 15637733541) (lf 918829992434565166) (lf 15637733541) (lf 15637733541)) (node (lf 106115557171377) (lf 6641611587432091074604) (lf 106115557171377) (lf 106115557171377)) (node (lf 141302345490641) (lf 1130531059885998102) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 24740957888523) (lf 3244363) (lf 107763145932836) (lf 24740957888523)) (node (lf 8707709974640019669132) (lf 963886879429279828) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 13490512009) (lf 7527091336166825705524) (lf 13490512009) (lf 13490512009)) (node (lf 16577798375) (lf 1062940781927301158) (lf 16577798375) (lf 16577798375))) (node (node (lf 1946329107) (lf 3228023) (lf 17181884534) (lf 1946329107)) (node (lf 93089501971846011145191444) (lf 864790088797028368) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 14966907023) (lf 116561923440716) (lf 14966907023) (lf 14966907023)) (node (lf 16577896691) (lf 1107994370387132486) (lf 16577896691) (lf 16577896691))) (node (node (lf 1279038238836817932) (lf 819740898585133084) (lf 1153049061244076102) (lf 1279038238836817932)) (node (lf 1564861) (lf 105563585773596) (lf 1564861) (lf 1564861)) (node (lf 135804653068487) (lf 10403037198) (lf 135804653068487) (lf 135804653068487)) (node (lf 2056435) (lf 7674674271766769500168) (lf 2056435) (lf 2056435)))) (node (node (node (lf 10000375941) (lf 3260711) (lf 7674728321559367811092) (lf 10000375941)) (node (lf 15637880969) (lf 1008913530995081268) (lf 15637880969) (lf 15637880969)) (node (lf 1728707) (lf 8264961094718503436332) (lf 1728707) (lf 1728707)) (node (lf 1925349) (lf 16845930564) (lf 1925349) (lf 1925349))) (node (node (lf 112711552966797) (lf 3359063) (lf 17181229094) (lf 112711552966797)) (node (lf 91277957943850287122137102) (lf 15033720928) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 15772262603) (lf 7896125296833490157620) (lf 15772262603) (lf 15772262603)) (node (lf 197919140249672) (lf 1130517867491098672) (lf 197919140249672) (lf 197919140249672))) (node (node (lf 954862087519248530) (lf 3383707) (lf 9076689887159191650340) (lf 954862087519248530)) (node (lf 31339772796951) (lf 1144019866924613648) (lf 31339772796951) (lf 31339772796951)) (node (lf 15101206733) (lf 1130481580922486792) (lf 15101206733) (lf 15101206733)) (node (lf 16443547829) (lf 1108013062084804712) (lf 16443547829) (lf 16443547829))) (node (node (lf 999886538786652302) (lf 783715955963707422) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1548349) (lf 9371954881531346681884) (lf 1548349) (lf 1548349)) (node (lf 778267) (lf 1062934733740933134) (lf 778267) (lf 778267)) (node (lf 141304358756543) (lf 78074720927756) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 4765048839) (lf 3424565) (lf 135249997512726) (lf 4765048839)) (node (lf 15772016811) (lf 13087719478) (lf 15772016811) (lf 15772016811)) (node (lf 8412670172895966150788) (lf 6715425586424339398702) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7852597349) (lf 16510050422) (lf 7852597349) (lf 7852597349))) (node (node (lf 10671480971) (lf 3162467) (lf 134152767569976) (lf 10671480971)) (node (lf 35737416622125) (lf 954848888546885648) (lf 35737416622125) (lf 35737416622125)) (node (lf 114912724082885) (lf 9371810780636921724982) (lf 114912724082885) (lf 114912724082885)) (node (lf 7315693645) (lf 1130517868027969592) (lf 7315693645) (lf 7315693645))) (node (node (lf 118208171532435) (lf 95668450738192) (lf 7674737344151785357360) (lf 118208171532435)) (node (lf 135801968320663) (lf 6715326497336932417564) (lf 135801968320663) (lf 135801968320663)) (node (lf 1531287650685304900) (lf 1130531058946473992) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 16577880279) (lf 6051198663690790535176) (lf 16577880279) (lf 16577880279))) (node (node (lf 10773348927598900822020) (lf 954849988058832926) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 12684992669) (lf 95668115193886) (lf 12684992669) (lf 12684992669)) (node (lf 9224371956932425629850) (lf 1130494775867523092) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3293443) (lf 17181016076) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1204357) (lf 3457297) (lf 17181032462) (lf 1204357)) (node (lf 88859811120685952352403462) (lf 918828892922937388) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 17114325167) (lf 109961766567966) (lf 17114325167) (lf 17114325167)) (node (lf 14967038111) (lf 747682760361295894) (lf 14967038111) (lf 14967038111))) (node (node (lf 1138699) (lf 3178821) (lf 7674737329858134196246) (lf 1138699)) (node (lf 97318390243469) (lf 13423370312) (lf 97318390243469) (lf 97318390243469)) (node (lf 57729259970569) (lf 109962840309806) (lf 57729259970569) (lf 57729259970569)) (node (lf 1892455) (lf 140748495478820) (lf 1892455) (lf 1892455))) (node (node (lf 10035389090457605750792) (lf 3285391) (lf 129757942218856) (lf 10035389090457605750792)) (node (lf 12282388627) (lf 1008900880973791248) (lf 12282388627) (lf 12282388627)) (node (lf 14027415751) (lf 8265105220901695832128) (lf 14027415751) (lf 14027415751)) (node (lf 140203773485231) (lf 1130537660042870852) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 153935386148872) (lf 1335312) (lf 1153030369411907652) (lf 153935386148872)) (node (lf 12953526453) (lf 9371729701549977747484) (lf 12953526453) (lf 12953526453)) (node (lf 12618104422856248672278) (lf 1130512367516958732) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2023657) (lf 114358336749576) (lf 2023657) (lf 2023657)))) (node (node (node (lf 2483101701) (lf 3440927) (lf 107762072190996) (lf 2483101701)) (node (lf 12416508041) (lf 11677319203) (lf 12416508041) (lf 12416508041)) (node (lf 1153027620231151800) (lf 7822203208151649861676) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 17248821457) (lf 1130537656955863062) (lf 17248821457) (lf 17248821457))) (node (node (lf 42333143965709) (lf 3457357) (lf 129753378816036) (lf 42333143965709)) (node (lf 26941189349391) (lf 14228414548) (lf 26941189349391) (lf 26941189349391)) (node (lf 114912455598217) (lf 9371765743541136310324) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040911047) (lf 1098969578946330662) (lf 16040911047) (lf 16040911047))) (node (node (lf 46731190509587) (lf 3342711) (lf 7305703376888051138596) (lf 46731190509587)) (node (lf 101716973625493) (lf 12080021520) (lf 101716973625493) (lf 101716973625493)) (node (lf 1071971074081079438) (lf 139651667968076) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 16309182643) (lf 1044949473161969744) (lf 16309182643) (lf 16309182643))) (node (node (lf 121506572181645) (lf 918820090991370268) (lf 1153051260938453072) (lf 121506572181645)) (node (lf 2056381) (lf 109961632350236) (lf 2056381) (lf 2056381)) (node (lf 14430150857) (lf 1130494775464869902) (lf 14430150857) (lf 14430150857)) (node (lf 25502253116) (lf 7674728314962298044424) (lf 25502253116) (lf 25502253116)))) (node (node (node (lf 13221666949) (lf 3391789) (lf 8560226080294565445652) (lf 13221666949)) (node (lf 1044936279761125512) (lf 13087703092) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 97926681115941660810297348) (lf 105564659515436) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925351) (lf 13959913552) (lf 1925351) (lf 1925351))) (node (node (lf 918828892453707914) (lf 3359067) (lf 114361021104176) (lf 918828892453707914)) (node (lf 131403519221903) (lf 1144037463741677664) (lf 131403519221903) (lf 131403519221903)) (node (lf 1679437) (lf 7896161325630509187124) (lf 1679437) (lf 1679437)) (node (lf 1908937) (lf 1071953478740197424) (lf 1908937) (lf 1908937))) (node (node (lf 1237015) (lf 3539327) (lf 1153018272770555942) (lf 1237015)) (node (lf 65424767508503) (lf 13422362640) (lf 65424767508503) (lf 65424767508503)) (node (lf 5839167571) (lf 10402988040) (lf 5839167571) (lf 5839167571)) (node (lf 69826975260759) (lf 1130534364192292972) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 1335331) (lf 819744752982736926) (lf 1335331) (lf 1335331)) (node (lf 532541) (lf 7084324430306089467934) (lf 532541) (lf 532541)) (node (lf 1810635) (lf 1098963530759962638) (lf 1810635) (lf 1810635)) (node (lf 9445881521099733975230) (lf 1153003977374351372) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 13355786375) (lf 3424567) (lf 6789140491931134230550) (lf 13355786375)) (node (lf 59926403964965) (lf 900827140743299136) (lf 59926403964965) (lf 59926403964965)) (node (lf 12027736542807803314182) (lf 98967723868206) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7315693637) (lf 747687708499165220) (lf 7315693637) (lf 7315693637))) (node (node (lf 11745222791) (lf 3309923) (lf 114362363281476) (lf 11745222791)) (node (lf 1369129474381430828) (lf 783713199668314128) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 121510062301381) (lf 9371864823832450269238) (lf 121510062301381) (lf 121510062301381)) (node (lf 13429720636300764741676) (lf 1130534360702631992) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 118209782210711) (lf 100060054863888) (lf 9076734929752535203888) (lf 118209782210711)) (node (lf 9076626847213796245654) (lf 7822131141761518780444) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16443416787) (lf 1130534357481406472) (lf 16443416787) (lf 16443416787)) (node (lf 17114783927) (lf 7674512142180183867400) (lf 17114783927) (lf 17114783927))) (node (node (lf 15369347237) (lf 10940039198) (lf 15369347237) (lf 15369347237)) (node (lf 4362592287) (lf 7822230222052832739358) (lf 4362592287) (lf 4362592287)) (node (lf 14832804045) (lf 1130511268542185492) (lf 14832804045) (lf 14832804045)) (node (lf 3416479) (lf 7674584201973245181964) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1204359) (lf 3277079) (lf 7305649321597894688782) (lf 1204359)) (node (lf 15503646887) (lf 13087637548) (lf 15503646887) (lf 15503646887)) (node (lf 11806208975238779568176) (lf 9371864810638310735902) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1843297) (lf 1130504671606538262) (lf 1843297) (lf 1843297))) (node (node (lf 9597722763) (lf 3342661) (lf 8781587010278994346006) (lf 9597722763)) (node (lf 130304007577741) (lf 1008918479804039244) (lf 130304007577741) (lf 130304007577741)) (node (lf 12101532530700077006856) (lf 8265096203806836424750) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 7047274535) (lf 882796796832153638) (lf 7047274535) (lf 7047274535))) (node (node (lf 82814444134824463330082835) (lf 3539315) (lf 130857722298476) (lf 82814444134824463330082835)) (node (lf 31339638579237) (lf 819750793317302288) (lf 31339638579237) (lf 31339638579237)) (node (lf 16040730823) (lf 9371954901322555981888) (lf 16040730823) (lf 16040730823)) (node (lf 16040911023) (lf 1130517868967493702) (lf 16040911023) (lf 16040911023))) (node (node (lf 221203) (lf 734173611149213724) (lf 9076734940747651481668) (lf 221203)) (node (lf 499763) (lf 98966515908636) (lf 499763) (lf 499763)) (node (lf 14967038151) (lf 1071941932861472780) (lf 14967038151) (lf 14967038151)) (node (lf 2007273) (lf 134149546344456) (lf 2007273) (lf 2007273)))) (node (node (node (lf 4630618117) (lf 3178789) (lf 129752305074196) (lf 4630618117)) (node (lf 11879620745) (lf 819754099167117364) (lf 11879620745) (lf 11879620745)) (node (lf 1597507) (lf 7527082324569524437036) (lf 1597507) (lf 1597507)) (node (lf 827459) (lf 11141341222) (lf 827459) (lf 827459))) (node (node (lf 80999653353768227677749252) (lf 3293521) (lf 17181212708) (lf 80999653353768227677749252)) (node (lf 25841409253391) (lf 1008923975214694486) (lf 25841409253391) (lf 25841409253391)) (node (lf 14027399305) (lf 8265006135112823734324) (lf 14027399305) (lf 14027399305)) (node (lf 15503777959) (lf 140754334040102) (lf 15503777959) (lf 15503777959))) (node (node (lf 46732801187861) (lf 3375485) (lf 7305739405685070168100) (lf 46732801187861)) (node (lf 6936804533563976614036) (lf 918834384642424848) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1712209) (lf 123159664394326) (lf 1712209) (lf 1712209)) (node (lf 7852679221) (lf 1130534362313244752) (lf 7852679221) (lf 7852679221))) (node (node (lf 990895282651873420) (lf 10469269532) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 2056383) (lf 112160655638556) (lf 2056383) (lf 2056383)) (node (lf 1761481) (lf 882790748645785614) (lf 1761481) (lf 1761481)) (node (lf 1720444884563640382) (lf 7674737322161552801800) (lf 1720444884563640382) (lf 1720444884563640382)))) (node (node (node (lf 1543577607) (lf 3408175) (lf 96767089967126) (lf 1543577607)) (node (lf 3154485291) (lf 900827140072210486) (lf 3154485291) (lf 3154485291)) (node (lf 112713432342661) (lf 7822338316140471222316) (lf 112713432342661) (lf 112713432342661)) (node (lf 1990891) (lf 15838576667) (lf 1990891) (lf 1990891))) (node (node (lf 17043571204107) (lf 3318163) (lf 134152230699056) (lf 17043571204107)) (node (lf 131404458745999) (lf 711654505045000208) (lf 131404458745999) (lf 131404458745999)) (node (lf 42336231399437) (lf 117659824472116) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040960235) (lf 1130538758212337712) (lf 16040960235) (lf 16040960235))) (node (node (lf 3691241495) (lf 89620666875920) (lf 7674737338654227218470) (lf 3691241495)) (node (lf 65424633159703) (lf 14227767312) (lf 65424633159703) (lf 65424633159703)) (node (lf 14430150867) (lf 1130494775062216712) (lf 14430150867) (lf 14430150867)) (node (lf 69826975162423) (lf 1108016360619688046) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 417827) (lf 864777994370547742) (lf 417827) (lf 417827)) (node (lf 4094009373) (lf 94568603549726) (lf 4094009373) (lf 4094009373)) (node (lf 1827019) (lf 698140415546802196) (lf 1827019) (lf 1827019)) (node (lf 17249067201) (lf 101164465455116) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 11208417415) (lf 3440955) (lf 8781388851895389683734) (lf 11208417415)) (node (lf 59926672416781) (lf 954868679756505152) (lf 59926672416781) (lf 59926672416781)) (node (lf 15503909063) (lf 7527091332868290822190) (lf 15503909063) (lf 15503909063)) (node (lf 6778560549) (lf 1130504672546062372) (lf 6778560549) (lf 6778560549))) (node (node (lf 26939175854093) (lf 3228009) (lf 17181474884) (lf 26939175854093)) (node (lf 106114751783085) (lf 900806791724777488) (lf 106114751783085) (lf 106114751783085)) (node (lf 121510062301325) (lf 9371954895824997842998) (lf 121510062301325) (lf 121510062301325)) (node (lf 130307833233580) (lf 140749837656120) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 963870386419851410) (lf 107215269134352) (lf 7305793459875714990136) (lf 963870386419851410)) (node (lf 35737953558581) (lf 6420241642551826022428) (lf 35737953558581) (lf 35737953558581)) (node (lf 16443482325) (lf 698136016963354636) (lf 16443482325) (lf 16443482325)) (node (lf 140204310421687) (lf 6124994647185017716744) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 99517413499013) (lf 1144021518340046878) (lf 99517413499013) (lf 99517413499013)) (node (lf 8523341879) (lf 7084369466302363254814) (lf 8523341879) (lf 8523341879)) (node (lf 1826911) (lf 1130517865612050452) (lf 1826911) (lf 1826911)) (node (lf 3547567) (lf 82472901722126) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1335435) (lf 3375389) (lf 1153035863346249742) (lf 1335435)) (node (lf 8486322024707295297670) (lf 878301994572759086) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1441187619047669808) (lf 9371909846634584522782) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 193520556818512) (lf 1130512368188047382) (lf 193520556818512) (lf 193520556818512))) (node (node (lf 13624270987) (lf 3260743) (lf 1153049058022850582) (lf 13624270987)) (node (lf 6936768500368374268044) (lf 13691805772) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 110514274869385) (lf 117659421818926) (lf 110514274869385) (lf 110514274869385)) (node (lf 7986798663) (lf 936839992360697894) (lf 7986798663) (lf 7986798663))) (node (node (lf 12013723795) (lf 3309941) (lf 135255903092846) (lf 12013723795)) (node (lf 31339638464533) (lf 954858784151683088) (lf 31339638464533) (lf 31339638464533)) (node (lf 16040730767) (lf 9371900862525073948744) (lf 16040730767) (lf 16040730767)) (node (lf 7986913395) (lf 1130533262130511942) (lf 7986913395) (lf 7986913395))) (node (node (lf 1269907) (lf 783715955829489692) (lf 8707800060372300988486) (lf 1269907)) (node (lf 516139) (lf 8264961085922410414108) (lf 516139) (lf 516139)) (node (lf 16577650839) (lf 1107970729880502284) (lf 16577650839) (lf 16577650839)) (node (lf 2105529) (lf 7674593206973476683784) (lf 2105529) (lf 2105529)))) (node (node (node (lf 9463472261) (lf 3326245) (lf 7674593213570546450452) (lf 9463472261)) (node (lf 15637717129) (lf 918833290969448500) (lf 15637717129) (lf 15637717129)) (node (lf 680003) (lf 9371756731943835041836) (lf 680003) (lf 680003)) (node (lf 876611) (lf 12349300792) (lf 876611) (lf 876611))) (node (node (lf 112711552835723) (lf 3391829) (lf 129753513033766) (lf 112711552835723)) (node (lf 91276186993368266130636814) (lf 14362632278) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 7181279307) (lf 7822320306140008218676) (lf 7181279307) (lf 7181279307)) (node (lf 197919140266084) (lf 1130511270421233712) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 117108525670533) (lf 3473789) (lf 9002893903664964468772) (lf 117108525670533)) (node (lf 9002857884217955877012) (lf 900825483422728208) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 53331750363153) (lf 2056219) (lf 53331750363153) (lf 53331750363153)) (node (lf 7852433461) (lf 1130533264412213352) (lf 7852433461) (lf 7852433461))) (node (node (lf 10551960965571011592206) (lf 1144003926019784732) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1400987) (lf 8265105201110486532124) (lf 1400987) (lf 1400987)) (node (lf 1843401) (lf 936833944174329870) (lf 1843401) (lf 1843401)) (node (lf 141304358953199) (lf 8560226073697495678984) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 2617368583) (lf 3211569) (lf 114359276273686) (lf 2617368583)) (node (lf 11745468587) (lf 963877534855512118) (lf 11745468587) (lf 11745468587)) (node (lf 8412670172896167502018) (lf 117659287601196) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1990819) (lf 16846274670) (lf 1990819) (lf 1990819))) (node (node (lf 81604190059559036492267526) (lf 3473761) (lf 108863999754296) (lf 81604190059559036492267526)) (node (lf 8781505959783715651726) (lf 819740897712504848) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 59928551661581) (lf 139650057355316) (lf 59928551661581) (lf 59928551661581)) (node (lf 1941613) (lf 1130511270958104632) (lf 1941613) (lf 1941613))) (node (node (lf 30238650327047) (lf 94568939094032) (lf 1153035864956862502) (lf 30238650327047)) (node (lf 101717107859607) (lf 1144037459110920208) (lf 101717107859607) (lf 101717107859607)) (node (lf 14430134419) (lf 891797947497889800) (lf 14430134419) (lf 14430134419)) (node (lf 13798732086116386258998) (lf 5534662808028219293704) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 1466531) (lf 918823944785068062) (lf 1466531) (lf 1466531)) (node (lf 12953559213) (lf 7379481342685233922078) (lf 12953559213) (lf 12953559213)) (node (lf 2056403) (lf 16845537300) (lf 2056403) (lf 2056403)) (node (lf 3162371) (lf 127552744914956) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1122313) (lf 3350935) (lf 7674593214670058078230) (lf 1122313)) (node (lf 90673421184014633310388236) (lf 13087801408) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 44535120453701) (lf 9371765740242601426990) (lf 44535120453701) (lf 44535120453701)) (node (lf 15638241445) (lf 1044925283906158628) (lf 15638241445) (lf 15638241445))) (node (node (lf 44533509398543) (lf 3178861) (lf 134153707094086) (lf 44533509398543)) (node (lf 1466419) (lf 1144001175226662928) (lf 1466419) (lf 1466419)) (node (lf 130305886822541) (lf 109964048269376) (lf 130305886822541) (lf 130305886822541)) (node (lf 130307430383788) (lf 1130517868833275972) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 1543675913) (lf 112163272884240) (lf 8560181064089500958776) (lf 1543675913)) (node (lf 1405158271937331252) (lf 7895981168451274506268) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 121510330671253) (lf 16845471756) (lf 121510330671253) (lf 121510330671253)) (node (lf 9372058511608756486326) (lf 8559964864919107715080) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 8412526040113556504708) (lf 878297596391964716) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12953575607) (lf 8264961087021922041886) (lf 12953575607) (lf 12953575607)) (node (lf 8523604055) (lf 1071941933398343700) (lf 8523604055) (lf 8523604055)) (node (lf 3293449) (lf 91268994875406) (lf 3293449) (lf 3293449)))))))
set_option maxRecDepth 524288 in
private def p38106 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x18c1064817921e205a1a0c76d0ede05da19ec34107520cf29a0c1950bf60ff43dc91d103814cfe3028630a45b190c3ad88e9126a24920bdc40f245905de0bd801702ed1f363b787cca67b449485b832520794cee7b28f97064a3e0a99cc3ef0bfa49fa99bc4c50a594cd608c81428dff007405e91e68df71bfc32386faa66702c494286ed050224fc428c91510a1027e299852b013e03ca429c88d10a54cc634a86c2a65f095c162532d8d1607fa2b9c5730bcd4cae35893298dae1c6a993c09701914c960738026843f1024206821ea647101c1b453218cbe009a98fc11902e94c7632286470e354c6e2ec852ca63321fc47d53178d06483a98ac06726271b0c988c7e111e54c3e34a869722ad07960e8803504f60792986c11902914c2e0a0833aa6130e4419c5307812e03ca982c60b0bcd4c0e04b80cca3e706748f985e6a5ef04ec97b530183b64bfe35a821ea4f3100493c52fd8b96173c29552fb872610ca0e4c61303914be64a7887d874a223443e494b86ba252c437c93110dd4bde2f881b4839710340e541b7833606da97ac39308554bce200871aa5e3025c06552ef8342066c06552ed8ab21cc248dc93512354bae0ee8261004d4b0602d92c0a5d3074c973c34d04194b96200842aa5c71fe43f0c7e1113211ba970c0190cc14b7e351846f887611ba96ec2cd0f8a1c6a96dc43b00ce11c248ec90f12394b6618483c4a5af0eb41df829ea5ab013c0a252d383b61ac433052d1a3be1fe2967c1210b2a1582966c069252920e60438839259724d43fd52c991ee21864948860a58f1b04962c20b2587477c47948b791ae22da42ec93310b94b0621d846f010e226449987f8a57f097c16c52bd9de60c7c70252bb80d214b295cc567256f24f4460c93111814ad638c80f30a594ace22084b32563011423252af8cc21e9c39585e69273074490c81e88fdf24e43f792ad91b61872226c43908993f2e01a803d1f954aae21d846aa55320dc953c93311314a960e881e4a54701ac04652a18496094c109808ca53f01a4037852c8e531e9c394529d887219a4245844ca537201c41d5299898a1412394c7290bcd4a5e18f866b0072079a94ac25f013a03ca949d293020a03dc80252939f8e03fc7ee529182320512069c61508221f42067c0cf001a034a947c53d021949fe93f861ca51b17bc2298504a5171e94306877d0f9d4a260ca83f502ae0702943c3ed24b54a161ec86ed0f5d4a0e1e785f92503187c93fc41d24fb23844718888a4f706740e452778c0e49da93cc25f05ee0b7a93bc7a50fb21f9620287d0886b163c0a6c7f1105d051e0a3800f029910ce21a83a708651f8e027846089d300243f287e28137026c27480cca4eb1e943b287cf0baa1cc2939c61f24e31eec937c94511b1480e17b9202903724c440d526d881e1f4a935c67d08bd49a633581e4a43f110c90f52678b3a11ea3e6c40b0f9949962cd847aa4c71a44362526186220f1292fc30906d549760278148a4b70f3c20e5259926623ca92bc11902f11f4e3d287d2a4a311049285255888207640288026a4a7194c322925188ce151423244fb8d0613ec22f524f8bde179a48fd24b0d85241e49989068fd31fa448f45a38a1e14542d185e6a49b37346e585e6a497491447a52498d160144231524791ae2252922c9351071487e2ce84a108f520fe08c804d066a05223f6c7ed107d02860d080a09057487c41552438bd613142a38504a48307b401348358a32145c16f47f7906a187c3fb88e4a46748cc415523f8e020b7a91ec7a5043e1ac435a87d2a477076c10f5239823e05ca91bc11902e546ee2f691baa46b097c17a82dea467251c46c5231827e04ec013522f84be0b7a0e5c613033a03c40e5521d83364872916c7a50c221c643e8522b83b61adc10f52299126201e4948806a437066c90d49039252240a913c9351121001e00380010cde1bbc22689031252224a912c8d9118f251c46352239042236a427c93b109d48868eb88daa43f251c49b48cd91c623323f8c7f1119548762f9921b87c206da90cc89511ae20f28dec5f32379485e12f91f48f9b1e943e65215800e0004334844d24271b0c908c891126a23d28e0c643238223fa907c6d70ded483643389311279482e12f82daa413107c4a0520781461b7c8fd5205928a24da901c3df085548061cb835ca3ff030c0db51fd83ba077c1e251fb84be0a928f2c3eb23c947e68f5841a8fe71fcc407810ca3ef220c410c93b104120468f584188feb1fd440851f583d60f8c14f51f382420722432c93b10c925ee22284470bcd25e64bd8979004d47c62a7858ea3df0c248f6c25f07c60f120d4c193035147ae8eb8882a3d307ac15351e7836e06cc1f28148a3cb0c041ae51e38d0e11928f0c83723bf24cc42051dd81ba4002445c7f71115239e3f088e70c85216648a885890ab251c42a51db8232009a8ecc19d0395475e49d8938a3ab22048e9c947105547464a6883391c620ca4a2c9471289473e05182a4a39b10ac8e5c3a906d547261c691c787ba10aa8e2c3e30541470e32188f3238324cc47351bf928a251c44051bd8336031c8ddc3e7036d10861f683cd03260b9c20e80ad111206ac20fc7f5104d06d60cd81b4872b10841ca841ea373064c1e681a8a36f06542fe83ef038146d61bd83eb083d46ce36e83bf0bcd) (ReplayFast.packedGroup 6 0x1a6c9ba48fd87b24cca478c1db247923be3d491b291db11049fa48eb80aa4f1a471c34d2711238602c937691af11049ac48d580ce4da2469c43b26a5234603393aa919f074493441bd832a06f20e1c195038523162f991fe83c707440f141e983a207a20f3c1d103cd06ae0c981aa834b064c0d241a78326069a228c43908a122361bb91e4838306540e041bf832a06fa107c1d3041d081e0e9820688e310ec238420b83a6082a104c1d3041111ce21d8472812b223404a4829911a20a2409c88d102521de47188769177238c47048b191c6231243fc8e311612076471881c8fd721fc3f5480190fe2002426c8d710991f9e46b87e69143235c45048af922a22ba452c9151149203e48a880e90cf24c44334875927621d23efc93b0fbd045e49d811690f3251c43c486b928e21aa431c90f10c522e6487892a898724a426148b5925222d22aac9350aa90c1e49a8306900b24d4402400992660022392c9170e491b5647e86d48c8723c432148a991de190a453c8ed0c8521ee47586428b93234c2e44879919e172243bc8d50b9121d646885c88aab22e42aa486391761552261c8a70985213645484c2874b21ec1d2481590ee0e92401c87907491f7e43a83a4860f218c183425d909a097208bc815022d0256401809480131f7c00447e78fce00223f5c7eb00114e460309390a69301e49a4537980ce4de21b8c44306e1087e0ed821ea65b076499652ed8f4e4bb20f2c67103c94b3e22392cea5bf019c96f4fcb80723f2a3f1c4410fc5480e20092028fcb1e943f244fb888213ea935c44124d5487e03c921ea377066c8dd4123833e048a398c7a70e6109a60ee82688f971e943e547cf8f4a1f3a3e8c7a50fa106c60cd81b08367066c0d941b9833606e20ffc1d903fd1186220846088cf110423346dd8f521b7223dc44308f50c4e0ef83128ac3111c2b041c7833a071a0e6c19d039907160ce81c4a7ef0f6c3d644638882118a22fc44108bd169e30885a6a7771acc9dd528b88164a2a069c7a501a548ae03d922aa493110492453f589e6118a9b0c3b907660daa235c8a111ae23e436242a98d2a10ec9b0846a841b1a5c0e993df04190a8e15183ab05514fce2e785308c6b1c1c31a86bea7e3024407153ef803a03229f6c4a70886166c1b852598b96173c29648418d2a210492c9330a72f1a0c9cb51ef880e47ba413c827074a238c43d53eb862a0522425c87f109522661c881489083074c21d88411132083423883430b0a05e29f4c4c90a114b160e9926305664b129f3c4c50a114b1e0e982b3258d4d6e34a935aa7cb183493653e38d2a4c429f0d2e727bf4b0c36153dd8cd21a5498953db8bba16aa9ecc4c50a551bfe2f986fea7af199c35f53d591b622fe49d88bea7a7076c12753d1a3ee105a2bfc7290bce04842b045738afe15ca227c439089d4f3e0e9820ca73f074c34b939ea79b0b2c97f537583a64e4415e9374a79703d404352ff80ee076c1b392fea7931a54237535d83a64d72465c58b0b92232c49888d2a78f1a5c9bb53c58cd24f0e34886c0a783040404353bf8dae1bd298cc80126321b029ded3191001169e38c926c8b43169c2d044a580f212922b8c5710bcd149e29385e6a777110c03c85a908f54ee636888e98e0e190c484893511d14e2602c9388921b24ac487890ca76f0fc4939c5fb24e5240649a89008a6713142f3452f8a5e175c29953b58ce615943a0480992662022485c92912154ece13b866f09be499a9d8c85d05e1244e383884b10fe244a258c67d09612486425874110fe24829d7c6070c6112c62be84b090e7251c43983a4a6ef074c9bb53ad8cf24e02236c43b08d94eae1a59378a753010404653a78d9e02329b9c06726e64de29c4c6a125ce1c7c3b0938910954e963b9836ea747019c9739373a6e6212a232c44108c94e86071880d1139217642e8840a73f0d2c10653978882012c9cb4895914222543b0539d898a14c2973c1d325cd499e36886ee8393072498344a58d52110c2529266a737156c2f353998ca61954013536988760d5c9a9937926d222829cbc4ff08c54e5627e84eb0bcd16862d085e6a4cb110c35384a524c94e4e34d8706a7231a6c237538f80b611ba9c6c7650cc14e2e45088950eb94e2643f892ea70f24d44748642912b235c49647e98fd222529c2c7611232248e4998922a707074c02c92e78d424b9a9c0c6d70df14dfe21c8031089d12c622084b0a6fb1a8c96052cb904220b2448c26707891d8e96588908ebf1d8c31d875ea6f7074c3508357041912c602784b0a6f3074c351820c896312c423253778562082a9bac8a126d2082a9b9c87f11464b7a9b8c04725214dbe208936d8c2a49ea47dc8fb10950a4e2be8144850f0a4c14383c4a6d7489c44d535ba6b6212a9b4c8d710914d9e3f0888ea6cb0a5c27f80cca6c7199436145998b3216542f353618d864d7e95388f2a6bb0acc105535b90fe228c23752b18886127c95853598e4e1a1c33053578d0e15ec95951e38882478a9aac357268523ee43f88fb0d7d3fbe017802b1fdd4d4e34f858908e11ffe46b87fe86e31acc037847a86df0dbc1d88370a6a300fc981529783a24a5a9a1c1d326854d3e0bc800f01194d360e9834d041a4b0c362534b908a2036494880ca69319743289266a68f003c0058172a68b002c0ba53438d2e)) (q (ReplayFast.packedGroup 6 0x1214360540d899e11bc9b5844ca817484c226540780be4fe2a02c0690119500e01a827325494fee031834b279d4fe604880f720ed4fae03386970cd2120498945c9918217229d5c03d09024dcc0f353a1a28e23d29cfc309080e0db2964c2f125921b129c8c3e323f54e2620091c8a6e7491447a9330a60b155c9825367822620da9a5c91f119d4bb60a88008a4534a5c8a5c66b123d452692288f50d7d451e92281e6a28b184c93d4ff586963fd28a1c3e50be606d28a0c03d0cd61b0447a9227248a113495284cf04d64d4289ec66b0d8544e645088f9226f1a5ca0a512b807a113c0f3856327d53fb634b8fec8a1b0d7c895922a8a0f141c2e7850ca26b1a8c03382b3269944c616a912f8d6248ea896c02702ca03ca895c21101e205da894d41d20e115e6204836c8ae315e42b8408981123ff2856c4cf0de9429e30e887511b542860309391056a4e8283dc11924b941d618892ec8d7b23d435e45818bb6179429643718b02119a044c08906e208cc856446b8c9e1bd21b8d07500c20dc423e846aa0eb429c85440998db602641345015a0e2136c80a5073880a10c2835c4030861406e3378091006e09dc05c92290899406620191e6a02f136494e5015a8661502809c40b0789404641091b88d8f018c9cf408986e21b3c1b880890d8e11f480c912d2262500425391428d8f022436383709fdb506c9e346c788fa129c7f690110d8e405a7f6cfed101a1b1c897480d901a4f1a044c08921593fc630b87dc81130224120837108fa3fc4808901300c60d2c10686670cd2406c9ab90149fe302241b890a120d63fc412091350cd21a5c23e86c311e64a9c96f84a7226d3fc602e847d1fe141ae120847d093e41ac3639136a0d701747f8c80d273d02260448ffc9d0323cc089d2a725bd02261b8847d011241d483584a720e64b7c95388f308fa1b12044c24106e20224045847d0226429c9b38ff11d0239fc8a1912d2272018496f890f20f64dcc451914906860d34425817902ee452c105801d023e0484356934a9fe33fc4895912900c24f727f8d07b1fe244dc89a92df254e23cca0a4ff180be3fc40bc8343227a4f3a7f8c05f003a067c08f8121227a4f3c10592e706863fc40bb513f8c2a47627f8c2bd1fe24b7c95388f30d86199c334913f0f0a45027f8c2ab1cfa451c8a286ad1fe144f642491df114223cc96f941522794d9e2598370a6970aac7f8d2590c264cdc2f380cd0db20a1c208871a9fdb4fe489546c7a5be4a9c3634feba44e3fa647a86c4901b477c363411386e2022423e90ab214e3fc42598fe9022644ac9b391288227074c4068113087244f27f4cfed1fd23fac96f8669254e23cc99841138122017c83d880d227a00dc0894ff1a28644b44068ff0a6871b5c46b50b191f21b12406c05f012203e496f9373113a0d0c406817703760382853c4a706e13fd6334820c822741c444791df00124f3c089834302f10dc61b882331fea0dc4036894727f541e633386c2a0e300dca02506f8ce6113a1b8c3711fea50b4a03437186e23ff280ec15b08e13fe62be846486e30dc47fa940306e23fd4a0f8241287924a6334892a86e3507c7fa806f28260dc4858824112513fd6855906f1fea40440368947046650427fad41f20de3fe4855901d285a50842588ff5048e0604809501da8224064a0683710d2e4d5c80e901b06ae199c47d9342a0df41bc119906f00da4eac855506fa0f2091c85290ab283e41bc83c9053214e12c483845d78bae18c283dc6970d46450a83cd0ab20de4e2283bc2b1269541be855941f20de1e7c85b506f80de24ec125806f127650d403783711276504c23d868f20de1914959857d281641c60c09026a0df41bc838907520d641dc83d935700be0af4107907923be199ca07543da152414c852923d214150ee1f081b4a873100c0e254098812071291ec34b26e542c691e90a4969b2cd40b08b4ca0db0c2c0914929a0da017485690a1216224a4851506da0ea41ac83b940920d950de59d816116b506ce2f981b2a14f42a423f90a6a86b429c24590aca0e341d42459070a6cf1a54030803726ce5012a19c8b511251b1e47986c58d8e18cc36254318c12071aa17c58123c550b6037893aa85718540e6542989920282a13ce7b1cfa179aa12c613038d41ee1a5834d20f5508e03591fea843405c23f9014a83f01ac951800f23fd50769089414a8374b0ca0a5419a82a19a401d88f5244e113a9e3c05f278d505e34b820aa82b19a436054138d5e11eaa08d019090a405aa07c8f30d7d503680c848b2029502e12090a4a813017c4945407848a08cca01540589b64a72a01cffd21524284851940180c24d3a9a6d34d25bd4ffe3418462a7fb33a41bc8cc0a7f73ff485690a927f30184235c69508d548f685690a1247a42d29fac6cd0f1e1e5c39886608bab17542ee852ca7c3101c1b553ab928e4e26856848521514dd63ed8432a6d318248ec53598bda06ca9a9c5eb0c614d2e071934b04154d3e96f86a305624d36451884b041511ae235846ea667199435f52c78c0a4cda934c6130822476291ec05f126547fe0ba81790812479e30991d8a3cb1e4c21951b392161c1a4a3c6b708f524ee354847a8aff25ec2bf493580e24d3a499c697269924c60cd91e692571a5c96349298d2e4b1248bc6970d89245634b93e0921f) (q (ReplayFast.packedGroup 6 0x364c11f8d40aaaf09dcaad9546aaa70ed41d683bf054a26743f082d9133617940cf85d30342555c13b95532a8e009c220850b2ab7283c26f95599d2e0ac46db55579b0635dc6c082b104ea551aaa9c3ad077e0a944cd827714251f864cd83ad077e0a944ce85e50ba6147c28485290a3e067c0d0955304ee283c6e384dd0882495474f8f15004e42ac35180670c9a0794231883708fa1f82aa9c51f033e0684aa98d8104ea283c6e384412aab284c01355538a3e067c0d081d924aa009c6e38a9eaaa34b440434f3387de106a507c19f0342283c50880269b8f371c26e84d91b15371e6c884df1df9266e1d683bf054a067c0d08f33004e36540ec8e8304e6066c4cd8dc7141e02bc4af4dc79b2a076474182730bca174c284851f12be03dc6e354718bca174caa7947108c5553e24f849d04993cce1d683bf054a26747538d950bca174c22084430a163c1478e80370d46019caa78e8304e619dc50892a509b620dc79991df26ee147c6e3554f9d4e110c78e86a308823c1401b954f1e7a08fc6b4810109064b02aa7cea708863c7403386a308823c14240954f114211baaa7c0670d4606840ce8849278e082c6e3954b855603ca4cec5e5033e174c0d081db004e1104221850b2a9636547828f1d006e26747418225044e35a479e8101091e553634a92c0933b066c1398a11133a02bc4b1554baa9209d450b554988861104aa48277142d55260cf819b1b1636346c0866f044608941138d871a82364c018848f0d2a1b0447a9227089e158c0c281451af1551e0cf81a113fe27ec013554584ea3602aa1c1a1033e49546c5869103b6550401384431b1a1204112938f1a815506021804d1a8235e40c282231b0d54fe28c8d8caa7b02d40d5553ba3f21ebaa9cc86f11091b663d486d90bcd54de0b3816d004d544e19a9512aa3b099416f46eb8882111428146e58dd61b94a8e55358812183c0b7927a9a2717e42fd8d12aa67548ca98d2230c3954bea9192230c3d54b6310810d2a57204c4725529818606e2a93c1c3050748cc30e427f85060e6413f5525928a474c1fe94f503861c0406a8534a7b7182c9ed8534aa470f5c05681aa981717ec2fe8c0a9f7f46447df84832339548623f848d1f49547e10a836ea56f1cfc3d892b70ad554768e186c0aa37165c29655198b26179a2b5c54f0ad5545e3b7840b2a2b18443e755138d1207faa88c60b08f214d2a87c40f05c31db430687ce85bb0b841d982dcaa1b1db42d3550b8e321f72a55d4ab25095426108836eaa0f0844a82d36105b5540e8df87b8a9230954a48550190aa0afaa7fc25705d223f2a7ec55f024553e620094f8a9f71f6c21754f985f210aaa7bd3bb128e0daaa6ad4d5127953d61fe86030f7552ce09294b2a9e70ffc21552f9a5f21ee2a78c11d29df1cac2b054ed8e5a046aa75c3dd085d4ebe3ec93aea47f035491f54e98802539e1c7842e8fcb18443f254e58ede1f3a436c7df10da0d62a71c83310b553861f094a4a9bf1f5c0bd54dd87c210ba218c2f90861536e37687b0a9b301fc12754d7898a140aa6ac8c10ad5534e10d9322a9a31f9c45454cf87e21ee2a66c3d50e7e1eb2466c8cd0b1d532e1c3842aa99307ac19b54c786120ceaa62c68308c921de43b8940a9871d340a7836ea98308541b454bfa3d61eba906c3d5241a1eb2a5ec86f105d52ee2f681b4a9730f6ca5bc6df0f5d52d60f58338a9330f7c17b9498a9671ccc19d54b185f610caa57c125067952b60398026a91b1924a4654ab928252a645d8618a94f10143eb8430a94b0ffc1c4842ea9470ff43dc91d10385528609881a8a41b4834194549f87720a82a4ec4050fb210c2a4dc1410369526620084308adf15bc2f354978bda50eaa4ac7590f71524610082da830f52440c348cd919a2532a49c93f115e138aa48c8211031523e02793fea91b195c37a51c787fe0e048e3548b829e1d341b6548984220b62947c5ed243541f62f681b69f3b02c406e82e903864a3c40788309eef41f47ce806700ca3dda7ced07d1f3a018c7bd507d80ae016402d907ca90f19dca01542d895250b28edc07123b5521608c9254a907500c08088388237046c189548183fe031c0a3547f80e644c2a3ec66b005e1fec3fc924523be233c0f3941707a2095c401547b805e040441c946690071a5c02c9417279e0c041f982c510b2200aa3cc697227951de30387cea0df159483754758d1612ac47654738d2e1b0aa38c5170a1151be21283c4a8a31a2ca28512b8cee44aaa36c60f23b1232e2fc854f119551ae464858aa8d3012c2304ff989363fe2a33c66b28055196345805108cd518e8588086a8c31a54244802f28bf19aca26545d80564b02a2dc6db04d142c63ff90b0a8b3179ca2bc11d0ac14f0e33593c2a8ab19ac348891f28054c6698c93cb805601549e554538b3a126c4a3545180a21192a27c02b0d22040ca26d319010d165e2cb85910bcd512e24c88eca89315f43f154478d224c4aa22c677089a4a94267826b2605510e33e84ad11d950be027942e91db012c47645278cea500a291c5230a4d4d7634e935ca87f1a74470470b864250fa384c7090c721c2aa20c6770899506e34e802b01ea506aa1fc67503cd50f634d802b02064b02a1ac4c70db950ce184836ca8431a74105541d8d3a016407e941b857a021c968820aa823) (ReplayFast.packedGroup 6 0xc945bc8c370152049c00440058bca174c2848671280620ec403883703a2040413b8029075a0efc15280050fc300a40cd8b0b15b2258426e8dc70152013c00481271be900160028055017213743f04a03846219c4a01883d0ffe001c25680290a2e280ca4193cb00b6147c6dd4a03875a1e5c13b83bf054a280c2418a291e1a013c70187a1030a3bc2514c7a1075a07841dd83391ad21e6c77b4a038f363caa3f0cdbf0a523c52118c277095a0eb41df82a5033e068411887e124aa01340f8823d0f2e24162e985e50a16066c2f08583120a30dc5be8c570e7e04dc701490589be3b747868ded064630f23f0c07f04921e747474763889a1d8c04342318462001c2568227120a04043f087fd0a3e14a445a90ab1cf613742438540920b08c42568dab0122040413b80290fc21fec40280b909be280a118c227046239d2480c4df203519ee2b283251871001e1df867b055612b401483ad054a001c48089051a9209d433892a5106e20ec4838903145235b40228f0894533524338827505560efc1da86d10e0e1bbc34d8a29008a371c41a8ef894530efc1da8d411abe041441a8d62920b0eb41df82a5055624041da82df0bca174c224850b120a28a43688ea71a8204149d98d6311fe20d448393931abd3a9e0218e32945335b40218e86920b19bc014819b04ea4a9441b883b107a241c48192471452365c6b684df00822df44828450945319bc22486d10e0e4ecc377869b2a7e371a480c029145224046a080450086362c4d88d810cde0bc49528d95a48a217a480c27705e2217c4809245276607946a4cd4900a201146a94d499ab6010c73c4a298bca174c6cb8d6d04ee01142858f0909be2c2a003c3bf076a19ec16d82ab095a00a400389b1145219c495288371076241c43082f1077e0ed41558107020236446cb88350da21c1c34d8d8c800f0efc1da867b05b60b7c15584ad033e068492a8007020e04046c88d971b2a20d43688d8d0d36016c383846f11422442003c04d0342067c92a82ab005206740038d491d4e365413b82f110be24049d98ded02fe0614766ce191dba0d7c9a34d959b16120c6ca4ea78342067c92a80870ff61fe43fe9227254e218417882771b1635e48378d9b2a861e5c6c94d498556365c7848277044e3d0424792c8800f06840cf92551a92015c02d81a1033e49540ce8ea7000e05d40b98ecd06be37c40c28ee09d9b015c2ce80078da235ec70c827709be001a753cdff030a088c7764d4980b600146ca8d491e123c842468e838a323cd26cacd8b1b1a123428c8d909a9309dc178885f120220149d980b91df214646e34a2993623604743810105e2217c48093b3140739e40278de11337067c0ce818502fe39d4706835f02e51f8608080290bca176c2e985e10fc2021c02d8057284e129470647e1830a060c6f08e0d009e129473c84831cf519ee4cd8d4f0cf60eb41df82a50fc226c40808b1091df17f4a93467b93360eb41df82a5095a1f8472e89b10ba6176c2f285e111de00a46c08d410ce24a9441b91df0cf6360c355c05926b919ee3688d810ce200a4952924511ea20dc0e8801100260eb41dd8a291b261aac118923b1b0e280c6c584391a92239c38e86610cf6366c19c8d69864230f26a4c6990d36367c9328d8c9407361c6c081d10022004c1d683bb009e19f46bc83370cc20c7c38e8a03184e239c34c87051b3e1ddc61f4a298d221b0424784891b16363402794531af205fc6bd499b933635f24e1c1a1033a03ca4cdc5d30bca12b4022850b075a0efc15287e11cba26c40d0819d1336079441d890310c24ecc4d080f31b6d268615a80f705e1266e02281a1033a39e426f8c2d056a03cc6d54905826637fa3f0ce5d0ba617940d0819f24aa142c25683ad077e0a9402680430342067c92a802903e21f8413b89051ab637b4080899b1d2e0acc34e805905e22174105499b8342067c92a8223030a3b72489c3b5077611f424484911df23bf491589470d6e487c2cd836c920b09dc0cd84df0cde4ecc6168b7d186e24141599247089a114409b8de51a92089c2478df88fc31b440218d410fc255046c147e185661a7402c8913041512b61d683bf054a067c1da81a10fc212b40ec81e124aa266c01389c3134209dcaa48d971b060b6c1598a349343110c2e985e50a160efc0cd83b51b2a3d347828f1d1ad20b6c75382b3145202d44d04d698d3600dc11282271ad23cf408084831423016c507c087277a50524e1c3ad077e0a944e144ad875a0efc15284ad1362270e0cf81a1142e55524d8c9b12a8a36524d8c27304ee3a0a4cec99d056a0ac4755499d8bca176c2e985e11b5a0acc92644ad8fc20eb41df82a50bca067c1da85d3034206747668d851d9e39cc256827b0a16110401381db05b63a44aa382bd01e636c23f0c3ad077e0a942f2819f0ba606843f08ecd1b0a266c739827b095a14242858441004e076c3268e9128e2079476088370d46019c8ef820b033a270c28f8db101ba257a256ce7304f6067c0d08a0f09ba137c7628ebd0882009c0ed864d08c612bc256824c9337361476683ad077e0a942f2819f0336174c0d081d924aa009c2858ebd09be28444d880ad12fd1f861d683bf054a17940cf83b50ba606844ce899b0fc20b64aa981d924aa009c28584432aae360c6bb8d8b1b1a017c9a784810906)))) (q (q (ReplayFast.packedGroup 6 0x122405b8d8b1b1a13c4a478d78816f052c72e8519016e39e40968db6816f14641d683bb0d06280c278804f08be15ec19f80b71bc23684096c27328ce36544d040b7877e0ed428c82df033602dc1398dab056a2e3405a813118d102de080802b09a2201492294671b56024402a82b5016e27e44fe8c27025a13a2268c10110be05fc4d082f11b46514c4ce414b8bca176c2e985e1284e052c7904191825e38ec6a08d6d1aa6052e348866b2292519a097c0a91c760efc0cf83b5034249540978d411ada356c2408d5f0a32351416f80f7056a2c82097c1a1033e495471d83bf076a123c2448d8b1e123be408086910a320b7c6db809100aa41dc74b8223122502a671d8d4f0322232c054802b020204bc268954d029513460978d4f1c76064446580a90342067c92a81d90886009c0268101077e0ed428c883509a21fe43ff91df11f212847158dcb11d63aac35b921f145138ae9e28c8f056a36da514cdff02fe38aa4a8c05500ae487c6d144d180564f2c04380571c06368a0a5c101005606840cf9255033a3c8477c93c50cd223d447c92270ffe113c043856300b2015c7768e9b1c3a37c40b98185145104be6a78e3b0322232c0548101005606840cf9255000a1a140ec819b0dae134478284390cd2147c28b8dbb012201549e587fb244e2014227844d0ac6133c37c826b03da07ac05b8027029637c4097813712a213a2268cd4f1c76064446580a902024992054c1a1033e495471d8d8b09a202a46cb44d18342067c92a8d8b0d224f1426888f31b1a4a9c9c740a98062145c6c680a92a9938363418ef6815302a479c48cb832238ec6a78005119600ac0808e0d09a24052706c69500b63d5c04387ff11f21b04a0a86630cce39e47448a11895613c4507c57b08bd232e6c0866b09a2363434a805b2625134628b8f3c832338ec6a78191259228446c88a0f263211a46c0866b005e406c3fd87fd0ffe489c45a88f90d821a443498d971de2166ca09849b1b16150c2a0844f09a2232c5ad4a119c76353c9908a110bca174c0d0819f2642495428280050d0a4efc71d8d4f25923834990534f9c063862990ce3b1a9e4b249329015264238ca898c2d51cdd405635d85e50bb6174c2f0942728f6515402c805500ae3c8474d8dbb1c3a44c465ec35f04a52a0e77c8f571cf1284601592c90d7617940cf85d30342495428284bb1422553477c4a1180562a0c78a869514212a0e0ec819f0336068426d912915062eac34a802703e2013465e81311be138369908443033e06840ec9255004e013480a8f091bda498c47a922702fe380c70650158886405447a9227269e41c40bf8e031c4140569e290151e694d3e0cf81a103b24954013804d1bea41c46f64e0d833e06847068e2124aa41c470c5321a8f6515402a80571c0638ac2948da2a037021c02b901aa633283c221819f03420764013804d1af335e40bf901b9c0635ea507c19f0342363480d869500b649546c58031141d4b2608381011b214996015954ca03736046c68f5780b651827a6c08700b6392a79ec519094238ec1df83ad076a0eec16f8f391636267435b923b128e487c2cd836d04460e1c14f8b3f05ce2c2279cc0fb020235da795c5e50bb614aa793c06712553c7604880f721413c1628b8ef89def13c49c04ef19b3e3a34a3d945500b601547ab8f270a52374a776c19f033601340a24edd8dae4b4a753c1d903b6092a747c08b004d39d634189b09c07067c0ce859d02e9371e334866b1d7a01447394d698ffe23e46a4c6930d85315e0cf81a10cba4c82501c683095626c62788462920b122c894466f833e06849cc44ad8c9e1bf2002c0051c75049e08284db161500160028e58800f024407b80b8800b0eb41df82a5095a001c0028d4f024e011472285d30bca01142858041008609dc26f866f120a37d40828b0a920b137c2e985e50a160eb41dd84b70a2e314c6f884811bf21e5c19f87a1120919be33d84b70a2e314c33787e19c961204729467b96160414727466f808a010c020879703362df41d685d30776178419f8583186e04dc62b41278052350402280430082362c4d88d81024e364c3cb8d791b02362c1d685d3077617846cd833f0b0619ea093c66f119e20f4922924711ea405c6c885171b1a12049984005800a35f2054c1070a3e3642002c007095a00a41d683bf054a040400280a90fc2049c480851f1b85240602d866509121a54a26412780b610ec08082770052024450189011e0201440278e7f1bf207440f28837107600244038127016d240608084831201280e33284890d2a4c623f0c0290a2e040413b8f190fc2210c42f82f10556280c0278df10a3e36ec9e38e9b02fe0614358923b1c3a28a61af8ee0940717942e9850b1df2137c62d47e18cca17940cf85db0ba617840d09227248a0794a1392551df2137c247844c815300140808277000e12b41d683bf054a17942e985090152280c26e8dc71e5e3c5402890ab03a2519c41b85291b7e01543f04a038bca174c284810104ee0eb41df82a5161508c624885291e3102a62f285d30a1200140808277095a0eb41df82a51616016c08084dd1b8e3cbc02894612155001613b8007095a00a41d683bf054a17940cd85d3077608c40f081d10ce2500c41b879714061424002843b00b6520c24184871dfa3ce4027833f1bea) (q (ReplayFast.packedGroup 6 0xa4e0cf819b052519bea3384d79b2a0bc2093c487287902a615993b126b9022e3339314806f135c43c4007800a38ec6be80f70202369c0348d4e800b001471d80a9024e26c4003847d0972128c01b808b044a35f47228e531c9638dc07b86691e4e369c28f8e5c811700dc0548127000e12e423e8e3b1afa35e407b851f1b4d00de0548007011638ec1df819f075a068401b802703b20a7c6b1895e806f049c0548007094600144d884b908fa38ec1df83ad033625646be8e451ca6392c3348037053e362c05a8962806f0eb41da8225047638dc2158e3f00ce25dc1bd820c800f0014054812713620eb41df8007053e07b433781ef03b2315c33d86f10cc2110c11f897f151d001e00280a9024e26c471d819f076a068400381d90d0a010c11f81ff004e110c01b91c912fe29bc1768a0c806f110c4d8819f034225fc4bc4007800a02a409389b11c8a38ec0548127000a26c433d8d7d1dca133c1df83b5006e38cc13994871076201c00387e09dcb133c6c5ce331c8a270e01e86772296521a3f0cda71386147c28c82db04661f826bcce531afa38cca2a8e5c8cf700141d683bf015219ec0218d788cf7067c0d0867b1447192c32680268cf7001405483bf033e0eb40d08d8b004e196433d823f1dd919ee0d0819f1b16009c32c80050df235f40d0819f1b16009c22180050152049c4d88e3b0bca0efc1d685db076a09ac14f82251dca288c77c8e970d2a019c33d89b11d2e147c9fc8db69dcb110c7518f190d46019c772851f27f2370a772c4430bca0efc2ed83b50cf5288e22183bf076a3b9416d89c3133a288c2408e9b1b763c849e3885d13413b96221851f151e120474d8dbb0d2e501a6c5c005077e0eb40ec865b1dd926c63418045095e26c24bfc7e11c8919ee16d89c30a69049e054897f024e19ec1198f2e8cf702a44bf81db1dee049c77e86691b2217942e985051c760efc0cf83ad034208bc112829f1e7242aca01924511ea19ec01384431e2a2c262408695282919ee8558ee5075a066c1dd80411bea0cdc33d831f16f202bc58141278bca174c054897f03b63bdc2828e3b077e067c1d6819b077606846be8105046608bc112829f2252110c013804101160cdc58481270916362c6f68ad902622c0a093cf011cfe09cc0935129a2523c0473f8f1909b600dc1398677254a11fc8a5d219089944a62f285db0ba6178480d914b20e244a444b86950fda519ca13514b9df239e434a914b28cd406e242848b1df14056221852a9e73364413990aa9b173ce46c54b49826a4ada4bfc3bf076a06840ce897f16920b6c0794d63a03635f25a4c97f1ac62d226c0c5e50bb6174c2f08d8d04e6509a5a4c5291c9525fe1d683bf12fe0a7c7278e3b000a36045a4899d1c56405483b9467107a491c98b90712ab141de6e182b11d45405673782b11b552d261df83ad12fe0a7c0028b491e57193432d86f69693393c71d8d81020a0ed41df82d9075a25fc14f80a9000a17942e98ef70a0a2d247958b0104e639e42458e7e9e5717942ed8f2a9def067c0d08441008a009a5a4ce4f1c76360408283bf1ac60eb44bf829f015217940cf819b0ba606842828ef71692009a795d3ad0a6136061df8d63075a25fc14f8e4f015238ec00285e5033e176c2e981a11b1a360c6bb84430a623cac01380450a0a362c6c093ad1fda364a795ce4f076a0efc16c8e3b1b0635dc07f82b112cd36062f285d30a0a362c9d6848b1b25358e6b18469075a0efc4bf829f1c9e02a471d80050bca174c6c08f2b202a49942829077090a4a6e23f8f00a0ef04140cd90771693022c584cb4915c602d45845077833e068483b5265833e06840229077804e04144c7501b84e638ca80ac0050dae0eb41df897f053e07426c0c4690bca176c6c18d81202a364c715852aa02b12147f7ce8128f13cf632d86fc9ac719641d683bf12fe0a7c002864b0bca174c2208d629e7309cc73c497f9c9e06840cf92550bca174c28280a91c7635f40d0819f03b2010c01392551c8a041426d897e9def110c7254ef1877e0ed40d0819d01e614a416d4eed853e1be2715c679241d35e614f86fa9adb48ac3b9836c9ac7141437c4d5f810e4b449ae4d5b833e066c026832f028502a60548d539a82394a507c4ab141d351601580311b1535063cd8e6a984f39142418e4a94532c845a289fd85ce2c424b0c69b2581244e02f907691974a6c05c485f870a0cea268d1e10415074633c86f6825f00bc0158d80816f0134a8940a9800a0efc0cf83ad034202a405b812f03a2495414f8e0c83a3145c0e8848f09123c120e8cd5f0902356a097c005016e1b5c0548e3b077e067c1d681a103221a0c92a829f025e35046a98d6304e600d4a3384851076357c40385291a8a001c26786fc825f0eb41df81a1033e02a40c89255053e02dc23e8e3b033a124424492c91b223fbc8558f1503a209cca338529282620dc6df859d12c22bb4048805525da388205bc0a9033e068405b812f24aa06460c8848f09223bf20c8cd630916356a097c0b7015238ec0d0819d025e35046b68d531ac609cca338105107621844d082f12a963512097c19f0342123c248848925923bf46c88f3521563c54220827328ce20ec43082f105663a7c0ed9453004e3884027812d82fe37d205bc0a908fa38ec00283bf075a04bc14f8191091e) (ReplayFast.packedGroup 6 0x1a0c27f846701a215ec135829d119e509c744805b0d2a199c04393bd28211fb672c800b0096012444e87ed099e202491387e11df2038c73c88d5820e3d5a44ec049001609ac4049245119e38ca404c80911364f2472548098342067402d805900aa3a6c6dd82d501e51fb60cd80ce825f04bc760446f899e13e427f8ec5253a3af2118ce5904d60a744678e728297066c0d0814a825f016c72c819b0342052c72c819b034204bc0658ef70192133c27f8ec504d60a7475e929d1ce6225c10cc7ed119d04be34a819b009239cc10c804b1d7a371c34a940c8007002472c8003025e3b04767805b046217942ed8ef70a5508c66e394468433033c1358230825f39640cd8107025e016c34a82191e6a13e477b80cf005201241358e870463233c954846e84331a5472c819b0432038c97780cf0052012c024826b1cf219ac9a542198d2a016c98893c4825f39640cd8f211e2a13e477b8c57019e00a40248ef904d639ec9e2924b119d000e004819f0336067409781db0432000caa68f210d2208c49e2866911ea23e491387ff089e021c2b1805300ae38740b9835f1dc206149b88df0846339640cf81a11df2110402580270462014ca2f4787853a42aa071c4f909fe3bf2001c1db1cb2067c0d080010052000c018802f005a1dd411890a1093201cc0138441150637b414e951301c63c32118c5e50336176c2e985e10342509c1188ef88eeb066c0d08f0904623a1a24cc19b034236dc1188daa8433002472c819b034212640a5c0290ee904be0048e5903360684097869702963b0410c92c10eeb00c40178ebd1ce608c627f829d01a1052e0a5812e843300a4960414b9cba1a5c02c92c4825f002403f8e591d363aac02d8f571cde1a1414e804904a207fc1988eaf01c7199ca2340099cb20014003800b00a600240718073025e052c10c8d831d363aac015943d010e3a7c3ff88f91406356a10cc00501c601cc0978e590012052c11880710eea00ac6c28d8d1af608646cb8f270306199c6c387871b351dd634b800500a6001c04387f923be505c3ba82b325823b023bac697000e4b047904231800a014c0038ec91b263a8c7a0802b1abd052e002800b029608c44948f1884631224470412f81c6147c00280e300e600240038231025e3c646c98ea300564df2097c00901c608c472c86d7000a014c003812f0d2a4b042378d45005622743418d91116a42b42a0412f801200140298007025d08c61188f2f09123c5210ccd931af6360c6cf848911a904be78c8d8d1e2a00ac248946281c7002400280530036001c72c812f0d0a086478c8ec11b76363404888e127961fe48ef8809278e3a6c03b8e1d01c2038c15582b51e421b5c35892d3042a1b5c02985e50bb6178429687750dea16ac2a28b4c91c3124478a847d091e44a477c4219800a014c003821909121a54a2e8695091235dc9718e128fc319a42264219800a014c00580071cb23b246c98dc3005624a404387f923be086471280771d461a8c47042199cb23b246e18d93000a002c4948f1d1e821b5c00380530056021c3fc8809254e024409786850012006c03f814f11a601f47a386b125a6086415587758dae17942ed871b0dea14b42a287770eea2d3407042199cb2002c49480530056021c3fc880927e104be004800500a6001c72c812f0296021c3fd924504323c647608d81119e39ea10cc007025e3964004814b2a9a001403f824d043201dc0038053025e3964004814b010e1fe495387fb248a00647648e7f1b26370c712948729063c744698f010cea3d047a393431e89052e96b800500161f840a58489125324a42438f2e82973c646c68491091e3c5477c8e0d029524a6244848314063c0224cc7e11d823b24767869125810026002807f00f60024126412d893239d2004c00500ea01ec03c805300fe396412880090a2e235c0968ecf1d7a3a446d88ec91b0a123ca0d412d825a373c6e58dc31b5a24a46db4dcf9c261fe43ff91df11f2356c475943f1e81356e7518eab278a3a5a46bc499225104b672c847d2252373c2478e191ab605fc6f6400980fe001403d825100f2002c00388d7001211f403f8e591b9e12440c88e21298a15f40964dcf9c4a356c0bf8df8801301d403c807b00a6373c6c98e251b863a8c83b80089b9f01d42f285db0a62006472c86d70d0a006c357866100ea01e403d80531da236b46d18d770d2e00ac04387f90ffe477c47c93550d82374c33387271b9d3b4603d8e130ff2477c9e38e369c274f2c6be48d7800a01d403d8079003239647488db11d9236147098ec50d2e00ac248941d27963b3c3fd87f90ffe1b5c357922723be23e483893551d7a3b5446b90791da1452e91087aea25313c49244293809e0a4a3f4c7e927693bb67768f2e9e730b2429a4ef789f24bba776d29b1e313b960a2833e9447067c0d08a229b2b067c0d086590cb6009a6c5c0690b0135e62f285db253e00126b1c64f0ded002601593cb012200243fc4a0f8d0e283a62bc04b09e64bba537c3bf075a066c0d080cb019e01241504a0d890611ba4bcc19f0342076c03d8026907319dc01e88392549134626892a481bf0164043400983a620248ef820b040e037c31e815d001125de248869728bd258e30181c28463121c118495987b61eba403d1d508351f8676484891d8119ee248866b289d))) (q (ReplayFast.packedGroup 6 0x28463b5938c933b323c67f82eb169d266e208942a92f30e8c1f5841712ef0d1415f495180920a740ff4929898a179c2778530921f1a0476e48eb80b2505a470d227248a44aa1b8c04f06e1227601e8677089d225e2f784c526092036035925681a3067c0d080d0901335f407a8da68ff70c940f347758d0628422f2c067288d178633593308b0308d419d44f1a7be082a237c545266d08661a5820c832313c437a414b8cee0642001c0030eea1e1c03784a70119000e0018d4f1aa6052c72c8787043211bc00293971c7612640028e590bc2160224cd01b1e2a120477e446f9b1608663c3814b1a8239641df83b513623bdc24c800500da01a416c846f043238ea237c0691b4d0866036897f1c6e0ac458d414b9a8217942ed847d0eea12cc25b878704323b2478c814b1d4614b42f285db08de14aa0a5c7fb0342067403394011b86052c07947fb80da01a475194011b851e1e005803f000908663c382188bc3066c0d085e08f0f39640cd81a11af2178614e80c8843335e423e85e50bb6086495d85818336068406584cf019209ac2f2819f0bb6174c2f0819d0b02009c3fd86690322509c8558695282223cc4c98787260e044c898852a8ff717942ed819d1df239e434a866b0d82264c47987fb02264c1c74b82d50a5516060ce81db0b024c1c15588090cd6064477c812f1d2d20262f285db0ba61784a138e6f025f019c0974191807a064210cce731d7a00f410c480180ce243a3fdcefd01fe36da3c3d0ab01fe36aa3bac0031a9d1c9e01e86772549126677b800680073504001446f8342067416a807301e508c600d92e0843339640cd81a101960324267826b053a39cc33b8191889a4864952414b855604be351934c81c704d40998adc80131e84124400380fe3964004800308fa4e5c0718489091e064477c87fb0016011c6f6817f269d038e00180091cb211f49cb807f033606847808483091a3c64797844309f2038c4bc821881c7120c78c800b008e37e40bf8e031c4903460ec8049004d000e729800900fe39640cd81a10006110c0a58231005200c4017802d12f2038c09780d110021e1a118c14b00060024118846f1012110c234897900963c1477e446f8012000c118844308de25e4025804700921c9a237c0090006052c118846f1cb2067c0d0877524aa20048558f351d8a3a7c33584988eeb3a5c77880591d7a36dc07d8775010d2006341944a8eeb3af44ce877488df3964071800b25dd08c60a580030012396423782310016014c03a8ef71d8a200474f423188de052c00182311013145c74f80591012145c29488019b7e03ecaa888ea846311bc33484490296000c004807f04623b143fd804904991fee77b8e5884633bc44ce823100aa1dd43f6c0fb010d1dd63fc87ff23be23e4a0b8d5a846336b4118849980b224aa237c14b0006110c0048979008e11bc71d80fb093237d428c8da089331dd42218979009201ec33480fb0462126434888f5283249143f647758a52145c76280fb1b7d11be0048003088625e402480470cd2052c400846f1bea4f1428b8dfe88df000c0048669029611bc3fd9227248a1dd422748098a2e3b123bac07b088625e402486690fd911be2218979008e012433488010d6e021c02a846f0a5212669e2823088df01544a88dbe846317942ed85d30bc23a0c926414b800600240a584990096011c0248775046211bc29487270cd21b14400c00b11ea23e491392450ffe113c04380570fda380c6eb47ed8fda266a393c19d1cf237b43358f090d221b0447a9245252e05fc766446f809608c40248047088639643938e791bda36dc3358055010e1fec3ff924511f2079c36083250d261a447868f1108de3c22393c04b0462012402384431cb2066c400929d099e033c13588090ff61ffc92288f9119e4f14a0a8de10d2641bc3934809810e01546d34801833a225c913880111ea021ca0a805500ae1a4c6d18dd306ce4d1a3f6c13503cd1c9e7438e8d1d1211be36b87270d024b4a118ce590336041c07e8ebd1b6214a47678691282a23d4913924508de08c406747758932002c0018775020e03f47788db08eeb1264005814b00061dd4043805900ae380c7074775801212640248047009600440a580030ffe23e43ba87ed00b225da3f6c7ff11f21fec91384431cb23a5c6ad8de50dae1abc83794151d5e1a4c3408eb30e4e19823bace79226e39ba24cc14b0006110c0048e59033e06844bc8775099e13fc3f68809101a021c3fd87f9244e477c237929d1cf23a5c0ec88eb004e01d424c480d833e06840298059004e076473748098006110c4bc807f03c209323f6ce590336068408380c90462486423747758006110c4bc800900fe39640cd81a10433034414e824c8297000c221800900fe39640cd81a1000200a4018802f005a052c4bc8107025e13fc068826b053a39bc0548775101a14a424c412f9cf237b4342829d03fe0cbc128400380123964001812f043200a4018802f005a1fb427f8e448fdb066c0d080d1053a39e46f086830afa119a10cce59033606843f6880901963bdc064889d04d60a7444b82192155227626787e101c520263f6810710121fec7a64809820e39642f2819b0bb6174c2f081a1244e49144048e45253a133c068826b053a233caa694269013041c72c85e50336176c2e985e10342) (q (ReplayFast.packedGroup 6 0x70c8e9888124ea105a1a3cd3d19b649bc10983470f861f143df870108aa0bf44878f41079e480420e888110aa318c7788ca110b6095c162820101aa1b3c12884c50a8a129c296490f9e821c04184836b0402216e6318ca107da095c9438eab058111563e287bf0f4a115240ec5f31df11dae35881db121e198413183c5054e011c6ca445587c61c0465082eb07da4a1c440888310aa1dac1e78ca105d64a1c44191d71d9a16dc22a81250db91dae184836b1bae08045e282c1033609541e24347868e1b2c3a392a90eda1dbc3b58f4105fa49d48b1476b83f20cf4092845489ab1bcc7644455a4020f3c6508d3719ea49d40ad82eb103a105a1a3c3cf09aa11547a0870118c63084650819507de037412b82c510ae216c42c870d0e261f7c4198887202a06f46dd8e8f068e102c67a44d58d9e115426a87a30eda1dbc1a092e289ab11543a487330b6e0f3c69b8c211a6605640ca83ef0c0207042a7882d104222fc8eb88751ba6159c3d88bc509aa46f469544558822361c74784548dbb07ac19e44558d5a1c3480a4213a5ae34f466d926f042605ec2d387810f121dbc22a82130ed61d943b786dca60b0ee41d58338a603039401344559e820f3c7788cf508aa0fac20e888323ae1ebc36f81f30d194bb693d91f302f11b767a083cf1de2405467a8267098e0fac36e841d0dbe52fa971cd3719ea49d4970c15b20b14b5e38c8d3ca56f0c3439847e98fd2386240ec18b103a2222623c37b188d49d61bd8cf4a02b2b1c56586609de33d046958ee118c53a3e186874324e9084e38c821302f63bc437886f31d1d3bc695b825f1de205ec747c6110a8a169c80a87810ed63a3a766c7330f593a3e1f1840f0f4a4a7c50883bb03b20ce2109c719081e0f3c3d28ecd0dbe3a3c325864d0d0207e433c833d024a4b2410987af1282107c0d48bc484270f8c19c8309249a084a747c7191d9a05ec36f840f079e1e9437a86590cb64b242d387890ede493410987af1282107c6958b1b1789084e36f825f079e066c8f6830b0f5e250c445841d05ca482c16f81eb04a6084c8fa80971d1d4b26207923581e248d2962c76d27c93b3617a8ecca5770c2c01352b783f21b2c3a38ec8a5531d1c3d1529f87c647b48fe830d0cc14a6e1ec952324121eba3bdc5f303711dde3bd8776a527084c07582dca51b04e401347f58fea2222937c39119b5499626384c904d1491e0da9247036d49361f783eb17fd30c617582ed186148061f69200a48f011c0665231836e06d40239302a45f0bb47705219a5263f5486780f9200148061f58c7aa393040c7ea5131881e48ba895c30d078944a606e81c2a15b3b0419f50a1878a47f41318660a02b111480a5077900e4a22837d1d5082d406e02584669ff300740bc4fed81aa053c0e24f9d8c221f2a7a6c0c717893d1e17e90da9e8b114c2814f4185da318a79ac1f705453a5e1f182e505d632840f58e969e5f185420887d29e431d0448e88a69e3b0bac94347778eee19826f6c5f11bd93abe3768eae9e33098ca1a4f158a8a141a788c76f0b4d3c361f591f89e13222c20d4f058c02070a780c54525193bf62d3878d02f53be62a293e69def03740ab81bc9de31c3ca1a4eed85ea436a770c3cf250a23f44a1839f1116107276ec409078938361f28e0c9dab058430081c09da30f8c0a080c7037134e69d28d389d9f0c24108836a9d9b07ac12f91c49d931154346421d8cc21dc410e836a9d8b07cc3304ec187720a9a75ec3091cb93ace39a93868ee31da43b886609d5f02c41404eab90aa22022bcc3090af13a8e1f281b49d3f07ac1294e9b8c1614c274bc25f05413a461fc8f9c9d1b011ca4045e5890a1792744c69726c53a1e1e7953a9d071214a234e7f8cee4eaa73dc695282139e62458fec9ceb12049ee46ff801a1bfa42fc74910bd35263338d488ff719d43fd49fd85d627f224cc4991dd9283602d8a0c96930f545a44e738c06528a737c3d3294139761f194b49c4b012c9b2486380be4dda2aac43f10c5066621f8554822f065c08b409583320252183c1d7060d09760ea825c898710f4261484d887a2132710c3d72a7937863018de09b8f0fdc6e34dbf8c0a36fa6bbc6111aed357e2f58d5e9c3b00f4a204e0380f2380a70cc03b20dd384e035931e9c1f0f64a6d4e0d8be2526a6ffc04f1ff137e603c945291a701944694df588064da2462c19b118936c63098db092a31a144a843718d0e0dc24a3c07b128d37c6028932c9bdb06d40db80972461379609f81b890bf0c240a0885e9bc30ff43dc4dd787b620848eb81a929664fda6e9c1331b9f0f6c0d44dcb84224c8a6e3c5ff2929370e303840b0f9d36fe26285470a6136ee1e582ed082d36de30191d3128a07041a787b89b63103407881cc9b5b17ec30e4dab861636026d1c157236d36863b7836c9b3f17e430e4d9b82de50226cbc30907c6532221ac4350381364e3008159038136468e98881105e21bc1bd82eb2402105a6c6c61d24de1ee26c5c4072911361e30a84110f9d361693e861e9b070ee41d481eb0541360616d82df012e52b26bcc3e31af135ee1f1839103d635e6a4f94b49aef1c4c3b587ca9abf13142a385089ab71db43e54d5380e64c02541ca830a6135160278573298935062f981b698af1c343304b4d87b606aa58dc0af03552a0e98380750a55) (ReplayFast.packedGroup 6 0x5106a60882e8d03084c3408d14a62f51043d652b781da50927a6c73306711a061c7937307fe0ecc1d883e305f654040f591f51cba0a8434084330f264c5c129806d2476193c7a686f48ecf15743b38743256d540617d9373076207ac72e91e50495505e1fe8603282e53d2a6dd0c7069a43aa7dbc4811f6d44ee1fe913aa9930c241b454c1903606329b9c39126e552de30994b3a4f601c48ec54ad87c604f406081b0a1ab42e480082bd21a9528e07681c4a943172c2e78534a7cb131429a531783d60f8c1ed93e51cba0cdc3998125262d4f961ed83b927ca360a353c6a70fa5527e94a93070549526e23a94958c1614aa9b9c21326e60f8c2158d14a91f00fc0464ed18be23b42a45c00d01e552063eb842e9aef15842f34c578c2235dc62b87d0a8c318041fe8dc702c2505a0c3c3db030e06a2a29c32b07894ec6435881ea71b0f8c0fb813d066d4dce10982fb1a294a8603980771fed47b6184876f06d5474603581788f7b1d343de5187880a10ba89dc25f05b2482c06a87012276258a6bcc1f91af146060078178a25f01b48975153824a0cfa89dd1d129e936ae0b594c0842710541094c8d881e514a3b5c76f1b0d084e1c8821307e232341e7876b033636ac4a1888b08362b1c5658efd24e936ae17a81eb04be0f8ca30421387220c541098c8d04be1dac0cd83e303d60bd415091f5018e030495086790dea1ea432c865b0dae36ac8f6840f1a7932361c88c8c9f5711242b44c8d879e32343df83f1083a220c8eb938d191a1ecc3ee927503d61efc135831522764604a4591631f560914115918722a619ac34b914903c5460689d847d0d9e4ec41279187245619ac8c0937303c54ec623e9163048a08ac8c391530cd61a5c48f81e2991b0f8c18a821303d6520418483831cba0cdc09287bf079e3b3449e89431036222c78e841d194632341f480850ede4ec40c45481a4ea0e4490087bf079e105c442881b1106475c18a82132902522e0428d22a90307ac766833d024a063aa30d4b70541054e060829e8257053c8f8411782a604ac08b53dd8ee64eae0b7836ca733055c1ae5391829e49ea9a7c603251149b626e87aea3d3031c74bc5f327cd1dae3b582e50f7e3a5c5e2825f23ea1b7c1e793dc9dfb0c249c791ef0f4e5182776c3eb06f6106a3b5c76b1dfa0e0c7764efd8ed60fc43d9948311061f741c883cf21d64e64a404eed86120fc41e7841d1106475c9a5476b8ed63bb41ba839511063bf48f48bc69dfb1dac77e8eed8ed649b43ee8eeca4db1dac3d2840f269e0c248f793ab0bb61dbc93682cb06d54d3e3b581cb249a520c44191e929020bd486451e9879e4e423b5c3910ed51f3630a84110f991dae1f191e90f4a4d3c0f5948b06121dbc205938f1cba0cdc1b6836b0e921d0c08c8077028a05d4009860d0ed61f4aa45c7c32906220444191d3079e4e645c58b9f1dee2dc29a7c1eb033a0f8c3d28615082249ec8fe9489269e0c243b783c5271e397419b8f2f06d6098c3a487430d6219840098144a69f48049a79482a9130c2c08c8336a69f1854208927b029e4d3aa41c395083a0f34a40534f91064d3ca4083cd273152061bd8b9ea69f221440d934f024a062aa3dc30b067151e61e787aca8e31df43e9546390a220c22e3c5c70f710d6e1ad87b6a8c30c248f784070f520872a2fc399082d517630589469d830f8c7608336a8a71c54387929ea89f1d1c0f9833ca88f13142858ef928a151061cc82be9d933b2458d543f815a3f52a1ec1f1066d0b8e207861512f61984980871505c550d61e68b1aa857107444191d70f59509e0bd878b0b4d253e784894ea83b11d429744e58a76112c2724dab87620ee46d5541b9bc2505e8e881c0a8233784a4581c0a81b17342ee850aa81320841769407910610729fcc1df25754e061f89380a47f53d491f8962a75738f49d5539185ea4e429f8ce6b1cda47ba9f2d1f50dbe4f7605187af276748245a653b1829e0db29c8d1d710422d343d780a30dbe4e42964c71925914eae71d91eea733475c41081a927ee049439986dca3d3328c943888323ae20841f183cf178e375c5a687af0772028c36f91e8a7271ea413183c4a71f0f8c0fc874706714e36184934ba6961eb2894c60322514e0649b894326ef36dc7844351a4020f3c20e888123a6328467a8c2118c606540de825706a244fa9b8cc2101ba32823bdc0c70ef54d9676481a8a69f48043df83cf083a220c8eb83cf1d9a1b729a6c1f90e8e0cf29a5c7331cb94c963b78f2e8fe71fcc418435186a221ca076c0ed26494d0e0f586df0e6635e2778cef1082d4cb617f887286b70e8c15c835aa6470fe40e15321833e0c2c8f6531987b64c5e96b81a8a60303ac980530b827a54a2971c0dd07f23c1296bd20927ed4aa64288824a4df4c1c0059302a27f0fb494382572a0222027a2c139027a009a778d1d503793b268fb841c9d5717bc7a24e8fa3aa10726cac3e5261536468ea81c2921f1594a0c48f182c241623e1c3ed07de2f9222ad53724f50d1e36b82a08427084c69e83470f86115242dc17924f51f0e3c587c28f9b23c4039913e8f873cbc3df8ca118420fb494380dd1102474c0e186010b6e34da3dfc2eb194111563e6920101a60f3c6508c2119ea0bac06e84550e9a1db469b860102c236440e144558f9a034c61087cb0bee))))) (q (q (q (ReplayFast.packedGroup 6 0x55ac69e959718c60e4c96b882719421e2c8e6c21105f2100c8e64827aa46209442880ad07b20ba412b83fb04fa0c6c4134317872656ac18b8bc486330dac10082c0862f552c6319523104a2144056956b07b20e4c201959719420ba412b827d1a7a0fec4138319062e184c8ec8fd7205a011c993554b98c6084c66d81cb19ea2f14180954b1941209e1ec8193104e548a4a5c3f70eb2252c6e355ab85f210caad4c21b05b10d8e1b182d8ab4f474c4a28c31077248faad2c25f240e2524416923e858f04c40c342c3858e0e7c16155a387b6064c416883323ae1ebc9fb86df063a0a9412a83a4aa7320848eb81a906464fda446c88d2a72105a64bcc85192e328c9008417110225146e385b11939568619293f6ab3f0f4c09b81a891e323c4a91559d87d6106a903c3db1042475c903523f87fa48fa76ac3f51da9481e5a692070f5d566e18e80a30dbe21cc12a82a4ab33208c4338326a97b0584300835d297a0702aa5c25707b2552ca91442d88020bdc21655978426336aacac01f0022032aac9c049008e0cdaac8c0fd1f0d563e9a78d3cab1b301c0ab8ce2ab1704cc7b245818b020cfa8c0d1c723020332ac4c53508ea152aa7cc00b0289520619d804d0671471e00a800b0199258e010801301911eae30183fd03810d461fe896284270d440e582128b0717bc28585dd0b05084e109838306a2084c7888d3d04260d4420382110f5630825ffc2f9238d23c68fb8dba84270e4467a8bff04260d446108d1524ea169ca86834111e234da6dbd34725452ffe1a88213081e0f74a404213a9f2084c5ff8c0706f6311e3ee90ea842753e43ee90eb19ea084c6238f411b6e0dec68b4db787ea0f646db888129a23452ac3c41b23aa4d3aa7cc35107ba53e2ac2c6ed1a55560e2a2860f08ea03c499b55818c2a03c46d884c50e32169cab8c53127ca15149dd555784ca02f4a1454af8e6652ba7a0cf411a29554e09e81fd0679253e4a787baa9c707740ed82daa9b31a1437b545b99ea34f4a2d8c2091230c243a3874304391c5e3d488908e231c4438b8660a65b4cb4993545b928a516c38094f4a8b70fd40ca91d3128a258c1aa80d510e6095416f543d82d60594013435587ee180c6f08355038144ae3d3912aa65b011c024833c86a30e441a8409d813a516a985c5f307ca4c2a89fc55f0bcd31361f2813d2879311e6238c4c959f0f2c20e48fd8b2e21fe30593e486a3084c6509553159e1e9499683e503360d4430a841123fa52ccaab825711fa538c7668d2a86a321fc1098ca12aa62b3c63193711a2a44fcab88350a55320bc946c81b03153b3670683e5033617cc46286ff251921fe56787d710fd2b3e954887f0fba100c996861323b2039ca598ca107ca10ac172955704ae23f47668acd159e34b42f988c5251b4a347514ecd90fe328499692a90fba100c1f2842b05ca555c12b88fd1a5632841fd932d10fe4aa43ee840307ca10ac172955707b2184c8ec80e701aa52cc12b85f3243a231475180a302723b34565802703b2077c19c4ecd84261e4c05b8ecd126e24fc42a880f29b155f639981250ad5536615f8109040253629eec40927b9538e0cd897b0be62a5aa08c08d049d4aa643f82130fba318c650941107fe34f4a0882572aa20ba49548c20a82333d4aa88d3d07b2095c1748c21032a03748948e73105a20c43ef885906a60afa954c0dd29c530c630183fd23a62514a08487f842621fc61892a92afa0bf4864861124ea539620594e4aaff0cdc344833aaafb21fc68a557b8e9a16aaabcc40906d555de2668534aaeb0f9409e833d009206c2a9dc07902f136ae2048daa9dbb0c2476e52a9842621fcab38c3198624aa46424ec5aa7653426cac1411b2a0cf41868ec490ff4cb41f29187265a0f94a0d8c2104264cb41f28c63194210bca0d955107fe21fc06e825705d206541ec8cf502ae25dc801905900e24c1c91b81b084ff02c4376827eaae7092c129806d24753bde93283c490ff44a477b8cf689c721fc27152a985d60ba46264281a5520a02996d32d178955c6205820123d955be100836aaadb1a14907532da65a32842109556a9a30fc420e532da65a3452101c20504065342aadc07102e50d6e1f9894510d60d6c439532d99420f74aad8213265a0c2419c833b03c20494aa983db035220944288c63015a095c13e556b8fae1daa996cca107ba556caab8257015a0f5c10995530326548c40f882510a209f40f08cf506720fcc996556980964c9aab3c2fd2acb1f7486d5563a3d64fda9d5c3092755558620191d8aabf17bc281555d87e60fec67b555baaae1ccc96b8bc4aab3548c40f91d325c634daaabc21318c55556631955118422f14a91881f23a644a469e555385d2318aa71c7ab22520804a7152d7a5ae548a4bbc82d10621f7c42c8976aaa30fe41fd8c22a9c7538c15f554b87e6064c41355498c2a25ea353c6a50d4d551e8fb841aaa8b152c88644358a9e180421a554384be0bd41505541a60e002c978553f879a54f609981a8aa7747548945529826615aa0fbc3e303ee054aa89c013004a0512a0dc403085d4dce358871a8f57180c1fe830906d65324340c74d029e506a109c39126e61a042008213080e338c2068c07081e345c1d983b107c607ac17a8e5d05421ccc36f934f105a475c3d5550181760282a60c3db1635) (ReplayFast.packedGroup 6 0x1cb63968312a97b0fd4a5e559b8c264e42a75c38d29d5115630784548ef70f9c3bd512987be100417b95a49bcb17c41f380c11bc93be62f78ef899c7100c8a245c787f644a2218c4072b4d0e8e1d184310426338c21883a30426336c67a83c92b3a2204441894523ae171aacbc30f19ed563e0b78db08f6f1a7435087b6ab130a5c17e45c7a99a56dc2d88d3286b725142e3835a87472f94218841504260e8aac2c3cf0f5d55ce8e3948eaadf0ab41ac52af8d664abaaa8c1350ad552c6417886f25894e6612b83d10fbd41ae1f0906aa58b0c041bc93989a1f12dc9d447b187aa1ec2684c6450d0a55ca67bc38b1b95337630595891d350ca61bc8328974b16dc2a54431830e2e942188d148d03101c10883fd0c06372c340836a9847483c36b95be88630e4ca588430980f20b441887df10b20bfcab782be886330840c383e108623284aa88c6304ae0f641098cdb032a34f4894882d0fbe0c04a528cf4974b34541f08403062f0e4c21742c3ab0a318a0c3c317030e308c1618cdd0e322e947888213180e338e67a837719b5301e962924d079e106c44091d3184233d476a8d36974b3c4417a8213196e2e946038ce30e320fd4180840f258a482c68782011daa0584416882f2a7221bc1ac4cdd862e061c96482c2834b07b40d24c7b845e3e6a161c2c317891f0e1c5836a8587565c61182c319ee0f1c63d87c30f7e3216ad5841c98f732146038d091cdd0b0e10982c319b5215e85295a103510b0e67b83a70752308c0c382c3184657146118c7b1cdd0b0e93480d50ede0e2c797836b0e02080416187bf10ad0b0eae282c290af0b0c1be8cdc858732141618cdd2a72215a446c3771119563628f926899ef33dc5e24d3983de092a67bcd3919ee0c5c1098cdb19420bac1f683cd083a220c8eb88211102064c5a681a927ee566c3d74d09842632dcae68d09103e474c97185b11a1d529e00f801901e54e9e20586110eee1c343e951b58ede1f4a69ccc231a2933de67b8bc49a2f22e43ae4c7b9042220c63d91b51a2931ee63d928719c533de1098cdb18460b9410983a319bb39bc41088832b61328e1bc835c988f1f5ca524c23830e0c5c5e3c3df05f6529a413c6df05451dde30886610eee1c4c3e941a5818a0a7a0c3c317104e06946518bc70396308c68b821319ba311c67b837707de0f4c09881571cde061c40f882123a6220c0de80fb082d311e68b83ef05ea084c66e825f0422362c1c580d5188e54e441681c3037a18040a78d38a47f481c44141a5862e209c651923f05ea56341ba838b2aca2f1461083fd0426336c1e981a5274e106c8ea958eab1b0c5c4138ca3247e568a0d2c3d304260694080958cab0f0ff4ac3558dab1a0b1aadec31106d5568e10987dd21d6336c61095af29e70bd4108840722754fce2e593f2a9970bd410884072415253e1f8894ea907128c04647318f161e5439853a799562e7c67183f12b954bd69d38248a47f072c413520d803a003c0654ec9a3a6251491f4ec588020bd4a654cc98e7e04d49064ca3904e2efc18b4c978e021ed25f8c2f504be03c46c54bbf88020f7c17a92f496e30ffca6548279a7a32844138bbf0f86084c1758b71172a2fc41e68ec496e32efc17588270f860c5c1e48c971d8a2dc264bc7c304d60f2417584150fba559420e95d511052efe69e9597104e0c5c6508d15178a0bec1ef83d32aa2325c5a681a90146568c5df4c97903e474c5dfd12918412e2e1c583df05f653ca58dc3cd1d91209eade88271636084c6368c8518f60ddc5c583cd2b9a1efc64b4b1b904e328cade821316362f1c67b8cdd1a2e0f341bb82eb2b56105a58dd5bd0fba2c6a5dcd447054d2c6eae78827194656f40ce82eb062e09acab2948311062ee45e2882104260f3458d95d319912ee617594831102251444191d71cda0c5c13582132baa2e545cf94cd1b8e2ee444b8bbeabab084c66d95d3aa7243ac1208229046a090c7cd90c7216e445434b95d1805e19ac952924511ea021436155cfab7a3452ae6d59f24125332ae5c37d2b93551c73755c78a3e0712ae2c7bf1a2956ae44188211cdd209eade87dd071656f441343a3ab56336a18cc3a305fe0c62ae1c1ed018a0a8aae0c03f019556fe322871aab7b0c5caddc2fb080656e61ef92f49297056c4a555b79a7a371c69b55b58efa169a0d2cc07196e338c9a78131105a20840d255ab86fa3452aaec0d3059e49a2218c401086151c62059470aab31aa43305555912e051a651d55d18f60fdc6514317862e2f12a82c40704220be41c39555106625346f094f50e9a1c04a825555870e0be41fe860306a2070406a814f2b6e362aa2dc40b0ede32763eb87ce97cb0e2c875431798c60c5c5f282ed2a4620844418c2107de2b3a5f2c3172b56516c68a94df080a548c40f91d30fae0b8467a9559193a3b545f2545baaaa345465082f90802548c40f83db28b556aeada95aaab6f0ee46e555b59a2a5456205876f0fae5452aacd559184156aea91881f062e55546108ca11a2a0e1c17c84072b4e34f2946d28d104554e61ed9538862f0c5cad58bc4ab670b3c17e55b1872a3452ad7ccf506ee3452ad6c19d0f4a104430a926901a60b8493d94b302f2047c1e2809d85a60272ad5cf411a2a565caa5ce6f1042220c1be8394904f565c68a837d21d50c5eaa58317178a)) (q (ReplayFast.packedGroup 6 0x58e6304840324f54aa60ab928906f24aa2927c4c5249d24e633b893883d300e433a81e890bb0eec1da836885df019c159935d10ba0bba9e0c02b278158de0178086a5b71a8c96d5185a1564614b1ac325208558ce208927aaa070fc42ff950329a152a6a5494ceac6358c45a7853916a558c629f853d1a3524e649c8450a9f3005ca7c562f87ba57ec217445588061152b16c15707ea5322856c3e303d642b2965cdcf25960702b15ce6f2596364a4a5c301129558a693e8620a9ab533439f94d4ac4f0f4c0d44e9b9d3614bab12c3fb1b19588e4928760a39b0e1c8e651ed870a47b291ac40d24691bfe0cd86fe90bf0f9442f47fb80721fea1dfc3bf00061b7c1d682a4a9c700bc855484180ce2102a22c03d28893606a718d80aa37182ca8d55258c065492896c071225918d63488634a7eb1b249fa54f780f253dab10c5390c4149c62fd92710c39587e2ce9606ac3b0fc41f683eb18fd586e1ec87acac330f5c0d55617874e0db2b0ac3cf2671452e8a5861cac272a2452b8a9128c22772b08c5fb0bfa17e460f560f8af60cea4f1c0dd13c558361f78d92ac1701dc98f51cf9bae2d341dc91ceac134a14583532381ba4c8ab03c07908f5581600a800b019148ce919861eab631adc3304fc78bfa207c41091d311b6070c07f861e9ebb56c47ae8f6102023f1ab01c94729db51441274e9b9d3611ea80dc4ff203515dea7685771ec2041c8024f879f0e1182b00c5fb250157fe322847aa95352a44a655fd85d60bb461a55fb87620e9c19c55f9a456366c4a355f787964a02afad27d072957ce26f8fdcabe304740a255e383b2578aaf7c4432bdb17642f1852aa5cb0f7497255eb810a063276ec19d1db957a60628f870a0d579e7a281b4abcb0f340d555e383ba0a82a68c3cf29a1578602d8e74abbf1b7c00155dd9c4220a44a19284abb74a1457655d9a492117c3f1868706792c2e5858b40827b04f423055d78cfa1192aeac3f126e1574e915824eaba30ffc200922aab8b17ec1f89361879e49fa7c3c05126c136362fd8d8c827b0f9409e804b036135de8e48f86861b0c2c1de830d1aed4fe61f293f906760ce40ec8f44ab7f17cc28155b78f2a55d2ad7c3cf1e654f4e0ec93d293ff0bac17689fe93f702bc5b1496793f6259c173895e93f70bb417589fa9e7b193479e44ad8c8a12b2ad6c5fd050606faad3d593019515dea7680fb01fe3e3a006c00d001603ca2b7c5770add568e3088f2f08224eec93d50a187c64282852d0a504f64392ad0c68308bd406e341901a9ebb03ec07b8f5cab2329bc002555ba006438407c8fd6aa4f549caad8fdd01ea3e3aaadc0f901fa3d72919d2330381549e8028fc702063d82a76d0012b22433aa64c5fd05060702a5ec0b1015a2db2809c7a50612404aa58c06304314d861f1804b009e42b25e7d361179d47268e48fdd02023e3a8e4c105020e3d727c3d0cf23923e1aa45c47b0ca21582a27c07100e65322585cb1d05ce2c2aa15c3e503364aee8fe92bb07892f7615a82b121812f3e5e78bdd05d22bd2a0dc3b10fa54dc61e7942aa6c34d845e582eb15d94d8617382ed15dd4c5623d852aa4eb17f41f791878c3e48cc0e149e387f223ba4e2c9e3250a271285dc65704d141ce2fe83ef2a4d401e042853f0925162e2fc858a9ff300547fc42b787f2065415b4ffd874e1f3a413c3db1042475c5a687af0146209a7ced5b720d50ade8e9886b10e606f415b83588747047c5ae4187a9da0f1208fc11f05ca061c1d1817b2b8a0f848394f4187ea52c2446c3e1230d1cb6a5395a70cc10b4e034948b0119047e1d1817b023d0a261c5821126c2362a08fc3a3023e0a249b882d32b4233d486c90010c221c3c3e5905728fe0d5c85c4289874605ec14443178a9614ba169c3a30eda568408f8cf51a6e0b4c0b08c2085a70b4cad08cf50e9a084c446428985a6568408f83a3062e0a2411482350486090417e821304d633d49b8872d1e8214a43878f9d02ae30827ced05320c23dd4833905520ba1a4c335808526293d068068fff1ffa401c7b086a12ba11cb63b695a28513047c144821324ea33d48749371200651fc38790bb06ae4162387d5ab2ab50c5e1d18f9d0513047c10983a30e9a1db414442d3830e0e8c1f08405062d0a2666d8cf5184234dc18083792979047e1d184110c2a49ec93481870e5a41ac0698d8703361e9414495c51e821c3c16983e7237a47f41e28365023e52b46c180ed0c961bd21e3c391289d0a261d1841105c21e940c3861501a61cb48358acb24d256bca3f927b2966361c0cd81790046047c08c83c707ce4e4c1e281b114220a24366824b0722506a1e3d5af030e1cb483583a32b5a0f941e384110c2a49ec0a78d870e9a56faad7c76b0745054e0f68152a837053c3a6941a8e5b0e8c2088615030e1e9439694b324f656bcae7c4110ed60b840bc55af87ce066c08f8119050e06c2ad1c74d19ea34dc0ad941b99ea223668a83cf11191cb6a0d95a307450d961b2872ca4eb56bc93a8cb6ab7f33d4446cd1519b60fac446541b8746061c1f0941b071e56de6c383e12836104430a927b06c252cc93480d303361e9439683c5013a0a1c0d882e124ad56c67ea8f8701ea4002ad5c01d002e03caad3c231004203caad2c1df004600640ba8372ab47557417e472d823e1cb2ad0d5170745) (q (ReplayFast.packedGroup 6 0x35342388ee29a9b1a5c02c88f31513477c953901d26f1297e0508d5904723ba446880590f52178c1e185d90ba20764220868b255e3b8c9f180a11ab208e477488d111c61e1477948e38d2e41e2468c48f09123b7c77186b32cc5177e05082191ab23a5470b820704723ba41d783bd26aa477c47985df11a211f424784891dbe3b8c6ff8df12c1e5142468cd491de602dc0bf8dea8bbf081c11c82191dd23a5470b935523be23cc34b829126663baa10cc207047208642ef88d10306389a468c2070432177c47186930bbe4e0c8ef88f32666396c16cc7a905b1177e11c80a11ace355c6a6935523be23cc0318697014224cc35f847d0cd2199c6ae8d710af6514216cc29129b108661038239077a0edc1b480a10f4e1e9416c821908e235ca10cc7a70f4a086475a84718d6611c210cc2190d66177a10cc05908861ea43d387a503b2598c330866311a2297c23882191c61297e3d387a514bd23463d387a511a2297e2388f4891a31e9c3d2848f1e2611c62cd877e85b3081c11c83bd076e0da405082d92cc611c4b2c88d114af12242478efa91a302844688d6088e33ddc2388a571ace355c7fa8d5c94af060c238c7a70f4a389c7188e1f1c3659743bf858508e24d7c58442d981420b646ab88e38306384216cc0a105b21ab46b985df830638c216cc0a11eee081c11c83bd076e0da435c82d9069635347138e1f09124f8c2ef48d188fa02846b38d4d090206046ae8d4b101b15f4a2842d99b4a1a3c9e791df11e608e405082d90bbf35347138e2d0912498a16cc2d908fa48f216ccce90f163d2c2448d74840f028412886c903b20ef41db83690142094433f878f0f521e9c2ec85df2cc6198422185ab0f2e1e6c367820705b2203479688d10906386c76f8f0f0b12238a468cd591a9a0d342c48a5e901b35cc79484831e250b666ab8e9d09063a62103c5d90bbe110c2d583bd076e0da43d28a5715122a443ac8ef51d6a0d2c71840a1844a08dc11d820705b23754050847d27da3764b3194510afa20347718ea91c3d20369f68dd926ae121440686ad2cba1e2c35f88f323be234475d8e951dde37249ae48d19d6e019c4688e1526ba38b26ecd65d1bb2120470d8e991dbe1b1c8ef88f30f0a38beb2b86be9bb3597474940a19baa0b64103847d04760894050965d1bb238bc749cee31d3a387c77d8e930d8d3b0e317842b0fb93a962b185c09c5f12047234dd98bb2177c2d58043075e0ef4345945108c64d5c2b1857d067607fc3bd8dd91dea38c40c08e069bb30ebc1de833b076e0da46ec8e951c2e3b8c6f583570b1232a40988b9c9bb359746ec8e111d3a379c758834f0b120c8c6544dd9869a3a947178dd91c3e199c191871f12424de2752c6c7108e22e475285891d5306046f94ea5869a060465487610e6e3812050cdd505b2081c11d822501423a926ffc68b1bfd3a967288e411cd2382c71c848b0d261b1c72391df26ae23cc9eb8e62814301bc2218dd505b2081c23e8237044a010c1e085e3077a177c0ec93a90246009c28c80a128ea39a4b2d8e470d263a4e8ef8669281d3756103847d00864a8a6e2cdc5090a122c77d4dc59e2e120477f4db3869a0c8c6564da58f163cb2406c6650cce595c79d89b11ea10b6611f8e54840f08ec11b8225047e0edc1de966523be0b647748ea51d96081c713880d1e364fb42538f4906d65984b0f480d85b208fcb32822502263a92103c06311a20d2c9ae8f1b040e37147a142d9acca4a9c8ef823b046e08946d982d91d264f1c34b880d1c2e36946ea8e31069a4de41048e1f056614a47164dd5a7da4b7c70f480d8d2e4fec9aa8ef527da4b7c77142d9844a1b1447a922705b21a3c34b880d2cb90b661128237047659946d991df0f4e1e9416c8e93278e4f3c1a18dd51d523ab635985a90efd3aa695391df26ba4f3c1a187a70f4a3aa43bf86ad25be3c8a754c58508e239326ead66523be4d7411d8dd51b6a3bbc29481131dc53756b3291df26ba4a9c9738dd51eb214a496f8f289d27089471c480d877a0edc112823b27da0dac22187a90f4e0764b3186611d321a247588e191bce167440642d985b24fb41128e9285b3089416c8e939c9a019c71c4dc99dc6019c74a4daf9d42019c78b42d9844a08ec16c8e391c820d3473442d988860ef41db822504760dac11b96651b66477c3d483c10f4e076474982d91d8636bc9e382b31b9a1abcb3186611b721a1428b92151b9213646e04daf88861ea43d381d91b5e0ad475686af2cc6198474c86850a2e485475484d91d413b0e1048c751b5e128c75080ff162d3a4e112823b077a0edc1b589349b67477c1db83bd1d263aec3638e152cce0dac76b834d25ce4de402f8ec31b6624d6253859d1269599e95393ed25be3b0ab32c8f3047e1b1472a56638f521e9c0ec84410d1619826e2c2b10a523712b30cea5069a0f041db86af05b63d0c15984a718e9597e9b190791ea1597634a86971d39596e71c8e3d278e36a2b2ccf1b1e06120c6b356578cd2199c7875655a3c21c9ab29c2752549594602f82b109e1593e3768b5286570f840d8411b8656046ab26c0650b1211cab25c3230fd113c634b84f086c70ee41b156499b5a591e93e959cac8b04cc946953cac870fbc2fe9280991b1e946465641911258fe45d861cac7b04cc6e7963ba446367a64ec4051939) (ReplayFast.packedGroup 6 0x2840ec82070a6e1ea43d386930b521a14330844309762a3a2d4ceeb2236060c2718e28840f177c76f8f031df61a4c78981831c3616a410345df8c6600c426c844d1126489c45a88f50d8a3b2c2c0c1070a810a4605082911aa1138e2cf820685230a4425fc08b044e3952198c03111ea23e491387ff0fc2021c267810101f636249818db4840f1e9c3d286b506ce1dfa045ce39011606460508d508117081c0c8808b091201649ad42ad8cd2123c9bf408b8322477c47988490ffe081c34b808b046a1e6419886bf00b2199433382ad1da63c947a884912782126c9cb8d9c8663022c3cc819123be23cc10386971c5d0b6614e86fc83230164103808b046a0644248848f09120e441988ebf05b23b1a198d3c726ba0cc416c8efb0a2e3c2a16cc2d91be10cc679b8f170a52370216cc05107820ebc16c42ad8cca199c7a88f3b11ae3c920c8c2070116064415684bf122d0ab601883308323081c0c88581097e0ab473144bf80b2022c11a8207032238f4479935d278e3c2c6dc852902263bea156c2070322160447a92272cae1a5c0e9843926fe3acc0458235040e064471e858111f21ffc01880df020e23d491380590fc24f0447582ad26ba1b8425f84e30da91606b2b9472866319a43d383310d121d2c2b1844f242251ca0c8c08b046a38f402c82070d2e022c11e935d0322160479b81070bbe0cc41978f551c02199c01686ad8d824ef406f45df80b24d749e38dcd0d16110434b93cf0f52178c1e185d90ba207643568f59255e3c8c85893c11b3225447a78e8911e64a9c96d815b1c5a01c42ef46ad80b24d749e38dcd2cc61d349aa86b91c5a01d42ef8d9921624f022efc05912a2025c7a792551d12046447c8e010ffe00b40434581840e1b14103805903224f8cb3186ad0d5e4f1c6de8f291e2e4d540838e1f216201c402c93c1010e363c0168097290a37ca0c8c05926ba081c9e39663032223cc47c87ff2782160435785df0a3e36f22efc20700b24f8c0c845818d163664a2581131e45064602c935d2cc60144103808b047a3a240c886ad14063d3a0c8ce8900b24d749e396630d161ea42ef86af0b02064488d45dfacc61ae446b8f4e8b033524b3180510d72494c28f857b1ba10b66a3a8a030549081e045823d1ca9022e103808b1ca908360c28dfa840f1b240ec867f040e0b6472087a90f4e0edc1de96630cc2083474e878f06d63ca41a68a66841b083424186cf151d0836106878f1e2508361068e9885b3022c72080a103b2359c33f86c90f521e9c33082d90f1e35ca16ccd57041b0edc1de874d069a0dac53342078f521e9c22195588117390410380a10d760944045820d1aae357434b866927d6358416c800100be351c35f869711ea489c05085810a3235922c0c0a1120a4a746a184cf066b0124147930285b302849f58d610d2e1e9c3d282d911e6477c97393cf1ae60d0c75642d98cd21a5c35f420d841a0a4624486c50912016c9f1420d8116028435d82511c82081c0ec83351d32016434b820d2706477c479933305b23c1a106cefb0f4e1e9478982910b521acc9dd86630efe11f41a1820c866b123c7f582071c820cd42c0848f0bbe23444008eb11c32379a400c48f0cd21e9c3d28059041a0d0c0c28ead1be5177e334848f26fe158c1038e41066a160408c85df00b208341a18e4d0b3a54ea2efc119009a1ea42f183c30bb217440ec8e9d1d6a110c95781f3029116062478669076e0ef43a6869306d61b0c47a88f3244e477c9c18e9d1d6201e470c8de70b3a495a19ac48f0cd21e9c34483350d261b0c47a88f3244e477c9bf93830ac6200219ac689091e19a43d485e30f4e0f0c2ec85d103b216042218661255e1a3c36188f5244e4dfc4688563066a1d2a2c0c7851e510a463d485e3078617642e88f131df6110c957408b85221604244805b0d1639043d3808b0bbe3ac42bd88018e960cd40c28de68bbf598c347931120f1022e2c082912cc6390410385df0d5a1e14b31868f1002122404581851c09200624496630d1e1a2c02881190afa119ca2884ab122a3cdc79d88010cce37040388840922b122408988f320f23d540938e891b3a13fc7a845df8522160424496630d1e39042ef891501163d6a48ac68b0f4e15ec3a5833511a3061470345df89124e8a2c0c29101421aec1288e41040e355c03385810af6514423e8785126635ca2c0c0672cc602841d783bd1ae2199c2ef94510ac615f46a58581064637c417d88d11ae64b9c38f892091a30b943d2874d0b3e32e466f950319ad177e033847d095624546b28d730bca1ab46b74291acc61a3c345844101421aec1288e410f52178c1e185d9076e17443d283bd03b20a446ab8d6103a64abc357836b1ae635bc1a682d919f229946b586650da24ccc47a93870e9e11dc679429181421aec12888d105220b6478f429191a2390405086bb04a20ebc1de8dff093651442bd85811be20a442ef48d181421aec128868b00a211043d485e307860ebc2ec85d10f4a0ef40ec86df11a24abc6ff849b28a2118c2bd85811be20bec1478d5f0fba1e8a468c6651c82598c3478e9d11a2369479448d191f64e0a2efc1851bf900ae0158103010d11c63d487a50e360866155812e840f02843d383b70f4a0ef41b48207047208646ac8e951dd2385c34b85df1dea234452f8edf282a)))) (q (q (ReplayFast.packedGroup 6 0xf5440894cc835347dc0d44d9d86120e0419d4d99879e3bb26c7c30907020ffc1b44d898806539a4e4c4432206272424091148dbb0e4436e4d75a44618820dfc0d5037d35ce1fd92709ae339b4735897a8a07196432584450882140c28282970ded35be46d8d6da3ae53326b5c53d2501359e20591ec9acb14f430f4d618bf6533a4e2c94523ae286ca7a89c49abb006c00992ef00092a960cd85ed116d286e55292851435355e4f980dd1469285e54f86ed142d3536201946c9a8f100495f4d438d2a1afa68bc69126652aee13a9654955b345c4234a97a7aa15a2549c69f2c9924e601e893894cb184464e4a478bfa0fd491949c386f60f3cb2386209357056481048d7a47a43a2449c627137911c631388d71386224c52385bf11ae26ac2f684710886393452f447191ae22dc32c86530886111422386050bce57b4296871b05aa11c471c4a4791ae270c22284471cda16fc4d585ed143d1bae2f586ea943f18142f349c3833616fc4d548d78886287c52389c31c9611fc46b4a478886393424089c91ca9270e52f89c311ad287e2208e4721ee391452f4627943e110422190ed0c4e272487884891f1611f45154a1f8c4e287c24089c908fa120c7c88a2b8036004c0464a1f8c4e11f422189c921f6440c2478f8d08861e7c86f84430036004c9d492a32062060482e49c9888627243cd910293932724241879b1f361e3c3cb87a1224e4494875823f046642dc86394db007a4de48f0870a939311043cd90f69387110c22090f708fe440a4c5c48f1f6d243e4878dce907f07540eb87de8dab287c4e487d71daa0b8451546278c4e20fc36a8aad2b9a262a41fc83f11af224c7278e5114be443236aca8f0b72189c4e1462d87ba0c241c08dd68c4f20fc31086270c5a2a3c22088db1042475c5a6895901461b7c78a46278c4e1b5446d882123ae2d3426f89588dab20fc310462d907e18843138a8f11b6235c5494627907e2a3c3138a650a8a270c54f8993298202bc4128821115e236c27085c50c3d189e52386d50882189c3168e471c8a25ea532c83f148f1104877483f951e0f6c41f89150b6e16fc2de8abb155a153c5234a5f8c5618944bd4a47aa7a04cc499c823118215a248ac915124224ca48ac9151267236c2db8932922b14dc220882123ae2d344ac80a30dbe141c6e98a92907f2a3c29b8441122a297c523883f14ca236c41091d7169a256405186df0a0e2a4e2de8a9294cb24cc2d78ab2948f14dc2dc8a47152520fe5568a970bde20fa52fca8f0cb2194c325865d11ae236c2df85b7202a24ce499861c94af0fc420d4a478bd620fa4e1c6590ca6192c32e90149317262c1098a4689bb137487949338bf22b0a490c3db122f20848eb926d1699245626d84d90fd1243e904895891af20848eb8dcf0aca4fda468c733024a4c6245bc7a50c0e25ea449c62f1cd618bc31186291cda25ea41fc44508821bac28288018dbe028c3f4d3b312b11b5622090f688a3159422846c9a156538c38546bda0e2122c90946b580aa03f424880868d670f846f646ad89b6270a344c6712ca5113e01e844e8d0b0f6c8fc89588c771a5c08386ac89e301642784633856623aa2a0c6691c321fa4913863b0d7912fe2f1931a889b01849e443318dc2470a16cc05b27910ab647992a70d2a2832148ce4d1aa2120c723422794ae35842408d5c840f39342448d5083eb3714781847f1e6106463b086d12366249a050c84b041d022e1e083b7077a028404582270442088c0c8847d0c661adc4a39663040e0a446b3848d03ea3cc2148c47d128e1adc1e083b7077a123c24581f51ac9081e23e89470d6e0f041db83bd1aba3c0c2488eff03eb20d4b0f8d6c832318cc04586b7040e0644111822103ea3aec763921f089907d60ec808b0bbe07d40f7868900f61adc14882070322088c11382ad05b212fc2268e1700ae0cc49e285171ddd11360c18e0a85b33b9c0c18e22855b487c7988f3b0d0a37dc36292111c310a4672382910116076416c420783220a44045822303b2081c34485df1dc611341568efa889b076404582070d12177c14885411e3e089c78d81910f52113426784db0dfa0a746c7444d8cd200c47f5844c8a83022c113829103b2081c34485df0a6e02842f185d10dbe150428184bb1df6136468d45418322022c14881d9040e1a242ef82231dc60ab60c18e1f030a37cc106c57b107d081e0c8808b0446088411381d9040e0ab431986b70bbe598c33181f5041a150436088f5244e16a476f81831c3515067658f031c4e041c01884d900ae1d8a106c07b0d0a138c1068ee91dbe3bcc4878dea841b1acc0838541116e23e49b1820c8d673afc76b8ed30d6637a22a0c54109b206146f746b38e3e592a342c4430232009c2ec83b70b3a4c7c07391d88c670a4472645a98062405a156c2910116076415682d98d16177c72642ad8b52081c0c8808b04460b6434281f503e63bac7838f512cbe23d491382ad1c32060c2b18dfd261a38a216cc5a9040e0644148808b0f5207642ef8f251df641e4018890511ea363c913929d099e0b6478f45df8f521e9c22195b08b530a4404582270f521e9c0ec8f1b1e7e110c35b85de840f0644148808b0446088411387a90f4e07643479663040e16a478d8f3f0886177e34286608b53022c113822104460a440c8868f2cc6) (q (ReplayFast.packedGroup 6 0x4322dccfdb215209ec87e451b8142110c01094a1248d11061fd89f30daa23ba16ac47110b50a2614480a108861114295861313e6110c050852f01aa111429586110bee11c456588ef0c3a0ff446d91d71435089e2ec85d1044e1e6c6b842278b72146c2e884450882089c16a850b12c6174490d84f91cb5089e28d85b90a8a111422085b90ba21b7c2858963075e006c11386eba75206d2113c4410886089c54745db8026008406645b98cb2192c37e808b0886110450b8f1f1d0a3c1c7a9879b0f3e1e5479f8eeb1ea20c8473f451b814257ba0bec3c102f9140e24284911f591346a7a9205250912fe2a7813529a9126600d800512f60ebc1e0808b053d0b5e2fd87b484333ed416b8fbc8143028410c885a886f136c26c8fe08433086429b80a1154a10dc24c89bc886f10dc37544998142126454f84bf151e16ec55284411566544c0998dc0897f27cc5528025003616e42d99513156605d456181331355126605086070f4a009400d819d082249ec52f95ce886f196432586df0dea17ac2818003116d0b5e2408fc485ab196432586f68433028410c8aa510b50b3e1f6841c85230f7ca4e421984322b2c22380a08433028438c82190a3e18a46e288b70daa369a10cc6070cb2192c2218013088a11042968e051b8a17ac9788a9f0dea07d687795f3220d028638086590ca6110c22284410e360aac1488e1b01420864167826b05ae2b2c30292430bd61bac29682970dbe0b540fa800312f50b5e4f98ad507fa49ca10cc219059f028414882898cb2192c22284411c2e37c210cc6530cb21c6c1488e1b13e62b54050821905ae0b54167913a8433387c4de8443088a14b43028acb122a37fa0fac08b088611047508daf1dfe3c5c85586a3007a19dc26840a18ca6196438d82910886111405086050a5a0b5416781f50036004c2df808d13262a3c6fb853b153d07d66ae801b002607d423e87a1011a0924045897b0bda4bc46bb899283eb16fc547417d81160a82050c29101421e6c5658d57221902865658d5702fa1964329871b0522386c155844303ea1f743c587950f3e0a2410c9159235646748c186a300ce4b7c1a680a111450866155844308824c3c10c9189234645f48ab8669069a0cc6a3992c304110a2632986590e361004565864b0dea0a4470d870108860094222865d05aa0b2c168852d097e176c2fb8619138a0f7c15083c503d60a241894219843211048ae915122aa456c334871f2c9640fc73a82a900b601942c28f9f1c2641fa0fac2ab088611048cc91a5235a19a40fa812f22bd07d634a82d5203e0184989417d9596196432586f50522146c3c4897f052211043c587950f3e05f48ca9191232e1c7c33384430882462434a86590c961bd48c9843703e905f614886590c961bd4221843702fa468c8ce919f234219a4349871f03eb254c54f83310d7d05f62208443052212640fa84812356460c8d4871f0cb20a44329871b1c360aac221802500361114423915905aa084492c951b158605f42c49092908f1a7c012801b00ce082c1a68847109222e445087612c9a16140ba909292ff110c2209199234a12048d647898522194c32c871b0556110c220878f0f3646648d291b1235e120c34f8fc30466091411f915f22e242ac0338abb0415146e29c8a9e8523146c3c485490a8e18a42218441151e25fc4bd8a2b052125fe22184411aba25fc12284430882309a113c2272cb11e264ec86530cb21c6c0e58acb0a3614dc38087890c422efc4e249d38f3e480a3c4c5370a8a072c565862111b2474c4ee89c913a627dc2fe8789251229aa4e9c9c9128a072c5658443088a17ec3dd83f72a4a274c3c4cbff0f1127762218445152254944ee49d9959614dc32986590e36072c31088d90a361c0456a8443088a49cca9283f113b1389e1eb82770355271646c89c511b5388e04583c1075e0bdc1504e1f888a11042f980c70a09386e22184450c2603c42964e178dee56fa6f8c6590c9611044b186f70a0d355e4c9853d153d293e1f0842a90b7111c56546d59aae264a223c02500361b5430a8411088e1f5c6f844478daa18543d28443088e29fc42d876d0b6e16ac547816f14ce366444988891b9222ecb108a9e90b729fc36a8dc50c2a1e9456185f910b618741e7889311b637242f891d715661eb43d794cd0e66285c52783851d79216e36a84110c2a009400d885a92e358348ea8f328fef0e2ca8446d593e617f470d86111c2e516c36a8e1f12e21fdc94446d59c2e1f5c70d89f30bfa1fdc36a4e1f9c36381e2fe80dd1c0d385e70d8e1714fd386e29b8e049c2f27cc4c985fd1bce49d4561950d1aad38561e696429c230f3cb21488d87261f5c44646d5880a545c0bd86d4939311044e490f69c0f0fe48c34e058c22110c00d844500424ad42954e0181a61e2c7974dff932614fc5474df7888611046fb8fbf090237f62448fae9bf71e6c3c78d869bef110c2209189131646726f8d5cf24f537be45788de9bd3573cb194de78fee58326ecd27d083537160ce8dc4984f309c6a74dd588220b826e8c61b1b9b488c7374dc9833617cc4bd4dc58f4a55226e0c44b205d36f639f90389b73112c877478985f210043258013070e08442159203075207fc1b58789049536761ee8d9c9b430c242058da09b6b437c7c4848921c536962418f909023) (ReplayFast.packedGroup 6 0xc424680590ec502e613b80b89aa3025c02380129a9701a49d4421d8c9e0e1418486510c8a08726a2c76f1b85347e01c86c1283223d409a91468fdb01543f64c57a216403407e8f988a0b180c62b445788ae030c28248938a8e066c26286050bd616fc2da807b1126179c9b49337284a0484204953a991b2d344ac80a30dbe357a62bc3fd23a625141a887bb01aa1c046df4c278a9e17e42c648d38bfa48ca44ac8d30b12225239cc67308721c9c0f387390dc9004e00991da8d67004c3594455802611525ffc0132bcd2f7600993f89763004c8504b6b80264aea56ac01328552b2e0098f449587004ca1e477780261dda55dc013274d2ace00992b69123004c448471180261c42552c0131d992a7e0098d949523004c62b4a8f8026528a076c01301d929fe009930094d7004c6464a6780264a7a52fc0131df9295e0098dec946b004c6c04a118026284210ec01304391dc600987709457004ca9b4a1b802644b250bc01327e9282600992ea940b004c969466180261982013c013004d277634b80590cd600bc4ee93cf06f24e84a3949dd8d2e272633593de938b0a5c981497f80b251f44c9497b8c1a356a4a9c04500de127c23d92b1112e118a41ac0fd2581150608c859d2a7601e498f84091bf215042ecc38524bd15062be907a89c715f492e407b9cda1e2c4a9807b1cda0ef41db836b01160ebc3ca83391c7238d47208e6913920d3465642078bf6452a03dc9dd0d76254c045807b04a601b403d820713ba1aec271948f12f638f2271c5410f521e949b942d9807e501203dc22b12a617641038e6d13ba01ec3ca883509c60b6241ace0b1aa205fc6ef42d981160b647718e7d1e4a3ca46f989ff1a910b664bf808b266223d44799245254e0b646aa8d59252e352a2ecce6d12a6022c1d783bd0bb2177e3ca83388bb339b44a989dd0a8217643ca807b0116393471a8e47139239fa2ecc3b7077a013c2be84650c8a497400b811924761e2c1b642079cda254c4ee807b0bb208ac10345d99cda254c4ee807b0bbe18bc2ec45df875e254c1db842b1cda1e943ee45d99c9a121472845419cda254c4ee807b0bc617642a082cb1e71166e2a794d48a8339b44a985410b3639b44a989dd00f657b22cdc3af076e1e94761454193ba254c1088e6d00f651fc4a98e6d0bc60ebc2ec83b70f4a3b0c29643c1808a118203dc6bb0f2a0ef44a3859b076e1adcb0f836d245601ec0ed85df14121a0c35d808b07820edc3d285b5140a094c41a93a9138a377c7288e631c8e122c2a04a0981161e9434685b5140a094c022808c940b0be43ee48e18232010447049ffa4964a5a4fbc3772b3927264e48e4093e730f43768cca93bb39543cd8e6c93b30decac349c98642398a4e2c08b138a39dc74583231bc5271695e8321064a37aa4decbb11986573468f49ab96d62facae68c0c93270164b1b497f811619ac3338e8a92f7022c71a8e5f1caa51546bf4963811638d24a9c79f1cd9113e01e9227248a113c39f81e68cb303dc32c491580824a8a449c0130bda18140738893076e0ebc93d88c523b606d2449c0130a8e13142f6819b0c0a179c44980c301da22de08e91f3074e06d2449c5ed033614242828d4526b1216e1f783cd035620847e39406908f0df44b841a78266069a3f2c5091a8a4a6236acf1d23aa171a337c013054a0a8404b92408cbb004c203825f061247bc99081a1077e564c013944f2b510eae1dc83ab066d1966139866e81a341647c4817f2059001600980d10009194e007934488830b941ba843081430bb4567401b918222b2009c441002629fc050801a8c973664313c53d2c5102864c980a10c4e0bb4ae24627ab8a27fc1f883cf1b5a3634472874d1116366420d8a0906ea0df4108840724be2812050d5c505d636b451a80a1299623944458d9914cd147680888da88e30f24238451b9b0a106a24cc2e505bd11c61be841a888f1dcc3fb4445a0e64ce415a9270888701fc129444188e22b2a16ac6070f9500961e68a568043035428d401b888e2b52009c99305aa0084050801305ee49e444985f3018e387c28e849880270b5431380a10cb2194c3258443004a006c00984450cba1cb429a852f0c1615140ba808d13e61b545618a8f02b202147af42d59126066c3f284711596189c16a8ad5088228d23f2c02107be028432c864b004a197420082f704be1bd471183c52996360c18946278c4e26f4201802107be1f94215879f20d51f9617d8020844f0ffc11347b58702497a3c4c40105ee482a2edd0c5223e0af4806451b97ba4352144c5fb1ac90086010889284d30f5ca9e4227870250ca0ffc2f9149d0086010828908e207fc1138dc90a8a1e22010c5db05f2004c0ff802500420334195814907c2491c2e582890a361ed411386590ca6192c00d865d04d21cb42018edd24f616dc0bc47b588e2152a3c4c60b0b81176e1f0851b03fe0f84012801b002600842ed832b02920e3c972842b080603ca0ffc1ff0be20f8401092468ba30ff46c941ff851217c4706819b044e25ec1f080250cba07fca5283130ba2529405087e50a8a182c4e496128ba30f840cd82270cb20084201906b078a0be413441ff85121514009801b011a17c40cd822712f63834144921b0f36192c0ff80a30a6e11c4565839304a60b9417c86130c42237c40789930daa))) (q (ReplayFast.packedGroup 6 0x20763a695028b73284c05680b10972028c00c802303be3c440e5881d0b72265c4ef89d513ea066c2f982ed07e206dc1d783e5139620444f2889702ea33da40ec1d905f23cac6fb45b9903a29c45508d830b72220240ec81d1502077c1c58680903b0f2c17683ef082e22042dc89bf033617cc0db83af07ca29444088ab5112e25c456245b9a3a60fbc0ef86030382053c67b44b994260dd40ed81df068612e41b583691e56076405580a30022006440e808d277616e46fa827b1f0602145454df586ea076c0ec90af217e4de442192450e1644643cb93d2903b07746fa81df03b226b440e83c49bef37dc857827321a537de13d8277214526b6719827b1cb1207605680b1014626b440e89b8947f004401185f3126126b64d683e507c228fc1be8a709beb196c32681d91c6a1bdc13d8e5a8973028c0ed8011003207641ff8409080e529c17e82491d4e486425c808c9be70bf48004df1874e0da26f1c3ff07c247f2651c301194536be05880af170501c6038807924b13656b278b109ad735ac7be9085030a40926b5cd6b1ede060c8214d6b830205fc7d3410f821e54ac30f4d5b802a002c065446f8c1611d42374807a51a373a2cdc80703810a0e1f782eb1d1e4c8a0fbc40d26d103a60748b3a8353222445d8dac81d307dc1418ce503520b9417582ed18fa312412f80e907ce47d41528cf9195a1b7c1e4859b040e33d20d4c28319ca166c67a8d5b180235ac6768ee10a7a31246ca83f1035136562cd8cf5050633941e79629083935ae2cd8cf5050633941e78d5b180207dc2f98d6b083a0b7c44486df11764f9c29b86209ad70fc41f68cf92b0231f26adc28319ca0fbc2cd8cf503ee0f3c70882df1b5e14dc36f8e9719d9221e29f86208bef0564a6441f783ee30046ad828319ca17dc1758b3a8bef2cec2fb8ced050633941f681f71802028c2cd8cf50a7a35ac93480d5021a203c443925a9ad7166c67a853d050633941f68cf91ad617ecafb8c488bef0aac0fb8c010b360a0c6728a630be646f406182fd13fa38f4ab28615082249a407684c523e507de051859b19ea0a0c67285fd1b2a2cec17580dd264620c44078859021a17dc29e81f7189136e637682de9b2b31f46ca8db9167537162fe861c9b730a0c6728c4905da36e467c859b19ea0a0cae28ce49b7331241418ce505da0f2c2cd8cf50bfa0fbc6dc8ced083a22048e981c301aa1c6430884c50a6214dc7084db998920a0c67282ed0796166c67a8daf8a7a590a6cad1bd167633b42cd8cf50a7a31f42fe828319ca0fbc708861f24ea0b9446c80d51b2a251467c87bb0e0236ba49ec40d1ab9166e2dd8cf1127a32b409a859a927b16d42dd85bf167633a4042893d0c5e1e7c3cd8dc50c4a17b475193a91b72352c03793369b8b33a47c78f91090a122c7c696031f1524f61418ce5127a2cec2df8ce9010a16ec67885b519e617b47cd912515aa1cfc8348cad02b23a8c60086091a96071a49ec5bb19e22cec2df8ce9010a16d467987330f2a1e647cd90eb28f22b5449e9069118206042b5459b8b6a16ec679859b19e10a0e59d8dc5180237c467a8de3050633cc0ac94c907fa1f5c67c42839b8a30046f88cf51be614dc29e853f19da33a414184c519f2526c38c89e318f937ce6e28c011be233d42fe861f11b2474c9918c7d03ff10040ff4df18fb6378a6dccce919e233b43f1853b1b71378e1c98de29bdb54ac087428387fa17f429b853f19d20a0c0e18d9301aa33cc3058475266d0a0e2fe82829bd703744774de387c210bc2008c7d07d210cc17d8dc518022cec06e8de311de33d26f1c3e10bda377c918900e9bbf18142a386309b8b2cec53187ef19ea371446d91d71bbe33c420194cd195a0e3c52782e50c264764a5980d501ce2a945658ced065614f4051952c8fdf0f842f6907d0fde06d26efc40307c2298c6e44dc588060f845318dc519e237263098a57a3b252cc52b4dc587c2298c2b18dc519da231437f84551b3e33ca6e2cb3b0a7a18820ffc39303fd36ee00e801717b92b568e8800f254517de12b83f9058a1c0415f81bb04d60aac67282fd15aa070c2fb85fd19ea40047ea800d260613142a38a8295ab0f2c100882d1062474c427880f110209f40848dbb03c201fc1ba82488fdf58e46a88df4850302b4140952285bf0f3ca5f841c83ef46f467641a987da33e49648c7c830f0f3405694092c3103be2fd87ef299903a612f8719081e1e9416f80ef01d207dc3d2840f04be1c6416f80ef01d22b541f3819b167648d4600817b030e1dec67681a90faa33d256ac3c9079a32b45d081f783ee2b526e1c4c52ae1370630387d9080a1f3a6d7cc7d24f2339412f82df081a300407f83cf0c06187c46c89451bc21d348e991b7029e133c30b81a91b5e379c6794dafa7b63374287910c8353105429e92752c86035406e82e505da31f46248d95035233e26cac719226106a630b87b30fb900961e681a90049361609288211b9d35ae1758cf907e20f3c6c28cf50bf635aa6c2ccf905d646ec05185bf19d21fd629d808529a21fd40884d8385da53426c0d1d3236d1f2e30687ca9ae30fc46b2c3c92b95061e3d281870b4d35763049369002649ea6adc1cb18f935661d887ce9aaf0fc46c6443582b210d214dc7130e1a1982145c28b05360f126aac70b0e3e20dc49187608ec7) (q (ReplayFast.packedGroup 6 0x29449708a6894a30fc41e6841b110225146e38a629483076c1c289a306dd281e1c889b2921324243834a0186ee26961e78f0d0f592106a6d91268f3b1b7cac2467585ca06ca227c011003e03244d2896d287e281a0d9c1b3072226fa0d9c1db0022006401181d9036626fc52090db2172435c851878d0f3a19d486c824d21a2023423e8d4911ea23cc22791df21964d54aa79057108243324efc81d073a33223c9c30119911e0e0ed81df08161f0a0d9c1d10f323a9c3c9878321b643ac50089df036529060e88a26947f558c20d4981833a2602516c3cd2a8e54fa4f5c14f0b19273e1f783eb139d0ade5218a61249a27ac1e484710602211c0ab958711022adc566876d056e169c5164a398bf61eea51bc7911b0d26063d2841123f916e62dc89811481289e53d89e9131d06ce0d98a3706fa294a500ca3114260b9c53d41d183be07640e883a7144e0e3c19c91e51401289e0e883ff14c628e451381d108020fa451881951426292c18083d504ae21f44a1961a947b17f49914a3983a2100c4f74a2783a2100c4f78a1314960744202873f15a22abc0e883ff14c606540e8840114620c041ec83e9076e0ed412b939910e6252449b8dc713aa225c55f41d1872607441d7842a94030e3475341d18726284c21581d107ba0f84008802303b2292c4dc8143140128869118b4c940304c48158275204d074600181d123f9256e245940a83a30f841ee83930022007c75380c90cb607440ec8fe121ca10cc8578df70f262804190911892af07740ef83df2bc6577c1e245498bd6377a25cc9b30c9a004400c80230cbe256c1f081430b7616fc3a5808d097211942a4808512ad256e00880230b76256c0a494ba930b196c32681dd03b256544b4c6f5054d256e0118011028626cc3ed94a50c9a006432f85bb0b6a16fc3a584b902f2119404696390a9202144d987db12d226144ad49b3875a263a4c0c1311365255e4b48957130204c46de49a383b6006401181df02ea55e40bc454983b23e2c7b2933b1f2e159452044b98022008c0a4864d0cbe1d2c51e8a85026a36f21d6c3ad03b6004400c81d90f3e16fc3cd9410875b0eb430285ed0b6a066c00880230cbe16ec3188149126215840da83af07ce026c2f343ad875a16ec51080230022050c2a485b920790eb61d680230022050c32a864d0032197c2dd85b50b7e1d2c23d808d08ca15242dc84b920721cfc51e454994ea268c52043ad8022006400f8607075a18c42df85eb011a032ca93817b01e50eb630385bb0c9a197c3d280230022196c0ee801903b2007c2a3854902f61bd4065808d294e3d7417e82a7074e0eb417087d10ac2144431485e69443006401186091bd1202618f880890af20848eb953910ad27d632d864d237a0f9c37a95e293d30bb450949df83b6077c9f049d594264a1454d49cb9042475c64649c7931e037451849bf83b6004400c81d925ea3a9a4c2c98512ae58ac1fe83f5132a35144b649a3936635c455a499f8faa37524cbc75919450dce0ed81df081205bc3b9837292cf0fc440ed4cd23d611c2404c321263116e60998135134512e60ec84b9026a16e48188483205d16e67b68f6b1ece12047b887a10f2e3da41908f72897325a44d180852b150cc6042818e83670de41bd8a38835b004401181df03b20ce419b87490289001e32d864d03b6004400c81df03b2007c1a18007071606b439981b309720ce45ee83dd01923f447e9808d0cea11f437b8fe1142609d47ea824505fa3f7c1558697066112e625c8a4a8ae703548ff44b983b2001c1c581ad0ae606cc25c801f002203342a280c90be6196c32684b30dee535a2b9cfd106423f5a25cc1b300220064046436181923f5a0d9c38b03b2076c124824f03be0d8417e840703650d860ed81df07fe06ce3c7836a835b0e2c0ed81d903660ffc203836109720e2c0d681db00221e14951836e897306cc1ff840707161b3c17e8ea686c30bf412441b3835a076c1c581df0f0a0daa0d6c38b000e00440ee801903be076400f8fe31cc2439c73190b3019206cc5ee84b921ae0d841e281ad20720c7c50082ed14710d860ed90c30812101ca538361201512e600f8011071600640038fe301922f7473181b321ce0bf40ec90b31cc639840ee81df080e0f140d69039063e292a1b0c967056228820d9c19b1bc5001e2dc8a13015a02c425c80a30ae6001c1b08a270366267a1b0c573014612e42dc8007142602b405882e906c249a440483871be603744cb89df036718440d94809a4d2102c0ed80190046077c1b583690efa05d21b0c65b0c9a076440e840b0032007c079936d0c9a07641c383611e5e0bf49078df6800f0674a5380068ae716e42b981bb294e284c25c80a3002200641c590032ab603d406e8f89101202324dac2e923b920260588545144d001e0038e3f101209046a74573942602b405880a30ae60e9c20489971a82277a2b9c5b9142602b405884b90146196c32681d9138e0674a9a86130ae60e1c40ec6f7214915ce50980ad0162028c2b989a9036629c22b9ca13015a12e405182ed103a06cc2b989be903b076479e838b214915ce0ed81df136a0e2c40e836a8367131432d864d0be606cc51f81b7075e15cc37b850a938f076c4e3899713be27d4174819b0be648741fd81b713aa0ebc1f289cb1022279444b95a513d2) (ReplayFast.packedGroup 6 0x3e6267bc02f1a82442c67b8fe502024df26a0c02f1a13041c9be4cf7805e3324a2190f50cee044c41b888f0d124a9470e911b04d6133c37d4cc9a2263fbc88986a308fa122424284811f32442c87a8cc9008a0234a338069106e40348ef88629993444c7f28fef08fa12242408f9921ea00fc279808d1ab6471ca3485f107ce15f40da4c758cd623cc3604b35a78e403225ac4b51fde444a293ce811cf512d6a00900d0a4e3f9401f8113106e223ca2290f5096a4e5c88d82470ce21a2413a90e90072078c81d8321285e448a293d3670a4e235e3cb912285bb0b749519101048e235c83342dd8402091c87484a520ce0dbc1a58b3505ba447c28b8529221603fc80642dd85ca080438082b3199231d4885851905b9332689a91010d563e6434e80ff020a40347f2803f191a43d48a09113048e43a4252906727f6210c9139245288932360378961893e0232355c10713264b44355450d8d22041c2488961289a440402b90670b3a14325ffc6910916505447a92270cd2256c70e8001006242d47cc8237044a436449590c491c340ec47088f49743354481d4b6f8ed20c441b645598ab2493a566c46308ca13bc273856d0bcd2b162f385970c46170255bc00f001605e255ad4cd16dd2aa6b1d8e6e954f2b0c6d84aa181fe5342448c38511210a2e045828a88af17cc22b48478792211a228c3dd1b1100ee01d84509317122c4c5436387620d8a542c0592781252e1bc894a950317f4748442d87be10b253cc00f1b751ed61ff87b494eb0e146d0444d890a11320f4c32503d129c60748ba094d31f546a2417d875e05f2530c6f11e310b8e0ce82e28407074c101497787e625da52fd4b325d925e602c947c86b70fcc1ad4319873a0c621cbc39712f126fe7fc91809123101c4484957ab423e1a420c3e517fd0c361dd830c8eef102c3bb47f38cf234223f4c3d91d5d1f261c28a5e827b383409e47c187ea4b12342c3ef014119d620287d705c10d5e17487f28297376430e40238cea008c1ef82e52bc607740ec829f0cb619341ab814a8bbf07740ef87a5080a0f120a5c2e5028707740ec83df053e028caf186df0fd226e2011c02314f628c4175898e825f0dd47844023804629ec15586750cb619340ed81dd03b20b943c4895707be351c711807b053e11f437a84cf09fe14a40ed81d9028604bc738814b1d31050e73e814b1df5008e33a82e500460dd44df40238bbe0b9401183a707d2578c36f86848047177c0ee81d905ca008c36f89591282107c5a680a3053e0f8c7378a4a804707740ed82db0346105401280110046076415191c50146050c5258b4d1052250c9fb87332a164cf22efc65b0c9a07740ec82e513720f9caf1829f06af031c37a42cd881e0f12121c351056a53d207ec0fd224203f412184030802529c3e39008848703f40ed90c1074e006401182430822102c3e0911f14c60d5c0b9906284871f7425c839103b2077c2ef40fd874e077c0ec824301fa1f143ee84b90f3e177a121c65b0caa101497940fd8cb619540ed80fd222a2984166871b08161f24121884094c3076485b83a70cb6193400881dd003206cc135829f2bc61bd427f84cf09f243dc886814b08fa12340468f9a81fb076485b83a70cb6193407e90db14c21bdc88e8275142529860ec90b70cb619340ee826b053e578c37a84ff099e13e487b910d0916052a07ec1d9216e076c863865b0caa0b3438d84050822102c3e4912714e23e6c0178a6114d20bf4a53826b201e233c07e8837221a044c28b910294e3076c12088419082298a534c1d9216e19ac02c802f14c235a40434a618912124488185172219232e01a88cb2549008601090d520120acc7ff4a5980c64d7488f9355222103e61e683ef0bfa385420e80f91b21255e20082f712ad290e54d8b1b1371271e1e69364930f26e4a918a128f8f271c4f7441387e2580215bc56d259d03ce21280f308161f72079c2e5084a196c32a92dd056e261c20987c714f6006400f80f313de263c52c8e10930f109420787dc856f29e453089870426290c1bb82b694b314dc9ce8a418a7a2a6a3f9ca3d01ba1fca50cc3cd0357107444188210355281e0ed81dd03be38dc8638e3928dd279639e87370c8526ce1e689cf06ea57223c1c9b914960044011837d0262050c1c5902c8b7304c440343738ede1e0a0d6c9b9035a292cae685b92372359441083ef07d6236c4f28a591b3e0dcc55341ad804a26e452195cd155100964dc8025140e10544d981ad074e0f8c520841513661f5450c4a41882a26cc0ec82e114822b42503c415140d0d861e6841d06c24dc250cca2703b228645684a5d9396220a012c025082a26cc3ea860714d23ff452e4a698022008c0ec85bb028a294a52ec1ad0022008c0ef81d90b761e64772433f867e1e6419b4a538f221e1419e4a5187063b3a520c67514335754a6883618e66220c6c2833c804b2b444dc802506ea10544d981d906c20f8c50c8733067a04946e78821110619d4a684a19882a26cc1b083e30cea57521b0c1df03b20ce44688336804b10544d989b90caa004432f801f14821dfc1c281ad07c6009450c8361015a2652012c415136626e40ec83f1079a0092520c41513660e4452048f187d623c2520c023003210544d98a4102f226e41e681d914a2297456283eb004b28fca57802494a3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x448c343857b08ca126c25591012216049c13c89790055026e02c903b0ff620dc41e87ff0056442c255809b0151082e07d90b5048e444c080812d1f3219ac81d820b2246247c3fd420b848e444c81d80390d0e15ec233846509e6126c8859101011e09e4806412d805a090486c410181f642d401690d9020209047cc410188fa091c889820100b2122424891012216026c02585171fca04b441b91df0202082a096d03b0ff6079489187752235026e7338e69025a446c16e826b04f63f9447684f30c8a51a48e3809b0aea165c23d42dd848e444c81d80390402233c41b91df0416145c080c5190bb503ee016823521b1037e037910b090a440205cc69700a308a4862402d805a037c85a8051207612cc11d92a3095243a2016c0df216a02e480682472076399c7348f99005a03ec080910105ba11f4a2885750ada148a16ec5191f32431402c91132216041c04387f923be18cc35541019f3203ec8628247222640ec0168489020234248854101848e444c81d802d01be42d41af911b1202040416e435f80a2280a16ed4751fc903ee06f90b52076061411190e881bf02e48068247222640ec01c80df08c6446c07d88f5248a519c4678fe504d6012c27f930281f73e6488982dd01f6440216ecf9922260b74294835e88c73e6400490c5222600e40f082e50d12491447a80fb22020b7489e817f0d22419c88f8cbd28fd0b762488519221503ee24485e081bf444c06f924511ea03ec16e846322010b7688d91130a520b7207dc009218a19ac7338e690d0626c48858e7b22021adc4a940dfa8ce233c3448fe504d6446c27f93508173091c88980b9216a19ac06f80fb1f32127c2579101221611349af8e7a86bf4f0c88f40df817242d400490c5207600e406f911b0d12491447a84cb1f3203ee07d835e899740ec1239113045e43a423191011bf212a60c0906688c719ac6a1435f848e444c05c90b520760024862817f1eae419c6fc910081bf02e485a8009218a091c889903b0072037c15a911f0d620aac33582e50d064e5c7f280f7012209cc46584cf08c6002c022923b1f32094c0bf835f20cd0bc628b910081bf19647f2939701be446c880868904ea20ec922886111ea0bc407f910b0a2e0b7668b911e81bf1a5433593972236452434440b9848e444c81d868b017200cc0168fe51f32089486282b1278e211442491df1216228447982dd2202113488584af11d902e606f8f99044a037c7cc868b048e444c86282b1278e210c422884923be201448588a111e60b74880844d221612bc4d8924911da446c2678fe501ee024405c42dd848e444c3458e671cd2254c3578635223d037e3458051048e444c81d8e671cd203ec0c290e9044643149e388490ffe1ad406f910b08fa12245668515220109e62438834848f1e6c89340a982264402047c00921b2023c7f2804b01523e64123847d04824a8c6a58d44848f01a402586970cd61b04479811312c24402054c08f1fca002486c80971c4a446c02586970cd603547328e671cd20164017849113ba3a2427890e911ea23cc155924523be233c0f393cf04d609e4137830107e64c0c40a87df100613ac27e886f1106179465184172202053c0ad80750392108c24d859719f9023e06a80091cca023c7cc80590922040c33d897e811f01a425980450012436412090e925464ea467b90668013023c87a80091f32091c88080451919023e04784cb2215023e047900d048e4404355808f201a00247cc824722021a7405486ad1fca00fc8a0911309520b72054c4d7011e4034123910100123e647338e6908fa122c88986a9285a587c2c890670a46018c054826b04ea09cc88d8fe50a024d4226bc08f201a19dc01e80091f32091c8808e671cd2132c88581051fca00fc26b86890e4e446c1359303099e140427686fd223e1a744ad91130b2e50b237ec08f201a091c294910089af023c8068247220220dc8ef84d70d5714a488f44d7811e40340048f99048e440434e82b326ba08240318343126a419a265c08f201a091c24ec5192201023e123910100123e64037849d1fca00fc04780ff2906442a047c2b1007a023c8858e792226132c35584d70e4d1aae13582751c56446a265c247220200247cc84a900de50b430586a900be035488f8e9b273a132c054826b04ea446c33c86fc811f00247cc849d1fca00fc02f82472202145c88f869d26ba210c92286890e4e446c13584f9019a023c489449d80be19dc123910104e6521c07b8091106e232c8ef84db26ba218a004c2472202127487a86ab091a442c28c800920191aae4e49113093a43d433b8059048e4404004900d0a32442c08386ab0ec620e488f84cf09b209ac9d6911a9393127487a8677005e01641239101091e24ac31d88638d46447a24ec059048e440424e91130d2e218c9ae93c7223e235e294900c90c700bc42191df248a31d4a33868908fa3f949cb911a893b091c880849d0d52587c83381830f4243a2004c2b110c6002488948638d2e123c4e488ea801301fc17281e104020022351c517221512d628b911e848f078466482470f420b941008248848f12d466486a300ce351c87a803d08fe442c12390e910c6210c922870b11ad218e9ae8863223e147c8064d47999212d423e80452546091c2588d45a0ce35068748cf7830240ea25accf7096a) (ReplayFast.packedGroup 6 0x444c33488f511f2489c3ff87e1099e07947f2808f2216405c35a911b201a14a488f869101fe436431d850d218903fe01690f5048e444c3348335138a42d40238d1f2075023e01c8f9911e6477c0e49101025a03fc86c80510a32145c114808e81ff23e43ff81c9220200b407f90f483cb091c889802d21ea00e47cc88f5244e23e43ff81c9220241c49e580df2215072601690f500723e6412395e1222504b601c8f99048e444c01690f5039204b40f1d5e12201072612390b1222504b6096910b21d200b487a80391f3200c412391130cd21ad40c1900d20ce14a488f86910d7a3f9401c8f992c3e19540d7cd51030a40ea096d0e9005a43d401c8f99048e444c09688f3055a477c880818320ce145c28c900d00aa023c2ce8946825b00b487a8247222619a499886c30172440207fc0391f3200c43f680df8a32403205cc24722261a4425a405180b20142036c2470172444a01cc247222600e4880869501be431401690f5044a08bc85a90e900da2c2491488e080db419c0328247222600b473a90f4807300e486c80df218a251c12391131cce39a4112822f216a43a40968fe500da442c07f911f0a42165c7f4802d21ea00f412391130cd2489c922889d252e079c2b1903b062a06bc0a340ff848e444c01690f50d224f148a088f311ee40344838861116a03fc15a870905e6355c2a1406d81be431411290b5045e43a40368247222600b487a8517223e4ea49e289ff207504b61239113005a43d4a2a86ad10c5040612386c5222500e601c80df81be42d411b90d9020244040969401201904b61239113005a43d433480df216a08dc86c810122023c9c88f81270a3e442a093c247222600b487a86690a4d040606f90b5046e436409381012019049e01690f5048e444c3348e7900be442c49584b48203037c85a823721b2091c8898697005a43d43348529223e24ac9e282b300c623cc83391df04120d0c49a40df848e444c06f88f5016d037e01690f5007a091c8899227248a1f8446784cf04d6037c37d911a81bf091c889802d21ea19a401e924503ce233c913889d0fc2002434b81d300fe10e480b86e509be1ce42a883030e4a204c0888b4e816f00b489b90f4815300b487a82472272444a04dd2df2201023e862911f0bb6508202dc565127100b60168f9900b6444c04782332189023e02d9113005a3e64122823f21b2002485a405b813600b42598f98805f0894862402d805a00bc2589112805f023c86280b7221600bc85a80a9044601dc08090e8805f023c86280df22021a540178279201a01cc02d88d521b102de255809a811f026c255809b024e133c04787fd116a02dc23e910b025a42d411a858121b104b604787ff11f21a5c04d847d2279049e04787ff11f2026c23e802d06e2238c891408f813611f403f8127216a264c255910b011e315a093c0b7013611f4016868b065e08d486c8a851fca049c2298e8c824f00b42be9464816f1a5c04d847d005a43a409689dd21b242d40e481271fca0a3c05b912320f223cc953847d25be126c88041c98d2e026c23e802d0ff21ffc8ef88f90d8e41e4833820d2245049e02c847d0056049a096c12d05ca1aec03f8250825b43a409680a900ee0402096c2e50d76110a093c4ab221502a60ed822321d202a4080c18320cd02a6016804f0232009c2be80a928c9016e06f91010d2a076c04d847d005a399c02d911f0d620b2c11090b5005e12ac8858279201a04040818fe51aa2072410f9306820300bcaa6405b81be440402d809b005a15f4255910b1d06049c3328fe52036446a06fc49b013700b4027942f2246026c06f8f99020242d4017870b248a23d409694c52236345c88f86c5091212443519100825b15f40164101901a00b207dc2252169037e06f802d285e448c04d8667009e15f411587e328a2531486c84cf216a446c13a832103c620ec922890311ea1bbc31c86be81bf00b4a1791230136199c862857d28a242d406f94b113ba419c07d8f9881bf00b42be9451216a431404d942f2246037c7cc8489005e44043858541106e419c8ef86c681bf4314016857d013603ec83386c71086491406f40fb809e1194326811900d6040401340df805a15f4a2890b5009e531488d87e303ca3f9404684f301bd026e016809b101a42d204dd0e9005a50bc8918667009e03ec04d90c5045208bc86c8f99005e15f43f194c5099e446c34482751076491448188f50dde18e43604101809e1f8c054c6ff2521026e874800921b209047cc80590d2e03ec016804f1cce39a42be87e3298a446c054809b09e6139c277811d02323f94562906703ca4404544883681f700b47338e6901f6431400490d904823e6424484912202442c2be809b0fc6047427384ef158903ee0168e671cd208bc7cc848909224404885857d28ba251c2c885190a2e24a43f140a99f32016434b802f005a50bc89186672216023c62b944c8137013c2be84e30fc6051419684f309de06da016c0a90136419c0168d40815300b4874903b096606147cc409b805a43a481d81851f320114951403984564312016c02d21b2091c88980b9005a4364028903b01f642d4080812d1f32016401c804b1fca1e6489187fb106e20f43ff802b2796442c8068113093900e607d90b5048e444c080812d1f32016481d8039005a39941058fe50136)) (q (ReplayFast.packedGroup 6 0x172c93d40198eda3cba003c007003227d40d940078032001c0a181d0800f001c4dc4011a14640ac19290d6800f29ec00383cd00320764008841d1106209c00c81b280230064011826b0365001e0368019000e00441f5844f13d225b2008c01903a2004400f8a0b1352023c51380c9287d001e00c81d1000e0dcc043408f8032074432d864d0022076400f895f144e032437b8df71fa9021e4b983f1132901b6043806d14f5021e00c83e92b7101b61f4801904d6008c71e8019137209ac32a864d0cbe077c0ec8023104e428c71d888317620e544048a4a80b310dc7ec4057a4d21f72028c1f5086e137201ec15706f63bc201cc53d082500c62fe8282804b0f8c809401980320f3c1ec8a7b05f6284a00cc98f05ca00f4563803114f600942f68039036a049453d80110032007c1d6805114c629a41c28ad117ba1cccaea405187d60dec20b888510360cc42df8a8a807300941f284b8806300f4563803107ba12e2018c65b0caa193432f8031033a0ed402882f70e5a1f1c01c40518336196c326801103b2007c37b80c9142626b46be4031807a2b1c2ef8ad100a200c4a7d4051931e0b9432d86550c9a076c32f842307fe100c20080fd14c61cb44f787c7146206542e38fff20060ae44bb403d931e196c32681db007a29ec028805903360f848de80570dee001c5098ad114c617ec503806d23fa1094211840321d6536c4f7834b268101b61fb89631a7e39b472d826f085239041a6834525f1016601e8a7b00b20bec4dc898f0022007c0648a13015a35f46bf91fd084a3f9a02cc9b9032600f453d898f0cb619340ed801103b2007c21383dd07be292c37b80c9000e284c4c38a63015a207c1808fe11fa23f5c7e9826f069221ca02bc19b07c2177a028c98f1482193432d86f505ca07740ec805103360f842ef8a0715a217ec30f88db11be475c40789d505ee0a9c51880a3021a0fec15e927280a32a6c4dc95dd14260f7c4c2403d931e0b9402b84150c2e0164531806d15a2021c708928313de2afc20881cb05c20bf401e80511485021e3d2898f05ca015c20e888323ae0b7c36f84150caa193432f81df0a6e290429f84c515163aac55794cd149659042fe89ef033a10440e58bb105f901b620e8881128a371c20985fb157e14dc520853f0f7613145458701293501664c782e500ae1074440894505be4dc433684150c2e25540ed81cf000e09ac1b98ad10fba104c2fd8d61218e14f43dd871f0f6e499c36891c080af105430b865b0caa19341f483eb07da0fc41f78a6314622b444f780070f4a0674aae8a67007a1e0a02ac14f2af501461b989b9079e0b940ee81d900a2273c16f841d14321b7c44180a3054e0f8c52589b310ad01463d286550c9a004432f81df033a26042088615050e2ec414a84c5035a17bc77c93e7159a142a021d2cf0bcd00f61f3819b0fba1e944c080f323f900e66d38da923f900c61c784b8805f474c4a287ab29863782016c0eb01ca009c561959680570944021824a801341e4925870a8003091c889802d21ea0004245910b0902440405c866911f6091c889802d21ea00042478f990916442c2409101001242d411b90d90a2e00ac2ce906714b200ba015c247222600b487a80010916442c240910108fa251c86285191669002601590e9000211f401690f5048e444c245910b0902440405c848f1f3201bca478fe50012436411590c52752023481d800f252e20dc8ef93fb20ce167428c91fe8013091c889802d21ea0004245910b0902440428b911f0cd20022015c247222600b487a8001091e3e64245910b0902440428b911f00de11f43348241291e43647f2823b216a0026a018273107621844d080de8003091c88990b100a243a4123802d000200e402a84bb2216002486c90f51f3200c488986690d6a060c80690670056016486281db007a088488f90b50d222ffc26d86c11fca23d46a89245252e40ea015c247007200b4000805509763e6402890e921ea444c0c190670b3a00c488586b5201a00ac0c28fe513462e82028c247005a000402a910b0012436487a8f990062444c036805100ae23d447c92270ffe1f842d49071010e133c88d8fe501fe315a02bc247005a002486c806d21ea505488940558072128401690f500023e6412381e32225002601690f500023e6401882472226040447988f9254e1ffc3f6900d0012147c28c911f22021a44506400980023e6401690f50062040447c87ff0fda403447a9227001243140ed8039048e444c334910b0976041c8388529010e3f9488f80570a1a419c0d790e8807b015446b4009805a43d40008f990062091c889866900b218ec495910b223e0bc47408247016e444a000c039000212dc88540018002446c04d90d9007a431400490b50086076412391130d2e00b487a8905024e39e47f29101201a025c4a8829d00de4d449938501108100061239113007a431434b809b21b200e401690f50cd21b04b2888f511e6403491381132202128c8859017000224ac355403d848e444c01c803d0d2a129c880403d807a00e401690f5048e444c33486c1281623cc26792a7011e442c26c890522363f942539101089a40348a09351053a42d201ec02d21ea00f407d409b845643140548039094e026a047c4b70073091c88986c503924404096802d21ea00e47cc8031048e) (q (ReplayFast.packedGroup 6 0x118c170896e85e70e6c1798a7687372b042fd84390876187446f88a505e616bc536900712e90bce21f843d0bf6429c1cd861d11b6475c3d688e511160e846c686410c7a18dc1798d99270a1d02231c3f108e225aa22ac439087e2a5c30e4453921a1d820d6c60f087210ec6a684030656025c93d81ad00961674876444f8a5216aa226c1e524f5110e1f5814a875b52b406f42e388221df49d5401b9376007c569801b158219d453e401b93220b8c00d8ac10eda169c1d688891176188429f85b715190eb678e8a328037066c00d8a951572006c1098a450f4a0eb444b8aaa85c7006c564813d0a7a188446d88e523ae222c78e89f114664b2417144378abe059c09c906c827b17f409e41c5881a03240e2413f87c2311a09ec43f087a0654853401f886e056400f899902b6269c204959a826f0f3c09f401f8b0a05342fc8437026e05640ad801f088610e421f843d079e429c09f813d1c8606042be8dda8887053c4eb8a55084f10248a24397884e493a179c3c906fa04fe21f843d02960e84853401f87c205640a7801f036a17c417989e6803f053c0ac839707c204fc02389e7036e100c00f4397829e05641f0815b0bf20e5ca1c89e712ba27442f892f72436028c22189e1017a009c30e843f08762364463858b0e9a0e1ca8f4443887210f429e861d1bde13821cbc14f072e06bc67189e6872f053c00b807500e60e5c0a48d8f14b50e5e21c843b0afa43b21aec39706b910de0a6843b087e17e42c687f111ba1872213c55b01bd04ee092813f0276062c0a780e4876f14949cd80de875f1f7408f433187c2100c0ec4137803604dc19889890ac6161400d8439087e04f41098437148a22f409a8568866304dc19885630b0a04f21cfc06f2bfe4ac209ec01b087210ec724813d1c850cc621b88d91b3d0bce201801f28750a562288f9c826f0bcc569813713e104f624d85c0826f04dc09e414d80362b2209ecd870e9a0eb409e843f0876162c9128d9e826f1f5c1d68439087e04dc2b488bf11b6367c09ec01b027a291209bc3ad003610fc21d843d026e28ec52283cf0bf2187485388d911ca0e84463888b029904de09e85f9026e187209ec01b0426262209bc43f087610f446c88e5118e21e4445858d07420e6c0a7815b0302106c53a8a5480370a5409b844d075e04f41db8331138217b4947943b014604942138439087e10f400d4331889a04f46e0840506621e44a6e433193760a5619783b6826f04f41db8439087e110c2ff844f032610dc45e829506620e7c2b48567029e1d6409281370e6658e44e88d9d13990a5622783fd088617fc0c98295105a364a227c44d0a92110c09e844f135e073c17989e0889f110c2ff813d076e10e421f8453032a113c45588ad118e230422a85ed287604942b44455827a10fc21d899913d658e2227c3af027a10e421e844e88a7110c1d7813d087210f421b88ab089f1384051928f137511363ed813c875f04f43ed85bf151a14dc99f85eb089a0ebc4be444d8a762642221c5b5158110de21f843d0bfe21e2213c54915450e7e21f843b073d109631185ed2876066c3d292770a2215c2211c5ed267d0ede2dd8ab0866317fc198401b89c2006c2b443af8a762a7209ec13d14f90cc621f843b06610d2693485292b4505362c68181083504f609e8a9d029a27c42dd81d1069105362da814d1581077e1f391bb017606d406081de875b10e421f94cd06e71cfc95c413d86e604f4569439f852a51aa1b9c3730b760d221b9c7d50bda181c3d285b5158253940a689f11c021044181851114bd0d261a489ba827b16ec1f884cf0b7e10e421f843d0b6a2b0455883490bfe20744dd8a4d0bda3a8c09e81251c8617242b4434986922ac2170c3e5298d053630082e1029a58321b8c3cd19090d7e2f683e7237607940da4349887210fc1a2c133126654fa19ac30927b90cc614a88c90b190cbe21c843f026624cc6e9432d90425302181c6090bda18c2179c601032a10fc21e887511920b82178c2eb16350b8e9428a1485c310fc21d81590b190b761ee92d8839b03240e642cb86120e0c6268dab004d0ace159919b0906469a159c48f0912463a156cab516c90a768e9894504850a6e73793b119450a5621e843f10e90a1e2a392c684f7101ca834279a99a53544a085c32c7d016603a893a80a3014402c427585ea362a139c609024e49ea138c3ff05f2372ca84821107721d3464b82da84db17ec2fe8c1a83570e7c138826d035509be30984c50be6037c12383b7075e49ec00981b4848f066c45b85e6845f35d46e942258796104a110d1bd0a95087e1f381b6843b1f5416a420d8c0a151c9ec402d805a04c409a8bac805b2e440998cbe800f001c016420b800e3722104c007154d07960038d5083c7001c14d41df800e24f20eec0071ab9076e003821c83b3001c52b41d1800e224a0e7c0070fdd0726003865c8367001c3374013800e004a0d7c0070d6506b600384548287001c420412d800e2b2a093c0071585044e00387768203001c55d40ff800e2aca07ec007112103ee003871081e7001c55240ed800e2a7a075c007152103960038a8e81bf001c07640c9800e29fa05cc0070f9102de00382e28153001c508409b800e1dc2047c0071455021e0038a1a80db001c50b4063800e1982013c007004d008e031937a803f) (ReplayFast.packedGroup 6 0x1b44336871f0ec224949c381d503ae0e92196cb5b178200c464f8341065a115c60e432d8b8e20b41968d2886832f040188d3b16b6115c6e08341183a1f6c302945b178e033c69480af19e6055c7e744578fb611442dd8147207a04c40998cce88731cfc3d8441385d2095c3f442a782664b2a09ec13d1a220a9c018437185f6135a153cc1d07c21f6ca52817720d2055c074427da8d21f8c9ac422587ca136209ec031039e3442018c0311a6d02de1f3820a806304f41e78b5b06e200c411285370a7a14fc6948d210c26131422b80b718be09f464f80f11b625604aab939d024e34ec38080e90bf60dec4a7427d85da13142f983cf07da3c7412b937105be220c44487330dbe213c45f91d711764f9ca6b8eab01461124698827d299a18740f08cd70b860f9418691530ad102de1e791e90ef610e436f81251a62561413c8943040e335c4458d3b016e3c7464f4225827a00c42098b5b05da089469d922f1a5256041534413827a00c415380f1081a0f3c2638c5f1a76097c20993b6898f4b2462f42a796b6327cb148f1c827b04f4688411b87e6328a08bc01b0e3e1cec45388a911721f9c3b08553022d02de20687a52642097c1f3819d225600941e28615018e1dec2f98ed12616046c18680c9054e1324263899b0de62dac03b80b689e31334a804439818e10e226fd45f05891276176822486e300c40e58c9f16b604f45e08d11093a0f6c1f682eb1e3a0dc49b882df26ca220c39986df024a2084af280a3215a335a24ecb5b18be108464f413d9a6e04f40e5803086af548ca608c58827b00c409e82952ad6327c6798bc107b60d5c5e0819307e6127466b881f060221cc12b8bc718bd0d5e3eb8450827b00c42018b5b09be04f41ef83571a7613c46d6435786ae14fc66b8bc11a4257342de8d3086af14045e18cd91b9a0d5a280c5fb0c3e236c410849d99ae39bc5e0413d96b6137c2018c5f093a0f8469d85010a7a04f469445018bf6187c278ccd711b6475ca66820b1a610c6e00d894505d20fec12b88730f761ee413e81d70e461c1418d8f2089bf140429e853f09e234ec6948d210bf646f45e092ad1042475c5a68dd312b2028c26f8d3089e3100c69d8c5f0bf614842784501871e100c2808a4f0a420bec62f4521993e53fc69480f3a96e03ca280cbc10a020d5c28ac8db1042475c22dcb4d1b9e4fdc22d895886af0d5c30f450198be127627883578bf634ea15ac111056a042a018cd3706ae00c424e8c1d0bfa14041f783cf1e2233cc286c37b20ed12761ab8b5b00620aacb088c1d0a020f3c3ee8d3b157a39ac73689d90a2a33cc62f91ef0a1a335c172849c8a2b006c1f782ed1b060b7c9b888810cda1b8c4a28d6129ea1c7c34c88e88a1b2d6c28a850d0c3914561e789d904be0fbc30f88d911b6239476491d71116101ca3c958508e21ccc36f8d7b1951143646c88e523a6222c55083508a030d5c68844fd80360f6446c88db128a475c27e94f489ff006c1ec83fd0c3e49cc46c88db128a475c27ecde12c361ebc38f86990cda1b8c474403196b6307468883cf0062327a07cc85b01f203dc082927486af34dc1ab94df06ae30740ff84fd1a7644a45e044fd8bfa2d6c62f84f1aa662f02270d20711b50d5e5ad84e1183a13c464f8bc716b628f44188859105a0fe406e83e10336065420287a518be0f641748a8104ae34a43ef82c5243a0bfc38080a3078a0d5c93285370c222a0a278cc9f147a2f0441688212a4639bc62f8cd707be13b620287d729cd138e1848dd689c3307469d8c9f07fa37aa26fc6df1df110f61c0843c89bb0ff40ca85c701ba095c739874d180d0a563eb8294884b525c2f6819b0f4a181c93b8dc1275e144421294f10bcd136e113960b0f6913662f6907d036a011c139c40904e6025c9b444d787fe0e1c52744cb905a20bc3ef886f2add03ae30880ea89733d0494444b5801e1582075c7cf0eca03aa257c7db0a9112660f5882685230bec148441388261c0424c44ab8faa05ea254c2e7250d0d561fe819523a625141aa8872887b0f741848dd70879129e1ba934289470c241c186808943207c49b8e2712b1127600d860307fa0f2420e8881128a1eec3dc869926e20b7c39b873d2771126e17b938888cf2004aa14463874e30c221ec82d129237843d5874d029e089a197c7db294905362338f2e80370534558832f003505362d8814d08c610f2233c5291335118e2fc8ac0887b006c21e814c88b7028c09287330dbe42b221fc8970b5e01ea21ec43f087a064c85344558e923672227c265024d11363b98226887741d40f14439898a3c021d0cf2f0aae1854227899a8737116422d81e3072e03946e18f2e85e30fb417842f388ea13142a2949485c3183c0cd8545098a11bc2f384570abe037a137c4030c1e11346a641ad8a8a3aaa05ec0bd0186009a09ec8c50c26007c8ec41378e7e280200fc0e704dd006e00f89bb0036053456085fb087e10f409e8137214e187446f88a5087210ec17081ad12ba401c2db89da85c3049422a84390876390c724857d0936260c8038a86826f0bcc56085fb087210ec30e88df114a04dc4ba90070b6e29b209bc43f087217ec30e88db117e159c39988e5111610f485383a11b1a49c422a81250c8218f409b8d9906ea1d84493890b05c21874472888b0c7a18fc78e870685c3)))) (q (q (ReplayFast.packedGroup 6 0x10c42d8827888631aac06485390d5a16c42c284308d3b0fc446c937711c910c61f885fb1b5a355c93888d911b6239434c91d7111653441e7869d040e51e435482e5053a052c1a186d10cda1c7c1ba8761086224944b285508d5b16c429c86ab01921ab234ecdad0d3a23944458d988d5b0f3c1f885fb07ce36b46ab95c5040e052c472874d05ca1b7c1ba888b1b321a746cd816f27ba0dbc03983b9061e114c152469d967203bc592453981921aac2fd91bd168216dc59f85390c3e236c8eb85b10d391aae0648b610d561a8e6d688db23ae51e4ae286a32b090cd61c283348d5703245a2413795f62bcc09b8af08d532beca668af08d470b9436f87331af51a765a194cd164d09e65ac8b31026a2d6413c8b308d2f1bcc37880628ccf199c013469587e211c2348cded0c410cee3ca879f06751a2e3c0878d06751a2604594528d070ec41c8938e8d033efc4c58dfd2311198605d86608cf73c7463841cd881a0732337c13504f10ace310952b0221086615982188cd719143a54667941250a2330c0c1011d197e2ae87308cbb5334685465984be0bd40a946558a4616aa0a9c3e702a518e61e489f688a702ec31c40c98b62032422986550cb217f48de819b0c2e187446c91d3147a4a2432e853d0759197664a80b919dd19668de862707de17f4305861d11b2237c47291d3114a222c2db91b7251211c40a78caf19aa333466187730b1611a42d546558bfa46f40cd8d070a7a187c46c88db23a6475c51e92891912339c05c85b119765334686445388a603241fe85fd0b0a41cc30e8d8d24e2037446d91d72c5a064634c94792b0a1c7c0c8462787ce17342af821f036a03040a444538b6203248de8dad11b2474c4a28a3d06a21eac6f094f501aa1d3438084530caa14dc29f853d0a5e11d467d44539b5a23644a294f50e02378434c874d23a61eac0a7835101aa237c45288db23ae161422986268cab053c06491bd0336185ca5685b702ae4f6c23c808d0caa02142a58f8e8cab320405c8ce08c9701bca414627996a32cc9ed847508d232c42c5c44b200d114e1ea94cd0f5a1ebc6808a730cda1cdc37081570b15032631380c9184a16c48de83f10bf6066c32a845317da0f3c30e814b0cba192a229c65503360a24472888b0cbe1964155828911b225146b088e51116236c8eb853d276e161434c958528f23664370873508a5197e32582888cbb0dec05c8bfa8cb32fbc6cc80b917f9192e472888b1e3a2f9a320c3c90c81189e0648c08875b1f7407fcba5221903261d686592a6a46f432e80c9295a33343258cae819346f406480ff199a31c43138f1c8cbb16c4a9a83e70cba097c06480c10362013432f465dac3a207469a4659875a16c4a9a91bd0b0a1974a5686550396196232fc2f5053d19761d68655019216c4a9a91bd0b0a03fc32cc65918d600e4662465987e217ec30e8d5724e2236c472869923ae222c78e8c69079e1eb43d78d990e761cd43708a1d0b1519561e483f10bf619061be814a875b19541d694ad19710eb632a8cb901ff183c21b83ad01fe1964320465b811a4a8c03481c68cb30ecca598a088193183c20691d924f6059c06446558b6254d407486431a1500e61e782eb007119362e681b48c870de43c944f1886e52b407f816d81be05b40478a0909e11906278808e875b10dc1d6463f802e002c0a4463daad2535a31dc52711e518e606080268c6f04d40c546358e5604842b04633870a4e7a2f0c38303d60c2476e83ab1b564e341308139004d172e336832c8b835304911828888a7114c383432d865a499a1cdc7a50c2a493c2ad855908220e6a2d4c0bd2439160642685528a4314842a9425d8a42097226fca3d10565332263c821239d12ae93386d106590d762e5923085ab0d740de874d1062474c16a885911021c0426f435d87de0dec0ab81bd106220bc8e9885910de22041ae434186061824208958d0fa104f63ed9498807b00c409e8b5b007a1704263858109560d045ad82ed0b522b3c4408d3b0a0a30721a0c3cf18c217843198341110118ce1f894d108e20bb461d84a317a9131e09e85c1098d1796383890b0ac9131e2638b5a8bc331144ec8bd48bbf19b42edc741123a15022e4c7a724c1170609e8581006200f425583cf1a7630744ec94f319e516a61f883ef183d162e3b088b90a8116060e5803c83bf17b40ef432d9206159201ecc9f065a04f45ad80310b161604018813d007a2d6a2c0cb5b027a0cb401885810b17297478e458180620cb40e88bc08037006c4f2457b80363aca101c01b040515d600d87ea8acb006c43d4553803622a22a8c01b270d150e00d86428a83006c45345278036239a290c01b0fcd13a600d84e88a03006c91644d784c2049a196c13d16b600c419684c79a5248bc62f445787ce1362196c32d16b634a41788c9e865b2d6c196803d879e307464f83f901ba1b541758d3b14d200f4538432d96b60cb45e085ed07ce06dc05185bf1a52327c69d8d2105d61fd2196ca690faa2f0420887a50c1217b41818a5f0a2649a209ec13d065a344220fd3ef02e90d5e2b6924e86832f542828c60865b00c4257832c83eb357ca62924280a301440fa432d96b62f04018832d0fb6115c60e834102f634ea1a0c01b07b6064c89483fd06ae207c414841f23a625144a1934f1bc253d49fb89590d32) (q (ReplayFast.packedGroup 6 0xd44438bae84630bac16742298902440a110c6cd1a7108662fd94a88247048c5ac41fb983619bc5fa41e9a1f24414240848921de01147c74163808a4ffa07bc61701ed008e2d8802280c311b496f92ab00c2431c34d900f28fe4482091caeb2b9a2cc207bd6312a8903d65978b572b9a2ba2064cae31696573459440bf817e03242408da4819343ec2478f8c817f43b487884891f1501c606f807080fb067c89f40658eda1f72011c5b70045016e91392451c3207a487b9465216d008e02d8035028e185c07a80230686016c01a81470c2e182c2c2807d0ee6131400087dd207a00b429f910d0c4202fc46c9069022a032488180651526227c40b88b902c654943af402380b600d40a38617004603d607187dd2079008e03d805b006a051c30b860b00fa13143ee828f221a40f4735802d017e41a406491030046449c3c78593222a179c24084ef21ed008e54988a31096060487587a1222a008c2448c7b218d032673584c500f6165c28c84f7201e3f9c07b80f521b63e6c120818121d502fe735807b0b3a166488184f509de43dc2408483222a3e6c95182452b8501f630b96310759016e2db803500b61df4000840b2a6a182ca38928b2b6a0d0c3d981470b0a1d7c49688a10f361e543cf80bf00fa038c09180c9029e2a4c5b7836d206205b418784790a5201c2091cad715e2573457d40bf80b64a2c01a879f0f2a1e6c3be860b28e21c4c20595352b6a051c05f8b6f06de0db418781230d2e05b40fd85290a3e01cc2d593070b9a4f9a0fdc21500e1048e30b96310a9609e481940bfa5161e7c3ca879b0efa00042c287b306861d7c49688a1124a491430594710e2654d43d2814f0b3a16540b88169024607ec34b816d2546009c03880bf01aa147cad6850728a226ac29f8db522121b247c741fb86221cc20b6c71303c61a5c22e81fb0d19048e30b96310a9617d4727910521f2179c349852508e6018480240718cce02fc013405b8b6e1ecc01a81470b0a1db4a86800100b6038c81e879b0f2a1e7c81a9039205a1a4c38f875b125e24b442588a100e2408454986c7206248ac81440718b0a053c2ce80c9206201c423987cd00ce40a2071c0e315ce04c4596407d828e185cb18854b01fe1884819879f11b6038c8708ae72a722cb202dc76d006a051c305816d051e088431088db11be20848eb880f114a08c409185ab0b9a08d402d80d50a3e1f4c1d383b307d2053415683db0f5e2d3436f80a31771016e3058147024608d43b685ab0abe157426780012a1a09ac2c293db0e26078c34b807d0f361e5c33f867d207a43dc85b933d00b6449203ec07d014613cc10c807f225e04440f782e50d1a1e641254219828e07bc3468795043200b481e407d8cc61734a06944708921174151866700a601f403f8241225e08a424984970d3e11cc45088f90d7d08a60a3802d204240a481694b1206901f60a3828d00fa00b41148db503023f347fb80f51ee9048e262876d0f4a182c23b84790b2208d428c851712f61f4c530879b0f2a0ec41da81230cbe165c494869700c613dc34681fb0ccd08d6886903320be1e7c0c090e0846300d40a3816d051e0884262950d0eda1e94305870f268e16742ca92a30a5a4f9438687130462179c7358ddd1c96353c3cd802d0912394a118d34725461c3c31088e5111600043d981470ba613dc2778f5d050a01dc11a828d005a08c43cd8d5900d908c6029824f1b6a07bc118871d059a1a841a68aad25cd0b360c28f84851b0b347f942358f4208d2142c14f0c42239444587a5247648e40368235049e0a3414283c507d21f1446994db04322fe211ac2e506ea1e643cf8235072a086499e8cb0859b3d9407a8fc884431db4000950d24d237543e68f2f0f2a1e7c110428f8a7e330468e93fd13be33fa110c51f217a40cc8848db321c105b630b876d028e58c42a5910d206600b42fa816d0f361e7c1108279a1c2060482f4221a68e11842ce92a30d0105b672787a524d23cbc9b785250b3104de3d2825f05990326a6483ef07f22c62038c13715e900d62d88071237a03243d986170b0a1db4a8680010b6e0884b18905f221a1e543cd879f22124414870871f0d260d3c3ad892f125a212c45086c7152642f487c84792456102c5b7836d02020c3c0f7845321563f7401a8d54829317cc17040718b6e03240a4950d00e2053c30b89150b3a05b48de854b2c621f8c87c8f8f21de188424188d9167e360457b40718b6e185c10f877b07ce152c038859d036249643309306829316c40a4421f87ce06d20a6c5fd230d0526064814d0b6e54341f386170b3a05243bd854b036219840da8071260e49620a4c14d019216dc30b8119122a052406381e508a6152cb1880770aee4434147879b0f3e093a0a4c1190b3a16dca868617086246f410f854b00e2496491b800d04f20522218c91502db0464a868dd5082237ec0b6816f0f3e01343e6824e829b0324a86876d0c1a0f9c30b85b7044210c43bd96310362030429c814d08f2114c983808d01fe53f42bb879b0f3e0c3c14795d28a7319342d5443181921db42db87a50c1a185c11084312c6214e482f80ff1f1e1e7c0c190e08a734ea423c80690baa16aa218c19b0be6031c26287e484f30e1413c416d82da039213cc40b0efa0f9c0cd94ad202650cc130817102d2009a064c0c90d56) (ReplayFast.packedGroup 6 0x53600282fc81eb05bc3be83a0800b00345df80048007000c11a83be805b475c01640e3ac5a2cf2064c701283902fe58f866f162900b6a5c84c6800b0ab42db800d171600b400291bd01c602fc034807b001a0bec1ef839308560ecc1da8403260e225c8fa80f4817f038c00291bd00f6003417d802d07be0e4c21583b3076a100c0d28897062e01cc915879b293e0ca4a6280bf0191038e002846f001a0bec1ef8b7104da038c915807b000a003417d83df085646f41da83e9080a21fc0d481eb029906a6016860b266e21fc44b85370e0249cc09140e384da01ec002800d05f600b41ef860b085646f41d983b5080a069444b8317035207ac11f9451011a051c0718479206240bc81a8481019106a6125829f054213e41c6939c800b003417d83df16e200120a6c32126e50016249800d05f60f7c13681fb000a01cca4f83112475001624981fb04da003418b8069000a12dc23a860b0351001600682fb03f6124c9668069260e47d41ef826d293e1fccb18800d07be0d1c002949f2b56035401686f50cae0c4c9c983e9029a2bf218bc26d001a0bec24c41a985f60f7ca4f81a9013d07ee0fd834b245644bc18b84b70a5d0c5e897922b0c2e0c5a1a5c1fb069609b400682fb096e00341ef842b080a0fa4016941d0e0249c45b0434b84da124c00682fb005a185c2a59631200a433c87090bd05622c5c1a5849683f716dc305826d001a0bec1ef86170a9658c42158e4f080a1264ae892590baa07ec29744998f36094224bcaef148e2c5a249d5bb00190aa633282a8871b1b5c352871a868f4a54983829e86530e3474f432184c60d1a170c3212c6908d636f8a6e8453511c98241fb8db24dca0d4c7f3277d059e305927b02ce037a016c02d0559054e9b58e1c805b00343cf920302a600342db81a904520ca41ef879f08560fa41d983b116e216c43cd87950cea397401682d3034a0234037860b098a544429687010a6e49cc11a8e0703f500b60a3825304a2514491580bf05c200b4a64902d08ef060c7b243298c2e152cb188329219e0b4caa091c888db25643d783d5172d11ae322846a88630ee413095a6875b07ac98291f486c30b4c6bb43298aee48646ad948e86231fcc23542358c4223648e982350bfa4a24633866f18f108d611a8be285c32fac60680ef18210b3e0a7844c82a708a40068153071e10cc006815304520e3c1ef842b07620b363ca8e5c82a7054c156c22925f60032114c2fb001907e62ab862682a746f400689d302a505c610d81712749054e2d881f9045206a464c82350c4e09b42fe861f11b2474c305800d07be185c17d842b07660fa40a9814d038203540a7828d08f211d42a5808d0aed0a363c585aa84db0e4c00642358cde2f6a114c53d192507e60d481f90a7a305469384df199507e600686750352381c0fc8c1503f60a2446d8d6d17e507e6136861f11b2474c51e8c188353003420182fb07be1e7c215416d860204c4194400d8b62003201ac2292229008e6438a3d181100360068b45001a00d42db8023028b1884032c8db104201865d38dd31a15016e30e92231ba5008e29f8cfe801b008c00680612a1e016c03240619fe25434006c05b0046003403080658d462d82030c60b0ece1db43e587cf0d06078a006c61700461f743cf80650ece051414686170352008c3ee860d0f361e7c3ca80650b621d9c01a816d2b560034030416d8c1a16dc2d88767055a08d40fc93db0b5605b40f195f1269907e630684770a2e29843e9806303f257ea11ac60d0b621d9c2ce823527ca4d340f142ad8c1a4cdc9ce847902da078c04681f92ba50a3630b81a900460a343ee41a9806a016c01183150b0a185c2d885b701ee152cb1881a90f161e543cf879b0c424424877800121c2441446d871f0d26208415689191236248c47a8b090ec243e41a7859d20bd0ab69da91b915d10a3e1f583ed162d05161848144846b4d1c9484145a71e0402030c14500c106a622f868712ad016e2d8828f0c2e016c11a80f9079a008c1f181a92a1a1f7473580b9059a1074172920711b60ab2166c3f107d6300a156cdad184906a6a8680f903523092147c05b046a03e41e6828f04622f9a147c2350046220c41091d72bca46e40518125072207ac3ce8ec080c30f8c1c881eb078e0cdc0f1941a80b7072c11a83cd00460cd402d961d00c2236c472888b083a0b9424c406180460cd402d961d046a0f34030841d05d60a166d68ca480c3016c4418821046a5794a9f8060820b0e440f5836080c3188408295c51a69016e02d828d0045016e11a83cd00460cd4142961d00b6236c4728821111650d420e82eb1925016e0118335050a587411a83cd00c2016c20e406185d6324c1448ca480b708d444188212372475c1428023066a09ac2c286170fba03dc23e84752206018444d805b28f10a1611a8023051e0a1446d428f8b6e58c43104285904246e4092876d1e5e1d9c13cc3c703c508d611a8023006a09e4147876711b2474c14282ad05e603ec0fc87470d961352156c07b11b2474c30b82852a1a1f7473591ef179223648e98b73269e29c2147c8e5111600d40e58f1d17190a363b3876d24d23cbc073851f0e26078c34b874726de57a404742798b6e09e2142cb73147a2e3213cc023006a2eec30b854b2c622ebc5db844b0722576487742358b6e))) (q (ReplayFast.packedGroup 6 0x474c8eb80bf037e4a142fe9289189614e462841bf801a17f430f88db23ae4a1400285fd0c3e100446c91d32512312c3b9838905f206fa0ccc8db23ae13ba05fc5fd0c3e236400686170af602fc3ee8362817f17f430f88db23ae4a142fe861f11b2474c1a8894529ea378434c870101aa1eac0a8861706d64a2446f88a5032a00142c2805519ba02fc23484bd10f21c843b089250332162ca828c408af717f430f88d90c2e0dac00286fb1b2a441a2afc211049d1576a558c6486d712642a54363893203da0dfc2112a120dac0a781bf06c514b629687aa8ab34a145824557880e4b622a8d4ab189502d656b80b515d914e68db814f088d14bea558c4e8a5b053c3fb451da50a2d8a28dd28516f507261c281c889f316c469a447598362fd43218c0281eb04c495440ad844e051a006c0f5192603d400680ad0cea34ba056c0ad01ea00342fd860b000a187446d8b530b62475c4f18c5b1a4e586c60a866f0e66100cab08ccb02ce0e3caba40ad81ea003433a8d2f000a2d4c62d80ad176d045e08b83050ae90c6e7378c36815b0f642fd81932a464b5c94d80ad00b6207c412866d0dc6214418d40f5801a03d429b853d09f209acb188d9516421bec27b860b08ea57741ec8257126e250457488bb07c2371457e84032ac248c493d95351cae4bf4074947f07e642fc2cf887306a6000227cc0f50a7a0014588405787fa015a125c66f17e503d627c80f501ff02c412540f581fe0014006867501e913e607f8005186503fe00680ff09f253fc33a800518c913e607f867516c103fe00286170bf6187c46d91d709ee381c26a84030c1e04342e08b810b62558462e81670cde03fc61e838f2b6d043630f88df101e0ba4058810c89ef4a1458844f5a9562c12277d285162513b605889fa89bf4a145ec44d5a50a2f5a263d285186912de637849f9cde2e3224cc47500a9125eb168a7089271e7c86443e99bae2dd21e9c36d075210ba1dfc5b118310ece5388e21189101564a291d30c1654943d58de10bba0152086c10d07430354ab041a5834a2b6a1cfcdaf15d602d4589439b85d231921b0c1810a390d2e1f385e083f70df44ef408f811e07ea0d4c2eb035105b61e9816c86670ccc3444349833a0e6a16ec3ff05b90d1e3d38558855b0fdc1564329800a00f2190c49f073d0c5e1ee84ec84eb097c13a4313880e29420edc40703b500ee339803a862319b42bd4307879a28fa17fc3ef0b350ab60ad899685030f5c14041c987c60722147c6011bcd00362db9631001908d61f683f107de2fa20e1c3ed07e22c8a05fc3fd017d053609892ca81930f6c48b88da817f11d430591d3128a070c0e080d5029e50742ea87010f7a16aa02bc8ef24e20354064400d80ae053405f8235001a0a3c10c93b70d3217f430f88d923a64a2446d91d70b0a16c41568a2519225614a3c86d10e761c7c2bd9622855b08649db869907de17f430f88d923a607040a888e5111611c494488db23ae06542c283cf2b0a51e437086e70e3e1d8449283070aa20754439428f87de17f430f88e5111611c446c91d32512236c8eb8c9518fe31c418494ab28f256bc61a873306ea3972006cbe117d217eca55800d179508d664380bf868e02fa0b7d47903d60e4418483e31e9902fe05f8e07168905360a6816f0bfa0fbc11a861f11b2236c47291d323ae222c0e0814f1b4611c470883cf2b0a1eb417286df0e660a3c63b8a7518d10a3e23894ab051e29d4637428f855a35ec6144235829a05bc2fe861f11ca222c1f7847111b2474c6d181c1029e1db493a8195046a102c70883cf2b5e0abc43e837504db0bfc1b642358c3e239444588db06520c841368a7082df015c60a805717ce053402b816e83230fb4188416f87da05bc1888bd682df05bc310927d250d05be1f682e5079e188446d88e523ae222cac287ad08e21b7c3998d7b17e505366438057029a30241fc85fd0c3e23648e981c1029e16c453a85fd0c3e236c8eb865d1971053605f85fd0c3e23648e9928919c902fe60480578b0a0534002834900ae02fc1a180f502de17ec9db82190c3e48840c8416f992a48bc61a40f596022c741898b22817f08d41478b230bf60c5a02bc349000a0534307841100ae0d0c0b78d9b251651c43be80f501aa0cd4ae395b30a5237ec3ca80bf011e42048b4916d22de459c348871f0d26122444a4349829a0d1e1f68005046a27f46ca82de865312a46cc8c488643270c656424ba9564a1437685c529250536002824b029a17ec19094ab046a2d02190c005046a2c1a0a6c14d168d0c5e0028235162e2c041bd83cb0a350c4e2fd94aa86230b9c6dc42ad88e2366463342a987c600b2146cd9914e109b61f183ed079a106c940837505ca00b2125d53500af015c6ea42358c2e001412581fb0469092e002808f0c2e08d617e8ba5219d07ee64381a985d2313a0d2ce21160105366448c5129fe341a047c9fd05da30ca02bc5b703f6053402b80050c2e152cb1881a9046a001437d86170fba039c9b7808f0b0a1e6c0d2405780ae07ec0a6860b000a185c2a59631035217542bb8db70519015e30b805683f707ec28c8475029a001430b96310fba06a41a48235a4de0d820fdc4750c2e152c0a6847908ea0014b1881a90aee523c90c41e9879e052a0d4c6fb145236548b541a5a20a441c87c81e90551) (q (ReplayFast.packedGroup 6 0x694006803d0a7a0a3c01c823117e23092118c0c907ce02fc0d2800d007a14f431088e51116236c45f80390462383478e816f193508c605f81a50a7a1884472888b007208c41be867a846302fc01c800d034a00f429e828f0c422394445823101920e541758c7103f602dc64d423197ea08d4238421986f607a20d2c03916c105be184838303d60cdcabe8e5c819300e406440f785ca096201cc0bf001a03dc0d2853d051200f41478219093a23943ac888b046205bc01c8bcd1e3a30a41c8828911b6475c29e93b70e02003401e83f1250651e41728733252629e40bc8db0807302fc07b81a502de14f424e803904321d3426b416f8512236c410943502de2394445828c82df05bc1444231817e069414488db104250d4006803d0a7a08643ac874d093a0a3c07b82a516f62d8c1848409070a0c4c6d587c30af22ddc10081650512239444588d910aa0fc411882eb073215cc15f42a5817e069414488db104250d4472888b11b22514006803d0a7a08643ac82a509423c740e58b84854b02fc0d2828911b62084a1a80f70072105430b87dd1cda39ac8f78b8c834b03dc05f84a7098236b40d282a51b5a236c8eb92851b5a236446383f124e21c046ab874d07862bb41c2885f0af22c340a78165184e11a41848613073d06966d688db1042355c3ac81a5160a388456f41a59b5a239444588db1042355c3a684e309520c4c0d244e39b5a23944458d570e9a0fc420a8ad9079a10741898a2889af0c4c61944c1801a2d6a0c8c19116fd129e07b86a3017d125e26b857884b3475c1e794790f5e129c0a5416f91b6475c0b740f7817e096429e800d007a08643aa874f082a185c07b4259817e1054006861716b6355c3a7875501ef1f746d688e511161a5446d91d71aae1d341f885fb0c2e0f3c10387ad1492052c37086e70e660dd429387a312321b3c7528740817f02fc07b8d18812b028c260825901b2025207bc0f7001a02fc689846d968a14f4297443186120e0c62681271b950e7e62682cb01be55da07bc00d017e00f407b8b45051223644a28dc7073e33941f3819b070a0c249c6938f0b3610249c9809b24be50cc03b816508a6282476e808b12d10e7e00680bf007a2d1414488d9128a371c67280f7001a02fc01e839f0b35001e32c800704e90e7e65c80b7028b12fc68540b7881202da07bc0bf168a14f430b87dd01ee16f40a2433187c606661c284e2817f003405f803d0bf20cc40cc853d0ab90666198800d007a17e40cc861c8663032419881bf88060bec0df433186e2068c24b8c24819300345b0853d01920e7c1988bc3170617e4a554331807a28846cf40c996c20ca429e85f90c36236c41094c1179100de01b8568817f02fc06442a591b2236c4a291d71b8e15620bec759119902fe006817d054a02fc0e5803d080614f42fd861d11b225146e383e129560cc41c78c332c4a03a43a68613061215e4ab08c4d0773039c09343318a7a17eca558c3d041612fc62e40bf854a003401e85fb017d07ce0f9809a854b003401e85fb0c3a23644a28dc706e203a20bec00d0bf6187446d91d709ee00f42fd861d11b225146e383c301d22bf430981cb07fe5584198927b01ce2d5c04384bf295a2cba064c0c90bf6187446d91d702fa14f4490928515b105f62cf85fb0c3a23644a28dc7019205f42e094ab170105f630e88db104213d4a5583630c5a2b62064c59f02fa14f40648ae882fb167c2fd861911b225146e3817d16761704538417d87be3b142cf83b90b3a1704152838907be100c0ce8309271e4e4c04d86f50af205ac0b282fb02fa3b742188f3514110a965c683890bf6186446f880f11b6475c46c894507be100c1fd96250f762e5c236874d097e1b7c5dd85bd05f60a945d780a3010a0ad21dcc3df0bf6186446d8ae91ba20e242718b2e854b0a9415183b904c207b4093836c8b3f003401e459d801a00f41e18b730b822bf22cdcc09078634422c9d285186513a6274880a8b231d646c6457ba50a317a05fc3c3017e187227ecbc12bba317a250c3c31b8e2d9a1e1c3fd0bed076e3aa85da819303246cf41c987f217da0d5c3f101720f3c9c083550356256205cc88109422b3a02bc0b907860722006c00d2a1a015c2c881db0af600141e784fd0bf634ba27ec4fd24fd15ee1f883eb19dd13f60a5837b0b35076e27e86170fba001437d800d0b2605a42c8911d13e60df45f2417186fa15ea0b4c773080e066c1f2838503b60c243b3863302e21c5c031816901fa55fcaa9802706720994199459b966e0bb4621450d87de14322c9c59100ae164c572800516fa00342cd81cb16d9166e2fe96410d09164e02b8591001a0d840e585928b2b0bb462d4593800a2be45e9818707e20fac60b95b517f50d861e685fd07de18740a583612991164627e80571a09162e7378cb28af70dec65345398796143227ec00d039613f433a80571a5d13f60068057055617ec0028c151532316c27e861c89df2b947378b2a897b329c7378b9a870f2db47378bec86370c6c5be436b86f218da02bc00d0396015a1b1cad91cde2c0a138c38704e106fe1c98a4e81ff1bb45eb405780ae5434006405780ae03fc29e8afc81ff015c00281bf17b203fc57f41bf800a17ec30f80bf91b6475c26a4057817e14dc29e8b6100ae58c205fc5fd000a003430f88d911b6) (ReplayFast.packedGroup 6 0x7bc0118d04800f07bc0648113034a008c006803d1b3e236c47291d711163414ac2823101820df400389f281831b7c1ca82e5018216546ca40c18c2a066c1f3813723f60c3c0604231999611c4105c3ed192504fe17695f48193003401181a5022634a409f8d9f11b2474c064411380462edc0068023034a07bc6948d9f0226236c1988d0511ca222c62d84a91926080e3b78312822700340118d291b3e236c4108e6f1995032660a960d1a0900961c28309033a03240128263271e1d0c08941efaa2a069601181a51a5d07161fb8590834b080c011800d1a52367c46c89451b8e06940e280e90046367c46d91d711ca222c2fd8d0507e20f3c93f8d57029651e434a874d06ea1ccc0f78cca838b069400680231a52367c46c89451b8e03a40d2820300460034694840307c2367c46d91d7033a2a641058ccb1c1a0e041848d2706e2316c1ec961b040e1ccc39d87350dc63674aba833914f2049419981cd1926113c0e2420b88060f8425f820b1a4d06960068023040634a46cf88d9128a371c46d823119da475c6828bb7079e35c40d294791996316c11ac733006d08c600680231a52367c46c89451b8e33b4011800d1a52367c46d88210bf62edc02d8e6f1b9e349c665812508a9080e011859f078630520becdc702b605f20f7c3e5082a066c20483090af200dca6394810672049c199826516163c741768c2c839b153c6cf88db117e15a446e881b11b2231cb12874d0eaa50cc2a9814f1142309c5068188834b0fc42fd927f1b5a081c46d88211c4d06462c58ba2831b0df41e48416831705ec637414587ba529209dc15b02b22fda07ac5fd01e904a60ad875923e103de10d931e817f1cfcaa84039824a1b7201bc3e3033a10241c28309298e520419c9393271e0ccc04d84968047003405f8023110622248eb88bb1b3e15ea011c039004600dc0d180f7004602fc006803d1b3e236c8eb841501d64a1c2c940bf801a02fc44488bb01db367c01e40bf8072008c01b80ed2592068c3d2828d017e02dc0868c9903f631ba060c0c10176049c0e6410d8f4a0d2a05fc1a3051a02fc94340ed806e068c0118039001a00f42fc861d11b223948e9888b2c1a03b407bcf11051903b65f38f1d15f903ae0478a28817f0fb4175847106962cba01bc037004600e400683cf01d603b42fc861d11b2236c47291d323ae222cb06851d1dda146c3b78f2f0e3202fc2548b8081db0f3c0c88b8916fe4a144a1888b1dda3c445ce40eb806e008c1e78039001a13f46cf88db11ca20848eb888b1c4246e4a9f8125046a3bb41d98c5d0ede1d2483a83c7020102fe9428b76806f00e4011859f0bf2187446c88db11ca474c8eb888b2c1a51e46cc8733006e02fc07592c9019231f205fc61d11b6239444583ed01ee4a1a01bc5f90c3a236c8eb94790e6623944458d9911b2474cb0688bf104202fc96484b707da4a1c23882e5172e32b441380370ede07bc669843b1e5d03ae4108b73286a2bf2064c19d004a0e140f59304812b1d2436e408387da11c2011c00d004600f404182588047020c01c8023034a003414a86150a7a00f42fc861b11b620848eb94df0a7a164c08694c11701020e01c81a5004608c419485f90a7a186c46c88c705120034064808308223804389870d01d2056c04a83911b0e03ac3a6874723e203b204ac0e902b61c34389809523e21e7c3ca80ed81da342a04ac3e725921f3430a8411033a03a40ad81eb072202541308ab7291252cc0134095ab8e41fc1a6908481070f9c96483290a7a17e430d88dd1036236c8eb88d910d6239430a8411033a1e94147874d1e5e05142f88de5076e266c0a785f1190e03a465c83f306f20c043a983d506b206340c5813b0f5a1ebc041812903721cf4370809504050a3e29e85f90c3623644358c871972046c07440c985120ca42fc853d0c36236c4108615082206743d280c924d24dbca5983e301ce2adc5b5801303d60e441d5428986521e9414480b7069605160a28cb885131dac19485f90a7a186c46d882101920e1418482cc8237056c08d426184c200947fc4023834a0a2401c859f284e14f42fc861b11b2474c0114289846214f401c800d007a17e430d88db23ae135429e85f90c36236c8eb88d923a64b8ca6f859283b31e4453241a583b206940068d1104b317e423641d983b20694006825905122d6c2fc861d11b6475cb04428980720a5401c800d16b617e430e88db23ae576ca6f81a684b306940068b5b0bf2187446d882123ae4a141b142359cde27cc4ac41a5834a2d140ecc317007106960d28039001a08c411a83e71a2217e430e88dd10362ccc593815b2c5a0dac57a8b43082218540ec42359a2217e430e88db10420322118cbc70071069e0e48b20834b2d14a8a8038819332e47378ba6806f064c2a781a7026600da05fcb731cde2fca01cc00d017e00e40d2853d007a18842fc88e5111608c4064823506f6154211ac39505da366462540c9846202fc0d2800d007a14f431088e51116236c8eb828f0192066c01c8235080e0a2418483e50e2e137c12c8375086209942ab808b01fa0ce2144c0bf00720a241be8cde851302fc01c81a50a7a1884472888b046209661ca82ed18c908d611880bf034a14f431088e51116236c8eb80391e3a131a118c0bf034a14f431088e5111603240d1828d017e))))) (q (q (q (ReplayFast.packedGroup 6 0x1854a59802502f2046419485f9012a019430e401985fa03ac00c926901ce4dbc0a490db010e019c003408786860e1404390c903e200a41bf90a310e24914385809d8f2a435a033c4c508221854a59936f0f4a297c0bc85cd06160464700873104f1006693484110b0a003415280190ece1db40b384cf0f9a078c294851f000211740fe90b9219a433c86590a30d42019c239847f02a5026630a84110f4a0264002810d000e0f940ce930b098a17cc063877b1da2179c09c830d01be158407286490e8654ec99b92510a160a2c9844099800e073430a819d013a17cc26283e50f4a29d41c2901303ae217c2bf9305013255b4a23409d8c2a06740e6809d02820d1c13c8e00813b1854262819d0f4a17cc2f3930b07ca104418683c5051e266c072809d027203d2147c1211ff242ec2b041cd88221e940ce800d086e4c2c26285f30b32039206ccdc719c90186030814901b1045e05180ab014a50a40138053022d03ce1fd92710e0658943a787330e76531c09281cc81b303640798ba7000e17cc98586170fba0a3c0188005086e0bf40758edb07f606749388701098a037c47e428fa61607141fd962524e229c43a6870108120e142ec857907720b2a079cd1901b3100c00380f301b109be0948b5681b309bc1478ae9066a001c0ce80050b0a0fec2fd861d11b2236c4a291d70f7228e453889b717021d5c3a887010e0610fc17483d92c360bcc5dd82070cda2ebc2a180850a7e1a4415980d901b602ac08b428f84de0fec2fd8007071e0f74201861d11b2236c4a2885523ae1ee451c828f0e9a1c0418485d9044e059410082cb01aa037c215948105ca1ccc98b42cb898a184c29893e50a8a57e2137c007080603cc5e441b78be650ec13781b6858b178c77b42c19a1616c46884111810a14fc088406180c20692134c5fb0c3a236c4109533298209a215fc5410aca155426190a684d317ec30e88db23ae49c40c983db040e1eb441f85ca80c30524134806104d200f46cf88db1042475c140845b18c90a06a918b6080c30a042fd81a3007a589430e875911b6208403083dd1042374c0cc8cf08503158c1fd85fb032600f493896250c3a1c0c382874f11b6475c1ed82070f5a20fc2ef4269833a10fc117c00504d231941348b61000a068c1cd92d70502548ca9987331a3234d436f88230b8604cc11788c10ad214dc29f8449071e3494283932d08dd09a600285fb04d2016c62e42698bf61874a9988db104209a45ab42b185ce2e02152c38305c50a3e5388dc71781038616082c503a60382146c2fd01d6436a144c3f1030d0a0612b828084c7049439986dc846b0fb49b04205847e0cf20a4c1490c2e001c11a8b2118de0e1419a82050062009453a8d670bf2367c619816500ee236ca9988bf23ae2e34ac2947910be0f942f982cb017a1b7c3998c9904c6531a11ac3cf0c2e0fb41448b2f066a00c42fc8d9f11b649fc8eb89fd046a51e2144c3ed0c2e0bac78e88811112215445d8d9f1b5a00c419483351b36183c61e8cdf01aa075c380932e840b001c2678617070a0c2419a80311b3e236c41088bf23ae5614a3c86df0e6619b401b820507e230d4a918dab171e217c1f2930b0be629e45ee8c9b298e02f4131c4c90a9e04947d5850a840b17e41e7927f2bfa0bb46c6927113f21d543a784aa8293052459d8a7118fa3c742108889189222ec6cf83288293001c13184150c2e0fac1bd8d9904322214018832910360bf407582890f661e9420887cd0eda08145908c33030e2e3421b930b02920394647825b829e57aa102cd9907d60dec74389a50cda086444183cf07223ae48a69161107e08141a9871f0fbe096c2804289882a086419480eb05fa0dec30b87dd0722458a10cc5f907d60862131ccad082a185c14487dd19be31bc5978263038a0bac19482fd1db50a263d2826387d60f3c30b8c6f165e0bac003837b0832220c44488211176367c0188329187a548c5cb8621029214fc66041bd832a055c26581bd05620abc43640e180be13a407041298bfe04a2121c949105a090a130c3a91be1075e20591b483ab07540eb887284b349b4269887682e329a40b841018ede0402118d23f2b5d082e0f591f5075a23441d541ef8b8e518c20941d99b82181c93b87a5033617b421293af0a2254620b8c7d501a6267c2f6817083231f54a8741718c2a10443d292690a4a297a09bc3790b71001e30b800d000e00c207ac0d30d163cba003c0c1000e367c472888b0046366468240078046001c67640c181820c5c0d240c1801a00f42fc8007004603d40608ca719660f3c09b40c1807a33b40ad8379018218e444488bb1b3d030601e80c11682367c46e881b2bd616f467d40f58192069414a800d007a001c0d2802302ee044c07a87d702e20de40ec908682e32fec59b89e329be31da064c0c90046001c0d2800d0c2e00c46cf88db11ca208444584ef02e2064493480f1046105c66cf88db104217e40b88b932a662f1c18d41719b3e237440d8aa91736056c32183792bd62ecc2de8baa826f05c4221411382b605645fd40f5994e58b45f640c9800e008c00680c91b3e236c41083872c5a12f2064cceb176a304c07a8cc68183340c65984bf1a01001e00681ef034a044c0648007007a17e41f287a51dba008c060876f1ace009479782d101d60f3c105927e8183) (ReplayFast.packedGroup 6 0x2660298007237a0c54016805305ea038c029800502ee0ca418a802d093602543d2840f2642001c1f1825f242e028c0628a350e2a02640ac8e0920d244ac53587950f3e1a5c6bc40999b3e236c41080992bca08645b34099a40e2da204ac053062a00b424d86170fba4fc430b8315005a014c24d87dd01c6026404a858502b205dc834409981c6026404ac32900a5016e0ca861d11b2474c46d83fd24e236341a887ab107e1b4434c874f0b0e159485380930985014e003805b228604e4029930b07ca066c0d18315005a58b4538840706120e1438b80fd022e0ce41328027043607cc2ec405380b60f940cd80e3062a00b404a8e0d228604946048c19079e02740a98c1d0c3a086446d80e9117e101c18483850ad61ccc08b8265025a086ca6985d9029e1d34029409d81c60c54016816918020decb24950d1849025602d930b01c60c540168bd7013a30746cf88d9118e02540738098813b0f6407189ed062a00b415586750b6205a46128c19180217ec30e820707ee236c37192711b1a475c34c961b0622242204ac5f908020e3c1f2819b0612217c38b8c1901fa367408b8a7909b60994013874d0256534a02dc095062a00b402d809d014e2f045d383ef0bed029e1b08d11078658b468c820319c90276071805b02a6027202dc095062a00b4053805b174e05240a1405b8bfa16141b0805b0581029e0718315005a543405341538bf200f204ac0e3062e0f740a9809502f22f2469d8d9f2c5a236c0cc8cf882f30f0c5e0843d2c5a33ca04acb73183a367c04a809882a7038c18b80a70bfa054c5e4805b09f1054e0718317014e0ff40a9962d29920b3c538415381c60c5c053843d0b6217f402d962d19e105263b98312828717f41b083ef14e214e45c0412f898a06b208bc3090aae022c19c410f8f3e28da073c7d701cd04363cb833c81eb060423b40f38d4e1ae2073c3dd29d1038e18a81cb0059038632486450efd032609292ca80a717e446c88c723e23062016c05300ce0724016801900ce014c064951506120e3c1ee858501c2115442f84db0e9a367cb1283e911b50386a8a830907fe001c1c783dd0b0a367c46d8dd701c22dcc184838f271e0ffc1ee819b0ef64e4c04d84da81c330646128d9f11b6475c4f68bd701e6586a064c02d0032014c18b8098817b1e943088532813330040e28c2480cb41a482c842920ad00b602980670032019404c808703920fb46cf88e511164a1c5b982e50059026604381c91b3e14545b44087a37a001a032c05300ce00640e480871b3e239444592871811008e267802280a700f404c805300ca019a059c2e9265d01962d884150cea003411784c50c1600141fc85fd13c623bc30e94c901aa23640a7846f00f62ba40cd85f3243a019403e80bd01c611e4a92409980a6019c00c8098814f30942fd8b7300b60efa04cc675071e001404c8c250bf6027657e8bd72a662dca04cc00d0be64c2c2d88c250bf6001400696251ae618744f68afd17ae306434c87010e06236c46f82e907b2475c40782070c16131417987ad0dbe1ba403d8c0f0e661c7c188854300fa14fc0428925056a043c3b080a301aa08a408b402d87c60f3c46d88e5025e00b2029c0670032014c6888c1d079e0fb4b1694c9088a33cc0a78a751a75014e006801900ce026404e80530652029c1b082b0814f17f411a40538032014c033409d8132014c5b985b118320fb4516813306ea0dec4e393191802021c3998ebc80a7026400289fd000a16c402940999812278c5a240538c2e0bf404c80530fb902660028f4680a71db400087b307ca17cc0da86ff025a014c23c90cd0d3e11cc44f88b90eb61c7c04e408798120b9c5eb406798de0064033831717ce58b42fe861d11b2474c65283fd1b1a1eac3a6814f044e31f2033c01900ce2f9c0438c86812b066446d408786c22e32033c00700ce185c8de80eb2acd019e00c80070be646f470686ff01d60bf40a18be700a6436c3d9962d0f361e543c590d121ae0004349871f0eba24bc425820f217201dc53a8c7c80cb03541ee83ff06120b741138d8f058a1de42d0887f263a1b6c5024019803231bc0328019010e0694590801f071e0f7404a80050652019c46d88bf01320bec0164099971e07145c280370e9205bc5c34095833a185c5c6828511b62084a918c350332025461481c50061025646d88212a4630d42fd805b087e30ba043c31700c9019e6cf8c9e80cb00640a48c8680c3085c2ec40258046332a00cc02500c22f1c00c8149197100960308615003205240dd8065004a2c0c5938add04ae0f5c33a945b0fae064c5ad8b2501a6367c1f9870111b2236c3ef88551042475c182961912b2029c059827701c1009600c814900c2019430b80c9010e367c46d882123ae019c3998b972a4658f46e78b4d12b230e409280a30dbe0092043c0310cea32e2032c2951971018600c806100ca0ca4597808719bd01968de81a480c300640a48cb9034a007c0308019029232e430980648057094401592a280c3185c2db80311b3e236c4108b2f00c2021e1fd8d732c4a1c0c3a7870504d22e5a033d61b27ee2de2032ccc100ca2cbc042806707421a42033c2e91879019629f8b2e803f184c1f088c5003e5582030cc3f05022e6200cc061062e0062012c3490b0500660308149003202649b780050822)) (q (ReplayFast.packedGroup 6 0xfc43204049802200140d2801f004a17ec00d80191632070c32040258092006e00d8dad0189006e00281a50022067406d843f01b2007c30980c501ca008c1fd85fb0032236446d88df128a20848eb880f0f761ee473789b717821c14381874f07aa1ebc3d680250dbe19b400d82e9025e01ec5d7924f0a7e04442a68081015602942c08575032e429a06dc0c51b5a004400281a501b2007c00c88db104239bc06d40d98022031400c80d90bf6187446d88e51042222c73780ec81b303142fd861d000a069400880e5018a006446c88db11ca251444586950202067421f803d23ae131430983fb0032001430b80d9016e06a417e8c4f07a21f7476d8ed90f5a15c49cc831d2081040606280110032239444586950151039600281a5018a17ec008801901ca007c57480f3aa6239ba076c695174d039606283fb0bf6004400c8641168900961ea83fb11b2236c4a291d70f7600943dc40c5802200643378005034a0674062803d087e34d2062c0050022031400c8aa9179103160088005034a007c00880190cde021c00281a5033a10fc01e85f904063462060c0051a3102f60028bc8810f001469a4071800a337a033c00515fe2fd4737866f1552208460d8c1f11b616bc4438c10805b1b4431d400d887e0032008c0050022019c0388087017a2dcc0168bf315520ca460e8bd70b5e06d460740bd8bde133c0028c2517ce0fec2fd89ed033610fc0168c1d17e6367c1ea820311b6237c46e8d731b1a081c60491d7101e206c38287030e9e1b7c1f087ad025e1cf400d8c0f0a4e14fc04288ff056a1bbc0518277015602940dc8081024a15d40aa8188810f004460c802d049501c6008820e80cf2bf4008c053002201c40438a2f07860ca464f8c3300ce07c429f85af191d019e03880670cde326204ec0670cde320a043c04900e3278c008cb2f00222d6c33785b116ad00461e180108093001465240258e9e1d5438187ad0f5e1cf4196401196c200160298049000a004401280712b022fca038c3ef0bee0272024c005018232e2008c005003200b45f9802d000a019c00883ed032a17f41b083cf0392143466b8a710eda102c30e81e92c2a41cca6488bb06ea0abc0a7826d074900460028019034d0016038837d010e4dbc0a785b9010e072c060808700e20df4002832901d60bf408790c8800b001c0438411000a0304262926926de18540ce87a50b0a036c2f781cd06920d1c52f8101264a1d1428f80bd2abe031402481e52b1203ac00840db8cde2eea043c071010e0d84554954b0652036c57e408781ca01c400280870139039603880c101ca0d84554954b06522f3a072c07106fa00140608087065203ac14682fd0925021e4238b7280e3021c0388aa90139021e00280c1000e0c543d28071155204c401e832901d60bf471d9555205501c60608ba7000b021c002807101da0df433780f301ca0252079c11b072a222445d88871b3e00f42db8d1c81db19bc5ab809500e2021c002837d01cb001c0608d9f11ca222c1ca958101d5031e2fc83c9000e0df46cf877b018e07a446d88e5024a0e7443291d711160c9c3d7839503c21b7c17282a281b70bb45eb400580e2021c002800701b62bf40cd87a5112e00f45eb82ed06fa57d46cf40db80e2211c04ac5b1007900160608095000a01c4a8680eb05fa436c3cf837d2191025601e85f900e20f240958c19012a33c47888152817b147c94c407180e203042d880a98cde342a038c1790be2030401e80db168a0f540038d9f098a56041a4807111b6237c07591d7101e1ebc36f812f0a1633fc051811080e30d24ac0861503360d1c05e84c50be2104406380b71bca142c3e6807101ca1bcc378869700f202a40f180f281b703b42d880c1035a069c2d38f110e9a036c60441a781822d1460489e3190d03b607685f3033603043d287b3098a05e43b6950d000a03ac17e800121b61e543cf879b0b32165c86b90c921a2415c866871f069e1a4c9c58a9282f300f4060817881db069c00680ec834f236c8eb80c10cb9046e5ab82ed18b90306a6f80c081b712e407440c1838a036c00c80c10c2a007c5548d9f11b221ac3eb876b193a1d345c6811b14e1036e01681a700ce19d401e822f13c62fca040c08101b61a420d3cbc70cea00f40d38d9f11b221ac55487d7080a08a45f38b730c22545c3e7823501d108a66cf95170451069e0d38afc846b1d3408d422f83922bc2114c8d911b6474c4108ed514e2548c6244227ac0a523a035c06b02e9086eacc962684330ea4b0b420f80463052101c37d07da07a20fec5f90c3a23944458aa907861a545b4417d8bfe05f20e6c613039902f62f780bc836f0f840db41f380ce31b2016c315005907c630184fe83af182c32a41cd833a0e5a0e2c675007906d65b98afd184a14fc2fd952e835b17e42fe8c0482f304ac685416186e64a12096c5fb0259054e5ab82831931052e3698707109a24420a4c74d02871c041ba82e504f504b61f8814a812b0ddc04a412b9ade367a08bcdc7237e18e207ed535007903de0e58018817b067c2ad80bc81cf118c0cc40e385d21372053c3ef079617f430e93390296029c22088d8814f0f2c2fe861d0d3a29c204ed50d0079026627694bd17a502560b082fe80a7014c18a802d012a00143d283e301c6026418491ef1cd629d46b380f70675) (q (ReplayFast.packedGroup 6 0x374c40f88230b7e231c40d8cc102520214656818908124e4203ecb2f00da2fcc01587d501a61dac20887a5012a18249b794b32b9e046403e8b97026616fc56a8cc1010a3d9203ec6090bda0c0c288824680db01f45cb809719720fbc04a8cd700da334c049c60102b20a9a036c02b00da025c3ea8cdf00fa025466b860119720fbc5cb8a490ac605646c99417105a20cc8eb894d12b24fdca6786d10e3e19b40ed406d80560294597809719720fbc03e8b9701ee337c04985c71e0a3b5406a8cad01f201b461e40f984ea31ba049c097105a208465c807d172e00aca9f809281ef18045978097197201f45cb802b0c0e03dc4168821286a332c9a9807d172e20b441094351996151c01540f7965e4c8c0c54097812e2cba002c005058503ce002920081e300145a840ef800a2e7a076c005195503960028b5481b7001466840d9800a32da06bc005161d031e0028c62818b00145ca40c3800a34aa060c005178902f60028cf48167001469640ab800a2d7a054c0051a45025e0028cdb012e337c93b87010fb202a41488c3c815301f45cb9523103e21540bd8c6f07f2037405940978c0601f45cb809719a604cc6e7881f23a617443d5934f2646335c0a78cad088e31ba053d28f292e028c092810905ca10cc1ba818e80fb001466d85b500fa335a049c5bb19a501f6049807d19be518465680a729c232e2053c07d19be0ff46c98833129a029c6f04093800a01f466f83fd19b6024c66b8d93106625343ed8de11972029e3a680a681272cbc03e8cdf012632e41e786d513b231bc65687730a5a029e03e8cdf079e27646568b2f0daa31bc8e9883311022534a6895af028653d2052c5b519ad02761bd815707de0bac06e82d480fb2cbc0028cdb03b232e45348cad06f6055c1e783ef00fa335c0c88c6f05d60374778407d800a025c6698cdb03b232e45348cad06f61f541e783ef003210d4637874d00f9025e00285bb19b5025600285b519b5024e00287db19b5023e047840707ce097c0cd85c905ea532c108838b044203ea047c211011e0a6417a827501260e2c1244093812e5702047c2f5299609d4108825f012e356c90692f12b8206cc0f693bf0cf20932043c569295e159a031c7a70f52018a040c3cd27a254fa03ec40f28ed01c6037847a80db17fc1f88193017257748e989450f560d446f094f50eaa161c43c80930295019e00283ae80b70f9c5048453053d015600287be80a7001408f4049800a084a01dc0051a7900ae0028cda804b00146104023800a328200dc00516b9006617583ed20de4b8a008c0051a6500360028d14800f0e8c002c053000e00442fd801900760014a998c3c800b00640118007001a00142fd801907b600942e0802b187a0ca430e820711b6475c9fb866d00b6072c5f9400580360014003800d16622e6465d80f903962fd201dc007165d00ae1448cb8804b001c593836101ee2bc200cc00700362e5a008c071000f00942fd80f3000e025400880250bf6187446c89450036371c1e1801916cd00960038025010100460038011004b2aa404a4023801a01541944011800e004401180948023004417c800c8047004400380810bf618741e1802311b2231c4a283890bf600342038211239a09c43a6814f06ca0b5c2c787010a9a0b6c13385bd00da00aa011c01b16e5004601280110bf603ca008c02500220094024801b0bf60f540038563040e187446d91d70f5a1cf439b807d007a008ca9a8b68804b02040128aa9065200f401d953501f2019a012c005168e009455480fc8103006c05e407d803600340e581fc8093006c0088ae0804b00141b08afe800f001c2fd80f30036001c0778bba800f0094003801b001a00140918049155200f40798e6f0bfa208446d86210a7e11d4ac189bc804b00942fd861d11b62084737801b177603bc012c049001a2aa401e80f30bfa563c012405585ee0f7c2708d9e8093006c002866f177900461f883c90bf60044006403b803600145d48b4718a254cc00680050396302a00dc0190036014c00281a5007646f40248c3d05da571466f403b8036014c038803b00a6006c5f9403b8bf6006c02983c3007a32e430e803b11b10126029801b000a06948de80710346003457880a71605009600280488037009400281a5033610fc00d837d007a17e402a83f103d101562fc801b06fa00145b080c70c3a04fc63240498cde306a012c0250bf6020400d40258cde021a011c5fb0c3a23644a291d3004606541fe83510f5653d46f081d501ae054434c86d1057d006e00d80248077182c00281a5098a17cc24c805500f611e403e85a8804b00140d2819b0152009421f8d10804b00942fd800d000a06941ea82070dbe187405488d9118e252c1e18c0903361314097807b01e2184c6d89557249e0d1c0a7854d0b1a11a429a80fb08b25034061820919c90096060801b83fe003200cc1cb001900460968d5724fe0524938400d804a17ec006801b0022006430e88db1042127a006c005034a131401180250022184c00d8019033a185c00f8049013a003401e894b0fba029404782fd1db60d5c2b8856f22ca41048ba803b06460c9444791632266477c111823d0476453c8b988eb1f4102960088005034a007c0ce800d007a006c00c80b7018e31ca04ec011000a069400f80250bf6006c00c809d0103) (ReplayFast.packedGroup 6 0x34a40318c9300722edc01980c30daa037c60a40198066018c64982eb07da024469480c300722edc1be83c9031a00644428c15103618240b88d2f129633b420485bf24f6096c68d406380c6023c69780911a52211ca30802b094633b2047c0c300722edc1e780911a5229a40b88ced182a180428640638396305201cc091018634a40478039182a0fbc0498062811f34a401980c30faa023a01ccd29006600e4047cd2f07e235c4015818718b60e4404d82e505d60aa41058c931292023c6e38cec813735c4015803307e2061c62d83e31a520f3420e950311061d640cc8cec807334a40618a691b0e33b43a683eb02b600e414d802a8073030c5348ced00660dec4788c5b079a34a40ad96451a4e1d2401c8806812316d406140638b76349a02ec5b51a5100de0158135177500ce00d80371106475c019802b299a0242019c0371106475c00d805d09ee2d4c01989cb15d100ce00d803303a22bf202ec037110600cc57e801b07c6017459d822503322ba202ec037110225140198afd00360174574817116c2371c2788b5a80bb01745a283eb00c600dc4418821060e098c6e74063806e220c8eb882100ba2d14031845b15d1018e0198afd00360894031403780ba2d1400d803716c229a46cc8b3a806f01745a283cf07e2106c01b806386f62cea01bc05d168a0f3c1f8841b06ea5344172803315fa006c238802b044a0cd45748b5b0bfe00dc3a687b91292251415480b9162100de184840924be0c4c10b80eb006e4e3c031405d813600ac0198afd00361f6c2dd8b5700ba2ceca52953507be2d6c5888b490a92593a02ec09b0056006c0198afd0b762d5c39f800915d205b443488b1017e017204dc03315fa035400d4033806603c45ad809b108e2d1204dc0f116b61804019801b01362d846e0874d0972039a04dc0f116b600cc1fe809b2c562ba204dc0f116b600cc00d894b1676015e1f0832e806700ac00d80570066056402ec5b516b5015e0dd801b1676015c5b087d501e205dc02e405780ae2d141e789d880bb01745ad403380ae2d141c2803280bb0564834405780ba053c1c7801b0fb606ec18b805701e22d845ad81770f560ffc26d8d9d08aa20b4a6e873316ae22fca948ae880bb0c5c5b083fd0c060e3c00d87db00ba1eac078882f16b61fc404d8ae929ba525c1ff814104de2cea04dc01b259604cc048c5bb16ad01760ab8159167611345ad40578e9a053c0dd831716c20ff4301801b071e1f6c0788b5b02ee10d41ff8b5729ba11540648ae88067015c5b087ab23a6220441691d7117e105402e8b5b0066534457483e510be2d5c251816f01d5017620a830900660f3ca688ae902d24d2c075405794d2006a019c033168a10f459d946101e200f2019c3db131a0fbc04d8057083a4dc416f8881110619b48e9894510422d346e7803301ca2d8430187b929ea1eac1a886990e3e1b4402e811501221482072c3ef07b6026c02b841d1102474c00d80e516b63b54073ca69167503961ed841d1106208400d85ad2a7e2d5a04dd5cd01362d5a051c5ad0079015e1ed802b00ae20848eb8b4d1b9e4fdc3d780a304ee049439986df215a2c4202bc3ef01ca0f6c00d882d1106039c0e0805716c203c4534943680af105402b40f18b6a006a073c6030c022d8401e928b1dda2cea072c01b01ca1f545b040e587b6006c4c683fd0fb62d1404d8b572b9a00ac02b841d05be220444180e523a625144108b3b0f560d44a7a8b4d1b9e05740af83550356024436880330576097202bc09b16ae57340158b4500ae2c4407581ab09462cea02bc2e507c6015cad7823111020a74590405785ca0ff430183750552252441682430f721eac590834f00ae2cea04dc5bb00350186acf882310ce05b201bc383061210240ce83e3006e4e4c9c78743013601845d840e5870a0c2444080e71105037e2a7896702fa00ac11280e881af0ff4b1540d58fb61142069c60307fa51040e040b18fae00ea055c2f9010e008a052c5470bd618f46af4097ac0a504c14340958c8a358a043c2fb05f20b943ed8b21186615246498095012e00f41c985bb1932021c2df8c8e810f153c05884e5089622b445981611182214c015827f03c2021a04bc549192602c42d685b31932323c27288b3115e214c49f827f1c1e10e40f0873300560e4cb17409598661bb4649407d81a23dd40c29020807f31943768d2e805303fc60a401f82b2056c60040139bba353c0bf8e088013073c00d81bf0012100c6a681670026010401f832a802700240e781b7000a1bec2db8f93010a02a2004c00919c63fe40df802907c2007c30989bf002606c2014c00908060f8455b88c528720d7493d4009880645140b2816b23fe05940b585a9039e0024195845326a20e2400286fb21ca3e4c0c2903680130dc414a800903ca05ac0d7803d02ca16a40e786fb000a3f8472b91070052040c7c9804101bd00a605580d701e203942ff83d90a9e0962004c16b02ca16a40e78371000a1bec2a580df0a3e11f40148041009a001c1c486cf049e0d9c3ca911b2232445c857910f21ca1a64004401388065584009927a80db10240939144805700ac2dd8b2f012e00ac0368bf319a601f466f809519ae153c0e78cb902fa32b426c83e7187a48bc0e88cca812f334c03e8cdf012a335c015806d17e618245cb8133165e)))) (q (q (ReplayFast.packedGroup 6 0x1a041c487000d0206242800680ff120c00340758902001a039c47f000d019e248800680cb169431a40418bda4d64020893080c31524002405b8b76001202ac5bb0c52188ca2c4053801216d402b817680a3021400340238df6008c0148fe0804b0094003403580a200e2017c007006a43da012c0af2a423e8c2439176804312ec0308006801b112c003c007004a00840068baf1ba63472012c5bb015100860178cc10152207c8e98021004a03546074021804200f2012ced50ba20092017c823118202a42dd80211a4202fc68e402599d229a469240218b6a02a200cc7db000900360028007095e0034003c00719fd0036004800503b20f842f68d251a36303c5a7800d003209ac9239231136a323c200951d0e02134200cc00518aa006409e8c8e803300149478c55017600345a78009181e0764692949707c2001c2e380dd106220bc407881b16e233a40ab80190fb6029a00cc0dd00320aac2f6819b00fe041c01285771fee36a408c817702e64a8401085110b31009698380b300ea01cc82f905d20aa147c1779062803340040599056801b003417d8c54801b001468d81d91a4a00246078b4f03de021a003c00d175e0f34002800714d233a42dd85b51a3a009401e400d800e003400240079a4a00640298c0f006648bc0038baf000a074468d4007806600bc1f88005030e01546158f1d05e2001a02ac019005e00cc1f8818703962f4200cc01900a700bc62a4019806600141f8922f014222042828018805f01545d7819b00f600cc1f8800500a607ac0328ce9044a47bc184838301264e3472e81390e6651e49b8893705ca0bac02d8bdf042a00ba032c05300aa2ebc1e78d9913b222044a28dc7007a13c4607405380a6330202ac05307e2105401583e303d604141c882e5133a119c105405380aa07ec607800500a6347202ac00507e2019401e811719d2115c02a406580f606741e4831507e200140328d65175e17b41f384d903be33a48dd81f91b320dec18086430cc22204645943106b61d340eb40658b5a001202acd65175d014e42380a28093151c05293e7012e36fa01dc5b5000900c63d182392c5d00960ad837b2c89008e04c80b515f1004606880f500f900363ea8341001a05ec647400d94d233a43ea8c0f013a00ca003ca5d18a5001600380b90022031c1e88049017a0014012815707ea065400683790602008c0de939900ca20b40bb934f0cea00ea011c0b90022031c1e88049017a0014012815707ea065400683790602008c05584010fae00eca0b87ab0e0220b4417886f06b252443ef4011800e00340588049017a0014012815707ea065400680b906f20c04a0b87ab0e0220b4417886f07aa0d643ef820105721e240114005800e00143eb800c800b012405e803b000a02e2006c033009202f405c800d06f20fac23888851036190c00885b10062056c2de95eb015100164a580050061012604d802b00a6003402480c50049014e01980530092009404d802b0fae00ec02a80c11cde207ca8291d30b8e008a02ac03300a61f5c01d809b00560f541ff8049004a0e2c02a80e306e2031a02ac3e107fe0e2c055842a80930204ab5800d009200cc02a8023013600ac041888110aa220c1be83ed010210241c5932503f635943b787010022030418c80b7018e0bf475c9398809300cc0338009009102060408049806654d40244081810200ca062c37d01ad012606280c1010a02a4024802b2b9a16f400840c581820124015813100a603641be800d07fe1f5c0629539103245140a7818881b30304024802b026200c41c5902d1f12010499a905902b2109c01240d7879e25c40fd80310b620042064d05d02fe40c2047c08f022633aa062c0c10076009401580d70061030e2f584c5143d019e7888066806f00ac0988036816717b41af9246815f45e48be84831f4d006e82381812115001600280090036026c033800d2a1a16c405783ed004502be02a802b06fa204400840818012019a002d5350182030c05c80bd06f20c041ea8081032604c4737821b103e0784057867501660fdc4398255121e001436f83df05f60a82057c01b0102100c05c80bd06f202bc2db80a8815f02bc7378825101e14ec042810b1fda0b1a061c0b9033a030c21f80108187573432180ee8173026c01540818036026c0e59535018603140f980ed01b202e41f6837b010216c406d40c3aa6a072c060800d01e6359205cc1f305d6036204dc0490035024e1c18d9680c30184340898b0a05004e7018012812341840bf9034811f044c0ab8c1280c70c9401540618d020184246847f1f7101867d88487231501762e785d68073030c00c8d05007234bc02e83dd012234a40308c1507fa1f6ca528ced0eb216ec21a8d2680c3030c00c8d0501aa01760618061003234140a79639182a056402e40618032341406187db007234bc0308c150c060ff401580191a0a030c0a68bb707c21eac417886f00ba00e469780191a0a0ab4a528cec80c300ac06180191a0a00245db8e6f104623042dd8d270e7e02fc0308d292a6a33b201cc0390056006468280c300c658e40a781d9176e023c09b8cec811f0064682956b00c7030c00c8d0503b22edc6e0874d182a00e40158e6f103e21ac3e08a6919d900e600c83171a09006600c802b00722edc0478d2f00c6383469340638122) (q (ReplayFast.packedGroup 6 0x22340704053828e4b541ee947a8093002caeb8133023e054cb02842d071900c62c481811ed9006e08a80d70012006401d805b05f6091400d8031044e012402993ed00e21e8c328866a8093035c02d814f008a04ca018c0c702cd006e004801901f200ec01e83150046338c06b82f905a6002411b8089048a0bec115803100b6089c07a8a53078e006c53292b300e23f2c024868f095a00e406c81e7003e20dc842909b20fe3fec8ef805f25d1006e011800901ae016c1e392b301ce03140c0801b01ee021c039909080630064011803080a7051c01b80e6806310cc115813e8047002400c803b01ae016c01180310212100c2198105085e02541d48ad5078253dc12280be8063194c951402380a6002400c80d70076016c02e8031028e052c04a8105021205dca5283df013a044405085088013006421982f90012016c01d80d70032008c090843300ca4bfc11687a300ea02e60548a0e80eb035c05540658152002405d80a5021a00ec02d80752032100c0b58513259e0194ade8a5e80eb016c01d80d70032002401181210ca605dc23080b90f1e02aa018c019007603540a28176804710cc11581388013006421980d700c2002411b82fb2ae6045c0118031024a0f7419f83b129d500c600c805b01ae0184004843305f655cc08b80370045002600c84330012035c00c805b0076018400887e30176051c1ee842f076a00c43cb874300aa143c03a403182d20064008805b028e00c421941698032004402d814707ba10bc1da83b101ae01843f180a50f1e1e14a4095f102a202aa0b3c12307c218fc3754023803210cc06b82fb00b603d401d803d19c602a48108159004504fe13094a48273029408692a315aa194c05c806502d5048605d8e030241006e073801b030204fa077c13901dd05368f187a2827304e46b5817f030a020c841413981de05a46b581811efe02047bd4137818e01ec09b814d022503be0778139209a020c82740edabb200dc076416380c2052a0a6c04b09d6119451186490085052e01c81631f1d028605084fb02cd04f62f3857f00ca1e8a09cc0ef0296019c82540e7829a04e204cc13d01ce0264033908a808f011c7bc416b833a4064289814882d33e9c7d280811f51059e329810902090316062816700e6021c8bf4167a2f602048bb4165812a04120b1d033030a43820afc0a5021a51242be84f309ce057c0a441618cfa02a422f410b814a04342f3810b056e192422f415f809e047449895f08243029403c812102a1057605a8f9282ab1e6c07d4153812a02a4a6b41518146143c0a4414f89660f020a6c14d0102021c822414da09a01cc82440ef81de3dba05ac051006502ce05980b50126020c8c640dd801a03720a5c08501023dba085c10b021a15b40a4407fa59e052203ac075234e463c04c8fbc80eb01fc03a80851f69052605d85e680ff3f1403f919a8287417c82e807320b5050687090e3010e437209cc139209d04fe8448081211904f67be8f79010e3dfa020c64b291e003c0204121824214642d191fe81e704f4235816300761e6c03880f2827b00e4081805b0f3656840584139a09601d482340b9a94a0ffc8e5409785c202e2002c097000903ce079800481430284002405380a60012020c0410009015602a80048187030c00240d581aa001202bc0570009017602e8004826f09f4002413584e60012099c1f5000904c610e8004825f0c0c002412d850e0012095ca69000904a60ee8004824f07dc0024123a92e001208fcdbf0009046e83e8004822f4a3c0024115a6ea0012089d359000904469218004821f1894002410d8c460012085c5e9000904263048004820f1f5400241058c620012081c62f000904063158004814b18a400240958bd60012024c005098a151c2f58605014a0124b028c23012a4c5207fcd5f000900d62838034817702ec0024009801200ca07ed4bb000903ee99f800481f3108c00240f7a116423c03a9092816f46ec002408d8ed256f2023c0731ef5002606b80050076525c94780f70012015c01e8177008e007c3ed8f80808f0bec0239573280a02dc04640f7800a16fc02840dd8a9e0d1201cc039006502f606e80bc81eb53e49d440d382b2034a067c947019d025e2f593e88073025c01c40bd817a4662079c62f017d03c67c580871f2103be7b880811ed903b6819903500ce3d92075c0ed01d6024c0438fa881db45e47d38099230503ae7d1806722f5039e849809321190396106800481c71e8408640df80fe423a052c5eb014a357c0fa8095001611ec10640dd81ba01cc0418fb481bb3ef4049918e81b73e6c87b807f2205036633886772325035e2df8004816302c47c740d1a1ee44340399102819f363c9dd87b4817f02fc06790f100e643ea067c087010243b2063c5ed000903168c1917900ea45f2060c7290f4502fe87c90ef00ea441205ecfc300fe469205dc5bf00f502e618f9050816f01bc14340b59f6601cc7dd40b3a32e468c03f8fc08163441404c90ee815702ac7c58f9100ea3e32053d3ed014d02be7ba85891f1902ae05590f100fe43ea055c085013243b2054c5470009029e4a3836e814b308c9f340a38c0a0012050c5bb0b7e531204ec6532c0a107a04dc6af2c0d008e0678022800f12540034099891e001a04bc53b000d024e2468006810f122c00340858912) (ReplayFast.packedGroup 6 0x143c880010f3200ec003800d072208ec01e80110b1240c487f806321510046810906500c6414a006c007000a1e4400087a101ae00ec01e80af019202140484007800a1e8406b803b00b6001c055800d014a043455b817708ca11840ce864909ce01fa006c38b0009001e00280d700760e2c56a4005800e02a400380050f360182004c63f27510016003800501ae00ec02d80090042251c0068011013100367019349259e093c04580c280130024037800700d204b2004c0d7291e001c04a80052531001e00280d7000e008c0068009014a0404012801100de4ea40a08181205e4454043910c802303ac0c180f11f1d002605d8023001a001c00480d70076016c00f80190056006c0084019807a056c0ac806f014e010428c94251832023c09d80dd16cd004600f8023001a001c0088019005738fc0c18d4e803f007c3c580fa803f055400f80d70046001400680eb030600e47c7401f81ae00ec003894700460dbc05d800d00b600ac00f8cf302ae3072015c0710ca2028c0ce81c70a4612d4a02402381ae00ac03d80228057035c0158039005900ae00380d72c3e19149a4805b2776129408087a30e9600ec4a381eb08d600ac127402d81ae001c09084a52c3e001425680b10057035c01d8007013604849f9800505b200d2011c0d7000e028c02d9349259e380c29185e7099a008c06b803b283d008e06b80070242129401d8079128e093c0a58119009a009a006c00701ae00ec02d800d285a24ec01280bb0046066ca7c807c804b035c01d8007127650b402d80c7014a53e40a54023801a1e6c05181050037001c06b803b12760054a16879700b60044287815129f218fc02a872f07ca52d4923400d800e001406b800d0132004470480198176029408681030076016c287815100aa0474a7780c0801b001c06b803b00b601bc053800d014a343c325800f0046522c0a8400d81ae001c01d80710d1e01bca0993ed001a251c06b802501ae006c00c909a804b4274043909e8037035c3ca80f30032424c84c907f212e4254334871f03a600b468b4019810e4182006c00520b5001e06b801b005e001c0028142800f00c406b8005005e1e6c05e8031000e1e5c01780d700b608fc07a8039040a42ac00c802a800f00c43cd878f005e006c00280d70076016c097803d02b23064003800d011e0dbc11980bc800f00c4017801b000a1e3c01d803d0f3604bc02d81591832056c06b80e90a9e1aec1b78219006e15a446188a50466009405981830b12001a01bc12501f900c6017800501ae02fa017c103000a035c017803b007a00c40ad801b01ae016c3c780010b12437c0c0818320623e3411980f506de03a2018c10320d2006e00280d7003600c408180da8063035c01d92a3001e194ca11819d0062144c05d80a5021a040c01d805b027900c601d80d72546194c0ce800f28462b5420480a5021a016c119808d0a2601fa00dc00501ae02fc3cd80d08033025c8c240058036035c01d805b000a057c00c803101520f04008403181760294086865308ca118432484e70085006600280bb014a0434081801b01ae00ec02d8019081249ec8f38031006e139c09e40378176144c085403181ae016c0b04019800a035c02d816101ae00140868019008a196a00cc0050206035c02d94510076093c12980190062509455b92ff029900c60818d5301721e8a00cc2c9024d001606b805b28a200ec01881090092001400c936f020e361c7008ad5049e4f34129401980b600ec06b801b0062011c002810900920064a28804f0096011455b803701da49ec20680e501fe4cac127404f80b600ec06b8031000a01ec00c846508c204cc04a810909d6297c206931d01c9011e084807b28a2013ca1787e308ca5314324804728ae4e52023c09527d204a41d395fb0236051a002c0310212012400c80d700b604ac002804f008d012606b805b0f3605949354047800a01140258109081249eca59813728a203b4127855f042e1314295932901fd0016a62846100da04d400240378096013c0894031807600f406b801900b6514401b879b020e1e2c08780310ca605dc95184650abe093c323937300ee027a018c0010062162487c90fb0072019c7c68045280a04b201bc0d7006e01140278162806f035c02d806108c100c682e90610102417a00dc01b052600ec011c19d02ee38246ee81811c7d006e0cf819d01ae016ca28803b0036194c03581752bae01dc127401b876a0eec1b6878b1cd5006601d805b01ae251c1909451003224ec127401981ae016ca28803b0642251c00595d7049d002606b803b00b6006c0188947003253b400c801b0046002406b80370131006601880190036008c004803b01ae016c3c780591276299402380f929f1011e0918d6b009200e201bc02319c600ec01e801f01ae00ec01889470036008c004805b07fe015c067836f06d221740a383bd061e35aca7780c3007100c600d802319c6002401d80d700b600dc010878f016600f40188047003e015c0564047808e422c06f8f7c808f011c0418093211100c60128d6b006201740c280468063060c01840378032006c0118ce3001200ec06b805b28a2014c3c784b101c6048c6b5803d006e017400f83ff07a5017681180831ec5014e06b805b28a2006400d8023001200ec077804f285e11943d1805300ae))) (q (ReplayFast.packedGroup 3 0xaf42f2400b800a1e4400385170262035c0908519284a02a402d803b001a0dd401e86fb02ba00fc6ca802900a2034a001c05b0076035c08680a5000e000c054800f003a0014006800b02a2047400880cb0a320062007c0d7014a001c02d803b000a0034054810d0006002c0a88519291600540078011019600667ae80328023087c0668112801f00ec02d80d7014a001c002810d00062262005c1a10336067c00994f9004d000e28780a9001e002ca45847b02921914327959100061be2006c0a5048201c43258651001e1e1c004c56102a1001e00287a101ae001c00480ab0526057a004c00501ae016c1c88008800f) (q (ReplayFast.packedGroup 2 0x443488a808700ce43dc1908f9a80070004002879f0f42035c88691150102440a000c05b0076035c0028007001a029405480030016000414b948d08d602dc23d94f9002e004c004400181ae016c01d8005000e00340ae87990f22145c28c89470f42000405a8f851f223e5c7ca8f6103a61a84332871f0da2) (ReplayFast.packedGroup 0 0x4002879f0f42035c01d805b0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38106 : (runProg 6 (evenMask 217) (s38106,get4 s38106 0) p38106).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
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
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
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
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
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
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3922 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z3959 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5894 := (m.poolC false [15] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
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
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 53] [12] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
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
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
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
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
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
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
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
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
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
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  intro h12 h16 h46 h56 h62 h64 h72 h76 h80 h84 h103 h108 h120 h124 h126
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have good : Claims4 f s38106 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3359,(R (R Z7070 u16 16) u80 80),(R u1 Z3 1)⟩,⟨Z936,Z4318,Z936,Z936⟩,⟨(R u93 Z1581 93),(R (R Z5254 u56 56) u120 120),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2395 45),Z6220,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R u12 Z146 12),Z3614,Z7335,(R u12 Z146 12)⟩,⟨Z1119,Z4550,Z1119,Z1119⟩,⟨Z1821,Z5532,Z1821,Z1821⟩,⟨(R u113 Z2553 113),Z6380,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z365,Z3811,(R (R Z7459 u16 16) u80 80),Z365⟩,⟨(R u29 Z1255 29),(R Z4799 u72 72),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1970,Z5718,Z1970,Z1970⟩,⟨Z2787,Z6546,Z2787,Z2787⟩⟩,⟨⟨(R u12 Z568 12),(R Z4022 u72 72),(R Z7704 u64 64),(R u12 Z568 12)⟩,⟨Z1440,(R (R Z5098 u56 56) u120 120),Z1440,Z1440⟩,⟨Z2182,Z6046,Z2182,Z2182⟩,⟨(R u124 Z3079 124),(R Z6778 u64 64),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3452,(R (R Z7173 u16 16) u80 80),(R u65 Z30 65)⟩,⟨(R u84 Z1016 84),Z4378,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R (R Z1632 u16 16) u64 64),(R (R Z5303 u56 56) u120 120),(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),Z6262,(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64)⟩⟩,⟨⟨Z244,Z3649,(R (R Z7398 u16 16) u80 80),Z244⟩,⟨Z1143,Z4618,Z1143,Z1143⟩,⟨(R u108 Z1849 108),(R (R Z5577 u56 56) u120 120),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u49 Z2590 49),Z6420,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u65 Z447 65),Z3849,(R (R (R Z7485 u16 16) u64 64) u80 80),(R u65 Z447 65)⟩,⟨Z1322,(R (R (R Z4822 u56 56) u72 72) u120 120),Z1322,Z1322⟩,⟨(R u103 Z2015 103),(R (R Z5775 u56 56) u120 120),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u49 Z2907 49),Z6586,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4136,Z7773,(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1475 29),(R (R Z5134 u56 56) u120 120),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2229,Z6102,Z2229,Z2229⟩,⟨(R u124 (R u108 Z3098 108) 124),(R Z6828 u64 64),(R u124 (R u108 Z3098 108) 124),(R u124 (R u108 Z3098 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3498,(R Z7237 u64 64),(R u65 Z63 65)⟩,⟨(R u84 Z1032 84),Z4442,(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5444,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2502 49),(R (R Z6308 u16 16) u80 80),(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z290,Z3710,(R (R Z7419 u16 16) u80 80),Z290⟩,⟨Z1170,(R (R Z4679 u56 56) u120 120),Z1170,Z1170⟩,⟨(R u45 Z1880 45),(R (R Z5613 u56 56) u120 120),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R (R Z2651 u20 20) u56 56),Z6458,(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨Z504,Z3878,Z7529,Z504⟩,⟨Z1359,(R Z4850 u72 72),Z1359,Z1359⟩,⟨(R (R Z2053 u39 39) u56 56),Z5954,(R (R Z2053 u39 39) u56 56),(R (R Z2053 u39 39) u56 56)⟩,⟨(R Z2970 u60 60),Z6658,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R Z747 u16 16),Z4187,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1497 93),(R (R Z5179 u56 56) u120 120),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u108 (R Z2290 u76 76) 108),Z6140,(R u108 (R Z2290 u76 76) 108),(R u108 (R Z2290 u76 76) 108)⟩,⟨Z3244,Z6861,Z3244,Z3244⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3547,(R (R Z7301 u16 16) u80 80),(R u1 Z101 1)⟩,⟨(R u93 Z1076 93),Z4494,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1760,Z5498,Z1760,Z1760⟩,⟨(R u113 Z2521 113),(R (R Z6338 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z322 u39 39),Z3762,(R (R Z7436 u16 16) u80 80),(R Z322 u39 39)⟩,⟨Z1199,(R Z4757 u72 72),Z1199,Z1199⟩,⟨(R Z1946 u46 46),Z5653,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u62 Z2742 62),Z6498,(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨Z531,(R Z3991 u72 72),Z7641,Z531⟩,⟨Z1396,(R (R (R Z4900 u56 56) u72 72) u120 120),Z1396,Z1396⟩,⟨Z2133,Z5996,Z2133,Z2133⟩,⟨(R Z3023 u60 60),(R (R Z6733 u16 16) u80 80),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z883,Z4219,Z883,Z883⟩,⟨(R u93 Z1529 93),Z5226,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2324 109),Z6178,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3318,(R (R Z6941 u16 16) u80 80),Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3382,(R (R Z7078 u16 16) u80 80),(R u1 Z18 1)⟩,⟨(R Z958 u20 20),Z4324,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u93 Z1591 93),(R (R Z5264 u56 56) u120 120),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2412 109),(R (R Z6234 u16 16) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R u84 Z177 84),Z3618,Z7353,(R u84 Z177 84)⟩,⟨Z1127,Z4568,Z1127,Z1127⟩,⟨Z1828,Z5541,Z1828,Z1828⟩,⟨(R u113 Z2557 113),Z6390,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z374 u16 16),Z3820,(R (R Z7465 u16 16) u80 80),(R Z374 u16 16)⟩,⟨(R u93 Z1281 93),(R Z4803 u72 72),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1974,Z5733,Z1974,Z1974⟩,⟨(R (R Z2811 u39 39) u56 56),Z6554,(R (R Z2811 u39 39) u56 56),(R (R Z2811 u39 39) u56 56)⟩⟩,⟨⟨(R (R (R u12 Z587 12) u16 16) u44 44),(R Z4031 u72 72),Z7733,(R (R (R u12 Z587 12) u16 16) u44 44)⟩,⟨(R u124 Z1446 124),Z5109,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨Z2209,Z6060,Z2209,Z2209⟩,⟨(R u124 Z3083 124),(R (R Z6782 u16 16) u80 80),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩⟩,⟨⟨⟨Z35,Z3458,(R (R Z7189 u16 16) u80 80),Z35⟩,⟨(R u84 Z1020 84),Z4388,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1650,Z5419,Z1650,Z1650⟩,⟨(R u108 Z2472 108),Z6276,(R u108 Z2472 108),(R u108 Z2472 108)⟩⟩,⟨⟨Z256,Z3668,(R (R Z7402 u16 16) u80 80),Z256⟩,⟨Z1147,Z4654,Z1147,Z1147⟩,⟨Z1854,Z5592,Z1854,Z1854⟩,⟨(R u113 Z2604 113),Z6432,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u12 Z462 12),Z3854,Z7491,(R u12 Z462 12)⟩,⟨Z1330,(R Z4828 u72 72),Z1330,Z1330⟩,⟨(R u103 Z2022 103),(R (R Z5803 u56 56) u120 120),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u113 Z2927 113),Z6596,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R (R Z694 u16 16) u46 46),Z4146,Z7805,(R (R Z694 u16 16) u46 46)⟩,⟨(R u93 Z1485 93),Z5147,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2235,(R (R Z6112 u16 16) u80 80),Z2235,Z2235⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6833,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3505,Z7251,(R u65 Z67 65)⟩,⟨(R u84 Z1036 84),(R (R Z4453 u56 56) u120 120),(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1712,(R (R Z5450 u56 56) u120 120),Z1712,Z1712⟩,⟨(R u113 Z2508 113),(R (R Z6313 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R Z294 u72 72),Z3718,(R (R Z7423 u16 16) u80 80),(R Z294 u72 72)⟩,⟨Z1180,(R (R Z4695 u56 56) u120 120),Z1180,Z1180⟩,⟨(R u109 Z1906 109),Z5620,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u124 (R u84 Z2663 84) 124),Z6470,(R u124 (R u84 Z2663 84) 124),(R u124 (R u84 Z2663 84) 124)⟩⟩,⟨⟨(R Z509 u76 76),Z3882,Z7553,(R Z509 u76 76)⟩,⟨Z1365,(R Z4859 u72 72),Z1365,Z1365⟩,⟨(R u103 Z2061 103),Z5962,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u124 Z2988 124),Z6668,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R Z773 u80 80),Z4200,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u29 Z1501 29),(R (R Z5189 u56 56) u120 120),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R (R (R u45 Z2312 45) u46 46) u61 61),Z6152,(R (R (R u45 Z2312 45) u46 46) u61 61),(R (R (R u45 Z2312 45) u46 46) u61 61)⟩,⟨Z3255,(R (R Z6902 u16 16) u80 80),Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3569,(R (R (R Z7306 u16 16) u64 64) u80 80),(R u65 Z115 65)⟩,⟨Z1091,Z4510,Z1091,Z1091⟩,⟨Z1765,Z5512,Z1765,Z1765⟩,⟨(R u49 Z2525 49),(R (R Z6344 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u103 Z342 103),Z3767,(R (R Z7442 u16 16) u80 80),(R u103 Z342 103)⟩,⟨Z1204,(R (R (R Z4764 u56 56) u72 72) u120 120),Z1204,Z1204⟩,⟨Z1954,(R (R Z5668 u56 56) u120 120),Z1954,Z1954⟩,⟨(R u62 Z2752 62),Z6512,(R u62 Z2752 62),(R u62 Z2752 62)⟩⟩,⟨⟨Z554,(R Z3998 u72 72),Z7661,Z554⟩,⟨Z1407,Z5062,Z1407,Z1407⟩,⟨(R (R Z2158 u44 44) u46 46),Z6010,(R (R Z2158 u44 44) u46 46),(R (R Z2158 u44 44) u46 46)⟩,⟨(R u124 Z3029 124),Z6753,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z908,Z4230,Z908,Z908⟩,⟨Z1553,Z5234,Z1553,Z1553⟩,⟨(R u109 Z2356 109),Z6188,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3326,Z6946,Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3397,Z7082,(R u65 Z22 65)⟩,⟨(R u84 Z967 84),Z4336,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u93 Z1595 93),Z5276,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6244,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3633,Z7364,(R u1 Z195 1)⟩,⟨Z1134,Z4588,Z1134,Z1134⟩,⟨Z1837,Z5552,Z1837,Z1837⟩,⟨(R u49 Z2576 49),Z6402,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z379 u16 16),Z3824,(R (R Z7475 u16 16) u80 80),(R Z379 u16 16)⟩,⟨(R u93 Z1293 93),(R (R (R Z4809 u56 56) u72 72) u120 120),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u103 Z2006 103),(R (R Z5739 u56 56) u120 120),(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨(R u103 Z2829 103),Z6562,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z618,(R (R (R Z4035 u56 56) u72 72) u120 120),Z7742,Z618⟩,⟨(R u124 (R u84 Z1454 84) 124),Z5117,(R u124 (R u84 Z1454 84) 124),(R u124 (R u84 Z1454 84) 124)⟩,⟨(R u108 Z2217 108),Z6070,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u124 (R u108 Z3088 108) 124),(R (R Z6787 u16 16) u80 80),(R u124 (R u108 Z3088 108) 124),(R u124 (R u108 Z3088 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3464,(R (R Z7193 u16 16) u80 80),(R u1 Z39 1)⟩,⟨(R u84 Z1024 84),(R (R Z4406 u56 56) u120 120),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R Z1656 u80 80),Z5426,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R Z2485 u80 80),Z6288,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨Z263,Z3677,(R (R Z7407 u16 16) u80 80),Z263⟩,⟨Z1154,(R (R Z4659 u56 56) u120 120),Z1154,Z1154⟩,⟨(R u108 Z1858 108),Z5598,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u113 Z2614 113),Z6440,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u12 Z471 12),Z3861,Z7506,(R u12 Z471 12)⟩,⟨Z1348,(R Z4837 u72 72),Z1348,Z1348⟩,⟨(R u103 Z2027 103),(R (R Z5839 u56 56) u120 120),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2942,Z6608,Z2942,Z2942⟩⟩,⟨⟨(R Z718 u80 80),Z4156,(R Z7817 u64 64),(R Z718 u80 80)⟩,⟨(R u93 Z1489 93),Z5156,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u124 (R u108 Z2271 108) 124),Z6122,(R u124 (R u108 Z2271 108) 124),(R u124 (R u108 Z2271 108) 124)⟩,⟨(R u62 (R (R Z3183 u46 46) u61 61) 62),Z6842,(R u62 (R (R Z3183 u46 46) u61 61) 62),(R u62 (R (R Z3183 u46 46) u61 61) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3531,Z7269,(R u65 Z71 65)⟩,⟨(R u84 Z1040 84),Z4466,(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨Z1737,Z5463,Z1737,Z1737⟩,⟨(R u113 Z2512 113),(R (R Z6320 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z298,Z3735,(R (R Z7428 u16 16) u80 80),Z298⟩,⟨Z1187,(R (R Z4718 u56 56) u120 120),Z1187,Z1187⟩,⟨Z1925,Z5633,Z1925,Z1925⟩,⟨(R u49 Z2682 49),Z6482,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u12 Z513 12),Z3922,Z7580,(R u12 Z513 12)⟩,⟨Z1374,(R Z4871 u72 72),Z1374,Z1374⟩,⟨(R u45 Z2089 45),(R (R Z5972 u16 16) u80 80),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨Z3012,Z6680,Z3012,Z3012⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4207,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1505 29),Z5212,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2316 109),Z6160,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3261,(R (R Z6932 u16 16) u80 80),Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3582,Z7310,(R u65 Z125 65)⟩,⟨Z1105,Z4518,Z1105,Z1105⟩,⟨Z1789,Z5520,Z1789,Z1789⟩,⟨(R u49 Z2529 49),Z6352,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u103 Z346 103),Z3774,(R (R Z7447 u16 16) u80 80),(R u103 Z346 103)⟩,⟨(R (R Z1224 u20 20) u56 56),(R Z4771 u72 72),(R (R Z1224 u20 20) u56 56),(R (R Z1224 u20 20) u56 56)⟩,⟨Z1962,(R (R Z5689 u56 56) u120 120),Z1962,Z1962⟩,⟨Z2770,Z6522,Z2770,Z2770⟩⟩,⟨⟨Z558,(R Z4004 u72 72),(R Z7666 u64 64),Z558⟩,⟨Z1411,Z5068,Z1411,Z1411⟩,⟨(R u108 Z2166 108),Z6020,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u124 Z3034 124),Z6758,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R u84 Z923 84),(R (R Z4239 u56 56) u120 120),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u29 Z1557 29),Z5242,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2362 109),Z6198,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3333,Z6953,Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3433,Z7089,(R u65 Z26 65)⟩,⟨(R u84 Z972 84),Z4366,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R Z1628 u64 64),(R (R Z5294 u56 56) u120 120),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R (R (R Z2456 u44 44) u46 46) u64 64),Z6254,(R (R (R Z2456 u44 44) u46 46) u64 64),(R (R (R Z2456 u44 44) u46 46) u64 64)⟩⟩,⟨⟨(R u65 Z226 65),Z3642,Z7374,(R u65 Z226 65)⟩,⟨Z1138,(R (R Z4605 u56 56) u120 120),Z1138,Z1138⟩,⟨Z1845,(R (R Z5568 u56 56) u120 120),Z1845,Z1845⟩,⟨(R u49 Z2586 49),Z6412,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3842,(R (R Z7480 u16 16) u80 80),(R u65 Z434 65)⟩,⟨Z1315,(R Z4815 u72 72),Z1315,Z1315⟩,⟨(R u103 Z2010 103),(R (R Z5749 u56 56) u120 120),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u103 Z2833 103),Z6578,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4123,(R Z7747 u64 64),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u29 Z1470 29),Z5126,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u108 Z2222 108),Z6088,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨(R u124 (R u108 Z3094 108) 124),(R (R Z6791 u16 16) u80 80),(R u124 (R u108 Z3094 108) 124),(R u124 (R u108 Z3094 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3489,(R (R Z7199 u16 16) u80 80),(R u1 Z43 1)⟩,⟨(R u84 Z1028 84),Z4426,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5436,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2495 49),(R (R Z6300 u16 16) u80 80),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z270,Z3699,(R (R Z7411 u16 16) u80 80),Z270⟩,⟨Z1161,Z4675,Z1161,Z1161⟩,⟨Z1863,(R (R Z5604 u56 56) u120 120),Z1863,Z1863⟩,⟨Z2626,Z6449,Z2626,Z2626⟩⟩,⟨⟨Z491,Z3874,Z7516,Z491⟩,⟨Z1355,(R Z4842 u72 72),Z1355,Z1355⟩,⟨Z2041,Z5856,Z2041,Z2041⟩,⟨Z2956,Z6618,Z2956,Z2956⟩⟩,⟨⟨Z722,(R (R Z4174 u56 56) u120 120),Z722,Z722⟩,⟨(R u93 Z1493 93),Z5173,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u108 Z2279 108),Z6132,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨(R (R Z3234 u61 61) u64 64),Z6850,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3540,(R (R Z7296 u16 16) u80 80),(R u1 Z91 1)⟩,⟨(R u29 Z1056 29),Z4486,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1755,Z5475,Z1755,Z1755⟩,⟨(R u113 Z2516 113),(R (R Z6330 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z303,Z3758,(R (R Z7432 u16 16) u80 80),Z303⟩,⟨Z1195,(R Z4753 u72 72),Z1195,Z1195⟩,⟨Z1936,Z5642,Z1936,Z1936⟩,⟨(R u113 Z2719 113),(R Z6489 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u12 Z519 12),(R Z3980 u72 72),Z7606,(R u12 Z519 12)⟩,⟨Z1381,(R Z4888 u72 72),Z1381,Z1381⟩,⟨(R u109 Z2115 109),Z5988,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z3018,Z6696,Z3018,Z3018⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4212,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u62 (R u29 Z1509 29) 62),Z5221,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u109 Z2320 109),Z6172,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3300,(R (R Z6936 u16 16) u80 80),Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3594,Z7317,(R u65 Z129 65)⟩,⟨Z1113,Z4534,Z1113,Z1113⟩,⟨(R u103 Z1809 103),Z5525,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2549 113),Z6362,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z357,Z3799,(R (R Z7453 u16 16) u80 80),Z357⟩,⟨(R u84 Z1232 84),(R Z4775 u72 72),(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨Z1966,(R (R Z5704 u56 56) u120 120),Z1966,Z1966⟩,⟨(R Z2783 u120 120),Z6534,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4010 u72 72),Z7689,(R Z562 u76 76)⟩,⟨(R u12 Z1416 12),Z5089,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u108 Z2175 108),Z6034,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3041,Z6769,Z3041,Z3041⟩⟩,⟨⟨Z927,Z4313,Z927,Z927⟩,⟨(R u29 Z1567 29),Z5248,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2383 45),Z6210,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3351,Z7054,Z3351,Z3351⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3370,(R (R Z7071 u16 16) u80 80),(R u1 Z4 1)⟩,⟨Z953,Z4319,Z953,Z953⟩,⟨(R u93 Z1582 93),Z5257,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u45 Z2398 45),Z6222,(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨(R u12 Z152 12),Z3615,Z7344,(R u12 Z152 12)⟩,⟨Z1121,Z4556,Z1121,Z1121⟩,⟨Z1822,Z5535,Z1822,Z1822⟩,⟨(R u113 Z2554 113),Z6382,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z366,Z3813,(R (R (R Z7460 u16 16) u64 64) u80 80),Z366⟩,⟨(R u29 Z1261 29),(R Z4800 u72 72),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z1971,Z5719,Z1971,Z1971⟩,⟨Z2802,Z6548,Z2802,Z2802⟩⟩,⟨⟨(R u12 Z573 12),(R Z4023 u72 72),Z7706,(R u12 Z573 12)⟩,⟨(R u84 Z1441 84),Z5101,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨Z2187,Z6050,Z2187,Z2187⟩,⟨(R u124 Z3080 124),(R (R Z6779 u16 16) u80 80),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3454,Z7179,(R u65 Z31 65)⟩,⟨(R u84 Z1017 84),Z4384,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1637,Z5306,Z1637,Z1637⟩,⟨(R u108 Z2466 108),Z6264,(R u108 Z2466 108),(R u108 Z2466 108)⟩⟩,⟨⟨Z247,Z3651,(R (R Z7399 u16 16) u80 80),Z247⟩,⟨Z1144,Z4619,Z1144,Z1144⟩,⟨Z1851,Z5580,Z1851,Z1851⟩,⟨(R u49 Z2591 49),Z6426,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z455,Z3850,(R (R Z7486 u16 16) u80 80),Z455⟩,⟨Z1323,(R Z4825 u72 72),Z1323,Z1323⟩,⟨(R u103 Z2016 103),(R (R Z5779 u56 56) u120 120),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u49 Z2908 49),Z6588,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z671,Z4138,Z7774,Z671⟩,⟨(R u29 Z1477 29),Z5139,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2230,Z6106,Z2230,Z2230⟩,⟨(R u124 Z3100 124),Z6829,(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3500,Z7240,(R u65 Z64 65)⟩,⟨(R u84 Z1033 84),Z4450,(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5445,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2505 49),(R (R Z6309 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z291,Z3712,(R (R Z7420 u16 16) u80 80),Z291⟩,⟨Z1171,(R (R Z4680 u56 56) u120 120),Z1171,Z1171⟩,⟨(R Z1894 u39 39),Z5616,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R (R Z2652 u20 20) u60 60),Z6460,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨(R Z506 u76 76),Z3879,Z7533,(R Z506 u76 76)⟩,⟨Z1360,(R Z4852 u72 72),Z1360,Z1360⟩,⟨(R (R Z2055 u39 39) u56 56),Z5956,(R (R Z2055 u39 39) u56 56),(R (R Z2055 u39 39) u56 56)⟩,⟨(R u124 Z2976 124),Z6660,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R Z748 u16 16),Z4194,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1498 93),Z5182,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2302 45),Z6146,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3245,(R Z6862 u64 64),Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3555,(R (R Z7303 u16 16) u80 80),(R u1 Z102 1)⟩,⟨(R u93 Z1077 93),(R (R Z4498 u56 56) u120 120),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1761,(R (R Z5499 u56 56) u120 120),Z1761,Z1761⟩,⟨Z2522,(R (R Z6340 u16 16) u80 80),Z2522,Z2522⟩⟩,⟨⟨(R Z323 u39 39),Z3763,(R (R Z7438 u16 16) u80 80),(R Z323 u39 39)⟩,⟨Z1200,(R Z4758 u72 72),Z1200,Z1200⟩,⟨(R Z1948 u46 46),Z5658,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u62 Z2743 62),Z6500,(R u62 Z2743 62),(R u62 Z2743 62)⟩⟩,⟨⟨Z538,(R Z3992 u72 72),(R Z7642 u64 64),Z538⟩,⟨Z1400,Z5058,Z1400,Z1400⟩,⟨Z2136,Z5998,Z2136,Z2136⟩,⟨(R Z3024 u60 60),Z6748,(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨(R Z905 u20 20),Z4220,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u93 Z1531 93),Z5228,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2325 109),Z6180,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3319,(R (R Z6943 u16 16) u80 80),Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3384,(R (R Z7079 u16 16) u80 80),(R u65 Z19 65)⟩,⟨(R Z959 u20 20),Z4326,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u93 Z1592 93),Z5267,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R Z6236 u16 16) u80 80),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨(R u84 Z183 84),Z3619,Z7354,(R u84 Z183 84)⟩,⟨Z1128,(R (R Z4574 u56 56) u120 120),Z1128,Z1128⟩,⟨Z1830,Z5544,Z1830,Z1830⟩,⟨(R u113 Z2558 113),Z6392,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z375 u16 16),Z3821,(R (R Z7466 u16 16) u80 80),(R Z375 u16 16)⟩,⟨(R u93 Z1286 93),(R Z4804 u72 72),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1975,(R (R Z5734 u56 56) u120 120),Z1975,Z1975⟩,⟨(R (R Z2812 u39 39) u56 56),Z6556,(R (R Z2812 u39 39) u56 56),(R (R Z2812 u39 39) u56 56)⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u44 44),(R Z4032 u72 72),Z7735,(R (R (R u12 Z588 12) u16 16) u44 44)⟩,⟨(R u124 (R u84 Z1448 84) 124),Z5110,(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,⟨(R Z2210 u44 44),Z6062,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u124 (R u108 Z3084 108) 124),(R (R Z6783 u16 16) u80 80),(R u124 (R u108 Z3084 108) 124),(R u124 (R u108 Z3084 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3460,(R (R Z7190 u16 16) u80 80),(R u1 Z36 1)⟩,⟨(R u84 Z1021 84),Z4400,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R Z1653 u80 80),Z5421,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u108 Z2473 108),Z6278,(R u108 Z2473 108),(R u108 Z2473 108)⟩⟩,⟨⟨Z259,Z3671,(R (R Z7403 u16 16) u80 80),Z259⟩,⟨Z1148,Z4655,Z1148,Z1148⟩,⟨(R u108 Z1855 108),Z5593,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u113 Z2605 113),Z6434,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u12 Z463 12),Z3855,Z7492,(R u12 Z463 12)⟩,⟨Z1341,(R Z4829 u72 72),Z1341,Z1341⟩,⟨(R u103 Z2024 103),(R (R Z5807 u56 56) u120 120),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u113 Z2933 113),(R Z6598 u64 64),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R (R Z695 u16 16) u46 46),Z4152,Z7806,(R (R Z695 u16 16) u46 46)⟩,⟨(R u93 Z1486 93),Z5148,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2241,Z6114,Z2241,Z2241⟩,⟨(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64),(R Z6838 u64 64),(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3506,Z7257,(R u65 Z68 65)⟩,⟨(R u84 Z1037 84),(R (R Z4454 u56 56) u120 120),(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨Z1723,Z5453,Z1723,Z1723⟩,⟨(R u113 Z2509 113),(R (R Z6314 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R Z295 u72 72),Z3719,(R (R Z7424 u16 16) u80 80),(R Z295 u72 72)⟩,⟨Z1181,(R (R Z4696 u56 56) u120 120),Z1181,Z1181⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z5621 u56 56) u120 120),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u124 Z2668 124),Z6472,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z510,Z3883,Z7555,Z510⟩,⟨Z1368,(R Z4861 u72 72),Z1368,Z1368⟩,⟨(R (R Z2082 u72 72) u120 120),Z5964,(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,⟨(R Z2997 u126 126),(R Z6672 u64 64),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R Z774 u80 80),Z4202,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u29 Z1502 29),Z5208,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2313 109),Z6154,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3258,Z6907,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3572,Z7307,(R u65 Z116 65)⟩,⟨Z1095,Z4512,Z1095,Z1095⟩,⟨(R Z1786 u39 39),Z5514,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u49 Z2526 49),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z343,Z3769,(R (R (R Z7443 u16 16) u64 64) u80 80),Z343⟩,⟨Z1209,(R Z4767 u72 72),Z1209,Z1209⟩,⟨Z1957,Z5674,Z1957,Z1957⟩,⟨Z2753,Z6516,Z2753,Z2753⟩⟩,⟨⟨Z555,(R Z3999 u72 72),Z7662,Z555⟩,⟨Z1408,Z5063,Z1408,Z1408⟩,⟨(R (R Z2159 u44 44) u46 46),Z6012,(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨(R u124 Z3030 124),Z6754,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R u84 Z920 84),Z4234,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u29 Z1554 29),Z5237,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2357 109),Z6192,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3327,Z6949,Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3399,Z7084,(R u65 Z23 65)⟩,⟨(R u84 Z968 84),(R (R Z4354 u56 56) u120 120),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1604,Z5279,Z1604,Z1604⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6246,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨(R u1 Z207 1),Z3635,Z7371,(R u1 Z207 1)⟩,⟨Z1135,Z4596,Z1135,Z1135⟩,⟨(R Z1840 u44 44),(R (R Z5555 u56 56) u120 120),(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u49 Z2577 49),Z6404,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z406,Z3825,(R (R Z7477 u16 16) u80 80),Z406⟩,⟨Z1304,(R Z4812 u72 72),Z1304,Z1304⟩,⟨(R u103 Z2007 103),Z5742,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u103 Z2830 103),Z6564,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R (R Z4036 u56 56) u72 72) u120 120),Z7743,(R u45 (R u29 Z628 29) 45)⟩,⟨(R u124 (R u84 Z1457 84) 124),Z5118,(R u124 (R u84 Z1457 84) 124),(R u124 (R u84 Z1457 84) 124)⟩,⟨(R u108 Z2218 108),Z6078,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u124 Z3089 124),(R (R Z6788 u16 16) u80 80),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3465,(R (R Z7194 u16 16) u80 80),(R u1 Z40 1)⟩,⟨(R u84 Z1025 84),(R (R Z4407 u56 56) u120 120),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R Z1657 u80 80),(R (R Z5427 u56 56) u120 120),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u49 Z2490 49),(R (R Z6294 u16 16) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z264,Z3679,(R (R Z7408 u16 16) u80 80),Z264⟩,⟨Z1155,(R (R Z4660 u56 56) u120 120),Z1155,Z1155⟩,⟨(R u108 Z1859 108),Z5599,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u113 Z2615 113),Z6442,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u12 Z472 12),Z3866,(R Z7511 u64 64),(R u12 Z472 12)⟩,⟨Z1350,(R Z4838 u72 72),Z1350,Z1350⟩,⟨(R u103 Z2028 103),(R (R Z5843 u56 56) u120 120),(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨Z2946,Z6610,Z2946,Z2946⟩⟩,⟨⟨(R Z719 u80 80),Z4162,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1490 93),Z5158,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u108 Z2273 108),Z6124,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3211,Z6846,Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z88,Z3534,(R (R Z7293 u16 16) u80 80),Z88⟩,⟨(R u84 Z1041 84),Z4470,(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨Z1749,Z5464,Z1749,Z1749⟩,⟨(R u113 Z2513 113),(R (R Z6326 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R Z299 u72 72),Z3737,(R (R Z7429 u16 16) u80 80),(R Z299 u72 72)⟩,⟨Z1190,(R (R Z4719 u56 56) u120 120),Z1190,Z1190⟩,⟨Z1928,(R (R Z5634 u56 56) u120 120),Z1928,Z1928⟩,⟨(R u49 Z2693 49),Z6484,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R u12 Z515 12),(R (R Z3958 u56 56) u120 120),(R Z7587 u64 64),(R u12 Z515 12)⟩,⟨Z1375,(R (R (R Z4872 u56 56) u72 72) u120 120),Z1375,Z1375⟩,⟨(R u45 Z2090 45),Z5974,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z3015,(R Z6688 u64 64),Z3015,Z3015⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4208,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1506 29),Z5213,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2317 109),Z6162,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3263,(R (R Z6933 u16 16) u80 80),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3589,Z7311,(R u65 Z126 65)⟩,⟨Z1107,Z4525,Z1107,Z1107⟩,⟨(R Z1791 u39 39),Z5521,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2530 49),Z6354,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z347 u72 72),Z3793,(R (R Z7448 u16 16) u80 80),(R Z347 u72 72)⟩,⟨(R (R Z1226 u20 20) u56 56),(R Z4772 u72 72),(R (R Z1226 u20 20) u56 56),(R (R Z1226 u20 20) u56 56)⟩,⟨Z1963,(R (R Z5694 u56 56) u120 120),Z1963,Z1963⟩,⟨Z2779,Z6524,Z2779,Z2779⟩⟩,⟨⟨(R Z559 u76 76),(R Z4006 u72 72),(R Z7677 u64 64),(R Z559 u76 76)⟩,⟨Z1412,(R (R Z5069 u56 56) u120 120),Z1412,Z1412⟩,⟨Z2171,Z6024,Z2171,Z2171⟩,⟨(R u124 Z3035 124),Z6761,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R u84 Z924 84),(R (R Z4240 u56 56) u120 120),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u29 Z1564 29),(R (R Z5243 u56 56) u120 120),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2364 109),Z6200,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3335,(R (R Z7038 u16 16) u80 80),Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3434,Z7092,(R u65 Z27 65)⟩,⟨Z979,Z4368,Z979,Z979⟩,⟨(R (R Z1629 u16 16) u64 64),Z5297,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R (R (R Z2457 u16 16) u44 44) u46 46),Z6256,(R (R (R Z2457 u16 16) u44 44) u46 46),(R (R (R Z2457 u16 16) u44 44) u46 46)⟩⟩,⟨⟨(R u65 Z227 65),Z3644,Z7375,(R u65 Z227 65)⟩,⟨Z1139,(R (R Z4606 u56 56) u120 120),Z1139,Z1139⟩,⟨(R u108 Z1846 108),Z5571,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u49 Z2587 49),Z6414,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3843,(R (R Z7481 u16 16) u80 80),(R u65 Z440 65)⟩,⟨Z1316,(R Z4816 u72 72),Z1316,Z1316⟩,⟨(R u103 Z2011 103),(R (R Z5757 u56 56) u120 120),(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R Z2835 u120 120),Z6580,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4130,(R Z7758 u64 64),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1471 29),Z5129,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u108 Z2223 108),Z6090,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u124 (R u108 Z3095 108) 124),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u124 (R u108 Z3095 108) 124),(R u124 (R u108 Z3095 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3491,(R (R Z7200 u16 16) u80 80),(R u1 Z44 1)⟩,⟨(R u84 Z1029 84),Z4427,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5437,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2496 49),(R (R Z6302 u16 16) u80 80),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z281,Z3703,(R (R Z7412 u16 16) u80 80),Z281⟩,⟨Z1164,Z4676,Z1164,Z1164⟩,⟨Z1867,Z5607,Z1867,Z1867⟩,⟨Z2628,Z6452,Z2628,Z2628⟩⟩,⟨⟨Z492,Z3875,(R Z7521 u64 64),Z492⟩,⟨Z1356,(R (R (R Z4845 u56 56) u72 72) u120 120),Z1356,Z1356⟩,⟨Z2043,(R (R Z5859 u56 56) u120 120),Z2043,Z2043⟩,⟨(R u62 Z2963 62),Z6620,(R u62 Z2963 62),(R u62 Z2963 62)⟩⟩,⟨⟨Z724,(R (R Z4175 u56 56) u120 120),Z724,Z724⟩,⟨(R u93 Z1494 93),(R (R Z5174 u56 56) u120 120),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u124 (R u108 Z2280 108) 124),Z6134,(R u124 (R u108 Z2280 108) 124),(R u124 (R u108 Z2280 108) 124)⟩,⟨(R (R Z3235 u61 61) u64 64),Z6854,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3542,(R (R Z7297 u16 16) u80 80),(R u1 Z92 1)⟩,⟨(R u29 Z1057 29),Z4487,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1756,(R (R Z5477 u56 56) u120 120),Z1756,Z1756⟩,⟨(R u113 Z2517 113),(R (R Z6332 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z306,Z3759,(R (R (R Z7433 u16 16) u64 64) u80 80),Z306⟩,⟨Z1196,(R Z4754 u72 72),Z1196,Z1196⟩,⟨Z1937,(R (R Z5643 u56 56) u120 120),Z1937,Z1937⟩,⟨(R u113 Z2720 113),(R Z6492 u64 64),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u12 Z522 12),(R Z3982 u72 72),Z7609,(R u12 Z522 12)⟩,⟨Z1382,(R (R (R Z4890 u56 56) u72 72) u120 120),Z1382,Z1382⟩,⟨(R u109 Z2116 109),Z5990,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R Z3020 u60 60),Z6704,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4215,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u62 (R u29 Z1510 29) 62),Z5222,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u109 Z2321 109),(R (R Z6173 u16 16) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u124 Z3309 124),(R (R Z6937 u16 16) u80 80),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3595,Z7318,(R u65 Z130 65)⟩,⟨Z1114,(R (R Z4538 u56 56) u120 120),Z1114,Z1114⟩,⟨Z1815,Z5527,Z1815,Z1815⟩,⟨(R u113 Z2550 113),Z6366,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z359,Z3800,(R (R Z7455 u16 16) u80 80),Z359⟩,⟨(R u84 Z1238 84),(R Z4777 u72 72),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z1967,Z5708,Z1967,Z1967⟩,⟨(R (R Z2784 u120 120) u126 126),Z6536,(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨(R Z563 u76 76),(R Z4012 u72 72),Z7691,(R Z563 u76 76)⟩,⟨(R u12 Z1419 12),Z5090,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u108 Z2176 108),Z6038,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨Z3043,Z6770,Z3043,Z3043⟩⟩,⟨⟨Z928,Z4314,Z928,Z928⟩,⟨(R u29 Z1568 29),Z5249,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2385 45),Z6212,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3352,Z7060,Z3352,Z3352⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3373,(R (R Z7074 u16 16) u80 80),(R u1 Z8 1)⟩,⟨Z954,Z4320,Z954,Z954⟩,⟨(R u93 Z1583 93),Z5262,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6224,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨(R u12 Z159 12),Z3616,Z7345,(R u12 Z159 12)⟩,⟨Z1122,Z4562,Z1122,Z1122⟩,⟨Z1824,Z5537,Z1824,Z1824⟩,⟨(R u113 Z2555 113),Z6384,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z369,Z3816,(R (R Z7462 u16 16) u80 80),Z369⟩,⟨(R u29 Z1266 29),(R Z4801 u72 72),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z1972,(R (R Z5721 u56 56) u120 120),Z1972,Z1972⟩,⟨Z2805,Z6550,Z2805,Z2805⟩⟩,⟨⟨(R u12 Z579 12),(R Z4026 u72 72),Z7709,(R u12 Z579 12)⟩,⟨(R u124 Z1443 124),Z5103,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨Z2189,Z6054,Z2189,Z2189⟩,⟨(R u124 (R u108 Z3081 108) 124),(R (R Z6780 u16 16) u80 80),(R u124 (R u108 Z3081 108) 124),(R u124 (R u108 Z3081 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3455,Z7180,(R u65 Z32 65)⟩,⟨(R u84 Z1018 84),Z4385,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1641,(R (R Z5309 u56 56) u120 120),Z1641,Z1641⟩,⟨(R u108 Z2467 108),Z6270,(R u108 Z2467 108),(R u108 Z2467 108)⟩⟩,⟨⟨Z250,Z3656,(R (R Z7400 u16 16) u80 80),Z250⟩,⟨Z1145,Z4620,Z1145,Z1145⟩,⟨(R u108 Z1852 108),(R (R Z5583 u56 56) u120 120),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u113 Z2602 113),Z6428,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z459,Z3852,(R (R (R Z7487 u16 16) u64 64) u80 80),Z459⟩,⟨Z1327,(R Z4826 u72 72),Z1327,Z1327⟩,⟨(R u103 Z2019 103),(R (R Z5785 u56 56) u120 120),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R Z2916 u61 61),Z6592,(R Z2916 u61 61),(R Z2916 u61 61)⟩⟩,⟨⟨(R Z692 u16 16),Z4142,(R Z7775 u64 64),(R Z692 u16 16)⟩,⟨(R (R u29 Z1483 29) u61 61),Z5143,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨Z2231,Z6108,Z2231,Z2231⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6830,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3501,Z7248,(R u65 Z65 65)⟩,⟨(R u84 Z1034 84),Z4451,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5448,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2506 113),(R (R Z6310 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z292,Z3713,(R (R Z7421 u16 16) u80 80),Z292⟩,⟨Z1172,Z4690,Z1172,Z1172⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5618,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R (R (R Z2653 u20 20) u56 56) u60 60),Z6462,(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R (R Z2653 u20 20) u56 56) u60 60)⟩⟩,⟨⟨(R Z507 u76 76),Z3880,Z7535,(R Z507 u76 76)⟩,⟨Z1362,(R (R (R Z4855 u56 56) u72 72) u120 120),Z1362,Z1362⟩,⟨(R u103 Z2057 103),Z5958,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u124 Z2986 124),Z6662,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R Z771 u80 80),Z4196,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1499 93),(R (R Z5183 u56 56) u120 120),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2303 45),Z6148,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3246,(R Z6873 u64 64),Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3564,(R (R Z7304 u16 16) u80 80),(R u1 Z103 1)⟩,⟨(R u93 Z1082 93),(R (R Z4499 u56 56) u120 120),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1762,(R (R Z5505 u56 56) u120 120),Z1762,Z1762⟩,⟨(R u49 Z2523 49),(R (R Z6341 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z340,Z3764,(R (R Z7439 u16 16) u80 80),Z340⟩,⟨Z1201,(R Z4759 u72 72),Z1201,Z1201⟩,⟨(R Z1950 u46 46),(R (R Z5659 u56 56) u120 120),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨Z2744,Z6502,Z2744,Z2744⟩⟩,⟨⟨Z550,(R Z3993 u72 72),(R Z7651 u64 64),Z550⟩,⟨Z1402,Z5060,Z1402,Z1402⟩,⟨Z2156,Z6000,Z2156,Z2156⟩,⟨(R u124 Z3026 124),(R (R Z6749 u16 16) u80 80),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R Z906 u20 20),Z4226,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u93 Z1532 93),Z5230,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2326 109),Z6182,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3320,(R (R Z6944 u16 16) u80 80),Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3385,(R (R Z7080 u16 16) u80 80),(R u65 Z20 65)⟩,⟨(R Z960 u20 20),Z4332,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u93 Z1593 93),Z5270,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2420 109),Z6238,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3620,Z7356,(R (R Z189 u72 72) u76 76)⟩,⟨Z1132,(R (R Z4575 u56 56) u120 120),Z1132,Z1132⟩,⟨Z1831,Z5546,Z1831,Z1831⟩,⟨Z2574,Z6394,Z2574,Z2574⟩⟩,⟨⟨(R Z377 u16 16),Z3822,(R (R (R Z7467 u16 16) u64 64) u80 80),(R Z377 u16 16)⟩,⟨(R u93 Z1287 93),(R Z4806 u72 72),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1976,Z5737,Z1976,Z1976⟩,⟨(R u103 Z2827 103),Z6558,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u44 44),(R (R (R Z4033 u56 56) u72 72) u120 120),Z7739,(R (R (R u12 Z590 12) u16 16) u44 44)⟩,⟨(R u84 Z1450 84),(R (R Z5111 u56 56) u120 120),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R Z2211 u44 44),Z6066,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u124 Z3085 124),(R (R Z6784 u16 16) u80 80),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3462,(R (R Z7191 u16 16) u80 80),(R u1 Z37 1)⟩,⟨(R u84 Z1022 84),Z4402,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1654,Z5422,Z1654,Z1654⟩,⟨Z2475,Z6280,Z2475,Z2475⟩⟩,⟨⟨Z261,Z3674,(R (R Z7405 u16 16) u80 80),Z261⟩,⟨Z1149,Z4656,Z1149,Z1149⟩,⟨Z1856,(R (R Z5594 u56 56) u120 120),Z1856,Z1856⟩,⟨(R u113 Z2612 113),Z6436,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z465,Z3856,Z7495,Z465⟩,⟨Z1345,(R Z4831 u72 72),Z1345,Z1345⟩,⟨(R u103 Z2025 103),Z5810,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u113 Z2934 113),(R Z6600 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z714,Z4154,(R Z7807 u64 64),Z714⟩,⟨(R u93 Z1487 93),Z5150,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u108 Z2269 108),Z6118,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64),Z6839,(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3524,Z7259,(R u65 Z69 65)⟩,⟨(R u84 Z1038 84),(R (R Z4455 u56 56) u120 120),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1735,Z5459,Z1735,Z1735⟩,⟨(R u113 Z2510 113),(R (R Z6316 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R Z296 u72 72),Z3722,(R (R Z7425 u16 16) u80 80),(R Z296 u72 72)⟩,⟨Z1183,Z4706,Z1183,Z1183⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5624,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u124 (R u84 Z2669 84) 124),Z6474,(R u124 (R u84 Z2669 84) 124),(R u124 (R u84 Z2669 84) 124)⟩⟩,⟨⟨(R Z511 u76 76),Z3885,Z7567,(R Z511 u76 76)⟩,⟨Z1369,(R Z4862 u72 72),Z1369,Z1369⟩,⟨Z2083,Z5968,Z2083,Z2083⟩,⟨Z2999,Z6674,Z2999,Z2999⟩⟩,⟨⟨Z776,Z4203,Z776,Z776⟩,⟨(R u29 Z1503 29),Z5210,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2314 109),Z6156,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3259,(R (R Z6917 u16 16) u80 80),Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3574,Z7308,(R u65 Z117 65)⟩,⟨Z1099,Z4515,Z1099,Z1099⟩,⟨(R Z1787 u39 39),Z5516,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u49 Z2527 49),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u103 Z344 103),Z3771,(R (R Z7444 u16 16) u80 80),(R u103 Z344 103)⟩,⟨Z1215,(R Z4769 u72 72),Z1215,Z1215⟩,⟨Z1960,(R (R Z5676 u56 56) u120 120),Z1960,Z1960⟩,⟨(R u62 Z2754 62),Z6518,(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z556,(R Z4002 u72 72),Z7664,Z556⟩,⟨Z1409,Z5064,Z1409,Z1409⟩,⟨(R u108 Z2164 108),Z6014,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u124 Z3031 124),Z6755,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R u84 Z921 84),(R (R Z4237 u56 56) u120 120),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u29 Z1555 29),Z5238,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2359 109),Z6194,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3328,Z6950,Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3403,Z7085,(R u65 Z24 65)⟩,⟨(R u84 Z970 84),(R (R Z4355 u56 56) u120 120),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1606,(R (R Z5281 u56 56) u120 120),Z1606,Z1606⟩,⟨(R u109 Z2424 109),Z6248,(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨Z218,Z3639,Z7372,Z218⟩,⟨Z1136,Z4603,Z1136,Z1136⟩,⟨(R Z1842 u44 44),Z5558,(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨(R u49 Z2578 49),Z6408,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3830,(R (R (R Z7478 u16 16) u64 64) u80 80),(R u1 Z408 1)⟩,⟨Z1307,(R Z4813 u72 72),Z1307,Z1307⟩,⟨(R u103 Z2008 103),(R (R Z5743 u56 56) u120 120),(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨Z2831,Z6570,Z2831,Z2831⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4046 u72 72),Z7745,(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1468 29),Z5122,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u108 Z2219 108),Z6082,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u124 (R u108 Z3090 108) 124),(R (R Z6789 u16 16) u80 80),(R u124 (R u108 Z3090 108) 124),(R u124 (R u108 Z3090 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3467,(R (R Z7196 u16 16) u80 80),(R u1 Z41 1)⟩,⟨(R u84 Z1026 84),(R (R Z4408 u56 56) u120 120),(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨(R Z1658 u80 80),Z5430,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u49 Z2491 49),(R (R Z6296 u16 16) u80 80),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z267,Z3691,(R (R Z7409 u16 16) u80 80),Z267⟩,⟨Z1158,Z4670,Z1158,Z1158⟩,⟨Z1860,Z5601,Z1860,Z1860⟩,⟨(R u113 Z2616 113),Z6444,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u12 Z475 12),Z3868,Z7512,(R u12 Z475 12)⟩,⟨Z1353,(R Z4839 u72 72),Z1353,Z1353⟩,⟨(R u103 Z2029 103),(R (R Z5849 u56 56) u120 120),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u62 Z2952 62),Z6614,(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨(R Z720 u80 80),Z4166,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1491 93),Z5159,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u124 (R u108 Z2274 108) 124),Z6128,(R u124 (R u108 Z2274 108) 124),(R u124 (R u108 Z2274 108) 124)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z6847 u64 64),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3536,(R (R Z7294 u16 16) u80 80),(R u1 Z89 1)⟩,⟨Z1042,Z4471,Z1042,Z1042⟩,⟨Z1750,(R (R Z5469 u56 56) u120 120),Z1750,Z1750⟩,⟨(R u113 Z2514 113),(R (R Z6328 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z300,Z3739,(R (R Z7430 u16 16) u80 80),Z300⟩,⟨Z1193,(R (R Z4720 u56 56) u120 120),Z1193,Z1193⟩,⟨Z1930,Z5637,Z1930,Z1930⟩,⟨(R Z2705 u61 61),Z6486,(R Z2705 u61 61),(R Z2705 u61 61)⟩⟩,⟨⟨(R u12 Z516 12),(R (R Z3959 u56 56) u120 120),Z7589,(R u12 Z516 12)⟩,⟨Z1376,(R Z4884 u72 72),Z1376,Z1376⟩,⟨Z2107,Z5976,Z2107,Z2107⟩,⟨Z3016,Z6692,Z3016,Z3016⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4210,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u62 (R u29 Z1507 29) 62),Z5216,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u109 Z2318 109),Z6164,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u124 Z3296 124),(R (R Z6934 u16 16) u80 80),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3591,Z7314,(R u65 Z127 65)⟩,⟨Z1108,Z4526,Z1108,Z1108⟩,⟨(R u103 Z1796 103),Z5522,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u49 Z2531 49),Z6358,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z354,Z3794,(R (R Z7451 u16 16) u80 80),Z354⟩,⟨(R u84 Z1228 84),(R Z4773 u72 72),(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z1964,(R (R Z5698 u56 56) u120 120),Z1964,Z1964⟩,⟨(R (R Z2781 u120 120) u126 126),Z6528,(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨(R Z560 u76 76),(R Z4007 u72 72),(R Z7686 u64 64),(R Z560 u76 76)⟩,⟨Z1413,Z5072,Z1413,Z1413⟩,⟨(R u108 Z2173 108),(R Z6028 u64 64),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z3037,(R (R Z6764 u16 16) u80 80),Z3037,Z3037⟩⟩,⟨⟨(R u84 Z925 84),Z4250,(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R u29 Z1565 29),Z5246,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R Z2381 u126 126),Z6202,(R Z2381 u126 126),(R Z2381 u126 126)⟩,⟨Z3337,Z7039,Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3437,Z7093,(R u65 Z28 65)⟩,⟨Z980,Z4373,Z980,Z980⟩,⟨(R (R Z1630 u16 16) u64 64),(R (R Z5299 u56 56) u120 120),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64),Z6258,(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64)⟩⟩,⟨⟨(R u65 Z232 65),Z3645,(R Z7376 u64 64),(R u65 Z232 65)⟩,⟨Z1140,(R (R Z4607 u56 56) u120 120),Z1140,Z1140⟩,⟨Z1847,Z5572,Z1847,Z1847⟩,⟨(R u49 Z2588 49),Z6416,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u65 Z441 65),Z3847,(R (R (R Z7482 u16 16) u64 64) u80 80),(R u65 Z441 65)⟩,⟨Z1317,(R Z4817 u72 72),Z1317,Z1317⟩,⟨(R u103 Z2012 103),(R (R Z5770 u56 56) u120 120),(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨Z2893,Z6582,Z2893,Z2893⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4132,Z7770,(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1473 29),Z5132,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u108 Z2224 108),Z6092,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u124 Z3096 124),Z6809,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3495,(R (R (R Z7201 u16 16) u64 64) u80 80),(R u1 Z45 1)⟩,⟨(R u84 Z1030 84),Z4430,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5439 u56 56) u120 120),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2497 49),(R (R Z6304 u16 16) u80 80),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z282,Z3707,(R (R Z7415 u16 16) u80 80),Z282⟩,⟨Z1167,(R (R Z4677 u56 56) u120 120),Z1167,Z1167⟩,⟨Z1871,Z5608,Z1871,Z1871⟩,⟨(R (R Z2649 u56 56) u60 60),Z6454,(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨Z502,Z3876,Z7522,Z502⟩,⟨Z1357,(R Z4848 u72 72),Z1357,Z1357⟩,⟨Z2045,(R (R Z5865 u56 56) u120 120),Z2045,Z2045⟩,⟨(R u62 Z2964 62),Z6654,(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨(R Z745 u16 16),(R (R Z4176 u56 56) u120 120),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1495 93),Z5177,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u124 (R u108 Z2282 108) 124),Z6136,(R u124 (R u108 Z2282 108) 124),(R u124 (R u108 Z2282 108) 124)⟩,⟨(R Z3237 u61 61),(R Z6855 u64 64),(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3545,(R (R Z7298 u16 16) u80 80),(R u1 Z99 1)⟩,⟨Z1065,Z4490,Z1065,Z1065⟩,⟨Z1757,(R (R Z5490 u56 56) u120 120),Z1757,Z1757⟩,⟨(R u113 Z2518 113),(R (R Z6334 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z308,Z3760,(R (R Z7434 u16 16) u80 80),Z308⟩,⟨Z1197,(R Z4755 u72 72),Z1197,Z1197⟩,⟨Z1940,Z5646,Z1940,Z1940⟩,⟨Z2731,Z6494,Z2731,Z2731⟩⟩,⟨⟨Z524,(R Z3983 u72 72),Z7610,Z524⟩,⟨Z1383,(R (R (R Z4894 u56 56) u72 72) u120 120),Z1383,Z1383⟩,⟨(R u109 Z2121 109),Z5992,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z3021 u60 60),(R (R Z6716 u16 16) u80 80),(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4216,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1527 93),Z5224,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2322 109),(R (R Z6174 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R (R Z3314 u120 120) u126 126),(R (R Z6938 u16 16) u80 80),(R (R Z3314 u120 120) u126 126),(R (R Z3314 u120 120) u126 126)⟩⟩⟩,⟨⟨⟨Z139,Z3596,Z7323,Z139⟩,⟨Z1116,(R (R Z4539 u56 56) u120 120),Z1116,Z1116⟩,⟨Z1818,(R (R Z5528 u56 56) u120 120),Z1818,Z1818⟩,⟨(R u113 Z2551 113),Z6368,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z360,Z3808,(R (R Z7456 u16 16) u80 80),Z360⟩,⟨(R (R Z1251 u72 72) u120 120),(R (R (R Z4780 u56 56) u72 72) u120 120),(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨Z1968,Z5711,Z1968,Z1968⟩,⟨(R Z2785 u126 126),Z6538,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z564,(R Z4015 u72 72),Z7697,Z564⟩,⟨(R u12 Z1425 12),Z5093,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u108 Z2177 108),(R (R Z6042 u16 16) u80 80),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3044,Z6771,Z3044,Z3044⟩⟩,⟨⟨Z929,Z4315,Z929,Z929⟩,⟨(R u29 Z1569 29),Z5251,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u45 Z2386 45),Z6216,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3353,(R (R Z7068 u16 16) u80 80),Z3353,Z3353⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3375,(R (R Z7076 u16 16) u80 80),(R u1 Z11 1)⟩,⟨(R Z957 u20 20),Z4322,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u93 Z1590 93),Z5263,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2411 109),Z6228,(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨(R Z164 u20 20),Z3617,(R Z7352 u64 64),(R Z164 u20 20)⟩,⟨Z1124,Z4563,Z1124,Z1124⟩,⟨Z1825,(R (R Z5538 u56 56) u120 120),Z1825,Z1825⟩,⟨(R u113 Z2556 113),Z6386,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z372,Z3818,(R (R Z7463 u16 16) u80 80),Z372⟩,⟨Z1278,(R Z4802 u72 72),Z1278,Z1278⟩,⟨Z1973,Z5724,Z1973,Z1973⟩,⟨(R (R Z2810 u39 39) u56 56),Z6552,(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),(R Z4030 u72 72),(R Z7722 u64 64),(R (R u12 Z586 12) u16 16)⟩,⟨(R u84 Z1444 84),Z5108,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨Z2205,Z6058,Z2205,Z2205⟩,⟨(R u124 Z3082 124),(R (R Z6781 u16 16) u80 80),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3456,(R (R Z7188 u16 16) u80 80),(R u65 Z34 65)⟩,⟨(R u84 Z1019 84),Z4386,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1643,Z5418,Z1643,Z1643⟩,⟨Z2469,Z6272,Z2469,Z2469⟩⟩,⟨⟨Z255,Z3665,(R (R Z7401 u16 16) u80 80),Z255⟩,⟨Z1146,Z4650,Z1146,Z1146⟩,⟨(R u108 Z1853 108),Z5589,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u113 Z2603 113),Z6430,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u12 Z460 12),Z3853,(R (R (R Z7488 u16 16) u64 64) u80 80),(R u12 Z460 12)⟩,⟨Z1328,(R Z4827 u72 72),Z1328,Z1328⟩,⟨(R u103 Z2021 103),(R (R Z5798 u56 56) u120 120),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u113 Z2921 113),Z6594,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R Z693 u16 16) u46 46),Z4143,(R Z7786 u64 64),(R (R Z693 u16 16) u46 46)⟩,⟨(R u93 Z1484 93),(R (R Z5144 u56 56) u120 120),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2232,(R (R Z6110 u16 16) u80 80),Z2232,Z2232⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6831,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3503,Z7249,(R u65 Z66 65)⟩,⟨(R u84 Z1035 84),Z4452,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5449,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2507 113),(R (R Z6312 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z293,Z3716,(R (R (R Z7422 u16 16) u64 64) u80 80),Z293⟩,⟨Z1173,(R (R Z4694 u56 56) u120 120),Z1173,Z1173⟩,⟨(R u109 Z1905 109),Z5619,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R (R (R Z2654 u20 20) u56 56) u60 60),Z6464,(R (R (R Z2654 u20 20) u56 56) u60 60),(R (R (R Z2654 u20 20) u56 56) u60 60)⟩⟩,⟨⟨(R Z508 u76 76),Z3881,Z7537,(R Z508 u76 76)⟩,⟨Z1363,(R Z4858 u72 72),Z1363,Z1363⟩,⟨(R u103 Z2058 103),Z5960,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u124 Z2987 124),Z6666,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R Z772 u80 80),Z4198,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1500,Z5186,Z1500,Z1500⟩,⟨(R u45 Z2305 45),Z6150,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3247,(R (R Z6886 u16 16) u80 80),Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3566,(R (R Z7305 u16 16) u80 80),(R u1 Z104 1)⟩,⟨(R u93 Z1083 93),(R (R Z4500 u56 56) u120 120),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1763,Z5509,Z1763,Z1763⟩,⟨(R u49 Z2524 49),(R (R Z6342 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u103 Z341 103),Z3765,(R (R Z7441 u16 16) u80 80),(R u103 Z341 103)⟩,⟨Z1203,(R Z4761 u72 72),Z1203,Z1203⟩,⟨Z1951,Z5662,Z1951,Z1951⟩,⟨(R u62 Z2751 62),Z6504,(R u62 Z2751 62),(R u62 Z2751 62)⟩⟩,⟨⟨Z551,(R Z3994 u72 72),Z7652,Z551⟩,⟨Z1406,Z5061,Z1406,Z1406⟩,⟨(R (R Z2157 u44 44) u46 46),Z6008,(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨(R u124 Z3028 124),Z6750,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R Z907 u20 20),Z4227,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u93 Z1534 93),(R (R Z5231 u56 56) u120 120),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2328 109),Z6184,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3325,(R (R (R Z6945 u16 16) u64 64) u80 80),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3395,(R (R (R Z7081 u16 16) u64 64) u80 80),(R u65 Z21 65)⟩,⟨Z962,Z4334,Z962,Z962⟩,⟨(R u93 Z1594 93),(R (R Z5273 u56 56) u120 120),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u109 Z2421 109),Z6242,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z194,Z3632,Z7362,Z194⟩,⟨Z1133,(R (R Z4576 u56 56) u120 120),Z1133,Z1133⟩,⟨Z1834,(R (R Z5547 u56 56) u120 120),Z1834,Z1834⟩,⟨Z2575,(R Z6398 u64 64),Z2575,Z2575⟩⟩,⟨⟨(R Z378 u16 16),Z3823,(R (R Z7474 u16 16) u80 80),(R Z378 u16 16)⟩,⟨(R u93 Z1292 93),(R Z4808 u72 72),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u103 Z2004 103),Z5738,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨Z2828,Z6560,Z2828,Z2828⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u44 44),(R (R (R Z4034 u56 56) u72 72) u120 120),(R Z7740 u64 64),(R (R (R u12 Z591 12) u16 16) u44 44)⟩,⟨(R u124 Z1452 124),Z5114,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R Z2212 u44 44),Z6068,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u124 (R u108 Z3086 108) 124),(R (R Z6785 u16 16) u80 80),(R u124 (R u108 Z3086 108) 124),(R u124 (R u108 Z3086 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3463,(R (R Z7192 u16 16) u80 80),(R u1 Z38 1)⟩,⟨(R u84 Z1023 84),(R (R Z4405 u56 56) u120 120),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R Z1655 u80 80),Z5424,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u108 Z2478 108),Z6284,(R u108 Z2478 108),(R u108 Z2478 108)⟩⟩,⟨⟨Z262,Z3675,(R (R Z7406 u16 16) u80 80),Z262⟩,⟨Z1151,(R (R Z4658 u56 56) u120 120),Z1151,Z1151⟩,⟨Z1857,Z5597,Z1857,Z1857⟩,⟨(R u113 Z2613 113),Z6438,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z466,Z3857,Z7503,Z466⟩,⟨Z1347,(R (R (R Z4834 u56 56) u72 72) u120 120),Z1347,Z1347⟩,⟨(R u103 Z2026 103),(R (R Z5813 u56 56) u120 120),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u113 Z2939 113),Z6606,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z715,Z4155,(R Z7811 u64 64),Z715⟩,⟨(R u93 Z1488 93),(R (R Z5153 u56 56) u120 120),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u108 Z2270 108),Z6120,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),Z6840,(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3528,Z7266,(R u65 Z70 65)⟩,⟨(R u84 Z1039 84),(R (R Z4456 u56 56) u120 120),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1736,(R (R Z5460 u56 56) u120 120),Z1736,Z1736⟩,⟨(R u113 Z2511 113),(R (R Z6318 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R Z297 u72 72),Z3733,(R (R Z7426 u16 16) u80 80),(R Z297 u72 72)⟩,⟨Z1184,Z4708,Z1184,Z1184⟩,⟨Z1924,Z5632,Z1924,Z1924⟩,⟨(R u124 (R u84 Z2674 84) 124),Z6478,(R u124 (R u84 Z2674 84) 124),(R u124 (R u84 Z2674 84) 124)⟩⟩,⟨⟨Z512,Z3886,(R Z7577 u64 64),Z512⟩,⟨Z1370,(R (R (R Z4864 u56 56) u72 72) u120 120),Z1370,Z1370⟩,⟨(R u45 Z2084 45),(R (R Z5970 u16 16) u80 80),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z3011,Z6676,Z3011,Z3011⟩⟩,⟨⟨Z830,Z4206,Z830,Z830⟩,⟨(R u62 (R u29 Z1504 29) 62),Z5211,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u109 Z2315 109),Z6158,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3260,(R Z6931 u64 64),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3575,Z7309,(R u65 Z118 65)⟩,⟨Z1102,Z4516,Z1102,Z1102⟩,⟨(R Z1788 u39 39),(R (R Z5517 u56 56) u120 120),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2528 49),Z6350,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u103 Z345 103),Z3773,(R (R Z7445 u16 16) u80 80),(R u103 Z345 103)⟩,⟨(R (R Z1223 u20 20) u56 56),(R Z4770 u72 72),(R (R Z1223 u20 20) u56 56),(R (R Z1223 u20 20) u56 56)⟩,⟨Z1961,Z5679,Z1961,Z1961⟩,⟨(R Z2757 u56 56),Z6520,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z557,(R Z4003 u72 72),Z7665,Z557⟩,⟨Z1410,Z5066,Z1410,Z1410⟩,⟨(R u108 Z2165 108),Z6016,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u124 Z3032 124),Z6756,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R u84 Z922 84),(R (R Z4238 u56 56) u120 120),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u29 Z1556 29),Z5240,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2360 109),Z6196,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3331,Z6951,Z3331,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3427,Z7086,(R u65 Z25 65)⟩,⟨(R u84 Z971 84),(R (R Z4356 u56 56) u120 120),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R Z1627 u16 16),Z5284,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨Z2435,Z6252,Z2435,Z2435⟩⟩,⟨⟨(R u65 Z221 65),Z3641,Z7373,(R u65 Z221 65)⟩,⟨Z1137,Z4604,Z1137,Z1137⟩,⟨(R Z1844 u44 44),Z5567,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u49 Z2579 49),Z6410,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z429,Z3841,(R (R Z7479 u16 16) u80 80),Z429⟩,⟨Z1309,(R Z4814 u72 72),Z1309,Z1309⟩,⟨(R u103 Z2009 103),Z5746,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u103 Z2832 103),Z6572,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4122,Z7746,(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1469 29),(R (R Z5123 u56 56) u120 120),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u108 Z2220 108),Z6086,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨(R u124 (R u108 Z3092 108) 124),(R (R Z6790 u16 16) u80 80),(R u124 (R u108 Z3092 108) 124),(R u124 (R u108 Z3092 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3488,(R (R Z7197 u16 16) u80 80),(R u1 Z42 1)⟩,⟨(R u84 Z1027 84),Z4422,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1659,Z5434,Z1659,Z1659⟩,⟨(R u49 Z2493 49),(R (R Z6298 u16 16) u80 80),(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z268,Z3694,(R (R (R Z7410 u16 16) u64 64) u80 80),Z268⟩,⟨Z1160,Z4674,Z1160,Z1160⟩,⟨(R u108 Z1862 108),Z5603,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u113 Z2617 113),(R Z6448 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z478,Z3873,Z7513,Z478⟩,⟨Z1354,(R Z4840 u72 72),Z1354,Z1354⟩,⟨Z2030,(R (R Z5853 u56 56) u120 120),Z2030,Z2030⟩,⟨(R u62 Z2953 62),Z6616,(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨(R Z721 u80 80),(R (R Z4173 u56 56) u120 120),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1492 93),(R (R Z5161 u56 56) u120 120),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u124 (R u108 Z2276 108) 124),Z6130,(R u124 (R u108 Z2276 108) 124),(R u124 (R u108 Z2276 108) 124)⟩,⟨(R (R Z3233 u61 61) u64 64),Z6848,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3538,(R (R Z7295 u16 16) u80 80),(R u1 Z90 1)⟩,⟨(R u29 Z1044 29),Z4476,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1751,Z5474,Z1751,Z1751⟩,⟨(R u113 Z2515 113),(R (R Z6329 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z302,Z3756,(R (R Z7431 u16 16) u80 80),Z302⟩,⟨Z1194,(R Z4751 u72 72),Z1194,Z1194⟩,⟨Z1931,(R (R Z5639 u56 56) u120 120),Z1931,Z1931⟩,⟨(R u113 Z2708 113),Z6488,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u12 Z518 12),(R Z3978 u72 72),Z7597,(R u12 Z518 12)⟩,⟨Z1380,(R (R (R Z4885 u56 56) u72 72) u120 120),Z1380,Z1380⟩,⟨(R u109 Z2110 109),Z5980,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z3017,Z6694,Z3017,Z3017⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4211,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1508 29),(R (R Z5218 u56 56) u120 120),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2319 109),Z6170,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u124 Z3297 124),(R (R Z6935 u16 16) u80 80),(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3593,Z7316,(R u65 Z128 65)⟩,⟨Z1111,Z4527,Z1111,Z1111⟩,⟨(R u103 Z1808 103),Z5523,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2532 49),Z6360,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z356,Z3795,(R (R (R Z7452 u16 16) u64 64) u80 80),Z356⟩,⟨Z1229,(R Z4774 u72 72),Z1229,Z1229⟩,⟨Z1965,Z5701,Z1965,Z1965⟩,⟨(R (R Z2782 u120 120) u126 126),(R Z6530 u64 64),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨(R Z561 u76 76),(R Z4008 u72 72),Z7688,(R Z561 u76 76)⟩,⟨Z1414,Z5088,Z1414,Z1414⟩,⟨(R u108 Z2174 108),Z6030,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨Z3038,Z6766,Z3038,Z3038⟩⟩,⟨⟨Z926,Z4252,Z926,Z926⟩,⟨(R u29 Z1566 29),Z5247,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2382,Z6204,Z2382,Z2382⟩,⟨Z3339,(R (R Z7053 u16 16) u80 80),Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3451,(R Z7151 u64 64),(R u65 Z29 65)⟩,⟨Z988,Z4376,Z988,Z988⟩,⟨(R (R Z1631 u16 16) u64 64),Z5302,(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),Z6260,(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩⟩,⟨⟨(R u65 Z233 65),Z3647,(R Z7387 u64 64),(R u65 Z233 65)⟩,⟨Z1142,(R (R Z4608 u56 56) u120 120),Z1142,Z1142⟩,⟨Z1848,(R (R Z5573 u56 56) u120 120),Z1848,Z1848⟩,⟨(R u49 Z2589 49),Z6418,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3848,(R (R Z7484 u16 16) u80 80),(R u65 Z446 65)⟩,⟨Z1321,(R Z4819 u72 72),Z1321,Z1321⟩,⟨(R u103 Z2013 103),Z5773,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u49 Z2895 49),Z6584,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4134,Z7771,(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1474 29),Z5133,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u108 Z2225 108),Z6094,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u124 (R u108 Z3097 108) 124),Z6810,(R u124 (R u108 Z3097 108) 124),(R u124 (R u108 Z3097 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3496,Z7219,(R u65 Z62 65)⟩,⟨(R u84 Z1031 84),Z4434,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5442,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2500 49),(R (R Z6306 u16 16) u80 80),(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨Z283,Z3708,(R (R Z7418 u16 16) u80 80),Z283⟩,⟨Z1169,(R (R Z4678 u56 56) u120 120),Z1169,Z1169⟩,⟨(R u45 Z1879 45),Z5610,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R (R (R Z2650 u20 20) u56 56) u60 60),Z6456,(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R (R Z2650 u20 20) u56 56) u60 60)⟩⟩,⟨⟨Z503,Z3877,Z7528,Z503⟩,⟨Z1358,(R Z4849 u72 72),Z1358,Z1358⟩,⟨Z2048,(R (R Z5894 u16 16) u80 80),Z2048,Z2048⟩,⟨(R u62 Z2965 62),Z6656,(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨(R Z746 u16 16),Z4186,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1496 93),Z5178,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u124 (R u108 Z2285 108) 124),Z6138,(R u124 (R u108 Z2285 108) 124),(R u124 (R u108 Z2285 108) 124)⟩,⟨Z3242,Z6857,Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3546,(R (R Z7299 u16 16) u80 80),(R u1 Z100 1)⟩,⟨(R u93 Z1070 93),Z4492,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1759,(R (R Z5495 u56 56) u120 120),Z1759,Z1759⟩,⟨(R u113 Z2519 113),(R (R Z6336 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z321,Z3761,(R (R Z7435 u16 16) u80 80),Z321⟩,⟨Z1198,(R Z4756 u72 72),Z1198,Z1198⟩,⟨Z1943,(R (R Z5649 u56 56) u120 120),Z1943,Z1943⟩,⟨Z2734,Z6496,Z2734,Z2734⟩⟩,⟨⟨Z529,(R Z3990 u72 72),(R Z7611 u64 64),Z529⟩,⟨Z1394,(R Z4897 u72 72),Z1394,Z1394⟩,⟨(R u109 Z2122 109),Z5994,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z3022 u60 60),Z6732,(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4218,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1528 93),Z5225,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2323 109),(R (R Z6176 u16 16) u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3317,(R (R Z6940 u16 16) u80 80),Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z141,Z3613,Z7324,Z141⟩,⟨Z1118,(R (R Z4540 u56 56) u120 120),Z1118,Z1118⟩,⟨Z1819,Z5531,Z1819,Z1819⟩,⟨(R u113 Z2552 113),Z6378,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z363,Z3810,(R (R Z7458 u16 16) u80 80),Z363⟩,⟨Z1254,(R Z4783 u72 72),Z1254,Z1254⟩,⟨Z1969,(R (R Z5713 u56 56) u120 120),Z1969,Z1969⟩,⟨(R (R Z2786 u120 120) u126 126),Z6540,(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨(R u12 Z567 12),(R Z4016 u72 72),Z7699,(R u12 Z567 12)⟩,⟨(R (R Z1435 u20 20) u60 60),Z5096,(R (R Z1435 u20 20) u60 60),(R (R Z1435 u20 20) u60 60)⟩,⟨Z2180,(R (R Z6044 u16 16) u80 80),Z2180,Z2180⟩,⟨Z3051,Z6773,Z3051,Z3051⟩⟩,⟨⟨Z934,Z4316,Z934,Z934⟩,⟨(R u93 Z1580 93),Z5253,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2394 45),Z6218,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3357,(R (R Z7069 u16 16) u80 80),Z3357,Z3357⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38106 ok38106)
