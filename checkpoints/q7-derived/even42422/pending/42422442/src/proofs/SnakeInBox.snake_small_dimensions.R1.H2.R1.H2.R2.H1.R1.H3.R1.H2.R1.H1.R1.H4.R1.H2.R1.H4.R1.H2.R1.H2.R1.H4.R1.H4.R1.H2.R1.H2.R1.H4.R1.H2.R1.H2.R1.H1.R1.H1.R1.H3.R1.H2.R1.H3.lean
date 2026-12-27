import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s37458 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178857) (lf 57349) (lf 57349)) (node (lf 100616656707719) (lf 7084306408210998558736) (lf 100616656707719) (lf 100616656707719)) (node (lf 57729259970569) (lf 7896026214343152943150) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449927727) (lf 138004682096696) (lf 7449927727) (lf 7449927727))) (node (node (lf 22541129293831) (lf 900809546275553310) (lf 22541129293831) (lf 22541129293831)) (node (lf 1062944631225090188) (lf 9298167898639304491024) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 7986667543) (lf 7896071254737473241142) (lf 7986667543) (lf 7986667543)) (node (lf 8121147495) (lf 90169349013516) (lf 8121147495) (lf 8121147495))) (node (node (lf 11745353871) (lf 1116999921649516590) (lf 11745353871) (lf 11745353871)) (node (lf 105015642742935) (lf 131951999451166) (lf 105015642742935) (lf 105015642742935)) (node (lf 1826975) (lf 8855401035659521736776) (lf 1826975) (lf 1826975)) (node (lf 1157563658807279808) (lf 1153035863883120662) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 1237129) (lf 14227767363) (lf 1237129) (lf 1237129)) (node (lf 4362592287) (lf 9298113868637915480104) (lf 4362592287) (lf 4362592287)) (node (lf 1908841) (lf 16845537300) (lf 1908841) (lf 1908841)) (node (lf 3375405) (lf 1107999865461932088) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1597575) (lf 3219847) (lf 1597575) (lf 1597575)) (node (lf 57728185999399) (lf 6715398548333900709904) (lf 57728185999399) (lf 57728185999399)) (node (lf 1663115) (lf 116559910174766) (lf 1663115) (lf 1663115)) (node (lf 1657386792662138960) (lf 138004279394374) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 11342520453) (lf 1116999920575774750) (lf 11342520453) (lf 11342520453)) (node (lf 131403384938639) (lf 9297915704756752678942) (lf 131403384938639) (lf 131403384938639)) (node (lf 8120885321) (lf 138550679928886) (lf 8120885321) (lf 8120885321)) (node (lf 1117028513516142774) (lf 936825693676290060) (lf 1117028513516142774) (lf 1117028513516142774))) (node (node (lf 9731940489) (lf 864791194952532022) (lf 9731940489) (lf 9731940489)) (node (lf 66524816023605) (lf 9298275992726942973982) (lf 66524816023605) (lf 66524816023605)) (node (lf 1990885) (lf 138553498501216) (lf 1990885) (lf 1990885)) (node (lf 3383707) (lf 1153049058962374692) (lf 3383707) (lf 3383707))) (node (node (lf 10551960982613777367054) (lf 16913031292) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1441187619047702584) (lf 7822230229749414133804) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 128108608430249) (lf 1130531059885998102) (lf 128108608430249) (lf 128108608430249)) (node (lf 3506491) (lf 9076843033735778336848) (lf 3506491) (lf 3506491)))) (node (node (node (lf 4630683653) (lf 756694357259911184) (lf 4630683653) (lf 4630683653)) (node (lf 1044928033423917192) (lf 7379517363785671557136) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 62128917192777) (lf 7084369478396991160372) (lf 62128917192777) (lf 62128917192777)) (node (lf 1153054011597586640) (lf 90169080578056) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 3020005387) (lf 963877533915988008) (lf 3020005387) (lf 3020005387)) (node (lf 16308953267) (lf 7084360459103108497438) (lf 16308953267) (lf 16308953267)) (node (lf 1810587) (lf 9150485886046581620800) (lf 1810587) (lf 1810587)) (node (lf 2072827) (lf 140747018272782) (lf 2072827) (lf 2072827))) (node (node (lf 5704687637) (lf 1135014320695902262) (lf 5704687637) (lf 5704687637)) (node (lf 2056381) (lf 8264925063722461151272) (lf 2056381) (lf 2056381)) (node (lf 7047258149) (lf 9150666042126304673878) (lf 7047258149) (lf 7047258149)) (node (lf 3178773) (lf 13959299128) (lf 3178773) (lf 3178773))) (node (node (lf 352291) (lf 1117010366271782998) (lf 352291) (lf 352291)) (node (lf 1613893) (lf 8855301941074556616748) (lf 1613893) (lf 1613893)) (node (lf 9150666052578913616040) (lf 1130511269750145062) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3162439))) (node (node (node (lf 2617319431) (lf 1008895936393117712) (lf 2617319431) (lf 2617319431)) (node (lf 24741897609229) (lf 8855337954478412857360) (lf 24741897609229) (lf 24741897609229)) (node (lf 16309215443) (lf 8855337974269622157364) (lf 16309215443) (lf 16309215443)) (node (lf 16980582581) (lf 1062924286098341896) (lf 16980582581) (lf 16980582581))) (node (node (lf 17043571204103) (lf 1135001675037114412) (lf 17043571204103) (lf 17043571204103)) (node (lf 1499191) (lf 7379562407478526738462) (lf 1499191) (lf 1499191)) (node (lf 761941) (lf 9298122889031309770816) (lf 761941) (lf 761941)) (node (lf 210014640652350) (lf 10066788374) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 10256777044239291965446) (lf 1080969474624847936) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 8389140541) (lf 7896071247040891846696) (lf 8389140541) (lf 8389140541)) (node (lf 7449944167) (lf 1130531058946473992) (lf 7449944167) (lf 7449944167)) (node (lf 3440927) (lf 127557308317776) (lf 3440927) (lf 3440927))) (node (node (lf 99517413499013) (lf 1135043456478969976) (lf 99517413499013) (lf 99517413499013)) (node (lf 98531217821732469624815622) (lf 9298113870836938735660) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 139104127639725) (lf 16846225512) (lf 139104127639725) (lf 139104127639725)) (lf 3293529)))) (node (node (node (node (lf 155659) (lf 3285391) (lf 155659) (lf 155659)) (node (lf 127005875364007) (lf 9150341744470226436112) (lf 127005875364007) (lf 127005875364007)) (node (lf 128107132035269) (lf 105564793733166) (lf 128107132035269) (lf 128107132035269)) (node (lf 16175194343) (lf 107762541969476) (lf 16175194343) (lf 16175194343))) (node (node (lf 40134926016521) (lf 13087522846) (lf 40134926016521) (lf 40134926016521)) (node (lf 1433647) (lf 6346436652957855711262) (lf 1433647) (lf 1433647)) (node (lf 103367511432038389123694614) (lf 9298023804341949300790) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 7986896983) (lf 9395699724) (lf 7986896983) (lf 7986896983))) (node (node (lf 44531361898509) (lf 864790095440904244) (lf 44531361898509) (lf 44531361898509)) (node (lf 1107989974220161190) (lf 8265096195010743402526) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 141302345490641) (lf 9298276015816687157320) (lf 141302345490641) (lf 141302345490641)) (node (lf 3195139) (lf 11006312484) (lf 3195139) (lf 3195139))) (node (node (lf 1269907) (lf 14362001475) (lf 1269907) (lf 1269907)) (node (lf 516151) (lf 8855446054063609479208) (lf 516151) (lf 516151)) (node (lf 66527500509225) (lf 137998641971220) (lf 66527500509225) (lf 66527500509225)) (node (lf 3457327) (lf 936856480001867844) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1335443) (lf 3441021) (lf 1335443) (lf 1335443)) (node (lf 57727112224777) (lf 7822203192758487072784) (lf 57727112224777) (lf 57727112224777)) (node (lf 16040845521) (lf 136351119769646) (lf 16040845521) (lf 16040845521)) (node (lf 141303419363561) (lf 17181139014) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 110512261177481) (lf 774711505823563816) (lf 110512261177481) (lf 110512261177481)) (node (lf 1071961176664260750) (lf 94568603549726) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 8120967241) (lf 9298113876334496874550) (lf 8120967241) (lf 8120967241)) (node (lf 1112522164304265398) (lf 81373390077966) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 936828446616682632) (lf 13087719478) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 11511308765289750364200) (lf 7379472340983537303592) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 1990887) (lf 8855401042256591503444) (lf 1990887) (lf 1990887)) (node (lf 3260681) (lf 114360350015526) (lf 3260681) (lf 3260681))) (node (node (lf 12819095695) (lf 963886881576763476) (lf 12819095695) (lf 12819095695)) (node (lf 175926223028280) (lf 7084369473998944649260) (lf 175926223028280) (lf 175926223028280)) (node (lf 136904835899593) (lf 11007123492) (lf 136904835899593) (lf 136904835899593)) (node (lf 3408193) (lf 1153056760107286632) (lf 3408193) (lf 3408193)))) (node (node (node (lf 11074084997) (lf 810737552788455440) (lf 11074084997) (lf 11074084997)) (node (lf 3154485291) (lf 8264961079325340647440) (lf 3154485291) (lf 3154485291)) (node (lf 1513271052884049936) (lf 8855256909476329340980) (lf 1513271052884049936) (lf 1513271052884049936)) (node (lf 1990835) (lf 747672309632122888) (lf 1990835) (lf 1990835))) (node (node (lf 9887652990688889487364) (lf 1134999476013858856) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 31339638579237) (lf 8264952079822667284510) (lf 31339638579237) (lf 31339638579237)) (node (lf 1826971) (lf 123158187999296) (lf 1826971) (lf 1826971)) (node (lf 208915598770236) (lf 9932570644) (lf 208915598770236) (lf 208915598770236))) (node (node (lf 117110136283283) (lf 12885450816) (lf 117110136283283) (lf 117110136283283)) (node (lf 2056383) (lf 7379508369780556333096) (lf 2056383) (lf 2056383)) (node (lf 13134568226422339960868) (lf 9298276029010826690656) (lf 13134568226422339960868) (lf 13134568226422339960868)) (node (lf 3211543) (lf 16509747256) (lf 3211543) (lf 3211543))) (node (node (lf 1400995) (lf 1135024762163740739) (lf 1400995) (lf 1400995)) (node (lf 11953940565910645915652) (lf 7822320301741961707564) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15906726091) (lf 1130533259983028262) (lf 15906726091) (lf 15906726091)) (lf 3293511))) (node (node (node (lf 2617434119) (lf 1134996725959720976) (lf 2617434119) (lf 2617434119)) (node (lf 11068316684945203691532) (lf 117657408552976) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 1744981) (lf 131953475846196) (lf 1744981) (lf 1744981)) (node (lf 16980418773) (lf 8560172030501967134728) (lf 16980418773) (lf 16980418773))) (node (node (lf 25840603750407) (lf 900815593925050414) (lf 25840603750407) (lf 25840603750407)) (node (lf 65424767508519) (lf 9150449838557864919070) (lf 65424767508519) (lf 65424767508519)) (node (lf 16980353237) (lf 9150666030031676768320) (lf 16980353237) (lf 16980353237)) (node (lf 141304224751857) (lf 127553416003606) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 10671546503) (lf 13422362659) (lf 10671546503) (lf 10671546503)) (node (lf 499757) (lf 7896107275837910876200) (lf 499757) (lf 499757)) (node (lf 7986864231) (lf 1130494775330652172) (lf 7986864231) (lf 7986864231)) (node (lf 3178789) (lf 130857453863016) (lf 3178789) (lf 3178789))) (node (node (lf 8412490009117514285188) (lf 6420178585559972954128) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 4899528773) (lf 8855446056262632734764) (lf 4899528773) (lf 4899528773)) (node (lf 139104127590573) (lf 16846274670) (lf 139104127590573) (lf 139104127590573)) (lf 3490139)))) (node (node (node (node (lf 1106053) (lf 3457393) (lf 1106053) (lf 1106053)) (node (lf 8486285992611741450374) (lf 7084324422609508073488) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 127557309112516) (lf 9150449847353957941294) (lf 127557309112516) (lf 127557309112516)) (node (lf 16040911023) (lf 1044942876092203076) (lf 16040911023) (lf 16040911023))) (node (node (lf 9740205152083120300038) (lf 963859941058854942) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 11142112669538808283150) (lf 7084306415907579953182) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 135254360342678) (lf 8855337975369133785142) (lf 135254360342678) (lf 135254360342678)) (node (lf 136905775538391) (lf 127552744914956) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 1225023080250851340) (lf 12080144436) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 9076653868811560468630) (lf 8265105202209998159902) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 17248821469) (lf 136353669906516) (lf 17248821469) (lf 17248821469)) (node (lf 3285391) (lf 127554355527716) (lf 3285391) (lf 3285391))) (node (node (lf 156136825651220) (lf 15033172035) (lf 156136825651220) (lf 156136825651220)) (node (lf 12953575607) (lf 6641611587432091074604) (lf 12953575607) (lf 12953575607)) (node (lf 108807751456828358694338600) (lf 1130493676490096662) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3408183) (lf 1153035866970128452) (lf 3408183) (lf 3408183)))) (node (node (node (lf 872488965) (lf 3383707) (lf 872488965) (lf 872488965)) (node (lf 10920940896786378440712) (lf 6715425569931664982032) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 16040845455) (lf 9150539919346505515054) (lf 16040845455) (lf 16040845455)) (node (lf 132507057856721) (lf 140754334695542) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 2885804043) (lf 864783498371137576) (lf 2885804043) (lf 2885804043)) (node (lf 3691421747) (lf 7084333437505344225310) (lf 3691421747) (lf 3691421747)) (node (lf 1549304248956256328) (lf 9150593966940080570422) (lf 1549304248956256328) (lf 1549304248956256328)) (node (lf 8121147449) (lf 9529917454) (lf 8121147449) (lf 8121147449))) (node (node (lf 12013723795) (lf 963877534855512118) (lf 12013723795) (lf 12013723795)) (node (lf 516147) (lf 9150359772062875484200) (lf 516147) (lf 516147)) (node (lf 1925315) (lf 9150593983432754987092) (lf 1925315) (lf 1925315)) (node (lf 3162383) (lf 1062940778772758566) (lf 3162383) (lf 3162383))) (node (node (lf 1843359) (lf 1117009263874179139) (lf 1843359) (lf 1843359)) (node (lf 140750441922748) (lf 8264961094718503436332) (lf 140750441922748) (lf 140750441922748)) (node (lf 136905372803241) (lf 137999715713060) (lf 136905372803241) (lf 136905372803241)) (lf 3522881))) (node (node (node (lf 13221601413) (lf 900827137522073616) (lf 13221601413) (lf 13221601413)) (node (lf 11745468587) (lf 7822284257551779889168) (lf 11745468587) (lf 11745468587)) (node (lf 16175079633) (lf 7822284277342989189172) (lf 16175079633) (lf 16175079633)) (node (lf 16980582643) (lf 107761266884616) (lf 16980582643) (lf 16980582643))) (node (node (lf 79174300680324) (lf 864785697394393132) (lf 79174300680324) (lf 79174300680324)) (node (lf 11363464596172608782356) (lf 7379517371482252951582) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 2056395) (lf 7896161332227578953792) (lf 2056395) (lf 2056395)) (node (lf 17249050861) (lf 936830091722686484) (lf 17249050861) (lf 17249050861))) (node (node (lf 954862087049461892) (lf 954870336271843392) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1400987) (lf 7084369471799921393704) (lf 1400987) (lf 1400987)) (node (lf 15638241445) (lf 1130493675550572552) (lf 15638241445) (lf 15638241445)) (node (lf 3375389) (lf 127556503011396) (lf 3375389) (lf 3375389))) (node (node (lf 55528894308389) (lf 1117015863829921888) (lf 55528894308389) (lf 55528894308389)) (node (lf 1026937276696404162) (lf 117659287601196) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 9224444023324234301610) (lf 2056248) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3293515))) (node (node (node (lf 9597689991) (lf 878294296917508126) (lf 9597689991) (lf 9597689991)) (node (lf 11068532865973856010252) (lf 138548129792016) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 14832804037) (lf 8265105214304626065460) (lf 14832804037) (lf 14832804037)) (node (lf 1135043461781422292) (lf 140746615734280) (lf 1135043461781422292) (lf 1135043461781422292))) (node (node (lf 96216999387271) (lf 963865983540641827) (lf 96216999387271) (lf 96216999387271)) (node (lf 65424633159703) (lf 7896107270340352737310) (lf 65424633159703) (lf 65424633159703)) (node (lf 6510338079) (lf 117661166649416) (lf 6510338079) (lf 6510338079)) (node (lf 141304224686273) (lf 17181098006) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 14429642887) (lf 963880284506996808) (lf 14429642887) (lf 14429642887)) (node (lf 12953559213) (lf 116559507521576) (lf 12953559213) (lf 12953559213)) (node (lf 6912794663) (lf 10403037198) (lf 6912794663) (lf 6912794663)) (node (lf 3162407) (lf 135255903092846) (lf 3162407) (lf 3162407))) (node (node (lf 30239724216359) (lf 7379409277394614468624) (lf 30239724216359) (lf 30239724216359)) (node (lf 44535120453641) (lf 9298276000423524368428) (lf 44535120453641) (lf 44535120453641)) (node (lf 1135039063399415980) (lf 2097403) (lf 1135039063399415980) (lf 1135039063399415980)) (lf 3408225)))) (node (node (node (node (lf 1597573) (lf 3375481) (lf 1597573) (lf 1597573)) (node (lf 31338833174565) (lf 8855211853688846254096) (lf 31338833174565) (lf 31338833174565)) (node (lf 127557309112456) (lf 7896107279136445759534) (lf 127557309112456) (lf 127557309112456)) (node (lf 62129856946257) (lf 140754334285892) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 13490004103) (lf 1080953531370700830) (lf 13490004103) (lf 13490004103)) (node (lf 11142328850567594819598) (lf 7895963155152276619294) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 5839167561) (lf 117659958689846) (lf 5839167561) (lf 5839167561)) (node (lf 136905775308983) (lf 140746884055052) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 9731956877) (lf 1008913530995081268) (lf 9731956877) (lf 9731956877)) (node (lf 35737953558569) (lf 9150593953745941037086) (lf 35737953558569) (lf 35737953558569)) (node (lf 876645) (lf 136353804124246) (lf 876645) (lf 876645)) (node (lf 3449251) (lf 1062939679261130788) (lf 3449251) (lf 3449251))) (node (node (lf 1288063580368977934) (lf 16644333688) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 12819292319) (lf 9297942734051098345516) (lf 12819292319) (lf 12819292319)) (node (lf 132506789404873) (lf 85222217941014) (lf 132506789404873) (lf 132506789404873)) (node (lf 3277113) (lf 1107999865461932102) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1409392645) (lf 3506559) (lf 1409392645) (lf 1409392645)) (node (lf 128104447385737) (lf 7822230214356251344912) (lf 128104447385737) (lf 128104447385737)) (node (lf 1071978771065159822) (lf 8855446057362144362542) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 1153054011731837160) (lf 1153002877594271752) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 13624270987) (lf 11275624488) (lf 13624270987) (lf 13624270987)) (node (lf 12282405043) (lf 8264925058224903012382) (lf 12282405043) (lf 12282405043)) (node (lf 1827037) (lf 7822320312737077985344) (lf 1827037) (lf 1827037)) (node (lf 16712130793) (lf 127552879132686) (lf 16712130793) (lf 16712130793))) (node (node (lf 3556941843) (lf 1116992771199516707) (lf 3556941843) (lf 3556941843)) (node (lf 1564861) (lf 7084333443002902364200) (lf 1564861) (lf 1564861)) (node (lf 8929278100447367282850) (lf 9298276022413756923988) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3375377) (lf 1153035864956862502) (lf 3375377) (lf 3375377))) (node (node (lf 1843393) (lf 1135023662652096579) (lf 1843393) (lf 1843393)) (node (lf 680003) (lf 105564659515436) (lf 680003) (lf 680003)) (node (lf 9150666052579048063144) (lf 16845684774) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3227973))) (node (node (node (lf 7231862348606289805445) (lf 954842291477176336) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 15772016811) (lf 109960827043856) (lf 15772016811) (lf 15772016811)) (node (lf 1080987069898621072) (lf 9150449850652492824628) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 16980533429) (lf 129751499767816) (lf 16980533429) (lf 16980533429))) (node (node (lf 94567664820356) (lf 1008913530458210348) (lf 94567664820356) (lf 94567664820356)) (node (lf 12148170901) (lf 8264961087021922041886) (lf 12148170901) (lf 12148170901)) (node (lf 6510321749) (lf 9298113881832055013440) (lf 6510321749) (lf 6510321749)) (node (lf 141304224653501) (lf 90170020102166) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 47832447049751) (lf 1008911876090232867) (lf 47832447049751) (lf 47832447049751)) (node (lf 1548349) (lf 8264961092519480180776) (lf 1548349) (lf 1548349)) (node (lf 1876165) (lf 137997836550152) (lf 1876165) (lf 1876165)) (node (lf 3490077) (lf 15838576710) (lf 3490077) (lf 3490077))) (node (node (lf 95119098552453) (lf 1135030264486920288) (lf 95119098552453) (lf 95119098552453)) (node (lf 1026937276495052932) (lf 138550008840236) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 13429788193594314407980) (lf 2056262) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3244369))) (node (node (node (lf 11208351879) (lf 878300893987373086) (lf 11208351879) (lf 11208351879)) (node (lf 130304812884133) (lf 9150539902853831098384) (lf 130304812884133) (lf 130304812884133)) (node (lf 1761367) (lf 9298239976024551850036) (lf 1761367) (lf 1761367)) (node (lf 1135040162306883764) (lf 78074720927756) (lf 1135040162306883764) (lf 1135040162306883764))) (node (node (lf 10671480971) (lf 1008913530592428078) (lf 10671480971) (lf 10671480971)) (node (lf 93696104730988573316399126) (lf 9298059819944828796958) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 15101321431) (lf 138551887888456) (lf 15101321431) (lf 15101321431)) (node (lf 141303419248833) (lf 1153029266813255702) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 118209782210711) (lf 1135017065582231587) (lf 118209782210711) (lf 118209782210711)) (node (lf 16980091053) (lf 136350717116456) (lf 16980091053) (lf 16980091053)) (node (lf 16577847527) (lf 1130485979774369812) (lf 16577847527) (lf 16577847527)) (node (lf 3408169) (lf 1044942872669356088) (lf 3408169) (lf 3408169))) (node (node (lf 88859811120682653817520134) (lf 9150296708473952649232) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5436416069) (lf 7084369475098456277038) (lf 5436416069) (lf 5436416069)) (node (lf 7584211051) (lf 16844898360) (lf 7584211051) (lf 7584211051)) (lf 3539297))))) (node (node (node (node (node (lf 155655) (lf 3211625) (lf 155655) (lf 155655)) (node (lf 127005875314855) (lf 7379454313390888255504) (lf 127005875314855) (lf 127005875314855)) (node (lf 7047094345) (lf 8264961095818015064110) (lf 7047094345) (lf 7047094345)) (node (lf 13503521126143666995246) (lf 138005219033144) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 40133315338247) (lf 900827138461597726) (lf 40133315338247) (lf 40133315338247)) (node (lf 1062952877763674252) (lf 9150666003643397701648) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 65426781003799) (lf 8265006136212335362102) (lf 65426781003799) (lf 65426781003799)) (node (lf 8121147479) (lf 1153011673955860492) (lf 8121147479) (lf 8121147479))) (node (node (lf 6420178585566483398790) (lf 1135014320159031342) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 135802505322663) (lf 136350046027806) (lf 135802505322663) (lf 135802505322663)) (node (lf 1843297) (lf 9150548940839411433544) (lf 1843297) (lf 1843297)) (node (lf 1157561459784024256) (lf 91270471270436) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 1220745) (lf 14228676692) (lf 1220745) (lf 1220745)) (node (lf 532543) (lf 8265105207707556298792) (lf 532543) (lf 532543)) (node (lf 66528037642313) (lf 85222083723284) (lf 66528037642313) (lf 66528037642313)) (node (lf 3391789) (lf 140751447654456) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1204363) (lf 3375485) (lf 1204363) (lf 1204363)) (node (lf 57727112241161) (lf 7084333429808762830864) (lf 57727112241161) (lf 57727112241161)) (node (lf 15772246155) (lf 117659421818926) (lf 15772246155) (lf 15772246155)) (node (lf 1657386792527921232) (lf 138004547862598) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 13490004101) (lf 1134996726899245086) (lf 13490004101) (lf 13490004101)) (node (lf 855780147877691534) (lf 6420241643651337650206) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 6510256201) (lf 8265096208204882935862) (lf 6510256201) (lf 6510256201)) (node (lf 1117028513516011702) (lf 8707800028486463782924) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 114908697043081) (lf 900819991971561526) (lf 114908697043081) (lf 114908697043081)) (node (lf 66524279119913) (lf 6641602578033813061672) (lf 66524279119913) (lf 66524279119913)) (node (lf 1876163) (lf 136355548954736) (lf 1876163) (lf 1876163)) (node (lf 3490055) (lf 11140530214) (lf 3490055) (lf 3490055))) (node (node (lf 10671546511) (lf 963886874261880867) (lf 10671546511) (lf 10671546511)) (node (lf 1441187619047702584) (lf 8264952087519248678956) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 136905372803301) (lf 1107970730551590934) (lf 136905372803301) (lf 136905372803301)) (node (lf 3522875) (lf 1153049061915164752) (lf 3522875) (lf 3522875)))) (node (node (node (lf 4630814725) (lf 878294295977984016) (lf 4630814725) (lf 4630814725)) (node (lf 127554691580040) (lf 100065222246416) (lf 127554691580040) (lf 127554691580040)) (node (lf 53331750363153) (lf 7379517383576880857140) (lf 53331750363153) (lf 53331750363153)) (node (lf 7986896947) (lf 8707601867903835865096) (lf 7986896947) (lf 7986896947))) (node (node (lf 1140957189) (lf 1008898686447255592) (lf 1140957189) (lf 1140957189)) (node (lf 16308920467) (lf 7379508364282998194206) (lf 16308920467) (lf 16308920467)) (node (lf 1827027) (lf 9298059838636526469184) (lf 1827027) (lf 1827027)) (node (lf 2056435) (lf 82473304375316) (lf 2056435) (lf 2056435))) (node (node (lf 10182981059645083369476) (lf 900827140743299136) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1564851) (lf 9150368779262130241576) (lf 1564851) (lf 1564851)) (node (lf 7315693637) (lf 9298276023513268551766) (lf 7315693637) (lf 7315693637)) (node (lf 3195157) (lf 15570108472) (lf 3195157) (lf 3195157))) (node (node (lf 417827) (lf 1117010363385823299) (lf 417827) (lf 417827)) (node (lf 11953868501719538221060) (lf 9150449846254446313516) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 7449960523) (lf 91269867552806) (lf 7449960523) (lf 7449960523)) (lf 3211591))) (node (node (node (lf 4764803079) (lf 1080971122617221136) (lf 4764803079) (lf 4764803079)) (node (lf 59926403964965) (lf 9150485859658302554128) (lf 59926403964965) (lf 59926403964965)) (node (lf 14430134419) (lf 116560312827956) (lf 14430134419) (lf 14430134419)) (node (lf 16711983317) (lf 140746615619592) (lf 16711983317) (lf 16711983317))) (node (node (lf 25839664226311) (lf 878300895061114926) (lf 25839664226311) (lf 25839664226311)) (node (lf 31339772796967) (lf 105563719991326) (lf 31339772796967) (lf 31339772796967)) (node (lf 1024093) (lf 8855446067257749012544) (lf 1024093) (lf 1024093)) (node (lf 210014640521278) (lf 107762206408726) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 10671546515) (lf 1116998271643877440) (lf 10671546515) (lf 10671546515)) (node (lf 4094074925) (lf 8265006128515753967656) (lf 4094074925) (lf 4094074925)) (node (lf 7986815079) (lf 1130533257969762312) (lf 7986815079) (lf 7986815079)) (node (lf 3473695) (lf 129756331606096) (lf 3473695) (lf 3473695))) (node (node (lf 125906229502117) (lf 1135043453861691459) (lf 125906229502117) (lf 125906229502117)) (node (lf 12027736550504384708614) (lf 8265105209906579554348) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 139104396091621) (lf 15838961772) (lf 139104396091621) (lf 139104396091621)) (lf 3342681)))) (node (node (node (node (lf 548875) (lf 3309935) (lf 548875) (lf 548875)) (node (lf 127005338427527) (lf 9297915697060171284496) (lf 127005338427527) (lf 127005338427527)) (node (lf 114912455598217) (lf 7822284274044454305838) (lf 114912455598217) (lf 114912455598217)) (node (lf 132507192058031) (lf 138001863196740) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 9740205138888510980100) (lf 954852741804097566) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 61026049810471) (lf 6420223629252828135454) (lf 61026049810471) (lf 61026049810471)) (node (lf 135254830145746) (lf 109963377180726) (lf 135254830145746) (lf 135254830145746)) (node (lf 7986798647) (lf 107761535320076) (lf 7986798647) (lf 7986798647))) (node (node (lf 44531361898505) (lf 878307492533633076) (lf 44531361898505) (lf 44531361898505)) (node (lf 1107989974220161174) (lf 8855392005370522796062) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 15101321425) (lf 117661971955796) (lf 15101321425) (lf 15101321425)) (node (lf 3219847) (lf 107763145932836) (lf 3219847) (lf 3219847))) (node (node (lf 1269899) (lf 14362894422) (lf 1269899) (lf 1269899)) (node (lf 4228243487) (lf 9150593959243499175976) (lf 4228243487) (lf 4228243487)) (node (lf 108807751488355205487820872) (lf 1130531059751780372) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3309875) (lf 1044942872669372484) (lf 3309875) (lf 3309875)))) (node (node (node (lf 1597587) (lf 3506557) (lf 1597587) (lf 1597587)) (node (lf 57728185999369) (lf 8264925050528321617936) (lf 57728185999369) (lf 57728185999369)) (node (lf 14966988943) (lf 138550143057966) (lf 14966988943) (lf 14966988943)) (node (lf 132507192074449) (lf 17181925446) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 13490266249) (lf 878296496611885096) (lf 13490266249) (lf 13490266249)) (node (lf 1071961176664227982) (lf 7822194193255813709854) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1549291054145634376) (lf 8265105215404137693238) (lf 1549291054145634376) (lf 1549291054145634376)) (node (lf 2039929) (lf 82472901722126) (lf 2039929) (lf 2039929))) (node (node (lf 1543675923) (lf 954870335600754742) (lf 1543675923) (lf 1543675923)) (node (lf 11511308769138242388008) (lf 94569274638376) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 1892547) (lf 9150548947436481200212) (lf 1892547) (lf 1892547)) (node (lf 3293449) (lf 127554489745446) (lf 3293449) (lf 3293449))) (node (node (lf 8191210140077751713934) (lf 1008922877850550356) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 175926223011896) (lf 7379517379178834346028) (lf 175926223011896) (lf 175926223011896)) (node (lf 136904835899561) (lf 16845668388) (lf 136904835899561) (lf 136904835899561)) (lf 3440961))) (node (node (node (lf 13221568645) (lf 819744752043212816) (lf 13221568645) (lf 13221568645)) (node (lf 3020251147) (lf 9150404794865009737744) (lf 3020251147) (lf 3020251147)) (node (lf 15101206729) (lf 9297978767246163886132) (lf 15101206729) (lf 15101206729)) (node (lf 16577880275) (lf 8707610875103090622472) (lf 16577880275) (lf 16577880275))) (node (node (lf 95117487743115) (lf 783720904101576748) (lf 95117487743115) (lf 95117487743115)) (node (lf 31339638579221) (lf 8855247890182446678046) (lf 31339638579221) (lf 31339638579221)) (node (lf 1728715) (lf 131954281152576) (lf 1728715) (lf 1728715)) (node (lf 208915598639164) (lf 9932685332) (lf 208915598639164) (lf 208915598639164))) (node (node (lf 12147925125) (lf 13087801408) (lf 12147925125) (lf 12147925125)) (node (lf 1466539) (lf 98967321215016) (lf 1466539) (lf 1466539)) (node (lf 15906709733) (lf 9298276037806919712880) (lf 15906709733) (lf 15906709733)) (node (lf 3227927) (lf 2097208) (lf 3227927) (lf 3227927))) (node (node (lf 1466531) (lf 1135024766928781398) (lf 1466531) (lf 1466531)) (node (lf 125908377215173) (lf 7896107278036934131756) (lf 125908377215173) (lf 125908377215173)) (node (lf 15906726059) (lf 1130534359494672422) (lf 15906726059) (lf 15906726059)) (lf 3342663))) (node (node (node (lf 4764917767) (lf 1134986279256612880) (lf 4764917767) (lf 4764917767)) (node (lf 11068532865973856059428) (lf 123154966773776) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 5704818709) (lf 136351522422836) (lf 5704818709) (lf 5704818709)) (node (lf 16980418741) (lf 1153029265873731592) (lf 16980418741) (lf 16980418741))) (node (node (lf 9961448974183116652550) (lf 11678277678) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 65424767508503) (lf 9298023791147809767454) (lf 65424767508503) (lf 65424767508503)) (node (lf 138553499295956) (lf 9298239982621621616704) (lf 138553499295956) (lf 138553499295956)) (node (lf 141304224751841) (lf 129752439291926) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 12282224791) (lf 13423370312) (lf 12282224791) (lf 12282224791)) (node (lf 8389107757) (lf 8855337967672552390696) (lf 8389107757) (lf 8389107757)) (node (lf 7449927751) (lf 10403020812) (lf 7449927751) (lf 7449927751)) (node (lf 3195173) (lf 135255500439656) (lf 3195173) (lf 3195173))) (node (node (lf 8412526037914533249156) (lf 6641539514444890226704) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 57729259987013) (lf 9150593961442522431532) (lf 57729259987013) (lf 57729259987013)) (node (lf 1135039063399416036) (lf 16510050422) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3539291)))) (node (node (node (node (lf 1138821) (lf 3482023) (lf 1138821) (lf 1138821)) (node (lf 8486322021408760414342) (lf 7379472327789397770256) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 114362699776136) (lf 9298023799943902789678) (lf 114362699776136) (lf 114362699776136)) (node (lf 1080995317913796782) (lf 1130531062973005892) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 9740205152083120300036) (lf 963877533244899358) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 11142328850567594852390) (lf 7379454321087469649950) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 135254830145686) (lf 9150485880549023481910) (lf 135254830145686) (lf 135254830145686)) (node (lf 136905775538359) (lf 129751768203276) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 1225023080250851336) (lf 963869287243235380) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 35737953558581) (lf 8855401012569777553438) (lf 35737953558581) (lf 35737953558581)) (node (lf 17248821457) (lf 138552693194836) (lf 17248821457) (lf 17248821457)) (node (lf 3293443) (lf 130852890460196) (lf 3293443) (lf 3293443))) (node (node (lf 156136825651212) (lf 15033983072) (lf 156136825651212) (lf 156136825651212)) (node (lf 12953575599) (lf 95669054717996) (lf 12953575599) (lf 12953575599)) (node (lf 108807751488355205487591464) (lf 1130494776001740822) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3424567) (lf 1153049061109858372) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1409359877) (lf 3408255) (lf 1409359877) (lf 1409359877)) (node (lf 92919941079177) (lf 7084360451406527102992) (lf 92919941079177) (lf 92919941079177)) (node (lf 130856783577290) (lf 9298113871936450363438) (lf 130856783577290) (lf 130856783577290)) (node (lf 141303419347153) (lf 76974940848136) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 9597722763) (lf 878307491728326696) (lf 9597722763) (lf 9597722763)) (node (lf 3557187603) (lf 95668115193886) (lf 3557187603) (lf 3557187603)) (node (lf 778333) (lf 9298167919530025418806) (lf 778333) (lf 778333)) (node (lf 8121032761) (lf 107761669537806) (lf 8121032761) (lf 8121032761))) (node (node (lf 14161207443) (lf 1008906383028650038) (lf 14161207443) (lf 14161207443)) (node (lf 516139) (lf 9297933724652820332584) (lf 516139) (lf 516139)) (node (lf 1925283) (lf 9298167936022699835476) (lf 1925283) (lf 1925283)) (node (lf 3211535) (lf 140748628885542) (lf 3211535) (lf 3211535))) (node (node (lf 15101075615) (lf 1117009268907638868) (lf 15101075615) (lf 15101075615)) (node (lf 565315) (lf 9150404810258172526636) (lf 565315) (lf 565315)) (node (lf 132506789159081) (lf 1130538757407031332) (lf 132506789159081) (lf 132506789159081)) (lf 3547567))) (node (node (node (lf 11074183301) (lf 9663963152) (lf 11074183301) (lf 11074183301)) (node (lf 11611234443) (lf 8265006115321614434320) (lf 11611234443) (lf 11611234443)) (node (lf 16174948497) (lf 7896071253637961613364) (lf 16174948497) (lf 16174948497)) (node (lf 16712098005) (lf 9127378952) (lf 16712098005) (lf 16712098005))) (node (node (lf 774698310208405636) (lf 11543085091) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11363464594523139899412) (lf 100066161770526) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 1663131) (lf 8265096213702441074752) (lf 1663131) (lf 1663131)) (node (lf 17249050845) (lf 1153029266679037972) (lf 17249050845) (lf 17249050845))) (node (node (lf 1237015) (lf 963875879145439267) (lf 1237015) (lf 1237015)) (node (lf 2056363) (lf 7379517376979811090472) (lf 2056363) (lf 2056363)) (node (lf 1941733) (lf 1130494775062216712) (lf 1941733) (lf 1941733)) (node (lf 3391773) (lf 17181474884) (lf 3391773) (lf 3391773))) (node (node (lf 88255274378863047984037892) (lf 1117015865977405536) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 954873085387358340) (lf 123156845821996) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1941613) (lf 13154607172) (lf 1941613) (lf 1941613)) (lf 3342667))) (node (node (node (lf 10134560903) (lf 774708756708950046) (lf 10134560903) (lf 10134560903)) (node (lf 95119232770189) (lf 7896161305839299887120) (lf 95119232770189) (lf 95119232770189)) (node (lf 121510330671253) (lf 8855446060660679245876) (lf 121510330671253) (lf 121510330671253)) (node (lf 1135043461781422260) (lf 8560226073697495678984) (lf 1135043461781422260) (lf 1135043461781422260))) (node (node (lf 9731956871) (lf 963877534318641198) (lf 9731956871) (lf 9731956871)) (node (lf 93694038668630720082395158) (lf 8265042151815214858270) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 778327) (lf 123158724870216) (lf 778327) (lf 778327)) (node (lf 141304224555201) (lf 82468070162454) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 14429905047) (lf 1080973874818842696) (lf 14429905047) (lf 14429905047)) (node (lf 16980123837) (lf 117659019165736) (lf 16980123837) (lf 16980123837)) (node (lf 16040927463) (lf 16845488142) (lf 16040927463) (lf 16040927463)) (node (lf 3211559) (lf 17181818990) (lf 3211559) (lf 3211559))) (node (node (lf 25841275035655) (lf 86871082516496) (lf 25841275035655) (lf 25841275035655)) (node (lf 7047028807) (lf 98967723868206) (lf 7047028807) (lf 7047028807)) (node (lf 1135037413930598572) (lf 107762541953080) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3473761)))) (node (node (node (node (lf 1138823) (lf 3424633) (lf 1138823) (lf 1138823)) (node (lf 22542605918217) (lf 9150359758868735950864) (lf 22542605918217) (lf 22542605918217)) (node (lf 1044949476249731208) (lf 8265042160611307880494) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 62129856913489) (lf 114359611818054) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 9731907717) (lf 1080971123556745246) (lf 9731907717) (lf 9731907717)) (node (lf 96218744414351) (lf 8264898036627138740254) (lf 96218744414351) (lf 96218744414351)) (node (lf 8120885333) (lf 123157516910646) (lf 8120885333) (lf 8120885333)) (node (lf 135805995245751) (lf 882782497476739084) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 9731956873) (lf 1116991674574110772) (lf 9731956873) (lf 9731956873)) (node (lf 66524816023607) (lf 9298167906335885885470) (lf 66524816023607) (lf 66524816023607)) (node (lf 106994141370981130044981282) (lf 138552827412566) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3482023) (lf 140748494667812) (lf 3482023) (lf 3482023))) (node (node (lf 1288081172555022350) (lf 16644595832) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 12819226783) (lf 7084360466799689891884) (lf 12819226783) (lf 12819226783)) (node (lf 132506789404841) (lf 137998776074262) (lf 132506789404841) (lf 132506789404841)) (node (lf 3359035) (lf 140751447654470) (lf 3359035) (lf 3359035)))) (node (node (node (lf 2483134469) (lf 3539327) (lf 2483134469) (lf 2483134469)) (node (lf 92919873962120) (lf 8264952072126085890064) (lf 92919873962120) (lf 92919873962120)) (node (lf 130856783577230) (lf 9150593962542034059310) (lf 130856783577230) (lf 130856783577230)) (node (lf 1085498367919587536) (lf 6124994647185017716744) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 7453250302387237781643) (lf 13087604776) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12148170899) (lf 8855220868584682405918) (lf 12148170899) (lf 12148170899)) (node (lf 1810643) (lf 7896107289032050409536) (lf 1810643) (lf 1810643)) (node (lf 141303956300009) (lf 135249460641806) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 5704425491) (lf 1116992774085738550) (lf 5704425491) (lf 5704425491)) (node (lf 1548467) (lf 7379481348182792060968) (lf 1548467) (lf 1548467)) (node (lf 1876069) (lf 8855446079352376918102) (lf 1876069) (lf 1876069)) (node (lf 3408145) (lf 1153049059096592422) (lf 3408145) (lf 3408145))) (node (node (lf 123158188507280) (lf 1008923977362178134) (lf 123158188507280) (lf 123158188507280)) (node (lf 1614019) (lf 7822284272944942678060) (lf 1614019) (lf 1614019)) (node (lf 8855486620552901755048) (lf 91269867438118) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3260741))) (node (node (node (lf 1105927) (lf 954852740864573456) (lf 1105927) (lf 1105927)) (node (lf 15771984011) (lf 7822320286348798918672) (lf 15771984011) (lf 15771984011)) (node (lf 1728595) (lf 9298023803242437673012) (lf 1728595) (lf 1728595)) (node (lf 16309199029) (lf 130851011411976) (lf 16309199029) (lf 16309199029))) (node (node (lf 1171471) (lf 1116987276527599660) (lf 1171471) (lf 1171471)) (node (lf 12685058213) (lf 8855256897381701435422) (lf 12685058213) (lf 12685058213)) (node (lf 8389402717) (lf 8265105220901695832128) (lf 8389402717) (lf 8389402717)) (node (lf 16980484317) (lf 91269531746326) (lf 16980484317) (lf 16980484317))) (node (node (lf 10256777031044682629126) (lf 1008911880586788928) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 4362575925) (lf 8855256902879259574312) (lf 4362575925) (lf 4362575925)) (node (lf 1876133) (lf 1130511267736879112) (lf 1876133) (lf 1876133)) (node (lf 3522845) (lf 15972810822) (lf 3522845) (lf 3522845))) (node (node (lf 125905692598437) (lf 1117024662070427760) (lf 125905692598437) (lf 125905692598437)) (node (lf 12027736550504451858498) (lf 7896161321232462676012) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 13429788193594314358828) (lf 13959913552) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3424599))) (node (node (node (lf 11208417415) (lf 819744752982736926) (lf 11208417415) (lf 11208417415)) (node (lf 130303739076749) (lf 9298113855443775946768) (lf 130303739076749) (lf 130303739076749)) (node (lf 7986667603) (lf 9298276004821570879540) (lf 7986667603) (lf 7986667603)) (node (lf 1135043460841767092) (lf 81373255860236) (lf 1135043460841767092) (lf 1135043460841767092))) (node (node (lf 11745222795) (lf 1080959579020197934) (lf 11745222795) (lf 11745222795)) (node (lf 100617327796375) (lf 116558836432926) (lf 100617327796375) (lf 100617327796375)) (node (lf 1843423) (lf 7896161336625625464904) (lf 1843423) (lf 1843423)) (node (lf 1157563659344281824) (lf 936831191234428950) (lf 1157563659344281824) (lf 1157563659344281824))) (node (node (lf 7896026205551422750854) (lf 1135017065582231619) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1564735) (lf 138549740404776) (lf 1564735) (lf 1564735)) (node (lf 16040911015) (lf 747682760227078164) (lf 16040911015) (lf 16040911015)) (node (lf 3457321) (lf 140750642249784) (lf 3457321) (lf 3457321))) (node (node (lf 100617059377319) (lf 9297870661063897497616) (lf 100617059377319) (lf 100617059377319)) (node (lf 57729796874309) (lf 7379517380278345973806) (lf 57729796874309) (lf 57729796874309)) (node (lf 7584211047) (lf 114359611818040) (lf 7584211047) (lf 7584211047)) (lf 3309923))))) (node (node (node (node (node (lf 286727) (lf 3309929) (lf 286727) (lf 286727)) (node (lf 127004935774343) (lf 92368640737296) (lf 127004935774343) (lf 127004935774343)) (node (lf 5436416009) (lf 9150404811357684154414) (lf 5436416009) (lf 5436416009)) (node (lf 16175194347) (lf 17181139000) (lf 16175194347) (lf 16175194347))) (node (node (lf 22541129293829) (lf 10940039198) (lf 22541129293829) (lf 22541129293829)) (node (lf 8707709974640019669132) (lf 9298239956233342550032) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 65427317907479) (lf 8855301946572114755638) (lf 65427317907479) (lf 65427317907479)) (node (lf 8121147447) (lf 91268860657676) (lf 8121147447) (lf 8121147447))) (node (node (lf 1187857) (lf 819754099167117364) (lf 1187857) (lf 1187857)) (node (lf 135801968320663) (lf 138549069316126) (lf 135801968320663) (lf 135801968320663)) (node (lf 6510338129) (lf 9298122893429356281928) (lf 6510338129) (lf 6510338129)) (node (lf 9482761497348356702400) (lf 8707610890496253411364) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 10067542152) (lf 14362001443) (lf 10067542152) (lf 10067542152)) (node (lf 4228309039) (lf 9150548923247225389096) (lf 4228309039) (lf 4228309039)) (node (lf 66528037642281) (lf 137998641856532) (lf 66528037642281) (lf 66528037642281)) (node (lf 3457325) (lf 140753058463800) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1335435) (lf 3391869) (lf 1335435) (lf 1335435)) (node (lf 31338833158153) (lf 7379481334988652527632) (lf 31338833158153) (lf 31338833158153)) (node (lf 16040730827) (lf 123156980039726) (lf 16040730827) (lf 16040730827)) (node (lf 132507192107241) (lf 138004682096710) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 11342585993) (lf 1134993975838007326) (lf 11342585993) (lf 11342585993)) (node (lf 1071961176664260774) (lf 7084324430306089467934) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 8120967253) (lf 8855392018564662329398) (lf 8120967253) (lf 8120967253)) (node (lf 9150697582724241866934) (lf 1153035863212032012) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14026940557) (lf 900827140072210486) (lf 14026940557) (lf 14026940557)) (node (lf 66524816023593) (lf 6715389554328785485864) (lf 66524816023593) (lf 66524816023593)) (node (lf 1876131) (lf 138554572243056) (lf 1876131) (lf 1876131)) (node (lf 3178761) (lf 107763280150566) (lf 3178761) (lf 3178761))) (node (node (lf 12819095703) (lf 963886879429279828) (lf 12819095703) (lf 12819095703)) (node (lf 1441187619047702584) (lf 9150395803058917769260) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 132506789388489) (lf 1130538756467507222) (lf 132506789388489) (lf 132506789388489)) (node (lf 3350935) (lf 1153051260938453072) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9463472261) (lf 774708755769425936) (lf 9463472261) (lf 9463472261)) (node (lf 127554691563656) (lf 7822239221555506102288) (lf 127554691563656) (lf 127554691563656)) (node (lf 62127843385361) (lf 100067638165556) (lf 62127843385361) (lf 62127843385361)) (node (lf 2023667) (lf 1153011673687425032) (lf 2023667) (lf 2023667))) (node (node (lf 3020038157) (lf 1080956280485314600) (lf 3020038157) (lf 3020038157)) (node (lf 8929043885775664726162) (lf 98966650126366) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1827019) (lf 116561118134336) (lf 1827019) (lf 1827019)) (node (lf 2056427) (lf 90169885884436) (lf 2056427) (lf 2056427))) (node (node (lf 12147925139) (lf 12885426211) (lf 12147925139) (lf 12147925139)) (node (lf 1564843) (lf 9297942731852075089960) (lf 1564843) (lf 1564843)) (node (lf 7315693605) (lf 9150666047623862812768) (lf 7315693605) (lf 7315693605)) (node (lf 3277077) (lf 15838576696) (lf 3277077) (lf 3277077))) (node (node (lf 1351843) (lf 1117010368419266646) (lf 1351843) (lf 1351843)) (node (lf 11953940559313576148996) (lf 9298023798844391161900) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7449960491) (lf 137999849930790) (lf 7449960491) (lf 7449960491)) (lf 3227975))) (node (node (node (lf 1543626759) (lf 1116982327450206224) (lf 1543626759) (lf 1543626759)) (node (lf 59926403964941) (lf 9298059812248247402512) (lf 59926403964941) (lf 59926403964941)) (node (lf 16309182611) (lf 117659824472116) (lf 16309182611) (lf 16309182611)) (node (lf 16711983285) (lf 882780298453483528) (lf 16711983285) (lf 16711983285))) (node (node (lf 25840603766799) (lf 864786796906020910) (lf 25840603766799) (lf 25840603766799)) (node (lf 31339772796951) (lf 7822284265248361283614) (lf 31339772796951) (lf 31339772796951)) (node (lf 15101305045) (lf 9150593972437638709312) (lf 15101305045) (lf 15101305045)) (node (lf 210014103650366) (lf 10066903062) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 12282159251) (lf 1135012670153392192) (lf 12282159251) (lf 12282159251)) (node (lf 499765) (lf 109962437656616) (lf 499765) (lf 499765)) (node (lf 7047274567) (lf 1130534357481406472) (lf 7047274567) (lf 7047274567)) (node (lf 3490079) (lf 135253889826896) (lf 3490079) (lf 3490079))) (node (node (lf 6641602578041397330052) (lf 1135043458626453624) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1646665) (lf 9150548925446248644652) (lf 1646665) (lf 1646665)) (node (lf 132507057823917) (lf 16846258284) (lf 132507057823917) (lf 132507057823917)) (lf 3359067)))) (node (node (node (node (lf 548883) (lf 3342703) (lf 548883) (lf 548883)) (node (lf 6715398561535624495238) (lf 6641602564839673528336) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 128106595131529) (lf 7896071250339426730030) (lf 128106595131529) (lf 128106595131529)) (node (lf 16175194287) (lf 936856485035114564) (lf 16175194287) (lf 16175194287))) (node (node (lf 79791760605864921497911300) (lf 954849988058832926) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 61026049810447) (lf 6641584558137745408030) (lf 61026049810447) (lf 61026049810447)) (node (lf 122060220809366) (lf 7896107283534492270646) (lf 122060220809366) (lf 122060220809366)) (node (lf 7986667575) (lf 9395814412) (lf 7986667575) (lf 7986667575))) (node (node (lf 44531361882121) (lf 12080021539) (lf 44531361882121) (lf 44531361882121)) (node (lf 1107986125593821334) (lf 9150539910550412492830) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 17248821471) (lf 123159530176596) (lf 17248821471) (lf 17248821471)) (node (lf 3227907) (lf 11006427172) (lf 3227907) (lf 3227907))) (node (node (lf 156134677839884) (lf 15033172003) (lf 156134677839884) (lf 156134677839884)) (node (lf 516143) (lf 9298167911833444024360) (lf 516143) (lf 516143)) (node (lf 108807751488355205487820840) (lf 1130538756333289492) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3424565) (lf 1107993268392083524) (lf 3424565) (lf 3424565)))) (node (node (node (lf 7158066364012550996100) (lf 3539325) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10920724715757726105608) (lf 9150368766067990708240) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 16040730767) (lf 7896161322331974303790) (lf 16040730767) (lf 16040730767)) (node (lf 141303419363537) (lf 1130538761970434152) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 7379454313395251101828) (lf 783718705078321192) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 8781505959233624260750) (lf 8264916051025648255006) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1549304248285167688) (lf 8855401025763917086774) (lf 1549304248285167688) (lf 1549304248285167688)) (node (lf 8121147497) (lf 90169483231246) (lf 8121147497) (lf 8121147497))) (node (node (lf 10134659219) (lf 963870386754863158) (lf 10134659219) (lf 10134659219)) (node (lf 516157) (lf 7822194198753371848744) (lf 516157) (lf 516157)) (node (lf 1892515) (lf 9298122900026426048596) (lf 1892515) (lf 1892515)) (node (lf 3326217) (lf 135251071254566) (lf 3326217) (lf 3326217))) (node (node (lf 1302673) (lf 1080980471888609364) (lf 1302673) (lf 1302673)) (node (lf 17248559295) (lf 100067101294636) (lf 17248559295) (lf 17248559295)) (node (lf 128108474212521) (lf 137999715598372) (lf 128108474212521) (lf 128108474212521)) (lf 3473729))) (node (node (node (lf 10000375941) (lf 864780748316999696) (lf 10000375941) (lf 10000375941)) (node (lf 7181017131) (lf 9297978747454954586128) (lf 7181017131) (lf 7181017131)) (node (lf 16174948553) (lf 7379562419573154644020) (lf 16174948553) (lf 16174948553)) (node (lf 16577880243) (lf 1153012773199069192) (lf 16577880243) (lf 16577880243))) (node (node (lf 95117487743109) (lf 819749701120606252) (lf 95117487743109) (lf 95117487743109)) (node (lf 29140480991253) (lf 9297969747952281223198) (lf 29140480991253) (lf 29140480991253)) (node (lf 2056403) (lf 136352327729216) (lf 2056403) (lf 2056403)) (node (lf 1711436585126035516) (lf 114359142055956) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 14295408773) (lf 954868679756480547) (lf 14295408773) (lf 14295408773)) (node (lf 1466523) (lf 8264952085320225423400) (lf 1466523) (lf 1466523)) (node (lf 1908965) (lf 1130480481410842632) (lf 1908965) (lf 1908965)) (node (lf 3277079) (lf 13153910852) (lf 3277079) (lf 3277079))) (node (node (lf 1351717) (lf 1080987066810892384) (lf 1351717) (lf 1351717)) (node (lf 117111478853765) (lf 9150485875051465343020) (lf 117111478853765) (lf 117111478853765)) (node (lf 16040943819) (lf 1130538757541249062) (lf 16040943819) (lf 16040943819)) (lf 3195211))) (node (node (node (lf 4765048839) (lf 1135014318145765392) (lf 4765048839) (lf 4765048839)) (node (lf 11068532857727317475340) (lf 131951059927056) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 14295916741) (lf 138550545711156) (lf 14295916741) (lf 14295916741)) (node (lf 16980287669) (lf 936823494653034504) (lf 16980287669) (lf 16980287669))) (node (node (lf 96216999387275) (lf 13087653934) (lf 96216999387275) (lf 96216999387275)) (node (lf 30239992635415) (lf 109961766567966) (lf 30239992635415) (lf 30239992635415)) (node (lf 6510338135) (lf 9298276011418640646208) (lf 6510338135) (lf 6510338135)) (node (lf 141304224751809) (lf 130851950936086) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 14429708439) (lf 954873083104755784) (lf 14429708439) (lf 14429708439)) (node (lf 1024061) (lf 9150485872852442087464) (lf 1024061) (lf 1024061)) (node (lf 7986798663) (lf 16845471756) (lf 7986798663) (lf 7986798663)) (node (lf 3309861) (lf 17181769832) (lf 3309861) (lf 3309861))) (node (node (lf 8412526040113556504708) (lf 6715326490739862650896) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 40136939708425) (lf 9298167914032467279916) (lf 40136939708425) (lf 40136939708425)) (node (lf 9298240007368016167084) (lf 16846340214) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3318163)))) (node (node (node (node (lf 1204357) (lf 3252619) (lf 1204357) (lf 1204357)) (node (lf 8486322024707295297670) (lf 94567664025616) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1044949476249731208) (lf 109962840309806) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 1974385) (lf 1130538759554515012) (lf 1974385) (lf 1974385))) (node (node (lf 9731907719) (lf 1008893184392323102) (lf 9731907719) (lf 9731907719)) (node (lf 11142328842320922066958) (lf 92369580261406) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 1108007568553951382) (lf 9298059833138968330294) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 136905775440087) (lf 135249326424076) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 1225023080250834952) (lf 963869282075697204) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 31339772813353) (lf 9150548917749667250206) (lf 31339772813353) (lf 31339772813353)) (node (lf 1153045214564942032) (lf 123159664394326) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3326211) (lf 135250937036836) (lf 3326211) (lf 3326211))) (node (node (lf 1279072875734794252) (lf 16107462768) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 12953575583) (lf 7822203208151649861676) (lf 12953575583) (lf 12953575583)) (node (lf 108807751488355205353373736) (lf 10403102742) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3178809) (lf 1153056757691367492) (lf 3178809) (lf 3178809)))) (node (node (node (lf 2483101701) (lf 3441023) (lf 2483101701) (lf 2483101701)) (node (lf 128104447402149) (lf 7379508356586416799760) (lf 128104447402149) (lf 128104447402149)) (node (lf 122059750981774) (lf 8265105211006091182126) (lf 122059750981774) (lf 122059750981774)) (node (lf 141303419314385) (lf 78074452492296) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 13624254603) (lf 900812295390167080) (lf 13624254603) (lf 13624254603)) (node (lf 7717953587) (lf 7822203200455068467230) (lf 7717953587) (lf 7717953587)) (node (lf 761939) (lf 9150666024534118629430) (lf 761939) (lf 761939)) (node (lf 1693419988264484920) (lf 9530032142) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 7748434236364146507923) (lf 1008913531129298998) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 417835) (lf 6641611585233067819048) (lf 417835) (lf 417835)) (node (lf 1990851) (lf 9150666041026793046100) (lf 1990851) (lf 1990851)) (node (lf 3244303) (lf 1153029267886997542) (lf 3244303) (lf 3244303))) (node (node (lf 1581201) (lf 1135023662652096547) (lf 1581201) (lf 1581201)) (node (lf 581699) (lf 9297978762848117375020) (lf 581699) (lf 581699)) (node (lf 136904835670185) (lf 140748495478820) (lf 136904835670185) (lf 136904835670185)) (lf 3178821))) (node (node (node (lf 13221666949) (lf 10939924496) (lf 13221666949) (lf 13221666949)) (node (lf 15772000427) (lf 9150449830861283524624) (lf 15772000427) (lf 15772000427)) (node (lf 132506252353737) (lf 8265006135112823734324) (lf 132506252353737) (lf 132506252353737)) (node (lf 16712097973) (lf 114358336749576) (lf 16712097973) (lf 16712097973))) (node (node (lf 94567664820362) (lf 11544059948) (lf 94567664820362) (lf 94567664820362)) (node (lf 99517816152213) (lf 7822239229252087496734) (lf 99517816152213) (lf 99517816152213)) (node (lf 9224371956932425629850) (lf 8855392024062220468288) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 17249050813) (lf 140747421040660) (lf 17249050813) (lf 17249050813))) (node (node (lf 30238650327059) (lf 963875884313002048) (lf 30238650327059) (lf 30238650327059)) (node (lf 2056347) (lf 100066832859176) (lf 2056347) (lf 2056347)) (node (lf 15906676933) (lf 10402988040) (lf 15906676933) (lf 15906676933)) (node (lf 3440925) (lf 13959299142) (lf 3440925) (lf 3440925))) (node (node (lf 88255274414891845003001860) (lf 1135030259721961507) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1026930679425286276) (lf 131952938975276) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 68727060930661) (lf 16845930564) (lf 68727060930661) (lf 68727060930661)) (lf 3178833))) (node (node (node (lf 11208302727) (lf 878297595452440606) (lf 11208302727) (lf 11208302727)) (node (lf 130303739125925) (lf 8265096187314162008080) (lf 130303739125925) (lf 130303739125925)) (node (lf 14295802005) (lf 9150593965840568942644) (lf 14295802005) (lf 14295802005)) (node (lf 1135043461781291188) (lf 1153035862943596552) (lf 1135043461781291188) (lf 1135043461781291188))) (node (node (lf 96217938927759) (lf 1008901980485435427) (lf 96217938927759) (lf 96217938927759)) (node (lf 93696104730989123407855654) (lf 8855337962174994251806) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 6376054815) (lf 131954818023496) (lf 6376054815) (lf 6376054815)) (node (lf 141303956250849) (lf 882787995034877974) (lf 141303956250849) (lf 141303956250849))) (node (node (lf 118209782145171) (lf 1117002669690388552) (lf 118209782145171) (lf 118209782145171)) (node (lf 12685058221) (lf 123156577386536) (lf 12685058221) (lf 12685058221)) (node (lf 16577798375) (lf 85221681070094) (lf 16577798375) (lf 16577798375)) (node (lf 3260711) (lf 17181884534) (lf 3260711) (lf 3260711))) (node (node (lf 88858040197222780681601030) (lf 7822131135164449013776) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 4899528713) (lf 8264952088618760306734) (lf 4899528713) (lf 4899528713)) (node (lf 1135039063399366828) (lf 138001863180344) (lf 1135039063399366828) (lf 1135039063399366828)) (lf 3490145)))) (node (node (node (node (lf 1204359) (lf 3449251) (lf 1204359) (lf 1204359)) (node (lf 57727112241189) (lf 9297933711458680799248) (lf 57727112241189) (lf 57727112241189)) (node (lf 1486246156182241290) (lf 9150485876150976970798) (lf 1486246156182241290) (lf 1486246156182241290)) (node (lf 62129722695761) (lf 138002668585030) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 92918464454789) (lf 1116982328389730334) (lf 92918464454789) (lf 92918464454789)) (node (lf 131403384971407) (lf 8855193846986918133790) (lf 131403384971407) (lf 131403384971407)) (node (lf 6510272585) (lf 131953610063926) (lf 6510272585) (lf 6510272585)) (node (lf 135805189939383) (lf 7674728317161321299980) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 114908697059465) (lf 1116999922052169780) (lf 114908697059465) (lf 114908697059465)) (node (lf 66524279136297) (lf 9150666011339979096094) (lf 66524279136297) (lf 66524279136297)) (node (lf 1892581) (lf 131956428636256) (lf 1892581) (lf 1892581)) (node (lf 3514795) (lf 1153029267752779812) (lf 3514795) (lf 3514795))) (node (node (lf 1288081174635470870) (lf 16912449571) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 864796144030826654) (lf 7379508371979579588652) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 136904835915977) (lf 1130511268676403222) (lf 136904835915977) (lf 136904835915977)) (node (lf 3391803) (lf 140753058463814) (lf 3391803) (lf 3391803)))) (node (node (node (lf 4630618117) (lf 734173610343907344) (lf 4630618117) (lf 4630618117)) (node (lf 127554691580068) (lf 9150395787665754980368) (lf 127554691580068) (lf 127554691580068)) (node (lf 130856783528078) (lf 9298167915131978907694) (lf 130856783528078) (lf 130856783528078)) (node (lf 1153054011731837136) (lf 675614715594063880) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 1155085) (lf 954855490918711336) (lf 1155085) (lf 1155085)) (node (lf 16308936883) (lf 9150368773764572102686) (lf 16308936883) (lf 16308936883)) (node (lf 1810635) (lf 8265042170506912530496) (lf 1810635) (lf 1810635)) (node (lf 17249018089) (lf 17181032462) (lf 17249018089) (lf 17249018089))) (node (node (lf 3556941829) (lf 1116999922186387510) (lf 3556941829) (lf 3556941829)) (node (lf 1548459) (lf 95668786282536) (lf 1548459) (lf 1548459)) (node (lf 7315726437) (lf 9150593984532266614870) (lf 7315726437) (lf 7315726437)) (node (lf 3457297) (lf 13153894456) (lf 3457297) (lf 3457297))) (node (node (lf 303139) (lf 1080981571400237142) (lf 303139) (lf 303139)) (node (lf 1663171) (lf 7896071249239915102252) (lf 1663171) (lf 1663171)) (node (lf 9150634525732254580904) (lf 137999849816102) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3293509))) (node (node (node (lf 1006706695) (lf 954870333050617872) (lf 1006706695) (lf 1006706695)) (node (lf 8633859947400709554314) (lf 7896107262643771342864) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14430150867) (lf 109963242962996) (lf 14430150867) (lf 14430150867)) (node (lf 16980582629) (lf 135249057988616) (lf 16980582629) (lf 16980582629))) (node (node (lf 17043571204107) (lf 1116999921515298860) (lf 17043571204107) (lf 17043571204107)) (node (lf 12148056213) (lf 9150404802561591132190) (lf 12148056213) (lf 12148056213)) (node (lf 794717) (lf 8855401031261475225664) (lf 794717) (lf 794717)) (node (lf 9445872513899808129212) (lf 747680006213517334) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 10256777044239291965458) (lf 1008911876090257472) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 4362575917) (lf 9297978760649094119464) (lf 4362575917) (lf 4362575917)) (node (lf 15369543845) (lf 137997836664840) (lf 15369543845) (lf 15369543845)) (node (lf 3359007) (lf 16509747270) (lf 3359007) (lf 3359007))) (node (node (lf 99517145063557) (lf 1135039055815114819) (lf 99517145063557) (lf 99517145063557)) (node (lf 12027664485213765386246) (lf 8265096202707324796972) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 139104396091627) (lf 16846028880) (lf 139104396091627) (lf 139104396091627)) (lf 3211609))) (node (node (node (lf 747680011046158471) (lf 864780749256523806) (lf 747680011046158471) (lf 747680011046158471)) (node (lf 846771849111306380) (lf 9150548910053085855760) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 7986667591) (lf 105565330604086) (lf 7986667591) (lf 7986667591)) (node (lf 2023543) (lf 1153002877862707212) (lf 2023543) (lf 2023543))) (node (node (lf 10671480967) (lf 1080971124630487086) (lf 10671480967) (lf 10671480967)) (node (lf 135801968418983) (lf 117658348077086) (lf 135801968418983) (lf 135801968418983)) (node (lf 1827031) (lf 8855392028460266979400) (lf 1827031) (lf 1827031)) (node (lf 1157563659344281792) (lf 140747555258390) (lf 1157563659344281792) (lf 1157563659344281792))) (node (node (lf 1237141) (lf 1135017070347386952) (lf 1237141) (lf 1237141)) (node (lf 4362592311) (lf 7896161319033439420456) (lf 4362592311) (lf 4362592311)) (node (lf 16577781927) (lf 1130494775867523092) (lf 16577781927) (lf 16577781927)) (node (lf 3309867) (lf 17180442680) (lf 3309867) (lf 3309867))) (node (node (lf 96218610196615) (lf 6420223621556246741008) (lf 96218610196615) (lf 96218610196615)) (node (lf 7047028805) (lf 100067235512366) (lf 7047028805) (lf 7047028805)) (node (lf 7584210991) (lf 138004279394360) (lf 7584210991) (lf 7584210991)) (lf 3342691))))) (node (node (node (node (node (lf 548871) (lf 3309933) (lf 548871) (lf 548871)) (node (lf 100617059360903) (lf 7822176171160722800656) (lf 100617059360903) (lf 100617059360903)) (node (lf 7047028745) (lf 9297978763947629002798) (lf 7047028745) (lf 7047028745)) (node (lf 132507192090799) (lf 17181925432) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 40133315338245) (lf 10603749406) (lf 40133315338245) (lf 40133315338245)) (node (lf 1062952877763625100) (lf 9298275985030361579536) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 65426780905495) (lf 9150449851752004452406) (lf 65426780905495) (lf 65426780905495)) (node (lf 66528440148023) (lf 1153012773467504652) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 9346855575561) (lf 878301994975412276) (lf 9346855575561) (lf 9346855575561)) (node (lf 855784546461073558) (lf 7896161313535881281566) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1585320401457348688) (lf 9150666034429723279432) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3162371) (lf 1153012775078117412) (lf 3162371) (lf 3162371))) (node (node (lf 1302683) (lf 14362632278) (lf 1302683) (lf 1302683)) (node (lf 4228309023) (lf 9298122875837170237480) (lf 4228309023) (lf 4228309023)) (node (lf 62129453998121) (lf 1130511268542185492) (lf 62129453998121) (lf 62129453998121)) (node (lf 3359023) (lf 140753461166136) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1597579) (lf 3416479) (lf 1597579) (lf 1597579)) (node (lf 57728185999397) (lf 95667175669776) (lf 57728185999397) (lf 57728185999397)) (node (lf 14027415695) (lf 131953073193006) (lf 14027415695) (lf 14027415695)) (node (lf 141303419363565) (lf 138005219033158) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 13490069641) (lf 1135014319085289502) (lf 13490069641) (lf 13490069641)) (node (lf 1071952929991475342) (lf 7379472335485979164702) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 8120868937) (lf 9150539923744552026166) (lf 8120868937) (lf 8120868937)) (node (lf 1117028512710705334) (lf 1153049057351761932) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 14026940553) (lf 12215148598) (lf 14026940553) (lf 14026940553)) (node (lf 11511056563710617616424) (lf 7084324435803647606824) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 1925351) (lf 138555109113976) (lf 1925351) (lf 1925351)) (node (lf 3211529) (lf 11140644902) (lf 3211529) (lf 3211529))) (node (node (lf 14966579351) (lf 963886874261880899) (lf 14966579351) (lf 14966579351)) (node (lf 175926223028284) (lf 9297969755648862617644) (lf 175926223028284) (lf 175926223028284)) (node (lf 132506789388457) (lf 1130494776941264932) (lf 132506789388457) (lf 132506789388457)) (node (lf 3375425) (lf 1153056758496673872) (lf 3375425) (lf 3375425)))) (node (node (node (lf 10000343173) (lf 783715955024183312) (lf 10000343173) (lf 10000343173)) (node (lf 1400875) (lf 7896026197850478526480) (lf 1400875) (lf 1400875)) (node (lf 62128917192721) (lf 8264961099116549947444) (lf 62128917192721) (lf 62128917192721)) (node (lf 1990867) (lf 91268592222216) (lf 1990867) (lf 1990867))) (node (node (lf 3020005381) (lf 1116999921246863400) (lf 3020005381) (lf 3020005381)) (node (lf 1482805) (lf 7822230222052832739358) (lf 1482805) (lf 1482805)) (node (lf 2056415) (lf 117660629778496) (lf 2056415) (lf 2056415)) (node (lf 2072701) (lf 91269397528596) (lf 2072701) (lf 2072701))) (node (node (lf 14295408787) (lf 12886237248) (lf 14295408787) (lf 14295408787)) (node (lf 1564827) (lf 6715425583125804515368) (lf 1564827) (lf 1564827)) (node (lf 6778560549) (lf 9298240000213807661152) (lf 6778560549) (lf 6778560549)) (node (lf 3162391) (lf 15972810808) (lf 3162391) (lf 3162391))) (node (node (lf 1368227) (lf 1135024764781297750) (lf 1368227) (lf 1368227)) (node (lf 97926681115941660810297348) (lf 109962706092076) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16040960235) (lf 1130531060959739942) (lf 16040960235) (lf 16040960235)) (lf 3260743))) (node (node (node (lf 4764852231) (lf 1134986279256350736) (lf 4764852231) (lf 4764852231)) (node (lf 59926403915789) (lf 116557896908816) (lf 59926403915789) (lf 59926403915789)) (node (lf 8929188018558074372242) (lf 123157382692916) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16711852213) (lf 7674728314962298044424) (lf 16711852213) (lf 16711852213))) (node (node (lf 25840603750411) (lf 878307492130979886) (lf 25840603750411) (lf 25840603750411)) (node (lf 31339772698647) (lf 8265006123018195828766) (lf 31339772698647) (lf 31339772698647)) (node (lf 16980386013) (lf 9298167925027583557696) (lf 16980386013) (lf 16980386013)) (node (lf 1720439936224313406) (lf 114359276273686) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 14429642899) (lf 1135014321366990912) (lf 14429642899) (lf 14429642899)) (node (lf 8389107765) (lf 7822320299542938452008) (lf 8389107765) (lf 8389107765)) (node (lf 7047274535) (lf 1130538755527983112) (lf 7047274535) (lf 7047274535)) (node (lf 3522847) (lf 17181573200) (lf 3522847) (lf 3522847))) (node (node (lf 8412526040113757855906) (lf 6198817656675055681552) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 44535120453701) (lf 9298122878036193493036) (lf 44535120453701) (lf 44535120453701)) (node (lf 139104396091565) (lf 15973179502) (lf 139104396091565) (lf 139104396091565)) (lf 3391835)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375473) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8486322024707362447522) (lf 6715389541134645952528) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 128107132035209) (lf 8265006131814288850990) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040943791) (lf 1130517868833275972) (lf 16040943791) (lf 16040943791))) (node (node (lf 9740205152082650513412) (lf 954870333990141982) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 61026049777679) (lf 6715371534432717832222) (lf 61026049777679) (lf 61026049777679)) (node (lf 1108007568553951382) (lf 8265042165009354391606) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 113038991888536552793096246) (lf 114358605185036) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 1224988445433233416) (lf 12080930868) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 1107989974220062870) (lf 9298113863140357341214) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 15101305041) (lf 131955623329876) (lf 15101305041) (lf 15101305041)) (node (lf 3260675) (lf 114360215797796) (lf 3260675) (lf 3260675))) (node (node (lf 156136825323532) (lf 15033720928) (lf 156136825323532) (lf 156136825323532)) (node (lf 516127) (lf 9298275998224501112872) (lf 516127) (lf 516127)) (node (lf 108807456308923179341512744) (lf 140747891441684) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3359031) (lf 140750642266180) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1089541) (lf 3359103) (lf 1089541) (lf 1089541)) (node (lf 10920940896786378440740) (lf 9297942718657935556624) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 16040681615) (lf 8265096203806836424750) (lf 16040681615) (lf 16040681615)) (node (lf 141303419347177) (lf 140754334580840) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1006739467) (lf 819747502097350696) (lf 1006739467) (lf 1006739467)) (node (lf 1466419) (lf 9150359766565317345310) (lf 1466419) (lf 1466419)) (node (lf 1549304248956272712) (lf 8855446061760190873654) (lf 1549304248956272712) (lf 1549304248956272712)) (node (lf 66528440295481) (lf 91268994875406) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 12013707411) (lf 963870381587324982) (lf 12013707411) (lf 12013707411)) (node (lf 499755) (lf 8264916056523206393896) (lf 499755) (lf 499755)) (node (lf 1990891) (lf 8855446078252865290324) (lf 1990891) (lf 1990891)) (node (lf 3178765) (lf 17181229094) (lf 3178765) (lf 3178765))) (node (node (lf 1581215) (lf 1117009266760155220) (lf 1581215) (lf 1581215)) (node (lf 17248559293) (lf 7822239236948668891180) (lf 17248559293) (lf 17248559293)) (node (lf 136905372803273) (lf 90170355925028) (lf 136905372803273) (lf 136905372803273)) (lf 3506497))) (node (node (node (lf 11074117765) (lf 900809545336029200) (lf 11074117765) (lf 11074117765)) (node (lf 90068884478223274941366282) (lf 105562780467216) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14027399313) (lf 105565196386356) (lf 14027399313) (lf 14027399313)) (node (lf 16309182643) (lf 9127264264) (lf 16309182643) (lf 16309182643))) (node (node (lf 774698310208405636) (lf 864785690750451747) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 31339638464533) (lf 7084369466302363254814) (lf 31339638464533) (lf 31339638464533)) (node (lf 1728667) (lf 138551351017536) (lf 1728667) (lf 1728667)) (node (lf 1711436585126035516) (lf 17181081620) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 14295670933) (lf 954868685058244672) (lf 14295670933) (lf 14295670933)) (node (lf 2056371) (lf 9297969753449839362088) (lf 2056371) (lf 2056371)) (node (lf 15638241477) (lf 1130484879457419272) (lf 15638241477) (lf 15638241477)) (node (lf 3326231) (lf 114362363281476) (lf 3326231) (lf 3326231))) (node (node (lf 29140078370853) (lf 1080987068958376032) (lf 29140078370853) (lf 29140078370853)) (node (lf 125907571875973) (lf 116559775957036) (lf 125907571875973) (lf 125907571875973)) (node (lf 16040943787) (lf 1269816) (lf 16040943787) (lf 16040943787)) (lf 3244363))) (node (node (node (lf 79187223900077411688054791) (lf 756694358199435294) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 11068532865973856059404) (lf 136349106503696) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 117112149942421) (lf 8855392017465150701620) (lf 117112149942421) (lf 117112149942421)) (node (lf 15369674933) (lf 1044909887320539144) (lf 15369674933) (lf 15369674933))) (node (node (lf 9731956875) (lf 954870335063883822) (lf 9731956875) (lf 9731956875)) (node (lf 65424633258007) (lf 7822320294045380313118) (lf 65424633258007) (lf 65424633258007)) (node (lf 794719) (lf 116561655005256) (lf 794719) (lf 794719)) (node (lf 141304224686305) (lf 135249997512726) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 12282159239) (lf 954873085252239432) (lf 12282159239) (lf 12282159239)) (node (lf 12953559221) (lf 9298059825442386935848) (lf 12953559221) (lf 12953559221)) (node (lf 7986798631) (lf 85221546852364) (lf 7986798631) (lf 7986798631)) (node (lf 3326245) (lf 17181802604) (lf 3326245) (lf 3326245))) (node (node (lf 1368103) (lf 7084261372214724771856) (lf 1368103) (lf 1368103)) (node (lf 5436416071) (lf 9298239971626505338924) (lf 5436416071) (lf 5436416071)) (node (lf 1080994218402152620) (lf 2097307) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 3375457)))) (node (node (node (node (lf 1335429) (lf 3342711) (lf 1335429) (lf 1335429)) (node (lf 1384489) (lf 7822194185559232315408) (lf 1384489) (lf 1384489)) (node (lf 127556839309448) (lf 7822320302841473335342) (lf 127556839309448) (lf 127556839309448)) (node (lf 62129856946281) (lf 140750642962500) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 11342520455) (lf 1008913529518686238) (lf 11342520455) (lf 11342520455)) (node (lf 11142328850567594852366) (lf 7822176178857304195102) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 6510272597) (lf 116560447045686) (lf 6510272597) (lf 6510272597)) (node (lf 136905775440055) (lf 17181016076) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 79724190736521) (lf 1008905283517022260) (lf 79724190736521) (lf 79724190736521)) (node (lf 66524279136309) (lf 8855446048566051340318) (lf 66524279136309) (lf 66524279136309)) (node (lf 843877) (lf 131955757547606) (lf 843877) (lf 843877)) (node (lf 3350935) (lf 17181212708) (lf 3350935) (lf 3350935))) (node (node (lf 1302559) (lf 16107724912) (lf 1302559) (lf 1302559)) (node (lf 12819292335) (lf 8264925065921484406828) (lf 12819292335) (lf 12819292335)) (node (lf 136905372803303) (lf 16845553686) (lf 136905372803303) (lf 136905372803303)) (node (lf 3211577) (lf 1044949469739221062) (lf 3211577) (lf 3211577)))) (node (node (node (lf 4630585349) (lf 3473791) (lf 4630585349) (lf 4630585349)) (node (lf 128104447402121) (lf 98965710602256) (lf 128104447402121) (lf 128104447402121)) (node (lf 130855844003982) (lf 9298122879135705120814) (lf 130855844003982) (lf 130855844003982)) (node (lf 9445818464107210014928) (lf 81372987424776) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 11476787339) (lf 900827139132686376) (lf 11476787339) (lf 11476787339)) (node (lf 92487031301390908245950482) (lf 7895990176750040891422) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1558297154291384394) (lf 109964048269376) (lf 1558297154291384394) (lf 1558297154291384394)) (node (lf 17249018103) (lf 114358739402766) (lf 17249018103) (lf 17249018103))) (node (node (lf 1220629) (lf 1080963977066709046) (lf 1220629) (lf 1220629)) (node (lf 1414164371881738282) (lf 6715398561528040243240) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 1990819) (lf 9298239993616737894484) (lf 1990819) (lf 1990819)) (node (lf 3326223) (lf 140748629000230) (lf 3326223) (lf 3326223))) (node (node (lf 1843345) (lf 1135023665269669972) (lf 1843345) (lf 1843345)) (node (lf 614467) (lf 7379562415175108132908) (lf 614467) (lf 614467)) (node (lf 9150666052579048063176) (lf 11141341222) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3195205))) (node (node (node (lf 13221798021) (lf 13087408144) (lf 13221798021) (lf 13221798021)) (node (lf 11745452171) (lf 9298023783451228373008) (lf 11745452171) (lf 11745452171)) (node (lf 132505178546321) (lf 8855301945472603127860) (lf 132505178546321) (lf 132505178546321)) (node (lf 16980533461) (lf 127552476479496) (lf 16980533461) (lf 16980533461))) (node (node (lf 94567463469188) (lf 13087637548) (lf 94567463469188) (lf 94567463469188)) (node (lf 12148170917) (lf 7896026205547059920926) (lf 12148170917) (lf 12148170917)) (node (lf 1810525) (lf 9150539929242110165056) (lf 1810525) (lf 1810525)) (node (lf 141304224653533) (lf 1153035863748902932) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 47830836371463) (lf 963877535526600768) (lf 47830836371463) (lf 47830836371463)) (node (lf 9224227824150015983770) (lf 7822239234749645635624) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 15906676901) (lf 16845438984) (lf 15906676901) (lf 15906676901)) (node (lf 3473693) (lf 15570108486) (lf 3473693) (lf 3473693))) (node (node (lf 99517413531813) (lf 1135030262339436640) (lf 99517413531813) (lf 99517413531813)) (node (lf 8412670170696942895236) (lf 136350985551916) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 68727060930605) (lf 1269830) (lf 68727060930605) (lf 68727060930605)) (lf 3211601))) (node (node (node (lf 10134610055) (lf 810737553727979550) (lf 10134610055) (lf 10134610055)) (node (lf 103915460010125) (lf 8855391997673941401616) (lf 103915460010125) (lf 103915460010125)) (node (lf 990909030104334484) (lf 9298167918430513791028) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1117025763797401780) (lf 1153049057083326472) (lf 1117025763797401780) (lf 1117025763797401780))) (node (node (lf 11745239183) (lf 1008901984982138926) (lf 11745239183) (lf 11745239183)) (node (lf 93696104730989123407855638) (lf 9150485867354883948574) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 778271) (lf 136352864600136) (lf 778271) (lf 778271)) (node (lf 141303956250817) (lf 9076680872263355498518) (lf 141303956250817) (lf 141303956250817))) (node (node (lf 100615985488007) (lf 1117002671837872200) (lf 100615985488007) (lf 100615985488007)) (node (lf 16980091061) (lf 131952670539816) (lf 16980091061) (lf 16980091061)) (node (lf 15638257831) (lf 137998239318030) (lf 15638257831) (lf 15638257831)) (node (lf 3309863) (lf 936856480001851448) (lf 3309863) (lf 3309863))) (node (node (lf 88859811084653856798556166) (lf 8855148803294062952464) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 57729259986953) (lf 9297969756748374245422) (lf 57729259986953) (lf 57729259986953)) (node (lf 1957999) (lf 10402447416) (lf 1957999) (lf 1957999)) (lf 3514795)))) (node (node (node (node (lf 1335431) (lf 3187075) (lf 1335431) (lf 1335431)) (node (lf 31338833174537) (lf 6641611572038928285712) (lf 31338833174537) (lf 31338833174537)) (node (lf 1925323) (lf 9298059828740921819182) (lf 1925323) (lf 1925323)) (node (lf 1657386792662171728) (lf 127553751547974) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 110510650499205) (lf 1116979577060089886) (lf 110510650499205) (lf 110510650499205)) (node (lf 105015105872015) (lf 9150341752166807830558) (lf 105015105872015) (lf 105015105872015)) (node (lf 8120967255) (lf 136351656640566) (lf 8120967255) (lf 8120967255)) (node (lf 1117028513516142806) (lf 8560172032700990390284) (lf 1117028513516142806) (lf 1117028513516142806))) (node (node (lf 14026940559) (lf 1135006070465912884) (lf 14026940559) (lf 14026940559)) (node (lf 35737953542185) (lf 9298239963929923944478) (lf 35737953542185) (lf 35737953542185)) (node (lf 1925349) (lf 136354475212896) (lf 1925349) (lf 1925349)) (node (lf 3547567) (lf 140748494782500) (lf 3547567) (lf 3547567))) (node (node (lf 1288081174635470862) (lf 16912769148) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 1581121) (lf 98967589650476) (lf 1581121) (lf 1581121)) (node (lf 136904835915945) (lf 137998776188950) (lf 136904835915945) (lf 136904835915945)) (node (lf 3473723) (lf 140753998102598) (lf 3473723) (lf 3473723)))) (node (node (node (lf 2483200005) (lf 878288798419763216) (lf 2483200005) (lf 2483200005)) (node (lf 1044928033423917192) (lf 9297969740255699828752) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1712209) (lf 9298276001523035996206) (lf 1712209) (lf 1712209)) (node (lf 1153054011731804368) (lf 1153003977105915912) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 1140957195) (lf 954870334661230632) (lf 1140957195) (lf 1140957195)) (node (lf 12282388627) (lf 6715425577628246376478) (lf 12282388627) (lf 12282388627)) (node (lf 2056413) (lf 8855337980866691924032) (lf 2056413) (lf 2056413)) (node (lf 140754200477928) (lf 1044913185855307790) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 5704425477) (lf 1135007172595253302) (lf 5704425477) (lf 5704425477)) (node (lf 1548443) (lf 7822203205952626606120) (lf 1548443) (lf 1548443)) (node (lf 7047258181) (lf 9298167937122211463254) (lf 7047258181) (lf 7047258181)) (node (lf 3522833) (lf 573496) (lf 3522833) (lf 3522833))) (node (node (lf 319523) (lf 1117010363385823267) (lf 319523) (lf 319523)) (node (lf 1728707) (lf 8265006130714777223212) (lf 1728707) (lf 1728707)) (node (lf 9150666052579047833768) (lf 882796796832153638) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3342661))) (node (node (node (lf 1543577607) (lf 963877532305375248) (lf 1543577607) (lf 1543577607)) (node (lf 1417261) (lf 8265042144118633463824) (lf 1417261) (lf 1417261)) (node (lf 14295916691) (lf 7896107282434980642868) (lf 14295916691) (lf 14295916691)) (node (lf 16980582613) (lf 17180983304) (lf 16980582613) (lf 16980582613))) (node (node (lf 25839664226315) (lf 1135001672419213347) (lf 25839664226315) (lf 25839664226315)) (node (lf 846776247694688404) (lf 9297978755151535980574) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 8389369941) (lf 9150548936441364922432) (lf 8389369941) (lf 8389369941)) (node (lf 210014640652382) (lf 1153012774138593302) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 10256777044238822162438) (lf 1008913531800387648) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 532541) (lf 105564391079976) (lf 532541) (lf 532541)) (node (lf 1892455) (lf 1130517864806744072) (lf 1892455) (lf 1892455)) (node (lf 3408159) (lf 2097222) (lf 3408159) (lf 3408159))) (node (node (lf 125906229469349) (lf 1135039060579942512) (lf 125906229469349) (lf 125906229469349)) (node (lf 12027736542807803314182) (lf 9150539918246993887276) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 132507057873069) (lf 15570526312) (lf 132507057873069) (lf 132507057873069)) (lf 3277145))) (node (node (node (lf 1122313) (lf 878307491057238046) (lf 1122313) (lf 1122313)) (node (lf 1062952877763674276) (lf 9150593946049359642640) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 5839052823) (lf 7822284278442500816950) (lf 5839052823) (lf 5839052823)) (node (lf 8121147507) (lf 82472767504396) (lf 8121147507) (lf 8121147507))) (node (node (lf 11745222791) (lf 1116988376039227438) (lf 11745222791) (lf 11745222791)) (node (lf 135801968418967) (lf 123155906297886) (lf 135801968418967) (lf 135801968418967)) (node (lf 14967038111) (lf 9298113886230101524552) (lf 14967038111) (lf 14967038111)) (node (lf 1157563659344150720) (lf 9076734915458884042774) (lf 1157563659344150720) (lf 1157563659344150720))) (node (node (lf 10134659209) (lf 14228414548) (lf 10134659209) (lf 10134659209)) (node (lf 4362592303) (lf 8265096200508301541416) (lf 4362592303) (lf 4362592303)) (node (lf 1108016365787996326) (lf 10403086356) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 3326251) (lf 1044949469739221048) (lf 3326251) (lf 3326251))) (node (node (lf 127005338443943) (lf 6715371526736136437776) (lf 127005338443943) (lf 127005338443943)) (node (lf 4899512329) (lf 7822239238048180518958) (lf 4899512329) (lf 4899512329)) (node (lf 7449960495) (lf 138004547862584) (lf 7449960495) (lf 7449960495)) (lf 3539301))))))
set_option maxRecDepth 524288 in
private def p37458 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x43962978670a1c71cb43d287cb07bd0f761da83dc89270ed43e383dc892312442618492a1c3117424750df8c8a156429c50dd88d60f1a7ecc3bb1fb1436e01b808ea1b3013484f50d7876a0f840ad90d5a1961f1a395d0bd00c62014047830f8fda1caa186c30d06860c3a837c1bd20dd434e33882bd0be943460df82e9044207e484485928e6b205439a50cf8ace01a40fc50cd837e04ac17381f902be1dd63ba90cb90121d32864c4ef071e431e37190c59f8a0672861c4fd091543060b684ff091d2e9e204854f0b6d19ee33d8c5b06d62e6a33dc36106b60d745d34675838a013c0f245f58cf6148433a45f18bea147c2f8478590261e1285fc43b086602e408150bd8aca164285dc55d03d911be23784d4a173191433950b78c8a156433950b5872e0c1a859c51d2163147c3094fd19fa20a5a0e9c81f0f820f7a01dc1bd0076099c0e950af8c8a2042856c0b30205034e05980d28d4f1b0437f46a38d4614a435350ab838e08562be8214a1530e4c81750a790761e8e19b87b30f45429641a8793903a1e4a851c27f050e094c06850a18d421a7c182848ca13f02cc06850498316034280ed01d209142760e482530059421e0319086a1370ba40fc5099803e14e284bc57107bf0ed41ef5095876a01b41f0509385720d5a848c1c70af614e2847c4fb08694236038906a8ed702343b5908b90421c9a844cfd71001421e1da83df210b0234841c7c1103e1c92840c251054541fe2b985b8a0fb0cdc3d388310f3541ee1bf83a290370d7c1d247198e32206a1e2c3b3078941e61da83daa0ef207c3e0507585d22d4a839c1bd03a541c6361907087f70ecc29f83fb078941c632384d4a0df0b3c2a0803f03a941b629f83fd0b211e560df806905ce07dc3b8c3290ee2207c3ca506b84a202dc08140d982da13fc0d540d581aa004c06c4f8186fe3e02834c6690cae14e2833c6830dbd41962839061874e1c2e3fa87f70f5d1b7636086dd0c8a154c29c43d380aa0f4a384c00f0e161c2282dc5070dca41467e187eea0933d0c3588f6aa03b1acc3568f48a02f154411a85ba9e4f15040e94005a0c204340318f5500c2018c0028f26833711b423884d48107140c0dd40818e42066a002c06300ba3ad40318dd91bae001402d810503460a6c041830105f602041ab40838856109c6ec8dd700b604140d1829b02f6008c098813302060a7c8284081820a412480b81ba800b001435581c70102020c031805b02fa05cc7658f3f0d663d5c7af85770c6a153410985b7046a10247868f4d059e407214dc0b70536040a80bc5131ebd001623c808101060414031817d02e63b2c80b8f4d20b60a84213842b01f60012831c2c106ad3e8615c83089f030d841d347df8fbe3dfc3568f808fbf1acc3588fa08f2f412c3cb47118e221f7c2564ebf8d621ab475f479990121e62830c05f00c63b921ecc3bb07b1417e1dd81c500ae00b282ec2d705b60d5a82dc1c700b608542be81a3020610ac009802302f6122c22e8f4d0a5614741ec505186ae135428781bb20930ebc7af40059e7e05f476583bb1eb637646eb81c700b6059c01680571e1a0b3c0028f570812153c82484d508ba0f42824c409209218d47af4005800a00042b086b30a82414282cc54f07a1415e2aa83d0a0ab15541ec501180060004808474390421d0a829c36f037541462c881d5209f412c401504d8aba015c1ea47bd8fda1ef280bc46b202d40460a190110959412e410876a8edf04bc1ab47178e2e1dba824c50f08b102ee0c580baa08f04140dd504588ba05ea80fc8090fbd1d7680f875ca08715842b18f70a0830764016503f89c613745f65033a0661d7281ec5f705511c863ae872120771fbc28350398afa084a81bc1c7042940d608082a8a06720c43f75031828e0534016502f84a20aa2810d0210a0d1d164048744a05b1914338502ba02612aa808d0110e8540a62738377204f1b0436e502590421eda811c7530fe11e0e4138782a04320943f8501f9062208a3edc7190fb5407600380050002151c1e281d50f7a1fb43b6501b86e23fd280cc5b50835405e00380010786405625690138f6e404641087dca01f1e3440e8754a01b16d435f500b8f6e2084401480f86ce1b2a30fc80f0c3d20a63c6881d1051402612882a4a00f15d42db500583b609fa2e0c51d0d4116fe2df851d0b81400e38e882a905f02f42e98ff4902315e4350480f905e20c4407471b8e3620427f3c3691fcd40067e188229fff20947fec3651fb53fee1888ff986960ab27fbc1c903960d5a7fac25105053fce19e82a49fbb0df47ee4ff18e361cf40884fef8f521d4e41387529fdb3f7c1d14feb83ae0dd413e4fe9877a0efc26a4fe789c6175c3664fe585723f8e128837506ad3f8627181909fbf20943d44bfb86fe0df45fd4fdd85620bda7edc4e30d953f662ac83d69faf207c3b84fd59f7a0ea27e9c83b0f630e8c38fc71f0f613f463728fcf906e1e2640987888f0f20c43c34825904e20927e6c381074e3f2e0cf8fc98f4e3f1e418875c9f8b20e43b2c7f70ec93f0e418882e9f830dd413f4fbf874e3ef641788310f4d3eee1bf8fb986be0e9c0628fb78f5e064c38ec71d0eb13ed606281931f6704447d8c753104e1cea1d5cbd7018a29ba1d4c3ab065a0ea27d7c4dd06be06427d6c4f1070206727d5c41f0865) (ReplayFast.packedGroup 6 0xe5c185519b8972123a8ccc3751fe9465e0b38134a32b15440f450f788ba43da38bc0430a8e464c16787bf0e2e07528c9c46b078d45462b99150a32315dc2a8918f842608440f58fe503d146362ae81eaa3170d1414151898aba07a28c3c46708fe1c4638887c68f8704ac0578039076b0ed43e18466a30b01240f2513380820ecc09587ff226529fe0308223227d29f653e8a7f2307125c53c5181854215ec81b48138542204a8bfd16320f1119e0358466a2fb0e441d84fdd807a3f723bec7850ef93f7622487d70faa409483b8fdca2f70ae416f51798afa08428bbc2590a7145d626184cb087145ce26484d3086945c623a83d8a1d7159429f90eaa2df149c2f5516d8a0206aa8b5c5730a9618942dc47f582561fd28b4d02522cf010423583c2a2cb15342ba86b90b71458e80f87c6a2bb15b423e915ca2c31ff4897515f8ea63eba8aec7c7203e12ba3dbc7b70f65456e2728476a2b33c4c805c6450d6e402a1fdc03d07f5455e28083990355448e89180eaa2ab0b9c7935153816a03428a8c6290b6d44ae11b8075015944362ba86b92219205640a8f08a2471cd43865109846e16ea87dc04b0b2b15641ea45938b2a145c2c950df815e1c2286ec4751fb1435e5498ad1063a2bda868cd0302b2324a3f6c6af0fd942862a783d49b5f36bc6d884d49ff70e5c7fd50678e261dda7eed12b07893ed67e3819c9e4f425c418d0f521f9209e32286be904315541ea481f8986132c21a481d884200b240acf1104423c0a409c57b04211ff625c87fc8fff1d1400747fd897a10d23fdc06d21f504ce7f481328fef15f485047f580d6435a3f6c56721a11cae1fb872a8fd70da47da477180c21dc23f4c06d22451f9e1dd90de8fcb06f479347e189e6419a0eac1bd03a90f0e1d983c287930ecc1e447d986263f720fac1bf03e90f861da83e083ef06fc0fb43e3876a0f8a3d9c3fd21b91d9e3d987668eb71ecc3ad473f8f661cfa3d0c7f70f4101be3fb806e8f4b1fdc3fa470f8f4a1c3a38ac7a50e291cde3d287368e5b1e94396477f8fda1dfa389c7ed0e251f4e3f687e08f931fb43e4477b90261dea39ec8130e791e3640e878c8f3f209c3cf4723904e1c8a3e6c8310f991e3e418878e8f3b20543ce47d1902a1f623c5c8210f151c1e40f87068a931ffc2a4451b8ffa146a3e7c7fb0a3512de3f584b68f9b1f9425b47a18fd212da3cfc7e7096d10763e9841c8f3b1f3c20e478b8f9a10723bfc7d108390cde3d083368efb1e7c19b47238f3a0cda15bc78b056d093e3be824e8e1f1dfc127406f8e4601ba007c70f001d1c36386800e8e0f1c1c00747138e26003a38ac715001d43f603690fca1770fd48844545838a42ea01dc5450075425e036909681b3061c06c506f844e41ba1e9c3bb07a5415e1dd9056a0ab0eec82a50598776416280bc577202d0a6e03c829a826b062409a425d83920972108c1c70421083e0e3820e83db07140f641eb838a07aa0f3c1c503cd07a60e281e8841b071c10645d18d8a1742162c1cb058907960e281e48357061c0d54fdb86da3f6a1eac3bb07a90f461dd83d0a07301ec81c504d877641328a7c34b068a0c22876c02d0a5608421edc565076a43b41ed416382c600b23a7c3fd0e9d4226381865f0e0107e62b381bf211207e2143c74302850a06140833d050d433e306863a8b17185c2c5477580d206fc8898775219d437602090dca29b171c2f5514b8aaa44527f2c3971fc91d663ac83370fee1e82805c5790d3d205e2e385388e9f0104836900b21b91a3e34788170e9d42268448590a073071c18290388f871c243e15149899612528a3c4fd091d43761d9853f21b945160cb81baa23b3fbc1d04467876a4472099d07109aa04cc233447380460542237c47308dd0f1e1d983c6a2870ddc1ab421580f6071c1828214a28315941ef513f8066023a89ec0fb005944ee05a84d4a1d3159487451398b92135289bc6d10bd5422e845808ea19b01a4866513582e60c32004c00901d5416e277905a90130e44185443b8776153c02583d4886f10dc262843a8ee3087c174877101211cc640f87308f3720c43cd83368e9b1d344048728a26704ac898c46b0082050a897c4fb0a294436322869e8f8b1f14886512388fe448a896c5c70c4a17ba895c51707bd1f0601987c0a2470ed410f857122460b9c87e456f80d215bc86651298d320c323eec06d0fb9449e1b8827ca24b1a6424843d787760f5a891d0f507c11f1607587350f89448626584c50915447e1a582a2a23b11fc1f0511b808211ac09583c702be1ed43a3c81f0e8d44660268150a22f132c2455115877601441ea47dd8ada43d4048c1bf01211ede3db846b10421f7425851138256057a888c52b0a5a00b287ad0f50f91443e02f808ea1ef13f426a44938e9a202424947c1a12e43dc3e0510d8ad60f7a885c04d01a14426031856c86070bf41818356a20f145c84348178f4a205a109c1c70425426e2a785bc812706fc03080918ade426a000c0910002024a882c3b3006e0f1a881d0e50bd544063a9875ea1ff09641ab508ba1161eda87ec1bf0ae207e287dc3b5037e15c40fc83e105c211e4352456d876a15b423e83e0a1f301540c250f7903e1c9404750f58fda1dda879c579102243c62978612a1df14f42c850eda1ce1642875c59121d30f7c873d0771001)) (q (ReplayFast.packedGroup 6 0x152c01e85b90d7a37ba884c4d3099215cc219409f80760f1404e8217013d047629385f2813f374c02480471afe0cfc1a8827d1ad61304267846b08ee04746ed83f9251e33bc062809f14cd04762a584c9099e18c420785bb0aea375c6f5848b07d211f467d409d8076152c1a8833f013a18942e3811d1aaa012459fc27d0bdd047604e803b0a96171c31283c5023915b603183ff0e4a41dc2b686451bd5047603f8dd31ad613042678b3f0bde35fc02c847703b211ac5b8409d878a374c0178d6b013a35541ff811d167f0ffc01780531b5246a43df872d000904766bf800522d21c9a04ec3c51ba600ec2a58d6b06a20cfc26084cf0092011c13e8d7f08ee11ac8968631081e02742bb9108813b379c1a883471b6e0a9408e8d71051e2cfc5ca809d018a28a2896c3c51ba6011c6bf846b099e130423b80491ad6376c5b88da91afe0d4419f8347069a062c0c3809d046e0a946e782df02060b3c6b88109146d0f1601d8d6b06a20cfc02b804b04fa36a46aa876d07891ef60c58187020a041c0818d70878b012c6aa802f0f7a0f142bb85751b6e375c6f5847d21051ef60258d550a960f942048ddb1bae468c8968de6878b37bc31791ac807b18bc6f7403b807a378c6b583c51ba6012c6aa803b07ea375a01dc04b1aaa015c6d4802f0eda4a2401d476d844a373a1e2cd6b1bc600f40178543078a099c6d4804900a635546bf83ff23261efc39680c50116018c6eb43c5807a0cfc1a88283078a014c6bf83c10982133c94643c59ad6378c01e802f067e0d44141928f1aaa36a42a18dcf044a00ec3b687bd07fe0f12947cda9008e35fc94782cf1b9d4a3e19f834d251d4a461f28000a51f0b7c5cf528d88ee11ac5e752898eda0c3c002411d8316061c08e52878aee084201ec33f06a20a0c6f18d6b007a36a41339288807b35ac6f1833f06a20a0c0c4818b038a417c946802d1ba6085c2a1803d1bae235c0628857251e25ac1e280a90f7e35543969286a51f0fac1f68ddf04723552946c189031607a40e2852300594a2e1c083a4a51306240c588d511ae00b208ec11d02054a1e031808c8e2311f4388856ca50b07ec1215283829e0612940c4a3094a298a501c0a30142280a93fca77094a2a0a93ec3bf091949ee27f869902f2123a93cc37d05e60e943c987aaa4ef1b142e684d4a4eb07240e382a28f3f13bc26e879ea4e7117423b527185ba07b2937c257055149b62f185dd0a7149ae32c866b0a7149a6294851d0ced478626e9260a0470e248f0473f89ba49848118506898b1cfc3fc427189961314247426d84e20cbc13652679f863f1c1c7923d033e17dc06d843ca29313f48a4843ca4cb1174931c4fd2186123433e8153219149861b480c50325497e0fd82a6a45f0294917525d8a5e19e20f6c55b03d9496e0fe823a8557080411d42a785560d14153525989fa059c24752578c1a0aa292ac1fb0619494e33e8308a4a3453c152524f874649367de86e2a49715f4107524989b6203a923c463026949161b99026a48712ec24741a189ee0e3c34681a0a48301e4106523f8bfa48f61c784f70dc948ee164879aa473108405d50f18a5243c291bc6850562429c37141a182b21b9c7e281a0a07b036c81e52358aae079a919d003032948c62fe86e0a3c313bc8f0522f8b620912916c42101de02ea915c207216948a62f285df0a71482e279920aa44f0e0c371522583ae0aec16f522389ea0e3c34191dda3ba3f6a906c3792419487e066921ea44317f4372521f819600b290ec1d70475486e7f686caa43319f40a9830ca42f13dc8f152159fbe1b32909c1ef05e920a61b388290d951d863c98760a41b139c90652118af6083a8f5c6850dc647ac35a445f88be04d2907c21b1e55483637791f4a4171a0c37152098506481e13e92058aae07aa901c1d724031b4413f51ff88ba1232852c685056207c437190a505e947f60f882f4a3f70c747a151f980f200b230fc5fd0c3d47de0b88490a3eb179c813461f8c3e1b928f9c38f0dc63f140cf482990520b428f8c833104a203a8f7c34504fd47b680086caa3d71c6441a51e98f4220e28f3c3930551479634686e2a3c70e248f0c6850dc5477e0a08194a3bb400437151db8aee083a8ecc55b03cd475e13e82550bd5475602a8820a3a7154c339852f0bd547460a9867d0615473e0fd82a29dbb15440f34e4983ce079428e8011042138f639e87629c773b7471e806d00d638ea71ecedd1c9201a471e4edd80be01840318edca10701841fa8571011e420c1f0501588d6010480a83c6a39b154402481e8a39315348e441f78ae207da8a1c6770ce20ae48a151cb825e0b128c0c07923010016002808ea39315cc31491c78d7a16e2315c62b0b75417600980b720ba07aa409c079102547162b386b320d9464e01983ff2325470e3d383a68ed315743b451c1802207aa8dfc357237b192416251bb84223f9410951b980a6156c16e81eaa36f157402b83d8a36b00c484351b384ba0d5a8d8c5cf04b946be0be830a800b0014000476980ae0f5a0e9c1d30ed1437602a90dca32308d48c851ad8a9a1af42db51ab87da0f7a8d4c5470789469e2b58031021a421a3cbc2b906150ca63cb8328a34b014485051a38ad6018c018810d07be1cbe841808a81931c1c39780c8a343010416781d4a33f156c0f5519d8572) (q (ReplayFast.packedGroup 6 0x75c13f4dc3854a0aa405991f89b7f138c0c94dbb83261d6c41686cc9b33114428a4d9580f242aa6bfc4dd0a0d35ee390819e9aeb0b8c1484d6f8aa600f26b5c0370a7e1594047872b0e4e1c948129077078e126c0454ad782324362097c12f2379297602a91708b1714f42c5481785c20b9c1758eaf1d7615f4109476b8312062c3b547fb8aa6440a3dec2e703f106fe03b817a800300040df8d548b1f163c70d83f91c11163e1f483ef1c1906fe6ba92af037e412401d41bf8132378c26484cf0f7a00ec70f8073091a06fc6ef8dd71b2a163c23f8a5c8b1f384493884031bb506fe3de803b1bc606fc2c747bda55e41222c7c4d3099201c421e456d80f2040a100c021213106fe2a58351068e171c31285730b76184c0df842d03fa0a8a0dfc4d30992163c30940018402376c6f187bd1bae2b5c00081bf0ada00ec6b591a71bce15cc6f784d30992360c2c7c0ff086915b66f187bd1bae2b5c03181bf031635bc06b904904be09ec0828da9011a1c9c825910720e508066f187bd1bae2b5c03180010a9606fc0c586311af6374c2c780371bae018c26484cf0076387c04688170e4a44b42b68deb1fae41dc2ba87fb0b7236dc100807b091a1a926bdc40910412b5e1f283ed22211f9631286128f7b004401d80511ba60ffc008803b009a35fc0278da900a2374c0df87171b9d074e2a391a08003378c00081d307ca452c56b41d383a6377a3b5c1c5009e00b22c7d04901ae041412f827b0ed636a20e9c0011bc635ec2e381bf1bc6062c6eb80630aca074c6b7808d0e4e0c3c82588050fca035c3de858f0c2a4aa23f2c1bf1bc6097c13d87e51b5135be0c58d6e83a7018c0c5810503a600bc06841d3820a062c068810503a535ee0008d7b020a375c0319049005e074e2b281bf009e36a406a825f03a61f926bdc001037e378c0c58d7b1adf00bc01a8da904f6035a000cdd70076016c70f81bf1bbe0fdc2b291b50aca0fdc87180011add360e2e386270c2535ee94c8dd71bbe379c2b0908695af377c2008dd28f87408436641bf837e378a3b6cddf0456373a0dfc7c3037e085c3b684c11aaa00ec03d89a4948f195429c49a59b6e087c6e747c38eda085c0df91b90309130602784c08edb06fc6aa876d1b510026004815e8983155c13d81e8837f06040c192ad255e085c26484cf037e2694206848d0f86375c6ca84cf098211dc0c5818900ea071c016847f135235fc2358dd28f871324267848d068e0d341838d950f860b9c6eb847f013206240c5892d126200b23e1c4cf098211dc0c4818b1af6370c3e18dbe934b085c95781bf1aea44ac05680711b6e365426484cf091a0d341a3830706a20b9c1518dd71ae211fc56b8a46837f26940df912b00ea048401d41bf9b7606fc6bac121012a00ea4d2cd831b32062426484c1099e062c20684771be612346fb87c388d611fc4d489a5013200b20dfcd9900d206fc6c184c9099e02b40388d75091a37dc23f8571256249c48a58dfb1ade0fbc3e152b19b06130426784771be611ac1f48cfaa55b4ab4957c011008a00ea956cddf255a36dc1108dcea55b01d401d812120914aae20880aca553154c2f752a78312062c298853300594a963588710a5470d4419f818b01a20354027827ea5430114056476b8a8e010c3b59072800308ac00051098312062c884529f89ee067a94ec4e306da1b326d1c1590d1a368a94dcfc907494a666ef83f71bad4a5e3c287aca52b061c0dd5293873e06ea947c45302514a361f891a68fff1ffc0a147e987ea1fa2944c47f210543362b890cc9c3f00ec1a884c9068e133c6b58e1f1ae2041c6aa807300ea36541518dd7091a11fc56bcdb71b2a0d1c1a681871b9e0c1c1738ad701ca300270fc07100f201dc6aa8dd71b6e36541fa87e91b9d384670883fd1c3d384670483f31c21387e1f48e1ea4e31554025840b07a947ce34c830aa26f18341525109838a0124016508589ee47ca42fc173030921760299270902f018c84290ba813f217c24b885c800b00c4002408b80c60f8201ec5c7212100ee01d8d6b007a377c6e786b3013e3554018822b080e0014393830f2096201404583bb1ba6375c2b2906c81171acc0458dd30a7e471483685631b6e157c2b08deb0aa619140e388171bcd022e0c4818b20be022c6d4802d0a82071c2c885671b6d027e01e8ddf1b9e1acc01d9109226e07140e38da91b6e150411385670b22200404f8dd6a26f00f46ef8dcf0076442489b86b30312062c01683bb1ba6375c29f8183030235fc6ca847f202944de0258049008e374c6d48d7f044e1c5a884c3fd221244da8c9c3bb082d44de1f283fd222320846e951098096374a2b1c5630d5a16423dec53f0a82374c02b8da88117015c02a8da920de35fa01ec03b0312062c045803d005a14c42a58def0c5e44da397c063044a023a1e2c21f011d00f601d81c5067e0d4413e85330a9600f42f7409f838e36dc0368571038a36a40c481871fae41dc23383e11b2a11e40bd82e11b9e086487e409d8312062c888408b807635ac1a88347005e0f146e9809d042e027c6aa83ff2212022c2b985770aea36dc1528dd71bd601843de872f2175022e6aa8dd307fe18c42a5833f068e061c2dd85b91bae018c896808b020a112c0dd91698d7a0ec2896c72520ee42ec35c8deaa213027410b803b2212) (ReplayFast.packedGroup 6 0x4db62708d0ca6ab0e0c9c953338f524b8e3a98190a38b05f470447f59d2e041c75e45dba7221b043fa935527220ddc3fa82b905be075c33586590d8204149bf45d9a2024b2228cc5db0a3217623fac7f504a24e441bb91c503ae09fc36893831e9547163fa9391020a4c4c9b9929504a20ddc36085e7234609fc8cc81c503c206ec1cd8fe3057a4b8c06880270c0d1fd69c891c50fe948c63429230a38b0ddc0eb82df055e326c9c28c2507521e9c1c1835f0f1e3f0c68f879b0d0a410e99986e08feb47149c88c9b26260ea43d487530f4e3f0c7e3838320864b243fa5043870630ec342835f26d91fd698983a90f521d4c3d3878f1f860ddc1c1835f273a1fd416f82af0cda47f434293751a611fd60e6931307521e9c7e18ff30f5a1dec3d4875307064e740f8822f045a02247648f232422492c106807b1e7e410c3fa8ee0a73b2e2c342936da6da064a8e2d313272247149b9c7031e95471698980bd0bce471464d8c25075207343d6877b26e6041c5ba81f104594dce3d3838316ea4dcc68f51cd85723f941cb86c52399291e3328a46a38b0dd48e282dea737075c1405399a57a3cca9cbc5af08314e561af837f09c24e4e9878190a7234d4c690538f84b24b929c6d2d909194e2e0728ebca71313d47e65335a66a2d029c3c6d31fd249aa9c2c31b1a3d4dee3a9866d26f534be5f48e1b1a5d4e0e68f831b19354e060fd8dd6a6ab04149aa537f8376061c0b58dd707320d5c185857d04aa0804108537d82960b7a9bdcd0d1c362f4a9bccb8d03e230f29bbc5810d694dd62708192a6e71a1498e537198360394579536f9682039454d536d89661b8a9b5c17b03094d9e9b38aaca6d304149885367a3ca2c5a9b2d35d03754d8e0c092849bf70d0c1a58dfaa3a3421c8e8819ca6c316c431c535f83964b829a5c383269540f691e903d253d4d760b68e08a6b702f46dd5359904a1d4c2718dbf0d9a02f42e99198a6af0d0c16f5355a52a3f9297ad2f518714d4e1b0935187064bea9a7c6c504aa0d5a964c4f725914d362fb863aa697208c41687b19c221ec29a4c36126154d1e0b48162a68b01c40565343a5f23e029a0c78905314bf697e8c38a67f0dd41ab82df03c242727f8cff10ec54cf69108aaca67748845d852f781fa4bda99cc3a11f92067298ec78f0f0e07c418c931ca66f075c11e533595364ad45c15333866a0a2c17a53318716067a89ec0ff22794cbe0c482bb1fc54cb616f932b826e4ca6271836d26420642993c42d08214c9679c8f0105ce3e0a991ceb124823c8a95ac0e507164ad2990d0031fb54c7e3c28756a6274c7c9898b8aa63f0c9418c8cb0a63b47f419a8290a637078484f5319a15a0044069531786c24bea98ad0730ebd4b8e8d192e2a6270c6c5ac5311a61a06ea987cfef074d4c360b58e08a6173f241d352b98b664ae2984c7a907514c1e0008e1f260b174c951530382da06ea980c5c704fd4bfe1ba834b05aa09f297ec0e5162d4bee1d392f9a0e61ea297bc0f900594bd68f28b96a5e7091c1ab52f183e20c6479152ef86960cf41a89176a5db077c975c0ab0489273e1de843c939b27344e78538a5d3175c5e952e78d9a4ace959882ca5cb107c2e852e384a20dd480482a9233209fc0e380b300f24a8c0eb81e1231e3f8c29592e1857600b296fc3751fc63fdc15e8538a5bb02f496dc7531b7d4b662658432a5af0a9496a82a8a2ef3fdc8bb8356a59f0dfc96752d580f2084a969cfef07514b469108bd2a59f0df460152cd857a0d5a965c3bb08214b26072819ea58f30ec0728b18a58b0d5c7fb82550a714b0e1de84328c97192c29c52c183e23cba95fc0bd02294af603a820ca57702dc12e52b983f602ac1214fed86fa3fb295bc5b30c754ad627a819ea5671c7c1d352b187320d5a957c1d71ba60b7a8d5c5b323554ab615c8dd6a553056427a819ca5331ea43a99220a4b3077c122522189c649828fcc2b923d705ac18551e59fce138c8019260a39f138c36651cd8a721a4c1048308a38b0d2c14246938d261a5c29c51b58c0a182429c51ab815646a60eb8244a34f13f421c51a386ea078c305c25104fd181e303860b0a7141760c5905c8c3f0e3430f4fdd871247aa1f3c3e71fb9379e1c98de69ad70fac6b543c580c20f12397c3f50e5d1f1603387c48f6f0ff43db50eb87d643aa8d0c38d2441162e2b0858aa313018c8d5517188c64962501c09b14050aae04b82aaa29708848e24a7f880e29fa1f8c3f123450ade0e182b6849f0704127470f83821c3a3cec3b70f391e2e1db878a883b0edc20e477f876e1dfa843c4f7210d3fce1c48ff29b7f0db46df4043808646a26c1c5791b0507de03681f6a25b137c4074e098a023822097c2d9025d29762ac8a5ca257015c8c451118472473221dc40d0875151602b8544a20f0e3c7e38fc309ee421c0ce91038cfa054c24750e3a09a452c13e50d98a26116284cc82d0e3e3e02843c38f0dc541ce4128fda9f6b1adc7ed830b1046054c7da502183f642d27f9c4f323c938f61ae83a09c3713849304e1189ee3f1c7e1819d05d61b8a704c39b020206aa6fdc2bb1b8537de0bc91569be70c641d44def833e38f408947ff815e00e43ff4de79fe60ec26f1c4f10a0e416c3f785f71f8e42a406d819e9bbf41443714ddb872e473a6ebc16b07320c1a6e9c34b0676)))) (q (q (ReplayFast.packedGroup 6 0x37441158de0890b07bc107921124960834920857700f612149ce93dc890b1214755935b01ca4b1c56c9149063a2c443438f489d572d649b78eab26460bac75d44858dee205c5c4838526b6039497e91490b1217f45888fc31dda3dc424286e4a7a34af403a82b927a14f2603c93c8a7bf38d471981091ca94f66268843ca6b738d49918eb984563ae202dc3750762016c754c1d704763aa411e53358c8a153429c516f83ae0dd41b68eb505be04dc9f14eb589c60db41a58dd31fd6174c9ad4ea983ae0dd4055818305be374c35e854d0c5e45bc2db49d58b3614e202dc2f500b60ae4184867d13aa06bc9f48ab893ab016c4ea82f49b6f391c75781071d09291e7548dd093ab06bc08282b9060e06041848375076205bc0be817302ca0b7c8058287148e37447918f47051e2752523c1e3020a3aa475a93351b6e3abc52380e5112d4cd610f8e35051e396a75ad05d02053aa66dc821f1aad0a1e98a933480b70bd402d8287184916264118fda850f06bc1ba83b10b120a1c5ac8ad901ca3aa403b932b030930e698a92c8850f0a1c9fd8b7503e23c8c757831d00ee2c6476d82eb210916260d78375020a16245ac8ad901ca30e46478ea99d5e38d410f8eb0991f41ac85682829873138c1b6838b01ca174c366882310563f1c38e81991fc2306e0a993ce902f1bdc9ec4589835e0dd41d8828716ea07c4791831d1a3d0a1e37b8b8927be391c791822b0d7a3caa02dc2f5035e01fc1ba83b1058e06040c1881700b601c404c82871836300c5a08c3918760c742c48f3f1e860fbc2df86351e8130e660186f718724f742c384910d763d0c79582e71dd10a1e9fc93fb1d623aac7578ea91d6a0b9c095847f1962323c0af810f094e1d2401c8286902f205c6124d839b06124240bc181035e0dd41d893f3102d4ff63429084902f4fe440b93fba6de03949638ad903e20c7479148179d623aac9fd88170d6232c29fdceb11d56205c8428ad8a7f31bdc5c493d927be3c8c9fbcedb05d61adc79653f3820a06bc0818013015a0dd484690ad04fa078c14183b127e64fdc31786faa7ef041408180b90df6113431393f50d46407468f53f589fa10ca9f9c6f717124f7c6dc905ca7274e4c72653f189fa4e329f7c57d00f208429f6d14927b94fae2fb8436a7d30e3c27b91dca7cf04dc16f53e58aea1a829f1d3211fc14f8603880ad0026040a7d8d3d91805043e6df8fb1021d4f7e0f893d8a7bb300c61a8ab927b713d41c78ff302b243129ecccaf15b24f5e1c593aa97132d045c48b5915360e149d553d5871a482a9e9c5210b714f46108857d03020c2a9e7c13703094f3628092f7035610e40b4881ca797176c66453c980f645b29e3c6650d254f168398832a78316d412053b7808a09f29a0c101054535c633e86e693af039496485fd26821d8a17ad3b713b2275c2ed8ce706ea0bd415c839107624f046b8820927860d5436186c5239a14e48d186faa78704149ded3071fc935c61c883b1163630f41c593bd163630f407290850cfa1a0c18581731a7d15b60c5856d1ae14f062ed8ce705ea0e4415c93b716360c249e193c118794f0e33e82510546036c84253c185ea0ae42ed8ce707220c2433e93b716364cfe072908493ab373c4ea8eb0948f0dd41ab933f029642724eac3570d1701dc83542f5a76e2c6c52389d913ae176c673837519660e1c9bc839304a20ec49e086f727520bd496b90a90a3a149c2be820b01b642143468d3f01f645c401683b583c217ac13f42f59966291c9db8b1b070e176c673937907264ea427b81050bee15ec91e82131072006c03d80750eca06740ac8d3f09fa12340c284cd099e3f8c88592fe810b3cfc0f78cb3070e2e344ea85f70af6460491e82131d6220d402d807b00ea03743c98ee11c9e0bd40aa808501121a2c1da53a984a20a8c80480db0bee4ea494f53c186ea176c6738a47276e2c6c9bc8393076209446598d490df61a1484293bf81b6495a9bcccb3070e2e3461e937901ca4e64991831d277b352437b93b3a756351a9cccf2f24823af29c8c075042546be9cc8e62948f176c67389d913ae0dd49db8b1b27660e441d8838f235e351c52386faa35f075c1ba93b305720b7c2ed8ce707224edc58d9391187a0394842867d235d4ee60c182dea7674edc58d89d913ae176c6738cb3070e4ee49de86f71a8e291e9d58c3d03ae4efc52393b2a77f075c35e823c948f09447f5804503ae0dd413f81ff03060b7c52385c71bf54ef66a486fb0d0a421406d80e5187a4eee1c9860d205d1d863b082f8a7732c6c0eb85db19ce0dd41d88343068a0e4c16f8feb187a04dc05e92c90ebe053c3a98d3309c2063a9dbc5db035e339a9dac753031d4ece35e8244a7631b0c29c53af848a08f49d6c0752155176e1cf85daa75717f496493a99f8a48f29d3c4f323414e961289034a7470e6c7f151a38bca468a81ac39b206908b60e6822ca7430d2c16f539f903e12329ced24b041a01ec24853939c8a087473b51cd8cca3f9436191cca7230e5c128837503ae07ec13f90090c4a08f2096c2bb025a0b7a9bcd37919654e161b086caa7072ab49648b96a6ff1e9c1d45375a4c22f4a2edc5db27220e0c1af9374a6f7036c94f50358c1a40d29bac3a726f61ea29b9c67d210d4d565568e1b1611176e9c886610bb6053c09b835f26aa) (ReplayFast.packedGroup 6 0x46ce26880b9083e46ca9dcc44d272d4ea60628beca6e30314556536f897211da9adc4cd097e11da9acc0c50eae1e1413652df99664cec56c8751071a48ae7e392c8a41f039458d933d155a0db43ab80c504921e141345203a15a004484f5149a2923c449078e56a293452411182291e0548060e693e69d6b01c403a82a2939b14047f4489782de48aa369c34b05ae09fa06fc1071c9d016e9e5805b06ea037c369839304a2480c1d846d386ea016c06f81d724021b040828eb507621bb496f82b905be480c32c866b0da60d440e4825502fa4d0418582030a72273434f88f91fd20e3427f93ab112d4b7e02d80df020a0dd475a83b10da2075c1ba8dd304fe0b7c12a86590cd6060c11d82450aee080481b4eb583ae0dd41a1834507220b7c7f58eb52463060c11d52018de2179c8f7d1ef076147ee1c29230a3bb397c797821b1e2d4526720821d1c8d44ce1ec91b700a209f206fcb7500b6037c3608105277a016c06f825106ea0e4c1d891dd035e1bc437686c1265e0414899914903960af48fd857b0426006c01093c7007a03448cc51fb84a20e4c85492d70a5644f28eec37503c248028a4c251201245248f591faa2df0dd40f093b6a2930dd483f916b03c609fa899c25106ea041498383569f6315ec30940df835e037a7b4d34f0c252e261c589d7a75634722b6c5770b71037e06f8afe850f083c90892bd0aee396c7a3822b1ed1037e06f8b8906ea275c1d68fb10572016c3608375020a0e3c86381ef184a0394964856d0ec60d5c3c4829b050d431e27b838f05720c249a090c58cfa054c8634b8980b60dd437889d787620e4464d40df80b60414170838701be2d0496484f70eca20e45c483750de2179c33083b1248a2e2c1a284b9097a1a1413f82830dce07842fb909f0879037e17080df03de083c908924b2482083495e857700f64d6c07293ec85eb1bc42f3863881bf0b8402d80df05ea275c18e86851e92421497e85851e8635162ba93d30d41275e1c38d45187607c44eb42f58cc2016a06fc2e106ea041437885e70cc2409c1d884b9097a0d0c1a2865904fe0a0c0f0909f01be30ec18e843d10222e0a06fc2e103e2037a02dc05b05ea0e4c1cd90469fc317dc91e4fb58d064212757c36d1fc10bd69e5805b07220bd41a2834306ea041475781d71fd60b7c75ad10b003640dc0c1857704893abe02d839105ea07bc1079241257a15dc1c88395184a4dbc9ad8b7485eb016c1a183751f6a016c1c882f51935225691480e3a5ca14e206fceaf27f63c8c07280df01c622548998eb5011208ac8629370a26719941ba82c70302060c76d82df1d8e0784333913307b23c92862c5af1e550bd602d839506f60bd4862805b075a3cbc02d839506f60bd40f88ab909ee477483982f1229143165a08c3915353ed60eb93b9047532ae35e86fa934b060424845db871e13dc862923c80b7176c66482f522de016a1daccb10d0632aa02dc9a500b63ed410481af038e0bd41da91a30c1a42a406d935925be225a9acd3c30d861b1429c43b5876a0dd499ac6fb076147ee58b8ad9163216148fd4fb5934a016c1da81af06ea0ec412882f50df6183485492d701b615f47da92df871e4a7c9ac875e9f6b2a6c56c8b19063a2e0e3428f48876b0dd402d83b1035e26940e382f5076a08245c186c527852e0e15c86650caa14e444b838f09ee3ed21dac05b134a09441da82a90af6084c0828251278e0044010860f04021b0c96f90491c3d0ed64d2805b06ea0ec437b81af04a24b541da8b829d530b740c24b83a5aa15dc2be852b01b6071c89e82bb028a4cbc8b884cd026a06047558a9b16b22e0c3469084876b149c28e8375076926961ba83b11d520dd402d83b1266a402417a89a527514f1e008801b06ea078c71a53a98c1a1bea8f5c38f275126961ba83b123d64f444d251eb85721adc18449a5a01217dc9e385891f8648f444b8ad907121b84523867d23d6183c30889a50cca4b7a9e8c181268240242fb85891f8648f456c83891fe61b8458893c98cfa12429e3ca9b16b20e1c9d4535986da4d629a0c2b9060d4cd602d8251268147ae7278e4705d239726ddc36d09c636ea75ac1f11c8d1fd63fa8e5e9c6b034413e409d90463f0c7f9405b8bb6041402d8e3523d6027410181bb06ea0ae40c3934f03ae176c4ad895f1d6a05ac12293350615027602d81050376176c02d8e3523d6075c75a809ca3d704149e893c703764f2415c82110afa47aa9e3cc0f16c6083c10692410aee01ec75c80e522da2b9a71ac5db00b638d49e38c82a7e7060411d53c7820a4ab40dd4e359c6a075c11d8eb583ae0bd41ba81831d6a0b7a71ac05b020a06ec2ed805b16c6303c0f88e351e5d4bce97b916c9c6b0bd42ed8b6303e23c8c18e8ce50b123f0c9fb816d1fe6336a02dc2f522de016a04ec2450aee4f2481b405b80b60bd40d7809c9aab38d473c810d1d6d207625c84bd0879121640e843c850f35cc9798290813b30941ba83b127a2121415c809d061635542be821100f200840e38287278e15342dc93e38c6a4f763148436a78f3ae49b7c0e515fd3ae671a8eb91d61355633e936f210a2a6a143c2b906ea4f1c34c86bb269e0a1c3b6c76d1aa9027615c93d106ea01ec0be817302ca084416f82870a5615dc0f0909d013a3aac1ab51498ebe0672755cd570d0f)) (q (ReplayFast.packedGroup 6 0x32cc18a93789aeb0c547a54829810a0dc41d78d751e9502165ba80851a41206e1b284e102820642042c08519350a1e271814110510216042810503760a1c9cc881a9b9f4f9c5df48d99c1240e4a1b481b80b6516446c82b106da0e246e782470e461e6c3d4881a9b9f04149ac81ba903750ec40d8bbe91b30db402d8c5517464a64a1e41a788ba069a417c36d09c61d4c412882e810b0a1c46c805b07264b1c63b8cb3062a4de412893231b9e37441ab81af0df60944659805b18ee0ac458d91eb27b6021469f92d70a521a548b882c4a6471bdc991537998ee2fb49d481cf28c14c8e659839304a2506c1c993bf27a54b1e9638c9aa07b0e3c81e52c7850e46bc0d792c6a5530e1c95452c787264b1c97ec8231ff94b1e1b3941f15fd403e411880e905f36fc41786cc850f0a1c6904b83870a4c8c06d900e850f0a1c5c151af80b6319a5c1c05b28b22e0c6238c8306ce4b3ca2d4b8380b651640828c2503e24c8c79180db257a0834a2088178036004406840df80b6516462a8bf5259e0d841d281f10f524c8c791875301b64af406f8dbe850f0a1c9bc81af16350a1e64d81af11b2205c02d8b83184a07c49918f2325fa17f41434b838dee46bca2b81f126463c8c963924b1705515e55c8c3b2677138c8f89216a35f2fd45648c7501ca4f1a40bc05b035e46bc6238c03102e0c8c65851af80b60c5418e8bf5159231d437b945691b32dd402d933b28b246bc08288d8a35f4cec08281bb273246baa32d35d1fe631c29ccc25126b30e6ca0d533ba88e46ba657d39900b6311c6578bb12676175c0e79358a733016c18a8ba323ca31ca8d7cc9b184a07c49cc805b28b23ccca2c820f041a15dc28e801103d63c6c8d782291f09463602b918ca733326c7a5805b062a06bc5fa8ac903e2016c5fa80e52731518e124836b24420e143ac45d980b631dc5fa8ac917460e342ec4d75835e016c96f8d75062a0e145fa54619e1219d474452dfa5be300a6bac05b062a2fd45648ba306d203941248d74a8bf1534339545d86c2516e97c83a0a8b35164623831f1905516618a831918a9403e0f8831505623ac47918287051a1e6a168d00f05a1515e02d93d718e551563318538a8a70c547995451850609fca27c04f233d5136012801701a1512e027804d05bd34f6342868d1a7951269aa87a684d70d7413554419d12037e06f8eb0a797172421e405b80b64f2aa16c0c51d2d4f7e00c926aa07f3a141738e7e91b303549ef8e98852700640f4405b85260e4c46c805b057240840fd818102e60c24886928480b706bc02d93df207d4df60ee937ca07f016c5e9810500b6035481f866d28923a22863d41f0ea13a5627b838f0339236602d93df00b6041406a8e89020a016c06a903f06ee510415c94430cda06bc14983930d82387c7198357048e23641b48e950ea21d5ca168785044a09a246cc293207e0ddc15c8e1f21fe1b047fb805b11b22ab4863820924d5511e1c983b0a88351040d7903f0cda016c08280d527be3a24a2394499d2a1d4457f94451935511e5d88b2f063a2faaa22c38f1c21510e0c1943ea53f0e3c94f54418cc240faa1fc1e900920b7a726c2211c9950f61be83a0a8771d44910539f89fa4e7aa1bc101286d50e62fb80db054d50de30682a6a86b154c2f654339fa61b92a18c257247150be0e481c7054950b68e88a9aa83344f4a0c542b883e43daa14cf451e12099c74454278452393a0f4c2df280207a2a12c68d0dcd43fe36290fea847183c3088538a83f3f0c7f083871f8e3f0c94f82ef01b6507c3cd54219c221d42a0fc247055150769fb82a6a8370404704941500f60a8aa0cc2a724de081c01642ef871213dc84382ef03394b3636192cca82b5054154541781a6033c00d825724de5056151857b04254f7e0628bd2a36302dc8d84d55a7be3554083810b1d1d504e06a8e96a8231d4c930540f8c8a1704338540d9f7a502e1ae83a683333f1c3c381990522054ca04c1ef060d501e4c78993005950169158c82a8073ef47f953b3871a4eca8e8c4f7071e3f1c7e191d0a803156c16f41a78cfa1252099c1a702654ac615c92b0a7ff4b249fdc765066d4fe611e824500ea40da9aacfc3210d4c7e06a8e9284df4c7c13752f583de0c22929c0ab0b66090a915c383074d410e1c28fc30f1e410c3cd5201818a092413451fba5ea30f2697d3fb27050a4e14993ca962f12cc37242e58cca19548da42e3a40209a2149c1af207e4fe49ff82490cda19841b7805b071a0b8c69782b907220b949aa8b170ea217f47e1878705261b840f792529a5f0e341728b1926aa2c5c56c87511f8647ea172d22b0ea24f5c69742e38de20ec41c8810501aa0e341248369018a3a241728e950ea21e1c148922b15b20b8c3cd4e959c363432172c38d01ca4b1c56c93550d0a1d443cd82e305ca3a1474a82151cfd4ffe9fc866d0cc230bc70d87511f863f1c61d8ab909ee0e3c0ce8153210e19f43428c0310130ae440453fb8ebe1d4c9ba53f980b62f4a9fbc57d0d414fb638e883897d32fa41c685d926cd40fe81f93e71a4140fe02d8bed207e3f6c415871d26e94ece9d98b1a97d32ab49eb8be8a7cf4c8491053d396364ff46a453d18b6219026bad2c90ebe1d8c39187891ae94f1e0f8831d26454f0e0be82dea77b089c7955367a6ce2c6a2ecc5d92441) (q (ReplayFast.packedGroup 6 0x65c77889590bfa3dcc8b680db085a3d7c7b3806b088a3c9c14a8789106e4e9c1ee90d502c125666a3934319c520a62268dce8fb71bb41d842d182820b423c9c04501a11df628e86128ee70afc18546e78d0a410a042c08517a512d61c181f786420e920fac68503e90216042810503ee06ea244c313063631d21e4c321196107de244836907920e0c1d387a71f8620a402d81f728ca311a0fbc3c9091220a41c1839b1c1204049ae815306d20e9c3d487530efa498419a84b503ee1b9c1898c9a8dcf0da40f79279193512260428cc885f33f1c7e1929f247a036c3b942f781560612134d403074d07de1b48085105207dc1c19067048e0ab42fb83a707061e9c3d48fc30ea62c5c93041f7818a0da4144895912ba320c66d82b107121a34279879305ee0be4134824704960ab42fb86e7106620d43a987db031a122409c813d03ed09a606282688f271e443c9877d106a091c3b986e69b9f16cc3204785847a4b4412143c9810a04141e481ba8ee717dc15643c9a61a20a20fac389062e0ac427b9087210a48dc41a80db048e1e4c90982a2810b2dd408280851052373c06a81af018a1bb402d8e8903ea319c68f8317193507d674481f5045a2b220fac1fb1d0a0b841448785028204f41678e810da215140f68e931d1602842a18e3300c207d43b9902507911e160fd8369031a39ec3ab875503061e143c6823b24ae073416952938c8a1a826e7c829010a0dcca2342f38f1e1e6c179824703de0a8a414c82917a509a66e7826890534a4c612805b18ce09241c6877d0ebe20a2949cbd3184a46bc1c68be30492419e3be87a928152f8e0d78cc88efb03145f14269818a0da40c682cf05961df41344e11820a504a6e7c363264134be274867697d30e341c48c0297c70da43a987830e460634166826897bb07ec7fd4085810a34820fbc06d20ce07da579c5b5048508b61cb81fb045a1d9441c9087247a19f42fb9250845b0e3c27b929f033a036c0a98be91bb502166e78085155a2bcc5d8805b17460ac41c384f727b62f8c27e822d1f8e3f0c708819d210e0a1c0a9867d21c22f72579cdcf020a4a4c6e78085155a016c5d18bbf072234bc57992fc9a5f373c0428aad172e0e2c2718d2e810b373c04285d9820a4a4a042cdcf010a04140dd92210eb620b402d85d9267a0e4c3a8836d283e326a2ecc5d925be0ac4a318c2497d30d2c8104085a4421d447e38dcf010a2fa49638ae7253e036c0728c0f0c1a497a963cdcf24421d443ad882d00b60e449638ffd15e62b22963d22109c64b1c2ec51fba6c640825f4cbe926ce47ec7ffc39715e5373e69081af00b60db49b8836d1b9e3ffc991537198aa2e8c91093598ea64c8e3d4922aa3630afc810429d853a46c2990c7510eae1e6c3c29256a5a301240f65257866a0b24134523b827204f438a46c98bee19f436f40df8f4620b43644085820a021406f81ba810b02145c684e3165e49843a987a90eae1e143a880c500b62d341b281af16c64c345a0837f04920e8491d826881bf2dd40d780de8ef3081c1514359857e0d5a06fc0df1a4109b613f8111809e043e2a881ea81bf043c06f8085072204449b38af3045b1d44968411181be04441d7808515fe0e4414c41119a42043c042839107620cec1b8808526ce47442c4410f9a42021406f811100b6138c991810f045a09b49ba87510eb63f1c416935884db01fc06d810b28823d0433a863504d908b604280df02224c8c0878391045a0d2c1ac422d80b64c8491092571745043e1d7805b105e1d7c087822d26b220ac38e8dbf017a04347fa86331e8108b606d810b215218b47a0410f875e20bc3bc82510722016c727822d01b6043c05e8ff504fa17949b8422d84a242a4151862703de08b413f5371809207aa9acd29f267b3ff45645323810a037c0888f4aa4af4cf48e892fc84db3d0c1148f0882230e4402d81110dee09b42c48af39f8e3f0c8e8834b20790a66128882f10661d7c81e426d95920c8c58c411187220ec419e837105320c8c68f84e306b208949ba80890ea21d5c7e3873d0f0a495c06d929f26e22ab4579811104da16bc21f85d30c810d6627193750ea23f1c9df929f26e2043a14cc05b17462b24910838f0ea23f1c1ac429585320ccc14a52c78eb620b440752998d32483e0b9849081bf06bc06f5201809e07aa06fc0df24024ecc61e5201984a34fe1c69315105130e62a882808f03186436641998cfa1afa06fc0850722016c06f8d3f18ee30f45f6937906ca073c1248c3906461e046a486f7035e0ec458d920f06760e2c0cc4d3f835e037c2ec8c25071a0db427193750ea21d5c7e38785270630e60e7920081bf02141c8837107621bdc06f8c391a9206bc61e838d1636039496490850ebe19f434187531a7e206c0b984fd21c234ca6bac173195f13f48704c3981be06bc612838d1ffa208c7e38829a5922bfa06fc05b18ee06bc02d8bf5071a30e4564408596ea021441481050376037c19e833928352e0e2a686789053021402d83712532326c0428339067a037c1b883af1aea016c0828ba3018a48843a88fc710523a2433a94171e12004402294151c9e08a410d8f431e4615dc96a482980b6311c65781af15920e1c1acc60d26f60aa206fcd21010a20a41ac8c9b00b6516406f8c2503e22e0c2c440df80b6037c623529998ee) (ReplayFast.packedGroup 6 0x429618a90a4a39f073c78b50b1a0fe15cc858491986da1d4c4128dbf239e02f448c543388ba441aa12c1fb01ee0a8aa0dd0010d99505e1589278a827156c339540985360c0a9d8c959276214e2a02c07b206d500e22c8436837f4efc0df42ffa8b22d645a6831316c504c617f8130a7a7022497453bf80460074081464b9fd2192c26a53b3863e0c8c67253b18402009c08153a9858a0d5a9ccc1cf1e114e0e11e823b015616da748ce851c66088c748413182624dea9c0c1dd014208ea9bdc64d0589477e1b291dea6cf073c5b151df89c2477a8d8c2cf1e2d46be0b291b0810b46bc7a59367010a0c7c6645367a6ce0dc4a2381af1a3a4dec57f41f586ca07d29bdd3d71849275e1c489d6a6f303946f7447388e6442a964c38d25914d9e9b391ae81bf0d8c13082c901bd4d9e5e99367010a073c02d91d9020a031406a8e82a6eb0dcc1c887daa6e30ac44af5367842e02129b1c28f1e5d4d463d3940a80a7014c13e533d89fa441a991d2f50cf14c861ad83a6a6130d8436652fd88c2135297ac69108c2122a974ce5707e6394a96fc6910d2a48a2963c4cd026949e612483630e4549d61b386cea42713f421e50c5872e07ec1c784f72042431418447638ebe1d8c3918789055e4bd414850359a424ba468e4fc99f9250f269ec37906ad34be0ed823c93ab169c4ea4b898aae17aa4afc36505a2206a4acc025003e040a19ac335055e5024148493586e20ec248cc5d3050123e632486728c9f193c23182c4810b02145ba44898bce514214cc39306e20a621e4c685289102166978085208d0ed61da8c550912311a1dac3b509120f221dacce5062e320a179c2c106110a560fd839723d505860fd8397201104be1c19432810b05840428251206a04ba0b1d3c50dc904be0b18161010a34bc0978379020209446ed8701073603641da86a312bd058e0b0808511f234bc09783790736094414a891903b24c3449a82a303fe08d417985352472058a48cc08502c234bc097829506f20e6c1408935205e171c704818124f10a561bc833b04ee4e0414a48f98736040493a429582020a52179c70101b21aa435f4295873604142808e0902a6060406c817d048a16d41da829501a2016c082805108b2207c3fe847718ce0ac41794295816a0a521dac05b188e320c4ac8cb2825f058404293a5025d0b0e69e83b4825f061c0b0839b010a094416186c106ae04bc697805b0e062e242f4930d2426040481782a30c9200f2161c161010a094481a816107360214161860b020240bc2e38e09030209142a585ea8587016c04281611a5e04bc37f818707364b1c986891904a2076c49a902f054607fc11a82c30736508c32680d911f2257e69e8f7491f3407465842c38736061c87f93b106ad04be0b080850586016c0c3839b04a21b041ab930d24263fdc08082a303fe04bc2f085e90ca214e2179c36511f21d443a98fc30f5250141c482f31fe60c4c66d412f84a20e6c15181870d820d5c3058233237a04bc0988184926b04040b042c3810a0584697930d274a05841cd8187010a016c38092c70586246648c895f13b224d441792d186264c22963cdf11fed0b0e3808161073602141288101205e0a8c704860f03020b0c3059279848a16ac2f542c383b608d4413942283fb1b0c161835682c70e6c7048101054607f40b152138a6a00ac1624d3f804600540684d2f82c202140d78d3f0726016c6978c6706ca2bfc68f81f51935419e7e38fc3207934fe1c983710fb6348414c8afe9a5f08b457f4b898c16409c0ed86491a5d0a5622c843482c305845ba419986b612d20b0cc2503320a54042805b071a05849648fc70f4e2e2469f92c91f8e1e9c1b28d1f096a33225c4c38d25921d7c3a9805b1712179c378924509d223e4633416182c22bfa69fcc5517d30d7c1d349d789e6509214ac1610332016c14a8bf5187630f455c8ffd21aa0e3c27b8823185e3f1c7e1819d2416421c0a98c350cfa32ba14acd3f1a4106660b08c25020a06ec14a85b10dee2bfc072819921090a561c689d715fd05865ba81af052a419c02d8cc918ce2fa40b08c248dcf0ac4373416186b60e9c3d38c9b1a3e0ac418986e682bb0584001815ca0cf30940d7829500b6319c1c6836519920e9c3d387a91f861d4c40d8d1f1a1a4f542808d1502f247fa638c641085a18e25f1c35f1ffa3f7c25a4295984a0a545f48be320ce484c3748c7109fe016c0b68c6706be0e9c3d487530f4e206c64d8d0d05620c4c870867d2085484e1af83a70f5220947ed8d20a0cf2f8c14a8be92426197c02d9066a4af1d4c40d521397c60a5402d9213268631da909cf4b12b20c4c65950d59036400c8964c739fde206a14ac295184931c61c6805b21aa31cc638835f1f7e4e9a86ac38d06b60e9c3d38fc31a3a4e9c68a4295835e0e3414a805b0cbe3324833cc6706b60e9c3d4875311f3206c68645df82d645b214ac399035e021414a87010b62373c2ef8c3d11f2303c1c1816b1a8e4f1486a90670615435633e86990dc613cc61a5067857e4bca6a3c1d9014209122efcd212686332214ac085052a16c40b58dcf0732351c4c985de9b9f07140e3823c9a8f190458b863899c7076c33c45df8bbe179434986be962f10b48b6495d8d321afa14ac39905c206bc02d816b052a30f45fa8c0f12b30d949a84295835e))))) (q (q (q (ReplayFast.packedGroup 6 0x5414248867d210a4f1aa2cd4b129fe2c5400283750de251ec1d6946f01b6541c07f80fb04a2521413e803b03c24b34a8284fd258652849af9458aa0f52c4a7f86f128de2c5406d95052a0313f49c6d50100ee4e32a82cb0728d6522ca7a8721253d540627e90bea9ff06bca585485a90a0342a7ec37501f609448cc827f009e0342a58c503296206eaa72c37503c21b4c16f54e38d421252a58c5030d4e00141ba818703523fdc0d180fd0a021bfc2f394ad29c6052c56b94f90a6a148c295927d21464e6c31a918f0d3e3cac80e88c6a94b072413f540d89b23312002c0050dd21bdc58a940d087e10ac31a808311571aac28184eb030e53cca3794ad1156085ca5b94a91fd243ae6ec8d571bc243ac6ea48ab834606a407e810101b6540c79588b12952210c3f588aaa81f0d84915540d800a5034374940f0dee020a357c6af1e5652aaa07d4cf29f252b2a06c00510b71af431d484f909e128c42d50eb80c643aa95dc2430c76047481b50d38ba600023ccc1dd26fa52d42ac90d2800b00143788503296206ec0d480fd0202061c1bb86c10f3218d4121940d0a5614c481b92bb212550360dd818729c5465e23191969ecb0dfca054799a9fa00123a6c74d02b5077e1ae922a81a7110ca3894a5196d0016a5880050c6a140c37f824300f209140ee80d30076077c1b781af05360eb4a72432b87564784193c4a9178d0016a5885030dfe0dbca06839f042e2c54a4394f3058e53d472a8f411d1e3d3c1ff80050e521e6419583270d620b84a078f64a9ef51bca8054b1962a53dc31a842b087e140ca5886f109ba06ec08080fd0352068c06d94ff2a0749048bc8796a963140c37f946f035e51ec06a84eb290203fc01d94b1290d54063a987f1291152c606d94ff01b652c406d8eab27a63fa4a50818502a640e4040901d15ed5206a3780db290253fe7958b290fd653faa40c079290153fe9408a06a9ef53dca7ec6f106ee1b0428181bb030e140496194e2a9f705cc9a054f98a024b0ca5454f7a9ee4396872863aa5b34b6424a54f7962a34aaa7ac44319de129467b54aba9562d92a40c2110a525202a79c55907a1520603c9481042153c682b863aa9df3d0472a821f1e5143962a990e50be55036a4280d29a5715342de85290ce1337e2a783d6961b1a143468cde95ab0e0ca068ad5033e3f1c3b287a71072502c6958bae95ab2b543428b0ca81b4214913940d155553b6a5494aca9cf0e0c3b84d2ba0463fcc6954b15a772539a583cb15093e12945834b15961a125c58a46d386ea1b4aa75c079191d539e226841929ce11342d283d9082553a6961935ea9cf113420c94e703c20dd43178281274309fc02693a0a9cf113420c8503002e0064226862f0b321694a73938f0a724f7c15e86ff06de53a402a805705bd53a62268412a9cf005c00c8a01030e14042198fab0a720af49ef86ff06de0e548d953df802e4f7aa3fc4b928fd538600a94e0a9cb4b3433854e3837606a4a568ff72951538602b917b02f5537e1af928aa9bb085424554dba97a06eaa6cc1c5038e0902a6bc0c511a95356317859b0b4e4e3ca5154b7838a52da040c4f10101534e0ee80589a8734142548d42a1a3127424f90d0a9a34aa44aa54cf8a4a14cc2f951978576465a08ec51d02395336666849f198d532e1af94c987020e9aa63c28104fe428c1a5944aa97f4134a5f54c5a8960342a61c4db14e1530689594bf85ba11da500c0130022040a4feca0114163e044fe4bfb86be2feca5f906509da3412a5fcbfb0ee14b161ba92c4a97b053ca564975895225d2a5dc1371f5d26be7ed8cc292eb128c688496d92ea12a4252896c92eb25d425189ae99f7127c2528cfaa9730d7c7dbcfb7074d52de0e3823aa8eb445c21952e186ea09d40f092e095232a44a3a8a9f06362a3aa5ac14b00b152ce1ba939b03ae182c90154b18fd62ca2819d033033952be06289f2a68b01249a254ad83460612a54c14b295152ae2218a04a953051497b54a781561052458c8a9108222b47dd88b0a8cf0d7c0c94f2ba8ce3c8c795822b1c8d519ea338e570442393aa33c223043e3d0a668d46719be129466854a59f762f1aa51c539285e4ec2a50c145029644f2a4fd1b72222104aa4ec16d091940fe81f8e88a937104c0c2814b07b1526603b8079268151e62d994790489525e26d8b04a92b136c9c2549389b6333aa48c44319f14b869708356a91f1e94283548da50229e42548a5aa917140c53e849f094a29caa44d46509e2141aa43ca6f094a299aa42d44b21a6154c2a6863aa90714a4a40c51d0ce151fe25e8432a8fb01dc0388184a5672c842528b0e8ee30d8495993848d5f3d9472a8f291ec23d043578770a78f2acc5698b03278e2a52a3dc5370a4a19c2a3cd1b7083551de27883811af547f62788fcc998347f466b84a3198151d6192831915b94a6e94d819e95232a44574831d159d51ce5948319064a2ecaa38c443182947f625484a519712cb61c291fc96532ca459684a7166151be26d84d91a2551b659084a915f151ae27884ed15e22c1c2538b14a8d30e040cf937f9f8e4dfaa33c49f092e335aa32cafb28c712945815461899610f2a2cd4010ce1515e1ae8361143951562218cf6a07b3f0c7e38251072e40f2a1dc81b22024aa200ec01d00220542a1bc65328a93f4e1c18fd32415) (ReplayFast.packedGroup 6 0x2fee112822b1e2207847544b619e863d147278f471e7a3cfc2c590e723112d4679588b294e719542458695112922ce4598b67092e2da2459c4a3093a2df244ac53904aa225221cc44d086d0b761ba94c685b706bc0028501139e01741ba85030dfe179c21e842105b64ac414042db838a078482e42d789de034a02ec05d0a06199c963425d8cda1bfa02ec00500ba189c28086330872107c45986e90cca17ca102c6d10dfd06961af906480bb22cc02e85b1048a077492c8243296e14040c3800514e618b44e7926f087a132c268841f0842097432a82dd05ae0b6c29c8357040a00b40d28134967313bc6ef850694e722cc02e85b1296e1404002863b135f10d41de82e491b30d7c0fcc3a722be1ea20bbc4ef244d017645986e900ba113431a862d087e1bdc002817703f22364822946f135e128c24e89fd16f926be27785070fe220944d780d386be034a0fcc8b1208a177c106816922da0deca378a7309de07e428387ef0ff23f0c38f8ff317d22d82539d46f13fa2fec65b45df8732177a4fed3d30946127453948b1a072455c925417781aa51bc1538f2b09de141c3f787f91f861c7c4fe92ad02ee07e4a2082e91b6d07e663e94e716b905de91386e316a20e1459c405d91661ba400288b10d7a18ec86785f70c1205dc79586ab28de52ac75b8f611ec63954794905b080e14f402e838903f122c645986f7000a16bc31d90cf0c1205dc79584dd116216bc8c982e482ef4844108839902ee45b2459cc1d116618d43168005222d49be28089cf1c120e6c9379346a22f09140ee94b70a02273c21e905d88423aa69a38ea8983b06bc60e50458a02445c21e4c1d916618d4226843f000a137406a8c1d261a0e6c06c8cc1291613bc1c185070ff21c7ca20940b28e5307606a84dd19825234a209045064a4f4c60e8fbb179941164218b2895131bfc3539386916706bc42786050c1214040c385030dfe1a9c9c3896d1157213c3148418909f001421b484386d20a7627780d387064192002c0050c1a1824302829d000a189c314862d0c1a182430280d310861bc437b8431085e06bc1ba8c8f00ee140c50084dd0d5e036c21584eb214610641a8835303c6541432584909087213c26e80050c52034c8d488131e56189c1ba86af0c5a17dc20c82e5108622dc22180b71165213e28180050c4e1824302843101a60dd435786a70dfe06ec0c393868d5f0714a52442b86ea09fc98d828281a7034c00286050c12183414ec503053a1bdca6d429d8cda140c37f81af0cde196c9d840d38a060a7437b81bb053a1ba437b80050862183431686290832137445580d3109e215ca76429d800a1814304860d0c5a18a4215836f0de20eb43579319053a1064a438a891c3e496496693b09513204c79594ab29011abe0d7842b8a0606ec28186ff06ee1a9c002829d0c5a18a40c381a9162a4b348c0881104860b1c20c86ae816f0e0c82d4005816e001431994fd016e0014319842a800b4aec00293a10a0602dc33686ff151203fc1c9814f04a2468c1ba94fd0c5e417413e82df213e0ae415d805128fe06148228476a0bb174c000814f03c210641ea935b05ae3f8a544c0b70a06001433686ff151218bc2f293a1075a480c82e51fb80f2540a82ec14f235228041ba818528fa1064345810307aa09f49ad905c951302dc215c00527420dd4647814f28f904b626384d1086502de9d080050a0604b421f844d085618cc31a80b705271bdc0dd40b78cda140c37f836f016e03fc1c9814f01aa00ec26e865b0cde036c0c2815301020a4ca3689e70486091414d82d7209a4d6c1ab49e7a78e05ec22e848b0fee3cac9c74293829e0ae48fd82df03d244ac00c935b22ee082479589e715424f9c54441bf89b62dea05bc5030cda1bfc1b783ad140219bc1ea865b029e19b498c84dd01b60614a3e935b02a6040c01d8293010202dc0df946d25ca0d5c22e93b105ae122c2be824522924e3e54493e713cd04b609692bb8dee4e8404152b7848601e495d429385725264081818b016e0d5a096d3a1000a140c096829303760dbc37883ad029e03ec07f863b030a174c000811d256e0ae415d94b302f6091427e81dd29d14ade87f94010be50a4e002812d2742053c31d841914022084a42412d8a060014317866d0dfe0eb41b793a1296203fc9c7829301aa00ec95b814f01fe4a0ca51829b046a07ec966812d02f6535427e92c2a94708ec826865b29aa0efca3f8476a56f053c2a693c70b7a15dc2ba947f054a3e841a582df297e41140c242938b32169495b94b30cb6053c14994a2a9670d2c15c92d6a96300149d08a010a9a52c42d983d5029e5212a58c0052742140c0a7854d0c5e19b450086ff06de07a41a582bd25ca4ec42cc83d5290b51fca3e8477098642faa2cc36d17894f1e00a82bb029207a29d0d4bd00094b860e281c904f94b1e33681af0dfd4ac606881e127412c560c392b0800b2c5437b8503000a06ea875cfe91d5643aa002cb150dd200141ba8503258e18cc27592e10502428c56b94e4a5c303e4280818706ea07140f080d105060d4c7f494eca58f068c0d48501162a00141ba92c30d7a18ec96394ed0392513413e52c78a024b0c07e80f9030e07140f092e125ee53e49af92c6962b52c4378946f000a0dd458a80db075a53fca2c863329fa52cc64780772932)) (q (ReplayFast.packedGroup 6 0xec27590ea887314d41df85030dfe1fdc336848b09a50b96002845300ba18a41ce84191026231c7958667087222ec17248c7800a0e7408c805d0c520e740028453083210c407986050c12140c01d81b50dfe1a9c336896d270d0e7602e8629000a114c2818129036a0e74a6c91a9048a07744638ad501ad231e314824503ba46a4a6c86050c121bfc59480d6873b0014229805d0c52189c46389e706ea1abc5a88f2b0cce0b94965839d09fa22ca5a8c6090c1a084401082e493cf231c002805d08a604a44f380d7004a2b5601382e493cf006400b82e4918f0014229805d036a1814304860d0c52189c28186ff13ce3cac56a83770d5e49ac96588c7095222da56ac00508a6017409486090c0a140c0da86ff15aa0094594c02724d52b569ef80d693cf071c108802124d525d619c830a873b0ef421a411d86d2516202ec05d023a0e742d891a8873b017435e839c89a71e644b8849712dd0e76002845300ba047431d85e5086e03bc07980f706ea0464970839d0572199c45e84d31e5625d445d802c92eb0dd40a5885b83c20b7a269c4d30832415c42d48bd828a05940c2485b83c252d21ced2411e56216c1ce866707b2106c459485b83c252d4333841920ad047602e86e9000a04742d8922f03ba114c31d92590be614c4a6c84371f5603dc07980ef09864adc016935f028a059409a411d90b6017437494cf0c5e0014229843701e603bc08c811d09fa0b6420c92c3005a199c82b94b50aae3eac2f9411d80ba1ba4002845310b618bc08e843701ee03cc1088f2b0cce1064459485b80ba0014229885a8f33127425189a889a7071c8764205a23a064a02ec00508a60174102825d82e64fc2102c0050a0622f437f805d09a603cc08c803b06ee1a9c22982050bce0a04141863b03c24644886914e840b001428188bd0dfe097402e82b909a603cc07780db035a0ddc22982050c761e64a5b947926fa279c0c28165005a25d467d89768f33140c37f8377057215348868ad5293e1e642094ad58b7a15dc1868fa102a60dec6688b071f5a25d47e38cfb0f4e502c5e642058a0608124f3c13719a22c1c94f91011f5d134e229843681c74dfc94f405d800a22f412e89e7035a114c594862f00ba166ca5b9479086e036c07980ef023240dc9cd938101c60e7627e92c3005a0b660a2919681c73304583929f1f8e1e9c1c784ef15aa502c24b84a317950176594862f04ba001445e89e708a601749f180db0232490414091b7082613740d68b51198222cc5839477253e3f1c3d388ab075237cc1fc832519250176594862f117a00140d685030dfe279c1ce837708a60b6427e92c316a24fd42cc85a500ba134c07191b296a313f42a685bd0aea51d216ccb2904ba001426e88bd035a140c37f89e708a62d442d2843701e60ddc5b082bb05b24daa5b0d49f2786526a5a8c4ef29e610dc06d9241198222cc583947711562b541fc84a5092e340a594c8bd000a140c37f84530da218ea4f3c45301ee10da12ec503117a09724e7ce5504363ca24d7c57525b122f60da800491573944792821f1e790b76263843485b715641ec420181ca4cc20c7d4b70b7901762268029a7ba1062002c02900ba0014100843f089a18b431982db0de21bdc1d684dd05ba207419594bf031e05f416a8485183a51ac58385070fde1fc48e8907321a2350a0c7c2dd103a0caca5f81e109ba0dd4357818502a6307427e9197031d213e27787dfa0e61fc4283448589fa1232100c4850052017400282db0dee0eb442785f70c4e183430486051156207c3fe91a905ba52fc10083bd004210d410884fd16c1080616e81e309ba0dd435791a90a720af41008211041e01ec185869b291a2c1ca7a88bc840346a479583750d5e0b74a5581e30402191429c479994ba0b7a242c00527b9063e0b889cf090900a602e80050a06063c014844d0c5a18d43368293029e06140a985030dfe0dbc3cc84fd08ba05c40b9881d091652fc33e865b048a43244f3946c8f33207419584770cde0f5400894e08657130ca30402980ba140c149818f0a06001402e84370cda1814304814f030a1bfc1d6802909fa11740b990af091508063ef905b153e0e2c5a140298ffa207c23b866f0cb6402c1dd8201212214e47d0802902f5063e02e85030526063c31680050655006e00d8011019d0cae06a8d55290d063e02e850305262d44427843f135e01740028503037613741b786f1065613f44e78799026e063ca434799a8f6035426e8185232e05c40b9948729ee520c5948799048600b4a18903696532ca41098f2a96534984594432b89ba30dc0a98185026e522c0c7d4f70656063a61bc4dd183b2c1ca35838f17f740cc2834b619e56090c4594b51935e0174281844d03761bc437b90e4951330cc24b8c3694e7336424b8ce093fb0e04a0549af8c52001431a843681c7072c07148bd871e416a071c34b057a038a45ad03909150b6e02e808284b7096c2e8405d800a017416d88b506ea189c357862d0a0226ba45ac2db0a06017431386090c0a14040c381af06ea1abc5444439916a128c45e42db85b6199c02e80050a020b6c35e91a9274a10e435589cf06ea53cc21b86330d5e199421e84cb084229cc5a888b10caa22542af91a911660dd435789fd1d722d845fd8e571cb6396472e8e530b16019c23e90e707c5) (q (ReplayFast.packedGroup 6 0x145e2b38e13000601d404591b90c564d6c6c5846b16ce145c20b462b8ab618aa001c5671d56022c8dc8dd51b0201d40458567009246e42ad862b233e0b1c28b87b30f6a41dc3dd87452262000c8a045178d56384c6c5846b0302368423f91870a2e40523f3c47d20224a923cac2211ba11dde6c982211b351cae83b86c50d8622dc29c857d212e3702393c309043e41d22b3c5670aa21c9c31584c7099a19f4245855101161b1436181c50b3a14e400c810f0cce375423e89a908d646e46c047278e4e1ae46f647278aa218ae04586c30d8246e49ad86708acf18ac393808b0aa2159c03f807506a60d243959017054a291c5b585fd16751cae31a8df08e4f022c2a885671bd118ae6ab81270116355c2079345098e022c2a8856727b1048e1a98341024501d61f28075209a445a2b3c5730c5501d6045804900ea043c8c6872721ce3882091c123050501d62b38071098e008436284d10d86071439380751c421544395853880eb159c0398d9f00ea37140388d77012a0b1c04584d1098e0d241a790d121da06ac11082e7060e27fc54780e50f2a2cdc21e85830c1a2d6a393c3f30ace01c426384d10e4e3784395c57308791c9e2b380210d8a1b0c0e290e50a7215441f48e128acf022c02483e5015a049c1f2904d0a7f14fc1fc83e91c3914fe70583ef1c1d022e6ec85670116355a243c47d20f1022e04582351bc2085c2b283f7090e15746e887e70d6643bc2c986150d8a1b042f58de4890f375429f803700c6085c36186c10ab6121c39587270d56409433884690eed24f6361857d124b0c1435448318d8615f434f47c18806357a3bbc53f0802441237ec725061e41dc4028f250b2611e435586a28117159c0458242812701843e08d8a81231b0c34f86a108f20b84418408b927a37442638349069e1334045859f0b3615d42d083090122122c1a0834901260ec437e8777191a1a0c718477786362c3471846fd9926340c3468e3081271b0437d81b90df902461fa8dd8811707142a8893d1ba202442b386c50d86439429c808b1c1600dc88b82170d86024c60086bb1c55024e6e28e2701261ddc18783c48117131c1a4834f099a022c1f68cad061237b46cb85b5124a1a3424589709b2f365c26384cd0d1a1a1424589c49b2f0d3c1a48309098e13342458930995b1ae43618c018d3e05cc350483190623c92045c2170d8637042b88c011c2a32b434f86a108f20b8488b90fd21ea022a656c6bb1c3130066e0821701261ddc3e490ba927b159c6ab47e787ee018c874458da116441229ec3f700c243a2243c40121b50f8e29e86170b1902461a78349060e159c10b84c7099a071412185510fce24f42af859f0b3615cc24a80911ace380c6e68da50fd2389a048ce3b06920d3c1838dd11bb20d4c1a482a50122364c6e582eb090e30042fe8cac812302443bb87c907c6365a600cc050d06300249ec1c5069e0d241838567048615443f386c50d86439489c8538926324c4341893ca2730d3c1a48307042e445c89c85b522be35646de8d9b1bf2455c6fa515f898e133424a915f1b2637146e6847d05d624c28afd117098e133424a915f1b4a1f746cf515f85ce24c449e86831ace389c70a9157806e4a2289cc4c7099a12541a78349060e24944b8911b8d1a380c6e682e71b49445e88b8d5b07ea382a88bc3e907fe35723f3c6c50d86131c2ba86a924fa14e22b3c5670fce0fcc6ec50ed87e637e2875c6ad0d66380a873c3f307fa382a3f3c2391bc1159e2b382331b7241dc84b8dd88acf08cc11c8217038a20046f08db91ba2439c6f685670d8a452c3598dd50b2643bc3f38de50af249c46f4861b1bb9439e3ee8dd8a1cb1b1436181c50776157429c50d18aca159c6e24e239c4649c470e50a780ea012411980aca12b1bdca2343e380d6121c1f1505d8ae618a42dd432f8d7242e214bc3a7065e0a5a828c5fd20b53f5e22380e51fad41161c084f120c940ce1b585d70f853f5e27884db1af53cde18d943c9e6b3cd479b8e709ef701547a3c04b03093d163a881909e333c647cd83f91f1d3cde1ff8f8e9e6b0fa41fa8e6a9e330fbc78c4f3184323cba794c2e11fae43f2792c57121293c767be83e91ef53c667c883e91f353c161c184f3249a503a639cc7307413ae679b83e91e693aa67288e5387d2394a730c4dd1cbb13c42839051210d396e27785068987130c28a4e5994da110c67a4e4b80364a82721ce591c86398410c8e4a9cb33964112821f1e09396678c821b1e6137ee223844114b137ce03a82109bc70dc48f74ddf868a0ec26e1cf1f07d23c726dbc5530bd61b1489c4d6b904a1b2a15ec2bd284637ea6a1c3610bae4854a054cfb8dda491261bc59b0c7530762ce841097f30d6c1908fd297970e3c90541f786b607da5b0c249214e46825a8c36503212ca603c928691634fbc458420f841e083428e91c083cf07940f380110a3a084a56ac0631ad51cbe01a872e823b0d7c08e49e78d6e42ba1a8c0fb28610cfe1a880010ba60cfc141496d871e378a463d42f1b8522f627b926691770e2491b43b38766446a3e1c4db0f8510e61c48bf8840b0d7c10241fd831207f2218d0dd05bd0e761b586ca85cb0da40c9405d800a114c02e8629073a106421880ef01e6140c17294d9048609148c081dd117a06d4016905f08721aac37486670232) (ReplayFast.packedGroup 6 0x163e09380ac837f0eec2c7872707ca14ac0df91ad1e6906fe1dd858f037e1c9c31a8f348e4f0fd420383ff1f151c461f483f31cd1163e729858e8dfb1e644dd8499135518ae1df90c28b1f0eec728453f87fa39ba29ec4f1070e2fea286c5af0821142e27d92c2878b0f1431582dd85ba0eec286850b0b1e144c1f48e288a1b0b741dd853f0a260fa4715450b877a0eec1df853d1e32143c28584d485bb0ef41dd83bf05ba10fc78c85110a1a14fc2c784d48c570eec31586fd078a3d541fc8f4c8dfb0f141dd83ef07d23d3a0dfc1bf07761b3473283ef1ccd1b361fc83e91cd906fe1ff81be8c5715fc21f862a8d931fc472d46878382070c39143e787163f5a1e8c36f21290f1634383c513060f442bf83e70c551a1e1f382dd0afe18ae271884e8c2f41cc3f845cb8b6a02ac20b458b87763d3a16ec58b0a26143c16e458b87763e447078e0d0a790f9e1f3896a8aff00ac0108019004e501a2aec0ab0b710f9e1f390730f52264c0dc940f129514f628685111fd10f9e27783e68a2f215c223899687cf10fc1dd841108260f9c2d78508813f145c04f89bc8a2f125c4d6809f888e029c04f4509932e111c053885687cf0f9c4cd84c1893e262a238c497094a2712236c9a9093e26ca1fdc3bb07e3029c20943e7a0e610fc41983bd077e430c36493f487a30eec1df84e5265611da1e2c46b26510b761dd8e171c32142c7f441bf877610141fa8f88826b191449241238b8e172c1544093815e041c3e2408d88ba4dbc8ff408b86d6175c26d86cc80eb165423b406d9ec2089c7a040678aa60f44238846d0c661b446db85eb0be214242e5908906e2438a02bc5c70efa17aa001c06d1bba000c826800300ae022c8dc90e500ea102c2048067026a381c319862a80cf000c20480570d66378202bc09300ce3744046808b000646348dc806d21ca157402b807502460f620d5c6950915048e16386c108d2199c0918b8b171e06fc4274123845608846a78d5d1aa61f9c2be8d668127019c6e8808b00064634895805700ea131c1a4834f081649c40919345214e02b43b4866700e62db48ff83070eee06ac6818c9302b2435a033c08b0006157489583530682019c2059271222a0a0a033c08b0006439403a80931aba388420480668127000c8db8dd10116000c8c691b921ca0b1c03a846905ba10246c58d610fce38b42be8dc7043e024a048d1871b3502360458003231a46e48728075236e11a4333904d0816102422a862b01220f146ff8dfd1ab237e40318711011a380a1e2c4690a060b1c1e283e71a9e35746b187e70962359c3e98579100a162c6b243e784562de21e2cd8b1ac238840198063254a12c471687e30afa1cb41e28dc68123022c03a80032372413422a862b0812102c87281350a26024209acd851bfe37f46ac8df921d615e42be8e011b7a185c53f82230df902463598e2e811b15e42be8e011b7a14f42c5406d80064394036843f0af204b2036c43f025a01b400190e500ea15ec6ec8dd11b720fec6f6406d80da000c16e840d1bc101b66ec843f0d8a000c1dd86c30aba145c046861500da18ac6f2408d80da000c872808b011a02446f28de1098215cc6b683f11bd1024621f80911ac1023609a8d570b02000c872857f00da022c03a80630d0e0f9c37e872b011a00c4393472b80da022c08687279bca13046b646fd8e4a3ca437e43e780da022c6e48dcb09824a346b441359aae36e4001806321ca15e403a8ded0fda3742036c3e71aae022c001912b0ba60d4c1a08283087e01b400190e50116463402b83bb09a2131c1a784cd038a10d43088071022e02cc081905f29524d1c09a4567891a1a8a1fdc2210fb90f9e001843f209a43941f3857300d90f9e03f841885bb4134001406d887e04b2033cdf906920d3c2ba85771c4e1c9c6e240039bb2019c0018ddc80cf000c04586c509a21b0c26381c50ace019c2a885730a7200648ca806d0c2610d44098101069247ac444406d8c5237c2033cde10006019c31585671baa01d404582dd102601b41fd87b50f7241dc3e8872b00fe0f9c84b84490c3a3722395cde5082a187467a40679bc2159c033800309a2131c21a806d8116204c6b68db9009e01b4001808b0446355c03881172555019e2b38dd500da1854033808b1bc235cc40986a98f2a36e21f3c003011604146ab84112689019e033810907cd18ae36286c11711159e001812c85bb134416e40918ae604b2036cdd500da04dc001807501161b1436181c526b6156c315846b16ce22fc0484517a12204b2036c08b237236140018075011607142ad86c50d86131c266806d0916363423e86b111822da45c28091983a14e2036c09108fe01b46bc8571207235f2048c6c50d86131c2668517091a40e46be80911e4a362c3e48805229502462ba86b90121145e4608b690a7215d4208406d8d8611e423f8d79207235f403683df1e4e1f2417088050d52452c2ba8d8a890f16bc965400380ea022c00185170aca46e431586ab0ace41b43a7880120ee119c6bc84871b1a40e484b8d7c890f159424345678ab61b0c04591b90a2e159400180750d8a131c26681c51b0e37d42b3848d1b3a01ac23f846722aa23043e38dc10a72432c2be911305d638522b3c55b011646e40e280750ace000c6c38181082e356c031913f0e4a41dc39590bb1c29)))) (q (q (ReplayFast.packedGroup 6 0xa3e01081a10afe23f443a84471cc1009e796828f1ee1008601081b510a2218c01385310a56148c29a81af276226f44d9832912e6039484293e31d7d008643180270fc206842bf80d7013e14ac291802100320ef41c990a904a2402406d887f035e26f44d98501253e421421f875f0d0610cc09684c909fa463c48c89ca90ff035c1288393036a009c3f081a10afe06bc1948501087e110c1fd879890a306d406b8371288e06bc01385310a56148c29a885090c7009c298852b0a4614d40da86f7035e20dc428c32912e64ec49c589b2804f035c1b8809f0a46006401382f50bce1bc44318983036a2142431c371036a4ac442748518b6207ac851484fa3160ec241bc0d7102b0dc4a2347e1834213742bf47b5a726086c1148f3a844b3c4472b82251e85035e0d0857f09ba06d442b81a10afe13bc06b843f0a0e1fc43a9926111ad1e2611582271c8902de40a80b704324ef23bec6f70b5e1afa395c5230a6a213a36fc38d16c117be1c793fe8a0326cc27884c1a0ce40ea1fdc3bb0b66529a06bc7b50776104426083fb0aba035c35e850081af0fec260855d0776104c8888f0f0a62148c2f786ed01ad162e1338f6281af00640138fa501ae1cac75245018a62148c2f7877d1f49130626086f107f63d9a260c019004e035c1fd84c12596444478785310a4617cc7b1872b1d1d13061dd841287f713041b981a10afe027c298852b0a460ef429a8433086e14041fd85172762142e3789446898306842bf809f077a4fd41fd8517090e13044de442986a610a2238c47112621a344e24297939e3c3a05bcf23043a3d0a04fc09f034215fa04fc7b5016e0fc404f40b790ae13bc05b809f0bee0ef430688ed071a1b9441b883910761e243b2871f25922224280843501b6142c14b894a8a1717dc277809f0c1a23b41c686e510721d941e289a125920dcc37887e1111102de2c5809f09ba10fc2fb80b70a15162e2c5809f0c5a137421f85f70dbe416c1c489288fc30e541d846df86de45f22c5c5f7087e218c2c584dd087e17dc4cd885109de416c283838f0fde21fc7e187e10dbe255c33e84ff16d9162e21f85f710a2241c2c58863835e218a483c65f09ba396c3f8875320b60cb41c48191120e05044a893751255241e4859375120d2fee27786de90a310fc2fb8850971f0e2482d4b89839e3a021f5ce6b07d639c24f2d41b24790fae1f58e7693bf0f144ef477d8efa26824b5c0bd0251250e1af883f86fe0e9a238c685126110a6001827e813f17dc09381a10afe027c21f883f085227943608471089e250c428c4dd016d11c60d0857f0376061c7f484d7016e252a236c47108d920fe04f85f7035e06842bf843f10c5027e04f812712d615761dd855c813f17dc298852b0c2620fc04f8889034215fc2778127077e48f41c788390eca1e940ce8153090a2e244288798971306841dd841310db029c0dd4851834215fc32f84dd0a19027e0da81a10afe20fc093809f10a2220c1c784dd20b5027e1dd8413082216d404f483f877a14040808434813f06842bf802100320efc0568181090a38241e28b8f171220fc26e886d071e197c04f4b8f834215fc4ef889b0cbe13741c7809e971306842bf844710c52de67f8819e90c7137482d838f1111027e04f905a8abb157420947958f2a218a2aec52b0a460eec2ae841096db0efc2454b6786260d6c7e492a894ff13741af904492e70f14481485190a2218c221897290a3111c2208850948f37ec72c49e5878a26824ecc379204d274e18d83a8937b0f144f249bba7e60c1a4d9c3c5114d26b61c5937893574d5c1d849a9873247e24cbc3bf116d264e1bc91f493170674880881a9307148c29a86730cee259e27489418de2179c92249258bce182a473c703010922fe1b0921a916f13fca4e484f8ce620361dd83bf0fdb13a423b47e785720e4418347e38b5e19023eec15327911f4e18f83a88a1b134c1dd8507087e104c26983bb087e143404f47c59f8613bc3e247d182a63eb23e2d2270cfa18aa285c60d20b60e3447343f18776115c1f841a18f6a06843e285af0a4614d428584e709ca19c2285c1a10f6a11540d087c509f6142c31485148f9308e40f541a18f6a112c27d81a10a2a139c1de843501b6142c298852b0c2604040dc83c5114e259c27b835f1f9906863da844b0776104c3e2852b0a460684375855c83431ed4225850b09f60ef421a852b0a62184c15081010bee036c1dd84130f8a148c2ae86bb030218ac18683c5114e272c0d089408f8b0eec3da87bb889610423dac12712d51e661e2897c8f2b226c07288fc8efb265c2eb88d6850f0ac4143473789f2123237ecf591e1a099c746458b878a259a194c3c510d90b761c9908083a70e4c804412785ba0fbc0e981270b1506fe406873701d5049e16e83f303a60eec7a881bf0c6a0f9409390d885bb074c1dd8f4c83a70fa41fc8f55037e0ff41f483e50a563d5c31a91ac837f06fc1f2802100321df42c786fd0f32085c0df83bb05ba1ed47c783fd0302060c7ce8efd1daa08e411b846b1b863ae43ca82cf03a60b9c25483288f6b085c1dd83e907e63e4c0c08183046e3be476990cd1d711e661dd8f1c8dfb1274250847905ba1bf44e9865f078a27623cac3bb135602344dd477d87763c623bbc4e70e9f13e428a472b84ce235a093c127037d) (q (ReplayFast.packedGroup 6 0x131c25f84cd0122089c6d791871b2102460488df883ab45e4185820c806b00d4887403f80860d24033812d0006134426384bf099a134c01f8daf0aca0c3c16384cd09a2000c26384bf1b5e075436186c10ab219e4234917f09590c3e033803f099a134400184c7097e36bc0ea804306920d041a7830f0cfa122c2188c5e861f0064033803f099a134400184c7097e36bc0ea812d09a60d240e386c50d8636cc2be85390a760f6a0eac00308f211f423f8db3127a364201fc019025a019c26980430692071c00186c50d860d04263834f099a15042ac90dd0a720b7c2af857d0b22122c401904b061e2d2462f81d5040600fc621868d1b190c3e00c812d0a82019c26983490d861b140e380430ab214e486e857d061e119c23e83da88cf37e41678d88861f143470140438692019c0968df107c6150426980431bea382c1138565217a200c4008805209641dc187906f08ce1cbc6c38d9d02fe356a021c0431ba1134e36184c7099a1aac3fb90ea8087150436184c7099a1acc11384d30ac62b5402185608ac715046ae90bd1006010e81280428ac3200c2b18e270d6e1fda269c2270e2e060c6c043e3800636aa1a4c12d00ce43b4203834907e6100c26983e31c46439a269c3f300321b1436190e71c4a156484843e38d660fcc001856121ce36c486e82271b120f8c827906e86930fcc6ae4067825a16046f8800306a60d541a0834f0d520d24120856709a61e642038d5107fa356c2ac90dd00ce445416f8d4f1ac6353414282cf04ce2c8a3ccc4071ab11e562eb8de48ef340048434567825a1604001834904821aa45b2455d8ace15746d645678006089c1108da6869343ec1a4834f1be204b40c083070006160411e86a90ace439c3bc4567898e133435b85668ef30d241a7830716a6131c266848f22362da2395c6c3097e1b0426686730bea156423b457f8d6e17d485b84768abb089c10e8dbc825b37842ae812c831f0064a5b89d4825b37c400c80030d8a1b0c2a686bd031e14e42bb812d047616fa096c59b0259063e296818e8abb37846f880030d860d04360834f03060b7c29ac6bd28bd148e2a585228a63000c6d58d6d04ce3792295caf91586435457745238c5e17b2286c0031b660b3c6c6450980c60fd48ae4501a0fa0e8a269c4070f8104b62df86290c6a04b2243c6c327c911c628e869e88db0e041af84dd1f6d0fee223906487e30064141827f016641021e2c019072e094415c8fe5265e062c19f944b005a52643bc43bf86960cf416f43bd8d7216fa1ddc0190aae00f20d0c0190ed600ea093ccc918ce035e68a8bf91a3d027e227841a803306842bf846d0a0213bc06b8019013e049c4bb8883094a0efc4b78751077652ec39543bb8032053c093880d0f31027e04f801901ae06842bf849d093e25da04fc1a10afe006406b89710952271200cc0d70a020e0c236809f0a6214ac29183bd0a6a006422693f5086e10cc09680db09920eec1e293b107e24a7c8428fc708e21a0c3d3879511ba0e9c7f2835b12390fc61dd80d7034215fc236849f11410f161f880188777027c00c844d086e036c1de93f507f6035c280846d11262714460832501c5006623681a10776006422781ba8777157406bc1a10afe13bc1dd850d0fde035c26e8507087e104c243850881af14343f78127034215fc27784dd078a141c4be865f01ae134a286c1270a0206842bf8fc71f8605dc33e87c51f5a054c248850d090225c2286c1a10afe14041e284dd1f8605dc33e8fc70f8a3eb40a9849108da13bc00c87e10cbe14343f887531f5e04dc43681848fc312044e547c58fc214040d087c50afd1f860d0857f08da0f14453865f111e1364277850d0fe21d4c40d866110f11e560ef850088db0f144d0846d030e1b0427489cc88db14040d8857f09ba265c277838308da14343fc871f17d1145e1c18be88a0300644a543bf9f8e3f0c7d687dd244d035e04f83bd004310fc9fa4019836a215c0d7802101ae06842bf8019077e0e4c12888370dda13744ef84470a010efe0d0857f003213bc010851711fa111c26e83c51206141c32f87ef0fe223bc7e187530cc2206c1df4517834215fc0108517004206842bf87e111360e2c2778795033e3f1c3f78d7e8fc306842bf862b888e13740154019834215fc00c802101ae276c450844709ba25b41c7905112010efe471802789de468200cc6ab01ae027c00c867d004e0efc0b0862b08e10efe29580210a461aac2dc901c804f00640d0857f013e14c42958523077a14d40d793b109ba009c341921311e5009e0d0857f004214ac29885350a464ec40138795051f111c015c38d20a1009e3588eb080331aac0d78019051e06842bf84dd034215fc277852b0a6214d429193b10042027c1de8437087a10fc27e85070d3e1fbc7e18ebb23421e5200cc0270d56008406b83710342027c1c990a904a20efc0b089350fc21bec36080191bd60d5a00cc02b003214d4162909f1fd51f86355852b0a6a1a821dfc09f01ae42a406d81af0d5600843f090390a5614d41df84850d3d1f8629585230d5616e43f08851210a226a428c5851ed51f868428870804f06bc013852b0a6214d4291809f01ae074c9d886ab077a484c34f43299d7a4d8c7b9402781ae027c298852b0a4614d40d781d327620ca40138eba865306bc04f80d703a6) (ReplayFast.packedGroup 6 0x378201dc1c9039600ec1b9891c807700ec46a43af8dca1864283421b838e071446b403b84360ebc0e4801f03960d5c437803a875f0ebc10d892910de22a2456c93f0bae24da454ce97038a099c78b486f802e009409080ce843724a44ab896f06de086c420c5250a6e19ca10dd4b7038e071410d91dd1151086e1b78499296e005c012884110de086c0da80ce90df071c0e282671295086e0e381c51d0a38cc10d8e809083071c0e488c9118606d427185d71082498446287511f8e06bc43784f1040244dc456496f8392072c48e49578392072c1d7891d86ae06d448e40f581ea0a8a4a8c6bb0611253e18a8f1a9297390449ecf09043e3c0a498cf091c9e086c791492b836a2122494c0011fee533c1d78f6e923b005c00f8025019e00ea487c1c903960dc435790d306ad242e1ea8476920f0dc4481c017039207140128e34920313e4a1948fd8a5a14940e381c5016e3c2479185bb0436029c72748f3814a52da440c4fb110123be18983a8893306e424c899f121e236c4a388e3870223761b392fa91b706c4442488b89f63662440c6f51b3121ce2728514893306c424c88848df316c46e74499921e06c424c86f90702197c1ad8c7312fd1be60dc89468933243c0e381c50df2197c44581b910fa0c4c18f887b10de158c4488499110202ac9e046f9837221cc487865f128e0c4c1c086f9038e072c493830702a63a52463c315063e2482439c6eb09ce44bc0db86eb0672139c81385330a4a005c0e481c5004a03442288b3e8fc3534449046f98ebe3f1c3a987a72642206c4a7456382e644a22b0c52d038e14dc34f830c899319f40e381cb1bae21cc0b990b5267e232a262c339060d078e06288a88293031446d412586264dc200cc0a103b208ea002c005067e05241c9932f04a20dbc1a6944b0ac60ec409282df03ae47242b08eb5038a0f144f38deb0eda500400c41b38992133c245401993ce1324267818700322a3c346848b153100662fb84c9099e176c14c8153092a06cc6d1801916b906ce5c380198cb21cba002c149072609441b78ff71fc606cc00c81e303660e4c0a4825106de4b3499783b10aa610ac08c84c50ac645bc002839306de0ec40d986d104a205247f181e30a061314997856322de1bec2a9839306de0ec436890950d7a17ac8d48527296513162a986d10b8e189c2f5442b855200f415141e387260dbc1d881e30da20e4c0d981491fca3f8c1288fc11ba6013c0da84c483c706cc1c981491fc60dbc7fb8251085600667e081e3009e0062262d09f102e5052215c1b30aa6174c21580bd072617ac0918119098a06e402d44c5837236ec540442b836602f41c9825106de4b340a48ff707621bc437c91a30a72016c854811908562a042e98dba836705247f283931fc609441b78feb04fa07840d987e101f650521a7c11305ab131428341b386de094413e8393029246642ab92cd1fee1cbc854807903a50496128814906de0e4c09292ff067e0d5a092c39304a206cc7e0836f02920b541ab818b25622b5c0929172836705242e980011fca0e4c12881b30a3a2b5c151834f042606d440b46cd8e4e1b34298c7111cc90d3e0d9854b030646a2112c225069e089ca13434f9c8208ac78441b3872605242e980011fc60dbc7fb804d003105261b786c10d861b1429884290aa6052433890950bd505261b7834f00060b7c1c983530a6209f4a2584290aa604dc1d8803f0d8a1b0c360866708ea05242b188c708621bec0d9851311ba4ca48f588a291bb0c3c2b984108a6306e40da80d5069e0dbc00182df0d8a1b041c983b111c61bec65594350cca14c446e88ed80061b14361823d1b9e07fc18748dd826e1b0446e81831d55238e1c9836f07621bdc1b7834f00060b7c09b803f0d861b040c1814f0ce215342a992ed1d5614c446ed3291665235e11e80b71151231e0018353085209f43138562918308cc9c848a787024c2c10048a19d8611fc765489b87020d7c7df4895a73e10dc449c153111f17dc2ed48898a9a40b2441cfd5241521fe278820084df031413791e090f30d8497343bb84a240bc1518ff5077609f20dfc1bf0c0521d61af9333075121c67e38fac90db139c13cc44b225d09d613a827906ad0b9e17582e71e590ba677782e91db5218e05180990059215e40f90c290a34b4c930483786f2194432e90270bc20c3a1a4c579204e171c1a4480d8abe171c32b85f290070d84a6447ff9d5e1ffc6df42bd869e1b041a0800305be19e200cc0190579200600c92c48fef006444a47e180324d7a3e4c01929511f1600c94a08f830064a1b479980324d1a3b5c01925bd1d3600c94188e5f0064a11471780324f3236ec01923691aa600c92f28d27006489e460780324bda2c8c01922ed163e00c92ee8acf00648e645638032231a2b0c0190ed500f600c803c8abf00646b74541803248a229cc0190c0d143600c869289a7006488444c7803240c2256c01924d9119e00c921e8867006484e4431803242421edc01920d10d2600c86dc861f006429c402d803200b2096c36f135500d602f812b0e9a00d2048c6fb0109019e02487c88087012c7ec403f825a019c269803f00860d24033812d0032085c0e3858100061b1426886c30682131c360834f0ab24374848853905be157c33c8469012201ec2198eab0096163a048c00309a2))) (q (ReplayFast.packedGroup 6 0x2dcc8e18fc71f86240e7d688ff890205da47dc8eb16aa23de34c8d7491d7197c5bd835f25f24a2c189866716951ef6385940a8b17162c747406980d21ef23a6c3970e990e161c2931c857b1b0c15e4275800609d23a7c187274504d62be81348e230fd43884429872e50921a9c4e50e9d0d061c88fa0865f15341974335868a0d4a033c55100cd099e1a0842881bf099c06f433186620cd23dec2210f791d36a17874c91b70e1485247f7829653922c7c6dd0fed0d4e1a9858e91af110c2238b6a91ab117424248cb9ffe1e9a464c6c11a79230e08c827c8bdf17bc94548ada2424fd2442c35f070213c453f83a702123f2a3f0c4dd05ad187e1af814103f10a161bc892483c7078c08286c10fc20de41428ff7121e4a52142c105050a5134464428586f61f841bc81c9038a22141cd83991186232c45688d5050a174c4ca88eb09de187a465c7e106f204140e481c511952356082944c91871f841bc81050392071446188cb8bce513414248c383c624cc02d89170562256c1ad88f706260e843d390430d0a274446180848fc3041400b8025019e1f82463c05d00b522be277873e913313840a0832110e922466c78db5059e3812442c1e3208d21ee4638909063224123f0c01f1172535c188c1c7038a3a0474282191d110be6273888a83c70c44906810505f2513400f879503c63a5a188c10506220de44814311820a0be4a2688cb0a5a14940e381c5003e3a5c2dc80b703c50be60d885130de61bbc465810505f2258c43e838f115e0c4484390851072036c3b28e9502a621ec44a87e090f7071c0e590b48623071c0e5867d0d0a1a0c490831112a90be637781b1070621ec44c835f09ee229c17c88fa90f721ec46d93d711d521ee0d8838305f3232c1af83a70f4e3f0c442867d13323f0c0e381c92416235443d82f9072e249a43dc1c70396224443d831182e60e5c18848d58d0a221684388849197198424c48c9839207141b9827d0075230e375898e915f23944268961275621f2456c447132922a61af93cf03f1228e0e581c506ea0b7a441c35f10ef0e0497d486f86be0df4a2d4851a486145234fc85110820bb64cf81c70d3e214446b833929f606c4176931690a306c40e3869f0932158c33382ed036e21441ba9353136e238443484e11f712146176835f0396071416f88a9026e228c4db893f09c221d4a1081908dab0dd4454469f8d3e4d4c24c866706be071c0e589c7136e13cc1c184e10362228c36a885110de0ce41ba830711c2054c0ce875f0ea649840db886890df12641af81cb038a0b7c09b819110ab4d543a84851938e4f6c49f46d589e6071c0e581c50cfa1a3449f830d0612054c19c819d05be1d7c09b92e28d3f14b429b869f0daa0e0c42889c109e627840e381cb061a0c240a98399113a4c540ce4851870614dc296869f038e072c4288321061a0c240a983390732235c43b891324163f1474a4851870620f444189c6907b0e0ca2e46d5870620f41d487a71f861b549058986907b20f44f089c112761a34782483d863624fc49686831e091b564e08ff3127517be3d38fc71f8613222ebc3611fda1b2a2b7c8ad119915866eb884a896b0d7c25a44c9a53e50e491e44b589e213741d282050f4e1ebc05e8fc70f4a067c28380db087e04a2176c38106fa21ea07ac1c703920e6c07a42e989de1b92130c4db0ee105263d4875323c1007e0e3801f0396071401294b705d2060c47981810ade05246eb89bb061a40842b083390cfa040c16f826109920d74176889d11fe246c12485ef01ca3ab41648eb085db0deca0587a71f86421c43b86e3064212cc428426190ca211441e884906ba421c7de84b48293215446a818104c224ec0e3886f029240fa130c35d0302060c0e381c510de175c1be831b1dc238f47848f231d120bb43d382610f35175e0e581c5018a3a24190890527ce3a5c16f86d5127d15bea5b818105d200ec2b789210a5a071c29b86a105cd15be479884d296e06040e381cb1bae0c34810887d0cfa4cfc47242f1a8920ea2174cdcf0d7a373ca5b82170306060410dc1c70d723d2c7788f2f1eea3b3c240856e807700ec10d82e90672072c0e282df02fa19842eb81c705ce1ae46e780b726562322174c5d7043600ec1c883390a5a14dc0e581c50d424f0c0e382e7915e0b9c1748ee085cf0bc41738f22915f3d241738eee908f040c21b45d7843600ec1c88339039607142eb88af05be060ca5b45d7838e07142eb87c3816e1af43cac1c7038a3c5c7988f4a8baf175c1c8893b0a6e14b435081c51e2a17b63588f088baf0e4449d85d704320eb47a545d78a6e0e4429686a1038e3cb43588f22872b0dac2eb84410f85086e2f6803b0726005c012821b119606d442380cf2859086e3ca85ed00760e4c1ca81c7043648f419481b512b10ca62fb832884371e5441c8765259224ac41c8765259200ec1c8821b036a212a10dc8390eca4b24419803b06f60ac493c821a8f2b00ec1ca88848bdb0eb401d455d8ea2206a10dc1b5108900ee46185250a6e00ec3608673118600ec1a086c10a6614941d886f70bda24a42ae8dcf04361e5446449298d82247629b8534918700ec1a088c322d200ec1a086c111af072c0e282df118b053ca3d48c380760d04360855d1b9e2324454c1cb038a4cb23cac795118915760e381c50aba) (q (ReplayFast.packedGroup 6 0x22522c6c36f2125151e2a383ff0b191abe0ed85a704891aa615c9401038a1e5a280c38304920d7428046a79f0a39dc10f8f3a8d3f094419d82bf04fe3fd4027801e88030e5c0fd82a5069643121fbc3f71f260fb47ce43f788020fdc7c74693a9223482325c251038e4d84a28460783ae4eba2e4c59f03ae3f042a682550caa00922c7c4db23e2408a199c38306c2136c1d286b123da05da132c33304ca3eda2b7c5e70c79159e72f821f1e5d1586240847d1de515061a18ff8875f1ebc3d287a71f860e0c27784db075e255229cc43f053914de223873e8a6b171c9e545338aea1aec2db43598aa617240124017802e0d621ddc017077514b600b88628693005c1a44525802e20da1e2c01707890fc600b83f08a47005c2c7450d802e192a263c0170f9112b600b87c48933005c3e04467802e1e621edc0170ed50c4600b872e861f005c38b42ed802e1b7211ec0170d5107e600b869283c7005c30341cb802e159a0e4c0170a81071e00b8538838b005c28640f5802e131a067c017095900ee00b8466805b005c1ed4025802e0c3a00fc02d002f08f400f81c70396071405b803b01ea0ce40678325004a0ddc00b8dd706121aec4f088831139005e0e2801f038e02dc29980f5019e00941bb823d06ea148c00b81c9014e390c01d8319064a24ec2d7856e839308f40e3801f038a02dc10b852d0a4a1af42de40cf802e03d419c823d038e007c0e280b7042e14b429281c9039623b447e8f23014e18d431485bd1e820a9435d8309019e0fbc79f40cf803e23a40f88922802f08f40e3801f038a02dc29b81f903c6005c29a402581ea0ce401d839f038e007c0e280b7047a072c192831f10f6254448d401783f2078c07a803b073e007c0e38017039600941ba82ed019e0c440dd80c51bae2384466831910dd07e601d839f038e072c0fc886909320bb498b81bb06fa158224cc49903f303d411e803b003e005c0e280250db20ddc1bc8849019e211418f942881eb08f40e3801f038a02dc35e803b01ea078c34f80f503c608f401d839f0dfd03d60e281c9038e007c05b823d0a5a085c29285b90c5e09fc07a86a7007621944248845064a4e6207ac6a7047a00ec1cf81c7003e071405b82170a5a149429b81cb05be04dc0a786bd0ce216e41af81e30dde03d40fc88608d4f08f401d839f038e007c0e280b7042e14b429285370396041435380f506be1abc16f8137029e1af433885bd0dde029c476832503f22742357c03b038e007c0e280b7042e14b429286af0b7a029c4b888ec8d5f07140e387c3003d1a9e11e81c7003e071405b82170a5a14948e3403b807606d44a3403b802e009401d884d01a225f201dc03b120e00ec0f189650daa078c24cc23d038e007c0e2891d016d00ee00f8017004a00ec46880cf109a0314188423d8f2a007a10dc47d1ebd007e11e88b9003e071c0e2823b11e6060c451821b03c62484424421b838e071445c823b0306060411e86af043622e400f81c7038a08ec0c188a3108108f6357893f093222e400f81c5047a0de435387050c5e0a04479944c8d5f373c45c46a7927e22e400f823d06f2126437c423d927e126445c801f0392072c35785d3000208f47fb88c90d4e1be637c8700847b22e400f86af06f6174c49f8499117214b429281c7038a08f411d88f30c5e06049c186bb061a0b9c499884b03c6231249fc8b9003e06d44834921838a3d2c8d88ece91cb0d6c14e48c59242255449f4499838a072445c801f09320de413e81b72899126624c88b9003e1be447288c51145239645c84990df2210224cc8b90a5a14940e381c5270622e400f81c7038a126491888a290fb0e347e840f5870621341c7838d10fa03d4472497f817a3eda4bec1c9038a449c01d497786ee19da4b9c4e310f125c618f8325123525be0958039124d258e35d885692c3086479d421d9f0a3ccc10e8f1a8f6b1ed49c98f0704463c824adc4f10e7d2566223903292af47b45e5495589b621e24a5d0231f7a274a496cfc71f863a5490c9086834f13e40d348ed838e0714498425983b6182a0cdc19b0c1a10ac27e88ed01ee0962476c45d054e22d48ff442b88ba13f40d542599256066c9ae860d09fa096434c842b03760a4e37b8de684b30a4c495819b26ba18346ba88ed25ae09643e0492b89ca2202215c45d03564b52149d35d0c1a071ca1782a7072603dc33384990375066e30685b126ba066c867863908a2114c149419b8b6224a43068691033610dc228869526ba183435b85530c7e0cd4215845311db0e4c0dd419b8b62373c49486990d2a1a4433e935d0c1a117427e80db01ee24ac63886630c7e174c256854111da10fc2268451084e000426a819b23fe135c0a981811e6a24b48428aa7126f4f9c57c492d9482297c29e89f092571bd437b80f726c924a622e90c2860318fc2e3864085f70c0417d8356924f01940579122924b1b443fd4917857e491a489c2c10615163601b858c921f09dc139830287770624233833e82c70e0c277816280db01b47874267872e1b0c81782510546157c1334359872e094415182070d820de41dd846703120d621ddc3790d820e5c128833f20c60eea484c7a7281d23ee0a0887491d723ac5aa88fb1f8e3f0c7d681770cfa35d42408b7291f70e0447d8b7b0cda2d2c482c35b238523ee1c0836111f6) (ReplayFast.packedGroup 6 0x319468c88651a150bd617c88e90a72041c2f383730cc2197432883b1068a51442d882ed05e914e617c810714d21bcc40a85030a711bce0d7810685f323a408386f314d225440d78d150dda1bc437988ed09ba13bc17c85070fde3ffc57e48ed89ba13bc17c85070fde3f0c57e88ed210d254608388e90de21bcc53481af0a71253e095815f027a24ba29cc53905f2137468b802b184524ee0eb88d18da20a0245cc573048522162fb832a8b23111c2218d008a7334ec61a93d716210be646888851a75041e4748539020e08c637782f883a308242c841079a2e14e449d8cc714d2253c68c835f07060e9c3d6877b0f521d4c3d38fc31f8e26140d88afd253e3a54843923d01b6038406e81530cfa23b433f86810bee17e48ce8bdd1ff631945b981ef06421614118822f020e07440c688b90a35253e4748cc70cc20d7c6328383074e1ea43a9881b0cbe342a49dcd1714d214e40d8893a8a7314e468a464b8dd20de42f3865d0ca2192a4a3c41f005914e66638a69070614e426e8fb917a114e64a38cc711d229a426e85391a32179c1c184ef05ae10fc2218cf106be0e9c3d384a51f86342c37285f70cae19a429185990c7514e62f386e90cba0d7c32882ed0a46165c29c863692931944176474f85721d3c2ef816b073247ec6eb49479a2a29a44a38cdd110a1f824a3ca69198e24fe22387e092772bf49eb8c229267057c497d0cb001d249e2f485e10049248e27788449243111c26e8720923f51244e9491d9ffe1d4248dc89b210d21362d886bf109a209c67193ae82930e0c0a4940a922b0d940c948e99a3623a40dc9353198d244652e841a91d3345444e88e9198e244453493e717a124460d7829915f91f3e3bf87ce915b0a0c45692c89213110c39f46a986ea061c15c816b0732177c9a784c70d51241e10088fda2024782479c22b1c9923a64748cc691db34643428c9891d306bc5348d1518462bf4470d31510fd1c86278872110fd23462238d14919b1bd49e8412d83ae04b2462c6c320c5001e00389268fff001c3ff48b9800e48ea386c0070e19003e003800e8e2b001c38a4707800e1c1a3e7c0070f9d146e003851a8e27001c3894709800e1c22456d2dd0ebd229631f859725ad228e1b8828c89bf137c93a489f9f6636fa44ec4db29cd22162238d1688db22142364887888e25b23b1c38f2592039412490850cfa1d8a440cf17230a397a435c1cf129d1a7e0e4869e909b16c430386be90930dd40eb82b9265921161c18fbf234121061bf90648f83071c15447a38f52200a064c0e70ea603223d0c82329290326003836d09c63abc0c9812b007203223a5c79b055e4742177c38f1f8e3f0c177879a8e9341cc19647359072036c3b2929e8e5f0ae486246f986c2478c7de8f3687734a7c1dc9466896f0dcc28543af875e503a1dcc00712de3eba1dbc00700ca3ff4994882b025604f438e815f1b7e437c3a4432d8ebe20cc8438e950cfa054c404428d8dee45f20d3c0bd0409003622e88b68017075c9174007834e1374006800b000e0ee41db84ef0f3e12dc419875f0fe2141c440832d10821e843e0923d0e5e0e3c94f8e95210e054c33e88451386408c497815f072219b4185874b122a0abc39a83650f461be414680ea908b0ee41db81a70f3e20cc3e090870cfa1d7c74a8153247a13bc26e87f10a0e4a7c06d85f710c11f063e088808f4322043e0832d034e13bc26e83b9076e1e7c3f88507087e1e84415875f106648f494f8e95210e17dc06d81530cfa21347ed884890830cb444081a709de13741dc83b70f3e1fc4283843f0ebe20cc42081af108a1f1691e929f1d2a421c2fb8886865b227c1db83b9034e137427787a11056227494e87c50f3e1fc4283843f106621ac4dc832d092e212c4e4489d8f8a22040d384ef09ba0ee41db879f0fe2141c3d0882b10663f6c44f886b13720cb425186e30dca25ec33e86190efa227244fc7c5096e1d6c33089111036260244ec3b70772069c26e84ef0f4220ac7ed89dc8f8b069c277889d0cbe1f14435c89f114a0e3c435489f835e2202435c1a709ba220427783b9076e1e7c3f885070df221aa44ec65f06ca0db4333891e911b0e24425488781b6054c33e884c910325240d383b9076e1e7c43dc7a90a2d12de0d384dd07720edc27784b690d706d4435486f8d2a1a44012486988ba4cf2432c2b1062e257a0d3c1a71321121e2408f8c88df1174242817102e613f4245817f01ea104c20c818b0842121c23748639196502a430c43f109b09c48d3484b8dca1b8c2fb867d11592116422888c9093272424f89e2908b129444f48419082270c25289a69083127c24b89b08e5f0ee41db91e9071e1cba41bc67d1ae91f2638080848f8b0ee41db84e30f421f0e4158fda834f06e40d389488f8306bc443479989f24382397c7950e5d1e5e2738880834f06c444381a706be13dc1c083b9076e0e9c3e687a6834f0d7c1c084b309c226041d387a71f8e3f0c0ce8153034e1e5624090868ed712149f8939f08c2118c314932705da0f3c0f1476789761212397c3b9076e12dc3b3819c8e2f225406d819f210a1d9433e88391fc2112c45641a79312069c91347059e0a120474a8fc712111ac67e387650f4e20e494586b1244d1be61dc83b7096e1d9c3ad819f0212064a36ec1370db3029c0c246d581b6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9f2088d1dd02223caa5c1d07117052fa6266864f06ad134626893f497bb136c6154b8788c2193c9a7802496d7111c61342fb82ea10cc17d49559402355245bc6bb0aee501424847e189de141c3f78fc710fe00ac585474f888e2dda0d1c5a71a5d056e2d8863907b61afa017c5030376003428181bb02b600bc0d187e10e9d1fde67484a519a9056e28181bb034625543f0802f02b633020d1cb6b0346255456a802e83471f84527802f0cc2140c0dd802f0fc20b6426e8b87116e1fdc02b81a306552e9e29694ac8fef1f844f0802f05b205b445b87f7047a078c1bd8b6d06552e1e4e58cb692ab25545b5c50326c9272e2518cc492ab2dac0178503139619b437f86650caa25524e5cb6b0a0600bc4e587e103761d3e3a78cc096e71044025841896d72dac28187010cc200ba5b6c5f720b52d4e31f863d0b2e072256ac6650caa2b5458bc6950a452b5635f86650b2e148a530c37d06fe28824eaca4303e252aa4e5c65506ea13f44c389a70c1206ac0b68171217e0cac3198c8e9367106420b8633236e0a0402890a293270dd49574989902e0a0a0d1c0f90a5a068a4aac42b0a451f8628b87a71f861f841c1843f09de212a3a7c44d26ba05b48d588b7273e4fc424893ef08c206a4a7d881082b70dd40b688b702b6133415c8df70e9e4df44d941a38346131c0c248b188ba49ea449ccb91036313229cc5510b6d00be28181bb001a00ba282cf671d7a042c72f443998d612a462e402f8a0600bc0dd43cb89fa271456a889313110576027909e805f057401783cb087252340b688b70a7212ec4c9443982ba00bc21c8993097622da21cc02f12aa05b429c415d8a0606ec26e83cb005e4e940ae843910661ea43f884ef138e141c4e5843f145a29541bf884a82bb0f2c0ae8a61198905760178955089a22c41e5815d0a0a29841c189d494c3129469390d518d5275668989cda78a212a0aec3e5032e11e47cd816d116e3c0424893f108c20574170881092ab0f2c66083cb09ba53d416b48b18a061bfc1e5c3cb085600bc22e808321821a4433185228797140c1e581ba8f6b13f44c9865d097619440d5852287972d4c01783cb0927179c32e86510a460bb42cb8638879700bc3da8493198a05b41e584a3196d1ed6017816d07962752249c02f16a605b41e5816d134e13bc26e93a509261ed428387ef1f8605dc33e90c10d7e11842d1852287971134242939f2772118c05181e28337066c27e844d0b5e254497a841107960bb23e5cfbf244d1ed628186931f0251c2249c4ef09ba140c3d787a50a0e4be4349402f805e140c00681ba88731d4c41289cd270a29ec40d8a3e87674354543432f934e121425d852480ab296c51a90d514c900d65238035094629dc0158a28806b28940158a60805f140c21c8b73006a06ec0b984910d3a12142318461224a0b841f28479032e4d741cc8df7047a03e4051832f27e201544588e3b005e2e9c2dc85510a9614ec140910b0766057477843b39daa3bf41d98f8e80ab028c0c28055082e16b433b415d82ba01ac249432f81460e6458b90f9082500d65b984390a0600d45b681bb02b71214230849107ca065c9fb88110d420cac2ba89b301f2028c01740358a0606ec9ae8b7316da10e428189a7090a12ec292803509fa4bd45c34035832e121424883e5065636544d980f901460cbc017ce3b005e13f423c8955236e01543da8bdd006a0f743e387cb21961cb40ad808f025638e201aced51e3e00d47384bdd9dfa3b7c8418e3e970f42cc33c4b738a061c0c5a9cb5316db140c98144398a06291c22c8f6708722dae281870296d3140c5b0c45916ab291c7b3428786260a1a21cc503037605b4892850303764d7452384dd16aa19f421c4b5582da12425a9c6b7092110e627785070fde3f0c371922708712d264f589f521aa27ea59fc35b10812cb62098b238a9e0f62577c25505052b5e1c081f695ab2544a464a998c6a3caa547c4f11af525569f8848d08b2118c4aa4951889a254252fcc11094a302a520c4471a4528ce2d980ab0831278e0eb8fc093c3111c66549df858a14a410949dd9496276e2528a448f630e0c3f787b10ff1275653389d1894629624e7c6d5210927365288a57225a28ca4e5c4a5066629424e4c4bb2335271e53d84a5150d17462e88024938b27d425289f8938714742ba89c187b2105a4dec4db09b229ea4ddc10f231a105a479c8f30d4d200615c869d100126e62308810936f0e0c21cc38d087126ce0f189b188c612124d5c59d0b5200924d3c695092126862f283db091e118433c43f788c2123a1f5c3f707d5267e2218cb693370cac2424999907223b24cbc173233926560eb809724b525960b889649323111c634498f8bce3fd239ac8950e6a212a4c4c4fd032e1244242867d0996421445e80db0fde4e7c21f9488930f19942914983999e33148968c4e9303094413e497d95ca1294574497b89b22bea4b8c31d165925be4f589ed0b1e27e24b2c167003d2556296841692a342fc0b893f091db1134425476b894a336229cc44d0ed50bd617c88e9020e0dcc8be94470a720bd44748107128213a447682f911d21bcc4a8853905ea1a8c08385e706e61b4c1d883450506205ca62820d004605ec1738c9892a30bd447481070a72250427482f90bce0dcc8be8935068a09fc0eb88ed9932) (ReplayFast.packedGroup 6 0x8ec2a891508ba310cc1f8455b89fa10d4210879287b715e430942a188c610cc5f4411189d60344824913a80a700bc1b88053288e04420aed01b02ba09fa088c05302221ed4150434f81562bca16ac65d0a4a12f432886db0ba10a86029802f06e20ec41a281110a0613f415082d50d4e167497a866105bf249ca2842d58542014c28185b516c10a8601781110cbe014c32e837107620d1489985030d7e209c34a8661124e51442e58b608223014c017837122fa0a8416a85b1273a165c2d185af07620d140d784fd15aa148c3488461091e51440c0863112c235547b3811129550b56029802f05421afc41383db0d2a378c2ad852284db09b414142a180a600bc1b883b1068a06bc27e898105421174215866723fe430c10a81810cc612645798961186a14d49008de2854313f44c08053005e0dc41d88345035e45f4303939d16aa10fc16a8409081e0d3c901827d05be087c150434f86e20ec41a28c35017a0d3a10fc8ab08d646e471b8ec9043e3b1a1a7c4dd09de0b7c150850711561fc423593b485ab2604029802f06e245f430384fd07620d140d782d501b6480c5008557050609f41ec91b9082e51f403f834e85ab014c4c0802f06e245f4303939d035e0b7c16a822296ab014c017837113020ec41a281af137713f497a88f30b5226ac899841f1f56104c21a80570132323a303c5b50c0d260628184591375181e35f8607130126ee0298b5493031afc626855b275d25869018a01241123ce2088227083121be43786be8e3715cc9fa46a78a9a1ae42dd90c30ae6132c22c93f4852f133c5c3422780960b6a10ec21d052e08841138f0684471a9c4798e6304463cca14bc9611e4106ae03c80710485014e017805303560a5a2d5c25106e2481c80d41ab8b5618841c9800506e203ec94c81ab213e01443c986bd082d06ae27e92f504a2387c2ab8be9062206ac96b45ab8c4216d42d580ab00060912310c6ed0dee31c440b82dd215215ec1c9825109fa183c97a9299004a26aca0a81db25d50a5e01786ed0dee0dc431080db11ae13f414b807f00e2323c1a7c4dd09de015c85f843f069d0a5e029862111ae036c14b802f0dda1bdc1b884dd05be13bc9019299273a3cac2c086bb0b5247dc8618491191a323c22e8153236e174c209843f0a0e0204311c7f10fe6209438d8623253a2c7a4b1cf2b044a47ec4dd48d7835e00ba310c29700a600bc37686f706e206bc94c82df273a0b5427784dd09fa4bd446b8f2b087e160435d89ab0a0e430c12a87f10fe60cac61a87530e3617dc05e86211b7e34921e7c051079e323246bc96308310b56051809900fe137427782d5090a4e7c231843f0a5a10cc28387f30e7a4afc91c42d589fa059c4b28433084248e421a80bd087e0b5408a42df8e9e3262150c4dd0fc2308214bc0530b6a02ac0c4c24300db091427e8417236e11748ff82152185014e01786f706e2140c16f806d04a200141c98ce31302014c0c4842d09fa4b5c0d584cf17d1014e128869902e645c40c281f9009a014a0c4c02f05be01b428186f706e20e4c6718981031213f452392f5052e0a8496a93f5099606aa14bc1d3052e3cac2a883108313140c01786f7007e0b7c03683710726338c4c088d70311147629085290b75062637684dd035e13bc28387f107260014128837109fa062496b851d08564c8a0c4c0fb09fa036c12886110c1e4bd401285571a0206148ff81892231340626e815312ca020402789191541338e1288eb5015a01249db498188b24a641c9825119c65052036c2df005e1bdc281806d01b606bc50093e11a5e116494c939d1a023cac4b2898108424fd2697c8d71a07137454e838f151d340679586bb092101b601786f70a06116401786f705be06bc0368981086d01b65238c9925324e74795806d009202b4671c171273d32b655a853d17fd326626e8a9d19271c8459e4981a166417216fc03f005e0b7c09185ab8726001412886ed0dee0dc44c08817213e00546a3801907e216ac0fd85d30bd6000429782c521fd26061c9825106e2406c70f89810aae17ac1ab852f0b8e05840e982c52396182e11981670309048e1288ddb05ba0e4c002803f0dda1bdc1b88c71192616ac80b81230c15324e6a3904901a20d5c01191bc98e30e4c12883712036155c091c1230bd51dbe0d78a01277e0dc48d482450486054403c829b030a06841d68c7106ad06260c4876e991b475c14042df8d7a0b7a485cbe909a90b7e01786f70dda00fc1b881af05be480c9df8e1f121642347f5827d0506155c11985eb0ac614bc16283ad269d242e70f81af277e351c1b891a904860a6c03c83ad191a0d5a16fc02f0a06351c37b845919260b7c0c181810d6e11744e4866312150b7e01783ad0a0600bc37b84591926025c1b88183030232640eb933705be0ae46394c99805e140c37b845919260dc40c086ed195a1e4c1298c990aa64012656cc990a3a076c2ab93f9069647ca64cc67921e210da649cd47007e0dc48d482450486355413d92a3102e09cc06883ad06ae008c646cc71030a054447b8c73a1561242638c17323790ca61c6832898bf13f42d7844d0c7e190497a860903910ca6194905a989b209c33c4c43a01a16d49d7886f8ab621ba61ac557050614d42f54c1da4ee184a54eca8b00562a72600d0ad00ee12422abc2830aae)) (q (ReplayFast.packedGroup 6 0x54c0c0868b0fc2155c13e9133043d06ce281844d0df61b040d98173090a266c24884cf08c242cc40041b3887e52243f78fc7089a06cc0a989b3094a1f863f08cac9367243c74a8b8f163a17f455e49af8922266c33e85f717f524ee3908b02922f0e1c54741b3889a06ca487cc050e422b72485c9270505231e21990b3228522ae011802f035e00a421f84dd19262a523f6c45d0fd91db6350872b8b721a9e2a58c388d4315d4248458d8832104c2a7907e8053043c01780290b1a1a84038862c8d432604014458d805e00a427e837107b601c40d7858c8c5b13f41b881af12a2189c647458d830242fc6c18c8e805300bc08780230a06163401488c70c5a18a427e81af12a118b620a918d044900a62c68029005e043c011862d088e06bc5008b010832104c9328b228c5b53bc59484188b1b00bc01185030b1a1bc44638b7b16962cf492484ef071a208c7e1884a8b1b00a408780230e9e036c029802f035e106420984dd0b1a05cc353458d8a9e41fc9f843cfa36e0f3c82a90a28053043c01483da821f00bc281810f0b1a1bc422c458d8b1a043c21f802f004611cc02983710a061bec4638633035e323c31680791531043e017810f0de2291c011858d09fa235c350802f021e1bc423980db29de340a353ca9d0e422a3c1c48b36821f1a9c2218503005e008c2c6847300a61bec4638371035e2804395810f044a3cac90294ea821f18bc08790a28e572cec5b788e115251a9e281802f0046163423980530df6231c27e81af0c5a53bc350c81300f242fa2e0c5210b8116362c681810d422d5486c86a193021632316c4ef09ba1caa2c6c023005e140c35386f1118e1a8421f862d0eda163454c476d89ba06bc277872b8a0e1fc4412872b24922d143908aa08e572cd43908a8c8d431a9c01f80231aaa1a84a5593e309fa1db47958225273a207c0b9890f09291a863538f410d421cac9f18f608d431a9c9f1802309ba3d0402986a11ec11a9e86c8a470046014c2df8f611e821a9c395c22b1ca91a9e7a0802300a616fc7b084dd0d43235c026c6b3009911ce0d793e0809b2d0c3908a9e804700bc02983710a060eb4011804d00e206bc0c0908d191e42b470f8feb04fa08cc23988c5061a1a7448b89270df511ce5f4848482631a74186404d804600bc1d6805306e2140c026845d035e04c446380b508e514e6226841888e74efc22e92031c3e09ce242817d0d161caa098c45d016a06bc500845d075a0dc41398485218601dc4b2868b191e42b4239818b1fd604c413a4273a1b214e20a8c185092205446ca921c812f1184350404d804600bc02983710a0601340d78a01277e480c70f80970d4e16cc4d94097835e13f49018a01075a0dc404b80770d1611cc6478feb0006242c36b84ea812f12142488d951386090c139823a809b008c01783ad00a60dc428181af2406387c49d86af009a05cc04b81ab048641ac647820311550136017850306e2014c1d68023035e480c70f893b0de2231c27584fd140200fc026890b92ca1a2c05c890a9277480c9df8a0108b214e4353c173030a054449d86fa8a7313f4353807900ee06ac2a889af0a711a9e35390bf0af61542455c8c50391025e317859b19320a0a026c6af118e12145c38be90b3606ac8354023804601340178097115602ac1b8818108ba0eb40508183186a12e403a4c358142438434d869d0392245c11990a28347117405081830df613a461a409780460134455808d8156028404b8181030631cc0d183d501191cae39591be986b11dc33483d49157140c455802296c3012c023847680e701cc8ff48ab8156221622c83da80470134011818988ba02d60b98484804701340298503004602d42d98188816b11740c490c30b4243cc909841f005a32aa011c023110a008c017803f1aaa4f7405a4023805e014c281845900463552026c04d005e0eb402983710a0622ac0b98c350156028486c8633214608cc5b04c35986a13360b983ad090a062424884cd099e11842d68801900219da64cc34b04aa0c2c34d80248c27184c01292130d36448261ad0d90de2231c2fa48ab809a22ac055818121b22d56316899a915700bc026805306e222ac0b386351365059e1d68371036605c40b384730006075c0ec81a108660d5c5f48131218522ae02690d9110b18d431682430b1b13f421e832b224208542464473848a08ec2d0903684f7498c44285da84e716b40eb8b868367124424290f30655044696d8cf8816b205c12180b50a5240da011c817007e0eb43538529016a15d42bb81b3003208ec90e86fb01a209cc4648023058902d61d683711a8e09148d4904901a209cc01193a8809b00bc1ed86f1075a014c5aa80b5009a01140558793209200fc129858d0be90136026862f04f6091205acb55005e205c1ed86f10a0611cc02280ab03021e4c01f8c73016a068c27e91a7022211841764473805e2d541ed83ad08e622ac61a4473902e31cc0c28019243a11ca61ac03f005e1bc41b8850302ce205c27e88c7186a41242198be9022130d69f18d4696c30c3434e891696ab35544c0c181273d245e0d183070582148a455c4130832014436dc5ad07b105d60ba89168d4f40dc29c43db89fa10dc21a9121083e0f6a303c5c70c2514e61218539047501361b88173030a013488590a30046075c0a845518486) (q (ReplayFast.packedGroup 6 0x1c48468181226a42b42ab91290d3a02e437d4053809a08ec12181db00a501b603680ab00da00bc1b8804d0222080c11981a30356484c210879311a232320d5c4d51f61068e29090b3242610843c983590501059e34d82f282230134281806d004605cc89481a3291901b6017804d00da0dc41c88173021d040e40d89ea80db00bc02685030476090c0ed806d00a502e605c869b004a249c57740b985e6453c485406d84861684579823b03b60dc427e86fb0c26095420f853505064a8c01484cc80a714cc89a404d91ae00bc1b8804d277e014c03c829b191e42b4313903703423fac29482c5075a09d2029c053015600bc02688d700e20dc431381030172323c0d084fd0046140c22c90bf00ae1bb4014948c80a7235c026802f06e2140c11d824303b6075c0298af30b4201b421386fb022201dc24283ad052d044600184fd191e068449386d725f901b646b804d09fa00bc036807728fa235400e406d86e2323c30390be80a7075c0ed88d7009a13f4500802f06e214cc600833f0922122c1d680770541013602680ab0a062212026c04d005e014c0b388b700d9014e017804d15e6059a026c50308b213f402691730ffa207c21b92771f61013612186bd0aa2500a011c023009a2054017405182e21212026c04d09fa00bc0d7805112a2008c2818111240606ac311805283570dc42f3884e80a7044401781af004606ac02684fd00a2254423992031ece036c1b8917d273a014c26e81b3043e0ec411183450c620a0a10fc4a916c906ce487893b07122a3c55e4111809a13f401781af00a225441b8802322fa06ac9ce8053086e10fc0d986a7022106ce40e894082231fd405e81b309ba12a408886c8836713741948c2880a3014406d81ab005e0dc4011917d035e01343249501087e06cc0c088d5043d06ce011804d005e06bc0d580512a0210fc06d864906e245f49ce8223043e11748b290c280a300bc1b8802322fa06bc02680532426132c25e84210ce61e4c068910b0a0a014421f848524e606ca339c7f503021212326c8d5005202e44b24581a426132c2108485224219344b241ab805e06bc011893506f60d1410b804d06e211e4345920304fa3fac0d58181030602ac03382330b0218fc26e843f0d3e12422c0c50308b2291c79c8f011f464c943ba8ed6835700bc1b881af004624d41a2868b2406155c1418feb140245f40298581048606ac81b81030a52149c05c872b0bce19ca395d30716d217ac01489c08b0300bc0d78503004624d41a283710d16480c14184fd009a16044a885e70c623d9c311c44328e21a4c4708aec8b03160401781af004624d41a283710d16480c14193bf14020dec27e804d00a62da42d08623087e4e32311c5d301b60dc48be81af0c46178401681b302a1188e26e84ef151e188c283468b809a1a2c353c18113351a2e02680230d161fd234fc67d16711a2e27e921309961084242848b01a2193610a8018812f025c24846498e9e340a2bfc965090910b62d38024809b15fc0118053005e0dc421681af140216ac026847300e242348568c8f0aae45ac20883d903022352026c02f00a6008c2bf85ab035e28042168371009a163420c841322d616941ec8c8f02e22352026c02f00a6008c2bf85ab035e01342b985bd24061a9a026c02f00a6008c2bf85ab06e245f48c081af140210b4026864110423cac3668b64809b00bc02980230afe16ac1b8917d230206bc2168a47009916ae1b8917d230206bc50083b1068a427c1418633048606042d546338b8e15cc3f24627a0d642b413e41b382a606ca2bfc02f06e2008c8be857e807b15ec01e8989206d15fe27e80530afe060424889b9091915fe017802306e215fc21f83b106f613745b645ab892226e4242457f8046141226ac255260110be1c888c485bb038406e8712809b3ce47d18f830442137402642c1840e0b040d08356804700bc011839304a2014c1b88503260e0b740b988c5026210bc0ae892703921bea217c023005e0b741288ddb215205cc098930706e20e4c462800500a6140c30682df0df50b760178023260e014c16e815d085e1bc431384d18bca18cc002839304a20dc426888f906ad10be017802305ba0574983839304a2014c28186fb0d82232436b842586e20014128839317d213f426a842f03a6109484f801526f6122a212c0ff01f613f4002839304a20dc413e857f03f216ac4b281fd03fe538a16ec02f004642a4306802f00460e4c12893070a06014c37d88c921520b742bd8371000a2fa421284fd0d821b5c49384d50c9a4482212c023005e0e4c128930706e200145f4850300a61bec27e8425102e5054854860f11920b742bd82590c920092212c6c121520b742bd825106e2406c13e86d7118213542128d5482630824098457f802a07644ef415d84a20dc40ae42c18582082434f42fd88ba15fc86141b389ba52243f087ef094a3f1c4d940298d8200a2087c4fd092212344cd82fd0afa133c7b4402989d243da011c8ab0052043c0298503089a1bec011845d11aa430c0be8181042a1fb42048f2a804700bc08781af0052113445583ad087e008c02984dd29121fcc39e81b301b62804901811300fe087c0b9849112c61a74395421f805e06bc02984dd29121fcc39e80db022601fc901939d043e1db4795421f805e06bc90184dd06e2) (ReplayFast.packedGroup 6 0x3c400f40a983f602a457940478006011a179c339105d01e607b807885bf141c21f82d581ee0b163068436858303dc00b42a1a0ce403a14dc45305da18f214bc75924c1023632e8949011909f632a8b530c12261a13dc38d282d08ce176823284eb25ec32f949684e7036c137c15304b7113c9cf4235848a41341f542338b3218fa114cfc31f8e13f445e8e95210e132c881421f96021104576421d948229ba0f5c3752449074e1bc898e8367198432541ab80420bd20d1c2511bb5066e35c888882bb0414983415b87024ce20a8c553101904b61b4826e82470dd41e2411181b645d4883410f99ee110469140ff9f7a408a07dc021142902d6419875f0f8902b61c784fd1f8e3f0c0cf819d01b6054c21b881f0bee35c424a408d8dd215ba007c745001d01e6227843680db0d7483d405580763faa024ca6d0bfa289a017c42304b5008e2a28416804300bc1b880210726008c1d8404784a20b0201ac1c902ba4eea011c02f0046008401a86f10dee183485484d102b9008e024802f00420e4c1b88251006a23140b981310a0613f401186fb124e057401082511bb600bc0b98131000a0e4c1b888c505bd008e0178021009205cc00281af00461bb434c90e1008d01260178021035e140c02486fb00da42a4308860f005a137402a406d8d820e4c128815d0ba61b5c0008425119101560108023005e42a42fb89c513ba225421f8b8e809313f40178021000a06bc1c9825100460dc4376804708ba10ac024815d0ba601540008357097e36da02ac0ff01f603d40ae800500aa34fc8de4055800a0e4c12883710aae09f42f5852f0c1e0b140e9860b25ad0126376839304a231c4310881702465052023cb49053229c201ac001260a0cfa010c055005e011c26e802106e200d48be804907620dec494865b252619f440885750c7e10fc59c404980da00bc1b88021006a45f427e8055008e06bc22e8049218642bc4a8406d808e11740178021006a01e4929806d029e04b2036c047005e0dc4010803522fa008c02a8967146e290c53784a90b1e299201ac4fd005e011c010806d011a0b6402e8073006a02b4219801f089a18b42ad9238811b01b4017802100aa011c22e808d016a0122046c96708ba1214226817108de18b43fe82fc8093008c01781af004213bc02a804712ce137451b804910d225bc4fd40498fde208c2838049148652ac46d8a6e80db0084023845d031201e40369337029e18bc4c9406d808e1174036807989fa01dea6e848480db00bc0d7804700aa01b49df9203067e0eb40d7845d06e209ca036c021008e02349f1824280ab00bc1b881af00421bdc02383b1068a199c451842b00aa258404c819b0046137451b8a270652290ca5589d528a501562d8815b27f218144374049945e492450f4047805e008401181af09ba0f2c024804715aa0082024c023005e0dc4023802100921ed41d883450912179c414948c8093008c01781af004213741e5802f0042011c1b8917d109a4e74017837107620d1401184fd18be01542519451140e26840c0803c808f00bc0d7802300421bc44de86f7079500d60248047077e45ba010c023005e06bc010926513e500860108035005e0dc49ce839102e64e7408793ef092100d603b80350046008401784dd02a252340d58223043a060405184850922068c85990f30fce07aa01ac02300ee00845028035007a0604197403d8ace3d2a01ac02f00ee06bc1b8803507620d1401e843f137500f6011802f035e13bc26e806d00f2141c06d87ef1f8600f204cd299273901de01783ad09ba00841b88077273a05cc242810f1026068a03bc02f075a140c01184dd004201dc37d86c102a204440d58f2b016e02640c080a309a61214248846108c6068c46390f2835713f401090b10346121424581731a89068e01781af0046132c19593f501b610fc03c415194121294503411180ee008ca46407980da0e3c0884077806a008494c802f0dda0eb40118371140a0f3c03b82d900f210fc20884130d76269203cc02f0046008450281af09de13f426e850700da1fbc03c852d084222f203cc6bd1e5501de27e92f5005e06bc01183711692498c26784630c9e2fa49a78253135614b479540358046137401a405784523c5a026c441005500f613d8153135d008601e80db009a00bc1b881af140224d426e8345068e0dec02b8077240616ac141864d08ba13f40118db7022212f4010407780ae00bc02681af126a0dec01184dd007a4efc50084fd01b60dc48be8111087e52340558151083201dc6478633217d015e017804d035e24d41bd83450046137401e80db06e201e490182830aae015c2f5841f00420446547806c80f3480c141827d0bc221bc2cf863305a900f601e802f06e201348be89350b0213741bd85f721e6215c21f905a807b01e40178371009a45f42da8c43104e147c12a841f242600f41a740b98d8a50aa03cc50308b226040178371009a140c1d8834708b213f4a0187fd103e42cc8788c1d24ee10c445c406d93ee00ac4f44053950a48fc4fd404d805e0dc428188d7009a0e440368a0100a602e403c86270342000ca0482fb092102e6055823b04862bcc0ed85a10df6480c05c405391ae01b40178371009a00fc02980790536189c0d08303046608d46ba876e80a701b40178371009a0e4446b850300a6)))) (q (q (ReplayFast.packedGroup 6 0x5dc33e90e109ba419422188ed19de386c5e343a388ae106a1c2c45708310c2e91a8edd0c710b8e0b2877285a30e0431142c3872e4742135c0db066108be00a801102f5078673983f31cd9075e556869f159107562a9925d0be5063e310801e81e3075418340e38af2009206bc6c1002e3f9407883ba80db06d421481191992035c07181d706be06b40368429031e19849898ad907460784066807c831f179c4f180a5031d078603684290cc22c643428ab90bce0de41408283273607841d18a9b05b210cc83d80950f4e0e1406d928e83af038c06b8661045e347a071c383085201b406b866d0cc2179c0d681d715fe263468f8c251a1a2dd41af82e309c20c943d3820510ea038c7e38fc30072181a06bc06d0852179c14d842901ae046622982d481af01b421485e70232035c4db82c30a5e091c1358ce5181e31546418b6306ca1a1415885a684d7192c214806d0586179c08c852f048e035c0cb835f0ad9035e32582c300da10a42f381190cd2195c1358ce518aa2d8c9d984530dae035c17688350c761c649bb426b8586046413582f1106e049a161ccc90706046463383c91a19080e2f386570cd2080a08cc119076a26dc036842908a602942f386af0406195c16180bd05a24db410242c380da10a42f38453014a1abc101852902320ed41bc82810c4204a40ec80f30ba21194949830b05863d22185c4fd12ca125208cc42908a6029403685e70d5e080c32b81188407148c1768c36823301b421480a508a61abc1018119035a2bfc33b8647086e17dc2ed8153090a049a101c42900da029435781ad08a6179c1bc8281050604a40ec834b068a036c07985d102ca0c2c183867d0406421464c8ae70d162b2203ec2d900fa025401d407d81960b644b2939d00fa00ea168cc8319a60ed41688c54885306d4324419586d209247b287a705de0652200c3a7032b13841b487a70f523f1c3a9929f1d2a519c0c88065018e0304309406d97a601b433081b5035a332468f8aff032a08be29a8c9a832b0e04036898d1a3e0d741bb866d1a1a1384117832516ea1cbc612824926b23d940ca81910f4e031c06085aa845f13dc1c0898d06ba0e94102887505e2056c3d380c7018219f40a98fc71f86155c8ce8c2480db319c036865f036a33241c1822f1a190f262b38b74845f193403686e90ace10a45ba406d97a6319c0da81ad199201b464d8d1f07922bfa036c1ad1a3e3324190806d184a2bfc0cc86d305e217bc3d68b7503de1dec0e786ad045d01b668f806d06423322036c40100da332222fc33b0989051e15f814708bd1b5e33e86831aea336a06bcbcb210e20dc66d406d80da1e9c06b886915fd10060da84008b4f1c8c3c8897085a30ac416844018dae319a0b3c397014a07ec942840102ce169c0e3472b894e32f2384c4e111f51b5e6648d1f11323432369c1fb0bdf0d7c2f78afe8adb1b4c63343418a9a16e42b6857506811b4e57f8c9b1a3e13dc45d46c984f620ca353c1590ec24aa2326c1b50c991a7e0e78a9a8c6704ac09f80068c2704ec49942ab92d6064a135c39f0c66184c63a425584923d9494b826a83af278c0eb89930556094c318418fa352095432c818e85371ba432e865105350e8e58c8a9b07462c42345cb1917f22c42339c0a50b624a12157c8cb074906563d387a90f361d4c3c182af0329193e0e78b588c9b19243258d2111063322324c6490c9706b457f46499992347427b835f108a30943268bd30582326c9ed8d150c920c4c18c8c670c962dd2324cc9b27b6192468a464d89ee0d7c422838113fa1e9c7e38fc3033a067c91e815300ca17e47e190870cfa309427b81051ffe326c7f982ef1a2a092c27e80eb21c2441c3998d0d08b61e2c27087cc828b01540a281ea8acf0d7c2b3464b85b20152324c383074a08a43d342d186ca0b448ef4633a7660c845c5405584a2015203ec0f300f918c60a2814b003d01564ca80548c5b0c8494d46278eba4aa2311c4e31a851886129922c8c270c945a6400f801e050a0e1c1c103861e6a308c36712ad0e8e1928fd285c70c941d1426d8b2e0724136419585c60652307d10104010ca627b8329220d109621292a8853f3f0c7e3906709920a7c21b460b86da35aa303c0e70aad16ae7e38fc30aaf4f542ab458f839e3a0a2c0c4f7015915be82b90590c81159e40d831f2239157e1b8850a8ab7036c9f5450186260ac428043c9879206622abce95253e421c09580e90d0a24ca2a8c44b082514d6342891e8a670c4421b4531891a12442308811283914be1bc866d28a1147e36994508a0b1c9c29844d582561ffa269c32128b913460a98798899b2dac513447394de344470d8bd688df111c4f9443189de1d443a9875b1f861fc4416923d0f02141a215cbd924c229c2214c453084f16c431f86410ca2157c3c2423389d249142f185dd0cae08cc01644258eca20e44eb42fb84ae0bea211c6c102450fae1288428879f1c2439943cb961a1a0c64343558c7e18ec2f386fe84cb0e0c9a8836126960bbc132929c8397072c1aa812286670d841998d6b0f5103fe07f8f36878b04dc7a243b7888232da19fc33f0e7d0eb621f80b486b329b49308bd4869f031c00343479ffa208c7e38e95076e4a7a19fc43f06731d4c05a432f839e2202194c45b0f990bf6215849885f70e5c84942f581da) (q (ReplayFast.packedGroup 6 0x29c20c80f30b6a4a1c01e8b5e8cf70edc015457f8cf6524c2bf467b8cda50342bfc0e7149d10d6411882b1f8e1c740ce8c1b1d5d039e2238720801f0ed41e58435198e0e2c27884dd06be23641d387a70f523f1c3a9819f1f5a519c07380e9025600e4007846902861d044c28706801f003c2528d18801f268c0074435876a0f2c34f867b086a15fc385874f0952348a3a7c0ef19e91c2e1af838b04e709cc97d8d4a84e713c425284a91a6e33f43d08fc7033e09cc7d6457f871613c426e835f14fe23641d384410f4e1ea47e38753033e3eb4a3380db01ce03a40a9812b0072096c2bf81430e8225a4383457f894a4be46844435999a12942548cc5084332dc077c45d09fa113c0538413079a15fc21080ef086919ee1e5869f0cf61c2c691866d094a343a385c3b5071613c4336835f14fe0e9c22087a71f8e067c7d680db02a6096c08784a519dd0f2e09683b507962b8c1bf860a8d5f12a4581460ba92e0d7c1d3856d8f52182c58243cb825a2c0c33684a515f50f26357940a876b2fcc130c56d025a09843a783b5036a198445180210356199c544907307910ed60da83b50e161d3c0d587490d8e4f6c1e58a20876b1c2c0da84ef09b60ed43ef470b8e9e137455981b503561d743858b6b071e13bc9ed8b390a0e19f43f78fc71d2a054c4048c070cbe2ffa3aec49703551d660da81aa8e9f1d3c0da87590cce28a49f38b948eb32e4c3a787590eba13c40da838f278a1b8c251867d0efa4f9c512475d836a2a8c9f389e88eb31d3c3ac81b5099a13c426d87de8eb31d3c5518abb09de25640da89e88e9f2acc3308b990e9e199c619474f836a28bc23484dd24c21d4c278873f087e02d45444733892e128c60c470b945e197c51442618e161ccc1304745892e041a399c88318110986096870b15620e0c1308ab08e1715b43308c2a8d5f1ab43d3463389ba0e0427887ef0c661fc21c2c5af070918ce7e3875311b23eb40cf863328cd184e24b8c208adb30a435781b50ada184c5c993e7144d1b5e7e387d10db11abe309812d15661abc4418c108da71d4c3d144d580ca13540c846af825a184c0418ab309e2127c25484a518120e049a4819d033e054c06d86af029e1b6460a46af985a096c60b46ad89e23f1ca228fad033e081443a8155098d1a7e09680828d3b1c2c4fe4613985619b4309468b82e6192e34e84908c2730842528c28898f00e400343b593d2111c55d412d825a0ed40d78c0887972f742768b6b0a0e1fbc7e18ff317f904b60d7812c83e3028480c412d825a0ed462741ef89de14da096c1ad076a04b40d78a4f03e213741478ce9093e06ac0f741f183e22954309816d14aa129446a8a5083e307c4174c1ab093e33320f8c38d03e2041c174867d13520f2a174c4ef0dc620cc24f875323c22f0a0f8c38d05b205b40f882e90732177c11e84c7014252b2174c2e9087e192c63e88d519ae2eec81193ed23c1192e2348a33198107c6281864b03e21bfc33dc66d0c9b33342528cc483e34e747978c7d03e22d7a325c16d0732177c8fd94fa85d313bc26e873f16722f0c3428ba8825b06bc1da812d05d2008408386a9149e0e3426e828f190a1a344f08b3885d3293c0f7c38d09de13741478bc10492478439f81ef0ea210fc6428fc31fe6212c083412d876a04b401082e9020d192624b8a5085d3199c148c497198904b61da8a4f17720e34277824923c21cfc148812d0ea210fc2d785d31f864d34174429189de267c39f41ef871a0ae42ef89a91bae036c33e81ef0dc63f3c14843b5835a0ed2239c31b18890f264198ff3092e2ffa1dac3c9144e0f241da84730356127c614447382922e4a232c49718610f261e48465146d0f261da846518d615b41e4446588e611941da8a6f094a19b4533447388e611941da81ab0cda18ee24f84971a2111ce23283b508e619b426e8fbb0c4712945e7447386be20fc3d487530cda11ca309c49f020d17be5ef84a3179911961da84650bde181e0d585f3893e29ba2f7ca7109ba0dfc1998361074e1ea43a984dd0756519a2b6c49f035511961da856d035611942e8c49f1a4d15b61da889d06fe0d7c1d387a90ea615b4474849f0b4f47845f8456d82da0dfc1af83a70f5e1e943d38fc309de1b942fb84dd0a0e10fc9f843b58ada0ed40d586610cbe125c631456d8ada0ed43308a368adb0ed42b6866102922e422b6c3b50cc20f2626e8fbb173d0ed61da83c90b4e06ac51b856d075e2fda2d3c3b50792169c5068a3f143e022c7ef8f648b4f0ed41e485a717ee47945c845a7873e19ec49143c987921aa42d385d114c24c5a2e8c4db035613b42d5c4470fbd169e1e481ab14e21aa4276856d180e0df41fd456d89da15b21fdc4dd06be0fea2b6c44706be137442043c9892a0ebc1e48a2e892b0d7c49143b5876a1252262d3c51fe512561c1826118550f260a48b98876b0ed41bf826118d90ed61da81ab0792119626d843386fe1dc21e4c667092e0d7c41f87a71f8605dc7f9867d135232a21dac3b5079110a67f98a4487930dfc26e877106fe515c1d387a90ea6137421543b5876a0e7c33d883f0f521d4c8f08b9e876b0ed41af883f0f521d4c1bf91e104c22fba1dac3b511d20d7c41f87a70f523f0c3a98ff302ee19f44d48ca124422eb21dac4ef06fe13fc0b6835f107e1e9c3d48fc30ea6) (ReplayFast.packedGroup 6 0x1ce112807b0a0601cc0e884f1026a0dbc9e393e704261a4c39f41d180e6089403d809301060dbc9e381d10952084c49b41d1a7ce2c82039c22500f6093c09a836f03a24f1c26e85a1057623a422e821309fa03540398351003e2d8425e843d01b62f1c2548443122e2eca15dc49f17e22ecc3138fda849f08940b8807b01262a94557836f09524f1c1098aa6844b01ec09a81d10126089416c82130ec1089615688e884470b6410940fb8bde129407d42138f0214b2105c497093e2f7a0e8c36f03a201ea0f4c2b9031650fa0eec2dd049d074615c94428343127c53e4171873e04d20b4c1490afd02062fb867d10c101ee049850320a606ec1c983b10a06024c03d82230d82414c0c5817d03ba05a404081711e561a8433585b882e307a4105929309210206281809300f6088c36090530316053c15682f880f7140c0499053044605a40ee81bb03420e4c0c2815300f619b40b881d11e56153483f82a7077e137406d80810afe1fac4e241d189fa054c1098577116a119c2bd8225065610fc89580db082e1414a4684dd09de020439f8aa683430e4c36082b9112e45ec1a094010cb23cac0d081d083bb088c281809320a60aea0b4c2230d82140c049905302d2053c0c582fb03ba05f425684fd0a6107760ee8b7d094a2e120eec49727b62d5a0b4c09309ba088c0b4818503ba0af433682fb0a0606ec1c9817102a6107c21f8467111e0efe21f82a5077e44ac2098a4688cf40e410991210af64fd220fd489068708a43f742fb952e129454f42bd8a06024c829807a83bb061428190530cda45ec0b9912b03760d040ee42bb8a1606ea156cb07092e127c9ed8ca6844704d41c985030126414c0b4933483d314fc109407b845e07a41a182bb00f5077620b88b283170ae444b818b0c6101ee117817b03d251f403d911e8317062c17d41698126140c829813500ba511a09ac503012606ea099c38718f9024e0d680928203169c5434093a61a03540498e09238a0d440c0846703ba534c0808667048a16d4a7941018126382406a835108ce47140c094d30ab207741df935d020206bc1cd85030ee61e0c32d83cd0f82500a049c1af0eea38240c082ad238a4d7408085030126199c27584dd0cca195415e83110266107c01281350b3a165ca014135820e13b435f8135044605a421b42ad8a0601743804169887e123428340939c1206040d7935d020e13b43518e0902d2471408087750a061bfc06a839b05121dcc2d08789077e0ab41098577086e10fc3b7849d01251e260d7935d0ee61684080832b103a5302049c0930f123ea423e8f9c891b1fc43a987ef1f8612348f08ff316491e0e9ae81af0b421dca3b7c4dd0ede141a3bac6610ee91e0606a83508ef73fcc63e4775835e4d7433687728edf1fe438f87f10ea61fbc7e1848d23c21dba3b9c1070a06334424f84970706137453e8fb917bd1dbe5938b2513a62cc23b6cbbb094a2f0a3accf0109023e9a39ac36d0d0a507c86490850ea21352393c447088229921d6c4f1011640cc41283ac84eb136c1b682748e231104283453f8afa1242282c5050e4e1c4429f47219e0211fc7cd40939cc63b047be80931d31015e7b680571cbd024e0498f868e1719bc19a46d586d213740c8421b84363dd22d0c66f0cb60c42099c187026512367f989fe87971b0437d424383fe16841214097812e1232147c36f288d09f6585808b15550806661844119d5002e0058759001e002c1da812d036a29a4073c4dd09de2bf4100875f28222f42007c00b036a039c1da800f025a499414784dd004209f432a86650796299c27e82ed12a227421e5c4f104021d7c3a9931508550a3e336866104fb1374a43838b09e208043908765133253d2073c00b036a039a07dc4a91791039e00783b509ba008427880e714da012407d8249005621f421f86d481cf13c410080e70ebe1d4c1ac427588620642007c00b076a04b400781b504ea27cc14784ef071a2c043308667160a2bec9e284a311da2bb2007c1b5004227cc55494650cda4f9c582400b876a002c0078cc70cc24d0c68d418fa5f23d9204ac1530db1003e0058107025a2bf46638d19001e346c3d084a51f8e342c7d6814f0952054c36c8cf080fb1294685400f894a19b4685400b801e0ed409683cb0e6a198416c876d0e164a6433384530ede002c13e805d0136025403e818e8edf0d7c26e837f016a2094343938517b20654689470b8cce1c2a3b6c4ef0cc22c14a4b873506fe1db422989cc8edb00844f98fb915511cd63308ae32926333c277873508a641cc05a47358716293c10087210eca26644cf464d8a6a32a21e5c3cb0c9a0ed41c5800f06be1cd443491c28e6b13c41da835f114e0e2ca4384530e691d863b084a5094633da3b0cd11095233ba385c4f106be229c53380fb10a60652326c64d07960ed4666870b084312a4210470b89e20084527890717711a7e50b84a5143519ee25192f915f115fe55784a51555003e0078d17001e041c1da812d15fa331c1c5835f14fe23641d38441026e1e9c36b8cf0872b13c40838395011632ec0538434801f04b41da800f19962c041af84dd09e20dfc4a190450f4e10fc7e3819f1f5a036c0a9939e88df3f1c079c7d10309003e1da8495001d00f62378506801f003c1da812d15c6140c2bf866129261c0433d844f07b6))) (q (ReplayFast.packedGroup 6 0x4ec1c0836900ba059c0f48ca705720e5c8e891c283d30da41bb846d09e21b043588fad02a607a43b08275192d07a603d872f13b5059e147813a80e70174330813b07020da4039805d094a125c1478167137e10020b3c46d05860ddc3608c9f02e6059c0c581e903090b0e03d872f14950a3e1b4828903821e9c915427d8fe21a1c319413b80ba01cc13e813b198909f602e866100ba01cc2528ccd02770ddc285407380e60a241638265051204ea0e0c4dd08da0e0435681c105dd04ee23684dd07020d74278940b11b21e9c3d4813f02763f1c3a98fad033e0b94003c687000d09d6053818b0309099623684dd070213c4a0588d90f4e1ea47e387531f5a067c17280650256031c060814301d61cc43a0407384ca343c278853700e6299a132c05d0cc20da426e84a504ca1fdc0da839300f62a0c3979261218e32d2132c4a509e214dc11181b51999088e2528a6e82d30e5c0b44073836a331202ec07300ba084e0498aa8826b029c9cb405d80e62f3c111805d00e604d41098265070213c49e2931525f2128c7d694df02a6421c33e82eb233a0af45d5422380ba01cc09a821304ca285c34f93c5262a4be424b90871f5a537c53482eb0446283a132c265036a4f1498a90871d2a19f40a9919d17524aa42488bbc84cb285c50884a507a2286a109c135110604d41b6807300ba13741448213036a2f044678bbb086209d498a8193027e0992109c05d00e604d450b8a19262a125c2518e9504ea29a45098153026e0b64109818484cb04ec0e8413580e6017426e8a1d17c206d45e288df143a13c4144863301ee141c24b843f112a2f9a03cc1b5199d01ce039805d012601e409a89fb25662c3c25182ad15f104d603c807300ba024c57d84a3026a06d413282ad15c219eca074265894a09945744135894a27e41e8826513dd01e60398093160a01cc02e809300f209f44fa882d036a1c7c0ef8ae480f3024c02e8073094604d40da946500f22b8433d81de84cb4be40ef4079814e195403c844f05f6104a09ac497094a27e44fb8a6909de088c9e2903313da03ee21f888c80e7024c07d807304ca344c049805d01f601cc13284dd0512125c2518135051e0e041568d0512f2088c1e48c94851f0f441568cc2826b0f4409a426589ba0a3c161838126a209947ff8c9685870f4466242bd814e10d47ed428f89464be414789fd07a232dc156c0a707090a3e1e8808280e703ec1b4805d00e6271c0da824f07020a3c69c84a90c9a33fc95c82af064a2e02147c4a51a4d01ce02e84dd051e01cc662838126a209941998fff194d01ce16381b5072601cc53c88590e6a08b44ee428f80ba129497c828f13fa3332147c1b514dd03ee278805d09ba0a2415680fb051e33644da838113fa1e9c3d488d91f8e1d4c7d6819f05ca04ac1a7428f89e20a242518ccf070227f43d387a911b23f1c3a98137027e04ec7d6819f05ca054c003818510ce029c4bc40fb81f60b1c1b4828f057a3f9c1688823105625347e3871d06810af666a8381057a4d42147c4f1092e0a3c1618fe705a240cc412843f016a0e3c1ca42c3a5f24c542518497058627f466e42c381ee088c6658fad02a6096c1328c90857b099415e8ca4855b01740da8a71036a13c41478a77071e1d247f39033148a208c21f93db1f86212c534428f892e29a41d68a6c84e70e3c4254225892e345a105c291198d03ee07d820b01ee349c252849f095233fc1128d2c849f1dac676420b8a061bec147824f04163342127c5030df60a3c1b480f7049e0e041688272849f3304112c44f112903ee039872f01f5082e168820b1a6a125c6a0420b894a127c69440fb89e252344ee807301560e1c4e384351fce49fa02ec20b020a140c1618225055a03ec12780ab051e017437d42ad84160414161822501260b74474822d05590b0e10584dd058611b4082832d11d2125c5dd8be127b61d245d7432d865a088c1b78bef176a111c29e87dd1cb90dbe27885ab17a90d0674a84d5253d0cb623684f1020a0f445e28bbb092e128c9e2838f11d223b45db42fb8832153c18842c384160b0c1e884dd24c21d4c3a88fc709e21cfc223810505ba23a49548497065a329216ec20b09ba13c439f843f06724982161c4dd24c21d443a984f10e7e10fc2368105058602d447442c39f8e4aa424b8c7f057b0ae4161420b81262aa410582bd07a2024c16e81ef163d0b7610582bd07a2024c8f28b00857b041409a42238d32265a105c09328c905a60fd94fa80f701cc336807b0a0605a4a46820b044629f2105c16900f6523424f822314d1074674a8007253d05a603d80730d820ddc0f4816909e20744285820b05b20b7415e873f0886111c1098d0685bb01ec03986c106ee07a40b481d10a16082c16c84a5057a12a4278873f088e084c67e42bd842603ea105c4f1057a082c27891e10e7e1d442238fc71a824aa465a420b84162f9215ec49f094a2f6c29b8d2883a305a40e882d900f60af41098cc0857b11b40b4424f88da1db20e8c46d19a105a6039837700f601fc0498b070afe0b640b480c523c225f43ab850b0e7a0454221844704262bd2039c07300f6093c47482d903a22a1c254821314c907461128073049e23a404981d113e613741ce82bb90d2208a127c0730be50746112807302e201ec5088a1b06de12a49e382131425) (q (ReplayFast.packedGroup 6 0x47840a48751035e1e1c7e1877b02d60e6498685df1812036c1c6824906621e6a0ffc1af035a01e402e8a37149e01ec521816b0732051c11e814d030a12740518a5883d305ac2ef814701f203f407a8ba682ef06bc0bb84dd00ba2e7c1b2829d177105de0d784ed0e7e13740d68843149d05c652b807b149905a624f849d14c5059e773847f1ea904ee77f847f1f31024e40d8a3680f3024c03c81af027605a427781711776302c8f0873f071a059c3a8417182922f3a0b4c13b00f206bc26e8093035a28a450b8a51071a3d9427787a7034a059e7e1843f109504ee9ae807980f2024c0d78cc480f3137404981ad073e0d7c08384ed027604b403c8383029201ec5ca8baf107e05ac1cc87a711b206948b68fc3026e110c07c8177030a2f2433e82e30a5901e609d812d06be024c0d68a290706285c7b2824900f21e9c3cd816b0732177c3c3826a8277024c02e813b02922e8403d930d175d04ee04981ad00ba28e403d930d1489024e0d684d9012613bc09d881b0ea21d4c7e187f1092e141c21f81670de606bc0b6884b092226dc1c6869914bd059e9ae86f2827704ec9ae812c827706bc3a24093812604b40a0838311b1024e0d6839f092e024a08dc3830f79024e9ae810680f73fcc7de88ee80f32914364842880e7110c4f9405d89ba01ec03c82c700e60174005812d04c2024c333849702350476572849504e9046e5728433161d01ee0da80730cce0b1c02e800b092e024c03d8079025a27d4079d3e7161d01ee03d807989ba046c03c82c700ba002c24b826101260e2c276811d01e60b1c02e800b04c20e2c276813b1eca1e9c7e38fc311fe067209dc2c700ba002c049807308f2199c53940798236024c163807300ba002c130813b092e06d433380790e9229ea09dc11b00e60b1c02e800b04c2125c33381b500f24f6c522411b8276024c163805d04c20e2c039800b09da11e40b3849d092e199c5e48be1057a046a0b3c093058e01cc02e800b0cce125c3a48be082770b1c02e80730016199c1684133892e12746774121a342343a08dc2c308da285a049c66100e7024c163805d025a01cc5814093858e0174005849f0236024c13081210ba2063c666411b836a0b1c02e800b04c2127c08d832c812719b40494121858e0174196800a823701e4537409b843a141a049c2c700ba18ec005407b858e01740968aa880f323f495a4073858e017424f800a80bb0174333807901262c0c02e811b00e6026c03c809302cd01ce03c8093160601cc03d84dd00f2024c569856d13a5046e0b8807b80f2024c09d807b00f2024c03988e901db127c581407b81da01ec0b48079012613bc0f48ad3160647849f691e281db084c03cc05d0cce01e205dcd27093e346a03cc0bb00f20d7c163805d08d201cc07640bb817601e41af84dd070213c402e8469058e19b409080f382361b2a05dc07906be07fc163805d08d219b404d80bb01db0d0426e838109e2502c3d387a91f8e1d4c7d6819f1f5e519c032812b018e03040a18741133a1c1a05dc0bb03fe0b1c02e807909e219b40768fad02a604cc26e846901e60b7a099c0a5250503b67e387a70f420b7203cc05d03fe06d403c809b299901e626e81ff01760b1c0da84f100ba19b403c813301da0b7a08dc82310563f1c38e820081db047423480ed0fdd01e6336807881db1fc408d80ec826310d436540ed85f61fba05dc05d058e02ec076866d026211a41448264826313741af838109e20b1c23481210d9604c4147882282430bac5f340f389ba0d7c3f787f10ff23f1c3a9871f1f5a03cca6f8bf1064a2cca079c38109e203cc3d040ed817607fc0da94cc817703b4163805d03fe0414144866d0136095c09080ba868304c426d838109e24d44147c0f310e104c63ad882d29290486234826481770d7c1c084dd06823eb405d84f1070211a440187a70f52046e3a980f2817713c41c08341033e3eb426e8bb511be2ccc18c8155040a131c46c409b85b2053c15c8397112e05cc4cb8131030a1a6c33781210136046c19a8025003e0aa42e680ba84af01740ff81b50cda11a45dc8ccf06d60d74411882b0e3a0b1c0da84dd09e23f1c0998201833a03ce7e3819f03861352076c05d03fe06d40a780a5040219b4076828f01e60e04a05846f0f4d03ce1c0834101e503b615c81fb235e225c9c0801f01da095c6ed428f89e20a3c0c28153069e0d744118fc7033a0e1c640849f190d0d760458cca869f338424f8cec82b333840ac8c88840307fc052805d029e19b40b4818502a608041c08fad1f8e4d441a0cfc70f4e4d2416ecbf113a62ed2100c1ff036a017433682dd09e213742838bb904020dac365882305f73f1c74a420181de080216ec4f10fde1fc47e388251f5a06741c38c8519123f9c5d441ff80ba199c04985030376137403982dd11d20bec03d805d093e07fc3a88823073a040216ec4dd05f60d0416e882307390d0603982dd0ea210aa16ec86900b907fe1c98fc31f8e419c26481ff05b90bee03982fb11d20cb624f8bd685f7499402e42eb893e2fc216ec65b0e1501ce336805d80ba198403942d1892e4f6c5d742c39776125c5de407380e6188c5eb428f9786127c5de42759616125c589407380ba198403941e995c606d44f94073812601cca324167893e2bf209dc1b515c501ce02e866100e6) (ReplayFast.packedGroup 6 0x17401e8a37092e29a4125c81b020708a43a8403d93ee136408187530fe213bc01e41498496084c03c92810946129457b84f102921cfa125c0790946125c003821300ba092c37b826511d214ac137855d1f8e3f0c74a908702a619f435f85a30cf2191c8a3426f80ba3172132c00700ba01e4109824b09460dcc285826504de2bb4278827b18b909be03c849701ce1cca132c21314b1092e251824b092e2964132826f09e209ee19f881a84df07bc57a42658b22256c578424b98c228d4561823d89e214da109c1b5000d080601581d083ff0e3c278898a82cb025441141438ef21b2a09ac481210901f603e8d1881d32b340e78aa08153170c301877f1015009e3d388ee800f059400380db004e03a407b80a903fe050c054800701b6009c09a81ff89e2017411e87511f8e0e3c0cf40a9804e02a20fbcc59093e314a0afcc51094a3162074c0271996001c03c802702be03dc0748ae2831f13c426e8a8f0a0e0e2c3f8875302ef0ed440d8c0a82cb01e4041402780f2140c0dd835f000e036c8fe8079155201e4003802701ee07c41c1817702ca063c3d387a91f861d4c40d8afb160608042778bf911da2bf20c7cf6503ee2af20bbc3830c15059603c845303e205943d487531036197c57d416580ba3d943e981771515009e03c8aa900f2001c07b81ff0f4e3f0c55980271601051e0b2814682bf2ee457184f1149e278439f400780f2140c00381ba814b12941d9400985624fec9544007814a00240038135999a127c2108cc6800f002400380a5026a02a40a1cbb908a601746278c090286331c47b80b504f631f20a1c38f09de197c667849d057a32da060c2a904120cd2052c135000e0024052815f01de0f941c1861508d204140c782ad0182031e5eb849f17a1030626e8f6514fe23643d387a908923f1c3a987d71f5a519c3a1812b018e03040a1418f89de029c02e83b518462fe40df8c29063e16bc1d18b3d0a8a48ba0afc0ef014e114c03c805d158a2bf45fc93971605029600381350012084c02e815f014a10e4060832717ad02961af845309ba057c02e818f01824d645e39467093a02f45e880a510d223ac3d387d2831f2e7c0c7865f18d9057e1da8b93182a057c5fe824b095230a2125c8f7093a308a109c1350012080603c805d15662bb45628aa9093a14042548afd15a623dc581416f9ffe327a09ac00708a60b1202cc7b10a0d001e0038ccb00b204d400380e99772137460485fd004e00ac2ed8833076e054c3a986dd0da901660038ccb026a001c0048bb909ba0a24278810500ba0744283843f076e4994663849f27b6333463e80e9014e137436a82e5026e02f436c816f06a201640b2801e83bf1c440e8c7ef1f8e3a543f8875309ba0da436a82e5018e04ac0e0cfc7071e070c0e8416f82de061209ac007015301e4571400781522f5409a80070152017461380c118d102a6003813501520d7c2788845172502a609a800706be27f453f87a7087e3f1c7e1890309e20f6c4228c22800f04d40048007015106560ad8153115102a605481c10512065464e8d170e9e12a494c8d228383017463440a980ba127c24e8c6909e233d46918b67193a02a40df831f16ed06fe1af81be800f04d40048469000e064c0e08469000e077c0778bd083bf29fc2208bc6838311a4003849d093e0d7c2788bc717ae4f6c5d680a916560c7c0dfc15b09020bc20c9c05d173d001e1af84dd05120e04278810504ca27f446c87a70f5204f409c8fc70ea63eb40cf800728cd04d603c8b01001201e426e8aa9070601e46a1811b960a046c57e80ef0cbe1abc576411b893e197c5814009801201e466284dd00ba046c3a887530fe22b8c2788507087e13c4056820a8237080410940e98ea202567e38fc30f2a3a52004c1df012a002414e805d1742128c2528453173a04d45d2400982360a3c0608c21020a03a41c08d1100121e9c0fb40e982be0d7c1c08c970ce60abc18f8b708183057c1af84dd070213c47b293590f4e23640c98fc71f86070c09e813901823eb40cf86e3090203a4497911282bf14040ca400985120d7c26e8615070213c47e38fc31f5a1b8c240815f03ee12a43d78009291d057e1c084f11f8e067c7d682890c2a057a0cac35f11de07043d3411b80ba318c02e84a3092e046c0df890d032906fe26e84f10a0e185421f835f09ba041462e8009014e1d44155400986be3f1c0e0800882bf3f0c03286e50dc615a40df879b02be0bbc15a868e837f092c12681be80130e042788fad0012067a0afc2ef0f360acc0af409583be13741378095053b0a3c5e7409583be137404a8d0f09ba0a3c137409584de0e044fe87a714fe23647e38441026e05047d6809519dd09be02e8b9f09e2017434e850718d227f422087a718c631747e384971f5a09bc632428f8702187a004c06508921f543988747001109d603c81f083bf01e402e8ac515f6206c3a987a903be2aa212bc38311b205045858495156908f61008bbb0427206c5cd42018daa33140a08c4e83ff3d9455941f180ba2b120bbc6e9084d0296052812881a713740694149a8aa29ba051c5030d2629c202cc3cd014607c41e691d900b101e60d78149035a01e400681068053251c014414980f201740bb814903fe110c5cf8bc7040206bc5dc420180f607a45d641ff835a28520a4c36903fe))))) (q (q (q (ReplayFast.packedGroup 6 0x12a428186ff199a137407985f70c7a174c6938c2921324c22079c1631a4d019e03380e9893a002c21c4067835a114c2548b03071e019c05a849d1a31019e1b280070bce0de422984dd0ea624545a880bd05060a041238723059633342778365058e001c281812f096a17dc033835481cf127c00540cb8c6207aa063c5e70a5d02b62f3829a814b0e5c92840938696147a007c479001d022e1da8bf48047097c011400b858e002a040c2c704c101e6065862080e713dc358403d86f21222003c0790046084c01e84dd00ba2f645cf8aa909e2001c5eb849f101e0204474400780e6008c03c8aa9007a2f64003808b0efa19f49f44073804601e455484f1007a2f6410984dd00e61f7a045c02300f200f41098aa909e2137450a8bd50b562f6201ec023007a01e432f8aa924ca031a039ca1508862f1a029d33b068d013601581c0804700f4003802300a60da4109804d011647843a88fc710fe01cc6148393283e05ba045c04d0426008c029803d14de01ce24f926511d101361098007007a008c029804d00e61bc4226823280fb127c534407389e201cc29b873f1482127c9328d1680e74994534849f043a137427885070402348a029c04d0046001c26e80530efa19f40398779073901ce003804d00a61df433e81b50046137401e865f210e01f44194053804600f432f84f10426014c8f0873f0ea210fc04a80ad11d1014e011803d0cbe084c029926511d229b40b2808a80a729c48f0875124ca014a026c02300ba084c026809314b247843ad882d014a01cc7fe8438814b084c026802309e2001c52c873f148e47843a88fc710fe0dcc37894471829024e0268023042600f432f807327ce084c0268a5880e713c453280a30e7d014e04a88e8809b013436382130046137401e839d093a0aec474404d804613c44848213009a014c0398a7080a7008c2788909042629c4029804d004613c44848213000e017437891d901aa12a451e8a090756163a029c04d004613c426e8213007a001c02e865f0dee014c2d886bf0f0a15f424c8301087e141c3f8807d8ea610aa029c02309e2242402e8213007a001c32f8a3f009a1bdc50591d910d6293424e929911d101360298023042612a4278890909ba2a0c02684f1121213740ef8a8280a7008c2788909007a197c01184dd09e2084c54287270a0e1fbc7e1807900a60742039c007004600f402e83730de213a41d8924506f6195c067859b0f0a054411a863f030610fc93884770656036c26e8a8e80d3162c7874023842609d403c84dd0046203c415871d23c227ca011c02300f22c12011c03d00d201f4003805d0de213a49228657019e166403980ab00460912039c213000e01e403e94af01aa1bc40f8805d23b23a0c0e78a9480d301e457684a9042601e4034800700fa024c109803d00f2017432f86f70b621afc41386630f0a15f40128301087e029403993e713e1029645789fa8127084c03c809300d327e40348af68127017403c8007007a084c049807d0cbe1bdc8ec80a500e6473c549407380e61f0a052c0e91e2d01ce03c84dd0f4a13bc039850681272b0c03489ea80fb01e4580807900fa084c4f991e5160901f6109803d00f2197c03e89f7163a47843a88fc32046127c56d8189162501f603c821309de14dc4f94069888622ba01ec03d00d22f3a03bcfc7071e4a7c0ee879a80d300f40c9803d00d2125c1258bd080d300f403c8aa8807b01dc01e807915f601a427891e10e7e1d4421f863b1f8609cc6854077807a084c003807900ba01dc04980f309e201f48f0873f0ea2110c7e193e719fe4dcc3be409389ba27d453d8093073a13c4040c82310563f1c7e187a5253e3a54843923d0a0e036c0a980808127024c53d8a3906c613744748a77093a296c3be867d0285024e53d808b104602540734077807a001c03c837300d201dc84a8afb23c21d447e3887f184101de03c803d00d201dc03ec4f10a6e343a03bc1ef161501a601e821314cd00f601e807700fa024c034912d10561c748f04069842601dc01e806900f202942528103020102962528b2081274f9c02e84a518f501f603b805d007a0292034c077042601f201ec05d09b2084c01e836b0d9620ac38e91e109b20dac365882b0e3a024a01ec149007a001c03b86f700ba16bc62685590aa614ec3be867d09b2084c03c80fb092e23a41108b0500d2183431c406981aa1aac1f285cb013203140ff8e871d4e01a474c4221959a215493040fb93f628fc42a881a814b084c05284a51479039e11488e880fb125c4744077807a052426c821300ee039c24b80fb24c21d44114807c81f713c407d800701aa1bc42d780c502821cfc73e843f03062442073c4a500ee084c0a4803d092e29a453780070efa191434a80cf19f612ec93140778426052401e8223094a01e45818497000e1bc406a8079018a0dcc3be85af212a3a643228ea701ce1a540678cfb097612e403b92531d0e088454a40e780f2039c55b4223842601e44f940fb80f201740f88a37094a0174635800706e61df484a867d267e0ed201ec0fb007a01e41118225094a13c4520873e844b129458e422381f608f403c803d28c503ee1098223007b084c01e80fb047a13644ad843f044a0ce41ac40fb842600f426c807903de49843a88fc3092e2c4c94c84ef15b603ec39f403d80f2) (ReplayFast.packedGroup 6 0x125c251843f112a33c202cc007058201541af84f109ba33bc64b844100b1015608c8d0f023203dc14484f109ba041402a80670a0e10fc44a406787020d7c13e4055993a4f6c68b4039804e003c07b838106be137401c803f814e113c4bf81288073001c001811904a213c426e865f007241cc30b88330a0e10fc91e85f7053e162201ccd2514fe110467c402786be003c2788039004e00fc02a83af108a30aa02acd251a1e125c86a800b18d100fe007802714fe00e41c0835f00ce0d7c278805519ea3494a07849d0f4e21a468b402780060ab40138039007e01cc099800a80e7318c2518c5c807f0a3c9a98d12804f000c1568a7f0072000c333843f004e31b462e9073093a02d46324027a6a633e424e8d1b11ee21a40138ca080730e041af8003000e29fc21f808d007e00e4033c8d9074e04dc36b87a680730d7c27880550072002c24b849d19f901562208845182900e601c84a31a1d00e667e828f18b9003e0d68ae30072003c02a84dd014e03dc2278129017a519c3ad882d0ea61ea40038251035a019c582930915f643542e98ac51f8246dc209406789ba029c00382c101d22b4c4778319158a051454a405589de003c08c81ad043e034a01cc4ef001e046407b81ad09ba00e4053844f025202f4a33875b105a00fc7ed8b048073000c26e8667043e141c3f887f920e61c7c32f8038801f06b45719353035a01540338ab304ae04bc005800f092e0472033c007035a000c229808d160901560d6811a807f197c001403b8cbe2c1201ccacd000e06b44778adf07d61f4c550402d997e128c66a4017996e1274663400389ba001c01c80a7007e015400b844f01ee04a40da80bd005a000c03394b9199900b60da8017199a00e40538055002e06d40168c9f00ce12d41898c6a805b001c01c844f007e029c07b8129019a06d403c801700aa09441cb82a3040e007c0a3802d02863162016c0070072113c01f80a701ee04a405e805509ba519c81e8750802f06d4003803f00e600b401c844f01ee10dc2fb8375002e039c01d8055013e176c4198153105e096c0ac4073802e00b4073803b00aa00e4053844f020601ca01dc055000e00fc01c80a709ba0e0407d84b506360c9401d814516b60ebc5ae409fa04631f201dc333189500b600b8055000e00fc1288039014e0e5c1f58003005a027c0a3804d087e00ea04fc10109ba0a84127402d89ba0e0407d84b5064a0ccc5a74017800e00fc12883790072029c079802d01ce005c039866b2266051422780f7086e41fc04f407380aa00fc01c80a7089e03dc039889503ed01ce1c084730969005e01680f300aa13c4003803f01ae005c06d815f06be0e04039819e805b03cc003837900aa00fc01c80a70a0613a4063866d0e06409c2f0802d019603fc07781f681ff0e0425a831b064a090c5a340f380aa00e405384a501f6331401c8007007e0de428184e9018e1c0c81385e90cae113c07b853281970944053839707d6005c104811f0b1a0a9202ac1b5035a2c0c003803f035a01540658aeb02a22b041ba85030dfe03cc5679023105e20ca079cdf10245032e0d6815100aa2b0433684a515c9015602a8151000e00fc0d684dd01e60dd40ad800386ea094409180031186099a02ac35f02a2001c01f81ad0072029c26e82c101fe01e40748a91132a032c02a40ff81fe2afa0adc15b13a60ccc56f415b8f4e1ea47e1882f20462b7a0a8c1ad02a22b8a063c25108ae0a1432b80c703b616cc0e38354807703dc09482a3040e00ea0a8c03f064200e405384dd01d3113c07b81290706069a073c119007f06d40738ccd007e056c074414399ae206c19c8cd081d3039c614403f807e039e0da80e70072050c07483b5093e05440adc38b0072029c1af83a711b21e9c09b846e828703a40d6849f00162b12074c1b502ca00e4074838b094a050c24f80ea828713c41b2814281d733140778cc681d303a40da816e81d313c41b284dd020a0e0419080e902b6127c10280db015e054c03288d904b603ac09e813911e20f3a0b7c4a5181603bc24f8c0c81f70e0407d4165835a129457d8039035a127c0778afc82a3314c0778100829333540778cdc8287029c1908194825f06b456584951581043e0058c4e8207001c24f810324ca104c05a824f236e2462081cce112a6014a080c4a518a103ee19084b481e70ccc56640e989e20e043164067870e0e04643403f835a2c0a01cc1b5007233dc0338039000e03a40d68cf501e600fc26e8c8b0a6a1a141db8e5c807f001c0d680f3007e0e5c1f5903d23d61e9c1048207077646ec65b819918b903ce26e8101058203ea074c1b501e600e60da8038809b13bc26e84c0807313bc00380390512019c26e81050952013422085070fde1fc43fc8fc70ea61c7c0748e5d207a040ca2294df04522c32081ce9509ba321c49c83b881d313740d682d715d1013600381ad09de13746748b1d06be01340878506809b1fbc3d8903d196900e60da8067020a12a40d6810f01d213bc26e85070fe21d4c3f78365020624545a88039027201348228ce882072c7457488451579019e08c806682032b844a58ad080cf06d403340fb95c20ccc57c406780ce03ce0d68cf7093e002c62e8aed093e0d9425280f301fe0c8464582f119de20dc67840f39976499465c406788a60b540da806708a6)) (q (ReplayFast.packedGroup 6 0x1c0d98049092e343c1c18049092e13bc1fd8a668103197c148804880fb012424f800706f2002c001863b00fa195c0118669038d01f61c184dd09de08740d2406fa61a2b8c023c03f11c900ee1288397118a071c1288397118a40241048047039209fa011c5e704a20584a28400b809200ec0378023001604b4604807b17fa12740f48c1480df012401186128093003c063402380760124011889d0092008c0058105000e06ac24b8cc5093a32dc0f493c50ef5008e08280070356008c1c684ef001604b4040835b108a01f45fc87a70f521ebc38f8fc30ea61b94371849d0c0217fc34484dd167e120423e847b11b224543cf81c3027a04e405f8109021a1dfc3ce870d0f9e201c40287b900de14648b3828b03e61c8c2c982cd0a91020608280070356020424f8ccf0cbe3332040c10501a5012600784dd000e06ac1c684ef001604b40248081011a01ec30b8507093a10fc0b193c50bee1b8c521839902d6051c187814d030a158418f8a02811b003c5274081801e001c06b81aa8093003c00381ab09ba127c277800b025a0124040808d016a197c0b885df02d6051c04d80fd01f2141c07a80a30a5a061205ac00f000e06ac005812d09ba127c040808d00f613bc5438a4b0cae177c0a381e30cd2148c04d850702d210fc2cc8b7281370d6c1c69060811b295c32f8a548103003c26e80070356460c0338081092e29ea040c6e90bce197432882ed0a46165c31b843f11c9019e00780070c9206aa024c00f000e06ac24f84ef001604b45278a7114de0d6c42284970cbe29da01dc1af0017003c024800b0076001c0d5849f1606019c45184c515a5019e44e8ae28077001c0d5804900ce00ec07640678092001c0d5849715f50126024800b000e06ac0338081076a4f6c04684db0c2230a45fe846d11463022046d3db180e11b424f8c13114630fa040c067000e06ac024800b10fe1d7c3b2883927b62f2c83980071a4e3284451846d199d019e005804900ce020400381ab27b6290c38288a3149d0206303800680cf001c0d5849f27b6140c5438a4d114606ea024c04900160204063865f00ce259c0034067876a019c236849f182102060038049001606ac4b3865f01020394842868308da3332040c1ab12ce197c33684f109ba127c51e8a5506b6411421f81bf04060332033ca2d17f2288a024c00b009202d4046809b186611b4033800703560dc49ed8081051a2ffa046c0b50092023400540b58092002c04d8a7b000e06ac05a93db148a228c3828a5081371d74003408d819623a49ed887f0c763f1c00384970f4e344c64b8f811146034a040c49f08c901260058049000e06ac31d846d0cc21ba404680d28093002c00381ab0a0602d433086e9011a06ea005c00b16020124005862b156501f61ad883e809327cc005c4f100fa0204005838b0136012443f87651072125c90581210cce348a04dc07d01022484040800b09e203a48d088390f4a19b4a618667013503a606b800a8193120c20e87cc80fb13c4065804900fa133406486c709b623a428380950fdd03260658c231856127c614865f0c2501f6065887f0ebe209403e84db07ce203c634407d90fe1d9441c80e509e24f5c8428d251a2e1a0c24b8d230cbe0482024ca2709e201f40658a69004629b402488532342176c419813502ae032203ec07d019629a45388a6f0cbe035a03ec0cb00f9039e24f8a3c81af125c53340d381960a4408340cd863e2822065c021000d000e00182e9000d026e276849f0135031e0d58006816b11e428181a0815b15dc18640a78c1a036c8f3409f84d6177a046c6510cba179c49a8345007a0bb49b040798d7e1e149d793ad042a21740c24039851600e2039c1c50d7d01561248296807f111c580403985620e1c353402b86b650f2013c33b12e9005e2e98254801f06d4001c02b023203dc00b8027001e000c01c844f112a082a01cc007007e00e46674003800e00ac07b8079002e009c00180a7089e04a4066820b12ca4e7a001c0550cc2000a02ac00f09e21374013802b023200fc28387f10ea6005c4e588928073094427884dd0a0e013417987f0802f001c0158027001e137423480f70232005c053844f025202f401c836d1b7e1d442188fc7207a015201cc027199e001c01582c1002e11a40138039001d019e1da90d5181500b666a849719b900ae0168027001e00ac66780670b1100ae01580a7070a000a016c007000602b40168027001e019c3a88cc5092e206c08740679f8608a404a923d19ba17f460640599f8e3f0c94f855b247901560a492a9190900b601580270006197c0168cce807303ac9ed8c7c805b003c1c784f1057900ae00b8027001e00e402a8479001600ac21f80b5104a260a015c4fd071e13c426e8507031e416c3f787f101b617dc883875322ea05dc229802b0059015600b8027041500e6007802709e2000c26e8007015a00fc2838343007100fe1db8cca8073009c00784f109ba141c3f78fc71d2a00e400784dd004e00fc2298cca802f000c00780270cbe005c43488231fb6333a01fc38f151e156c82d403989e2137428387ef1f8648fc72e84811819009e0078027007203dc1c0835f09ba00fc02c805500ce0ebc2518cf880cf0ebc68940558232015468780070006072c1478c6880b3016407b828909e2137408280670a0e) (q (ReplayFast.packedGroup 6 0x2dda109c35f071e198497d8d248417082c6348661043e34949a98cca841705cc01c84f90d324384687856303622c0440d87511f8e4a7c0fe803903622c0418f8b7703f6309c072821283ff00e410e8c69042a349427381b10dd62c0410f8ccb0702082c32f8d0f103604943a98c9d0f5205cc71e81fe8417082c1108c9c841700e468b821f03622c0410e8c69041650ec6874221843e332c10e8c690072085469281b116020e0437584e70cbe343c40d87510ea63f1c3d48e951c7a054c0ffc1ff17a9085601c81b90429087610e821f837200e210ec6611a4a085641e8cca8417082c6654213836e29b2105c66718d2082c580821316ce345a109c0390cbe02cc692420b836200e2103cc9d1a4600e410185351995080e0d88b0084030e0c92741ff8a4a19742938697015a01ca0fec1b9199507de75483ff07ea3d320f9d2e907ea101c7ab41f181b6054c92a830706760d242a0403b889600ea0f7c6ef10d907ae07f81cf023107a60c5917a83c7228c02d41dd80b6077c0ee809a83bf00840b841dd8642023a0edc54f0aaa190204ac09509c606d4a73805a83b3138c30841d7836607640eb809483b306d402d41d78da63aba0d9c1ad013901b635981b28007000c03641d180061f22048c003012107260018508824f000c09341c78006239a042c0030109070e00182fe8383000c81a41bf80064b3a0d9c0030f6d06ae0018a48834f000c51541a580062e5a0d1c003157106860018c3c832b000c47a4193800635220c7c0031a4105de0018a5282e3000c535416f800612aa0b4c003095d059600184b082c7000c60141618006311a0afc0031935056e0018c8282b3000c6584157800632ca0a8c00314e905360018d0c8293000c58441478006328a0a2c00319a5050e0018c2e8273000c6984135800634ca099c00315b104be0018ac8825b000c58c41298006339a090c00319c9047e0018ba2823b000c51d411b8006315208cc00318e9045e0018c76821f000c5f6410d80062ab2081c00317a504060018bbe81ff000c5f540fb80062d3207bc003168103ce0018b2e81df000c54d40ed80062d62075c00316c503a60018b8c81cf000c5bf40d780062e2a069c003150103460018c0e819b000c61d40cb80062c6a063c00319e502ce1c784f720e620cc3af9087033a19f4268403b89ee1c5a000c001034646bc0fc400182c2000401d81fb03b20a048a6854b014208fa000c1a3000209dc0fd823b009f02cc08b8792807718340b04001834602cc0b08251072e031c000827f04b2013c0e380d103fa0bd2000c5d30bca000401d40c782c2068c0fd825101ee02cc40b8d3f213e1e4c1f881d9229a152c11f40bb89ce1bac28a40b98d861b14012403f89ce00fa05ac00314a629241898a3a8147000c612403980063472004c68d0716002401c8424813b000c57f409b8006347a04ac00300da3482047c00318cd023600181b700d9020e05c82fc8103000c672872b19a501f60018bbf26ce3152033cf431e7a0ff4033406f8006075a033c0031e863cf476487b308d640aa02ec2630e95016e0018cc8809b000c5ba40498706482a023c38310c500fe3758524805b027436540218006016a007c3170dcd002e1f2808e800b000c002400786b613d445340058c9e2ec2001c00b0006017400393a5000a0e0c024835f04d2001401f893f000601740058251001e0084003839b005a327201fc00506be0e0c0248269000601740058251001e0084003839b005a290a002c03f09ba000c02e800b04a2003c0108007073600b402484ed000a278428387ef1f861dea01fc00300ba002c0078005149d00b61ba86a9162a05ac4d488312681001e001800f00ba002c00280828007003c016800b000e012401f855f06e242540d78003053203b2001c003093e31ea01fc02d000e01bc001800b189e11b49d28ac4805b00fc01680030016001c0d78299158900fe0168003007e227462b403f80de000c49f8c4e805b000c01f8007001606bc016804704a20e4c4c8804d1589011e0248003147e197c073403f800601bc033804909da137401680031322141c3f78fc3007e3fcc023406f800628da033cc79127e316a01fc0490016019c986803e80cf3f0c0018bcb08da197c62c402d89de000c00584dd005a28e46378067088e14dc5d0896d035e2b1a033ca3918a224fc6374047988228c449f8c48807f000c562402d892e0122001c00f09ba01242768007005a000c005807d00ce011c1b88299105e42540d787f1007e141a023c0070016019c02393a50105011e26e8049001601bc03d846d127e3274986804680df137402484ed0016278428387ef1f860254037877a80cf000c016807d000e002c0338299035e27ca033c0490016140c527931100cd01f626e8007001601f41b89095035e29c46928887160901f6003800b14e2333c236893f160a4e94692402d805a000c00580070092127c01080bb053206bc581402d8092127c0058ccd00f617cc2368c9f261a2c0a001c00f00060dcc00583930fb6000c024849f000e002c2af8251072606bc10e804d1605000e007807d0006002c0038049093e01ec01681b300ce24fc64e406780f6290a016c07b193d000e001807d09ba002c00380210366197c024849718fe019c01683890d1a111c59c407d801e01f4040865f0016) (ReplayFast.packedGroup 6 0x7e209cc009036a06bc0e98133813603b6376818f0532027202bc1b503bd00260ec8085020a00241b8917d035e074c0f39095014500261b8917d02be04140d7837122fa074c04d8021126a015c04785b1068a18541b8917d00520db401086c7035e03b40ad88270cc62c5c08288e90012027202bc04d06e245f414480212582083c95e91db00ad03b630a837122fa00a40d781b502e2074c010813901da04640979095126a04cc0454139835e0dc48be81b503a605c430a80290272052484a8935028604ce1a2816d115903b630a837122fa00a41b681af103603b40a087510eaa174c7e3878d03ea42546f181cd05a60ac409992c902c507d640d87511f8e04b496481e7902a03320b6c61506e245f401485d302da07660da817082db008404780ed0299056e35f86530b6209b2016c1d302e200b40d7802102c21aac0e3815b0c2a0e0c2698028805b1aac0ec8171038e185401486c70042061c0ee81d303ea05b408384e3005905b627f816d03cd07d6363811d0df212cc2eb41e7a1c2170485c41d9835e074e04e815f27fa05c407280a302e2074c0148021011e05c43558615038e0e4c0fa41d38042070c4118fc3242d070e7fe808e80a7076402940ed9036400c26f40798dde1dda01ec1730d3643842fa4029831e07f40008029004201e41bc80ed0de2377c01e418780b60d6c04740ed80520134014800103fa063c010810500f2179c0c3828103a6083c07641878386179c1bc8817289e0a1413f820d04a61e4c498407980420414026808f01aa04940818b89230a3b740f38e90800b00140b040298052063c0fe8001208e1bc425b8021030e16c40158078830f07f4000818f0052411c0c386f1024a38420c3c1fd0002063c014904706e61bc41d88345096e04142f38283102e42b47a58021030e3af40728133025e0c5c096418782c6033418b808a805307f40c781870042080c0a684e10052057c0ff808e840706bc00680210cbe049a0ffc75325a107f60c7800302e1078600681ba823b008408e41bf8a4211c20d5c58506461ad20d4c3230325069e273800282ef0d9c1b58ba482eb00340834151818a296207ad05929e103660628bb881a7166c21640b5888a0002040c383071a0342015c6e909250076045881b028500360d8800c801f31ac1898c9e801b003407a8183035e00740a880b5001a03d407c816d09fe47fc01581750a5a0202006c187016a06bc00e81ad03ba4d7400680d3011500360c380d906f6177c00e81ad26ba06bc006800f019a058c4328142801f0d7c0ee83a5001e1ea492b8146801f0d7c1d287a70f52003c3a98176830f06bc02d40f582da03d40c24151816a00749ae816d09fe054404580cd033247fc3d49257028505de40d813882a302d40d7801d035a0774069c16d09fe0dfc1af83a50f521d4c8ff80d2826b0e943d4875301a7034c01440f5835203f407c81af003a02d407a8151026a00aa0a8c1af003a02d40d681dd01f203f407a80db26ba05b409a80d1023605144af881b0ea21e1c1984135835e00740d680f901fa03d40ee813710ea034e270814c816b008404cc1ad02e100ae08d815b028a2194090402986be06440478141029900769ae81af01a6007494c81b1016a00840e1818702da269c0e8802900560264076c05b01464bc40af401d835e05b49ae81b1016a008494c801d030e269c06981d1005203ac06981b1035e05b49ae81ad016a008494c801d08b2031c09a80ed00b6023c189815e826b02d40d880d30d7a021200ec8d5015616d42e591b70039034e94c81b1016a05b44d3935d035e13fc06990e10d22198c291802100b6023c0af81030a02028a092c0c50205047608d814521aa04a200ec185003a31cc1209149038600aa075c3d31e8e3f62069c0eb0dd206c405a81af01a503b60768f7708063de2076c3fd07f23dfa075c0eb26ba06c40d780b50b6200840e1802b013205b435c805b037e0b9c0fe40eb816a06c40b689a7035e209c06980cf0cba009417692e5067a1d9c81340d381ce008427080d30236539c08b40e7828a4d4c09a40d389c2206c3a987a900b623bca738156816b4a640d881ad26ba06bc0bb835f034e05b427f81ab01a6054487086670cfa047405a88ef05620782069c1ad036206bc0bb80d30cc2049408e40d3836206b427081af02ee0e0c3b880d2805703ac07680fb01ce206c7f7802a83fb05842b3814683c3410c3d34039882616fa003c007080a100c1f78e6e800f078420383f51f2d000601c821f036e00e40038c69199607f468b80010362084c58040019996348c0038c6906be0e0c279920b0d0620ec100871f06360c94a05883f193a2ddc5ea8c27084600020feca6d0072332c0fe8d230406001c634835f0a6a13dc64e88a702e60ae4613919d204219f45bb8325040107f601c800718d207fc1058c9d0cc23494271835f03622c049a586ca800f0b1c00381fd0071001e6348039036e00e453682211a2e081c0d88b010446348c10a8007184d085610e8214844708845fc8d16840f0e7c64e831303fe081a110c03904060884691832106b60e041d087a70f521d4c40d88691a1d08860ff83130416327210ec03903fe06c418f8b0116ee00e437584e703e21d7c3a9881b0cbe343a0f8c1fb072e3a540f8929e842b0e0c69284e31f7207fc5ea831f0002)))) (q (q (ReplayFast.packedGroup 6 0x6c478787e9038e0ddc7819291252650240858eac8367035c0d941c98a263c5a06bc0d702fa018c76280330392002a0d9c0631d8a00cc005872520ee06ca0e4c08d00fe001c03181c78e4a41dc0f584792219035e01b8f0b0812112c06b41b39db211fc0f54199822e1cda06bc08d00fe3c4478482450d6608ac06b86b71e2d04e604680371e16018c03f8f090332102478886b30271066678b80070a9e1aec0f587c7203e05bc23480c2827315940b48103a2c607da061c645018640b201bc037011b3c542f681c8806f01fc1e084170d7201fc1e084170aea104c0468455006e018c1f18da90206085c2d6800b0e4a1ca43229077203e00940cc908303ee05bc781856b08d23c4c0cd86770b8e173c273837702720c0c4f3419988f211fc3528ed9060a4e0a081c07f0782459420b40bf88fe3b64054d0391279023603f83c1082e023435586b903923c52046c07f0782105c20980a9042e023405f40c381d219da05fc54d0b7245942948f1508fa42ec3e3901f02de11a493480e90ce102a601b806300161c9483b90bb1e2a3c5c0fa81eb0ad611e48ac408d8c6a3c5a011c023011a057c02e837d01850236011808d02e202a405f80c389a6023a05fc065004602fc011808d02e2138c0548325117d02fe424804c81530e040d9408d820a2f8c0ef808e80470194355839f031e02340b881c7031e1854014839f01d2023c04681710d560de409381990f4e3f1c7e1800d013a4b2491e80a30bee008a032c5170f4e01947e1804917a20834081839f001a054455440658a2e2f3c1068a15020613841af88d30f4e1ea47e187530092519c0c88bd1018602fc27c806503622aa2032cfc3009213dc4539087247a019419486810151083e0a887a6841b06dc081420b88aa01e2104c1b902e1038e35f863f0c8a038a03ac04b1fb2139403a406980d2068c37e42079ea206547ab4203834e3d320ffcf9f032a3e520b7c3e502dd05a61f2816883fb0f941e341f987ca0f0a0b2c3e502c907de1f283e083eb0f941ef41f387ca41e20f5c3e507b901de1ff807683cf161c03b41db87fa01da044c08900ed021e043807683b3129c03b41d3888a01da0e7c40500ed070e250807683530fd403b41a787e601da0d1c3ef00ed06861f68076832b0fa403b418d880e01da0bcc40300ed05b62c180768047108c0114163889a28ca05cc0b90a19057632f88e882b701dc0fb905903e505261fc807682871da4049413992ee409a099c08502e104be34883f6821f11fc23e8eee81f73b942408f5c81df297420b40b580ee049408280d50be2070422c80b51d4503a600181de81bf069c27381de818f02540b8409181220682062c1eb01ad001e20c800700ed02f60ed83d681271054366807680bb02540ef401980420174004811f0126006202ec019058e073c19182cf001207ac3769329021d00660d7802100320024079401981f6097c00c8005062e035c37b86ed00024794074401981de03ec16482cf017a000437b86f100320e3c06f805c817b03bc07d836309ee1b7c07b80c501de24740c64093839e023a02ec36904be006404981eb063a00141c881cf00b9024e27180fb059e48cc7fe405d835e138c1b4812f071e49846dd805d0ea101de0498077196d024e0dc80c680ef057403b80930706138c7dc8bc680ef01dc67c409380ee33e40998c5d06c20e0c1d3836101261ea43a988251b7e4a7405e85d3028613dc4539199182904ce1c188dd00ee04cc09c8af8826701dc049835b070613dc4538c1f04a204cc645839720ce2412099c07702b6031c1cf831316ce23bc38481070f4e240467f412ba6963f6a049c15b00ee4d4c532407780ee33d411880c680ef0e0c063813902ba0d7c1d3896902922bb43d387a909ee4f5c7e38fc30266209437286e31f9a06747dc809328ce06442fd85f901c2037467c80c3025601dc94e87150c86175428d415d94b2056e0db80c682a313dc1c78fc71f863a543718bcb02a619f43cc810682931d4c43d414395da04e60d880c68267031c0828fc3073e12cc27184e119f233bc099922719ee19f43418685020e322c27c845d0f32441c0bc8aec81271ea43a9810528ce024c9068001017e030c930835f032225a43d38fc3073e04cc67b920b020e01940068aec80cb3f0c7e3835f253e3a54843923d27ae14d4032812b0cfe17e44a78713056e01da099c38306be198432f930f18ba206c67741178976130a076c4f910a100ae363861500561e5c014407d818a2f3a015c02b0bba178c37480730056165c32880ce80571ba433080ed26ea18e42d8802b1dba045c001807c822f03b437484510c7901f606a807d02e103b636386150f2e000c014866101da16c49ba802b02e23b7406a807d824a023c740807d1d120c7c02640ed8dd2209c32e82ec812705445e340918122068c0ca8052812306bc068808109a5015e37881a100124f9c0d2403586e645f200cc0e90352045a004c1b5003200b40d780090266015a00cc05704a206bc0da839102e20dc404e91eb041200640ae842f006900660048057036a00640d7809d01da05c4128839123d6082410b8371079602440ae842f06ae249c0494019809a006402bc009036a05c40d7805702721bc400080a327ae027209cc09d01464b243af88250386063a00cc2510272376c8d781fb0032) (q (ReplayFast.packedGroup 6 0x19c00481c10be20414092931e80cf019c02d40718042023a033c39f03a20414074839f030e17641c183a70f4e3f0c0cb8085001a0be47f9807e80bb032c00e8156805f16943178629005e02e201ecf6d03b63d4a013c01f0006062422894f302e6009c0568138804f000c00f8451004e43640b9864b0312158c4ae80eb0a9a069c2dd401fa53200f400f805d0096015202ec05d003e00f400180a1031205cc05686ef1a550176001818909fa145427380670be900f600f80030372009c27e8173007a14547bd805c807b007c0b9803d02e606240e380ad01ea018a01ecf7b0125007e0018173007a045c00f91f70d324fc49cf81c700e1007e94c803d08c6007c001811708c2132c0c48027001a05cc04a81c7015a337c8d3874d01a64f84031409583123f6402a405d82d2024a01ec00302e61cda013c1b70007000c04a81e0800706d4004800302e605c401e8699004e0a3405a403d8006077c27e803d00ba060c0b88009011e03540928e891cf60b3ca0980a88007000c0678035013d033e00181e0813f05c400081d308b2068202ec4fd02e6033c07188f712ba1a6409789a7139209c4013848f013e133c02e8b8281c70624067800d02e6061409b81d7026606ec0ef80350be9033e067817311aa03ac03140cf801a033c07181b508a6000c38040e383761bdc86c40cf81c605c406790d9003a00243788081021a4f9c06540e388a60722056c54d015e02b42db40cf803a033a069c1c70c5e00bc06940cf8dfe000c0dd40af8a9a401a04fc003204e033c0994017802e08245274017813e27cc27b835f01c628dc0b880e714e20ddc3308a6f0a6a290c0578325140a19b43978a67144e13844229359032229b409b86ef241a45ec8148a15039a005a057c09f13e6038c51b80e714e219845378535148613dc1af8381073e214c0b882011fa64a2ca34867d14d21e9c7e38fc302a2299c2708875040a04fc05789970aae289a073c35f013e21dc4f940e38412293c07180e71132299a073c17101c6027c4f98209149e083c56b40e38412038c5388a4f14de00ac07387090cbe299a073c09f13e613dc5278a6d06b62114513831f062628145218295008e2852071c209149e027c47189f281a33bf42408f9e819b0c04071409f836205c2040c45308a2020404586c702e20024010844d087e0db409280d5113e36fc03080db01ca1d443ab808f00d61cf430691e7022a091c044809f071e00b43cd82b102b1027e92f804c811718540148035031d0206228808080af03dc04581a500ae0cba040c453228901fe04e801d02bd01ee18893f480ab01540a481db1ec101567a781791ea100760d781ad003a077c006812680474884011401d835e015400e802b02ca078a02ac1ad03be061c0b8801d00564c34092818f010205ac1cc84e31b7e1d443a987870f52503c0688101013e015200ed30d000200740d6805b03be22c40c3815d09e62114051401d873201ec00081ad02e205ac0d781df261a177c07c80fd01b604cc00682f9003a01fc0c2813700b6028c9ca814c80ff01fc08981d3015614b415f80f0803b1ce439d8fc30ea64e9c00e409989e60e0c3e5407b813204140d78615019a00a40ef81bb00f6046c0b0940f0f4e3f0c0068ff3020d01ee0b880cd0c2a00a4363811d0c2a033401481bb21aa051c03d8174819b06ec0738135019a05d209ac1df030e4c4407381dd010204d2073c1df0056039c0ea816502350756988808103be061c40d87530f520e9c0b8802b0239072600186fa838f15348a8410f9c8e00dc10c8e4e81f7043c07d412986b60d9c09441b383a600020d3c237028906860b8800901aa0494747418d9ea606547af406580ca2ee20bfc4e1198905be20986db000d01960328bd682d305a482c807682d313940f0407780ee3e440e78e6a80ef052403b8e7481bf3adc0a48eb280cf017427281730a1e03ac031805d0a22037c2728173097612e424780eb0306066c23c80671d9e3d4c0368f6c82cb4d4c0c741459ea63d7c0d08e5e8287001c28980d781ae06a4738818d1f3904ee30792608273081c0ed820282433bc423f8f5e80c31bdc74b4033805600ca011c05b0046026a019c44d0b5e1bdc320830101c6198c0ea403180c2002c01980311cf5044627c8fc702224a7a085c13b090211f477d407180e2001a081c60d27c103be9f1916081af39dc0d38e70819b048424d8144806b1bc401a409182860912046d153211d01ae06680910115018e03181cf02923942031ce5500ee3d3a01bc0631c8200dc78640638152018c786840d1e2215940468f090d66035a031cf0d015201ac20880630ad615c47898f03046e472478b40639e1a03bc3e3901f1e160234054806308d605ba06bc0ef01ae1f1a077c08d03e602a206bd01f02d102fe0b2901303f102360468f0c80d702a4207840b1e223c347858f0900da3b1405f80a9081e3c4478486b308163c2c786856500da3b140bf8ed902d201ac08140bf88fe05fc76c40a99e1a069c788819508763c2a046c47f03023b62031c1831d8900de0d4808d006e085c05f807f0272018c0e4800680c700dc10b808d015204e401b8217011a45940dc81b7020e13e410591ff033500de01b8f0b0366035c76c847f02720234031807f07c636a42ac864501de11d420485750d723c240db819b0cee) (ReplayFast.packedGroup 6 0x11342d7801e80f7003c29c40798c321b92021c04b0086198c1ea406f80de39c40d18e7480df073c0d48f9a80d73a840ca8e9c80670174019405f80be11f423f8ef680bf121c77a405185020192017c62f0c4a008ea3f806e801f060400488d5044d001601b80048013003c01181811362003c2968485099e132c25d84910012017c2ba840f006600bc8b2400f8302121425d84910012009c09c83bd00de12442ba805f0d76025a004c009006202ac0508595031900260c180ab01421654013818100a601ac028800900060152004c09d00560e0c0078f771da20024235809f1a2201e403e400f80f6003a028c183015602842ca809d014601ac013805300b206cc03c802b029205e41c1805100fa327c6888d27050e31aa03ec1d901150146028809d0006264c06a8e9f0756076403e408b9a26134c631407b864211ca035c07b00a201ac000407b80be0204026805301162c14667807b299617dc04d87a68117016405580a10306165404e801700a2014c9a98cc521aa47946278bb90b9204e203dcb05199e226c91e400983b63dfa001c54d000600242ba92928013007c026805900c2017c248848b22420604047846100124fd442b807b239228040b7401f80f201840cd805f09164484047862927e9000e030801f02e6121400184910976132c267808b0306052c596408b8d1605cc16c805f0a9a217c17b852d005e16e2030c061125223542ba81732525018622e808a8013018400484cb0e35022e2428181000d018602f80af09150146053808b00be154c054805b08ba018402886d10be2474c2f58db706ea053c953834d10b502a649287fb005a00ca053c04d00be02040538b05014e017c04080530b021e9ca658cce814f029c2e9836d09c64a744f288230bee026a053c053009a2b8c2e9838312e5028e02c80168117028c0c180a7013a060403c80a90c5e066c04540a9814e008c054409d88ba0272054c055014f028c0c0804b0aaa23541ec40a38146029c003862f00c215ba053c05f083218bc312947f0065028e049862f00ef01c403b409f815e1242001c199000501d603a8002813b456c001408d811a000a04dc111000502660778002812b07bc001409182a2000a047c117000501e603c8002811703b4001408590e6000a01dc03b0005020605d800280ff02cc001403f807e000a038c551000501be445800280d7233400140679256000a030c3530005017e27c800280bb13ec001405b89ca000a02cc1b70005015e37a800280a706e4001404d8362000a01bc451000500d637580028067145400140318a26000a016c4e7000500ae66681d9198900a6341809880471eec00140218896000a00dc1b3002d006613c80028017050c00140098a9a16da002c54d0b75000e0638019035e0014001800b0012008400d809d0102008c01b81bd018a00d402c87508047041491a86751dba46140f290cf12a9006e00c808b0015001600d92990009006e002800d0016006437b800300120084016803700de020400d83930c1a229419e90948037002c00c800300420024002800d0c2a00a4016803700de020437b939d003618fc00585af000600840048005001a0064016803700de13dc040810509c6008c0448057021e03949f0843b01bd008e001800901e604ec07b401b800600149ce800b005a13f400d85a325ea0bb200dc003016e0132002c019035e002c015810511d2000c00480210036008c2fb802d006e01bc2128004805b002c00c80030012008433a802c8047002c00c86f700060024010830b0046020403780368047002c00c80030012008437b830b0c7a174c0058615003600a4015810511d2000c0048021006e0db4037800509c64aa43af88250d9d006e00580190dee000c0048021020a00cc00d830b006e01bc04080231c9600b6092806080471bdc31e802b11d2008c149802d030a4754031402d860a086a011c6f70c7a018c21b8a011041006e0058019001200840828033051a000c30686090c0a008c01688130422392400d80371aaa0204037402d851a0cec1c88309038a198c0ad4023830237cc22f400380120084005801900a6000c37b85b1060218fc01986090932024405080bd0271000e011802d0016058c0014023805a008c08288e900620064016802307220024010822d00d603947da819302ee1d8c07f403180b600c2016c05b0016185401486c7003200240108105005a0db4271812d023203fc0ac838f24c213dc15887510e3a04ec19b8fc700d6091c053929e80b706bc00c4053803206bc0294031806200249f3810c80a7002c040809c806b002401080532442047a018c00b0c2a00a4170805d0047002c01a80188013002400c401d889a1f8a00cc05b020a00640ee800b0c2a411c00e802907521ea43a980228033016c1c1805b001600ac30a80710252006401482e100ba13dc9b488a70145006698b805a8017025400e80670032085c03f8009020a0354092808f00e20b1c042809f1d1202ac71986d1013a3a4c02f8e7b028204f416780370a8a07b4745854303fa1efc396803100163a1407081fb140239e202fc0ab1c66085c1c8800902fa217452e8e7f006e0914745805f0b5a151c23486770186244a00cc0670012041406a812500e20b1c0428e890032476401b4095820a023c016809a811f019c04286ed00ff))) (q (ReplayFast.packedGroup 6 0x2400d800d003e106a006c001073e006400a801b001200cc047800d00460094008800f00e1009635c87588047135c1cf838306be12141d380110f521d4c0119389004a519a011c38306be0e9c3d490731609006e0118f7b05b5005600c808f00460004027818100de00bc8db801b006216d401690c323ba19f400a4031804623ca00dc153073e0044019800d00363d9a017c019030201da00dc4d707060d7c1d387a71f8e3f0c00d887909e601e2016c05d1169009608480a280330004012805900620084000839f020e006435c821a804b00c40108009030205f494c802d29e64134333865f004a22441af8c4518da04ac562402d8042051200ec0a327ae30a200dce9516090066020800a802f008412e400780424fc2000c0530001001602c81530cfa120465781068003016400b8007000200643608005009a2b8c00d8ccd27ae30240168cc5005e31f401a8037189e0ddc0c5801c806f016424d881b0672012a01ac059005e31f40168cc5002e001c000804d15c64f5c604872f03f6313c496855c805f0164002804d15c6006c66693db0d0a273c025401d86ee1b0421182b903d250fc8db801c805b016400b8005009a2b8c00d8ccd00c2012c7da80db005a035400f8d54805b016400c8017000a001c000801b199a0134571806100964f6c63e866d189e4f5c60486830122206414a81ab16bd006e00c8005001b0174040400580b200b463e800d00960134571838f09ea001c00b801b16be10fc00c8021011226b46f78c0901b600d401b854d0a3a00142b9802e806f04e432f94f2806b0164006804b03863332016c059001a012c02693db15c50036010801b16be00640138c7d001a198432f8c4f198a0ac418a895e801b003457184f7004e31f4003800103ce333418e8fdc803700b40068ae309ee0164010802d001a2b8c0138c7d070e10fc00b8019128a006c330865f189e33140bf83650562206c3a887571f8e1e6c39e819f033a038406e815302aa269c01f8bb901b2093408a80870e1a1e743e6845b0909006e010802d001a2b8c0138c7d070e3334342908710721d940ce8153003500b602c804b009a2b8c27a80590096006401b8ccd0cc2313c0168c7d287600e2016c019006a00b401d89d90cba00fc2f0859f00e500ee02c8017003219846278035071e10fc01680d916f2039460481f10ebe1d4c40d80398cbe331201bc059071e005c00c802d000e000490593d727b620e46048c7d0eca00c40f8402b8042106200cc059002e333c1b684e3000e00040268ae323ca4f5c604801900fe012c9ed8c7d072e00ac41186ca80570e3c27b8fc71f861d2c94f8e950dc648f405885c50e1e032200cc0590056005c0268ae3000e00049eb8c09199e47945dc836d09c6331486a8c4f003200c40e58c7d27b6012c01b800f0b020f140c2403782a64c5474a401980b2005c667804d198a43546278007000247945dc8ae3071e13dc01b8059002e001c00093d718120e3c01d8019009612fc9ed812318f900de1b684e300120604098402b80b2333c0268ae3071e3334911804b007601fc015401b80620026004804500790026022801b00b20144004804b00aa00dc01c4055808a07fc23e80d0803701640228051000e0024025801b0e41011602880450306023c03a404580a210fc022405180de035c028814500b23bc423f804b11aa3dec66f4051806e01640288053020e00e40684051813e1ae4248404b80a6041a017c2a7072e0302012c05b0105008e02e8084803f00bc00380010046007c0c0805300b2003c08380fb0242012c30e861b00a211fc7768eeb0af215542e38645004901468058f5a805f00bc011801f087e1042027c0070001007e0118183008a007c010804080973d5c23f8ee8808b010402c8053081606040078167020d010687d802f8272008e02c8053005e008c003818101f600e635c80ae804706042068023015611e407d80390b5206fa01cc039008211ac07d8575000e16e435580be80733d3423f8ee2805f003c083402380b2014c0c1800f020e0604450401f9e9e3d847a0806d1d99007600380390125005648d8a94800f001c00a8057003e154c00e401f802a015c003844d0b5e033200ac04d00a6007c5718023003e001c0298015244602546674023803e014c666401f800e025400a80230702007a011c04d002a0d7c1c18029262e2c8200fc35f074e1e9c7e193171796349a00ac01f0027014c008c059020d001e01b8011000e010c02a80070022015c02680590b6202640818022800f004403d80068023014c008804b00224134022802f00d20142008c011008a01540318239002601ac0d181491d35004e0228055003e016408381c3075600bc14040118022018c0c08013003e016408380150292017a00ac01100aa007c027401180b2007c02590a1213600540088f7b0aea15dc2b9804d02f602945008098809743ec003401380ce007c02c8107009a007c0098007009606041ea81bf0215004e02c801f2142426c00980111ef615d42bb8573045e02944234067803e0164083805500c60604085804f8aea06fc2de404580ce011402c804f0119019e03191a5000d007e00f807d00ce53ca03ec037003e003c031406780ce00dc0304067801e007c01b806700fa53cc049407d803e00dc007807b80ce4164031401f80f6) (q (ReplayFast.packedGroup 3 0x1402980010f4e3f0c02480110f561c643c78009009e17dc0058021000e005c0a98ad300061f64562400b800a0004013816d15a60c6c35a40098a2e0e0c3d38fc30dc10006000835f29961e9c00280290015000e004800f000600aa005c229002500263558005809a00240028c9f0002002c1cf94cb0f4e3f1c954800c800b00245818001001200144418d26801b08a40084005800a00240278001003a0e7c211804700c900160048001073e002c635835b29921e9c3d48fc71f861d4c40d8d111d2a0014843400b9606002600486bd001a002c0218138801b00340c0802a801b006400f841b14ba0612004c019002a) (ReplayFast.packedGroup 1 0x26800500a6000c00380110d0a19f4000920f15a5001e0028683000700040298ae30a2e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37458 : (runProg 6 (evenMask 217) (s37458,get4 s37458 0) p37458).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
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
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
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
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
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
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4433 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4613 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4665 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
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
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  intro h14 h24 h38 h44 h63 h64 h76 h80 h88 h92 h99 h102 h103 h108 h122 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u58 := (R u122 Z2946 122)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s37458 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3793,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z970,Z4788,Z970,Z970⟩,⟨Z1834,Z5526,Z1834,Z1834⟩,⟨(R u63 Z2805 63),(R Z6520 u92 92),(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨Z147,Z4214,Z147,Z147⟩,⟨(R Z1144 u88 88),Z4896,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u44 Z2199 44),Z5657,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨(R u63 Z3004 63),(R (R Z6947 u24 24) u88 88),(R u63 Z3004 63),(R u63 Z3004 63)⟩⟩,⟨⟨(R u103 Z346 103),Z4412,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1403,(R (R Z5281 u38 38) u102 102),Z1403,Z1403⟩,⟨(R u109 (R u103 Z2423 103) 109),Z5775,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨(R Z3314 u127 127),(R Z7376 u64 64),(R Z3314 u127 127),(R Z3314 u127 127)⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R (R Z4595 u38 38) u102 102),(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u29 Z1556 29),Z5401,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2628,(R (R Z6188 u24 24) u88 88),Z2628,Z2628⟩,⟨Z3527,(R Z7710 u92 92),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3868,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z998,Z4814,Z998,Z998⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z5552 u38 38) u102 102),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R (R Z2865 u24 24) u64 64),(R Z6580 u99 99),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R u76 Z181 76),Z4244,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1193,Z5206,Z1193,Z1193⟩,⟨(R u44 Z2250 44),(R (R Z5678 u38 38) u102 102),(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨(R Z3047 u127 127),(R Z7001 u99 99),(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩,⟨⟨(R u80 Z390 80),Z4470,(R u80 Z390 80),(R u80 Z390 80)⟩,⟨Z1426,Z5310,Z1426,Z1426⟩,⟨(R u113 Z2508 113),(R (R Z5809 u38 38) u102 102),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3341,(R Z7556 u64 64),Z3341,Z3341⟩⟩,⟨⟨(R Z750 u13 13),(R (R Z4616 u38 38) u102 102),(R Z750 u13 13),(R Z750 u13 13)⟩,⟨(R (R Z1627 u16 16) u24 24),Z5436,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨Z2664,Z6272,Z2664,Z2664⟩,⟨Z3595,Z7806,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3986,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1039 u92 92),Z4839,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z2047,Z5587,Z2047,Z2047⟩,⟨(R Z2892 u88 88),(R (R Z6794 u24 24) u88 88),(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨(R u14 Z255 14),Z4292,(R u14 Z255 14),(R u14 Z255 14)⟩,⟨(R u93 Z1293 93),Z5236,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2317 109),Z5714,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z7127 u64 64) u92 92),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u14 Z478 14),Z4508,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R u93 Z1488 93),Z5335,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u49 Z2526 49),Z5857,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3412,(R (R (R Z7635 u24 24) u88 88) u92 92),Z3412,Z3412⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4682,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1712,Z5460,Z1712,Z1712⟩,⟨Z2680,Z6412,Z2680,Z2680⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4030,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1101,Z4864,Z1101,Z1101⟩,⟨(R u109 Z2121 109),Z5613,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u122 Z2985 122),(R Z6834 u92 92),(R u122 Z2985 122),(R u122 Z2985 122)⟩⟩,⟨⟨Z305,Z4362,Z305,Z305⟩,⟨Z1360,Z5258,Z1360,Z1360⟩,⟨(R u45 (R u14 Z2336 14) 45),Z5741,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R (R Z7332 u24 24) u88 88) u92 92),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z537 u12 12),Z4538,(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R u29 Z1504 29),Z5367,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2576 49),Z6008,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3463,(R (R Z7661 u24 24) u88 88),Z3463,Z3463⟩⟩,⟨⟨Z926,Z4722,Z926,Z926⟩,⟨Z1789,Z5492,Z1789,Z1789⟩,⟨Z2769,(R (R Z6472 u24 24) u88 88),Z2769,Z2769⟩,Z3730⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3823,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z980,Z4796,Z980,Z980⟩,⟨Z1856,(R (R Z5533 u38 38) u102 102),Z1856,Z1856⟩,⟨(R u103 Z2819 103),(R Z6534 u99 99),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z160,(R (R Z4220 u38 38) u102 102),Z160,Z160⟩,⟨Z1148,Z5193,Z1148,Z1148⟩,⟨Z2215,Z5661,Z2215,Z2215⟩,⟨(R u63 Z3011 63),(R (R (R Z6971 u24 24) u88 88) u92 92),(R u63 Z3011 63),(R u63 Z3011 63)⟩⟩,⟨⟨Z357,Z4426,Z357,Z357⟩,⟨(R Z1408 u92 92),Z5293,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨Z2469,Z5786,Z2469,Z2469⟩,⟨Z3319,(R (R (R Z7501 u24 24) u88 88) u92 92),Z3319,Z3319⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4599 u38 38) u102 102),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u63 (R u29 Z1566 29) 63),Z5408,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨Z2648,(R Z6200 u99 99),Z2648,Z2648⟩,⟨Z3540,(R Z7733 u99 99),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3876,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1005,Z4819,Z1005,Z1005⟩,⟨(R u103 Z2011 103),(R (R Z5556 u38 38) u102 102),(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨Z2871,(R (R Z6598 u64 64) u99 99),Z2871,Z2871⟩⟩,⟨⟨Z186,Z4254,Z186,Z186⟩,⟨(R Z1198 u88 88),(R (R Z5213 u38 38) u102 102),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u44 Z2259 44),Z5691,(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨(R Z3051 u127 127),(R (R Z7041 u24 24) u88 88),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨(R Z402 u88 88),(R (R Z4480 u38 38) u102 102),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R Z1437 u12 12),Z5317,(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨(R u113 Z2512 113),Z5839,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3355,(R (R Z7570 u24 24) u88 88),Z3355,Z3355⟩⟩,⟨⟨(R u80 Z758 80),Z4652,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z5443,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨Z2668,(R (R Z6354 u24 24) u88 88),Z2668,Z2668⟩,⟨Z3615,(R Z7842 u64 64),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3998,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u29 Z1044 29),Z4844,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R (R Z2053 u38 38) u39 39),Z5594,(R (R Z2053 u38 38) u39 39),(R (R Z2053 u38 38) u39 39)⟩,⟨(R u122 (R u113 Z2928 113) 122),(R Z6809 u99 99),(R u122 (R u113 Z2928 113) 122),(R u122 (R u113 Z2928 113) 122)⟩⟩,⟨⟨(R Z270 u38 38),Z4306,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1309,Z5242,Z1309,Z1309⟩,⟨(R u109 Z2321 109),(R (R Z5720 u38 38) u102 102),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R (R (R Z3180 u58 58) u61 61) u64 64),(R (R (R Z7227 u24 24) u88 88) u92 92),(R (R (R Z3180 u58 58) u61 61) u64 64),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩,⟨⟨Z495,(R (R Z4519 u38 38) u102 102),Z495,Z495⟩,⟨(R u93 Z1492 93),Z5342,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R Z2548 u58 58),Z5866,(R Z2548 u58 58),(R Z2548 u58 58)⟩,⟨Z3424,(R (R (R Z7641 u24 24) u88 88) u92 92),Z3424,Z3424⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4687,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1737 u38 38),Z5466,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2713 113),Z6432,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4042,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1116 u24 24),(R (R Z4870 u38 38) u102 102),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z2136,(R (R Z5621 u38 38) u102 102),Z2136,Z2136⟩,⟨(R u122 Z2989 122),Z6842,(R u122 Z2989 122),(R u122 Z2989 122)⟩⟩,⟨⟨Z317,Z4382,Z317,Z317⟩,⟨Z1369,Z5265,Z1369,Z1369⟩,⟨(R u109 Z2361 109),Z5747,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3301,(R (R Z7337 u24 24) u88 88),Z3301,Z3301⟩⟩,⟨⟨(R u76 Z543 76),(R (R Z4553 u38 38) u102 102),(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5376,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u49 Z2586 49),Z6052,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3488,(R (R Z7674 u24 24) u88 88),Z3488,Z3488⟩⟩,⟨⟨Z932,Z4770,Z932,Z932⟩,⟨(R u44 Z1820 44),Z5499,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨Z2778,(R (R Z6480 u24 24) u88 88),Z2778,Z2778⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3829,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z985,Z4802,Z985,Z985⟩,⟨(R (R Z1865 u99 99) u108 108),Z5539,(R (R Z1865 u99 99) u108 108),(R (R Z1865 u99 99) u108 108)⟩,⟨(R u103 Z2832 103),Z6546,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R Z166 u12 12),Z4230,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R Z1169 u24 24),Z5197,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R (R Z2239 u99 99) u108 108),Z5668,(R (R Z2239 u99 99) u108 108),(R (R Z2239 u99 99) u108 108)⟩,⟨Z3028,(R (R Z6976 u24 24) u88 88),Z3028,Z3028⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R (R Z4435 u38 38) u102 102),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1412,Z5298,Z1412,Z1412⟩,⟨(R u80 Z2477 80),(R (R Z5799 u38 38) u102 102),(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3324,(R (R Z7506 u24 24) u88 88),Z3324,Z3324⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R Z4603 u38 38) u102 102),(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u93 Z1580 93),Z5418,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2652,Z6240,Z2652,Z2652⟩,⟨Z3574,(R Z7747 u64 64),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3881,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1014 u24 24),Z4826,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R u103 Z2023 103),Z5569,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2878,(R Z6712 u64 64),Z2878,Z2878⟩⟩,⟨⟨(R u1 Z206 1),Z4270,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u29 Z1255 29),Z5224,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u44 (R Z2268 u12 12) 44),Z5699,(R u44 (R Z2268 u12 12) 44),(R u44 (R Z2268 u12 12) 44)⟩,⟨(R u44 Z3062 44),(R (R (R Z7107 u24 24) u88 88) u92 92),(R u44 Z3062 44),(R u44 Z3062 44)⟩⟩,⟨⟨(R u65 Z446 65),Z4492,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1473 29),Z5324,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u113 Z2516 113),Z5844,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3382,(R Z7583 u92 92),Z3382,Z3382⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z4663,(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R (R Z1654 u88 88) u92 92),Z5449,(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨Z2672,(R Z6368 u99 99),Z2672,Z2672⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4012,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u93 Z1070 93),Z4852,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u103 Z2064 103),Z5601,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R u122 Z2973 122),(R (R Z6819 u24 24) u88 88),(R u122 Z2973 122),(R u122 Z2973 122)⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),Z4326,(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨(R Z1330 u58 58),Z5248,(R Z1330 u58 58),(R Z1330 u58 58)⟩,⟨(R u109 Z2325 109),Z5732,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u122 Z3195 122),(R Z7240 u92 92),(R u122 Z3195 122),(R u122 Z3195 122)⟩⟩,⟨⟨(R Z510 u78 78),Z4528,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u93 Z1496 93),Z5352,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2552 113),Z5976,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3451,(R (R Z7646 u24 24) u88 88),Z3451,Z3451⟩⟩,⟨⟨Z898,Z4698,Z898,Z898⟩,⟨(R Z1759 u102 102),(R (R Z5475 u38 38) u102 102),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2731,(R (R (R Z6452 u24 24) u88 88) u92 92),Z2731,Z2731⟩,Z3668⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4192,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1121 u24 24),(R (R Z4874 u38 38) u102 102),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u122 Z2179 122),Z5638,(R u122 Z2179 122),(R u122 Z2179 122)⟩,⟨(R u122 Z2993 122),(R (R Z6855 u64 64) u99 99),(R u122 Z2993 122),(R u122 Z2993 122)⟩⟩,⟨⟨Z332,Z4397,Z332,Z332⟩,⟨Z1380,Z5271,Z1380,Z1380⟩,⟨(R u45 Z2386 45),(R (R Z5755 u38 38) u102 102),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3305,(R (R (R Z7342 u24 24) u64 64) u88 88),Z3305,Z3305⟩⟩,⟨⟨(R u76 Z547 76),Z4568,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u93 Z1528 93),(R (R Z5383 u38 38) u102 102),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2591 49),(R (R Z6122 u24 24) u88 88),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3498,(R (R Z7683 u24 24) u88 88),Z3498,Z3498⟩⟩,⟨⟨Z941,Z4774,Z941,Z941⟩,⟨Z1825,Z5506,Z1825,Z1825⟩,⟨(R Z2784 u102 102),(R (R (R Z6492 u24 24) u64 64) u88 88),(R Z2784 u102 102),(R Z2784 u102 102)⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3858,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z991,Z4809,Z991,Z991⟩,⟨(R (R Z1869 u99 99) u108 108),Z5545,(R (R Z1869 u99 99) u108 108),(R (R Z1869 u99 99) u108 108)⟩,⟨Z2843,(R Z6568 u64 64),Z2843,Z2843⟩⟩,⟨⟨(R u76 Z176 76),Z4238,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R Z1173 u24 24),Z5202,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u44 Z2244 44),(R (R Z5674 u38 38) u102 102),(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z3035,(R (R Z6991 u64 64) u92 92),Z3035,Z3035⟩⟩,⟨⟨(R u80 Z381 80),Z4452,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨Z1418,Z5304,Z1418,Z1418⟩,⟨(R u49 Z2491 49),(R (R Z5804 u38 38) u102 102),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3333,(R Z7517 u92 92),Z3333,Z3333⟩⟩,⟨⟨(R (R Z745 u13 13) u16 16),(R (R Z4610 u38 38) u102 102),(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R u93 Z1591 93),Z5429,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2660,(R Z6250 u92 92),Z2660,Z2660⟩,⟨Z3585,(R Z7774 u99 99),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3885,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1031,Z4831,Z1031,Z1031⟩,⟨(R u103 Z2027 103),Z5577,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R Z2888 u88 88),(R Z6763 u64 64),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4278 u38 38) u102 102),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1281 93),Z5230,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2313 109),Z5710,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u122 Z3080 122),(R (R Z7112 u24 24) u88 88),(R u122 Z3080 122),(R u122 Z3080 122)⟩⟩,⟨⟨(R u14 Z465 14),Z4501,(R u14 Z465 14),(R u14 Z465 14)⟩,⟨(R u93 Z1484 93),Z5329,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2521 113),Z5850,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3392,(R Z7611 u64 64),Z3392,Z3392⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z4667,(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5455 u38 38) u102 102),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2676,(R (R Z6404 u24 24) u88 88),Z2676,Z2676⟩,Z3635⟩⟩,⟨⟨⟨Z87,Z4021,Z87,Z87⟩,⟨(R u93 Z1083 93),(R (R Z4859 u38 38) u102 102),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z2082 u102 102),Z5605,(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨(R u122 Z2979 122),(R (R Z6824 u24 24) u88 88),(R u122 Z2979 122),(R u122 Z2979 122)⟩⟩,⟨⟨(R (R Z299 u78 78) u102 102),Z4352,(R (R Z299 u78 78) u102 102),(R (R Z299 u78 78) u102 102)⟩,⟨(R u122 Z1343 122),Z5253,(R u122 Z1343 122),(R u122 Z1343 122)⟩,⟨(R u45 Z2330 45),Z5736,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3199,(R (R Z7308 u24 24) u88 88),Z3199,Z3199⟩⟩,⟨⟨Z531,Z4533,Z531,Z531⟩,⟨Z1500,Z5358,Z1500,Z1500⟩,⟨(R u122 (R u113 Z2556 113) 122),(R Z5988 u92 92),(R u122 (R u113 Z2556 113) 122),(R u122 (R u113 Z2556 113) 122)⟩,⟨Z3456,(R (R (R Z7655 u24 24) u88 88) u99 99),Z3456,Z3456⟩⟩,⟨⟨Z921,Z4704,Z921,Z921⟩,⟨(R Z1763 u102 102),(R (R Z5479 u38 38) u102 102),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R Z2758 u38 38),(R (R (R Z6460 u24 24) u88 88) u99 99),(R Z2758 u38 38),(R Z2758 u38 38)⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4204,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1139,Z4886,Z1139,Z1139⟩,⟨Z2189,Z5648,Z2189,Z2189⟩,⟨(R u122 Z2997 122),(R (R Z6889 u24 24) u88 88),(R u122 Z2997 122),(R u122 Z2997 122)⟩⟩,⟨⟨(R u103 Z341 103),Z4404,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1386,Z5275,Z1386,Z1386⟩,⟨(R u109 Z2409 109),(R (R Z5759 u38 38) u102 102),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3310,(R Z7361 u64 64),Z3310,Z3310⟩⟩,⟨⟨Z557,Z4581,Z557,Z557⟩,⟨(R u93 Z1535 93),(R (R Z5387 u38 38) u102 102),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2612 113),Z6172,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3509,(R Z7691 u92 92),Z3509,Z3509⟩⟩,⟨⟨Z960,Z4781,Z960,Z960⟩,⟨(R u44 Z1829 44),Z5521,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u63 Z2789 63),(R (R Z6500 u92 92) u99 99),(R u63 Z2789 63),(R u63 Z2789 63)⟩,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3794,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z971,Z4789,Z971,Z971⟩,⟨(R u44 Z1835 44),Z5527,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R Z2810 u39 39),(R Z6528 u92 92),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z148,Z4216,Z148,Z148⟩,⟨(R Z1145 u88 88),Z4898,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2205,Z5658,Z2205,Z2205⟩,⟨(R u63 Z3005 63),(R Z6958 u64 64),(R u63 Z3005 63),(R u63 Z3005 63)⟩⟩,⟨⟨Z347,Z4416,Z347,Z347⟩,⟨Z1404,(R (R Z5282 u38 38) u102 102),Z1404,Z1404⟩,⟨Z2435,Z5776,Z2435,Z2435⟩,⟨(R Z3315 u127 127),(R (R Z7489 u24 24) u88 88),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R (R Z4596 u38 38) u102 102),(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5403,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨Z2645,(R Z6190 u92 92),Z2645,Z2645⟩,⟨Z3528,(R (R Z7711 u64 64) u92 92),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3873,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z999,Z4815,Z999,Z999⟩,⟨(R u109 Z1917 109),(R (R Z5553 u38 38) u102 102),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R (R Z2866 u24 24) u64 64),(R Z6584 u99 99),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R u76 Z182 76),Z4246,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R Z1195 u88 88),Z5208,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u44 Z2253 44),Z5688,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨(R Z3048 u127 127),Z7011,(R Z3048 u127 127),(R Z3048 u127 127)⟩⟩,⟨⟨Z392,Z4474,Z392,Z392⟩,⟨Z1428,Z5314,Z1428,Z1428⟩,⟨(R u113 Z2509 113),(R (R Z5811 u38 38) u102 102),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3347,(R (R (R Z7567 u24 24) u88 88) u92 92),Z3347,Z3347⟩⟩,⟨⟨(R u80 Z755 80),Z4649,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R (R Z1628 u24 24) u64 64),Z5438,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨Z2665,Z6286,Z2665,Z2665⟩,⟨Z3596,(R Z7807 u64 64),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3988,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1040 u88 88) u92 92),(R (R Z4840 u38 38) u102 102),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z2048,Z5588,Z2048,Z2048⟩,⟨(R u49 Z2908 49),Z6801,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R u14 Z258 14),Z4294,(R u14 Z258 14),(R u14 Z258 14)⟩,⟨(R u93 Z1299 93),Z5237,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2318 109),Z5715,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7176 u24 24) u88 88),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z483 u12 12),Z4516,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u93 Z1489 93),Z5337,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2528 49),Z5860,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3413,(R (R (R Z7637 u24 24) u88 88) u92 92),Z3413,Z3413⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4683,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1734 u38 38),Z5461,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u49 Z2693 49),(R Z6414 u99 99),(R u49 Z2693 49),(R u49 Z2693 49)⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4036,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1102,Z4865,Z1102,Z1102⟩,⟨(R u109 Z2122 109),(R (R Z5618 u38 38) u102 102),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u122 Z2986 122),(R (R Z6838 u64 64) u92 92),(R u122 Z2986 122),(R u122 Z2986 122)⟩⟩,⟨⟨Z306,Z4372,Z306,Z306⟩,⟨Z1362,(R (R Z5259 u38 38) u102 102),Z1362,Z1362⟩,⟨(R u45 (R u14 Z2339 14) 45),Z5743,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R Z7333 u24 24) u88 88),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u76 Z539 76),Z4542,(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u29 Z1505 29),Z5368,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2577 49),Z6012,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3464,(R (R Z7662 u24 24) u88 88),Z3464,Z3464⟩⟩,⟨⟨Z927,Z4723,Z927,Z927⟩,⟨(R Z1791 u39 39),Z5494,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2771,(R (R Z6474 u24 24) u88 88),Z2771,Z2771⟩,Z3732⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3824,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z981,Z4797,Z981,Z981⟩,⟨Z1857,Z5535,Z1857,Z1857⟩,⟨Z2820,(R Z6536 u99 99),Z2820,Z2820⟩⟩,⟨⟨(R Z163 u12 12),Z4226,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1161,Z5194,Z1161,Z1161⟩,⟨(R (R Z2236 u99 99) u108 108),(R (R Z5663 u38 38) u102 102),(R (R Z2236 u99 99) u108 108),(R (R Z2236 u99 99) u108 108)⟩,⟨(R u63 Z3017 63),(R (R Z6972 u24 24) u88 88),(R u63 Z3017 63),(R u63 Z3017 63)⟩⟩,⟨⟨Z360,Z4428,Z360,Z360⟩,⟨(R Z1409 u92 92),Z5294,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u80 Z2470 80),(R (R Z5796 u38 38) u102 102),(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3320,(R (R Z7502 u24 24) u88 88),Z3320,Z3320⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4600 u38 38) u102 102),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1567 29),Z5409,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2649,Z6212,Z2649,Z2649⟩,⟨Z3560,(R Z7735 u99 99),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3878,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1009,Z4821,Z1009,Z1009⟩,⟨(R u103 Z2012 103),(R (R Z5557 u38 38) u102 102),(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨Z2872,(R (R Z6600 u64 64) u99 99),Z2872,Z2872⟩⟩,⟨⟨(R u76 Z187 76),Z4256,(R u76 Z187 76),(R u76 Z187 76)⟩,⟨(R Z1199 u88 88),Z5215,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u44 (R Z2264 u12 12) 44),Z5693,(R u44 (R Z2264 u12 12) 44),(R u44 (R Z2264 u12 12) 44)⟩,⟨Z3052,(R (R Z7056 u24 24) u88 88),Z3052,Z3052⟩⟩,⟨⟨(R u1 Z408 1),Z4488,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1439 u12 12),(R (R Z5318 u38 38) u102 102),(R Z1439 u12 12),(R Z1439 u12 12)⟩,⟨(R u113 Z2513 113),Z5840,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3357,(R (R Z7572 u24 24) u88 88),Z3357,Z3357⟩⟩,⟨⟨Z776,Z4656,Z776,Z776⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z5444,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨Z2669,(R (R Z6356 u24 24) u88 88),Z2669,Z2669⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4002,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u29 Z1050 29),Z4846,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R u103 Z2061 103),Z5596,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u113 Z2933 113),Z6813,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z276,Z4314,Z276,Z276⟩,⟨Z1310,Z5243,Z1310,Z1310⟩,⟨(R u109 Z2322 109),(R (R Z5721 u38 38) u102 102),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R (R (R Z3181 u58 58) u61 61) u64 64),(R (R (R Z7229 u24 24) u88 88) u99 99),(R (R (R Z3181 u58 58) u61 61) u64 64),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩⟩,⟨⟨(R u76 Z499 76),(R (R Z4520 u38 38) u102 102),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u93 Z1493 93),(R (R Z5343 u38 38) u102 102),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2549 113),Z5869,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3425,(R (R (R (R Z7642 u24 24) u64 64) u88 88) u92 92),Z3425,Z3425⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4688,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1752,Z5467,Z1752,Z1752⟩,⟨(R u113 Z2714 113),Z6436,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4043,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1117 u24 24),(R (R Z4871 u38 38) u102 102),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u44 Z2151 44),(R (R Z5622 u38 38) u102 102),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u122 Z2990 122),(R Z6847 u64 64),(R u122 Z2990 122),(R u122 Z2990 122)⟩⟩,⟨⟨(R Z323 u39 39),(R (R Z4386 u38 38) u102 102),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1370,Z5266,Z1370,Z1370⟩,⟨(R (R Z2381 u78 78) u102 102),Z5748,(R (R Z2381 u78 78) u102 102),(R (R Z2381 u78 78) u102 102)⟩,⟨Z3302,(R (R Z7338 u24 24) u88 88),Z3302,Z3302⟩⟩,⟨⟨(R u76 Z544 76),(R (R Z4556 u38 38) u102 102),(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u29 Z1509 29),Z5378,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2587 49),(R (R Z6054 u24 24) u88 88),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3489,(R (R Z7676 u24 24) u88 88),Z3489,Z3489⟩⟩,⟨⟨Z933,Z4771,Z933,Z933⟩,⟨Z1821,Z5500,Z1821,Z1821⟩,⟨(R Z2781 u102 102),(R (R Z6486 u24 24) u88 88),(R Z2781 u102 102),(R Z2781 u102 102)⟩,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3830,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z986,Z4803,Z986,Z986⟩,⟨(R (R Z1866 u99 99) u108 108),Z5540,(R (R Z1866 u99 99) u108 108),(R (R Z1866 u99 99) u108 108)⟩,⟨(R Z2835 u127 127),Z6548,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R Z167 u12 12),Z4232,(R Z167 u12 12),(R Z167 u12 12)⟩,⟨(R Z1170 u24 24),Z5198,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R (R Z2240 u99 99) u108 108),Z5669,(R (R Z2240 u99 99) u108 108),(R (R Z2240 u99 99) u108 108)⟩,⟨Z3029,(R (R Z6977 u24 24) u88 88),Z3029,Z3029⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z4446,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1414,Z5299,Z1414,Z1414⟩,⟨(R u80 Z2481 80),(R (R Z5800 u38 38) u102 102),(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3325,(R (R Z7508 u24 24) u88 88),Z3325,Z3325⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R Z4604 u38 38) u102 102),(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R u93 Z1581 93),(R (R Z5422 u38 38) u102 102),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2653,Z6244,Z2653,Z2653⟩,⟨Z3575,(R Z7758 u64 64),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3882,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1018,Z4827,Z1018,Z1018⟩,⟨(R u103 (R Z2024 u99 99) 103),Z5570,(R u103 (R Z2024 u99 99) 103),(R u103 (R Z2024 u99 99) 103)⟩,⟨Z2880,(R (R Z6719 u24 24) u88 88),Z2880,Z2880⟩⟩,⟨⟨(R u65 Z221 65),Z4272,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u29 Z1260 29),(R (R Z5226 u38 38) u102 102),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u45 Z2297 45),Z5700,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u44 Z3072 44),(R (R Z7108 u24 24) u88 88),(R u44 Z3072 44),(R u44 Z3072 44)⟩⟩,⟨⟨(R u65 Z447 65),Z4494,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1474 29),Z5325,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u113 Z2517 113),Z5845,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3384,(R (R Z7587 u64 64) u92 92),Z3384,Z3384⟩⟩,⟨⟨(R u80 Z813 80),Z4664,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5451,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2673,Z6396,Z2673,Z2673⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4013 u38 38) u102 102),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u93 Z1076 93),Z4854,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u103 Z2066 103),Z5602,(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨(R u122 Z2975 122),(R (R (R Z6820 u24 24) u88 88) u99 99),(R u122 Z2975 122),(R u122 Z2975 122)⟩⟩,⟨⟨(R Z296 u102 102),(R (R Z4333 u38 38) u102 102),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R Z1332 u58 58),(R (R Z5249 u38 38) u102 102),(R Z1332 u58 58),(R Z1332 u58 58)⟩,⟨(R u109 Z2326 109),Z5733,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u122 Z3196 122),(R Z7256 u64 64),(R u122 Z3196 122),(R u122 Z3196 122)⟩⟩,⟨⟨Z512,Z4529,Z512,Z512⟩,⟨(R u93 Z1497 93),Z5353,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u122 (R u113 Z2553 113) 122),Z5980,(R u122 (R u113 Z2553 113) 122),(R u122 (R u113 Z2553 113) 122)⟩,⟨Z3452,(R (R (R Z7651 u24 24) u64 64) u88 88),Z3452,Z3452⟩⟩,⟨⟨Z906,Z4700,Z906,Z906⟩,⟨(R Z1760 u102 102),(R (R Z5476 u38 38) u102 102),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2734,(R (R Z6454 u24 24) u88 88),Z2734,Z2734⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4194,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1127,Z4883,Z1127,Z1127⟩,⟨Z2180,Z5643,Z2180,Z2180⟩,⟨(R u122 Z2994 122),Z6857,(R u122 Z2994 122),(R u122 Z2994 122)⟩⟩,⟨⟨(R u103 Z333 103),Z4400,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1381,Z5272,Z1381,Z1381⟩,⟨(R u63 (R u45 Z2394 45) 63),(R (R Z5756 u38 38) u102 102),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3306,(R (R Z7344 u92 92) u99 99),Z3306,Z3306⟩⟩,⟨⟨(R u76 Z548 76),Z4576,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u93 Z1530 93),(R (R Z5384 u38 38) u102 102),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2602 113),(R (R Z6124 u24 24) u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3500,(R (R (R Z7684 u24 24) u64 64) u88 88),Z3500,Z3500⟩⟩,⟨⟨Z942,(R (R Z4775 u38 38) u102 102),Z942,Z942⟩,⟨(R u44 Z1826 44),(R (R Z5512 u38 38) u102 102),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R Z2785 u102 102),(R Z6494 u92 92),(R Z2785 u102 102),(R Z2785 u102 102)⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3860,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z992,Z4810,Z992,Z992⟩,⟨(R Z1870 u108 108),Z5546,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2846,(R Z6570 u99 99),Z2846,Z2846⟩⟩,⟨⟨(R u76 Z178 76),Z4240,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1186,Z5203,Z1186,Z1186⟩,⟨(R u44 Z2245 44),(R (R Z5675 u38 38) u102 102),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3041,(R Z6992 u99 99),Z3041,Z3041⟩⟩,⟨⟨(R u80 Z384 80),Z4458,(R u80 Z384 80),(R u80 Z384 80)⟩,⟨Z1420,Z5305,Z1420,Z1420⟩,⟨(R u49 Z2505 49),(R (R Z5805 u38 38) u102 102),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3335,(R (R Z7521 u64 64) u92 92),Z3335,Z3335⟩⟩,⟨⟨(R (R Z746 u13 13) u16 16),(R (R Z4612 u38 38) u102 102),(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R u93 Z1593 93),Z5432,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2661,(R Z6252 u92 92),Z2661,Z2661⟩,⟨Z3589,(R (R Z7775 u64 64) u99 99),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3886,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1036 u88 88) u92 92),Z4833,(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨(R u103 (R Z2028 u99 99) 103),Z5578,(R u103 (R Z2028 u99 99) 103),(R u103 (R Z2028 u99 99) 103)⟩,⟨(R Z2889 u88 88),Z6766,(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨Z244,(R (R Z4280 u38 38) u102 102),Z244,Z244⟩,⟨(R u93 Z1286 93),Z5231,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2314 109),Z5711,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3083,(R (R Z7116 u24 24) u88 88),Z3083,Z3083⟩⟩,⟨⟨(R u14 Z466 14),Z4502,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R u93 Z1485 93),Z5330,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2522,Z5853,Z2522,Z2522⟩,⟨Z3393,(R Z7622 u64 64),Z3393,Z3393⟩⟩,⟨⟨(R u80 (R Z827 u78 78) 80),Z4676,(R u80 (R Z827 u78 78) 80),(R u80 (R Z827 u78 78) 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5457,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2677,(R Z6406 u92 92),Z2677,Z2677⟩,Z3637⟩⟩,⟨⟨⟨Z88,Z4022,Z88,Z88⟩,⟨(R u93 Z1088 93),Z4861,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z2083,Z5606,Z2083,Z2083⟩,⟨(R u122 Z2982 122),(R (R Z6825 u24 24) u88 88),(R u122 Z2982 122),(R u122 Z2982 122)⟩⟩,⟨⟨Z300,Z4358,Z300,Z300⟩,⟨(R u122 Z1351 122),Z5254,(R u122 Z1351 122),(R u122 Z1351 122)⟩,⟨(R u45 Z2332 45),Z5738,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u122 Z3201 122),(R (R Z7320 u24 24) u88 88),(R u122 Z3201 122),(R u122 Z3201 122)⟩⟩,⟨⟨(R Z534 u12 12),Z4534,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u29 Z1501 29),Z5359,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u122 (R u113 Z2557 113) 122),Z5992,(R u122 (R u113 Z2557 113) 122),(R u122 (R u113 Z2557 113) 122)⟩,⟨Z3458,(R (R (R Z7656 u24 24) u88 88) u99 99),Z3458,Z3458⟩⟩,⟨⟨Z922,Z4712,Z922,Z922⟩,⟨(R Z1786 u39 39),Z5488,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R Z2760 u38 38),(R (R Z6462 u24 24) u88 88),(R Z2760 u38 38),(R Z2760 u38 38)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4206,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1140,Z4887,Z1140,Z1140⟩,⟨(R u44 Z2192 44),Z5650,(R u44 Z2192 44),(R u44 Z2192 44)⟩,⟨(R u122 Z2998 122),(R (R Z6905 u24 24) u88 88),(R u122 Z2998 122),(R u122 Z2998 122)⟩⟩,⟨⟨(R u103 Z342 103),Z4406,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1400,(R (R Z5278 u38 38) u102 102),Z1400,Z1400⟩,⟨(R u109 (R u103 Z2410 103) 109),Z5768,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨(R Z3311 u127 127),(R Z7362 u99 99),(R Z3311 u127 127),(R Z3311 u127 127)⟩⟩,⟨⟨Z564,Z4583,Z564,Z564⟩,⟨Z1553,(R (R Z5388 u38 38) u102 102),Z1553,Z1553⟩,⟨(R u113 Z2614 113),Z6182,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3512,(R (R Z7696 u64 64) u92 92),Z3512,Z3512⟩⟩,⟨⟨Z967,Z4782,Z967,Z967⟩,⟨Z1830,Z5522,Z1830,Z1830⟩,⟨(R u63 Z2792 63),(R Z6502 u92 92),(R u63 Z2792 63),(R u63 Z2792 63)⟩,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3799,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z972,(R (R Z4790 u38 38) u102 102),Z972,Z972⟩,⟨(R u44 Z1836 44),Z5529,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u103 Z2816 103),(R (R Z6530 u64 64) u92 92),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z153,(R (R Z4218 u38 38) u102 102),Z153,Z153⟩,⟨Z1146,Z4899,Z1146,Z1146⟩,⟨Z2208,Z5659,Z2208,Z2208⟩,⟨(R u63 Z3006 63),(R (R Z6959 u24 24) u88 88),(R u63 Z3006 63),(R u63 Z3006 63)⟩⟩,⟨⟨Z353,Z4422,Z353,Z353⟩,⟨Z1406,(R (R Z5283 u38 38) u102 102),Z1406,Z1406⟩,⟨(R u44 Z2440 44),Z5777,(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨Z3316,Z7496,Z3316,Z3316⟩⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),(R (R Z4597 u38 38) u102 102),(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨(R u29 Z1564 29),Z5405,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2646,(R Z6192 u92 92),Z2646,Z2646⟩,⟨Z3531,(R (R Z7722 u64 64) u92 92),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3874,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1003,Z4816,Z1003,Z1003⟩,⟨(R u103 Z2006 103),(R (R Z5554 u38 38) u102 102),(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨Z2867,(R Z6588 u99 99),Z2867,Z2867⟩⟩,⟨⟨(R u76 Z184 76),Z4247,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨(R Z1196 u88 88),Z5211,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u44 Z2254 44),Z5689,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3049,(R Z7015 u64 64),Z3049,Z3049⟩⟩,⟨⟨(R u80 Z394 80),Z4476,(R u80 Z394 80),(R u80 Z394 80)⟩,⟨Z1431,Z5315,Z1431,Z1431⟩,⟨(R u113 Z2510 113),(R (R Z5812 u38 38) u102 102),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3351,(R (R Z7568 u24 24) u88 88),Z3351,Z3351⟩⟩,⟨⟨(R u80 Z756 80),Z4650,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5440,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨Z2666,Z6288,Z2666,Z2666⟩,⟨Z3613,(R Z7811 u64 64),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3990,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1041 u88 88) u92 92),Z4842,(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z2049,(R (R Z5589 u38 38) u102 102),Z2049,Z2049⟩,⟨(R u122 (R u113 Z2921 113) 122),(R Z6805 u64 64),(R u122 (R u113 Z2921 113) 122),(R u122 (R u113 Z2921 113) 122)⟩⟩,⟨⟨(R u14 Z261 14),Z4298,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨Z1304,(R (R Z5238 u38 38) u102 102),Z1304,Z1304⟩,⟨(R u109 Z2319 109),(R (R Z5718 u38 38) u102 102),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7203 u24 24) u88 88),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u76 Z488 76),(R (R Z4517 u38 38) u102 102),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u93 Z1490 93),Z5338,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2529 49),Z5863,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3417,(R (R (R Z7638 u24 24) u88 88) u92 92),Z3417,Z3417⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4684,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1735 u38 38),Z5462,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u49 Z2694 49),(R Z6416 u99 99),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3645⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4038,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1105,Z4866,Z1105,Z1105⟩,⟨(R u109 Z2128 109),(R (R Z5619 u38 38) u102 102),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u122 Z2987 122),(R Z6839 u99 99),(R u122 Z2987 122),(R u122 Z2987 122)⟩⟩,⟨⟨Z308,Z4378,Z308,Z308⟩,⟨Z1363,Z5261,Z1363,Z1363⟩,⟨(R u109 Z2356 109),Z5744,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R (R Z7334 u24 24) u88 88) u99 99),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u76 Z541 76),Z4546,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u29 (R u14 Z1506 14) 29),(R (R Z5373 u38 38) u102 102),(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u49 Z2578 49),Z6016,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3465,(R (R Z7665 u24 24) u88 88),Z3465,Z3465⟩⟩,⟨⟨Z930,Z4724,Z930,Z930⟩,⟨Z1818,Z5496,Z1818,Z1818⟩,⟨Z2773,(R (R Z6476 u24 24) u88 88),Z2773,Z2773⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3825,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z983,Z4800,Z983,Z983⟩,⟨Z1860,Z5536,Z1860,Z1860⟩,⟨(R u103 Z2823 103),Z6538,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z164,Z4227,Z164,Z164⟩,⟨Z1164,Z5195,Z1164,Z1164⟩,⟨(R (R Z2237 u99 99) u108 108),Z5666,(R (R Z2237 u99 99) u108 108),(R (R Z2237 u99 99) u108 108)⟩,⟨(R u63 Z3018 63),(R (R (R Z6973 u24 24) u88 88) u99 99),(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨Z366,(R (R Z4433 u38 38) u102 102),Z366,Z366⟩,⟨(R Z1410 u92 92),Z5295,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u80 Z2471 80),(R (R Z5797 u38 38) u102 102),(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3321,(R (R (R Z7503 u24 24) u88 88) u99 99),Z3321,Z3321⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R Z4601 u38 38) u102 102),(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5410,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨Z2650,Z6228,Z2650,Z2650⟩,⟨Z3566,(R Z7739 u99 99),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3879,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1010 u24 24),Z4823,(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨(R u103 Z2013 103),Z5566,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2874,Z6668,Z2874,Z2874⟩⟩,⟨⟨Z190,Z4258,Z190,Z190⟩,⟨Z1200,Z5217,Z1200,Z1200⟩,⟨(R u44 (R Z2266 u12 12) 44),Z5694,(R u44 (R Z2266 u12 12) 44),(R u44 (R Z2266 u12 12) 44)⟩,⟨(R u44 Z3060 44),(R (R Z7083 u24 24) u88 88),(R u44 Z3060 44),(R u44 Z3060 44)⟩⟩,⟨⟨(R u65 Z434 65),Z4490,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1468 29),Z5320,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u113 Z2514 113),Z5841,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3359,(R (R Z7576 u24 24) u88 88),Z3359,Z3359⟩⟩,⟨⟨(R u80 (R u76 Z808 76) 80),Z4660,(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,⟨(R u80 Z1642 80),(R (R Z5445 u38 38) u102 102),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨Z2670,(R Z6360 u92 92),Z2670,Z2670⟩,Z3617⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4006,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u29 Z1051 29),Z4847,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R u103 Z2062 103),Z5598,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R u113 Z2934 113),(R Z6817 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z285,Z4322,Z285,Z285⟩,⟨Z1315,Z5245,Z1315,Z1315⟩,⟨(R u109 Z2323 109),(R (R Z5722 u38 38) u102 102),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R (R Z3182 u61 61) u64 64),(R (R Z7230 u24 24) u88 88),(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨(R u76 Z500 76),Z4525,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u93 Z1494 93),Z5347,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u122 (R u113 Z2550 113) 122),Z5956,(R u122 (R u113 Z2550 113) 122),(R u122 (R u113 Z2550 113) 122)⟩,⟨Z3427,(R (R (R Z7643 u24 24) u88 88) u99 99),Z3427,Z3427⟩⟩,⟨⟨Z883,Z4694,Z883,Z883⟩,⟨Z1753,Z5470,Z1753,Z1753⟩,⟨(R u113 Z2719 113),Z6444,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3663⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4044,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1118 u24 24),(R (R Z4872 u38 38) u102 102),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R u122 Z2170 122),(R (R Z5623 u38 38) u102 102),(R u122 Z2170 122),(R u122 Z2170 122)⟩,⟨(R u122 Z2991 122),(R Z6848 u99 99),(R u122 Z2991 122),(R u122 Z2991 122)⟩⟩,⟨⟨Z329,(R (R Z4388 u38 38) u102 102),Z329,Z329⟩,⟨Z1374,(R (R Z5268 u38 38) u102 102),Z1374,Z1374⟩,⟨(R u45 Z2383 45),Z5750,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3303,(R (R Z7339 u24 24) u88 88),Z3303,Z3303⟩⟩,⟨⟨(R u76 Z545 76),Z4562,(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u29 (R u14 Z1510 14) 29),Z5379,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u49 Z2589 49),(R (R Z6056 u24 24) u88 88),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3495,(R (R (R Z7677 u24 24) u64 64) u88 88),Z3495,Z3495⟩⟩,⟨⟨Z934,Z4772,Z934,Z934⟩,⟨Z1822,Z5501,Z1822,Z1822⟩,⟨Z2782,(R (R Z6488 u24 24) u88 88),Z2782,Z2782⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3854,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z988,(R (R Z4804 u38 38) u102 102),Z988,Z988⟩,⟨(R Z1867 u99 99),(R (R Z5542 u38 38) u102 102),(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨Z2840,Z6564,Z2840,Z2840⟩⟩,⟨⟨(R u76 Z172 76),Z4233,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨(R Z1171 u24 24),(R (R Z5199 u38 38) u102 102),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R Z2241 u99 99),Z5670,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3033,(R (R Z6980 u24 24) u88 88),Z3033,Z3033⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z4447,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1415,Z5300,Z1415,Z1415⟩,⟨(R Z2482 u108 108),(R (R Z5802 u38 38) u102 102),(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3327,(R (R Z7510 u24 24) u88 88),Z3327,Z3327⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),(R (R Z4606 u38 38) u102 102),(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨(R u93 Z1582 93),Z5424,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2654,(R (R Z6246 u24 24) u88 88),Z2654,Z2654⟩,⟨Z3581,(R Z7768 u64 64),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3883,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1019,Z4828,Z1019,Z1019⟩,⟨(R u103 (R Z2025 u99 99) 103),Z5572,(R u103 (R Z2025 u99 99) 103),(R u103 (R Z2025 u99 99) 103)⟩,⟨Z2883,(R (R Z6736 u24 24) u88 88),Z2883,Z2883⟩⟩,⟨⟨(R u65 Z227 65),Z4274,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u29 Z1261 29),Z5228,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u45 Z2298 45),Z5702,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R (R Z3074 u58 58) u64 64),(R (R (R Z7109 u24 24) u88 88) u99 99),(R (R Z3074 u58 58) u64 64),(R (R Z3074 u58 58) u64 64)⟩⟩,⟨⟨Z455,Z4496,Z455,Z455⟩,⟨(R u29 Z1477 29),Z5327,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 Z2518 113),Z5847,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3385,(R Z7596 u64 64),Z3385,Z3385⟩⟩,⟨⟨(R u80 (R u76 Z820 76) 80),Z4665,(R u80 (R u76 Z820 76) 80),(R u80 (R u76 Z820 76) 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5452,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2674,(R Z6398 u64 64),Z2674,Z2674⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4014 u38 38) u102 102),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u93 Z1077 93),Z4856,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2073,Z5603,Z2073,Z2073⟩,⟨(R u122 Z2976 122),(R (R Z6821 u24 24) u88 88),(R u122 Z2976 122),(R u122 Z2976 122)⟩⟩,⟨⟨(R (R Z297 u78 78) u102 102),(R (R Z4334 u38 38) u102 102),(R (R Z297 u78 78) u102 102),(R (R Z297 u78 78) u102 102)⟩,⟨Z1341,Z5251,Z1341,Z1341⟩,⟨(R u109 Z2328 109),Z5734,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u122 Z3197 122),(R (R Z7264 u64 64) u99 99),(R u122 Z3197 122),(R u122 Z3197 122)⟩⟩,⟨⟨Z524,Z4530,Z524,Z524⟩,⟨(R u93 Z1498 93),(R (R Z5354 u38 38) u102 102),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2554 113),(R (R Z5982 u24 24) u88 88),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3454,(R (R (R Z7652 u24 24) u88 88) u99 99),Z3454,Z3454⟩⟩,⟨⟨Z907,Z4701,Z907,Z907⟩,⟨(R Z1761 u102 102),(R (R Z5477 u38 38) u102 102),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2745,(R (R Z6456 u24 24) u88 88),Z2745,Z2745⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4200,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1128,Z4884,Z1128,Z1128⟩,⟨(R u122 Z2182 122),Z5644,(R u122 Z2182 122),(R u122 Z2182 122)⟩,⟨(R u122 Z2995 122),(R Z6862 u64 64),(R u122 Z2995 122),(R u122 Z2995 122)⟩⟩,⟨⟨Z334,Z4401,Z334,Z334⟩,⟨Z1382,Z5273,Z1382,Z1382⟩,⟨(R u45 Z2395 45),(R (R Z5757 u38 38) u102 102),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3307,(R Z7353 u99 99),Z3307,Z3307⟩⟩,⟨⟨Z554,Z4578,Z554,Z554⟩,⟨(R u93 Z1531 93),(R (R Z5385 u38 38) u102 102),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2603 113),(R Z6126 u92 92),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3503,(R (R (R Z7687 u24 24) u64 64) u88 88),Z3503,Z3503⟩⟩,⟨⟨Z957,Z4777,Z957,Z957⟩,⟨(R u44 Z1827 44),Z5516,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R Z2786 u102 102),(R Z6496 u92 92),(R Z2786 u102 102),(R Z2786 u102 102)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3861,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z993,Z4811,Z993,Z993⟩,⟨(R (R Z1894 u38 38) u39 39),Z5548,(R (R Z1894 u38 38) u39 39),(R (R Z1894 u38 38) u39 39)⟩,⟨Z2852,(R Z6572 u99 99),Z2852,Z2852⟩⟩,⟨⟨Z179,Z4242,Z179,Z179⟩,⟨Z1190,Z5204,Z1190,Z1190⟩,⟨(R u44 Z2247 44),(R (R Z5676 u38 38) u102 102),(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3045,Z6993,Z3045,Z3045⟩⟩,⟨⟨Z386,Z4460,Z386,Z386⟩,⟨Z1422,Z5307,Z1422,Z1422⟩,⟨(R u113 Z2506 113),(R (R Z5807 u38 38) u102 102),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3337,(R Z7530 u64 64),Z3337,Z3337⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),(R (R Z4613 u38 38) u102 102),(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R Z1604 u127 127),Z5433,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2662,Z6256,Z2662,Z2662⟩,⟨Z3591,(R (R Z7786 u64 64) u99 99),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3982,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1037 u88 88) u92 92),Z4835,(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨(R u103 (R Z2029 u99 99) 103),Z5579,(R u103 (R Z2029 u99 99) 103),(R u103 (R Z2029 u99 99) 103)⟩,⟨(R Z2890 u88 88),(R Z6770 u99 99),(R Z2890 u88 88),(R Z2890 u88 88)⟩⟩,⟨⟨Z247,Z4286,Z247,Z247⟩,⟨(R u93 Z1287 93),Z5232,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2315 109),Z5712,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u122 Z3089 122),(R (R (R Z7117 u24 24) u64 64) u88 88),(R u122 Z3089 122),(R u122 Z3089 122)⟩⟩,⟨⟨(R u14 Z476 14),Z4504,(R u14 Z476 14),(R u14 Z476 14)⟩,⟨(R u93 Z1486 93),(R (R Z5331 u38 38) u102 102),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 Z2523 49),Z5854,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3395,(R (R (R Z7633 u24 24) u88 88) u92 92),Z3395,Z3395⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4680,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5458,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2678,(R Z6408 u92 92),Z2678,Z2678⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4024,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1091,Z4862,Z1091,Z1091⟩,⟨(R u109 Z2110 109),(R (R Z5608 u38 38) u102 102),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u122 Z2983 122),(R (R Z6827 u24 24) u88 88),(R u122 Z2983 122),(R u122 Z2983 122)⟩⟩,⟨⟨Z302,Z4360,Z302,Z302⟩,⟨(R u122 Z1353 122),Z5255,(R u122 Z1353 122),(R u122 Z1353 122)⟩,⟨(R u45 (R u14 Z2333 14) 45),Z5739,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3208,(R Z7323 u99 99),Z3208,Z3208⟩⟩,⟨⟨(R Z535 u12 12),Z4535,(R Z535 u12 12),(R Z535 u12 12)⟩,⟨(R u29 Z1502 29),Z5361,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2558 113),(R Z5996 u99 99),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3460,(R (R (R Z7658 u24 24) u88 88) u99 99),Z3460,Z3460⟩⟩,⟨⟨Z923,Z4715,Z923,Z923⟩,⟨(R Z1787 u39 39),Z5489,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2762,(R (R Z6464 u24 24) u88 88),Z2762,Z2762⟩,Z3726⟩⟩,⟨⟨⟨(R Z139 u99 99),Z4210,(R Z139 u99 99),(R Z139 u99 99)⟩,⟨(R Z1142 u88 88),Z4891,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u44 Z2197 44),(R (R Z5654 u38 38) u102 102),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z2999,(R Z6916 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R u103 Z344 103),Z4408,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1401,(R (R Z5279 u38 38) u102 102),Z1401,Z1401⟩,⟨(R u109 (R u103 Z2419 103) 109),Z5770,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨(R Z3312 u127 127),(R (R Z7369 u64 64) u99 99),(R Z3312 u127 127),(R Z3312 u127 127)⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z4584,(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u29 Z1554 29),Z5397,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2616 113),Z6184,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3524,(R (R (R Z7704 u64 64) u92 92) u99 99),Z3524,Z3524⟩⟩,⟨⟨Z968,Z4785,Z968,Z968⟩,⟨(R u44 Z1832 44),(R (R Z5523 u38 38) u102 102),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u63 Z2796 63),(R Z6512 u92 92),(R u63 Z2796 63),(R u63 Z2796 63)⟩,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3816,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z979,Z4792,Z979,Z979⟩,⟨(R u44 Z1838 44),Z5530,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z2817,(R (R Z6532 u64 64) u92 92),Z2817,Z2817⟩⟩,⟨⟨Z154,(R (R Z4219 u38 38) u102 102),Z154,Z154⟩,⟨(R Z1147 u88 88),Z4901,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2209,Z5660,Z2209,Z2209⟩,⟨Z3009,(R Z6970 u64 64),Z3009,Z3009⟩⟩,⟨⟨Z354,Z4424,Z354,Z354⟩,⟨(R Z1407 u92 92),Z5292,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R (R Z2459 u16 16) u64 64),Z5783,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3317,(R Z7500 u64 64),Z3317,Z3317⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4598 u38 38) u102 102),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1565 29),Z5406,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2647,Z6196,Z2647,Z2647⟩,⟨Z3536,(R (R Z7729 u64 64) u92 92),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3875,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1004,(R (R Z4817 u38 38) u102 102),Z1004,Z1004⟩,⟨(R u103 Z2007 103),(R (R Z5555 u38 38) u102 102),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2868,(R Z6596 u99 99),Z2868,Z2868⟩⟩,⟨⟨(R u76 Z185 76),Z4248,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R Z1197 u88 88),Z5212,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u44 Z2256 44),Z5690,(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨(R Z3050 u127 127),(R Z7026 u64 64),(R Z3050 u127 127),(R Z3050 u127 127)⟩⟩,⟨⟨(R u80 Z397 80),(R (R Z4478 u38 38) u102 102),(R u80 Z397 80),(R u80 Z397 80)⟩,⟨(R Z1434 u12 12),Z5316,(R Z1434 u12 12),(R Z1434 u12 12)⟩,⟨(R u113 Z2511 113),(R (R Z5814 u38 38) u102 102),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3352,(R (R (R Z7569 u24 24) u88 88) u99 99),Z3352,Z3352⟩⟩,⟨⟨(R u80 Z757 80),Z4651,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5441,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨Z2667,Z6352,Z2667,Z2667⟩,⟨Z3614,(R Z7817 u64 64),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3994,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1042,Z4843,Z1042,Z1042⟩,⟨Z2050,Z5593,Z2050,Z2050⟩,⟨(R u122 (R u113 Z2927 113) 122),(R (R Z6806 u24 24) u88 88),(R u122 (R u113 Z2927 113) 122),(R u122 (R u113 Z2927 113) 122)⟩⟩,⟨⟨(R u14 Z264 14),Z4304,(R u14 Z264 14),(R u14 Z264 14)⟩,⟨Z1307,Z5240,Z1307,Z1307⟩,⟨(R u109 Z2320 109),(R (R Z5719 u38 38) u102 102),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3158,(R (R Z7215 u24 24) u88 88),Z3158,Z3158⟩⟩,⟨⟨(R u76 Z489 76),(R (R Z4518 u38 38) u102 102),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u93 Z1491 93),Z5340,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2532 49),Z5864,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3422,(R (R (R Z7639 u24 24) u88 88) u92 92),Z3422,Z3422⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4686,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1736,(R (R Z5464 u38 38) u102 102),Z1736,Z1736⟩,⟨(R u113 Z2708 113),Z6428,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3647⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4041,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1114,(R (R Z4869 u38 38) u102 102),Z1114,Z1114⟩,⟨Z2133,(R (R Z5620 u38 38) u102 102),Z2133,Z2133⟩,⟨(R u122 Z2988 122),Z6840,(R u122 Z2988 122),(R u122 Z2988 122)⟩⟩,⟨⟨Z314,Z4380,Z314,Z314⟩,⟨Z1368,Z5263,Z1368,Z1368⟩,⟨(R u109 Z2358 109),Z5745,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u63 (R Z3237 u61 61) 63),(R (R Z7335 u24 24) u88 88),(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨(R u76 Z542 76),Z4548,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u29 Z1507 29),Z5375,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2579 49),Z6024,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3467,(R (R (R Z7666 u24 24) u64 64) u88 88),Z3467,Z3467⟩⟩,⟨⟨Z931,Z4768,Z931,Z931⟩,⟨Z1819,Z5497,Z1819,Z1819⟩,⟨Z2775,(R (R Z6478 u24 24) u88 88),Z2775,Z2775⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3826,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z984,Z4801,Z984,Z984⟩,⟨Z1863,Z5537,Z1863,Z1863⟩,⟨(R u103 Z2829 103),Z6540,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R Z165 u12 12),Z4228,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1167,Z5196,Z1167,Z1167⟩,⟨(R Z2238 u108 108),Z5667,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3023,(R (R Z6974 u24 24) u88 88),Z3023,Z3023⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R (R Z4434 u38 38) u102 102),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R Z1411 u92 92),Z5296,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u80 Z2476 80),(R (R Z5798 u38 38) u102 102),(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3323,(R (R Z7504 u24 24) u88 88),Z3323,Z3323⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R Z4602 u38 38) u102 102),(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R u63 (R u29 Z1569 29) 63),Z5415,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨Z2651,(R Z6230 u64 64),Z2651,Z2651⟩,⟨Z3572,(R (R Z7740 u64 64) u99 99),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z35,Z3880,Z35,Z35⟩,⟨(R Z1011 u24 24),Z4824,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨(R u103 Z2019 103),Z5567,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2877,(R Z6672 u64 64),Z2877,Z2877⟩⟩,⟨⟨(R u1 Z195 1),Z4266,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1254,Z5219,Z1254,Z1254⟩,⟨(R u44 (R Z2267 u12 12) 44),Z5698,(R u44 (R Z2267 u12 12) 44),(R u44 (R Z2267 u12 12) 44)⟩,⟨Z3061,(R (R Z7095 u24 24) u88 88),Z3061,Z3061⟩⟩,⟨⟨(R u65 Z440 65),Z4491,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1470 29),Z5322,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u113 Z2515 113),Z5843,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3372,(R (R (R Z7577 u24 24) u64 64) u88 88),Z3372,Z3372⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),Z4662,(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨(R u80 Z1648 80),Z5447,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨Z2671,(R Z6366 u99 99),Z2671,Z2671⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4010,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1065,(R (R Z4850 u38 38) u102 102),Z1065,Z1065⟩,⟨(R u103 Z2063 103),(R (R Z5599 u38 38) u102 102),(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨(R u113 Z2939 113),(R (R (R Z6818 u24 24) u88 88) u92 92),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z294 u78 78),Z4325,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1321,Z5247,Z1321,Z1321⟩,⟨(R u109 Z2324 109),(R (R Z5723 u38 38) u102 102),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R (R Z3183 u58 58) u61 61),(R (R (R Z7237 u24 24) u64 64) u88 88),(R (R Z3183 u58 58) u61 61),(R (R Z3183 u58 58) u61 61)⟩⟩,⟨⟨(R u76 Z501 76),Z4526,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u93 Z1495 93),Z5350,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2551 113),Z5964,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3430,(R (R Z7644 u24 24) u88 88),Z3430,Z3430⟩⟩,⟨⟨Z894,Z4696,Z894,Z894⟩,⟨Z1754,(R (R Z5474 u38 38) u102 102),Z1754,Z1754⟩,⟨(R u113 Z2720 113),(R (R (R Z6450 u24 24) u88 88) u92 92),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3665⟩⟩,⟨⟨⟨Z113,Z4190,Z113,Z113⟩,⟨(R Z1119 u24 24),(R (R Z4873 u38 38) u102 102),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z2171,Z5634,Z2171,Z2171⟩,⟨(R u122 Z2992 122),(R Z6850 u99 99),(R u122 Z2992 122),(R u122 Z2992 122)⟩⟩,⟨⟨(R u103 Z330 103),Z4396,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1376,Z5270,Z1376,Z1376⟩,⟨(R u63 (R u45 Z2385 45) 63),(R (R Z5754 u38 38) u102 102),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3304,(R (R Z7341 u24 24) u88 88),Z3304,Z3304⟩⟩,⟨⟨(R u76 Z546 76),Z4564,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u93 Z1527 93),Z5380,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2590 49),(R Z6058 u92 92),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3496,(R (R (R Z7681 u24 24) u64 64) u88 88),Z3496,Z3496⟩⟩,⟨⟨Z936,Z4773,Z936,Z936⟩,⟨(R u44 Z1823 44),Z5504,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R Z2783 u102 102),(R (R (R Z6490 u24 24) u64 64) u88 88),(R Z2783 u102 102),(R Z2783 u102 102)⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3857,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z989,Z4806,Z989,Z989⟩,⟨(R (R Z1868 u99 99) u108 108),Z5544,(R (R Z1868 u99 99) u108 108),(R (R Z1868 u99 99) u108 108)⟩,⟨Z2841,(R Z6566 u64 64),Z2841,Z2841⟩⟩,⟨⟨(R u76 Z175 76),Z4236,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨(R Z1172 u24 24),Z5201,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u44 Z2243 44),(R (R Z5673 u38 38) u102 102),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3034,(R (R (R Z6981 u24 24) u64 64) u88 88),Z3034,Z3034⟩⟩,⟨⟨Z380,Z4450,Z380,Z380⟩,⟨Z1417,Z5303,Z1417,Z1417⟩,⟨(R u49 Z2490 49),(R (R Z5803 u38 38) u102 102),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3328,(R (R (R Z7511 u24 24) u64 64) u88 88),Z3328,Z3328⟩⟩,⟨⟨Z724,(R (R Z4608 u38 38) u102 102),Z724,Z724⟩,⟨(R u93 Z1590 93),Z5426,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2659,(R (R Z6248 u24 24) u88 88),Z2659,Z2659⟩,⟨Z3582,(R Z7770 u99 99),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3884,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1025,(R (R Z4829 u38 38) u102 102),Z1025,Z1025⟩,⟨(R u103 (R Z2026 u99 99) 103),Z5575,(R u103 (R Z2026 u99 99) 103),(R u103 (R Z2026 u99 99) 103)⟩,⟨Z2887,(R (R Z6752 u24 24) u88 88),Z2887,Z2887⟩⟩,⟨⟨(R u65 Z232 65),Z4276,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1278,Z5229,Z1278,Z1278⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R Z5708 u38 38) u102 102),(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R u45 (R Z2312 u13 13) 45) u61 61)⟩,⟨(R u122 Z3079 122),(R (R Z7110 u24 24) u88 88),(R u122 Z3079 122),(R u122 Z3079 122)⟩⟩,⟨⟨Z459,Z4498,Z459,Z459⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z5328,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R u113 Z2519 113),Z5848,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3390,(R (R Z7604 u64 64) u99 99),Z3390,Z3390⟩⟩,⟨⟨(R u80 (R u76 Z821 76) 80),Z4666,(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5454,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2675,(R (R Z6402 u24 24) u88 88),Z2675,Z2675⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4016 u38 38) u102 102),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u93 Z1082 93),Z4857,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z2075,Z5604,Z2075,Z2075⟩,⟨(R u122 Z2978 122),(R (R Z6823 u24 24) u88 88),(R u122 Z2978 122),(R u122 Z2978 122)⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),(R (R Z4336 u38 38) u102 102),(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨(R u122 Z1342 122),Z5252,(R u122 Z1342 122),(R u122 Z1342 122)⟩,⟨Z2329,Z5735,Z2329,Z2329⟩,⟨Z3198,(R Z7271 u64 64),Z3198,Z3198⟩⟩,⟨⟨Z530,Z4532,Z530,Z530⟩,⟨(R u93 Z1499 93),Z5356,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2555 113),(R (R Z5984 u24 24) u88 88),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3455,(R (R (R Z7654 u24 24) u88 88) u99 99),Z3455,Z3455⟩⟩,⟨⟨Z920,Z4702,Z920,Z920⟩,⟨Z1762,(R (R Z5478 u38 38) u102 102),Z1762,Z1762⟩,⟨Z2749,(R (R (R Z6458 u24 24) u88 88) u99 99),Z2749,Z2749⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4202,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1138,Z4885,Z1138,Z1138⟩,⟨(R Z2184 u108 108),Z5645,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u122 Z2996 122),(R Z6873 u64 64),(R u122 Z2996 122),(R u122 Z2996 122)⟩⟩,⟨⟨(R u103 Z336 103),Z4402,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1383,Z5274,Z1383,Z1383⟩,⟨(R u63 (R u45 Z2398 45) 63),(R (R Z5758 u38 38) u102 102),(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3308,Z7360,Z3308,Z3308⟩⟩,⟨⟨Z555,Z4580,Z555,Z555⟩,⟨(R u93 Z1533 93),(R (R Z5386 u38 38) u102 102),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2605 113),(R Z6136 u99 99),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3505,(R Z7689 u92 92),Z3505,Z3505⟩⟩,⟨⟨Z959,Z4780,Z959,Z959⟩,⟨Z1828,Z5519,Z1828,Z1828⟩,⟨Z2787,(R (R Z6498 u92 92) u99 99),Z2787,Z2787⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3866,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z997,Z4813,Z997,Z997⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5549,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R (R Z2864 u24 24) u64 64),(R Z6578 u99 99),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨Z180,Z4243,Z180,Z180⟩,⟨Z1191,Z5205,Z1191,Z1191⟩,⟨(R u44 Z2248 44),(R (R Z5677 u38 38) u102 102),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R Z3046 u127 127),Z6995,(R Z3046 u127 127),(R Z3046 u127 127)⟩⟩,⟨⟨(R u80 Z388 80),Z4463,(R u80 Z388 80),(R u80 Z388 80)⟩,⟨Z1424,Z5308,Z1424,Z1424⟩,⟨(R u113 Z2507 113),(R (R Z5808 u38 38) u102 102),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3339,(R (R Z7538 u64 64) u99 99),Z3339,Z3339⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),(R (R Z4614 u38 38) u102 102),(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨Z1606,(R (R Z5434 u38 38) u102 102),Z1606,Z1606⟩,⟨Z2663,(R Z6260 u99 99),Z2663,Z2663⟩,⟨Z3594,(R (R Z7796 u64 64) u99 99),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3984,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1038 u88 88),Z4836,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z2030,Z5584,Z2030,Z2030⟩,⟨(R Z2891 u88 88),(R Z6778 u64 64),(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨(R u14 Z249 14),Z4288,(R u14 Z249 14),(R u14 Z249 14)⟩,⟨(R u93 Z1292 93),Z5235,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2316 109),Z5713,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R (R Z3103 u92 92) u108 108),(R Z7122 u92 92),(R (R Z3103 u92 92) u108 108),(R (R Z3103 u92 92) u108 108)⟩⟩,⟨⟨(R u14 Z477 14),Z4506,(R u14 Z477 14),(R u14 Z477 14)⟩,⟨(R u93 Z1487 93),Z5333,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u49 Z2525 49),Z5855,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3399,(R (R (R (R Z7634 u24 24) u88 88) u92 92) u99 99),Z3399,Z3399⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4681,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5459,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2679,Z6410,Z2679,Z2679⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4028,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1095,Z4863,Z1095,Z1095⟩,⟨(R u109 Z2116 109),Z5611,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u122 Z2984 122),(R (R (R Z6828 u24 24) u64 64) u88 88),(R u122 Z2984 122),(R u122 Z2984 122)⟩⟩,⟨⟨Z303,Z4361,Z303,Z303⟩,⟨(R Z1354 u92 92),Z5256,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u45 Z2335 45),Z5740,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7331 u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z536 u12 12),Z4536,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u29 (R u14 Z1503 14) 29),(R (R Z5364 u38 38) u102 102),(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨Z2575,Z6000,Z2575,Z2575⟩,⟨Z3462,(R (R (R (R Z7659 u24 24) u64 64) u88 88) u99 99),Z3462,Z3462⟩⟩,⟨⟨Z924,Z4716,Z924,Z924⟩,⟨(R Z1788 u39 39),Z5491,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2764,(R (R Z6470 u24 24) u88 88),Z2764,Z2764⟩,Z3729⟩⟩,⟨⟨⟨Z141,Z4212,Z141,Z141⟩,⟨(R Z1143 u88 88),Z4895,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u44 Z2198 44),Z5656,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u63 Z3000 63),(R (R Z6920 u24 24) u88 88),(R u63 Z3000 63),(R u63 Z3000 63)⟩⟩,⟨⟨(R u103 Z345 103),Z4410,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1402,(R (R Z5280 u38 38) u102 102),Z1402,Z1402⟩,⟨(R u109 Z2421 109),Z5772,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R Z3313 u127 127),Z7375,(R Z3313 u127 127),(R Z3313 u127 127)⟩⟩,⟨⟨(R u76 Z593 76),(R (R Z4594 u38 38) u102 102),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u29 Z1555 29),Z5398,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R Z2626 u99 99),(R (R Z6186 u24 24) u88 88),(R Z2626 u99 99),(R Z2626 u99 99)⟩,⟨Z3525,(R Z7706 u92 92),Z3525,Z3525⟩⟩,⟨⟨Z969,Z4787,Z969,Z969⟩,⟨(R u44 Z1833 44),Z5525,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u63 Z2802 63),(R Z6516 u92 92),(R u63 Z2802 63),(R u63 Z2802 63)⟩,Z3783⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37458 ok37458)
