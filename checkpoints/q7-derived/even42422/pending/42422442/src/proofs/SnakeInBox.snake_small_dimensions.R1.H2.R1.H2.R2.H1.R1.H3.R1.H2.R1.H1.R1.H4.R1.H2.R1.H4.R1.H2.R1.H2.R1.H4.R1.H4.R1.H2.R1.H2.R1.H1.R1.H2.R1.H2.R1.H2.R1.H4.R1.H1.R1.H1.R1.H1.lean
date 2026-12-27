import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1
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
private def s33796 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309861) (lf 57349) (lf 57349)) (node (lf 1400995) (lf 7822230214356251344912) (lf 1400995) (lf 1400995)) (node (lf 16980091053) (lf 1062934733740933134) (lf 16980091053) (lf 16980091053)) (node (lf 6510338135) (lf 8781695092272004923406) (lf 6510338135) (lf 6510338135))) (node (node (lf 9740205138888510980100) (lf 3359063) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 7181033515) (lf 95669054717996) (lf 7181033515) (lf 7181033515)) (node (lf 963880284776317062) (lf 1071957876786708536) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7986798631) (lf 7305739405685070168100) (lf 7986798631) (lf 7986798631))) (node (node (lf 79174434898054) (lf 918813493921603600) (lf 79174434898054) (lf 79174434898054)) (node (lf 3288719377) (lf 138553498501216) (lf 3288719377) (lf 3288719377)) (node (lf 121509793800333) (lf 9076437670186895654920) (lf 121509793800333) (lf 121509793800333)) (node (lf 7315726385) (lf 1153030368069730352) (lf 7315726385) (lf 7315726385))) (node (node (lf 954862087250813060) (lf 864786796906020910) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 93696104730989123407757334) (lf 9298023803242437673012) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 12544308438262509879364) (lf 90169349013516) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 1007723) (lf 1153055658179723332) (lf 1007723) (lf 1007723)))) (node (node (node (lf 1597587) (lf 3244337) (lf 1597587) (lf 1597587)) (node (lf 125906229502117) (lf 95667712540696) (lf 125906229502117) (lf 125906229502117)) (node (lf 4362575921) (lf 882790749182656534) (lf 4362575921) (lf 4362575921)) (node (lf 140752589668572) (lf 7305793440084505690132) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 10268844169) (lf 3473761) (lf 10268844169) (lf 10268844169)) (node (lf 90673421238059478307651620) (lf 116559910174766) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 12101532530700077023240) (lf 1062958374113345606) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 15638257865) (lf 134151425392676) (lf 15638257865) (lf 15638257865))) (node (node (lf 1140957193) (lf 11544059948) (lf 1140957193) (lf 1140957193)) (node (lf 864788446912544912) (lf 1135006070465789982) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 52232104501263) (lf 6789194527430081380360) (lf 52232104501263) (lf 52232104501263)) (node (lf 1108019665060905138) (lf 1153049059767681072) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 819738705199775878) (lf 112163272900684) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 3825655861) (lf 1135030259721961550) (lf 3825655861) (lf 3825655861)) (node (lf 12618104422856248672326) (lf 129751768203276) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 17248936159) (lf 1153052359779008582) (lf 17248936159) (lf 17248936159)))) (node (node (node (lf 10000375941) (lf 3408193) (lf 10000375941) (lf 10000375941)) (node (lf 100617059360903) (lf 954846689523646488) (lf 100617059360903) (lf 100617059360903)) (node (lf 1614019) (lf 1071946881670430756) (lf 1614019) (lf 1614019)) (node (lf 1990891) (lf 90170020102166) (lf 1990891) (lf 1990891))) (node (node (lf 42334217707533) (lf 3482023) (lf 42334217707533) (lf 42334217707533)) (node (lf 8707709974640019669132) (lf 12214452278) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1044949476249731208) (lf 15570264168) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 8389500973) (lf 107763280150566) (lf 8389500973) (lf 8389500973))) (node (node (lf 114910844559497) (lf 13690830915) (lf 114910844559497) (lf 114910844559497)) (node (lf 64325255864357) (lf 7527055302971760164908) (lf 64325255864357) (lf 64325255864357)) (node (lf 53331750412305) (lf 9002902895471056437256) (lf 53331750412305) (lf 53331750412305)) (node (lf 134705544077493) (lf 9002947957855609290808) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 84122774184073) (lf 98965710602256) (lf 84122774184073) (lf 84122774184073)) (node (lf 864792845495992472) (lf 10402988040) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 761939) (lf 7231862345302922264590) (lf 761939) (lf 761939)) (node (lf 3219847) (lf 129757942218856) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4765048839) (lf 3375433) (lf 4765048839) (lf 4765048839)) (node (lf 15637880997) (lf 7822338305145354944536) (lf 15637880997) (lf 15637880997)) (node (lf 125908377247941) (lf 882802294390292528) (lf 125908377247941) (lf 125908377247941)) (node (lf 15638241477) (lf 135249997512726) (lf 15638241477) (lf 15638241477))) (node (node (lf 918828891447050372) (lf 3391869) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 131403519221927) (lf 123158724870216) (lf 131403519221927) (lf 131403519221927)) (node (lf 100344237589254090412032012) (lf 1108015261108060268) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1957999) (lf 135251071254566) (lf 1957999) (lf 1957999))) (node (node (lf 29138736029715) (lf 94568939094046) (lf 29138736029715) (lf 29138736029715)) (node (lf 6936804533563976614036) (lf 8265060173910305767468) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 123159329734800) (lf 9076842994153359736840) (lf 123159329734800) (lf 123159329734800)) (node (lf 16577781975) (lf 8560226106682844512324) (lf 16577781975) (lf 16577781975))) (node (node (lf 2080579601) (lf 79170071937040) (lf 2080579601) (lf 2080579601)) (node (lf 1466539) (lf 1062934733606715404) (lf 1466539) (lf 1466539)) (node (lf 1728667) (lf 107761669537806) (lf 1728667) (lf 1728667)) (node (lf 3178765) (lf 1153055660864077932) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1138821) (lf 3227943) (lf 1138821) (lf 1138821)) (node (lf 10773132750418740527108) (lf 7379562399781945344016) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 4362592303) (lf 738675560972320788) (lf 4362592303) (lf 4362592303)) (node (lf 6376054815) (lf 82473304375316) (lf 6376054815) (lf 6376054815))) (node (node (lf 84122371432583) (lf 3490135) (lf 84122371432583) (lf 84122371432583)) (node (lf 11745452171) (lf 109962706092076) (lf 11745452171) (lf 11745452171)) (node (lf 1646665) (lf 891820488761327684) (lf 1646665) (lf 1646665)) (node (lf 15638257863) (lf 8781478931584518651940) (lf 15638257863) (lf 15638257863))) (node (node (lf 95667109314694) (lf 954870333050617872) (lf 95667109314694) (lf 95667109314694)) (node (lf 4362477585) (lf 918828887084204062) (lf 4362477585) (lf 4362477585)) (node (lf 8117504253868195217548) (lf 7674512142180183867400) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1657385143260479536) (lf 8781587024572645507120) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 47832447000599) (lf 95668451000366) (lf 47832447000599) (lf 47832447000599)) (node (lf 135801968418967) (lf 9298167918430513791028) (lf 135801968418967) (lf 135801968418967)) (node (lf 134705007206597) (lf 96766418878476) (lf 134705007206597) (lf 134705007206597)) (node (lf 14020088513050675216444) (lf 8781587036667273412678) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 1409359877) (lf 3473717) (lf 1409359877) (lf 1409359877)) (node (lf 30239724199943) (lf 109961363914776) (lf 30239724199943) (lf 30239724199943)) (node (lf 141300197728433) (lf 1044920335768289302) (lf 141300197728433) (lf 141300197728433)) (node (lf 843877) (lf 7674737328758622568468) (lf 843877) (lf 843877))) (node (node (lf 7379382255801213173892) (lf 3162467) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 130304007577771) (lf 100067638165556) (lf 130304007577771) (lf 130304007577771)) (node (lf 128107132035271) (lf 140750777180230) (lf 128107132035271) (lf 128107132035271)) (node (lf 109412288176133265261412394) (lf 8781695104366632828964) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 5435957261) (lf 12080930868) (lf 5435957261) (lf 5435957261)) (node (lf 12282405043) (lf 105558351282206) (lf 12282405043) (lf 12282405043)) (node (lf 100949364581849158054887438) (lf 9002803816279254106120) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 7852679221) (lf 1153055656837546032) (lf 7852679221) (lf 7852679221))) (node (node (lf 963870386017198214) (lf 123158389325902) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 3825639449) (lf 91269867986982) (lf 3825639449) (lf 3825639449)) (node (lf 118211661586583) (lf 1153049057351761932) (lf 118211661586583) (lf 118211661586583)) (node (lf 140753999085758) (lf 130855843250256) (lf 140753999085758) (lf 140753999085758)))) (node (node (node (lf 13221666949) (lf 3522881) (lf 13221666949) (lf 13221666949)) (node (lf 12416508069) (lf 7084324427007554584600) (lf 12416508069) (lf 12416508069)) (node (lf 1613893) (lf 828753601303609382) (lf 1613893) (lf 1613893)) (node (lf 1990819) (lf 1153018271696814102) (lf 1990819) (lf 1990819))) (node (node (lf 81000834017446539126980612) (lf 3252619) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 34637904994343) (lf 138550679928886) (lf 34637904994343) (lf 34637904994343)) (node (lf 15772262603) (lf 16510050422) (lf 15772262603) (lf 15772262603)) (node (lf 139104127639757) (lf 108862791794726) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 936845489248256140) (lf 1597518) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 93091568025198314593337380) (lf 7527082324569524437036) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 44535388905489) (lf 8707800026287440527368) (lf 44535388905489) (lf 44535388905489)) (node (lf 1103514964915290292) (lf 129754720993336) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 828746454143238280) (lf 112159850332176) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 516123) (lf 698136016963354636) (lf 516123) (lf 516123)) (node (lf 778315) (lf 8707601871202370748430) (lf 778315) (lf 778315)) (node (lf 3416479) (lf 17181769832) (lf 3416479) (lf 3416479)))) (node (node (node (lf 13355786375) (lf 3391821) (lf 13355786375) (lf 13355786375)) (node (lf 15637815433) (lf 11543085086) (lf 15637815433) (lf 15637815433)) (node (lf 8412634141899923931268) (lf 1044931880975925296) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15906676901) (lf 6789149506826970382372) (lf 15906676901) (lf 15906676901))) (node (node (lf 43432789811215) (lf 3506557) (lf 43432789811215) (lf 43432789811215)) (node (lf 131404458746023) (lf 117661435084876) (lf 131404458746023) (lf 131404458746023)) (node (lf 114912724082885) (lf 140753461534830) (lf 114912724082885) (lf 114912724082885)) (node (lf 7449927727) (lf 101166881374256) (lf 7449927727) (lf 7449927727))) (node (node (lf 99516071190675) (lf 117660831105054) (lf 99516071190675) (lf 99516071190675)) (node (lf 9002857884217955877012) (lf 9298167914032467279916) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 5839167571) (lf 1153052355618258952) (lf 5839167571) (lf 5839167571)) (node (lf 1112522164304265398) (lf 9076734940747651481668) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 6509813777) (lf 7527046280379342618640) (lf 6509813777) (lf 6509813777)) (node (lf 1548349) (lf 140747891376140) (lf 1548349) (lf 1548349)) (node (lf 6510321749) (lf 1153030365788028942) (lf 6510321749) (lf 6510321749)) (lf 3211535)))) (node (node (node (node (lf 1138823) (lf 3375405) (lf 1138823) (lf 1138823)) (node (lf 88255274414894044026257412) (lf 8265042144118633463824) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 4228243487) (lf 936833944576983060) (lf 4228243487) (lf 4228243487)) (node (lf 1827031) (lf 9002749779680795328532) (lf 1827031) (lf 1827031))) (node (node (lf 110511187370119) (lf 3440987) (lf 110511187370119) (lf 110511187370119)) (node (lf 26941055131685) (lf 117659287601196) (lf 26941055131685) (lf 26941055131685)) (node (lf 57729796874311) (lf 1062957274601717828) (lf 57729796874311) (lf 57729796874311)) (node (lf 16040911015) (lf 1153029267752779812) (lf 16040911015) (lf 16040911015))) (node (node (lf 26939175854093) (lf 13087473688) (lf 26939175854093) (lf 26939175854093)) (node (lf 97318524526737) (lf 95662746484766) (lf 97318524526737) (lf 97318524526737)) (node (lf 8707854109071898083468) (lf 8707538817509052563464) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7986913395) (lf 127555160834096) (lf 7986913395) (lf 7986913395))) (node (node (lf 47832447049751) (lf 918839882200670272) (lf 47832447049751) (lf 47832447049751)) (node (lf 9076653869361651925158) (lf 9298113881832055013440) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 990909030104334484) (lf 8707691942095406694412) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 141304224653533) (lf 127556637229126) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 2483134469) (lf 3506487) (lf 2483134469) (lf 2483134469)) (node (lf 10847144907794593103878) (lf 117657945423896) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1153027620231151800) (lf 747687708499165220) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1925349) (lf 129752305074196) (lf 1925349) (lf 1925349))) (node (node (lf 11476770955) (lf 3342691) (lf 11476770955) (lf 11476770955)) (node (lf 103915460010125) (lf 12080234548) (lf 103915460010125) (lf 103915460010125)) (node (lf 114912455598217) (lf 1062963871671484496) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040943787) (lf 8781713118765142343716) (lf 16040943787) (lf 16040943787))) (node (node (lf 44533509398537) (lf 12885426211) (lf 44533509398537) (lf 44533509398537)) (node (lf 16308953267) (lf 112155421147166) (lf 16308953267) (lf 16308953267)) (node (lf 44535523156041) (lf 1153022668803866632) (lf 44535523156041) (lf 44535523156041)) (node (lf 7852433461) (lf 1153029269094957112) (lf 7852433461) (lf 7852433461))) (node (node (lf 31337759301653) (lf 6715299469142098378768) (lf 31337759301653) (lf 31337759301653)) (node (lf 101717107974297) (lf 130852286586990) (lf 101717107974297) (lf 101717107974297)) (node (lf 135804116066455) (lf 6051198666989325418510) (lf 135804116066455) (lf 135804116066455)) (node (lf 17249050849) (lf 8707908152260916215888) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 1006706695) (lf 3227973) (lf 1006706695) (lf 1006706695)) (node (lf 11879637129) (lf 9297942723055982067736) (lf 11879637129) (lf 11879637129)) (node (lf 46734412128261) (lf 11141341222) (lf 46734412128261) (lf 46734412128261)) (node (lf 7047258149) (lf 7674737329858134196246) (lf 7047258149) (lf 7047258149))) (node (node (lf 95117487743109) (lf 3424633) (lf 95117487743109) (lf 95117487743109)) (node (lf 25841409253391) (lf 116561118134336) (lf 25841409253391) (lf 25841409253391)) (node (lf 1679437) (lf 1099005862830047336) (lf 1679437) (lf 1679437)) (node (lf 139104127590573) (lf 8781587019075087368230) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1543675923) (lf 14362001475) (lf 1543675923) (lf 1543675923)) (node (lf 134702591025331) (lf 9297978762848117375020) (lf 134702591025331) (lf 134702591025331)) (node (lf 5436416017) (lf 1153035862943596552) (lf 5436416017) (lf 5436416017)) (node (lf 7986896983) (lf 17181376568) (lf 7986896983) (lf 7986896983))) (node (node (lf 101165338624136) (lf 123154966773776) (lf 101165338624136) (lf 101165338624136)) (node (lf 94905178124558540946620442) (lf 747682759690207244) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1827037) (lf 7674593210272011567118) (lf 1827037) (lf 1827037)) (node (lf 3383707) (lf 17181802604) (lf 3383707) (lf 3383707)))) (node (node (node (lf 11208417415) (lf 3359055) (lf 11208417415) (lf 11208417415)) (node (lf 1044931881714614408) (lf 12885426206) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 47834058006599) (lf 1107982275759226928) (lf 47834058006599) (lf 47834058006599)) (node (lf 1892455) (lf 6789194542823244169252) (lf 1892455) (lf 1892455))) (node (node (lf 43433863536647) (lf 9664225296) (lf 43433863536647) (lf 43433863536647)) (node (lf 8781442908838841073806) (lf 14362001486) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 112713566560397) (lf 6493884492663606050824) (lf 112713566560397) (lf 112713566560397)) (node (lf 131407344877742) (lf 1153022671488221232) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 117108257235077) (lf 864785697394393132) (lf 117108257235077) (lf 117108257235077)) (node (lf 31339772698647) (lf 963865983540903982) (lf 31339772698647) (lf 31339772698647)) (node (lf 16309215443) (lf 78074720927756) (lf 16309215443) (lf 16309215443)) (node (lf 7852597305) (lf 130855037943876) (lf 7852597305) (lf 7852597305))) (node (node (lf 6510092313) (lf 7084333429808762830864) (lf 6510092313) (lf 6510092313)) (node (lf 4094074925) (lf 747682759824424974) (lf 4094074925) (lf 4094074925)) (node (lf 8389369941) (lf 9002947934765865107470) (lf 8389369941) (lf 8389369941)) (lf 3440927)))) (node (node (node (node (lf 1204363) (lf 3408175) (lf 1204363) (lf 1204363)) (node (lf 12148056197) (lf 1134986279256702992) (lf 12148056197) (lf 12148056197)) (node (lf 12819292335) (lf 738675561106538518) (lf 12819292335) (lf 12819292335)) (node (lf 141302345490641) (lf 7674674278363839266836) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 110510650499205) (lf 3318163) (lf 110510650499205) (lf 110510650499205)) (node (lf 59926672416805) (lf 105564793733166) (lf 59926672416805) (lf 59926672416805)) (node (lf 44535120437257) (lf 140750642962500) (lf 44535120437257) (lf 44535120437257)) (node (lf 1908841) (lf 114360215797796) (lf 1908841) (lf 1908841))) (node (node (lf 44531361898505) (lf 286750) (lf 44531361898505) (lf 44531361898505)) (node (lf 12953460909) (lf 864790088797028382) (lf 12953460909) (lf 12953460909)) (node (lf 61028331806735) (lf 7674593206973476683784) (lf 61028331806735) (lf 61028331806735)) (node (lf 16443662515) (lf 135251742343216) (lf 16443662515) (lf 16443662515))) (node (node (lf 118207768879239) (lf 918844288233209928) (lf 118207768879239) (lf 118207768879239)) (node (lf 9076653868811560468630) (lf 1135019264605536332) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1098999269653250196) (lf 108861046964236) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 1139544861982818492) (lf 135253218738246) (lf 1139544861982818492) (lf 1139544861982818492)))) (node (node (node (lf 9463472261) (lf 3506491) (lf 9463472261) (lf 9463472261)) (node (lf 15503581351) (lf 810731499300306968) (lf 15503581351) (lf 15503581351)) (node (lf 565315) (lf 891802896575283236) (lf 565315) (lf 565315)) (node (lf 1925351) (lf 6125057705276382412822) (lf 1925351) (lf 1925351))) (node (node (lf 13624500363) (lf 3285391) (lf 13624500363) (lf 13624500363)) (node (lf 6936768500368374268044) (lf 138550545711156) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 936859236700815496) (lf 1107999867945271376) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 7315742765) (lf 7674638259462424887334) (lf 7315742765) (lf 7315742765))) (node (node (lf 114908697059465) (lf 13423108168) (lf 114908697059465) (lf 114908697059465)) (node (lf 31339638579237) (lf 1135023662652096542) (lf 31339638579237) (lf 31339638579237)) (node (lf 53331750412361) (lf 9002893888271801679880) (lf 53331750412361) (lf 53331750412361)) (node (lf 134706483601589) (lf 1153030368606601272) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 1677893641) (lf 684626313432203280) (lf 1677893641) (lf 1677893641)) (node (lf 12953526453) (lf 792718755695558664) (lf 12953526453) (lf 12953526453)) (node (lf 1108003719927611542) (lf 82472901722126) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 141304157438144) (lf 9003074071839315427408) (lf 141304157438144) (lf 141304157438144)))) (node (node (node (lf 2617368583) (lf 3211591) (lf 2617368583) (lf 2617368583)) (node (lf 15637733513) (lf 7379562404179991855128) (lf 15637733513) (lf 15637733513)) (node (lf 97926681115943859833552900) (lf 1098969578946330662) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7852564517) (lf 1153035863883120662) (lf 7852564517) (lf 7852564517))) (node (node (lf 774698310208405636) (lf 3539321) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 91276186993368266130636814) (lf 112163608428616) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 44535388872717) (lf 1071986464089030764) (lf 44535388872717) (lf 44535388872717)) (node (lf 1135037413930598572) (lf 127554489745446) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 12013723795) (lf 15033983072) (lf 12013723795) (lf 12013723795)) (node (lf 134702591025317) (lf 8265006130714777223212) (lf 134702591025317) (lf 134702591025317)) (node (lf 123709085556881) (lf 134149546344456) (lf 123709085556881) (lf 123709085556881)) (node (lf 7986667575) (lf 108864805060676) (lf 7986667575) (lf 7986667575))) (node (node (lf 1269899) (lf 819734300642754576) (lf 1269899) (lf 1269899)) (node (lf 1548443) (lf 891797947766325260) (lf 1548443) (lf 1548443)) (node (lf 1827027) (lf 9002803819577788989454) (lf 1827027) (lf 1827027)) (node (lf 3293449) (lf 17181868148) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1122313) (lf 3490127) (lf 1122313) (lf 1122313)) (node (lf 1400875) (lf 14227767326) (lf 1400875) (lf 1400875)) (node (lf 127008023060679) (lf 936849887965347896) (lf 127008023060679) (lf 127008023060679)) (node (lf 7986864231) (lf 8781442902787499622436) (lf 7986864231) (lf 7986864231))) (node (node (lf 81605370723237347941498886) (lf 783715955024183312) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 1450033) (lf 123159530176596) (lf 1450033) (lf 1450033)) (node (lf 130306960662733) (lf 8707493781512778776584) (lf 130306960662733) (lf 130306960662733)) (node (lf 7449944145) (lf 1153029268558086192) (lf 7449944145) (lf 7449944145))) (node (node (lf 954846693886673028) (lf 94568939372588) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 93694038668630720082395158) (lf 8264961099116549947444) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1744981) (lf 6125057699778824273932) (lf 1744981) (lf 1744981)) (node (lf 206716105719864) (lf 8707908145663846449220) (lf 206716105719864) (lf 206716105719864))) (node (node (lf 303139) (lf 7895990169053459496976) (lf 303139) (lf 303139)) (node (lf 12953559213) (lf 891797947900542990) (lf 12953559213) (lf 12953559213)) (node (lf 16980386013) (lf 129751902421006) (lf 16980386013) (lf 16980386013)) (lf 3244321))))) (node (node (node (node (node (lf 90119) (lf 3326245) (lf 90119) (lf 90119)) (node (lf 1466531) (lf 9297969740255699828752) (lf 1466531) (lf 1466531)) (node (lf 1135012671898681516) (lf 1071941932995690510) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 6510338127) (lf 1153049057485979662) (lf 6510338127) (lf 6510338127))) (node (node (lf 9740205143286557491204) (lf 3408215) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 11745468587) (lf 98967589650476) (lf 11745468587) (lf 11745468587)) (node (lf 1035937878814244998) (lf 1098979474550980664) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 6912794663) (lf 101166076067876) (lf 6912794663) (lf 6912794663))) (node (node (lf 783705509597364358) (lf 918841536031588368) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 35737416605713) (lf 783720896249823262) (lf 35737416605713) (lf 35737416605713)) (node (lf 130305886822541) (lf 1152999579059339272) (lf 130305886822541) (lf 130305886822541)) (node (lf 7315529777) (lf 114361021104176) (lf 7315529777) (lf 7315529777))) (node (node (lf 1237015) (lf 900815593925050414) (lf 1237015) (lf 1237015)) (node (lf 101717107859607) (lf 9298077846437966217268) (lf 101717107859607) (lf 101717107859607)) (node (lf 12544308438262509879316) (lf 91268860657676) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 2072701) (lf 114362497499206) (lf 2072701) (lf 2072701)))) (node (node (node (lf 7158066364012550996100) (lf 3375413) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 125905692565637) (lf 98966247473176) (lf 125905692565637) (lf 125905692565637)) (node (lf 4362543153) (lf 891797948437413910) (lf 4362543153) (lf 4362543153)) (node (lf 1153045214564942032) (lf 7674728321559367811092) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 110511187435657) (lf 3490145) (lf 110511187435657) (lf 110511187435657)) (node (lf 90673421184014633310388236) (lf 117659421818926) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 114912455614661) (lf 1071965573368102982) (lf 114912455614661) (lf 114912455614661)) (node (lf 15638241481) (lf 135250937036836) (lf 15638241481) (lf 15638241481))) (node (node (lf 26939175837705) (lf 13087637548) (lf 26939175837705) (lf 26939175837705)) (node (lf 1466419) (lf 1008906378532012062) (lf 1466419) (lf 1466419)) (node (lf 61028197523471) (lf 7674638242969750470664) (lf 61028197523471) (lf 61028197523471)) (node (lf 2007157) (lf 8781713125362212110384) (lf 2007157) (lf 2007157))) (node (node (lf 963853893275631750) (lf 954875276826345539) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 4362543159) (lf 9298167936022699835476) (lf 4362543159) (lf 4362543159)) (node (lf 12617996332616565440534) (lf 134149814779916) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 17248936127) (lf 1153055658313941062) (lf 17248936127) (lf 17248936127)))) (node (node (node (lf 11074117765) (lf 3440961) (lf 11074117765) (lf 11074117765)) (node (lf 127005875364007) (lf 963853888912605208) (lf 127005875364007) (lf 127005875364007)) (node (lf 1630403) (lf 1098968479434702884) (lf 1630403) (lf 1630403)) (node (lf 1925315) (lf 8560027923010472411158) (lf 1925315) (lf 1925315))) (node (node (lf 42334217674757) (lf 3506545) (lf 42334217674757) (lf 42334217674757)) (node (lf 8707709976289488437388) (lf 116560447045686) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1663051) (lf 15838961772) (lf 1663051) (lf 1663051)) (node (lf 7315497005) (lf 8707745999584586399782) (lf 7315497005) (lf 7315497005))) (node (node (lf 792713258540826760) (lf 13691805772) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 64325255864341) (lf 783720898397323308) (lf 64325255864341) (lf 64325255864341)) (node (lf 5436465169) (lf 1153030365385375752) (lf 5436465169) (lf 5436465169)) (node (lf 1135041812513980628) (lf 9076734934150581715000) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 101715094462613) (lf 100065222246416) (lf 101715094462613) (lf 101715094462613)) (node (lf 516157) (lf 1044920334828765192) (lf 516157) (lf 516157)) (node (lf 761931) (lf 7305649321597894688782) (lf 761931) (lf 761931)) (node (lf 3293443) (lf 130857453863016) (lf 3293443) (lf 3293443)))) (node (node (node (lf 9597689991) (lf 3424585) (lf 9597689991) (lf 9597689991)) (node (lf 15637717129) (lf 9298077831044803428376) (lf 15637717129) (lf 15637717129)) (node (lf 117111747289221) (lf 891809493645049904) (lf 117111747289221) (lf 117111747289221)) (node (lf 15638241445) (lf 17181098006) (lf 15638241445) (lf 15638241445))) (node (node (lf 918828891648401540) (lf 3416479) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 131403519221903) (lf 138551887888456) (lf 131403519221903) (lf 131403519221903)) (node (lf 100344827885064449117683724) (lf 140753327317100) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7449960527) (lf 8781713119864653971494) (lf 7449960527) (lf 7449960527))) (node (node (lf 46732801122323) (lf 107213926793246) (lf 46732801122323) (lf 46732801122323)) (node (lf 9002857885867424759972) (lf 9298077842039919706156) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 123159329702032) (lf 8781713103371979554824) (lf 123159329702032) (lf 123159329702032)) (node (lf 16577781943) (lf 8707800059272789360708) (lf 16577781943) (lf 16577781943))) (node (node (lf 4362330137) (lf 1134986279256309776) (lf 4362330137) (lf 4362330137)) (node (lf 1466523) (lf 1071941932861472780) (lf 1466523) (lf 1466523)) (node (lf 1663131) (lf 8707745986390446866446) (lf 1663131) (lf 1663131)) (lf 3195149)))) (node (node (node (node (lf 1204357) (lf 3260711) (lf 1204357) (lf 1204357)) (node (lf 10773348927599370608674) (lf 8265006115321614434320) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 4362592287) (lf 792718756500865044) (lf 4362592287) (lf 4362592287)) (node (lf 6375989279) (lf 8707538824106122330132) (lf 6375989279) (lf 6375989279))) (node (node (lf 9731907719) (lf 3539287) (lf 9731907719) (lf 9731907719)) (node (lf 15772016811) (lf 112161729380396) (lf 15772016811) (lf 15772016811)) (node (lf 44535120453701) (lf 936856485035114564) (lf 44535120453701) (lf 44535120453701)) (node (lf 15638257831) (lf 7305793448880598712356) (lf 15638257831) (lf 15638257831))) (node (node (lf 1187857) (lf 963877532305375248) (lf 1187857) (lf 1187857)) (node (lf 11215908654132681342992) (lf 1135001672419213342) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 8707800064226900869260) (lf 81372987424776) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1657385143260282928) (lf 9002947953457562779696) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 30238650327059) (lf 107214061289518) (lf 30238650327059) (lf 30238650327059)) (node (lf 105015642742935) (lf 8265006136212335362102) (lf 105015642742935) (lf 105015642742935)) (node (lf 121510330671253) (lf 8707655913298387664908) (lf 121510330671253) (lf 121510330671253)) (node (lf 14020088513050138345532) (lf 9002947965552190685254) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 2483101701) (lf 3359031) (lf 2483101701) (lf 2483101701)) (node (lf 56628540203047) (lf 112160387203096) (lf 56628540203047) (lf 56628540203047)) (node (lf 141300197695665) (lf 1071941933532561430) (lf 141300197695665) (lf 141300197695665)) (node (lf 843843) (lf 108861583835156) (lf 843843) (lf 843843))) (node (node (lf 1006739467) (lf 3195235) (lf 1006739467) (lf 1006739467)) (node (lf 130303739125901) (lf 105565196386356) (lf 130303739125901) (lf 130303739125901)) (node (lf 114912455614601) (lf 13959913552) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040960235) (lf 9003056033251550101540) (lf 16040960235) (lf 16040960235))) (node (node (lf 44533509398541) (lf 12080144436) (lf 44533509398541) (lf 44533509398541)) (node (lf 12148170899) (lf 1008911876090232862) (lf 12148170899) (lf 12148170899)) (node (lf 100949364644900102929465358) (lf 1153018270757289992) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8389566549) (lf 7674728341350577111096) (lf 8389566549) (lf 8389566549))) (node (node (lf 963870385950048390) (lf 83572547584016) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4362543129) (lf 96767426125872) (lf 4362543129) (lf 4362543129)) (node (lf 135804116164759) (lf 9003074034455920082956) (lf 135804116164759) (lf 135804116164759)) (node (lf 140753998954686) (lf 134154378182736) (lf 140753998954686) (lf 140753998954686)))) (node (node (node (lf 13221798021) (lf 3547567) (lf 13221798021) (lf 13221798021)) (node (lf 11208532105) (lf 7527046284777389129752) (lf 11208532105) (lf 11208532105)) (node (lf 46734412161093) (lf 882796796832153638) (lf 46734412161093) (lf 46734412161093)) (node (lf 8929278100447367282850) (lf 7674674279463350894614) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 95117487743115) (lf 3277175) (lf 95117487743115) (lf 95117487743115)) (node (lf 26941189316623) (lf 109964048269376) (lf 26941189316623) (lf 26941189316623)) (node (lf 13758980235) (lf 2097275) (lf 13758980235) (lf 13758980235)) (node (lf 139104127639725) (lf 1153030367398641702) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 936845489248256136) (lf 14228414548) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 93091568025198314593337364) (lf 7822230229749414133804) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6510223437) (lf 8781587002582412951560) (lf 6510223437) (lf 6510223437)) (node (lf 9298262528114529304756) (lf 130854232637496) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 84122707067016) (lf 9664315408) (lf 84122707067016) (lf 84122707067016)) (node (lf 1007679) (lf 698139315498287116) (lf 1007679) (lf 1007679)) (node (lf 1007711) (lf 8781388847497343172622) (lf 1007711) (lf 1007711)) (node (lf 3449251) (lf 130857722298476) (lf 3449251) (lf 3449251)))) (node (node (node (lf 10134610055) (lf 3440973) (lf 10134610055) (lf 10134610055)) (node (lf 15637880969) (lf 11677319198) (lf 15637880969) (lf 15637880969)) (node (lf 8412670170696942895236) (lf 1062946279485440048) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16443547845) (lf 91270471270436) (lf 16443547845) (lf 16443547845))) (node (node (lf 43433863553039) (lf 3539325) (lf 43433863553039) (lf 43433863553039)) (node (lf 131403384938639) (lf 123158993305676) (lf 131403384938639) (lf 131403384938639)) (node (lf 130306155323595) (lf 1108019659154571380) (lf 130306155323595) (lf 130306155323595)) (node (lf 7449731119) (lf 8707691961886615994416) (lf 7449731119) (lf 7449731119))) (node (node (lf 117108257235091) (lf 783720904101576748) (lf 117108257235091) (lf 117108257235091)) (node (lf 9002857885867424645268) (lf 7084360467899201519662) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14430150867) (lf 1153055654153191432) (lf 14430150867) (lf 14430150867)) (node (lf 7986913385) (lf 1153035866970128452) (lf 7986913385) (lf 7986913385))) (node (node (lf 6510092319) (lf 774698305979777040) (lf 6510092319) (lf 6510092319)) (node (lf 4362575925) (lf 698139315632504846) (lf 4362575925) (lf 4362575925)) (node (lf 6510321741) (lf 114358739402766) (lf 6510321741) (lf 6510321741)) (lf 3244303)))) (node (node (node (node (lf 1204359) (lf 3391789) (lf 1204359) (lf 1204359)) (node (lf 12148121765) (lf 918813494055895056) (lf 12148121765) (lf 12148121765)) (node (lf 12953575607) (lf 10403086356) (lf 12953575607) (lf 12953575607)) (node (lf 1843297) (lf 96766955749396) (lf 1843297) (lf 1843297))) (node (node (lf 13490004103) (lf 3473755) (lf 13490004103) (lf 13490004103)) (node (lf 59926672416811) (lf 123156845821996) (lf 59926672416811) (lf 59926672416811)) (node (lf 44535120453641) (lf 1071964473856475204) (lf 44535120453641) (lf 44535120453641)) (node (lf 16577781959) (lf 108862657576996) (lf 16577781959) (lf 16577781959))) (node (node (lf 44531361898509) (lf 89620398456856) (lf 44531361898509) (lf 44531361898509)) (node (lf 12953460911) (lf 963865983540641822) (lf 12953460911) (lf 12953460911)) (node (lf 52232238784583) (lf 1153003977105915912) (lf 52232238784583) (lf 52232238784583)) (node (lf 111830139851395719213236274) (lf 129754184122416) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 100615582834835) (lf 105564055650368) (lf 100615582834835) (lf 100615582834835)) (node (lf 9076653869361651925142) (lf 9298167925027583557696) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1098999269653364884) (lf 7674728317161321299980) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1153060609204256988) (lf 129755660517446) (lf 1153060609204256988) (lf 1153060609204256988)))) (node (node (node (lf 4630618117) (lf 3522871) (lf 4630618117) (lf 4630618117)) (node (lf 10847144912192639614982) (lf 123155503644696) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1153027620231151792) (lf 792723704772952100) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1990885) (lf 130851816718356) (lf 1990885) (lf 1990885))) (node (node (lf 13624254603) (lf 3391851) (lf 13624254603) (lf 13624254603)) (node (lf 130304812884133) (lf 116560312827956) (lf 130304812884133) (lf 130304812884133)) (node (lf 128106595131529) (lf 1062963869524000848) (lf 128106595131529) (lf 128106595131529)) (node (lf 15772246187) (lf 9003074047650059616292) (lf 15772246187) (lf 15772246187))) (node (node (lf 5436219409) (lf 12886237248) (lf 5436219409) (lf 5436219409)) (node (lf 16308920467) (lf 1135019264605519902) (lf 16308920467) (lf 16308920467)) (node (lf 53331750412365) (lf 7674728314962298044424) (lf 53331750412365) (lf 53331750412365)) (node (lf 68727329169461) (lf 7674737348549831868472) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1677910025) (lf 7084234350616960499728) (lf 1677910025) (lf 1677910025)) (node (lf 12953526455) (lf 698134917183275016) (lf 12953526455) (lf 12953526455)) (node (lf 1108007568553951430) (lf 6051207674188580175886) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 17249050817) (lf 8781695128555888640080) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 1543577607) (lf 3293509) (lf 1543577607) (lf 1543577607)) (node (lf 15637815463) (lf 7822230218754297856024) (lf 15637815463) (lf 15637815463)) (node (lf 97926090784102505085681668) (lf 1044926383417786406) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7315693637) (lf 108861718052886) (lf 7315693637) (lf 7315693637))) (node (node (lf 112709673787525) (lf 3449251) (lf 112709673787525) (lf 112709673787525)) (node (lf 61026049810471) (lf 117660629778496) (lf 61026049810471) (lf 61026049810471)) (node (lf 44535388921925) (lf 1108013062084804712) (lf 44535388921925) (lf 44535388921925)) (node (lf 130307497500845) (lf 9002947947960004640806) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 10134659219) (lf 15033172003) (lf 10134659219) (lf 10134659219)) (node (lf 99517816152213) (lf 7527136367765052981292) (lf 99517816152213) (lf 99517816152213)) (node (lf 6510223377) (lf 127552476479496) (lf 6510223377) (lf 6510223377)) (node (lf 7986896951) (lf 9003074058645175894072) (lf 7986896951) (lf 7986896951))) (node (node (lf 1269787) (lf 138548129792016) (lf 1269787) (lf 1269787)) (node (lf 1564861) (lf 792718755963994124) (lf 1564861) (lf 1564861)) (node (lf 1810643) (lf 91268994875406) (lf 1810643) (lf 1810643)) (node (lf 3178761) (lf 135255903092846) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13355901063) (lf 3408207) (lf 13355901063) (lf 13355901063)) (node (lf 1044936279761125512) (lf 13422362654) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 98531217785703672605851654) (lf 140749300785200) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7449944167) (lf 7305703376888051138596) (lf 7449944167) (lf 7449944167))) (node (node (lf 43433863667727) (lf 13087408144) (lf 43433863667727) (lf 43433863667727)) (node (lf 8781505959783715651726) (lf 15033172046) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 130305886871693) (lf 6789032397843495747592) (lf 130305886871693) (lf 130305886871693)) (node (lf 7449976937) (lf 7674728336952530599984) (lf 7449976937) (lf 7449976937))) (node (node (lf 117110136316053) (lf 900827139401121836) (lf 117110136316053) (lf 117110136316053)) (node (lf 65424767508519) (lf 1135002771931119662) (lf 65424767508519) (lf 65424767508519)) (node (lf 14430134419) (lf 8707502790911056789516) (lf 14430134419) (lf 14430134419)) (node (lf 206716105818216) (lf 134153572876356) (lf 206716105818216) (lf 206716105818216))) (node (node (lf 6510092305) (lf 7379481334988652527632) (lf 6510092305) (lf 6510092305)) (node (lf 8389107765) (lf 792718756098211854) (lf 8389107765) (lf 8389107765)) (node (lf 8389369933) (lf 9076734911060837531662) (lf 8389369933) (lf 8389369933)) (lf 3473695)))) (node (node (node (node (lf 1335435) (lf 3457327) (lf 1335435) (lf 1335435)) (node (lf 15369412773) (lf 9298113855443775946768) (lf 15369412773) (lf 15369412773)) (node (lf 1564855) (lf 747682760361295894) (lf 1564855) (lf 1564855)) (node (lf 141302345474257) (lf 101165002326036) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 10268778629) (lf 3375457) (lf 10268778629) (lf 10268778629)) (node (lf 59927477755949) (lf 109962840309806) (lf 59927477755949) (lf 59927477755949)) (node (lf 57729259970569) (lf 936857584546742342) (lf 57729259970569) (lf 57729259970569)) (node (lf 860263) (lf 127554355527716) (lf 860263) (lf 860263))) (node (node (lf 3288473615) (lf 1335326) (lf 3288473615) (lf 3288473615)) (node (lf 11879686289) (lf 98961281417246) (lf 11879686289) (lf 11879686289)) (node (lf 61028197556295) (lf 91268592222216) (lf 61028197556295) (lf 61028197556295)) (node (lf 16577880275) (lf 17181311024) (lf 16577880275) (lf 16577880275))) (node (node (lf 118209782161559) (lf 109964249645128) (lf 118209782161559) (lf 118209782161559)) (node (lf 1515577) (lf 7896161338824648720460) (lf 1515577) (lf 1515577)) (node (lf 1761367) (lf 114358605185036) (lf 1761367) (lf 1761367)) (node (lf 17249001711) (lf 17181491270) (lf 17249001711) (lf 17249001711)))) (node (node (node (lf 10000343173) (lf 3522875) (lf 10000343173) (lf 10000343173)) (node (lf 12282290311) (lf 900803493189894168) (lf 12282290311) (lf 12282290311)) (node (lf 581699) (lf 11007123492) (lf 581699) (lf 581699)) (node (lf 1990887) (lf 6493992586751244533782) (lf 1990887) (lf 1990887))) (node (node (lf 7453250302387237781643) (lf 3375473) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8707709976289488486564) (lf 105565330604086) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8560226109437932765320) (lf 140751448268880) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7315693645) (lf 96768163708966) (lf 7315693645) (lf 7315693645))) (node (node (lf 114910844559503) (lf 13422362691) (lf 114910844559503) (lf 114910844559503)) (node (lf 64325255864371) (lf 1008923970718318622) (lf 64325255864371) (lf 64325255864371)) (node (lf 5436465225) (lf 1153029265873731592) (lf 5436465225) (lf 5436465225)) (node (lf 139104664461525) (lf 114361557975096) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 3825410069) (lf 9663922192) (lf 3825410069) (lf 3825410069)) (node (lf 106115288703129) (lf 882790748243132424) (lf 106115288703129) (lf 106115288703129)) (node (lf 1108007568553853078) (lf 6125057700878335901710) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3162371) (lf 1153051260938453072) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4764852231) (lf 3227975) (lf 4764852231) (lf 4764852231)) (node (lf 11879620745) (lf 864774696573861912) (lf 11879620745) (lf 11879620745)) (node (lf 117111747322053) (lf 1107976778201088038) (lf 117111747322053) (lf 117111747322053)) (node (lf 6778560549) (lf 127553416003606) (lf 6778560549) (lf 6778560549))) (node (node (lf 918813498284261508) (lf 3187075) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 91277957943850287122169894) (lf 13422411848) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 59928820162573) (lf 1071986461941547116) (lf 59928820162573) (lf 59928820162573)) (node (lf 1067481769849749676) (lf 129753513033766) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 14161207443) (lf 16912769148) (lf 14161207443) (lf 14161207443)) (node (lf 134702591025301) (lf 7527172396562072010796) (lf 134702591025301) (lf 134702591025301)) (node (lf 123709085524113) (lf 135249057988616) (lf 123709085524113) (lf 123709085524113)) (node (lf 13798700558169410289718) (lf 9002902928456405270596) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 2080563215) (lf 864770297587548176) (lf 2080563215) (lf 2080563215)) (node (lf 1564851) (lf 936833944040112140) (lf 1564851) (lf 1564851)) (node (lf 1827019) (lf 7674674275065304383502) (lf 1827019) (lf 1827019)) (node (lf 3326217) (lf 17181884534) (lf 3326217) (lf 3326217)))) (node (node (node (lf 40133315338245) (lf 3539279) (lf 40133315338245) (lf 40133315338245)) (node (lf 3154485291) (lf 14362001438) (lf 3154485291) (lf 3154485291)) (node (lf 118210990497927) (lf 12349300792) (lf 118210990497927) (lf 118210990497927)) (node (lf 7449927751) (lf 9076590807967389319204) (lf 7449927751) (lf 7449927751))) (node (node (lf 96216999387275) (lf 878297594512916496) (lf 96216999387275) (lf 96216999387275)) (node (lf 35737416622125) (lf 138552693194836) (lf 35737416622125) (lf 35737416622125)) (node (lf 121510062301325) (lf 6789041405042750504968) (lf 121510062301325) (lf 121510062301325)) (node (lf 7449944113) (lf 7674737344151785357360) (lf 7449944113) (lf 7449944113))) (node (node (lf 954862087250813074) (lf 107213927071788) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 93696104730989123407855654) (lf 864790089736650804) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 46734814781461) (lf 6493992581253686394892) (lf 46734814781461) (lf 46734814781461)) (node (lf 206715971502136) (lf 1153049061109858372) (lf 206715971502136) (lf 206715971502136))) (node (node (lf 319523) (lf 9297942718657935556624) (lf 319523) (lf 319523)) (node (lf 16980123837) (lf 936833944174329870) (lf 16980123837) (lf 16980123837)) (node (lf 14832804045) (lf 130851414065166) (lf 14832804045) (lf 14832804045)) (lf 3178789))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3162407) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1351717) (lf 7084369458605781860368) (lf 1351717) (lf 1351717)) (node (lf 1564735) (lf 1098963530759962638) (lf 1564735) (lf 1564735)) (node (lf 6510338079) (lf 8781713106670514438158) (lf 6510338079) (lf 6510338079))) (node (node (lf 9740205143287027277830) (lf 3424599) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 11611234443) (lf 100067101294636) (lf 11611234443) (lf 11611234443)) (node (lf 8486466154191170060422) (lf 1107986673805738040) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040927463) (lf 8560118002699601379364) (lf 16040927463) (lf 16040927463))) (node (node (lf 95667176464522) (lf 79170072240144) (lf 95667176464522) (lf 95667176464522)) (node (lf 4362477613) (lf 819749693805658142) (lf 4362477613) (lf 4362477613)) (node (lf 130306960629901) (lf 7231790284410349322248) (lf 130306960629901) (lf 130306960629901)) (node (lf 7047094321) (lf 8560226095687728234544) (lf 7047094321) (lf 7047094321))) (node (node (lf 30238650343447) (lf 900827139535339566) (lf 30238650343447) (lf 30238650343447)) (node (lf 135802102669463) (lf 8265096207105371308084) (lf 135802102669463) (lf 135802102669463)) (node (lf 134704470319301) (lf 7305703363693911605260) (lf 134704470319301) (lf 134704470319301)) (node (lf 14020088513050675347548) (lf 8560226107782356140102) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 1089541) (lf 3391797) (lf 1089541) (lf 1089541)) (node (lf 8412526040113556504708) (lf 100065759117336) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 11806208975238779568176) (lf 936833944711200790) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 140752589668560) (lf 107762072190996) (lf 140752589668560) (lf 140752589668560))) (node (node (lf 13490069641) (lf 3514795) (lf 13490069641) (lf 13490069641)) (node (lf 90673421238059478307651596) (lf 123156980039726) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 128106595147973) (lf 1098987171132375110) (lf 128106595147973) (lf 128106595147973)) (node (lf 128108541542600) (lf 17181212708) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 44531361882121) (lf 11678277678) (lf 44531361882121) (lf 44531361882121)) (node (lf 3691421747) (lf 1135007169977434142) (lf 3691421747) (lf 3691421747)) (node (lf 100949364644900102929465414) (lf 96766150443016) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 8389566579) (lf 9003074054247129382960) (lf 8389566579) (lf 8389566579))) (node (node (lf 963870386017198226) (lf 1135019269370642508) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 3825655833) (lf 85221681618958) (lf 3825655833) (lf 3825655833)) (node (lf 12618104422856248672278) (lf 135249326424076) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16577847519) (lf 127557308317776) (lf 16577847519) (lf 16577847519)))) (node (node (node (lf 13221601413) (lf 3473729) (lf 13221601413) (lf 13221601413)) (node (lf 8486322024707295297670) (lf 1008889885857398808) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1663171) (lf 140748495478820) (lf 1663171) (lf 1663171)) (node (lf 1925283) (lf 91269531746326) (lf 1925283) (lf 1925283))) (node (node (lf 9887652990688889487364) (lf 3539313) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1433647) (lf 117659958689846) (lf 1433647) (lf 1433647)) (node (lf 5302231115) (lf 15973179502) (lf 5302231115) (lf 5302231115)) (node (lf 68726792233005) (lf 1153029267886997542) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 936828446616682632) (lf 1335374) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 64324987297813) (lf 7895990184446622285868) (lf 64324987297813) (lf 64324987297813)) (node (lf 53331750395977) (lf 114358336749576) (lf 53331750395977) (lf 53331750395977)) (node (lf 1135041812513980596) (lf 1153035866164822072) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 101715094462601) (lf 105562780467216) (lf 101715094462601) (lf 101715094462601)) (node (lf 499755) (lf 1062934733338279944) (lf 499755) (lf 499755)) (node (lf 761883) (lf 90169483231246) (lf 761883) (lf 761883)) (node (lf 3326211) (lf 134155988795496) (lf 3326211) (lf 3326211)))) (node (node (node (lf 10134560903) (lf 3457353) (lf 10134560903) (lf 10134560903)) (node (lf 12416589961) (lf 1134990677303214104) (lf 12416589961) (lf 12416589961)) (node (lf 8412670172896167502018) (lf 936845489918836784) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16443613413) (lf 8781695096670051434518) (lf 16443613413) (lf 16443613413))) (node (node (lf 1171471) (lf 3441021) (lf 1171471) (lf 1171471)) (node (lf 96218744414351) (lf 13690847308) (lf 96218744414351) (lf 96218744414351)) (node (lf 100344827939109294114947084) (lf 1099009161364930670) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7449960495) (lf 9003074048749571244070) (lf 7449960495) (lf 7449960495))) (node (node (lf 29138736029701) (lf 105564055535646) (lf 29138736029701) (lf 29138736029701)) (node (lf 9002857885867424759956) (lf 9298113870836938735660) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1008921229187940496) (lf 9003074032256896827400) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 16577650871) (lf 8781587035567761784900) (lf 16577650871) (lf 16577650871))) (node (node (lf 6509813785) (lf 6420241635954756255760) (lf 6509813785) (lf 6509813785)) (node (lf 1400987) (lf 1098963530625744908) (lf 1400987) (lf 1400987)) (node (lf 999920077649821850) (lf 1153029266276384782) (lf 999920077649821850) (lf 999920077649821850)) (lf 3244301)))) (node (node (node (node (lf 1335429) (lf 3309863) (lf 1335429) (lf 1335429)) (node (lf 10773348923200854310916) (lf 900799095546380304) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 4228309039) (lf 882790749048438804) (lf 4228309039) (lf 4228309039)) (node (lf 15101321431) (lf 6789140490831622602772) (lf 15101321431) (lf 15101321431))) (node (node (lf 110510650499207) (lf 3359067) (lf 110510650499207) (lf 110510650499207)) (node (lf 15771984011) (lf 11543363628) (lf 15771984011) (lf 15771984011)) (node (lf 57729259987013) (lf 13154607172) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577847527) (lf 107763145932836) (lf 16577847527) (lf 16577847527))) (node (node (lf 9346855575561) (lf 10939990040) (lf 9346855575561) (lf 9346855575561)) (node (lf 11879702701) (lf 819750793317302302) (lf 11879702701) (lf 11879702701)) (node (lf 8707854109071898132620) (lf 8707529810309797806088) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1657385142991847472) (lf 9076734929752535203888) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 47832446984211) (lf 918841538447507508) (lf 47832446984211) (lf 47832446984211)) (node (lf 135801968320663) (lf 8265105215404137693238) (lf 135801968320663) (lf 135801968320663)) (node (lf 134704470204565) (lf 7231952416195958210572) (lf 134704470204565) (lf 134704470204565)) (node (lf 114852565098911132447113276) (lf 9076734941847163109446) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 4630585349) (lf 3408183) (lf 4630585349) (lf 4630585349)) (node (lf 10846928735012479320070) (lf 10201186328) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 869299194305118384) (lf 1098963531296833558) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 106994141370981130044981282) (lf 9002947938064399990804) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 80396297311661228071944203) (lf 3228003) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 130304007577765) (lf 109963242962996) (lf 130304007577765) (lf 130304007577765)) (node (lf 128106595147913) (lf 1044949473161969744) (lf 128106595147913) (lf 128106595147913)) (node (lf 15906726091) (lf 9076843009546522525732) (lf 15906726091) (lf 15906726091))) (node (node (lf 3288473609) (lf 12215148598) (lf 3288473609) (lf 3288473609)) (node (lf 16308936883) (lf 109956397858846) (lf 16308936883) (lf 16308936883)) (node (lf 100949364644900102929432590) (lf 7674674271766769500168) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8389566517) (lf 107764488110136) (lf 8389566517) (lf 8389566517))) (node (node (lf 1253401) (lf 684626310210977808) (lf 1253401) (lf 1253401)) (node (lf 106115288719541) (lf 107762542403652) (lf 106115288719541) (lf 106115288719541)) (node (lf 135804653068487) (lf 1153051256375050252) (lf 135804653068487) (lf 135804653068487)) (node (lf 140753462083774) (lf 135253889826896) (lf 140753462083774) (lf 140753462083774)))) (node (node (node (lf 7231862348606289805445) (lf 3178821) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 15637733541) (lf 9297933715856727310360) (lf 15637733541) (lf 15637733541)) (node (lf 55531042054213) (lf 891803996086911014) (lf 55531042054213) (lf 55531042054213)) (node (lf 1876069) (lf 101165136543766) (lf 1876069) (lf 1876069))) (node (node (lf 112709673787531) (lf 3375481) (lf 112709673787531) (lf 112709673787531)) (node (lf 61026184060967) (lf 112163071557696) (lf 61026184060967) (lf 61026184060967)) (node (lf 15772246155) (lf 1062977065811017832) (lf 15772246155) (lf 15772246155)) (node (lf 130307900154029) (lf 114360350015526) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 936845489248239752) (lf 14227767363) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 93091568025198314593222676) (lf 9297969755648862617644) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 5436448785) (lf 9002947931467330224136) (lf 5436448785) (lf 5436448785)) (node (lf 1135041811574325428) (lf 134152767569976) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 101165338640532) (lf 116557896908816) (lf 101165338640532) (lf 101165338640532)) (node (lf 417835) (lf 698140415009931276) (lf 417835) (lf 417835)) (node (lf 778267) (lf 9076536752677232869390) (lf 778267) (lf 778267)) (node (lf 3482023) (lf 134156257230956) (lf 3482023) (lf 3482023)))) (node (node (node (lf 11208351879) (lf 3457357) (lf 11208351879) (lf 11208351879)) (node (lf 828759099600830600) (lf 12080021534) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 8412670172895966150788) (lf 1071953478740197424) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16443547813) (lf 8560036937906308562980) (lf 16443547813) (lf 16443547813))) (node (node (lf 43432789794827) (lf 3383707) (lf 43432789794827) (lf 43432789794827)) (node (lf 7010555477762724118670) (lf 138552156323916) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 114912724082829) (lf 140753864188020) (lf 114912724082829) (lf 114912724082829)) (node (lf 16040943791) (lf 8781478938181588418608) (lf 16040943791) (lf 16040943791))) (node (node (lf 117110136283283) (lf 878297596391964716) (lf 117110136283283) (lf 117110136283283)) (node (lf 1499191) (lf 819750794927980590) (lf 1499191) (lf 1499191)) (node (lf 16309199059) (lf 6051171644292049518604) (lf 16309199059) (lf 16309199059)) (node (lf 7986913337) (lf 127556503011396) (lf 7986913337) (lf 7986913337))) (node (node (lf 4362280977) (lf 9297933711458680799248) (lf 4362280977) (lf 4362280977)) (node (lf 4362575917) (lf 698140415144149006) (lf 4362575917) (lf 4362575917)) (node (lf 8389402717) (lf 8707800029585975410702) (lf 8389402717) (lf 8389402717)) (lf 3359007)))) (node (node (node (node (lf 1335431) (lf 3457325) (lf 1335431) (lf 1335431)) (node (lf 11611185285) (lf 9298077826646756917264) (lf 11611185285) (lf 11611185285)) (node (lf 12953575599) (lf 1062934734143586324) (lf 12953575599) (lf 12953575599)) (node (lf 6510321745) (lf 8707655917696434176020) (lf 6510321745) (lf 6510321745))) (node (node (lf 84122371432581) (lf 3490139) (lf 84122371432581) (lf 84122371432581)) (node (lf 24741897609229) (lf 138550008840236) (lf 24741897609229) (lf 24741897609229)) (node (lf 57729259986953) (lf 1098986071620747332) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577781927) (lf 8560181053094384680996) (lf 16577781927) (lf 16577781927))) (node (node (lf 1140973577) (lf 810737553325326360) (lf 1140973577) (lf 1140973577)) (node (lf 11879702673) (lf 1008901980485435422) (lf 11879702673) (lf 11879702673)) (node (lf 61028331806791) (lf 90169080578056) (lf 61028331806791) (lf 61028331806791)) (node (lf 16577896691) (lf 130853695766576) (lf 16577896691) (lf 16577896691))) (node (node (lf 118207768879251) (lf 963877535526600768) (lf 118207768879251) (lf 118207768879251)) (node (lf 9076626847213796245654) (lf 7822338331533634011208) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1098995421161226388) (lf 107761535320076) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1153060609204125884) (lf 130855172161606) (lf 1153060609204125884) (lf 1153060609204125884)))) (node (node (node (lf 4630683653) (lf 3359035) (lf 4630683653) (lf 4630683653)) (node (lf 12282355879) (lf 138548666662936) (lf 12282355879) (lf 12282355879)) (node (lf 1153027620231119024) (lf 828752501791981604) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1876163) (lf 134150351650836) (lf 1876163) (lf 1876163))) (node (node (lf 11476787339) (lf 3457387) (lf 11476787339) (lf 11476787339)) (node (lf 130303739076749) (lf 117659824472116) (lf 130303739076749) (lf 130303739076749)) (node (lf 128107132035209) (lf 1071971070926241872) (lf 128107132035209) (lf 128107132035209)) (node (lf 1071986469458493610) (lf 1153055656032239652) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 79724190736521) (lf 12885450816) (lf 79724190736521) (lf 79724190736521)) (node (lf 8929043885775664726162) (lf 117653516173342) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 5436465229) (lf 107761266884616) (lf 5436465229) (lf 5436465229)) (node (lf 139104664576213) (lf 108863999754296) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 3825410071) (lf 7379382255796850196496) (lf 3825410071) (lf 3825410071)) (node (lf 106115288719513) (lf 698136016694919176) (lf 106115288719513) (lf 106115288719513)) (node (lf 999917328870719638) (lf 7231799294908138962958) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 17248821441) (lf 9003056057440805912656) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 2617319431) (lf 3342661) (lf 2617319431) (lf 2617319431)) (node (lf 12416508041) (lf 7379517368183718068248) (lf 12416508041) (lf 12416508041)) (node (lf 97926681079912863791333380) (lf 1062940781927301158) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315693605) (lf 114359276273686) (lf 7315693605) (lf 7315693605))) (node (node (lf 112711552868493) (lf 3473785) (lf 112711552868493) (lf 112711552868493)) (node (lf 34637770711055) (lf 123158187999296) (lf 34637770711055) (lf 34637770711055)) (node (lf 42336231399437) (lf 140753058881640) (lf 42336231399437) (lf 42336231399437)) (node (lf 139104127393965) (lf 9076734924254977064998) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 12013707411) (lf 15033720928) (lf 12013707411) (lf 12013707411)) (node (lf 134702322573461) (lf 864785691690139692) (lf 134702322573461) (lf 134702322573461)) (node (lf 123709085556937) (lf 129751499767816) (lf 123709085556937) (lf 123709085556937)) (node (lf 7986798679) (lf 1153051259327840312) (lf 7986798679) (lf 7986798679))) (node (node (lf 253979) (lf 774698303697960976) (lf 253979) (lf 253979)) (node (lf 1548467) (lf 828747552983023628) (lf 1548467) (lf 1548467)) (node (lf 1810635) (lf 7674638246268285353998) (lf 1810635) (lf 1810635)) (node (lf 3211529) (lf 17181818990) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13356032135) (lf 3440975) (lf 13356032135) (lf 13356032135)) (node (lf 1044936280432230536) (lf 13690830878) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 98531217821732469624815622) (lf 882806692436803640) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7047274567) (lf 96768029491236) (lf 7047274567) (lf 7047274567))) (node (node (lf 81604190059559036492267526) (lf 774708755769425936) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 8781505959783715618958) (lf 16912449614) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 130306155323589) (lf 7674476113383164837896) (lf 130306155323589) (lf 130306155323589)) (node (lf 7449976913) (lf 107763951239216) (lf 7449976913) (lf 7449976913))) (node (node (lf 117110136283269) (lf 918828892922937388) (lf 117110136283269) (lf 117110136283269)) (node (lf 30239992635415) (lf 9298113871936450363438) (lf 30239992635415) (lf 30239992635415)) (node (lf 16309182611) (lf 9002677717688710758412) (lf 16309182611) (lf 16309182611)) (node (lf 1693418338862825528) (lf 135253084520516) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 10625756967207314849808) (lf 7527055287578597376016) (lf 10625756967207314849808) (lf 10625756967207314849808)) (node (lf 8389107757) (lf 828747553117241358) (lf 8389107757) (lf 8389107757)) (node (lf 15101305045) (lf 1153035863346249742) (lf 15101305045) (lf 15101305045)) (lf 3490079)))) (node (node (node (node (lf 1597579) (lf 3506479) (lf 1597579) (lf 1597579)) (node (lf 15369281669) (lf 10200793112) (lf 15369281669) (lf 15369281669)) (node (lf 1564847) (lf 792718756635082774) (lf 1564847) (lf 1564847)) (node (lf 1153045214564942032) (lf 8707691946493453205524) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 110511187370117) (lf 3408225) (lf 110511187370117) (lf 110511187370117)) (node (lf 59926672416781) (lf 112161863598126) (lf 59926672416781) (lf 59926672416781)) (node (lf 57729796874249) (lf 13288824902) (lf 57729796874249) (lf 57729796874249)) (node (lf 860261) (lf 129753378816036) (lf 860261) (lf 860261))) (node (node (lf 5435957263) (lf 548894) (lf 5435957263) (lf 5435957263)) (node (lf 106114751766673) (lf 954862082686615582) (lf 106114751766673) (lf 106114751766673)) (node (lf 43435743043599) (lf 8707610875103090622472) (lf 43435743043599) (lf 43435743043599)) (node (lf 16577880243) (lf 8707908134668730171440) (lf 16577880243) (lf 16577880243))) (node (node (lf 118209782145171) (lf 112161125417036) (lf 118209782145171) (lf 118209782145171)) (node (lf 35737953558581) (lf 9298167931624653324364) (lf 35737953558581) (lf 35737953558581)) (node (lf 47834326425623) (lf 8707800028486463782924) (lf 47834326425623) (lf 47834326425623)) (node (lf 17249001695) (lf 1153049061244076102) (lf 17249001695) (lf 17249001695)))) (node (node (node (lf 11074084997) (lf 3350935) (lf 11074084997) (lf 11074084997)) (node (lf 15503646887) (lf 918817891967811608) (lf 15503646887) (lf 15503646887)) (node (lf 614467) (lf 1044925283906158628) (lf 614467) (lf 614467)) (node (lf 1892547) (lf 6789140491931134230550) (lf 1892547) (lf 1892547))) (node (node (lf 1155085) (lf 3408241) (lf 1155085) (lf 1155085)) (node (lf 8707655931444491223180) (lf 109963377180726) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1044945627757707400) (lf 15570108443) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7315693613) (lf 7674674288259443916838) (lf 7315693613) (lf 7315693613))) (node (node (lf 97316510998665) (lf 13423370312) (lf 97316510998665) (lf 97316510998665)) (node (lf 64324987412517) (lf 1135024762163740702) (lf 64324987412517) (lf 64324987412517)) (node (lf 44535523123217) (lf 7674737322161552801800) (lf 44535523123217) (lf 44535523123217)) (node (lf 139104664461493) (lf 8707800052675719594040) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 31337759285257) (lf 94567664025616) (lf 31337759285257) (lf 31337759285257)) (node (lf 12416622745) (lf 891797947497889800) (lf 12416622745) (lf 12416622745)) (node (lf 9076798001593970114710) (lf 6493992582353198022670) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3187075) (lf 1153052360450097232) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2617434119) (lf 3293511) (lf 2617434119) (lf 2617434119)) (node (lf 15637815461) (lf 900803493592891416) (lf 15637815461) (lf 15637815461)) (node (lf 112713432342661) (lf 140748629696550) (lf 112713432342661) (lf 112713432342661)) (node (lf 15906709733) (lf 129752439291926) (lf 15906709733) (lf 15906709733))) (node (node (lf 7527046280383705464964) (lf 3219847) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 91277957943850287122169870) (lf 116561655005256) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 59928551661581) (lf 1099008061853302892) (lf 59928551661581) (lf 59928551661581)) (node (lf 1135037413930401964) (lf 130853024677926) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 7748434236364146507923) (lf 16912449603) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 103915996881045) (lf 7822338316140471222316) (lf 103915996881045) (lf 103915996881045)) (node (lf 123159329734856) (lf 17180983304) (lf 123159329734856) (lf 123159329734856)) (node (lf 16577880279) (lf 1153030369411907652) (lf 16577880279) (lf 16577880279))) (node (node (lf 4228112399) (lf 900799095143383056) (lf 4228112399) (lf 4228112399)) (node (lf 1564843) (lf 10403020812) (lf 1564843) (lf 1564843)) (node (lf 1826971) (lf 101164599672846) (lf 1826971) (lf 1826971)) (node (lf 3490059) (lf 8781713156148537688168) (lf 3490059) (lf 3490059)))) (node (node (node (lf 9739988966106397196292) (lf 3391829) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 7181017131) (lf 15033171998) (lf 7181017131) (lf 7181017131)) (node (lf 127008023044231) (lf 1062950677531951160) (lf 127008023044231) (lf 127008023044231)) (node (lf 7449927719) (lf 1153018272636338212) (lf 7449927719) (lf 7449927719))) (node (node (lf 96216999387271) (lf 900827137522073616) (lf 96216999387271) (lf 96216999387271)) (node (lf 3288719405) (lf 123159664394326) (lf 3288719405) (lf 3288719405)) (node (lf 130306155323533) (lf 78074452492296) (lf 130306155323533) (lf 130306155323533)) (node (lf 7449747505) (lf 108863462883376) (lf 7449747505) (lf 7449747505))) (node (node (lf 7822230218758660702340) (lf 1135001675037114412) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 93696104730989123407855638) (lf 7822284277342989189172) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 51132995510293) (lf 6789140486433576091660) (lf 51132995510293) (lf 51132995510293)) (node (lf 1024123) (lf 9003074065242245660740) (lf 1024123) (lf 1024123))) (node (node (lf 1351843) (lf 7084360451406527102992) (lf 1351843) (lf 1351843)) (node (lf 12685058221) (lf 10403037198) (lf 12685058221) (lf 12685058221)) (node (lf 16980353237) (lf 134149948997646) (lf 16980353237) (lf 16980353237)) (lf 3195173))))) (node (node (node (node (node (lf 1106053) (lf 3211559) (lf 1106053) (lf 1106053)) (node (lf 29140078338053) (lf 7527091316375616405520) (lf 29140078338053) (lf 29140078338053)) (node (lf 4362592311) (lf 140747891392526) (lf 4362592311) (lf 4362592311)) (node (lf 6376054863) (lf 1153051256509267982) (lf 6376054863) (lf 6376054863))) (node (node (lf 9740205143287027277828) (lf 3473751) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 15772000427) (lf 105564659515436) (lf 15772000427) (lf 15772000427)) (node (lf 1035945575395639430) (lf 140749837656120) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16577798375) (lf 8707691955289546227748) (lf 16577798375) (lf 16577798375))) (node (node (lf 95667176464518) (lf 107212048023568) (lf 95667176464518) (lf 95667176464518)) (node (lf 3288702993) (lf 864785690750451742) (lf 3288702993) (lf 3288702993)) (node (lf 8707854109071898132676) (lf 7305577260705321746440) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1657385143260479568) (lf 8707800048277673082928) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 47830836387863) (lf 918841538044854318) (lf 47830836387863) (lf 47830836387863)) (node (lf 100617327796375) (lf 9298113875234985246772) (lf 100617327796375) (lf 100617327796375)) (node (lf 117112149942421) (lf 7674638245168773726220) (lf 117112149942421) (lf 117112149942421)) (node (lf 14020088513050675347516) (lf 8707800060372300988486) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 872488965) (lf 3424565) (lf 872488965) (lf 872488965)) (node (lf 1368103) (lf 105563317338136) (lf 1368103) (lf 1368103)) (node (lf 141300197728441) (lf 10403102742) (lf 141300197728441) (lf 141300197728441)) (node (lf 140752589652176) (lf 9002893894868871446548) (lf 140752589652176) (lf 140752589652176))) (node (node (lf 13490135177) (lf 3539297) (lf 13490135177) (lf 13490135177)) (node (lf 90673421238059478307602444) (lf 138550143057966) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 110514274869385) (lf 1107994370387132486) (lf 110514274869385) (lf 110514274869385)) (node (lf 7449976939) (lf 8707908128071660404772) (lf 7449976939) (lf 7449976939))) (node (node (lf 3288473613) (lf 13087653934) (lf 3288473613) (lf 3288473613)) (node (lf 7717969971) (lf 918839882200645662) (lf 7717969971) (lf 7717969971)) (node (lf 100948774286038799349235726) (lf 8707655911099364409352) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 7852679253) (lf 1153051258790969392) (lf 7852679253) (lf 7852679253))) (node (node (lf 7896026202252887867526) (lf 123156241842254) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 4362543157) (lf 90170356359204) (lf 4362543157) (lf 4362543157)) (node (lf 135804116164807) (lf 17181016076) (lf 135804116164807) (lf 135804116164807)) (node (lf 140753999085790) (lf 129756331606096) (lf 140753999085790) (lf 140753999085790)))) (node (node (node (lf 11074183301) (lf 3506497) (lf 11074183301) (lf 11074183301)) (node (lf 11879637157) (lf 1134990677302820888) (lf 11879637157) (lf 11879637157)) (node (lf 1728707) (lf 792724804284579878) (lf 1728707) (lf 1728707)) (node (lf 1990851) (lf 96767089967126) (lf 1990851) (lf 1990851))) (node (node (lf 9887797105876965343236) (lf 3391859) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 26941189349415) (lf 123157516910646) (lf 26941189349415) (lf 26941189349415)) (node (lf 5302214667) (lf 16375832692) (lf 5302214667) (lf 5302214667)) (node (lf 110016824868412175078228012) (lf 7674737338654227218470) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 7674638247921714299016) (lf 639043) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 93089501971846011145191444) (lf 7084360466799689891884) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 5436448841) (lf 8560226073697495678984) (lf 5436448841) (lf 5436448841)) (node (lf 1135041812513849524) (lf 127555697705016) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 101715094446217) (lf 109960827043856) (lf 101715094446217) (lf 101715094446217)) (node (lf 516147) (lf 1071941932593037320) (lf 516147) (lf 516147)) (node (lf 778323) (lf 8560027918612425900046) (lf 778323) (lf 778323)) (node (lf 3350935) (lf 135255500439656) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11208302727) (lf 3375437) (lf 11208302727) (lf 11208302727)) (node (lf 15637881009) (lf 8265105198911463276568) (lf 15637881009) (lf 15637881009)) (node (lf 7822338331541218279556) (lf 11812429872) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15906676933) (lf 6494001601647080685604) (lf 15906676933) (lf 15906676933))) (node (node (lf 25840603766799) (lf 3473789) (lf 25840603766799) (lf 25840603766799)) (node (lf 131403384971431) (lf 116561923440716) (lf 131403384971431) (lf 131403384971431)) (node (lf 100344827939109294114897932) (lf 1108016360619688046) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7449927759) (lf 7674674293757002055728) (lf 7449927759) (lf 7449927759))) (node (node (lf 46732801155093) (lf 10939383838) (lf 46732801155093) (lf 46732801155093)) (node (lf 9002839869819446395028) (lf 9298122878036193493036) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1728595) (lf 1153051256106614792) (lf 1728595) (lf 1728595)) (node (lf 135805189939383) (lf 9002947964452679057476) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 4362330129) (lf 7084324422609508073488) (lf 4362330129) (lf 4362330129)) (node (lf 855787295240175770) (lf 1107970729880502284) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1810525) (lf 108861181181966) (lf 1810525) (lf 1810525)) (lf 3162383)))) (node (node (node (node (lf 1597573) (lf 3326247) (lf 1597573) (lf 1597573)) (node (lf 10773348927598900822020) (lf 7896107262643771342864) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 4228309023) (lf 891797948303196180) (lf 4228309023) (lf 4228309023)) (node (lf 1843423) (lf 8560027921910960783380) (lf 1843423) (lf 1843423))) (node (node (lf 10268778631) (lf 3391835) (lf 10268778631) (lf 10268778631)) (node (lf 1417261) (lf 116559775957036) (lf 1417261) (lf 1417261)) (node (lf 40136939708425) (lf 1044942876092203076) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040911047) (lf 8560172045895129923620) (lf 16040911047) (lf 16040911047))) (node (node (lf 1140973581) (lf 10201096216) (lf 1140973581) (lf 1140973581)) (node (lf 106114751783085) (lf 864786790262095902) (lf 106114751783085) (lf 106114751783085)) (node (lf 8707854107422429315212) (lf 82472499068936) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1657384043480219696) (lf 1153035865627951152) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 30238650327047) (lf 900827140743299136) (lf 30238650327047) (lf 30238650327047)) (node (lf 7010591510958326464662) (lf 1008911876090347584) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1098999269653364932) (lf 7674674273965792755724) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 141304224719085) (lf 1153035867104346182) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 1409392645) (lf 3424567) (lf 1409392645) (lf 1409392645)) (node (lf 10847144912193109418018) (lf 116558433779736) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 9445602264933595545776) (lf 1107970730551590934) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1892581) (lf 127553281785876) (lf 1892581) (lf 1892581))) (node (node (lf 9597722763) (lf 3309923) (lf 9597722763) (lf 9597722763)) (node (lf 130304007577741) (lf 112162266251316) (lf 130304007577741) (lf 130304007577741)) (node (lf 128107132035269) (lf 1062963868517138459) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040943819) (lf 1153049058962374692) (lf 16040943819) (lf 16040943819))) (node (node (lf 5435957257) (lf 12214362166) (lf 5435957257) (lf 5435957257)) (node (lf 12282388627) (lf 963880277192015902) (lf 12282388627) (lf 12282388627)) (node (lf 1712209) (lf 101164197019656) (lf 1712209) (lf 1712209)) (node (lf 7852564533) (lf 8707746009480191049784) (lf 7852564533) (lf 7852564533))) (node (node (lf 1677910037) (lf 6420151563962208682000) (lf 1677910037) (lf 1677910037)) (node (lf 12416639157) (lf 129752774959212) (lf 12416639157) (lf 12416639157)) (node (lf 122609976533143) (lf 1153055654421626892) (lf 122609976533143) (lf 122609976533143)) (node (lf 135255903944894) (lf 17181573200) (lf 135255903944894) (lf 135255903944894)))) (node (node (node (lf 1105927) (lf 3195205) (lf 1105927) (lf 1105927)) (node (lf 12416589991) (lf 783709903281045528) (lf 12416589991) (lf 12416589991)) (node (lf 46734143692805) (lf 936839992360697894) (lf 46734143692805) (lf 46734143692805)) (node (lf 7047258181) (lf 107762206408726) (lf 7047258181) (lf 7047258181))) (node (node (lf 112711552835723) (lf 3408249) (lf 112711552835723) (lf 112711552835723)) (node (lf 61026184060943) (lf 12885540928) (lf 61026184060943) (lf 61026184060943)) (node (lf 1053954476615417994) (lf 1071984265065775208) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 139104127590605) (lf 8707800042780114944038) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1204243) (lf 14362632278) (lf 1204243) (lf 1204243)) (node (lf 101716973740197) (lf 7822239236948668891180) (lf 101716973740197) (lf 101716973740197)) (node (lf 6510223433) (lf 9076734907762302648328) (lf 6510223433) (lf 6510223433)) (node (lf 2023543) (lf 135252279214136) (lf 2023543) (lf 2023543))) (node (node (lf 101165338640520) (lf 117657408552976) (lf 101165338640520) (lf 101165338640520)) (node (lf 1007659) (lf 738675560435449868) (lf 1007659) (lf 1007659)) (node (lf 104576584825608356753915930) (lf 7231871352502177021966) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3547567) (lf 135255768875116) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13355835527) (lf 3490125) (lf 13355835527) (lf 13355835527)) (node (lf 1044936280432230564) (lf 12214255646) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 1630279) (lf 1098975076504469552) (lf 1630279) (lf 1630279)) (node (lf 15369543845) (lf 8707610890496253411364) (lf 15369543845) (lf 15369543845))) (node (node (lf 43432789794823) (lf 10939924496) (lf 43432789794823) (lf 43432789794823)) (node (lf 8781505959783715651750) (lf 14227767374) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 130305886871749) (lf 140753998405750) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040911023) (lf 9002839867066505691184) (lf 16040911023) (lf 16040911023))) (node (node (lf 99516071190661) (lf 810742501865848876) (lf 99516071190661) (lf 99516071190661)) (node (lf 65424767508531) (lf 864786791201767470) (lf 65424767508531) (lf 65424767508531)) (node (lf 14295916691) (lf 6789041407241773760524) (lf 14295916691) (lf 14295916691)) (node (lf 7986815033) (lf 129755526299716) (lf 7986815033) (lf 7986815033))) (node (node (lf 6509764625) (lf 6715398548333900709904) (lf 6509764625) (lf 6509764625)) (node (lf 8389140541) (lf 738675560569667598) (lf 8389140541) (lf 8389140541)) (node (lf 6241820749) (lf 8781587005880947834894) (lf 6241820749) (lf 6241820749)) (lf 3408159)))) (node (node (node (node (lf 1597575) (lf 3359023) (lf 1597575) (lf 1597575)) (node (lf 15369347237) (lf 954842291477528592) (lf 15369347237) (lf 15369347237)) (node (lf 1581247) (lf 1071941933398343700) (lf 1581247) (lf 1581247)) (node (lf 1585320401457348688) (lf 9002803822876323872788) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 9731907717) (lf 3539291) (lf 9731907717) (lf 9731907717)) (node (lf 26941055082509) (lf 98967723868206) (lf 26941055082509) (lf 26941055082509)) (node (lf 57729796874309) (lf 1107993270875504708) (lf 57729796874309) (lf 57729796874309)) (node (lf 15503777959) (lf 1153030367264423972) (lf 15503777959) (lf 15503777959))) (node (node (lf 26939175854089) (lf 963877532842246168) (lf 26939175854089) (lf 26939175854089)) (node (lf 106114751783057) (lf 1135002771930857502) (lf 106114751783057) (lf 106114751783057)) (node (lf 44535523106831) (lf 1153011673687425032) (lf 44535523106831) (lf 44535523106831)) (node (lf 16443662547) (lf 134152230699056) (lf 16443662547) (lf 16443662547))) (node (node (lf 100615582834823) (lf 1135012670153392192) (lf 100615582834823) (lf 100615582834823)) (node (lf 9076653869361651826838) (lf 963880277192065096) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9003002017000365523092) (lf 7674737324360576057356) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1153060608667254972) (lf 134153707094086) (lf 1153060608667254972) (lf 1153060608667254972)))) (node (node (node (lf 4630814725) (lf 3391803) (lf 4630814725) (lf 4630814725)) (node (lf 11745419399) (lf 783709901133430808) (lf 11745419399) (lf 11745419399)) (node (lf 1153027620096901296) (lf 882795697320525860) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 1876131) (lf 1153055654958497812) (lf 1876131) (lf 1876131))) (node (node (lf 13624270987) (lf 3244397) (lf 13624270987) (lf 13624270987)) (node (lf 130304812884109) (lf 123157382692916) (lf 130304812884109) (lf 130304812884109)) (node (lf 1044949476249747652) (lf 1098992668690514000) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1941613) (lf 7231916401692590342182) (lf 1941613) (lf 1941613))) (node (node (lf 114908697059469) (lf 13087801408) (lf 114908697059469) (lf 114908697059469)) (node (lf 1482805) (lf 138546787237918) (lf 1482805) (lf 1482805)) (node (lf 44535523155985) (lf 8707745983091911983112) (lf 44535523155985) (lf 44535523155985)) (node (lf 139104664576181) (lf 9076689898154307928120) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 31337759301641) (lf 7526956208386795044880) (lf 31337759301641) (lf 31337759301641)) (node (lf 12416639129) (lf 738675560167014408) (lf 12416639129) (lf 12416639129)) (node (lf 1108007568553951382) (lf 7674521152677973508110) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 141304224555201) (lf 8781713142954398154832) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 4764803079) (lf 3162439) (lf 4764803079) (lf 4764803079)) (node (lf 15637880999) (lf 8264961083723387158552) (lf 15637880999) (lf 15637880999)) (node (lf 97926681115941660810297348) (lf 1071947981182058534) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7852564549) (lf 9076734915458884042774) (lf 7852564549) (lf 7852564549))) (node (node (lf 112711552835717) (lf 3506553) (lf 112711552835717) (lf 112711552835717)) (node (lf 61026049777679) (lf 138551351017536) (lf 61026049777679) (lf 61026049777679)) (node (lf 59928820162629) (lf 1071986461069115419) (lf 59928820162629) (lf 59928820162629)) (node (lf 1135037413930598604) (lf 1153035864956862502) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 14161191059) (lf 15033172035) (lf 14161191059) (lf 14161191059)) (node (lf 101716973625493) (lf 7822284272944942678060) (lf 101716973625493) (lf 101716973625493)) (node (lf 114912724066449) (lf 130851011411976) (lf 114912724066449) (lf 114912724066449)) (node (lf 7986798647) (lf 7674737355146901635140) (lf 7986798647) (lf 7986798647))) (node (node (lf 1269907) (lf 783705503086919696) (lf 1269907) (lf 1269907)) (node (lf 1548459) (lf 882790748511567884) (lf 1548459) (lf 1548459)) (node (lf 1810587) (lf 96766553096206) (lf 1810587) (lf 1810587)) (node (lf 3227913) (lf 135256305746036) (lf 3227913) (lf 3227913)))) (node (node (node (lf 7305658333200028598407) (lf 3457359) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1044936280432214152) (lf 639006) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 98531217821735768159698950) (lf 891813891691561016) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7047274535) (lf 8560081973902582349860) (lf 7047274535) (lf 7047274535))) (node (node (lf 81605370651179753903570950) (lf 878296495001272336) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 8781505959233624260750) (lf 117661971955796) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 114912724033677) (lf 76974940848136) (lf 114912724033677) (lf 114912724033677)) (node (lf 7449976881) (lf 8707746005082144538672) (lf 7449976881) (lf 7449976881))) (node (node (lf 810731505810817156) (lf 918841537910636588) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 65424633159703) (lf 9298167915131978907694) (lf 65424633159703) (lf 65424633159703)) (node (lf 8929188018558074372242) (lf 82472767504396) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 206716105818168) (lf 17181474884) (lf 206716105818168) (lf 206716105818168))) (node (node (lf 1297089473536000016) (lf 783705505234534416) (lf 1297089473536000016) (lf 1297089473536000016)) (node (lf 12953559221) (lf 882790748645785614) (lf 12953559221) (lf 12953559221)) (node (lf 15101305037) (lf 127552879132686) (lf 15101305037) (lf 15101305037)) (lf 3178785)))) (node (node (node (node (lf 1335443) (lf 3522863) (lf 1335443) (lf 1335443)) (node (lf 99517413499013) (lf 94568200896536) (lf 99517413499013) (lf 99517413499013)) (node (lf 1581121) (lf 828747553654112278) (lf 1581121) (lf 1581121)) (node (lf 123709958095056) (lf 9002839851673342902292) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 13490004101) (lf 3440993) (lf 13490004101) (lf 13490004101)) (node (lf 59926403915789) (lf 11677581358) (lf 59926403915789) (lf 59926403915789)) (node (lf 12101532530700077023300) (lf 1044943975603830854) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 860233) (lf 130852890460196) (lf 860233) (lf 860233))) (node (node (lf 44533509398543) (lf 1597470) (lf 44533509398543) (lf 44533509398543)) (node (lf 12953460881) (lf 963869282075574302) (lf 12953460881) (lf 12953460881)) (node (lf 61029271330887) (lf 1153012773199069192) (lf 61029271330887) (lf 61029271330887)) (node (lf 16309182643) (lf 8781695110963702595632) (lf 16309182643) (lf 16309182643))) (node (node (lf 118209782145159) (lf 112155421147203) (lf 118209782145159) (lf 118209782145159)) (node (lf 31339772813337) (lf 1135023662652096590) (lf 31339772813337) (lf 31339772813337)) (node (lf 65426780905495) (lf 127552744914956) (lf 65426780905495) (lf 65426780905495)) (node (lf 17249001663) (lf 1153051260267364422) (lf 17249001663) (lf 17249001663)))) (node (node (node (lf 13221568645) (lf 3375425) (lf 13221568645) (lf 13221568645)) (node (lf 15503515783) (lf 83568118448152) (lf 15503515783) (lf 15503515783)) (node (lf 680003) (lf 1062939682415673380) (lf 680003) (lf 680003)) (node (lf 1892515) (lf 7305649325995941199894) (lf 1892515) (lf 1892515))) (node (node (lf 42334217674763) (lf 3457393) (lf 42334217674763) (lf 42334217674763)) (node (lf 8707709976289488486540) (lf 112162400469046) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1044949476249747592) (lf 15570526312) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 8389501005) (lf 7674728331454972461094) (lf 8389501005) (lf 8389501005))) (node (node (lf 114908697043081) (lf 13691543628) (lf 114908697043081) (lf 114908697043081)) (node (lf 31339638464533) (lf 7084333445201925619756) (lf 31339638464533) (lf 31339638464533)) (node (lf 6510223439) (lf 108860778528776) (lf 6510223439) (lf 6510223439)) (node (lf 139104664330421) (lf 8781587028970692018232) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 3825410057) (lf 95667175669776) (lf 3825410057) (lf 3825410057)) (node (lf 12953526425) (lf 936833943771676680) (lf 12953526425) (lf 12953526425)) (node (lf 778333) (lf 6789140487533087719438) (lf 778333) (lf 778333)) (node (lf 3195139) (lf 1153055658985029712) (lf 3195139) (lf 3195139)))) (node (node (node (lf 4764917767) (lf 3342663) (lf 4764917767) (lf 4764917767)) (node (lf 12416491657) (lf 918817892102406168) (lf 12416491657) (lf 12416491657)) (node (lf 117111478853765) (lf 828759098861748272) (lf 117111478853765) (lf 117111478853765)) (node (lf 16443580645) (lf 130851950936086) (lf 16443580645) (lf 16443580645))) (node (node (lf 918828891648401546) (lf 3375485) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 91277957943849737030778894) (lf 117661166649416) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 100344827939109294114947140) (lf 1099008059705819244) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1135037413527748780) (lf 134151559610406) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 1220629) (lf 16913031292) (lf 1220629) (lf 1220629)) (node (lf 134702322458773) (lf 7896125292435443646508) (lf 134702322458773) (lf 134702322458773)) (node (lf 114912656949392) (lf 8707908112678497615880) (lf 114912656949392) (lf 114912656949392)) (node (lf 16577880247) (lf 114362363281476) (lf 16577880247) (lf 16577880247))) (node (node (lf 86441664369572064459407374) (lf 918813493921300496) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1564827) (lf 1044920335097200652) (lf 1564827) (lf 1564827)) (node (lf 1728715) (lf 7674728318260832927758) (lf 1728715) (lf 1728715)) (node (lf 3522827) (lf 9003074085033454960744) (lf 3522827) (lf 3522827)))) (node (node (node (lf 79791760533807327459983364) (lf 3424597) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 3154468875) (lf 16912449566) (lf 3154468875) (lf 3154468875)) (node (lf 1035945575462789314) (lf 1062950675384467512) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7986798663) (lf 7231952429390097743908) (lf 7986798663) (lf 7986798663))) (node (node (lf 783705509597364358) (lf 918813493921341456) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 4362477615) (lf 138552827412566) (lf 4362477615) (lf 4362477615)) (node (lf 130306960629957) (lf 8707502788712033533960) (lf 130306960629957) (lf 130306960629957)) (node (lf 7315726417) (lf 8707755012281399296048) (lf 7315726417) (lf 7315726417))) (node (node (lf 954862087049461892) (lf 1135014320024813612) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 93696104703966975552176150) (lf 8265006135112823734324) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 64327135043605) (lf 7305649320498383061004) (lf 64327135043605) (lf 64327135043605)) (node (lf 1007731) (lf 1153052359644790852) (lf 1007731) (lf 1007731))) (node (node (lf 1368227) (lf 810727102998806544) (lf 1368227) (lf 1368227)) (node (lf 16980091061) (lf 1044920335231418382) (lf 16980091061) (lf 16980091061)) (node (lf 16980353229) (lf 135249460641806) (lf 16980353229) (lf 16980353229)) (lf 3227941))))))
set_option maxRecDepth 524288 in
private def p33796 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x447e885911aa23b03046ce511b8c1e187a88cc419071d445e3248022a22b054c0d15113a2263e92106c1f900620a7c10651139f561dc479d51118e2a1d22782cf071e121bcc782510f83fe091634a8244a21b1ed4312510b888217d42fb846ca2130c641fc8417086542c685891088c4f0f5c1ee83190865189631385d10c4920ee1e8884b107520be469882ea21328cc883c1e114f942be85781f303de289a882d10503da079c50e5105944e07845385103815e036a880c1d901b543fe2b68720a1fb02bc08050a9a1523c4287dc201050a008a871c05721c543e61b98232a1ef0b1437850f5802a192a879c68308e710ec2394fd79fae1dc47a750f18eda3d1a877c3d907ca0ae2876c1ff0d22192a875c1fb03660ddc03e90e98466286e08387d2940712cc3524a019436280c3958a0094371cb43988a1aa1cf02043fec7fd21cb23743ea482191922082871c43b08e64386040885790ae236c3e950db8026006408050cb8a2e2832864c5811fef239443fc8d310fd0ab63be8ff6855319943c786d7055213fc3d0861f0cca1e3c36b86d90552140c3d087a32196438c1ec83e507c61ee487290c921c210b415683610b1a436a872c69f0e9a116c18c83d907ca10b415c825f077e053457090b1138d438e27f85030f1e1994871874d08b6410465f50e387ca1e3c815861f06321ee2870c3f906b210ac15c50c987f20c3c86490aa842307e48298210a1bf102421248d191ca1ddc3e5c7cb11a143761f78786a1b71d0c31d86f088ab10e422a50d991b6215a86bc5d70bc6142286ac1bb145214ec51650d383f20832866cacb14e6078c51447878efa1e1a3c2c06501511c66090812f025a361a38bc2ed0de114163be878486ab08dc37843518efa0fcc3c342ab8d0a1a92154c6650f1e1b5c36c87a10f460aa40eb83d90bae17842f1861f0a121ee415780d7085a3fb43a68591077e05da154c7a30f4219943c786d90dae0aa415784f30a0a0aac15b861f0bca0f9c3dc8717085a0d443a242a98f461e84332878f0dae1b641aa863b0e3243342fb85fb0f721d341fc83e705523fb2868c4390c9e125c22a50cf8fca1ffa866c7a30f42187c3dc83f90de20a0c1f343558f1e19943a187450bf60ff430f85090f72177c2c8835b06aa10b415483e6a1971e3c33284ef09fe1e842f287170b0a1d0a864c3590571431e38b85e4a18b1cfc3ca40e382a605e206fc0df0012038a861c5fb08b61422860c6110eca1eaa85fc73b0e6a192a85ec3f50d8a1e2a85dc8a3114a211a85ac4170c1e1ed43d5868d07f617e43cb86ab0301139e30790b489c7138c2e184e6a17317a430b50b78be61afc7fb50b58f6a42ce20b87aca16307bc0f48a1ca15f28cc0f68ad4886f17fc3cb41818f2a1e5c38a86650c9505ee0bd800b030110d621b83d308691f0602484668f7f00143e087bea15b1abc267448780e6121a855c30f207d121e22185b10d26121a854cee90ede3c62853c41d0f5d42963308464a147194410650a188361ea22c4c5850b12179284fc33107cd42761948390a137128c8435099888207f40258022a12f15ac2f25095894a200a849c66709fe11b2848cc030bc9423e337804b08d1214e44c8852a11b23743fe508b8952200e34490868f8f1f1c40140bb83b202ea844c0b7020112062218480a10f110c24150858d1e420e34b82eea0f7110c83d5081842a008a3f9c5270f9a1fca83fc87111bd41f612286910d2a1eba83dc697090541e60ff8244a0ef05640d0507582a60682839c5550c3d41c6141830d05e541be0b58171004541b63208744a0d717ec2c850698d26419e2218486a0cb0efc18c842ca0c7110c34b8486a0c307fc34b8244a0bf21443f2c8c90fc9417632786530e1d21c64768870916f232445b505b8e2a1d0a82cc8dd109d220644d887791da22023e6c7cd10ed204e4718812a0af3fcc44e4889914a2222442c7cb11094156189842ea0a7214c44c8800a0a30fe481c504f83b20402826c77b06e61dca825c72d07e61e22824c6ab0db140f6189903ca08f209c46988e4a08b0a0c17750438d0e1a92820c65f0e8a18ec35247c991c21b043e488bd0e1d22fe3e688bea07f0fe4216503d877e10b27f5c3bb1fd540ee100820307cd40e614182be900b201446d884ca06f132c2f2503588021b543cc5033880e403a818d015084940be1fe8283061a084c81584fd057540b63a786e10f5d40ae10983fd057120964718824a053111422385e4a04f15a42c150258ad21692811cff50e1d40861f7840b203f0c143609016a03b1b04152501b87de2b8a80cc28307fa0f9a80bc77d074e1cb42128787202b3fcc42047d18efa0fd4360870b117622f43e887c910e223843c585bf1fdd404e0f389c6a02328a40f689c6a01f0c941be500d876e073a805c3bd201305cc0e850078d0a401632f86a4a00719ac23548a98ff6041e46d8804820b04140088106909315642aa87b5138e22a40f38aca8f9f1f3c424481f8f9e207a454c55514e51ef63de88a90c5940061db808f1fff065c0e7481b9182206a7fec2dd1176205e47688169ff7054c0114ff98ad6164a7fbc70b0f163fd645e8ff391c623827f8c06302011fb647687ec8feb22943fa4fef8b8614aa7f6c3b91fd70fdc2164fe987fa0aea7f3c0a703a13f9617f86eb0e193f8e35a83e50bc9) (ReplayFast.packedGroup 6 0x43ca242c68f09093aa638286fd1d514556879915522c146f632e86a4a36b13648684e8f8922122c74750f18d060b2c87890f2a34b199c2344ea78e0a1c0c7535159829245b486ace750e063a723f4c0c70fc61fa26d8c0651d3236c4128825921aa12048ac90bca2f7145c6de87051b8d45668bd8adaa1ab36c412c9148a0fb46ec34182cb21e136c66d88e9900ca120483e50b58f6a10d283ec39b20fa01947498dc50a2e42d26d8c0651d3245648d280a1236a2b6c28b911521aa36c28dac4811d25469603284811d32469408e8dc4a34b3a647498a0d22f7145c6e25171938e457608e81291ad9372e28b85151b954566134914980ca12048838e98a28f03e48a18230a20f3a4c2488e9aa1e3217c4078230a1d73a4c2458e8ca17b39cc3828e94a16f0db40d250b59cea09bc735904b05960164749868304621c0c404880d1d3a1fac42e80f908e602ac2458d8122da3a32851c697090941f608e81331b79412e3448484a06701848ae501d80a643aa476c77d216d238e33d915885531aac15448dd83fe41f246dc3f52039234e22091b4919701c48d248c980a2465a463c05522bd23062209148917301848b848b58876451a459c06122f522c63b590f0915f07e485148ad83de441a452c77d2179228e85a84e68f1b1df43c6420b83f2082a104c1f90411083e0fc820e88a710e422944598872116244cc39d2065077e0ea81de845b07ec1164475887611d2118c1fb046108be0fd822e90971df482547898efa1e2223bc43b08ed1e2e3be878a815b212c0564833909620ca41bc8a5106d1eee45287ba90f32294451486f914a21e241ec8a510dd1f1641e87c48fb720f43ed47c391321f0a42ec89910b91aa646086a890db2304436486591822192431c8d310c5209e46988268e27238c389489591c622523efc8e30fbd1f7647187dc90d3238c434483991da20e2415c8ed1055225e45c88ca8ff323243fc47e391ba1f8a002c8db00091c4e46387128d5322d4354489591661aa2316c8b10c59224e457862c912322b431645cf912e173a447c8910b9d223644985ce907322342e74837912a173a3efc88f0b9d0f4641c83d08fbb20dc1e840ad8fbe02b23ddc7dd015900163dd80048f871f0c00247c58f8a00128a7c78f0cca453a8ddc68300c2145c23951b98d1e11fa8bfc05b22fd45860309160872f110c1cb513b888644ea895c1fd2255083632a820ca1e7018487950ad888a42b23e0c4410f8142ae20a90aaa127110484950a5888242920aec1d702b9133e22284ce844b07f411244678882119a236c44108d912162218484866b080c19a4577888e15da234c44108d111962208464a3131a4c8c450c188364302830c07520c1423e220908ea06b17fc81a51b780b601846dd51b589ee11a28d9c3e107ba0e42161c56b0b650af615e83d7058546c62539086a34f173c1e891a7112946be3499086a35b01a48d5c68f210d46a635586d6a2db199c8b651a7914a20e28d2c1532349203e41e880ea34b0e340d351a38076038a8d0c4cb0a19467e34686ab0c9521663df885890fb238c43e519d80ea418a894c1570bc9162e2c59128a33707ec16b823088af10e422b423383f608ca8acc1fb22fe0b5c8ac5199821a0202122c07103fe0e3412250e58cca43928a8c1fb22a1465e33b915ea32b01bc83351938d5a17928c8c6ab0f1e1b5a8b5ca1b00f916b62d6916aa31f203c316883d116146363448489210d462e34486a4a313110c03985b10909120e221806909051f9e46d87e6a30f122435251858c1e188a8c1c68b0d4920d6476883507a1459e3449166a2bf07ec8af51818cba021a8bfc67b0a4611ca8bec6410de145ee1b89160a2f3105c7f6459988861a2425684828b2b16542e9859888d71104235517588e6216e07c87eb10b5296631886f094ab29548ba842314b145de1eb82eca2eb104c1c783d5085945b6220804522d943e60fd90f8a2e718f431f8022a2e310ec1bb914722c245568aa885ca2df110c32e8045094a45b628184688a03140427885e4a2cf19848b3516b8b4e1792455c8dd115618b28b4c1fb00aa43e634090f8810f1aac36d4085883a0f9a000c0850002021a8b3c4a50d49459635586f08b7716ec36b50e58e2a1e3c3a1484fa1ca213a8b1c1fb0d020ddc119516183f61a0c11950e983f606dc1b890e90109457e1658230a2bb10ec0fd8683046611d41b6859b0ed1456e1628108a2b321748aa8230a2af1da434684e6a2ab226440651538bb6141a8a8c2cd0461453e36c85bb8c821d0a2dcc5b90bb216ea8a6c07520f5452e2b585b6a2931c54335864aa0071104801513d86ee44f28a3c67f0b3e11d28a2c0830fb322643ec43978d2601a42424395872a0f6c1cb513d83f644f28a1c8090fd723243f551418016001c0d0513f800e068a89ec67700ba08ca23fc44308fd44ee037848286d708640ba836786d60f541b351398bea44de306861ea26b12bc33086a4a26744c45c083f5168d44c61f783eb07da2d320d4c41b0f5506960d4801303491d360a981768e8f17d430f46df8e9a18cc3a346dd8dbe18c436e512f91ce2056460881497231cb43988b9091c31cb43c388e111ce238c46088bd102a1c2c09482a4a25b09ec16e512b8cde0892894c5870bc9449e2a19125860e1f42891c7150e89448638a866b0e89)) (q (ReplayFast.packedGroup 6 0x1086721812321cd0f460a9817e82ab055419a41f580da1faa056c4c7015a1eec43d85cf07a214ac30a842103e946fe015812321ce441a8dac60f0f55466603791aa965b15fc59651978f9a223216ac18b0f7d0b46328802b0cee01443ea87d3211a041c457820f11923834119832507e20b4416a917b906a204415251718c7645f283ec51721c5082619f82088cdf19bc83e515d894a0aaa8acc80d09121f640405155808205fa8a8c8830b4145260228466a20f194472150f38cde012c23650f188263faa856c0b3215943ae32086310e9142f60138051233141f6025846aa0c713a42f2505f8946234a825c64f1d593abe33084af11a538f60248e3c91a701144694ead88ae11542f785691d571394436888c9d5319f48a84ea78cfa231a740c3411d013a3e03988029d171344742c65b08a939b63448e6c9cef19f4013810d1ced3a0632c820e812b196c04a4e7f8cf6009c092851521c539f626486b49cf70ca41c94e798cfa015408c8e7785ae39c60408a1b046139b6254913a90af1294234407f80a245fc42b807e9cd302ac0624e6789162302721c031052e434a71fc035067e083a71dc05d06e208ca71cc5d10b6d383e31790869b9b0ff481c4dc982e63fe26e3c19502b9370e2ec861e941f21543e3820e93bb196c869905308ad26d650789b5030e27726dfc3dd057d36ce01b820e93c34234107459980d21662288c7fb041d142e28585d50a211fae175869120f104f64f08e40805f00bc09e87eb1d31232e1da842c90b7016c8bf82cf10b51216194836085530a2c325402f827a095474c811d1b66145c09e802f04b2094405280a7090a1c147428dbf11963ab43b682a8890b39dc738876f090916362c6846c9b7f412c72148cb9196383c0dd89b89b7b0b3c4fb4dbb8c721b5a6d9c02f1d3236cc3828e93095a3a6a6d9c13d00ce09448318e729aff1a148b24d7b8ca602ac019829d0192417c22a42a99d563abc75382a91d512e5e20d83e6965f17e43c94a5d86b6163a52ac68f20cd04f60178489027a12b41348e6b1b8a3a6402c8e9320fa39d209ec13d1d3528ee2fa85909183016483e413d9d3204f43828e74890b1be43828e791cf61e6c73e413d84ca3a0c74c813d1d350e5e2fb8506827b1dbc7518ea50f361be474f40f78d562302017ce9901ee1fac07b82591d3200bc2428e8f01ee0e5c03390a304aa04f451d8e80941b00cc8da43979c8609443828e3a81ef3a3c242802f01ee28341cb826b1b7636cc6df83711b7a06d452a413d9d32145c09e8a5c965b195c22b4a0d890a3a640178e8f01ee0e5c1358b2d0a2e2834597826b1cd206d452e4b2f80b643c46bd8e70965b09ac6be8e811c7e28ee0ed8a3a872f09a407b413d972e061c59640f781ee04f46e38dbd029f1c1474c413d81ee371c0178e8f090a3a646d98dbb027a370c1328dbf036a09946df88b91b9a35ec6e5868d029e150c4da414f862a459437f8dc8827b0e5c6e6876f04ca36fa07bcdb11d1e121401780f71d3204f428b90bc827b3a6409e81db217a2974597818922aa39b43828e66827b38fc28b8e7e81ef36c47478485005e3a641328e8b029e38e4085813d01ee145c7408a3b836a28ea07bca3b165e062407b81b51cd103de8aa80f7015635fa745ce8b1c7d43561e98398a19700fc85bc66108d1412e0da811d13713a3e6e28e8f1d3236c48254e8f9d323a3c01784851b623a0c720811d03b642dc8ac8e9904d2441a85bce41036a26b23f5c2590fd6371a71cd0b71c7e04740ed89dc890b12146e24a0d80b6283471c49e18b3e3a8a242cdb113c202842424e7f9c72016471f8a0da1e238ea242ce99023a39fa0a7c14f090a0dc450650b7823a432a506ca0d090a19dc02c8233101a21748dd81db1c7d35ee1b8915493c33a647478dc51af645b474c89e1027a43524f0ce99005e39040ed811d13c1412e13591069d2b176c30f4e8fa1d601a48258e8d092e3a6a6bdcdc51b623a646bd8e931d17145c56d4e7fa1963a4a71ec58d200536c603484809af735ec6e24d7d80d2412a6bdc02f01423a64720915d03b6278674c853b13c135e626580ba9adb30e42f24a0d83b6390a242c1db1c71053e0ed8e3c812b136422a402f80ca00bc00581a3029e00bc01c80951d31053e032814f209600bc01f90eb1d31025604a9170829f00bc01c803f004a002c0328e990136069c1b68485029e371c6e18d6d1b8246d4426810722c236ec3f5c70504a236f20a7c4851d320194017803f0072002c04d81a706da053c04b87eb0a2e4554506811f022635ec1288d788fd7009474a8d7f1d16044c05584d9236a21443f280c6890b0194240414f89023a3c74a84971d1503de02c80f70fd6202411991610cee3a52017c0651d3236c4240802f04d209641358e711cd236fc740811f0d0601641658517046243c4404848b0fd639fc07c8661015611a46be85030e063a1a017c0651d3236c48a4802f029e120474c917b2179053e0328481029e00bc24282551d0a1c1473844858902121473a414f838a36fc7408517216d00be032848104ca09446df8e811cd2145c8aa836d216e02a40d3814f02a600ba85bc0a1023a2832744c059232d383633b8230890b42f43828e6d216e4552017c26504a204f46df8e851c1a39a46be81fb00b202ac01786f91d121214740843b10b2) (ReplayFast.packedGroup 6 0x3940ef51b3846a46cc17752178332073a898c3a7242d21269268848a02710743d64849a02621245658ae315120fb4307913115c62b2c20588e510fe4a7c1d38aad0142402456e85f10e5607440e7815f0336409c56f529f91d61f3c5658a8920370fb4182842490932b2c2059013157a0e8c5658ae315120fb430786c1060a109480d88410ab23fcc36e88491ea9407e1de901ea26347bc56e85f50c421b04424501fa49a24e4539834d1596102c8988a89155a407c5715013a0262b2a94ec4170f6a4a5294dc3250fe14a262fc9288a53317b4425521f87f6105c3d98432941307d40a5493994e6282449c921ea07b105481e48498f16179c2f98ad91092187a94bc0c11b5928a61fd8796941328a4539834d14114a561fb83bb08614a4e13d80f305b94a4693188e4941328241df831f21690e4e0cd8392a51b183c3104a0994122a241fd83e915c22b8c94688e910f217b430286170a7e2b6a947c4170f6610c2504c3bf063e2822946c6c10f1617b4570528b81e6207e16e881f0a5549ce20a9272a5131edc3cb52878be61e2a8bdc27b22f50a461488346a50b1c740aa4a2994e628a449cc34d151224f449c841711461ed43078ae30f560fd4360874f0c42179c2fb85f50f161b7456e88e50e561f2c7f087770dbe0e6c941c3f708614a0637084e6a30b1ed48c2527f906a20441504a2994520794570527d8fea2072823d047069149ee2fa91e4a4f308d41775261864a0e84930834aa4ef0f5c1e983d5046a0bbc3cd8390a4eb0c941d08348a4e70c5c7f5527184f60bf4152526f8be62292936c3cd05220d22935c4c509c949a605083bd03a1499e3068622a4cb183c3d7526390fe160a930c15f03a1497e0c185a4a4bb090488c47c38f86224a465c41311950d361a68a72a4b70ecc21652598c2e494643c88d6a48f084c19583609413105c216434d94120d3456552418ab217dc30f522d81a2491a913c28306221074179434da45a28248669229069a489c556872d2481489e914922715ba1cac920d24d15c5489e0f389c7244b0284804434d83ce271c50490cd245a0d3455683fd244a0be4920522587fa48941d18abd0652028418d9226a44b0c6c91252478196008a920c0a104260bfc13b826d15361a2c14186a50cba0aea912ceef014248925cac31b042609b2270c32906c90d360f38a0924522e541d38add138e17d456d860b081607549208ae30efa2b742fa8adb07d60a3c88d852f0ab22b642f984c50d7e212c80b88df11ca239c17c8839104e21b42b384e109ca137c2c8803302be27741a644d389a616025cac57907d60cdc0f389c7141248a4866840b245a49442008ae301420c6c0e881cf248e060c0a991550286039456d8b950c16495e46f87ed03bd49469168a09219a079c4e383370af2494492b92590382054c0bf800901a2011c18d814305720a0c084525983ce271c05081cea4af079c4e38a09219a48b405081d0a4ab199c2355253906e23a2928c013000e02240bf81d0a49f40c43c4522d941248b4914523d864a1ccc417522d94124334916923d064a0ef4556523d877a48f2925c425202a1e2a80dd24d15c6406c212860f1082187c7f985f70bea2e543958adca47b48f4916839b2496028418d8aad248e2b641f580a1081e4934571872d0be6212c35f882f11be2394473901702be20ac41388bf05fe072c1a48a9b030608141be83790e9e089c138860f0d32429c56d86e10a6a1c1a926c5f92481492e809923ca493477426f52478ab2491606a814ca487131426f52418c1e1ec4310523f8d7e137a91eca09159548ee192882ea443089c1bd482f87e648823f8c40f0c1206443ac81df06fa20bc3f852398cd611a291bc5351fc948d639685f30f1148ce3d88624a45b282491690cca46315bc0ae522f81fa0bb2916c3b7157948ae21287cf11b148a656581eb15c1489e90d9225842609dc136868b2009488e30580f303bd28268328a08a4430d2c41388e50f1141961fc841720c9408e8118504a43f2b840f489c6a43b084c90d878f0575486e1098362a3d30fe418791e8a43315ac2da52178e621dda90ac4c50a55484e0b98364a42301b4011520f8abe1892906c54d11d92e563c387890d7e17c45ca4a09941228a2905c3f923e148164748a1190f2185a504c1ad03ca48145048a112199482606a82bea40f17c442551fd86b61b7a508d1fd15c128260f181e114120c640f081e5142206b490281e323e22822902c3f92199480e1fd91eaa4031a4c23f51ff87f247f618e91f08fe7182c0c884710fe6077a8fdc6390d4947e67f9884aa3ef0da41f082baa3eb10b48f9c3dd0575138622484e10d6e137a270c449211e138405e82bca3e3105c3da8432a3df17c43958788a2fb455c346917ca3db21fc2c051eb862e47a620a8432a3cf0c9441a51e58c1a18828f1c5f50c4121ee1df831f0869207e40f887aa3c31dd43e588e4a3bf1a4c24151dd907a23a28edc8e50f961dea8ecc72b1f99475e6fb81db1cb5475626785e4a3a70ae414386d6a3a3164c2c791cf809246928e6c6650e8a190436b51cb846a0bb28e4c0730901471e20983b50861471632d8e42a387070488a49b9937226bc07989ac9afb12b46be51c180a2045c03e4ffb837a38fc3fe80008fd73e4c2548fa68f7704b404045cf80d63fea263c6830461))) (q (q (ReplayFast.packedGroup 6 0x32de0918c3f259132863808bfe96bb000c5ae84db0e0232b25aec5e30bae1434091829d00f20f641f282bf16b9315602a867722b52d8e244849d2332327a5aec14d13d1000e14e8c0111ee00941ec83e5057e0f8c5ae82050caa2d8c62a800300ae10842478493191632dc024836918220d14541400382460a7403c802507b20f9415f8003091226f40a391991939000e32a8e4310021f643ff87e502460a7421090bd0006032426d8ce117f6326c252919898ab2d7432a8e4310021f6460088f7004a07648458ca1084242f402b805517f231546264ca18d0a3274247913519192d8e32a8e430ffe1f94091829d004a2d8c0648003084212248034c43993a124c6554b63804a2d8c26d8cab0d0a44d25b1c4dd0cbe19543428ce10d4a1224254842100ae32225aecc0102460a7447b802507b20f9415f85e303ae175c2f081d919422d7484c80470cc60864130850f16c62a2c26e8c75189630340de805500fa1f4c08390f9192e1c542c8874896c7175c2f1850f07b21e6454584dd18ea325460683430d7e2d325aec29d004a0f641f282bf0bae30c402a8d7b0f32310c666868500f2178c2eb92c516ba44d42874b5d96c644d4396872b009a2d240ba8b5c9af7048c32f8ccd1af64b163818e989af71a1489a86a5186e1224329845519b3213c0404ccd8d0a137426d8c37226a3a62650c24d187531f60ec8c5585d6042261fc4dd1af52d2e2bf83451695300637b8cc4975f0e0c8a0497f98d6050a4bcc1d918f925de2f185dd0bae17840ec81b9238225b6084909092c7137454548f783ae07644bc88f703fa4b34011897712c60a744b6496387ca0f7c66c896305de3154166892692c7093437d8ccc91ef25e41ec83e5057e075c1ef81d912fe2ebc47b82ef03fe258c011496d8dee2f8a4b1cbe1124523de5f081d703b225b4650896319b230fc16682cf0062315460081ff01fe008c08588f692c725b40ec810903ae076464881ff004611044b14ca192da07645f182cf02122f225f0cca1258a2f825d7c97f12f20f641f282bf0bc6075c1ef85d703b2143c220802303fe0bbc6358c9112da32845d78be099430a5c14e8c3e9923324416782cb18ad32462f185dd0bae17845f882cd212131ae0ec810892ff25e41ec83e5057e178c0eb83df0bae07646358bd318da30cc650829f0a1e110401181ff05de311c4b682d702122fca4bcc3d907ca0afc2f181d70bae07644bf8c6b17a64b34619829f1942143c220802303fe18fc4b08c471922083463187fb0d0601840838231058a04244bc80f317e53286619829f03ae07644ba84db09ba31946308441004607fc31b8ca108d14b365e98c6b0bc6075c2eb81d903fa4264011850f18c213744a152cb98960b2c5fb4baf97a22f245e782cb053225b24bfcbaf07b20f9415f897f03ae07644bb8299053a2f3c0fe802325961c0c5ed52cb853a110c5ec81d903ae0a645e7909917ae2f4496580610d0632c45d9802d091e456a965c6430c7a4b1e1f283df0e2d456e0ec8109209e0b140858e7099c7286c040497787b20f9415f8cdc92eb075c0ec897512ee008a670cce109b6135c5eb4ce197b613746454cdd83ae07644bdc9211246008a4b1c97b12ee258c0798bf709ba2f22658c139209d2ebe0eb81d917c22ebc01181fd187e0a5c1ec83e5057e2482650c4af096209c2648d087182b129c2528270978b02941384baf87b20f9415f897f18aa2f8437081d90882110c6488ca100661a0c0308baf187e0a5c32d90d3182a1fea5d7cc5508863284030868308823244019863503b208945d78ccd04c62f14091848f01021f4c60ac10722be08c48ad8c00975f31542218ca100c21a0c2208c9100662ebc1f281d307be12343278c151962214c42e845708aa283423984750bde13542b486070fbe21cc29580e505960bb44934cb180c21a0c0ec880d1d1208c43828c01058a32c463ec13901fd30562208c9108863284246869918aa01840198bc504ea048c1ab83590102305466e87d520b22cb24bfc1d703b207fc011897f17c24b1c61f8249049a31f4666876f19c61e6c67052c7852e248a47bc8f7199a1104648865b0066110c6508259178a123c96548f791ee110c6508441192212344578973100202943ec8bc500ae02024bfc5d70bc6110428792c70bae178c220850f053225dc5ee82990caa110c220869107b2175c01884dd19121c0464786bf12fe1e64802825909122eec965c05708414b1e22092c7053a25dc26e8c37049a4b263808c8ea58f2f3c126870117bd25b60eb81d912da25ac01152c585322f3a862c5fd07fe43127b0c1f31ec14b0e11a83b704e94b0633386650b1d4afe35785e4a57b07c44d552bb8ad61642953c35f254d4ae614482f2a56f17ac93552b58e6e1cf432552b38c7618bc3a45253898212e43449066910f1f3444342a78bbe176c2db42a3854e0f1415150cd938a3d860f48a709a8f3d846a3848f1f0924e63be9252869b24e41a690cca5631ab426752af811648a618a814a869b24e4539834d24514ab64208424a557028418a823504d94aa61eb83d3046e48ba953c66d04494a9611b826ca03f0edc11d826c85eb18443d542f185ea0f7417848a58bd6481445248498ab2446a1a6d01f127229cc1a68848a54715a441c52a1846a0e52929d2530f150e4e3b28392a53f) (ReplayFast.packedGroup 6 0x4b44bb80031782013461a865d07ca0f7c4bf918305dd25fe4bb8003226a2f040268c350cba319c622897f18d60f641ef8c0513e6462c9694c4598d6319c0a189f0986b319c1f283df0aae46441799117186a27c64f882ff05fa279a61acc67222e0f941ef82f307b226fc602cc9104ae10b25f2d06d0db101360019135178219744bb8c6707ca075c1ef85d70bc2076436d86430c8a008c6228be50b1e095c13082ef009a31ac88b8c91180a0ee41df817a980b31ac633814313e3279418289f097cb000c62281d903ae197436d86430c8a008c0128639226a2f044bb8c6707ca0f7c5f2824d008e0bbc3528489095231ac88b92db0faa1f4c82c90d9180a30d46464c05994a33948bf8c04986b2cb46094be5800631140ec81d70cba1b6c32186450046009489a8bc118ce47ec2448c3b025a12a461a92db0faa42347408c95238a2f92622c1d903ae000c32e86db0c86191401180250dba44d45e0897718ce0f941ef878f23f612a496a8c6b05de0934080848902164b6c96c8c44a5b7020402b8c9ca5b32fa43ea908d238a326261acbd518ee31d461a805725af196c21052d58286177400186dd0f1e175c3108560a3f7000c8cbc65d23f61b6a89ac65d09ea1b6c31c9134a19f433c06451918aae413a5dbc8a91d512e962ab86a492ef319c00186ab12ee33b48cb865d010e13448c8824d174a2ecc5db8bbb052e471401887ff0fca2f2c63e8bb4974b000c355865d010e46441268685259a461c5d252d3993a123c64652cd8056009c5e74ba583b2000c32e80870d5646449668557020209342688ced18ce2e9402b92d3186e2f5c091829701022fdc3ea87e317954b4e5d2805700061aac32e8087232209342688c6703b24b342ab8101222e02043ea905908aa196c61d52cd80064a9e32e82aaa3231a148c886a4974b000c32e808709a21aac845868519da319c6448bd9174a215422a86570cb6329461c824d232240125d2c1230fb62e9485e8c6b17f1465e26a8cbea1ef011c953497789aa25dc65f50338886420266ac79b19a925de5e084d500060f641f282b90cd225dc819908b00061aac633868517ba327466480270246015c33f80810fa6041c87b8231049a3142819cbc109aa000c1ec83e5057219a44bb81d903ae4264126821504261aac34286a523221b5c650908b07ca075c1ec83df0bae1784378879b05da1e548278749021616440bb81ad00021f4c08390d9195240cc62e519187ca0f7c0ec85570de20404176497783b2075c84c8489235625dc1558bc292ef12244bb848f0556327a4bbc4890556323a26ac00307ca075c1ec81d909aa25dc8c8919721320ae46765197891246ac8cb92c5893632328cbcbbd091a2eea8c8cbc109aa390e24e8caa99df33bc24d849d191533be5df8497177525de4bb84d518ce33bc24e92c492ef13542448c6700064644721849b092a2f741f283df004e2ea473482f30df63104649910709ea473c4008c170fb225da8c8c4d518ce33bc0ec81d72132319c24d90838df6324a734c3e507be076408490832275135626a8ccd999a319a675c1090285333637d8cc497531bec6514ba5804e42f40408bf900aa0bac62644d58006464426a8ba503b2075c84c8699193a33348d54ba58d5619a40fe85dd07be3274221868f0c96419c3ae87aa89ab46440ec81d7213232345e08c67259a46445ee8123004e19d4871805701021f4c86c8ceb0c0e1f543f1905900061aac37086690a5e193c22b84550bde15a426884d50db60a3c5d48e6903a614ac5d2919697531b840e981d901ca04248ad852b05d621cc5d487dea32346445ee4ced8cce33b28c8cbc118ce464461d507ba0f609c2968c4bb06994b369668c66a59f0b1463552cd8e0a32aa964c705258b1bec65a5191a37e1bec02a8051198a314463e8bfca2e704c40918bdaa22f045c0918bc89c872f1c37d8c6699df1bec5e3485b81560444291885a999b000c33481fd0d56075c2eb83e30bc2076472184bd00461a3c023864b0f361644666872099db13d40434ce799ce1a443468c5a99cf339c34a8c5699d7015c23a4c878f36321a674cce919ca33ac3cd8cec99d319946748ce7232233ba674c6650e2a43946748c5d200f1aac8764e438882110c25e4a5d83ae175c2f0817914ba05da6bdc66718a93386327865118c2012c6194ccd8f1e0f941ec914f0dbe32de10f82b89943075c0ec8647222d315627a8468987f142436d4c0183ae07648b94be187ca0f7c0ec86850d160bbc0844b4b842a1b6a4b1c7fd00f9000e0018c6691ef04ac26c89e88007330c47b83d907ca0afc600800317c2175c01f85e30a1e2d2c14e8963007e32325f0c00317812f2e055811101912d2e2f183d90bae0f8c5d9803f007a00ec2878be10e022f7c5a58bcb19c2026c1358a4b17aa0d841d48b4897971a1425a900496972f2c5e78bd707b2175c1f185e117ca0da42cb8b4a8007000c5ee4b5d80ae076408482eb17a20316341915a8007300447b802507b20f9415f800316ba315402b80c50e022ffc63582c505d6314c341823122b6201c247908d191e08340258c3c818b048c14e802501561c0461f8c8f009630f410687ff0fca031261fc123091e30fa62ac02518aa1c0464f4c55853a178c2eb81d90d1e421c24484a30a1e32dc650810905d6258c6478c551895)) (q (ReplayFast.packedGroup 6 0x26a474c829704ae31e41048b5d00461104645848f25ad2d7602b8b5d0092123c645420998f2304488b896304112d7614b808108421f5432d908d1916082489a49a998ce013426a8123049a12ea062c9a900061aac63384d5009a048c25d86850de211745df8c9b00ae2d2c1f283df16ba0bb40628c4e96bb000c63384d5009a048c25d83e507b22d7412682b896bb19748c0916b21ad26a6026812318ce135425d800309124a9a4c6cc8900ae145428b8c9317ee1aac34286f105d60314625445d88ba26345a58535135125de4bb8bd89697075c0ec92cd213230124d4c98d024626a45ec849318ce01348b9845d09a2000c26a84bb0cba0f642eb90e30ce219ec341867f17c62f445f386ab16ba07fc3cd86d7028e241c0c049a998ce135402681230976117426c8b4b09a2000c32e8c6707ca075c1ec81d90dfa152c6498c990d56460436b82b90f6207f44d49080969726340138c67009a45cc22e84d109aa048c25d800307ca075c1ec81d921320ae48c086fd0a8e3104651805721c618a4210498d88ba134463384d5009a048c25d800307ca075c1ec81d9176613645dd9099057246045de445d88ba2f023f1c3bd04d911760018c6709aa013409184bb0cba117424484930dfa0aac651445d98ce01348b984d5024612ec22e87e317b125de28a8be28fc7015c63381d703b21f8c5e79099180a2f5c04087d520b2115437e862917c6438c28b8b5d17911f8e02b80030cba319c1f283d9040a00ac15c80810faa1f4c82c90d91d0a2f5c37e8be3230245ac5e891bb0d06456c5e4445d98ce135402681230976000c2f183e507b2175c01387e3040a2ed415c845d0a1232248c08e7f192511764bb87e307b20f9410282b9151611041ec83e5040a0ae4633804d22e6075c0ec845d0046053447a445d87b20f9410282b908ba2a223f1cc67009a135409184bb0006178c1f283d90bba175c2f087e3057235b402b802722e6197473f808118821f4c8c090d921ae45ac5a547e392ee009c633804d22e6000c26a81230976178c0eb85d703b242642848bc3049a09846268c7700aa02043ea87d30fae1f8c083882117963aa44c64bc3809a009c633917300ae438402b85e3009a175c0ec81d7213214244bb802718ce45cc26a81230976000c5e180811cfe1f543eb87e310422f2c4c6c24d03fa075c0ec896d0d561a148c086f1042a084c1628023131a0e9c1854bc3804e2f0a4b6c5e307ca17741ef85d70bc20764177896c9787015c1268261189246ec341915b17e92d2e02b918a92ef25dc3e990d9020e1f546338297051e009c02691730006135409184bb0cba2d2c5e18e7f20da31048c090d722d6462e61891bb0d06456c5f7516b88821a140eb81d903fe008c22e86a4a0db39fc82c828f004e178c0eb85dd0bae17840ec90990a12460464984550c52438c28b909122b6093462b4bc3852e0a3c2f181d70bae076461c90990a1246046518ea9049a31325a5cc67009a13540918b4b097525de6338297009a135409184bb12ee2d2e02b8055189a093461c497798ce009c0269173010112ee2f181d70bae07645ef8bc3195a327c8b9849312ee2d2c14b84ba96972f7c5e18cad193e45cc4bb84930bc6075c2eb81d9169612ee61e90990a1212ec56c4c45909e114a5a5c97700ae124c01381d91cfe02042108ccf0faa18a43f18bcb17fe456c08482eb18a525de02b8493004e075c0ec84d9191e426461e84210c5214d48714123809a13546338977195a048c37e8cce8247319c02684d512ee2f0c6568bdf03b2075c221812303fe008c01280030bc6175c6228509191e2ed461e86ab0cd22d2a5dac4991769311600186ab09aa25dc5ef81d903ae110c09181ff0046013463383e507b2199c84c82b9187a0a5c36d8bc322e611748cc8147137925de091804d00060f941ec865d12ee1aac12682b90db6459c86b4bc7991a12646554977809a32ac63386fd1989048e02681230886178c0eb85d703b225dc5e390990a1241b25e3c003024625dc355804d0cba178c1f283d90bae0ae48b38c3e92ef25dc0268bbf18ce2ef637e8bc692ef319c02691730246000c32e84430bc60f940eb83d90bae07645de8bd100aa45ac4bb8509180a02043e981071d5231145f151878102286c754516b977a01345ed849912ee2f5a5dec123231a2ef289ac0491821445e60881bd18f1425602a916b1d5141b6001865d07ca075c1ec81d918892ef6633804d22e6048c001865d0886178c1f281d707b2175c0ec89770a122ef4622c6ab0db60ae40fe9080977b009c628805501021f4c0838ea9198925fe013897f189e312c6188bb5a38a414c04a497f804e015404087d50fa642340838ea9188247146494977a12a048e02684d518ce075c0ec8bdf178632b4629897700aa048c01384d9093202043ea87d320b2041c22a8629118e08c49678bfe809b13540268cbe92ef323c84c8270809b25dc633800307ca0f641ef865d009a0ae44bf8bb3178e41b46228bbd049a0bbc8c3885b18d62ed2836c215180140ce34387ae99cb2f4462b8c4d10b62fc2622c1fd03ae0764819497f87b20f9402682b912ee319c4bf824d1922445c1ef82f303fa075c0ec82150046050c47d4c3585de31aa602c027005a2f5a4bfc3d907ca013415c897703b20f941ef8109049a0bba026cc671782) (q (ReplayFast.packedGroup 6 0xf6096812702362ecc0318bc880070f641ef804d007a029c095800304be10b488240038256013401e80a7220a0134062812b007a029c00185552161000e00183d907be10cc1f282b90f661b72095c04d007a029404f81d703b204ac47780228257013401e80a511e500f6001804d018a319c1f283d907be04ac01e82b9042e085436681fd04963004650864b124e000c02680c502460f641f2803d05720854600821703fa328409586cd0c96110c12f826318ce0f7c21684bb0612263a01ec003009a03140918c6703ae0f7c0ec84d503fa19a401e824b04c60894011844312d63fb418184bb824e12ea181c98f060625ca4b5cc0107ca0f7c493c8f302720bb48b28c91124d13560268c6712d6049c26a8297187513560eb81d909aa26f24bbc0370cb6261c8e2496b818a0134633834d12ee25e45e48985023625aa4c2c04d018a0d344bb89791792000c0918c6707b20f7c04b8c0122ca421c5f184bb17b20b3c135852317aa10b42118b6e92ef000c02680c502460f941ef898505e60bbc7348976930b000c02680c502460f941ef8cb123560bb44bbc259097525ae02680c518ce0f641ef8979179226fc1658bd104aa10b44f848f7a19a282a25dcbd717be12345ec412b809a04ac06280970abd11766468cbf091a3272095c1d703b204ac31a8637004504ae001804d07ca075c1ec81d90256008c321845d04c612ea22ec1d903ae04ac011864300061b6c0ec81d70256008c2218c0100060134062812318ce0f941ec83df0572092c22e896b1912312c47b82ef192625e4166897717ed11761f283df08ba110c64f8c5307ca0f7c1778ccf12f20b345ff89778a46262a4b5c44307ca0f7c4b582ef12f232444c2848d175125ae60088f787ca0f7c22eccb105da4592095c00307ca0f640fe86450975048e333803f09623152062c04d018a07fc4c4812b0006048c35585e30bae142463383e503ae0f640ec825504960ae44b5845d004618d436d445d9d3231e41ec83e3007630441b0833f150504ae2f185d7009a03140ff89890a12319c1f281d707b207644bb812b04b2092c15c89a90886008c04b809f138e23dc24b845d137923de6478c3d052e23da4d4c705191e30f464f84d900660a5c32d90d30916261e829845492ef01340628c6704b22d72091cc67024625dc5ef89838df62f8a4bbcc67009a0314091824b1352260c2f18c67009a03142eb81ff1312142409183d907ca092c15c89a9140604ac0018987012e25dc4f54a0383fe075c0ec84430d2e008c04f9086935332d437d8cac92ef25dc4d484d911ee02645ad848b092e327a4d4cc890a2a324a4c3c1d703b2008c31a86430db5260e14b86fd188125ae5ed82971d3111764c38bd68247031412c804c818b03145da80c5209e0314633804d08ba0f641f282b912d6048c47a80a5233123d62f185dd0bae17845ec82971ad9048e04b8cdc818b25ac1ec83e508ba0ae4062804d18ce000c1ef82ed1306048c6488d7f12ea00c414b899d220e1ffc40087e510a623d450692ca91eb04ac333803f131223d4052846909a22f2c5fc803f180246c24cecbff0596314a4bacc3105962fba091c3df07ca0bb449280c518ce260c09583df07ca0bb44b5804d0bc6075c2eb81d9131214240918975004526260eb81d9088200fc011498387be0f94176896b018a01346338bd917a22f2408f82cb0886075c0ec89751802008c84380a511f125d62f185d7007e142404b89f513ee14c404f89f292d703140268c6707ca075c1ef81d9169626a4176896b17a22f2408f8517059626244fb8097004525ae1ef83e513520bb42f18b4b07b2117415c80c5009a319c2eb896b1306142450184d912ea267414b8b5b013223da4cec12b186246dc5f786830a2e02ac165917492eb075c0ec802312ea2eec4ce498387be0f94176896b0256075c0ec803f1802008c32289830de232425ddc2970a2e2fba4c1c8f9014a260a4b5c1d703b2122c501803f1802008c32286f1192225ac4c482971b95280e61b8bf718960a5c28b82cb168526a6062804d176a280c4d48491197d280e00183d907ca117415c804d0cba2f848c08a0321ad2ed61f283df18692d763828bde96970f641f2845d0572000c2f185d7088218d43218c3e930f0a5c61b445d818a013463380030bc60f940eb83df0bae07640fe9099007a14246008023024611741768b4b130e45946484987930e262c26c851717ed2d2e5e88bc90a2e0b2c4c5445d818a07640eb90990bc6175c28481fd009a00f4011812318ce11745eb848b1353413c4bdc0a5069911760ec81d703fa00f4011909908ba097c1ec83df085a31d4211893688bb04ac26c848b120602944cc412388862f6464484d91285031602681d703b2048c64d8443018a07f401e8022818b25ec5ed8c67209e2fec08880c482472f6c6338127024601340eb81d912f6426422e8c8a92f72f6c0268c6707ca075c1ec81d905723a6414b84d5812e25ea25dc2b90db5117613180a5195a0826246834c8247413c062cc4f17b6013463383e503ae0f641ef81d905da2fec16588fb11f2008c01e82b91d320a5c4f2404d98ce0f941ef81d9009a048c22e8bbf193645cc0628cb504120bbc6278109059a051c5fd852313ed0826026845d177e048c64d80571696319c8b98bdb09aa12ec0eb81d903fe) (ReplayFast.packedGroup 6 0x324c4c18c40847f08fc07b8cc303b2318c636867506b231ac45cc025130d0d6663181ff00da0d64871898f10b704dc827435983ae0764012802d00461104630423f81ee330c1f283df03b20bbc11f80550cee0d646318c6d11c62fcc42d88b921c6261e016802b18c230cc4c1c50312db0ad407048b9931e04dc082485b80aa001c012915a86b308fc02a80f7017a074c37d8bb106b2001c012804301023104168896c86b31bec5d88055017a330c0e981d9259213f45d980e1026e0ad46018c4100560b44040423f987e311a07bc00301ee01b411f83591892311a1acc00301ee01b411f8cc316960d6442d88b9004e260c5e948b98cee000c027803d01021f4c0838e0d198a0b3463186eb21c5216e001804f007a31a45ef8c53199e009c8c3423f9696330c11f8359930e328442d8c9e847f03dc66186ab000601ac0368b4b009e00f445c823f17b23134611802701021f4c0838e0d227a0b145ae8ca6847f00f4001804f169603dc036806b19861aac4d488b906b208fc3cd8be886b3330c35585dd07be009c04087d3020e43645de8c1d183646fc7068c19058a04145ae8c2f0f561dac87c834d185a307c2ab878f06b247325deccc30d5622d45ad8e0d058a2d746644b5b98b61e6c62e48b9993e2f7c6298c29004e1a0c45c808119a61f4c5ad8b5c9353330c355800301ee01ac0368b4b13522ef45ed8c9f18a630a445c8b5d19a52f6e5a580f71352000c027803d17b620343ec8cd101012f6e5a580f713522ef466186ab000601ac0368b5d17b63134611913d194d2f6e00180f700d601b4027803d047e009c04087d321b22f6c3828c4f184a22e465c4bdb983a22d46384bbd800601ac036804f058a2f6c64f8c4d177a38325edc003009e00f45ed8bdf18a6009c3418e7097b7000c027803d17b62ef47068be78e0a311a5dec003009e00f440687d9010200040138bbc97b72f6c627802719c638324d4c9a9195a125464d423f97be2f345e88be7092a22e207bcb4b01ee08fc6428c9e825704ac2ee83df07c61784390878f0f5532165fc8c6317b2330c42d90bd0fa6041c7448c4d000632145d4485b893a326c244849b17ae322211fc0f70006013c01e885b092a19d46588bdd004e020487187d50fa6416486c8c9717e608fc37d8c02847f01c45f68bf30dc21c1411f4c97800601c466185170a4608fc6158c858d561a441aa423f809e089c6618669002a005c1ec85d7116a339c6428c97198a323466486ab09ea08fa64bccb519721e6c65d4c87992e1e6c64c4c85844e005c327845508ae13442bc8c8704923212643ccc30ee233a2642cc81190e3212658ccb119a3009c5ee4cb197fa1254001804f007a02043e9810718ce3a246284bff8c9e115242dc003009e00f46348bdf17fe009c65080810fa6041c42d8c2900e2314c34188c690b731a45ff8bdf0006328442d8ccf007a013c01380810fa6436445a8cd519a508fe09586d681ef2d2c001804f007a330c1f283df259a261c04087d5211a08fc07b823705d908fe64f8c6311ea22bc61c40f7800601e4138823f007a013c9668cc31696261c04087d321b203dc6588c7918d646fc4c14cb1a2ca330a07bc00300f209c411f8071007a013c9668cc31696261c04087d321b21f54846801518d230f45ef8bff18524714210885b116a323c32c8ccf19a603dc6684987a1de261c6508c9f093a126c64d8c8919da2ea2650c495197d31e65f7917f188131ae4c38c6317e631a4636867318ab148c8714b4b800601e403a8b4b04e130d62518d7a982331a424d8c6097c319f4754823105ae2fca5a5c3df000601bc1f2807505da01cc027803d19862d2c0628c3517c231b46308c4717e631a45e9849b1ced2f865f08c1118061bec5ff4c1198221f4c0838c4911923a9c6674c4998a630fe37d8c56986b128c5eb4be1998612245eb92c5197d2d2e001803d17c22d2c7218cbe969701bc0398075009e30d45ef8c2917fe314c4ce8b4a986b013c03a807300de1c14002cbfb184a2f6c6278c11004e02ac16580049823000485e8bbc97c3000c037807500e6311c5f98c6917a630746328027093a39e485e8c6d0fa6041c89e8c710f3631ca5ebc4f5211d2f3e34786f09787313c1658bfa977f339462342e18d220b848b24bbd83662f325ddc11502422f2249bc91f126e07ac4ac4bb9923e079c49b43039ec20c0a5d9c4fd22012dc688289aa96c70f642eb86dd0db619943ca497983ae07643218645004516f62ee81830bc216f41ef83e505da31945f98c63188e31b4638897905ae167c5b84b5d8d1a1bc209dc13b209d2d6e162810704612d2e01390bd0156001600287d294371a0480e4a0d859606dc1b891c1143608b2505c3e507b2076406d80df00860aea3f3c04101b118ae0eb81d903fe01d401145198cb600dc87390d285c70b8c08240f585ae19f428c9146800b07ec3f38107046208b407a862b031600124fac2cb13e9280e0378c6a9353124c5b148f7800e0422181c30311ed269e6328cb51d52313a4c7cc650a2a318a4c3cc69092a318a4c2c4d512f3146428b8ca292cf259c4c981eb134d25ae40a8844924f14645f144d58bc617742eb85e117f6424428a8bf88977061c6134303937607ac4e8412b8f360602062c68f22c9013627a82be807b000c01e8bd30242043c5dc806317e5))))) (q (q (q (ReplayFast.packedGroup 6 0x4b4a06bc02905a21a2c0038003001e330c32e86ab01ae43b2168c7bb018a001c001800d001e330c014865d05a2001c001804518963134247802518ae2ed433d8bf110b7045c62a47bb818a001c00180450052330c113805525a61eec5da8c9110b61f4c0838ea904621a0c651485b804a020408b8bfc8f77001c001800d001e1974168c6ab0d0a192c06bc0d70d560034007812b87b2175c095423f80aa089c08b80810fa6041c86c8ea9134e46ec65140c5800e000c0148cc3018a08fc3448045191a01145e380550086009466182d10faa1f4c82c81071d5232ac09887bb08aa30ec66284d10a320a3c8c047bb8086330c32d87bb18810b4616880808f770034007865d07b2175c355864b0256035e36b80d70db10316014800721160314168c1311955031601480070006010c0628c51008a0b4412b8c8d187631ec32d8ffa8a37196c71f43599382059c4d542d1800e000c0208c12847f1a2432e80f789521a92062c007231a00a603c8cc301ee00a4244916d182232fc24a849d093633bc4c18c89018a001c021907a818b110c66181d90c562ecc0708c4b026e0a3c15a867717ee30dc463802b115222ba043c1fd0086008a014ccbf01ee01e466181d9047e110c28d8087004a00b401580290c56260c1ac80e10f76261a043c51b047e03dc6618087018a0b4442d84430c56011464642d181ee08fc043844305a218ac022908318c10b4607b823f0a36021c0628cc305a21eec65a86fb18c90b466308c4b117201546308bf7022e0b4404047bb8cce417a168cc611922263a062ccc3130602f40e981d9000e013c03a806f01c2440446482b5021630d461b8081175a312c1688bf6810f146c11f80f719860f941ef81d9010e1eec003804f00de0bb446484fd018a2ecc070810b051e0ad40408519186625d44c748c998ca232462747bb810e146c11f80f719861eec42dc85b189e0154596485b87ca0f7c062885b05d92cb633b8b2c91932fec08b8ce311912cb666183e507be03148ad82ec8f77021c28d823f088603dc03c87bb188e319402a8b2d008609c2596ccc309fa075c0ec8bb30046038408581fd051e146461947bb917232443dd8051131e045c040498f8fa6041c7068c48917303943ddc6fb0f75021e28d823f01ee021c45c810b00ea413c08a8bf29173263c03a81171171263e03a8c7d131d26a608b8bfa931f2ff408b8c668f8f302c08b8bea810f03dc11f84430c560104609823f088618ac07b80430a36330c3e387d520b242344c78b2d199a330c61d8cc7115e19941478086917322e43dd86fb17e522e607287bb0df6216c63247c7837200023ddc5e30bba175c2f0909110b632d228dc51b01ee011429780790ceb13041a6451b81ee146c33a87c7047e110c31589a90f751f1e66181d9021604c406c87c720a622e23ddc7bb010126a666187d520b21c1445c47bb80aa2f9a33ac23f088618ac07b807919860764070851f856a09c228dc23f088603dc03c8cc303b20094016802b005218ac1ac85030a3d0d6661b8c0d0cd20ad4112835704e908fe07b8079198608fc35583590a360094016802b0cea14bc3dd850325a11eee0ec80e1056a30dc25f916c8ceb330c0ec89830a3f038415a8c3a8a37330c0ec851f0e0a19d408580db176603644c7828f056a215428d8e988ceb1c1428f8cc30cea015c04087d520b21eec4c7c4d117fe260a3ddc05701021f548468cc303b2038414782b5115e30ea33accc303b2326c27e8bb3026e03845fc828f056a014461c80810ffa22ba28fccc30d56001c28f867509a2034c3dd905917fe1c144c1451f8086011400380bd0bc617742eb85e1051e03443dd9059211a22bc6b68c37025a147a3ddc98f0faa1eea4c7c1d900ae01540288c4d17f2238e17580fe8ceb010c0208045017a037c08586750faa0204000805700aa014c0d68c89181e30e46268c230c9e3fec5d78c768ceb330c8468675181a30dc328820f0db60d143328c948ceb4164661851f181e2cb465286650db5147e327843903a6015c33a808121c61f4c86c8475131e1dfc3c08ba703f21ef21acccc303b2318c02b83590a3e02043ea9059211a1f1c45c80e1008a01046708c611816115c596857918de453c5b148b989a213f42818c6521a231823e3ccc3051e0ad44578c328a3f076445c435980ae330c0ec810b06b2009401680db0a0631821acc10b198607641ac80db17660364268850318ca0a3c15a8c6121a230cc42a851b8f8e22ba1acc10b0cea2eac05e81d3008a010c6708c6118660d6406f828f115e1fec40090d910a611cc23a8455098a181c29b904a86b301146308ce10cea330c26884fd08aa319442690d90a8611ca11fc0f7198608fc085835918c631b402b851f004a146a28fcc6d17661be4632451b8cea2eac05e8cc303a601140218c6118661be463284fd01be0a3c45787fb10024364429847308ea147c28d904a86b3042c66185e30bba175c2f0811702621bec8488cb51766001c827423f81ee08fc4718ba9017a330c0e981d900ae19d487180810faa1f4c82c908d21b211d437d8bb11352263c64983590a0622bc5a5c28f01c1263e303864f0e0a263c22a49a99762181c05e81d3008a010c6498c410c9e3a14382898f898a3ab24c3c2b51d31260e27e85031915238e6618025005a00ac37d835983b2) (ReplayFast.packedGroup 6 0x30cc6308037037904ae5e18c6481ef00f41f283d913ca098c15c408381ee330c0ec80d9056a020a07bc5e30bba175c2f08c57192632d46518e672121020e64883e507be0bbc04180ad018a00a43fd81071d52269c08f8bf0818b322c08f8bf6815b3a6408f8bee80ff04fc5d94029806e196c869402598c60184636806300ca2fcc5f08c1d0a460b5c4068b1110ba023c23b8187149d00166618025000a01fc01492d3018a310a041c10513ee261426a8523193501fe002848900fd001666180290cba0014041868901ed00160028083815a3272002c00518ce00940148cc3088618ac8b7818d0256413c0858147191a110c31581d903ae008c0fe80830bba175c01680810faa1f5c82c882122b6280c31482c50c3e115426880e1051e14641858e99083e14d44b340838106312a0a3c05518a104ae22180250c5604ac02a805117e104ae1ef8443004a18ac1f282ed18ce07640eb818d004607f44bc80050052330c8b786890de2051a041c1d9186204ac0418518831b00140148cc322de110c012862b18ce0f941ef81d9009e01cc037871705da06346488147056a098407084d1047e00b404087d50fa64164083845308aa074c2bc8629229e08c462e423f9842312c6498c750cfa43a20e9c02d08aa18a432b823118b106363449164828f1c5c0a386fd1916269c0168ce2828f07646208c9300561464040828f0faa038482c8e8a825730c4625802b19b23a12002c0ad18ce009466180290cba01e41f283df000600f400b800502560634315806f10ae074c176814721de4604648897f13ee249c5e4418d804a319c0568003007a0014095804f002a005c66180290cba01e45ec802701021f4c083823f00da31347548ca30d561a140c6423f807a0f941ef8bf9028e0d54651898505e636f20e9c02518ce02b4001803d000a04ac0278017198600a432e807907ca0f7c315807300de215c1768147180a02043ea826103a62f445e68bc9141a2f520e9c3e307be0e3c0e98c4b18362fc421c84d9015623fc4ef82d5140d074e16481d3184208fc5f642c998ea2fd411fc4d913e9074e1ef83e307360dc4506838f17ee13645034005809e005c64d862b00e601bc002412ba1ae00a40e99167015a319c0148cc3254e04aa0e9d0d70006013c01e80ad18ce00a466184a517b2009c04087d3020e04ac1aa806d00d631346118ca90f36458c653412b8dfa328a056c0ad004e2f74056802b025630ea0c6c6d70842192a095ccc300520094056812b08de01e40ec82b501c2140c463412b805600b40ec80c5180a30dc27e896c815b015c012802919860764168812b015a031427e8bb3026e0384085828f056a02043e990d918f214645fb917f192502b609582d100ae11bc6338025005202b4126818d0e2e02043e990d918f2074c26a898522fe32d20e9c05701021f5482c8cc303b2438c239867b051e038426885031d0a324a0c6c06d03b2075c0ff8023088211bc03c88c6815b02f402b843b07ca074c1ef82ef0f7608fc0728bb5020a01ac085808121c61f543e987d7020e43643fc89a708ea14542898bb118ae30ac0fd84c722c206cc2ce82c9058e0dd40c68191015a1efa11fc7bb08de1c5c87184d5130a08fc627412b85a2319c66180290cba1aac342812b0dae1b6426884fd0a060a3c15a85171986140c27e86850d561bc4162867f05d61c5c11b885a8e2f04c44d4467f9986140c27e84d100ae19fc0988c4f1306131c4028e848cff015c04085190fa6312c08384c68a2f015c74c8c37026202043ea87d320b2041c22a862921c6145c3788bef058a0bac2638c30825700a43428cc30d560b4402b80250cba0f941ef81d902561c5c08580810faa1f4c82c908d020e1bc416284c70f8e0bb487688c901c2093426884fd0cfe3a1422a8bef1d3218a483e467f8882330c32e86ab0d0a191c2378c8b131a438c33f8c869193015c661802505a21c5c08580810fae2084633828f0616107c464834d0ab624da464c0790295216e02b80810faa42342378cc321a614643148c8b131a438a3e3ccc3004a1c5c014813705d648cc3e3828f056a30c48698c5d0cb21e3c62c47c78cba1aac342812b0c8e075c1ef81d901c213442818c4b1d0a30c40fe822500463fb449b471783b2036c36a80d88c8f005c87a412b8d0a1aac323864902551086355812a85a3000c661802905a20d54035806d0d0a1aac02b803d01021f4c86c81070de20b142638c1b116a2d6a1aac6850d560f941ef87170d0a1aac1aa800285a3015c01e80810fa643640838c6700521f1c168885b0c5219ec5f18421049a31e242dd0e3198a148c5fe47c780ae00f404087d3020e000c0368cc51d5231423ddc67b0d06315a168c46f177e324426341bd9986076406d80d909a20a3c15a8c330cb6035e22a905321a503162578d7a810713445a5407f8052330c34491bc804b319c00380030086010402280250052031416880d70f76232412b898700ae216c3e381bd00fe020c4c787d321b231e203fcc9317ee045c03f47c7800e000c0208025182e1f1c5f5867b18a9216e6408bf50cf6216a4c7c51b037a451440049879912303c61c8bf918ee196c08b8ffa88e71f543e9908d21b211cc314867b21a63102464c007000601e402280c50f7643f409b88c789720d3245cc1eb14391eee0038003008a)) (q (ReplayFast.packedGroup 6 0x1cbe20d8ba68c5b1ca4397862c98a71bac2954b7987462de25f9c235047e0bc41f08bf2989b313411f4c51844e313e07282ec989b0f841aa4c4b8d0208c2624c32f06a9311e7778be51dd5310e1c8822705b53106176822706f130fe3a79220987b20ec475878697cb19945f24c3b865e0f9a61cc663057930de3178744986b197c3a24c33882a0c3c2174c31895616d2617c01b001a036a616c5db0a1130ae0d581c898530eec2774c259b1e34b40868dda98470fb4150485b8dda216a152c3ed054930860038178983f00ec1364c1b85e60bbc03690fc982f007400780d898270ffc39f85fd0f3105d6231817520d530462fd850f0bbe165a607d1410151303623c84be967706240c28b3a980b190431c87689807116c8354bff8cca1b625fdc83311b12fce3cd8bf297f308040ff82ee97ef44bc3c34bf58c221eba5f9c2e707212fc6172911897df15ac2fd845b0b1d2fb631c86d897d715ac0d34be98bf6425a5f3c5730bc92c8e3918b2297c7237c8f74be186c219b41b247c387ea47ba115c03b02f108a611582290f852f7e03581a097bb1a2c83c4bdb8eb215a40c885a494cf205c5334bd9824a33ea5eac68520652f4e2b985b497a30a0c18682ba979b0154119406780c6019c1764bc9832e49725e3d1f3085d2f0e30887b920252efe2468d3c977b0ca41c74bb98a9a13925dac3e105712ece01c80a897631a7c386435386a60f9a5d7c065034d2eb618c8fec8de73c5478886f31e252d6e20e8b5a975706141be4ba987c20da23c4c3ef0f112e9e3b287ae971b0fb45494b6382e60d9a5b0c6ef214d2d6e37786ed11fd2d2e34f877a965b1d3c92f4b23840a0d8a58ac73f10b9299e4fb82dc94b30f741604a578d3e1c3a522c5d30bbe143a506c203124d281e26e8f2a94070a1c1f349f98d8209ec15049f78dd62bca4fac21304dd27ce0eb832b2031277e76b8e5906e23d124eed26f23ba1b124ebc3a3158d26d64378846900b1d0c1b246c58be61b1440249af803a04024d4c40908162c524d3c6ab057526763178a58931f041c117498d87c20f5c1f282a8930f299c0c88a44930b0f841eb83629307295c5c68187164525fe196872092eb22fc422496d8d822d824b3c5f315d5249e195802291ff0ff480c903b065a192a47dc17310b9215e3b1885691f3011426042a9a0760aa41f348f59fe6063246ec46d09810d3e1f3834f0571232619683e6918f18cc3178768918301c446e410380d6040a45ac04508d922560e9901890bb116c2ca485b8dde192a42bc75f0c952016060853724d51fce1438e7c8f8f1bb473e47bb8bbe141a3c0c6bf250d1dfe1418fe88e2f084c13b4713881e1fca07ac05901e903160628e688d530fc4936467f8c024092041c1e10105193e330915c8727106c1c9462b811e407a314c0fd255d177629992b68b7b07cc95e45bb87fa486a04ac0310129163601b89dc8a3301648af45178f021aa228ac7811129144e3bf871287030c341c044c780c2131a27fc315255113be1fd928e89ab01948e144bb80be22d223bc3ef202d11ce7eb876b0ede3d3207bc66b01ed1156221862a88a70fec94444378966432a210c0752145012e025912a87c7105c859919f0f550e0620e86ef047241121bfc23b00c609c21bac3ff02e61cfc1b24355846a44620d4c60f03510c0e1ee83d306360aea16ac2ff21bd0b2618e8432847f10648e541d387c20f5410982ba837b0bbc17980af242106361f791ee829f1b5421b414789de13fc2f2413b87020f1c1bf412b80aa383207bc0490b19035e01b865b08ad021e0eb81d9010d0316037813a815b19942dd408383ca274203fc31520f100be0039086804b01ac0844005800a2f040128cc3005e022c244823f0006300403f916d210e3274646848b195500be4bd8025847e330c0eb81d9005e000c03f91010a0600940ff8023088609640a74025805e000c87e802f000608fc66181d3004a12248808503028e076406c828f09a201fc1f281d707be0bb404180ad12ea23e447d8022815b00942448cc3047e00bc001807f03a64404268850303b203641478147037a035c256818d191d020e06280d7015900be049802598ce00bc001803d07be019c1f2806305da020c01280690bba178403285b51986267407b812b011e26d2095cc1b05962fb207bc45d024604ac2488c9c810701a42ee85e100ca16d44fc89d7011e12ec4d74025805e000c03485dd0bc201942da8cc3254e00941318082804b0f7c03383e500c60bb40348c63188e1eec0124083800601a403183df00ce0f94176803d192203dc4f989f913ee11c447a402f847e330c2ee85e103b201fc06c81d322da0a3c1648c01009e01a4033806300ca16d401781bd08ba1a1434380830b7a309a0dec1d901b20a3c88084d11986074c0a380d703790b26661823f03b245b40e9807f03ae17742eb82d5060602a40a784430c56008c13783bf0c3e0b220a7d1011986076406c828f09a2074c22e8147029e30f464780d78cb6035a181c23f2202330c0ec80d90d9a0a3c0e9807f009e01a4033806308ba4b1c041814685ab330c11f910103b2036436986a485a32ee447942c98606255211fc0070072000a0e9c1d9056a03620decc891916312c4608bf6829f076406d84d101b20a3c0c6864f01ae053a0c6c7051915035e01b80d6828f) (q (ReplayFast.packedGroup 6 0x126c5df4ba987fa084c5d4902aa2e722fc38351678ab6459a8b7c31b04260af28b5cc8d2051459e05284b8a2bf0fdc219515d8a7e152c4d0515b8c1e40a28a3c57f08b123e601c88f8845f0dcc166822ea28b1a7c4bd4baf838a2eba89ed13d025a046c67e513d9bae04546924ea78e7e3a9a89ac3f50d8217b43c5512b8cca1e3c8914977807e400a428c4d912ed1f963f2885108b143a62c892390b25195632a90e8a197432c8958e5303b6379a895c49123ad432e72a81db1bd542c63078562a0d717e483545bda162020c4e84125a15e16f44e8410d80aa043429190ca804f009c0928080a233338c64b89d0a22f07c4519911594fa441e0f18ad4a203156423450f58cde155487950ef8d061464876c8a9005141ae1fd906aa1d30a648694d8185323602873c66b1ff1438e0bc929502fd438636186c11429435e342869104e1084632d82109797435c7cd48098a322f2c3f28808a1af35742478f76a1a322a445950cd80c602a2865c0ab05ae03e285ec67b0f79428e1a08f66a13317dc31050918bbe17542c7508387ee3fec217507b90a611627dfc5fb0b1d084610884589e8b3a647df83411e8930860098c20978f0fe45e3506b8f6e1e527fcc5f51ff13b7696091930dad3a9e19483b124253386468878887c7338483585e9139a23bc4798edd1d4e17042df85e70b860fec65a87b3082e28a40a790c50f2a1b244de89c10e461cd44dd83e30c22272c4e790830f521d3c42b89c303220e8483d508391de23cc370885b137e09ec17e80f30822207a83ec39d084941ee3bb85a51112235a836c68908fd41ae29f89ca9cfb1b2473e4cb58d9e1cec3cc4733a40e1ccc9484bdb8c122f6a58ac173162903168cc80c49893103c65a4967876e31223e3c28b0f8d15d62f6896686670ccc2ba505f87ca001435b83d9057d2fe60158e98837b2fe40de493987de24e282cc3fd2439414e035911498df075c637504f923e0794488504b9a6a125c6a94cdd99b2374c6fd82cd1bad336666e8cd91d7540ce3098936a03f38344994e898022001c0704dc782d2371a680c6611d1104be7798d23091e3bea08ec12f023a34026f9cd4f022a37ca80ec011000e036245ad01d1e051ad628188b482630a3435a4117822e40740988cfca03b045c6f54e799cee34d473c8d52a02f177c2ea8592a02b0ffc3cc4ffb87b60f4c1b14fd782ae05e2742c1fd1d093b762f689d28107184c0414ead8ade06aa753c5eb13913a2e24d8f5e9d1301142354e779cee3db42478f909d0b080415d4e7f9cee34d473cc48d1a7d39de24a849b1eb139c635b80049b8f15cc6e34d9d85320a5c6ce4e69830616d2733c66108d533c62f585e915cd020e85880830c2642c44dd4083810626aa653c3ff256a1e6238ccca70e3204a40998cf08a0f17fc2834e59877a05cc7f34d7f83fa35fa069c0d30045390e194841b071d371e1958dc682bb06940ae4e3f8bda17ac5764e0d83d6246a6e5c5ed0bd22bea503ca071e7936f6052814a9aff07fc1364d7b9f063e9424a8d449adb106c3d74cfb959a07ac53a48b987fa47da0f8c1f119f629c40f8c1f1117133ee0f28a2699df199c23248b58cce22d2676c3db07a60da2198c41b0ebe0cc2674c3ed07de2a52673c0c114e92e5e1948b9699cb072c1ab81ce8b7b184c2de90af1389338e7b08ce1938a07ac4dd4927a076249c1f349f580d2052a08fc3bd13e9045e08b811f1a89337616782cb1db9336616b8f1499ab18ec317874299a7084c3f14cd19b120a7c73a4ccf880e0dea666cebb06e2391a664c3650e2a20165f0880493630e8c4d84cc78c021682662c3a5140932e6009800702fd32d6304819103bd295e2a38a569963028491442c9882e0fe41644c3d8bfa42fc3ca4ba38dbe2e147944987a50a0f9a4c1c98713052e2620b8c3c970b2e145d18b88970b1cb45c24cad87660ee419a40ff98fa03fc3254cab80d6068a59dc6690449261e59d898699530e240ac4ca78e3233d40938d2291c3325c88488e08c8f0024003810081ff191c00e80fe91c3238464b4ca584de09b405386a491c32384651d0b119430efc2774c9b8c22404a0acc159193523864708c96993f0ef410c809b04d9326e38e833491c342c420b9295156e2c0454990b1077e10d41898aa504f627dc360830707ea238264cc1d514f931260c98c48992f2b540f38a7c992b405486f4c3d87724a0a5c2c72b17090a561f8829506820ce461e4c878d82321a649c6c108ed324633b867d0e11323e0fd918f045d322e1f7878a991309ec1f887dc990f1cb43c34bab864a0e7c5d5478d87e61e325cec3bf08692da67f98787067b204c3ee833d054125b64b68b9d0d862da24b6c6bf12d9053e200814e990b10041f34c8185721aac33486d698fb006c00a80fe98f71d643bb4c798f6644222c6c58d09bd165e2fd85e509e2165a5d1c731174531de20691e69717085c36982bc96ff1d948a5471f8e3e15cc19a4b7997162de45bf4b8b874e0e845c5433186620e4263ac32506911c861868235083241122bac5750e4131c6184920c98df0ccc1f34c6d8032002c06d4c6b8032036a634c7330be2059c4174c658826496a631c16715f131861f9878098bb085404d827698b707f40ff826e98870f341918c4298b3131429b852a98af00e406d4c558d6e1c2a5d3c7590275) (ReplayFast.packedGroup 6 0x1b0c5a64027812a213c01349738d822c924afc2d1152525666448840926f1cc41074923807601940e080a8923f15ac2c748fd801e0afc15d80af210123ce20b8bf491970f841eb83608c6b18d454940d3801e0334069486b801e19a48034087801e021c0014081805a311404047a9801644fa36dc00f0662216a321c6430db6366c26b8d948db7136c26e8f5e8c873e9c6d084d91edd18f667d8aea8c6b29a40f58a8685a329a40f28a1e801f003c16889368a8b21fc435448d86121c3a222c28306220bca221c60f0f4d110620d87ac81bb184490c40178c2216ca007c00f002e0c741fc8417085a0efc06e4101875a4272010c415061e411200ec7b32165003e0808959209e003c00bc10111e5003e1df80a1063e008408089590c6a003c246801724e6089413b84430c6a14bc31e86a50aae248c4d2844512bd005e010863d0c6a005c5d2801c802f0efc050831f0c7a18d400b800f04ee09d411290f120f10076050831f002e003c00e8440891b0efc050831f004218f431a8017001e00741fd903d119641e413a86a50aae110222ec4170f5111169029134888704048c6895888830384675402181ba117422084430042028c25c4021888a008206ec101236d00860808959206615148b586430c6a1b6c0109033123e110c2208f871f6e3d8c7d8848d01ba0c7c8a240dd933225cc007801d01ba447447e4021a06600848b3516ba06645d28b3c9730d8626628aecfb7228a3ec2819c441088640cc25b51458df63c1a819d0330882110c25c86430c6a1b6c1349144a2b70a7c14b8f06a0ab105482a5145923e3e9c871cf030dee3ea2819c1012065268606a8508933717c42b481670e65151687189a10a8a266a871c5330a722662828c7b310f540ce8ae8958a0631ecc0a74c17860e1c2a222c6430c6a11142208c170a12142c2ff86d8923f0b444ac86430c7a18d4221800f0882007422e891f209e40cc051903109720fe41fb855701c208943788315077e050c1758ca4a063190c31e903d0de1247e16888f392b223cc0f4891ea053028c2ae4e7787de1e02739c4951a6530fe8228c3f214d362e20087969b0b185c8fc889c934b17b42f589a49ae70eb42184cd9882e0f9a5dbd2510ef526be1d18424932b1cc4813498b817a25a629a926a92930c7c8bc49438f66431249ec7810d7e239c43684e2922f1cac488c3ef249d242e1f99031240d24260af8fe6920f028c0e8438f86520eb4209838e920714cc4524447913a185a168c2d1088e18f431a84430882459c3524809882e438a3f4c7e9024204b46c547e99a4e049c67c410f821e045467c47a599fe04846b947a1861e41422b2c5351f4d111e22382d182020b42223c443088211742ad84b682031ed42b286830bf2189422387a10216005c00e810112be003c00e810b01b6189c35f89428f431ed43128021069a156c47946838f6a4a32313cdad021e381a2b2c7b50c4a155422e44f98c1a16d222ec0211279111e321863509f2242207cceff1ce60a7c6c240218882467c010917f1ced00868bf802080b70a6401440218882110c22e8021233e242c244805b091a3dbc48b87012321016e220844308ba00848cf890b09123f0402d8fc30dee464407c405b80423f0402d8df708823db4221845d233e242c24486430c7a1bc41628447021604fc6cf8565232200cc14e84dd1db21a0c404456584aa09441258f471e223a6c81480290ffe2084211830a888f157c2b185f722b503e68c98fc880b7242c09c89ae8043242c24486b71222008409f84fd0ac9008631384f90d6e24442448445088e1794858805b088a189c27c84470d6e244448587a10bca467c0108017014204e48bf8fc30f4a3f1c30881a31cb6475c2cf896880b71e8431384d1233e242c22086e1120604e40a0805b04c6096417880f91bc2375c6b88dc51ba647140308bb681f31b842918cd91315016e485810b233e11046cf8f6d1bee4644019805b0156148c16787e901f1240e35b89110f4225242448563233e242c00b801d0202265448182691b3e37dc08789069207467c6c48dd7021e240a4cac01d002e04048cf89951ae2046c48149078a46241a4cad19f024e240a4a4c489122d1e8631386b71222467c485848908821a6424687a12322245e220856323163dda3d0c4f9233e12348b584410df63dc43d08f768c4f189c35b891109121592488c90b0886110422e82690009189e31386430c6a1b6c48891bb1d49244648580a10042003c12f8263042605dc8a28f471c5e06ec48846278c8618d436d890b02821b5c200820505721adc4858141000a190c31a86d70db602848cf8489088a111c8dd86270aba17e42f2860d122e11c44a44917922e26540f18968a3771adc4858141000a12248c5855ca36f413c4ac45658aca462c90751b18cfa38ea8cfc4430d3e45fc7c849af802e26ba5f9c41b17e5464e8c58562a32339dc0a08f11091a3bd2814ce9b05323f0273fc2971b4139de73b8f5f091a3e9273bc49109163db2485c4410886242c8bf8e76842300dc108490b8882110c244863d0c6a39fc3528d52921317e436b4903a316240c4858471120d240e93d860d121240a422585f71205463e69a8d3f091635128c6c6031291462e22284470c32461e30d85e4a2d711048b5518191523a028bfc48922eb18f431a86a4977f)))) (q (q (ReplayFast.packedGroup 6 0x427c2224b7f8c222dfa62dd15b1b0d00d601a9146977f125c5df4b7f83362dfa4fcc2fd13f1310e02a8ea898670fe461941018826040248fc5f5123d30be1ff8ea6931b17fc65a45cf87ba2632062c06f018913ce27985ce8fe71b343f944ab895646b219ec3f106790a5614f8294845307ec11443c7878e310a60ec3f1190d30661828c9293f30fd44fc4c0b9ec2325a5d5c40f1755302630890a71cfa21aa5ddc61110d61eaa4b7c611003b0fec20b87b322fe00724a7c7b92181252e2b78590928b1ec489f493f88021b5490448498bee2122101ce850d6e0014100c20104063362496c031219e434a218c86912d107ce4778431249a07ca494c30d057107ce4aa81f3126510c6218892906260a5a494c415061e39c2218c4170f660fec81d810b18fa30bc2198431177609945e0491b8c1e1eb2486c0f30dd614d46f7482f838a16da0ffc6eb103d07f61d790e0803f007c48681e31235007e0fe892d080e256c20f83a303fe007c4a585f10e56244417c8e211c45007e00f856b0c2207fc0fe892d0746256c31b8649123625143a2892923ce0c940f58c8312aa17d47fc858f0bca057c41785f3127e13a488d49459236007c20f81731c1a25144aa41ff83fe007a490c5f10e56338200fc1fd0c7e19243b4891b125a253c3ac8015003e06440d58e6083ff256c20f89210386246c706895503fe17c44a5894592de47120ffc95b07de07f44968407074624840c1891b1c1a25540ea81c30efa107c0ff8201238a25bc4a5818d0e560ef446f891112521fb441582f9064a20d41bc82c7124a10744a282ed0c164a7a4b7c637001a17d42b591390b22156c8804921924238344aa492192b618fc31b80150c9218344b785f10be624844a5893f0e8a05cc2b592191806421a4b7c3bd03fa24b41d1895b083e24a48f38325105e057c0e580a11c4507f61db81fc924318342f385f11296486448f8d07226d07f60fe91c3129d07f648d83b70c6e19240fe874512520e9c8f38f4c83fb256c31b864903fa24844a587430be215a40c6872b06ce23940af92629243107c91291c4922b183c3a34913864a31a2167c2d7059e3ae21a1c4b904d612da14bc417052d0cfe2ad8746852f0a5c1fd833f077210b219fc297001a006c00a820104060fec1f3800301c2175c00286b70f32407c2f1863f0c6e19243a4833f200a155c22d8506867f0a5c006801b002a080410183fb07ce000c070901f124207fc0fe8271000a0fec21685d70d6e1e6431b86490e92005400185e30c7e04d409f833f0a0e116c1a69087077e07f40028015003e0ecc0d083432196244a14bc7a5052d0d0e1a18299181206bc60c4343981606bc60e433f801a007c0e38176852f001481d8297067e109c6bf433f87ee18dc32487451252479c32286370db23f8214bc00520760fdc4b7833f084e23bc49486370c921d14490829723ce07f475a4297a3ce18dc32487450c8a0a5c36c8f24852f18dc324874503fe080414b8daf026a0bb417e8924867f23bc3228637001a007c32481fd067e316c05086d9186a05dc7a98e871c3a0d14494433f98b6191431b86490db230d4050800d003e05dc71881fd0376245419f83431d6525be002903b07ee18dc3248745001a006c08580d90c8a1b644b78f251252479e396895a92df191431b86d90c921d14093830712de36aa80fc00d002a006c06c80029ce3080410183f91d0a39c41f34e1ba03e2552685ce1b1a5e06ec6854e1b837e06e470d4e09a3ce06cc0dc8e08a3cf342c0d78d0ea39b06fc0d98e4ca13713f415c4e23a38a246a3d2c95b0d822482087c10f0f4938163758e049c4302846bf4d078c7e005484d4d059a0a341c71484991c41341e24784931c4534166838d0509163422755c1d50c163aaa8e5c5550c3930be006801b01b2053c617413d827a3a4a8e2c93303ce23ba755c4c51d5525f62aa862492df25bc396897ca387080c1c950a190ae42828dfc535242946ee04d821504d9372639f8dc8a36f1a248ca50e1846a42724f6cf490eda3f324f4d0e113d21afc4f650078a7e152c52f42f385e6401c176519f8022001c06d500f83220e843ac840f201d464e19483b106c94646238852c9cfb0a2c73e50df85f6437a8c6c65f20b5462e20a83131fd945fe85f87aa9c0b03cc702486b8ec21d740db44458506111418882ed207221ac15c51758c1e1ed420b87aaa2d7112c26f51678c221e9a8a2c7b107fe1e5289fc60f0bf21eac85f87aca23b156c31240278932009a87dc051022a06fc03e4091813a024401148e380da238a007c0af0082003a85fc68d0f2e1aac0c050bd850641141e982ba9be701bc240411d823a37ca840c5690c02168a837c60d0585188e2fb85590c45413e0c9819701a508be33c822e972f2e5c3b445cf8d5a02cc267400f801e173a653c00f194d28360078a0c924f003c4934c3d801e30f242dc00f10b52d6e0078b5a91ff003c47f42a9801e0aa24c6c00f1319215e0078856837b003c0de5007801e401a819c00f20dd404600792b49913003c9164c45801e43ea451c00f217d192e00788a28303003c0c041b7801e192a011c00f0045014e02981b700f92e9621d90bc9707421c31c84ce969b40445654b498ad21cce2f88732934b00fc2334999a3be16d2427c6df2242164204ac0950d821afc5a440959706) (ReplayFast.packedGroup 6 0x11aa00ec01d02a1323e00e8c8e8c5b00743164229803a08a23e2c01d0f89224600e88909127007444948ab803a22aa3dec01d0f791efe00e87be98b703ac37583c2979f1a7c3bc4bb98d7e2ee25e3d1e915e2277454843c38d7e153418088ed0e160f141e18ffc972f12bc2c74b359f4e320c7d549899f4e33bc7af497f889216024b8c6eb01d6449a19ecff30efa322c86e85c50679189e1fa862692bb23245cb495786322f1a4a8c603166925363959022928f17c448b48598e5a216249dc40110b524d60058576925f0ffc35b878f06d20814611492b8d3e14ec7f2491d9106035a481c6111205243e308856b0bfa1e4c3cb873b12070f4c1ec891b257e1eb2478c3fb0db1228e2fe82030f25223e2fe87950f260f5436786c90c9223f487f864a91171a640518887862a4b0a441c57112fd20ce375841125251f363dc88e08a1315ac22d8c03097205c40b5847b0046034c26590c2887f21ac48d9167083a2f3a21ec79b114510ee22d85572122142221cc60312050b8693782fb1929007617089510f9a255c21c843f087a184448e81d50c0a10ec49a8417003a20cc4ae87b3128e25340f2890f1996223c43f8581252a1cc4495483385c22544308843b126a00743e68957123a18140ea843f087a1df44c488371072253447481e503d2226c425890f11e2185c49581730776241c2a7893a803b1f344ab85e70bda00744ae445d8a7e185a170c91d087624d420b81d505c21f344ab8601110e10fc21e845d0306064449783b509de25743be897110721d3c46f8e7b109624aa22ec43b126a0b843e689570c02220c3be895d0f66332a21dc7cd12ae07ac48e42e1923a1f344ab82e103d624d2170c7cd12ae1804443843f0876117466385a303060b8222ec7cd12ae17b44ae83fb110e222c41984170f664a548e3891d1256403c49742e18f9a255c2f6895d07f6179c3a78759125e105c3d9845d076a0e543cb82e1085d265e1da84ee910f243c44381e51239251e2fe801c911b00fc92a488792ae1f363e68951111a139c370899722ea1d3c4438946932f22343da852f0c4922364468934910f10fc21d843d0c0e149444385a092e310fc21d89708f9b223449a89970f9a1ed493d8c5a987b17e43db8620932f18342fb8621111a265a441c43f0876220a446cc3d111933665ea86a4987b183c2fb861f0ab230f448e4cb58c7e008c2318590994f035436a916e992f11fc240862f000e11a2649c469123d3226349913a98b710e421d8f771f36119c23280071c1d30f60f388f092e325c48a84c3b807e01a405449a392ea1c3a2a2c4df0a8a160241ec83d1185223644689a2941f0f7c1ec885a934749344ae4941883a216a446c88d07de1f3421c843d127625043c086bf0a8e49224cfc2ff07de14d437588ec88bf117c95d499184ce0994260439985d60e62482c32907620e4a441c9711106168a3e6c7cd12390036188800c8f9b49343e649018bee472a3e6c95d13461f343078c088f9b1f342ad89970c491f3650787cd120a14d42a18900920b267c2a689048f9b30ec3e6899098771df40ea8439087e10f42f9883910ce48fa4d1c9a3141f182c4a349a392ba0fbc0ea860f181230ec4d187470ab6283c1f7877d03aa10fc21e883911be079c3c08900934710fc21e89a30be61afc49c4c3b8efa10fc21e85f117c720e45f14c098bee41ca603c7650b712eee1b88ec8941f17cc0f389008f9b1f34446c5f312811f363be81d5087e10f444687cd128e10ec21e92810a49265e3da893493271cac2f890c9031926262f88439087e10f43be872b23da223a4c0cc3b14d925c621e843f0fbd25be20c91b292cb367462d4961808231ac0bc495b861a08fa4aac5f9128a1e5c3c983d307fe19ac88891b4928b13d4677405d806e0172499c6e1193524b620e8311208909068b988e6801b00341204445801a111200ec00d00392496006896e923700345dd4911801a3022007c00d001d23f600690a08123003404848ef801a413a435c00d10d5228e00690be90b700344a24857801a23f2069c00d01a51b6e00686da8f4b003465346d9801a30f2325c00d10b5192600688568c8b00344c4463f801a40ca31bc00d20210a5e0068c888407003445141b7801a192a0c0c00d0301035e00681b680470034011405d81ae196c507401f80ba458a00dc5ed0c0614e46c240158aae0532006c0151266003414b83f90405005620f801e801b003418f800d0c8a18fc31b80150036007c4c989650c92265c18d831512e21b64378898102121b047024649a49a386a313c6c10559007e70d924d003d0ab629f85ed055910a6055892c840317b4902920683e7165427b911a801b00340f9895a81ff107448d400d9c4607cc10083f9085223bc18986370c8a1b64006801b01b218fc32480ff0f4a189a100c20103e6191431b891119860c6436c491192221b0418c896092230c4c47786450c7e18dc32480ff124a039c0f489550f6a301c1004859874e244225dc21717a10e2e2ff8798843f087c506438787160e1c1f3415182a2216425d4c87a29a09d2641c78f015923462f6872d11a2212a63ec65f0cba1e4a0d3c00b000e069a086c2d7021a450c2634c698636491261dca7f240e29e2222c1d71912417a120c41905060bb41208401088a32240eb8c3a888b100420c828320be)) (q (ReplayFast.packedGroup 6 0x374480386050c2628d401088a512bd00862c68317146a1afc0029007083a18442f583f9010a42ac516834f113a42e45178021017a034406585dd10da239c4258a2313e6283450590fe804342ac1fc8283227e1e848ad86d704921aac010434f8bd621a47f985dd109602f41a78a22a0ab0ee482a4dd19ba2020a912c0fb243b03f4011512f8896490a809c6bf14fd3d860a48143014a1572753c3ef14fd367620e861120261bb448d87ab0eba1bbc2008d9d097537466e881f09b9b100420e8311050627cc6e685d7000a417c35b80d11fd21e640de82210e6e192a6e6c41d06220a0c8978dcd1fd203441108f609ba337442c6831703ca3a9a6e8c58d0c2648743c185eb03ca29dc2a586bf0c06185c44e88691fe617746e880bd069d48862a588a4a43b07944af9211887229da8f3c8791039189e37582fd0c4d16362c689139456079453a458d8b1a020a0ffc54b0c0613140ff458d8b1a28840f28a6a8b1b07c4904858d03e228742a58417188a28d430285eb1b0a288a2c6c1f1241207c40f2861314fe152c90e8a6f12920e9453f86bf0a9617ac53691e71ba2244c192872d11a2239447388e90e9e209c3e5886d10f223cc1a4877b0c2e1b8434f85c92422163290ec4170e5e1b84908895f07f20c7492d521b97ce008a90cc2fd04f6104426292178dd64a2a213c42707cd482618f921ea3db025c1384f0990a6224a598c53f166137560608a689ba329fc167d1e70f010b3678482cf1baa0b346e846b38d66133a8f3c3f314d9475674481429fdb1afc3618a4c96171afc3618b0a96a31afc3618b50988b0c7c7f64223852e367415f82bd050e311411180d69f67479c2d946b38d660f9a22fc5fd08bd3c267848ed1059637ba164c7b30591372629a9208987701248f6443b8bf610ea5dcc5f31771297e18491d486bb1c0c7d9435386ba0d4a4dbc3fd248d256e1f58dc8894f129c61d46578506256a0fec41903f900d632b8034807b042c01e434fa1560a0c20a830f20be0fe41a742958efa0a5242fc0bb0045150652f8541136d1f163e2885ea42b14fc5674c8b8d7e322a909c31b057d2ca630186051651482637586c32411437e1f690de94a71cb43958a5285c30fbc170521187ea0bf4476520d852e40aa904c2fd0e1547561808307167d04c62668130a26733a46e49132a03f1a242d94d7388e63f12654c4131ae511b601f846c8f231e4437849798c2216cc2da886b033225e4654901e934f375c08c8d2486d319941b44791850e269a17acb5d05e91b2e3c886cb23a9282e3ae8cac807b001401e86b7141547ee3988b38a2a718fc0e84c078336301a61cc65d187117462e891528e5f184439751f9948a3efa8f4c56b007647a405451f7850a02ea8f6d1a51c7a1e6201dc03f007616428f4c06500d248628f3c2450b6947168a691c4a3a70afc89f86d6a39712e425f80450d4611b28e2d1c30d1209d28e1c27520e609b28d9c84f0b2531ae8a0919f18d546b627b82bca2ff1e6c2dc4b7381ce2dca635cc6b034142468488f16a2e73a3c2d951678ba2176c2874dbb8c5e36ea38fc5e10e3d458e52285b29e0b3c147d98fb10df63eda7d9c6f70e023eca5b9c0e916e5456e8e982bca2a3418488785b8a28f17b42f58a62a287039c0758a3e8363384c77481b11c8d44fe15f86690571411e84f86cc8e3f1c7c1f34387988a0e1a6e4c3f315ad1e36823878c96df17f46e44b0f961e2dbc5944b0f81d203ac587512f8c221b2c3688b5b10d6429a3ddc5d30f7527be203840913dd44962b18faea2231a4c34384be980705b460147f38f361fca880c7411ff943fe2b585b300e6452a870c6890b7143762ff87a48fe71fcc43550d38c0613142998526a19f192c48850cb8eca0e52864c5ed15ad43062f48ad096df039c5b750bf8b6e16cc0cc91aaa14319bc15e50919c2615fc77a50738cc61a92827c03f234941161f789d297cf075c5f3503b807e01240e55033809205fa739ce73019e008a1acc3591399408e25f84b90cc211b2042c283010926ce8a68ecc936326c44d94cc58756331280fca0310d5404630191be9ec32d6c0de46af8d5e3d5e05b84ce9c7309cc87984bc97232d743d6419f833e06740114b8196e603a458b4b7d97222e043958b7c8da7174c71c46cd8da61b3406b4e739ec2008a494c2831251351e3958582977f351c5df8e731ead3ff62308fbe9ec331146bc4f53877a0c34109808f254938860cc8e209e9b06642da806903953ad61978c849d4f487c53f4e858c264464738d0650b79388e370874f11e538860ca80229c3b008c04892168e67180c29990b88b8f171c3994913873e244a70dd1df0b6d383e8ef914a9c1b1ec40a74e058e621dea289c7530a2536be375912c8e371c6c0ad85769b3b1b4436580d68d771a7435d870e9aff1bac8df4bc785f22f1a683c41924f10f0e1e18afe99c31b0c52b4bc78f6a2e724a8c5f70c3217921e1c9511996273c1e18bc714f617dc27387b5230a1b848f48af10a5e2a440749124978f273c4a88ccb07862ba43da8bc68787254466583c30bee1a0a1e1c9511996273c27386e115462ba453d80e707852e6e2f885f31735332e56989cf03ce29ea64ac7cf16bf0e8c16a495192a22bf246dd12f11b525464e781e914f524d63028950916f1afc3608b5e912322dc4484151926a) (q (ReplayFast.packedGroup 6 0x1bac16e881b108a2d7a1c3c315070d08f61de823d02d226da1e3c0cb052e388404481ce85d308540bf42219b8e08f202ec05d15a906f62008283057640e420e89f3044206f437786ed16b6175c3d242239316030a0c5c3bd1fcd017617a805d0316088c35f8b008547028418d82a28447088c53e831b01420a8c3dc8b0107de17cc3c088df11ce1fb4438886d158e2bcc3058969017a030c0728c49237e24cc57e42a387020edc11a92c30e42470c35186da84472c04552899f15e5062e02e818b0f7225b436e8635060a0c54793418b94fa2a94549921915e5017602e82f5031629f420e800d1496088c20e800d14962bcc26285350c16373455b800d158e1004141841d0e3e367430883110142401c1748205042a0a8c391873115f217f43cc858f0b2625e415a91cf09460532151c32507d60a8c1a442e9862210044948bd101961adc00286ca85472bcc308882310e220ac15190a70b661b8429242a38e9e1e6c66782271259088e20e8afd04462adc4f9823d86220a0c2ce4223801a2b1c20e831105061004192900f0fe220c40728889244e0bb45ed86ef0dda2be47b082030bfa401c17482f30f31003620e83110506100400680fd088a106484f822304861bbc496418b88020bd455282ff03162b1c1d18af30dd608f455b827d8636028410983bd19a63bb43488790847b0fac528883f10e229f4305819781e635fa0c5caa505fe100420d8af303162adc1d8831b114a08f4639418b8dd6106c17f83eb074e294441f8841108a205c41288bf246e1a6418d80a1076e317c0cb8eed04ee0724778879b040a057c1e3834680bb0bd45798a9300ba296a061c0a1062a050a02ec6c3060a14d464c8a7d12a6102c061818b158e0e8c80d8841108a204c43488bf05460a944b484e30e16295c35d8037079a09f42e085ef08ae1b9c02e884d0f7a1ca4289418b860a14d40c583cf118a2adc3e78a60818729f42058c99083a1b0c1828535017a030c55b83ff079e2b1c1d1901b108a22fc52b870f15c21a640518315077a09dc13a800502860864172823701f6249a1e7c6c3060a14d42628905076230bc57e8af90bde062c45d88bd12be204c1e78c23040a4aaa0c5c6c314ae1c3c4458ae0818702fc06180bd0c16102c4a986c3060a14d42628a61107e21143f68871105622fc3858a570e1e1b9c570869901460c549618143158e0394807852703be017c23a818b0f8929861d3901a94b72a4c552921914f9294e0c181ce94a30e9c16a4a4f82d205bc0114583902621f46118b230b05292e188828316f227cc2cecf53241908f618d823c869f15ac1a74387876e313211ec23d06520a1c82c41978326065c62e838704e90bd6519859d05ea292c5154a4d8c1a30f2525c1b70f6a28d435f9109149528de8a18a4f01d228da525c6dd01be296c6d647438cb636ca17acd470b3a28cc8ff8a4d149606dc273841722ea1ed436e8a630eba49ec3608a610e563f8436f874307ee18c48f582f4949b06dc36e8a4d062e3fb43da91f124f60fdc36f8a51146929360db8a4d1fda1b7427391750f6a2d7493d863120b60c7c8f883f714a3294c7f04a4d94ca2934523921914a1351e2ce8a3323fe16745198a2b17c645d43da87830dba3fb451685351f76156c1a692011f3e11c45184be3836e28d25dcc5691a8d29062b48be292bf181c951459d946616744af4a3f87de2ee48ee87808b3b2dc42ce8a2689a70754304856909a516769178a2b0c1e0fbc3c088e7117e21b447287cb0d7e17cc2ce8a3f0a6a267c4b49243144202f414183111482156c1a6869f1e0e295c3708423214e1d3c81587750e5a28e2520c60f029a02941a6844b0e8e29022cec60f07de1e0447388bf11ca1f2c35f8a2d133e2884188859d0ab60d3434f8f0714ae1b8421190a70e9e1de22cec1d50be61afc30584c51272159c1f7878111ce21b44b480bd0a6a102c30788df10e21fb40a480e50a4e077c23781830b3a16d45184f078a8e1a7c383496b92d649c2524c0e10289257e5b88a2b144e48fc3c18fed1466257c2f986dd1916239c45f8a21143e0c1452b834d0ab60c5478385351459257e9228a4924de239c45f895ea48b267c516523fa45e28ca4b5c96b21bd48e61ff885aa45f493451a52198a6a182c90c4eb58bea164a0c7ceb508fd00760c7801ca45b0c4481c4c6f8c921eba11fc315047d1496237852485d30a0c11b82e918de0a5a914c4010da2197c3cc445586221114003831105060f7c2228455245d401e200900693eb421c89d89f4a00f1b4425d4eb59be6401a20cc28308323ad2803c68f229a0bc252dc9ab0182287a1b4d15b07c20da24afcdc914b5244e1fe895e91a31d6446841ef83de244a52fc83f102e44b2506c3d7085d27c652f89f089c30ebc27048a588020ca4506467f830619fa167c3ad090907be0f781f1114a0b3a269c4d3106d0b3e01081e5137648241674dd1862a2fca452c1e5129226ea167c1e50bd6229453f86010a964814167423d8652106c11e4a0d940608f61d785bb0c6e1d8c11e909c92bb0a5c222832f01091a36346895c94170f841eb836492bf084c49448a583ca29ea2c6c53f15c900860108912869f17f4960890e82230444385413b905604ea124c0a5029900860108dd1143900862c68613004207c41fd87b323d616f2010c1f10106) (ReplayFast.packedGroup 6 0x152c4474b2d965a07c24dcca3713712cc62f68a3494bf0fdc6544a3194f60794518492d8e1240b43b9473584fa297c39a892d16612e362a7834c925b105c1dd84ef03d23114742892c8113052c0a4808901a52de65428a5b15791cd613e8a5f12921cd23e4c7c922691cd6742873516d125362a7869f14d229e4360894c96d3189c5344b5d920e155c051801502962d6e00781ce966309f4596c9490105189e53f862714ed236e13d82fd11b644d2591d0611f652c4607980e714312bbe2f68a7e94cf17a453c496b8a962cc2499ca69226a29fa13eca5f19c624cc0f58a7b126609f44b54a53933e29da4b5c1eb14fe29dc1f782ff03d6267c375862719f60ab44b58a6884fb24cc0f583ff03e22dbc53c81f105fe07ac53b86030a7e1bac85c88a7120a1f3c53783a321be09f4534493395a624cc5388ad70bda18140f88acf0a7e185c44d83bd01421fb4529888a926729c430281f116de430456780f30a7e185c44d890510e224cc6bf8ca719f5299606a82bc878f03441e3496b8d6e25aa531c2ff05fa2c1a52fc9f7152d00560518014948302845ca49f7948227da52dc5ed226a153c9024a4192922902525c3db1889290653581e9137d27de53581eb1531275e0af8484936f0c1454049a98a7e2c424bfc63b186d25e63958ab292d703548b74959945a287c3138a3492672b3c5438abb05fa1bac29f8603081a36bc437881c925f0ee41b2492d93a626f431389ca90df21e44378fef0c2d24864e99135137914e630185390c2d22961d188a48b1b152c2c649118b86207a47ec53f15dd23de04b814c8a6714cc30b48c3850a35e2452c7591241228e391897e911f4814645488b8822488a444d00f17f631ea2e7c5cf05dd208e2fd8cb48e7b23bc19780d286730c7c19c4593a2ca18bc824433986722b5221dc3f30efa2da219dc45b0676430a19ccab700ba0ce4580433d81e636ba19dc4c90a162ffc21d433985f20c6c18a8338852b09ec360877d05290ce64d4877d07d6326431a833d0d822a9413d829586760ce414a8592867b26a41f5842510821b0439e833c86771df493f833b1045220e2f88a40909b256486f482397ee0a8240dc33d10811fd61ea90d48f8b002c00381aa8f7f100c1f347a5a09635123cec04908d11d2e8b8899d0e95026600488f6811b0264046802285930c6c36e40ed800e05da02ec0ed059229f4883805c8f33064c2ff479185fe0b6a3afc48b0699017602e875f01da053c3d98ad480bb03b4164805c8ebf1e643af80ed0802035436a922d14fa03b436a80d513ae2bcc55280f30dd61e423ccc0ed0ebe035436a8a7d15e6003455286eb01e61e441d387988f230bfc53e840b01da1e4416a83eb0f3345bc55b479181da100441f881705ba09e4909475f883e01723abc0fb25710cbe197816b24610a461f8882505221f7239ec27b154903be06980ee8e771c8c1c54735877213ba367c5571b7903b690480ec8d97222446145ff81424032076c0ed15a9164e17e917a887b0c7c63242078ad610f43088911219e1d7439a820682d305a444786c90d9e1cd432588fc81db03b45494577883e18d2076c59301d90f3e051855702890e5629d9190848717fc1d882430aee4052121c3ff083a1cf412143558aae116c92940ed81da29f2101c41b102e21dc16d82271c862cb484e41698f8e223c451873b0dde23f2077c50b0a1a118c265802281db102c20f805d171a05a430883cf0c6e2bcc55b860b074e298441f88410fda209407681df030603bc56382030e461cc457c856b22963efc3ae8461219d080e19291170696057c0b1c0a1039503be1aa911681db102c31b8ab714c22104412883f10560e9c57982c512a6107c88b861103b603bc0768395158e0c9444c83790e9e1d5c85386ed0dde058c57c856b0406081e5f790be82c70c943988c750696081c0b187bf100e08c21cac0e5072a445a1e7c41f222e102c1828aa50ebe1b2c55b8905158e0f3c57946cb8ebe09ec20583050d962b1c2058b5f14ce20fa365c3050e5e1b8452f8a508c6f18dc36486cf219e21ac39b88828c6f17fc80a87c721ba1cf43778910887b1cec7fe439583360e1a1bec3b7072905a6205841f00ba0c1488b8afd0c1205a4563819113ae1d6480d883f108220ac43b8813201e0df48128ab7079a0c8c57c8c1302e624bc86241fd81e61bac624927d225905a620f91170bfe106c0b48791156e0ffc19483b103fa03ec07e8a4f23262f84121c737087a192c84e8e7d048618da0fec3ff046a07f418a86ca8f232bf4304841f222e102c530883f0fda1e440ef818306ab0edc1aa4791874e107c88b830501ca0c541db8bf31de105a657e8609083e445c2058305154a1e6455b83ff076202843c88af30dd644b440e87f503be060c0b481c88f332a942058305171a294441f88170f2227dc8964791954a1d7e0798af286ab0d541ea80a1046a0c54950827504da198c21e472987ae08fa21ec5ff087a39f432446cb887a0bc234ac0bd018515de36581fc82d3106c2ff817302d20ec45de8e7b0d2a1d7c21e86cb0aee1e5c3d2879d09923f8a365c6c90d9e192235dc6cf21b91a4634f853b0e1d16762a3916a8b27107c88a458f87da25aa292c62b050a293a289c0a3039d138e1ed845787c20cb4179441987de0e7419e92ac80bb017457543cf84f6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4304440433d88220bf422e91e706791cfe111863715a21814309863521821cfc67d86c30a9642e444e886910611cfe31b822315a207f431390c1159e485422e889f0f961cfc35d86110e6a1cc420e869f1c0a1dcc1cd83a10e9e2aec6e887aa8e7f117444f87cb1142219444e887d113621dc4158995201e057c55d873f069a028c1e788ef03951cfe238869f210238142508183073601e40e747358e6e0d3231bc22314e1090e1e7834c8447090c67d81eb14ce184c31a822314d618dc39f422383d61cfc309863503d6227453b88690d86088a121c1eb14ce184c31a81fd0e6a29ac45184090486189a451ca7708bb180c22e473583d629e453381fd0c4e1cc41d38735196120c6061898b159d1cfe53b85338c0614ca31bc1eb0c6d1cee3018a768bbb1a542ee47378aae32c239ac557069a29dc34f8bb70a71189e3138aaa8d9705fc0eb91288d7729ec0f58ad28c4f07ac53645a58bf6179426588228b070aa4560450787c618044e08d8513a50e2e349919486eb0e843ac8bce86d73cf414c8ee686cb18046c28ac885f7284441842f38d8625a216dc58d0c2d0aa61d088d0848f42ec30b4243a1762982101c2ff136d07f60fe82030486091c59881e515dd091e3098943222d090e2f48a6703ca28ba101c1fd0bd217b410183e303d2338c53f894314f1080e0fe85eb040633c471f824319f5080e0fe86150bda16fc2e18337040627dc39a824705520b6c4a1841715de31ec7f5841104f60be490b8af485b707f430a85c10b7e184c31a90c914e2304c6178b150d6e2aec1a682fd0d3e06443ac870f0d961692154cdcb06d64302123c1fd0c2a17a42f68613083e07ac31a8a7f14f20bec1f68c13185e2c5435b8a6f069a1a7c4d18b5e84870eec5258374840707f4939820321820bcc864420383fa17a42f681eb0d7507f659681fd04860cdc15487350c0227dc5318203069a153c30b88a1117e1a7c38686eb14ed080e12181fd0c2618d415489f70c4e0cdc154873503fa090c12382db076218a453c85690c2618d44fb8a6306ca33ec2ab860104f60ffc53b86eb0a7e185c44d889d1142080c43e88bf07920f2c38588390d6e130c1c588a30a0d0d961d883290c0209ec2a586c3244229c453f861707fe30bc44e8a79102615a46118583040a275a16dc1fd048629bc19b82a90e6a18044fb86130c6a298c16d834d0a9e296c30b8a7f1142227c1ff88bf0f9619fc67d869f0eb21dcc1b2870e8cff185c31bc8a1117e372453b42db848e07f41218337055227dc5318a6f0e6a1804309863504f61d6431b8cfb0aae0ef43148a790ad229dc20686010dd614fc30b889b102e21dc16d85a5044e0dc40c189df1e861e6c79f46378a9629c430b83ed192a229a314c173120d0aa6123823f0552184c1218635048e07f41a6854f14de1a7c3148a7b0c021d6452d861714fe226c44f88770f961de41cd80a105e6073c33f8a788c530d34314863714ee29fc3018a5a8c5333ec361862916de484453f462999f60d342a7861314f2112c2ae89888553184c1218635048e07f420e86130c5233ec2ab8a770a7e3ebc15487b88c5318a453d860124421cfc35dca7f05e629e2314ca770c0610e439f8a7f16de29e21b2c6b70e750aa635d83ff0aae317c05183bd062a09d4314808d149e075c19583650e6e0aa239fc54b2172229c3e78a7114de0c1420383ed135d02760b7809d03a1091e6718243965a25240fe8a6904860cdc89a88e910f2462c39a86010c2e154c4dd4243877607f42778a7e83fb090c0fe86130c6a07ac56b913511d221e43028bc884872cb420b8c4503fa090c0f489d3137a27343028e5914b60d32121c579082e3fac1dd83f703fa07a44e989210e56237c472887710fe090c4e18329120a0f0c813815f090a3324123839084870cdc5ed918b0e6907f6309836b0c6a445c0f5873f04862b446178abb081e327c4fb82fd03f9327e1b581eb0c26445c1218ad105e6338a121c24313ee184c1b5863503d62206302888111362f2690a861691030bf42088817067a2b3a0fec1fd159d090e309836b0c6a1cfc0f591170c0a2f2467d8243157648545ed888121712f266718613222e07ac302854b2172226c11f887717b62aea39fc36b03d6338c30991170c0a0cdc13e8ad316de18dc5688cfb0d86152c85c83bd113a21a45678969098a02f42ce80c3069a03f407d8a4f1fcd0dae27783bb16590cb689a8ad6847f0c541de8329046a259c5e48c9f004603ec144823e85e70c541de81730e7e304c1ba836b16c6282c1ed832d0656086c32582f30eae4872654d13515912d9e2038b24916f22dc5b34c8b814e073a63dc5ed152931d63958ad098e737546738b0888af10744f983fd0622035422b905f0109115e1fe82830622035462f8b95057e44fc22b8022980715bc6014c5f851203ec26580cd017502362ab808d0296053407e80d288af03f422b49358c0224d262ec6ef0ec223ca35dc62f0c621aea280c5010581269e35f896880ef022c11b8076916b124c7c84117822e269c45a4c4d9caa167c7c14c378c2612242a79124983f1a8435180d68a83152c2a046f38de6307c37b86fb1f81307e7e587011f85232e10c8c1f11952fde0a584fd02852f867ba859f1c9d09d611c86a104e92ef61fb9054972b0c4414183fd196d05d62b58174911f) (ReplayFast.packedGroup 6 0x26ec4e9860514b510e61a6801d03921ecc61b443194fe07a44e943c98792334414e8d8087933a7473f8f12872729b40f489c086cb2d6c0e8421d81462d6c48341c986ca0fd400e841703920c7c1df80a1085a0f541c9821d0e5a4a64472882724c20f243028b7924422d7455f43c9882e10b41ea839314dd087600e83bf063e0d940fe83c90c0a08749108b5d155d0f261b285ed03fa44d4474887908ba2c6a1c3c69f0a9e1dcc711870686cb072400e8365003a088c0fe8ab914fe18146e5831f077e02841e48617070e14bc7f385130296003c0a643c987e2227441283c924c20f2e3988afa87933fcc65443878c0a2e3430b4365876a0e4c1ea843c82d32bfc57d816915910cb63be872b09a5072615481c909a21b742f581fd065a0d940ea86050d860e1c2a592210c2e2bfc44e85690dbe1cc466f87df098a2bd21c3d22115f50d961b2860114f50d969108a7e865b0cb4302922115710cb658f860124422c82154d0510039072600e822303fa0cb415486051b96072457d88fd1b09072600e822303fa0cb4154860503922bfc100853f15e1072600e822303fa0cb4154816906ca10f41da831f10f649dc05086051b960e1c6c28b490a5e057c0a681c9017a23bc46d8a9c870f10f41da831f10f649dc6e58aa7067a2bd21b2cdcb15920d9429f8582855329ec53c8a7514fe18045a482a914b6057c5378a73076a0c7c050801511de0722196cdcb15722acc1fa91ef11d221e422e8ab08447328400e421d94b62ab20ffc153035505a639883a1111103ee0cd900c819b101c83e40bfa44a030a040c52f21710076671808103fe2b345438acf003a10e456b401d819a02040ff8acd14e22a1c5679219153203f407d86c30bd607f455580e50c26028418a801d069a157429c814d113a02f4218401d94e2486454c83150142007431f890703960e6c1db8abb064a1fc435d845f1c4100762449219153210742a586c30bd618141f8893115a21cc4399889b113a227c3f68871104a21a43e590d32022490c4b486e108a202fc00e8abb046a4b0c1db816905dd007620783250742077c1a5801d0eed081e53886050c2d07fe0408a71150e088c04080cd01ca03ec07e81ff0b8643048648acf242a29c4103808d0d760d5455d8713069907fe0408a710c0a485422380cd01f60204538821d081e2aec046c0a1062a0edc4b38235011a470c37781fe843b020406680fd01f60cb455d80a1062a0edc4b38235011a008c136821d23861b6c0ff432d81022a1c7f9832d104a033490a8a710c0a07f455583f101ca0c9405083a10fe21aec1038ad10e6242e41a5889b02be1fb40ef818303950cbe0c9832e83ff1d8c4b7408199c607ac0408a7514d20c141c381fd14da033407283c914d6102413d81ff14ed0f2607280fb01fa29dc24f8a6107920f2c2038a6f0942226c29944a1898a180c438883921a64044370872f0d7615a42388a79069a18fc1db8906893f211c43c85328103020467143319592481c561408183d61cec0404247848e2942040c6130c6a07ac182891909a203340728a770a7e0cc42e185c10bd2299c577808101fa081c35d8355069a11c434f852710ea21c443188851176128424f85a10d2200b482e84590eaa1d4435c8f0886ab028c1aa433183d629dc29f8331240a24ca198c4e503d629dc29f8331040e29ac1e786bd06990cc60fe862703d60e9c309863514f242e4398889f114e1f2c3e78a6121be101c535833114dd13960f58a770d7614fc3098635060a07ac0fe8627019a0e9c22e88a1113e229c43288bf0f961f3c80d90df080e29ac53780fb01fa0cc4391873114f218fc39e885d069a1a44238869f0d6e127c2248c1086631dec34c80a1110d03360668ce285170c941d087f082d30a2c1988c1e819b033427286130c6a05a467d82230c0a152c2f58617113a21a436185dd159d05a606684e50c2618d40b48223953209ec20882fd0c0a485456786eb067a03cc4884169819a13940fe86270c2618d430282230e6e0d3452d8ad7040e1aec0b48509a01e2fec1ba416982d22aea272c0cd14e105a60b483150c6d0f3e05185570a110e760ec85a4870f17ac53a40f18a7e2a32066c22303fa184c31a862703d6033467d85eb0a9603c4535867f081207ac2e585cd0c021aec5bf8a6f064a0e7442640f199f607ac309863514ee152c36185eb08ba131444e88690d2a1392066c223019a170c2df8615070e0206309863503d629ac13d840909a20c140fe86270af2042c53b86eb103e03c41e7834d0146116c2ab8d4501023d7a1e7c1eb14ee29ac1f68a5112ea24aa1c3c1eb019a2bbc1118a77070e081c35d438783fa033430a8737069a11c42e085bf04461344309863503d60c1448c86270af20e9c34f838710c222ec46684a1093e1c343bd8779005a417437386e30e221cfa1c3c737069a11c443b8cc70b461d640c1838714dd03361118679069a028c22d8557079e052c26084b9019a099c48381cf00e618fa33cc1eb0cf229ac35ec1eb14ee117445088bf125519e60fe86270c2618d4111873503d615e433c86bb14ee180c52d820714fd19e62a784d1060a07ac48c86010c2e228444f8865117e1f2c53b8471074e1a7c3488bcf0e1a127c25086bd0d7219e43a8802d0e7f41ec4494637876e2fca111c63704461cfc54c86130c6a)) (q (ReplayFast.packedGroup 6 0x180c2a585eb0c2e07ac021800d05060cdc20e84010e3e367453b86030622184467d8613113621c40a480e501fa46fc86984450dc211bc64290a702b216d20a4c3110c22489c0a4879b01a2032c71085b6840f07ac53d804314da088413e4201803633ec300854b03d617ac0218a77098a080431383eb048e36141d38a6b0c2e29fc1888283083a003444d889f114e29bc438882b0f961f3c20383250eb203343bc837b0df6089c627852a840318042a581eb0bd6010c30b82a9114229fc45f81bd14d648dc34c831b01420ef438b41bd8622107407c89f3037a489435b86d109c6001480c4149828640a40a440898a9e080200dc01b09a202241558acf165229c490a8a990dd603cc10385ed10de23a4425420780860aac90a8a71159e006c26880890bda2aac13e82431136081a121ca9901e61bac43882431596155c0518c688557006c26880890bda07ac535840905fe216415542ad873a208a155c4d1008602241f781eb14ee006c53586eb05fe0ab435b80d522de29b200dc4d10086022406a831108ae0054313834d0556006c56742ab869a07ac00d8a76855317cc44740ef8bf603ba148c5ef0b3909d620487908487181c1ca42238be22ee210ec5f1247907f62f58532819b0fac066407781fa01da0f7c3bd148107a61f58a508393150417a40f981a22e52078d14705e9033e06788c281a706b40f740b58f622552044c61301a618f4044804301aa1b542009035245a1c8c078860503d62a64567921508221bac079886f103a235c050831b002a050c49f834d04f202d434f82df004a41342ff8aba81e3010c31386d501aa10049168a7114d629dc1f586030a7e1bac5288845108e22fc437892b01ca090a069c04319f6329c044cad703d629fa021c01d0446022402181fd15062a2c5468a9518c223a443c845c808717ac545401d803a03c404480d3152a29a40fe8a830872010c544801b1519034e044801d01e207f45418a690bf610e40218a8907f624943d98a91238e142454240c38ada1d12021c04301f1022606981c9018602240f4801d01e207f44e080a7077e1cb489a88e5104e0fd43c189cb0a7e141c1e1926116fe270a0e4c089226a23a443c801d01e2034c3c180f90bda030c30282da81f3155c19d831f077e0874367408981f210c406980a3003a03c40fe80f91572105c06181d515ea022436e8e3f15da1b0c90c8aa7062e072457f8b7f1592103c1d08325077e3f9c81e81cf18fe3bac0af817102d60f5c0c18291244a20b462041c9a4322a9c18b86c30a663f4444d889d10563fcc1df903d201e49dc6544089803a03c457a853f0146155c22d83cf24a612e42608013236e01cc0e7808908563eba07cc01d0f66414407c86130b1a15847d740f9803a03c482885fd0f6628a406186c911e207a400e80d301860f8c4e5833d137e0efc053831304e9010e1fd831f077e40f4021843d0725034e1a680f90f06034c06181e9088d04be4b28e9881f3007406983bf09de10c2069c34d003a0c7c1df80a10552030c30280f103fa072415582772082296c18f80a1077e09dc136868b0d4a197433080d30ad62dfc7df8ac915da0e843618f4881a721ec18f80a1077e09dc136868b0d4a1974330854f082e10b4309842115fe1424564832f24ee18ac55382fd025e157457a80d308e203e2155c1fd003a03c420b83bf085a0f5402582ab238a39e2155c4170cc6093482182ab044a0e44479800b000e05c461541c994b62ae2061c01d03920fc406182f3077e029c2778431226a2394413835516d229aa1aac3bf09de10c4396903d062610d493b926114dd0bce00e834d077e13bc21886c1226a1cb417988e511ce0f0c3e588bf070d0bce3008a5a847302447ff80228187030c00e831f077e03c443d87b315de02840e4823905e6081413b826d0d321a2c228834d039e01c483c8b7f126a0d544b58d8488a3153c3e482fd14d50bce89a88e7102a239441383f113f21cb493a8b0d16fe2c4c30089a91b0908e600e887b0f6629fa061c01d10f6105c18f83bf085a49dc27f80f10f6602840e480c304ee09b434c823908a20d342a782f30d8244d447388bf0e0e1b843ab915285e70bcc592445181423f9c0e7817102d618fc91281ab257232c4308879b21160b0a179c3a10d4a19747418ee905323d22061c01d082e0c7c1df842d09fe03c443d81c903fa030c36082f31fce05c40b5863f21ee489459d92b906eb1e6c1a3c9ed1f9d0bce00e887b082e0c7c1df842d24ee13fc07880a103a2073c0b8816b0c7e48940d592b90f3615ac30890be8187081443d8417063e0efc216927709fe1ecc57783f1164a0e8419283751fce2cdc0af817102d618fc1a3922518be20a40618b3310da02f4179437587422bbc1a6869f06ea2cf462e90731e8d0dd62a7860124b20dd21c9c0a104ee09b4345907900e2073a021c0a1063e0fec4c682250012001c0218cea839307f453640f183922a3c0e4845104460e4c30281c9152a03c4100445183fa2a0a21cc1e913790e4e53481c9872629e40f481c9139a0e4e21c81e9044607240fe83930bd210c490388e910f211744e54439844610e40e4801d03fa26ec1c984310aa611441df890888bf1b0459944518b8e080221cc34d08a210e42f481e914fe0c1c4a64451887207244e381fd1382274c00d89ca888f) (q (ReplayFast.packedGroup 6 0x1df43a3814d18d22bdc05e8ae91736087435f85351d5615ec49e4197874e216448585f315ee0c44574408d801a0e740468b01011a063c1ce8a9514fe183c30483d10af21d1c1f885590a122bd45768ac9032e0cba1e8c6df15f605a40f588d90f9e07a4197c2a3154d07ae39883a722621dec3a78699076e35ca046c18f073a07ac3dc800d06722a4c53e83d1011a2be416888a505fe0cbc56343d1801a1cb41e88ae10c12155c2ba8aeb15e6212c0cb88df154a20ac80782a3158d0f4600683a70a122d2c56388d90f9e07a4197c2a315490236006808d15c2028c006840b074e052c0a680e501a2035494d8575158e216419782ff244a2a92046c00d0e5a0e9c1f5850916962b1c46788d91fe61f3c630884b0f0e07a457585e70d6e023455241eb831e0e740f54331951e229454241eb8efa108436f842d03aa0cc429785590ab60f44545834d151e2a342f981ea885b26045348a7911d622943e78a6f03d20a8c53543318c1e1cb41d3842d069a1a7c198877b151e23d4467442d88161cb41d380a30c3e179c425885911ca0be43e5814d0ef61a64380870509821ad47dc43318e5a0e9c1f5869f0a121dec46788d91fe61f3c9038c6110960cc43c381e915ce179c35b8aa1011b03548d0808c88431cb41d383eb122a15642ad83cf069a0f4434f842d15150f3e1e78a7301e303c447243d18e5a0e9c1f5840b084210c41a6869f0a121dec4678ff305460f42218ca9b153a1a7c216d1db1ced108617f81e908ee211435f88bf15ca24ac56c41eb8d7e07aa0c7c39d15722ad40068ab7073a2a0c307818f14d90c462ac8746831f0fbc3be818f0dbe2acc39585f123de088c47288e9098621fc18885591562131455743118ad216042248311155e134c7d543118bee26820c7c60903aa17d43a385590ab62ac45578aad0be61afc4cf84c508e224e454b85670622063c0028edd1f250fc60068afb15c62c042fa83e38ab6446a1e8cac9246a2afa1e7ca7f246a29d20cbc1e9136a065a1cec00d249a01720f2cb7d03ca28021ccc79b026221aa1cac395163a1cac59043958e5a47ea1c9c41d0e5e1d941cc438792e62c121aac3551ae50dee69481151bb10d5639188b108e63f1a19ec79f0eca261a191c4f722910c763d2831d1f4a12647b6431d893a3a2a17dc9f1064242a20acc61102b104ce099811b1be10bce73281db1c01079617d81e50e560bca17dc7310e5a079c59c42f383ce2c72168c00d17450aae00688e0851700343e6427d9fea295a123c0e90515088e30481d50efa220a0f8cc4918a20de20f2c1e7164107267fb822281e31f2c5a540e78d821afc5a940d3801a2e3a044c8c907fa084c1c086cd17a1020e3b487ae810326ec0448a6a8087278c0738b1680432dcc155401d88162d9a006c021003a0034671402183e2007600e8043001a008404184570102020c00e8043062e008406a828307f20afc35b9031001a034c12385ed07e61e2c82b80f081a70074021802101060354069831720be0fe420b828307ce0c8c15c8205057e1adc818800d166228d451283a107e61cb43c640d3882e034a041c043003a0c5c90f8043001a0b44123913511d221e404180f18bda1174078408380860034123913511d221e42f6845d1459010e00e8613008642ac1df85bc8087010c04140d38702034a0a7c313076649dc63240eb846a1b6a069c283061e0fe43d0905f208d02060f280d2803b020400e81ad243e0c7c041401d8102487c18f80810f66184c00e80eb0392158408289b91be903ae0218c79010102260758a76803b02043d98613029e00742de4081810206b4596808903cb07945364089811217b404081e5253223a443c88a281e3079453b408981e202061798a2105f60bcc598827d01a6020c010831d01aa417c94c88df11d221c443c833d146218441aa8a1d253223a443c80830c0a28bc044808106750d56041802117d2130c4518605145a03cc29f8c52867b020c3008d850a5e153c19dc97b02990bee12382f3a0ca09f6021827c85bf2e04073c0eb01ce2cda16dc27b18ed0aae58889fa855301940d1427d92b22882123c0f11469090e3e283d08443289c555816715a1081e3e2903a840336c424081fd80de050a0f5c4c512be219c89740f183ca29fa069cb2d1445008610381fd0042003406981eb01e21814515854b0402462c51141fd801a034c5968a2303d6008400680d30c0a288451a8a2b18c2237c4388197145907ae10387b3004200340699203243e28ac510831d05a24864516402180420c7c1034021801a008406981eb147a290c2f586010a96081c90f81fc840f00340f842019b0a28d20fecd85148d07ae5968a3882b31e6c2db41498f3642fa00dc72316c500360069065008500360ac800d153229c400d8cfb0c0a152c2f581fc801b07ac0ac8a710c0a006c67d854b0bd600346c28ad6801b010c006828303d60cdc20e840102b2006c67d85eb14e2152c55d820115a61c7c6ce8611081e2b3c30286130c2e226c3f688710292039486981df08de39a2100c60505f6403a0f5c15914e2181400d8cfb0a9617ac0f58a9903fb185c44d8871032e2b3a0f5c159155608f40214159803633ec0f58201040e056453581e9108e21e40fe8a7682b3006c67d81eb14ee180c0ac82a914fd05660f5801b19f6080453d820714ee) (ReplayFast.packedGroup 6 0x188c54586dd0d7e3f42046c541150e152450f84471522153c4de808d0c1e478c3118a8f151615a42f783ff152a1b740c683310d7e239447388e9076211047aa887f117e1b84211832d0e150ffe223860f0c462a2c2fc83ff24661e5c3ca8a8d0ab61adc39185091511153e2a0854b83ce2a1a2a0c549143e111c2a08a8b0c1e06dc94e86dd152a2a0c35f84470e5a3f848f186de8a8315042234549888e078c54384e7036e1ed43708a950a922a2434f854b137a15442a788cd119e23544388ff3117e2ec41808a81177a2a34541860b01d23fbc425454f888e06dc54a91750e9e1ed43b9872d17122a0a2a5ca89088e06dc54a84e70dc21ed43078623151617cc35f8f07117a3fcc5c4884b150515260f18a87088e1ed488e81e1137915162f883d08a7f0c4c10e83130a7e06dc553453f86260c6429f8a808a8317dc946453f8f6a0c7c18c8313020a1b043c184e70b26381c4df8a6b01d22a7a29ec4830a7318bc5f6453395161b04576445f9616117c5844531918e45d2295d1db0a090f9e70a81b91a4d0a36465828d0045086e10d891c843f0ff41f38927043e0344295435d86ba3c1437e87051fb914ae1ea8bb48a4f3e947c8875f1ed914961f7924a8283050449144b3896600fc23545138836192c93c4509898a17bc22585310a8903be2ac80ee869f15ac2fc860d141e243c1a785e50d5a240c43586d908861a3c161400d801a318a19cc00d06710176006805c85eb003417a4507801a260a272c00d1709138e0068c9889a700344b644c3801a2dda260c00d160112860068afc893f003453e4485801a2caa239c00d172507de00681f688bb0034519445b801a2d62223c00d152510e60068ad4886300344a943e9801a2baa1e8c00d15f10dfe00689d0867700345d04241801a2bca0cfcddd03b639320bbccd5200902fe05e84490b2205c40b580be824b10c415e40eb833e1c84186812518720cbc15e826101d504960cf8721061a10b41fc82832056195c11a812504820dfc1a6833b07a20af413891a90cca12c404f910521b605dc2ca8a0106b238d21e8c1250cae1c840cf830d085a0fe4141902b20be09041bf834d042e085419d8561046a436c0bb843907a243cc88584a3088e15ac837884f1ff10f4600691050676158417a86af046a111c30684bd1c1216a42f285f50c361b7c1c9ca0107250cee2ad91168483195c390830d046a12248cc855f027209c48478e78824b067c390830d085a0fe432b82350482085c10a812509120f448cc908f07d22efa092c33b06fe04945a682350872111c89c88dc888f1bb432490db19561fd221cc23507d3097c36d437fa586029c1a64241801a067c390830d085a0fe4141902b0cae08d415e827104de46a433283b70cce0bd412080a5087a0d341bf83d18a8e14ec572437f87a2078c1bf8a6c87a32aac1bfc72d07a1090611a826f076e09c41bf81250c1e049488290db0c8e09040bb84890e8e28041ac8e111aea385c71388511c590e4e1ac8e3686670ccc4e3844713910cce1588ad90a7a2b92158c5490a6e2b6a120c6470151067e0068657015e1c84357830d046a10e41fc83fd05621144138826d21ae0edc17a824101fa04dc0688297033e1a8c07e83d90dda192c32487f50666067436f92530b12183c88b419f87aa1a9433083e9033e0e4a1f4d19907d21e6c3fa9053069a34140dc918e87d3189488b42418cae1c8421c83f907fa0ac4186823508a209c41368241076e0e6c34c800d05ea0fa40f689d287d31b841f4845d0e5a116c00682f50d7e07b44e4445d938231c4557445b87d2476c3c342418d321b8456b8acd138a2aac2f986bf0a9a09044254451815e04d462b44478a9214c44e5443d95ae078c53f4439861a1c8432b8235050610e407e895c887302bc8cf8c6d2206315c42b8215086346a432e8270885b0a0c640903888430c6c47b43f18ec22d821f5c60d18110f4634f8fb4879f05340a2831500490cbe32e91a8862310748da42a384260ff48158525090909f61e98dbe843b003455241f1801a2b1a0f5c1910fda20ac0f841a9a39212046d881979972072a04ac00d012a2bf404a808d249a2ad457f902114f50256046809501e205a6006805d1602408453e40f1801a2ada04ac08d012a0e9c307827d032e156460492330dbe05a45398981072a03c20b4c40b183229840b48afb10861f2c0f54197811a025413e828f0352065c53a41a9811a025413e83a7060a102c530883f108a210c41588bf0f96403c10e92330f62156c151873122622d2c3a781a915790a8e5738ce115b9087604680950816298442187cb183209f436f821d03d605a213ec3a70c1e0fb42bc8747249a15642ad821d081629fc39683ce843b0c1460c8a6115da0fc442286c3117e295a0cbc6c3249a1b7436f83951f9902563078305012a2acc0cb8559181248cc5568ab90d3e1b0439587c3114a23944738aa90f9622fc20d892c832f02541478aaf0d862acc9268ab90dba1b7c8ec40958c1e0a3c3a3924d0ab2156c55c8aaf012a2ab413e926e831f01bc52a408d801a023457e839d031e023457f872d074e0fac5488a7b0c1e0754205819705f20bfc55182a315e22b14305821d0a5e15642ad8ae915be17cc73b86bf098a1a7c91d88e511ce24e40af87cb10da159c70284df15ee112451d421d8142)))) (q (q (ReplayFast.packedGroup 6 0x902314c31504390ce61e8805d06721302069c5c701a50ce617c831b062a0c7c19c821d0c6a445c1de8629093e090437580f30a761f4236ac3f501191b4e31e8fa487631c8c398872b13fa0ec456b46d187f2471a346c68d0f591b3e5688a7903ce2732366c6cd03ce31d456b46cd939a1cac4e946c99f2e3eac3af8f728d7b17d487446bb8d8622da35cc63d1f8917560738ad6893718342a5899908e5115e2ea845689132f847ac4475891211d2000c48900010d3624d834c80f701ec1a6444f889e0d32226c44d069914ee29d834c8aa315441a6449989320d3224bc4970699125624a834c8927124c1a6449189220d32247c48f0699127624e834c87ff15641ff42a3877a0a8a2fec3b90bf90d861fb83608d6717cc4d342cf859e302a101d14904050d3e3d8834e812b107c04a442181a210822e3c2fd1065016602c85c68d5f0c6c532469f8b561c6a259c66109650ec61d8860287e318441f845cba472180a2e4c5cb20290a561fa82948833101c20c45839b6241b418e40ed8cc21e72021c01301d9008601080428a5b160c26045298a5a17242944695a4fa222a0bcc0990c6e05e2348d14b0ad645ca33fc56b21fe452c0ca82ac8cf3079c8098a748a1b17dc15e90f50a1919d636192968b9b1acc2f2435d86ba3c1433a85cc8b5f442c89b41478b5216bc0a346759e0a1be437f8f228caf003c6854119984a04645ec8d6e85cb441417289c48c97025c045921a8c93074468582f482af055c0ad85ed839617b2279c4f3099e02dc0a146479cbe06cc6ab463d8d3e0d3231bc0190026042218ec31d0ce918ae7238e550dfa397a2a3c5470699136e26d8a068c07017430145cb8b9617e430146278bbe15cc8fb80228c2f025c0458139027e217a238c4710699003636f817b09ca003471a41a7834e1e1208cc119022633ca30accc51361184e26c8d8d09ae363a304ce790699180e1bf8603194642ba302cca306fd180e61491188897112c1a6459d8d8216722cbc7e70b2d180621382f48bfb0c6410990828bf715ac76e45db9fb23f243b58fda8b9f1b0c2a68c16897f31cc4dd44578bb61882006c45d001a03c2213c5f70ab24612044c28307fa02221f3c1f501750dee3c489d285cb078c4dd424f88d2439c233411788ae0e0c08b82e504aa093a172c61100e22c8c0ad81a0849f0b941c18071049e10741dc811704ae450483a81a1003227cc1bd814b097e0364919911b0e3217dc17a86dd13d20f9c7e087051f4d0dee1c184570c22095c0fa90a70b621052172c11708ae18441bd824f221a0e0c20b88c100e241dc0d081d70b9e07d417284270f59173e0a585bc86f7045c1c183c0822f115c3088257070601c40e285cf083a093c1df83bd082a16c48a687ab214e07d40a584bf227248cc60481170bf504ce099837a8bf7272450089d313961afc29a8b34897f052c88c4415882a12fc1a645cfa0f2418460684150699115e8ce825704aa12fc22b834c8ad31074932445784ae095420a4447877e0cb614786c1060e311a0a7c14f04390b3e0858e71088d087e1fb82ce837b156c19640f987fa0c6c07c841d08ae0a0c0de89f3244a0bb41428237043d11162f989a723ba39da10fc445043d159620e864b0b9d0f861f08bf089ff053c219c2ab06fd10566bd85650ad234fa0aec7b502b90c5e13b918304d9057618b8435077e447418b841508660f5c21a862502ba095409c82ec82bb0c5c20a843307ae13fc2f4815d0bdf2f2c1a645e9a10a421a0aed11d082a0c5c21985dd09fe17a41ea85ef0bf6317c2fb85590c46008c93385d902b917ee2f785dd08d2119c319862f24f61da48ba45ef8bba0c5c2f48097228201140a685590bdb382417a45e9882a0c5c8af860f0bd117ae0d98d0c8bd3478c0bd432d8b02028c196814a8bbb0ecc18b8c6524ee10d22e6cf1d0dea3c7a2e5c5f900b916962d28c928b8f19f48cd45c18cb6083a2d2c91f00923fe22d1cd991f2613747ac436187720d821c9c6df02f60e4a2d0c6df02f60d645008e1e8253368c0948faa81830304046459d881209ec40d90de86d30ff415e8369057116463808fc88b1b0c6c81f45839cee0fa22c0c0a30ab605322b4c4911aa5159624e88b48ac3154c3758a6b03c62a622abc5530a6a130e2618a748aa729dc0f18ace8a9f3d2c0da8e5e8a97174c6e145499d923b842cf8e448a83106c637450987a6296226fc5f9245113667978f3d09b23642261c1e31599122e2ea8e9488e71b4c89b43ff8bee30b49204285850a032c05d84cd23a50a1e30783dd05060a1c5c891b4876317e48a243658a7246f217fc47305fe130a198c2ff04390a4602b807c840733bc85041d589ce45f48ba40bfa37e41fc73b408d94d2111c04680bf137a1ed42a540bf888e023430787b1152a02fc5448c090ab62a2c36e86bf0aca2a3205fc08d088e1ec454a87b5150e183c2a48a1f0d3e02fc3a38a8f031a1cac2f888df11ca239c43b887f0f9622fc3b9877b0e9e0e6c1d383a315062a14482841b047e2a443d78e7b040618242b486e103061604386848b0b4502fe04684470f622a543be87b5150e152450f81d50a5e186c2ac8a8b151a39dc35f85f30c1613144cf88e711d220dc540886d0ace0a4426f8969017e2a3a196c13506c90236223924d088e0234306832d0a9e26f2196ca95088e) (ReplayFast.packedGroup 6 0x128407882d10c221cb43bc914b1e5203545c59122817f053c21c8331029e10e40b2805d098207c4120849f0c16078c22e80a10746034c00d808d047a025420e861119361eac37086ed00621d3c48d8b8b042e0fa42968125017e237c11381db02750056018816500ba053c00a843909820fbc120849f0c16060c0f1845d0816034c05080c7029a050c0cc81950aba03940ef87ef0c223fcc8f783d10ad60ab2063c015029e10e40b281f10482127c0f1845d0746006c04684a1012a47243ac8471047a07bc1de82451e6d00560a78439093e060c0f1845d02ca028c120849f0c16053c21c840b01a601740188143002a039492b852c806309040b2805d0982006c046814f087202f406a844507d1006e0a78439093e031c0a7816901e200c40f89119003608fc10e401b82d203c401881f1075e127c0a791170036205c36d401b82d203c430184c10d82053c21c83ed1022237c4fc91ef0f0e081400d83d082d305940a78169087105960a7911882c30cdc0a78439012a031e0f1845c806300c40a784c100ba4462018c14f08720e8c360814f08720c143c1877d080e0fb4218901b0a4a20fc42085c50be615d42a2881710263fcc3c3816102ca08742c7827b13f20b64018883504ea196405583270dca1ba43de87e10516031a0b2c723029e10e4203901b108a22fc41f882b060a07ac37087090c7a2fbc0b241eb829e10e4203901b107e20ac5e18165893e12840c88ba682c3053c21c86c1080e0c1423b814f08720fb43608407203621047f987870e46211445f83050a4a15142ba80f102c21b8438582410a7623ec88b416182ca0f3413c8431029e10e40b0821d080e406c41f8783029e10e4203828b0f720dfc64d841d01a6127c0f584a082cb10c40a78439060a1b04203901b108a22fc64883ed10823fcc3c38813107e14942e285c30efa0a9420c8835054200c4193865902ca1964218820f0ff61ef4371824082cb324428a87bd0a21058618286c1080e406c42288bf19220fb44208ff30f0e204c29285c50b8620fc3be858f0b3a09ec4fc8031106a1964193820f0ff61ef43728516829f053c0b0831901190586167814f063e0dfc155842b09de13043e6821c829f053c0f8917901e20a5422e839f065a487c26083f3064a0b3c10e840d093e1f241a4808d07f21cb417e8279050209fc15f835111be2394473882b104e22fc1bc8bab06960b1c169875302ca0584384869d04510bf60a781f122f203c414a845d059e087490f84c10f92127c27183f3064a1df420687dd0fde0bf21a4c4e3243e13048bc80f107e6053c0f883250efa0b3c10e840d04f620ec4758c1c852b45e4078921f059e0874832829501190cb61bf85bd22f203c490f84c10e5a053c0f883a120ca0efc196808c85fb222c12042cf859e053c0f8849f081e462c078832509fe0bf421d88e50f96209c46f882b058a14fc1d0872d201e0d24250820507e2111c22e87c90ef60de434c863d044e2f12223c4ff05fa10ec4728827029e07c48c580f1064a0d2c0af8349040a0b3c27188eb0efa127c207883b058a14fc832808d0d520efc0508eef120e401413b42cf829e07c48c580f109fe1e0c162853f06fe16f416783a10e5a111a17ec4ff07e60bf227fc2c50a7e487c260443b88760234141906507f213fc078872d06a20afc2de44ffa0ca03e42de443b983a0bf68c580f0829f18140a784ff0439053e0a788ad06fe104c1d982fd0b1a023215fc0d30d6e1afc15f80d507d10bf62098295188a03c214ac27b05fa1304360849f0822138c21d88190db5053e260849f09c60db420f845d20ca0ed404686c1029e042c06985dd21e2028410e80f108220bf413d829508763bac69088190dba2fdc0fb80e50fee44b416c81070dd22f320a7c4c106fe0aac0a7837f20ca02343e6c97104811f260f88185093d0556320815514051f0e8fc800f0b291ece31e8f108f4b3be4780848f1a551e866a8848f1f1d180651687a50f42180422e84e70dc226ac89380e914391e965f1845c8c03180422e47a188ba0bd4213845d0f6a1e8404644ff8bba13fa302c05d0c091b1e44886c68f4344245b8479789d2162a3cacd250f23123c77a478d9e221e2677a82091df91e161e991768ef315d442c4777989a3eb23b9cad108962b323b1cde11bce08246fb47619bc20d342478df71006379a3abcd9f1b2a08246cc46ff978e1bfa3aac1cd0e7f3fe47568eb48e7b3da47c6848f1a9d1cee12b873a8deb02cc37a473b84c242f239bcd410ebe353239ac10b0c5318a4566473394ee079c567471f85120a0c06c471b9f8e08247ba435386a605fa38bc30115311c4e23885288dff0c1c184843920ca023227dc689210e004c00886f50b5a455427d83bd05e91bd627684ce8c5b07e433e80590d4e201c407862d13c11bbe29a89ca8dcf18345f44695800e11aa31acdb11be6052a314ca7503ce27222e3c63d0a763f922dfc6950b8d051674481448b3f393479a859f1e9d15de87f9086891b154431e848c890b170c2df8c5288b711c431e8f84867314d456740d380ba034c26041c9839247ba069c31b0aee034c360833881a715dc18d80d306730c7c22d40d38c520ce42f8831b0daa1e2c46f88170aee0c7c06984848aef0c6c2bb86c10c52107c18d86d5067217c43c588df0c6a205c24f86db8b8e)) (q (ReplayFast.packedGroup 6 0x178c2658a19206a172406c901d0b2e27fc01c9087142e1cc4013412b8cba197c07b8a1481a71a8c29d85470a5e198432e865f02562cbc069412b8d461ec429d8af481ef1ec459740d3973217443114001800203dc069831f01cf2b4c0f18a7a81a7000418f831b01a607ac0ff80e70bee186c36e827b0aae3e9a077c1e308bd00463ce858b0c5e07c4008908681cf034c306861f0ab60c6c0ff92410dba0c7c0958ad701ce03ba095c0010256078c0b240ef81de07da0ffc0d30f6207aa0fbc63d1e92099c7e041eb81a6183431181eb0bf20c6c36e827b1fa107ae8f280d2833b38a41a28f8a81df000418f831b07560ea418a80ef16322d1c5b58b7b036a16fa077c001075603dc18f8ad301de00041d283ab063e2aea077c41b01dd061e24784991f1103be194831500020eac1cd831f06361d9439785cb072239ec56b82510476094c0c1819d030e2c1c59f86d501de237c3f6888b16a903be18f831b15ae034c8f7878116ae2d4c2c980ee830f00041d5831f15ae0c6c1fa82f90d82061c45e8ff30f0e1db43b881bf1ac1061e37087090ede164c7e7412b8756000207bc31f025603dc53841658636023453f8a7505c207aa07bc12b00020eac07b82f914fe059453c85f1122e10240f5416581a6183c07b8a7f06360234360816500020eac19f863d030e23143e782d503d70c54535418785f21c3c29d8a76825700040f1812a828b14ec389412b863e04ac18a8a9882570c7c18d808d0002061c2df8ace81ef493406940b98a6a25a441e870e814735542498f928003034c424800080ff18248d28170804f08f47c58d4d091e3d9a000c001004e034c17a80a101f60edc80092690bfe40240b780a30ab601fc2fc82c904f6408c92982f5076e03dc14a838d068d028e05080fb0bfe49a48e483b720120c6c13f87c10c12465c140407f87c6034a013c0d305ea000405080fb076e183c01391e308824004324924d0c4a295416480950ab601fa013c0d30f620bd400080a101f6028c0f582c90836183c1db87990c92009c00e817101da09e2013c0a101a6192416481eb063e156c19f86df16fa455410e817f1f7235946d5825304ba01247728eb31efa015401340a3812a0bd203fc1eb050100768dc92010f5d000605c839b01a60bd418d82f9028a18340ff855b067e44dc2f385f90dba09ec0fb800104ce0ef436f8fdf072a102c150400185f20c6c05c839b01a605140ff855b05ea44dc2f385f904f607dc0b2801d05561b74306833f0146042c34c8c0d063a1054879847b00fe000200ec83f11be10943c5801c800308cc37c8cd719b6358c7588ee3000219440158677025508ce7db8caf1a9232cc5fc8e991d9e19cc0008651025701543ea87d3211a041c457820f02560b6c11941f785ea05140ff80d30ab644dc2fc827b06361b742f380a3063e042c56b82ad057e1be40fb8d48857f0c6c36a878b11ce22fc18f82f90e1e0ce456642ad85ea02e40a280d303fe156c89b85f904f60c6c36e82ab0146358c08581f780021f5c3fc81f68557034c2ad91370bf20c6c31285d70a96183418f87a302b21e6c0ca85b308f20c548b886f1077a0cd435887be83ff034c92681fe854725143c791d085431494145c3cb157107fe05c831b0dba099c13d8170828b02e417a814504ce0ef404a80d3249a0b240f581718c7a3f020a2c0d30ab602e417a8991028a081c0b8414585ea02e4069855b0146099c20a831b0c5e419c8ca814482e3447c06940b981a60bd418d80a1017205c42ad8fe7039e054c3e281ab002201ac524417181720bd40508171039e192403981fe82e302e417a80a10636073c3248153035600440b88e89079d05c606982f5014202e418a924d04f60c6c36e852f0c920c7c17c8281201244cc04a8ad702e20c7c14586eb15310a2e18f8ace82e323b456640b981a6493417a80a104fe034c0e7864906361b7405c927b0c4a156c3e082811d1e0a8c6b340b985ea0c54050827f06361b7466180d3039e19240cc860d063e0a2c2fa9009067e18fc0b8856b0bca100c59180b9067a41bc348908704e618bc112428b85ea0c6c36e8315014209fc06981cf0332192414582a10f820a0474782a59aaa0a8e7b7834d1f810a8618d86dd05ea0c54050827f1f9e034c0e78649032a1834085855b0a962c8c2d98295063a097415080010faa1f4c846810705460cdc0bf915500120f3a151c2a322d239bc761802b0b810a8e79787431d0d0a8636e8d54852b43cc25282728517192488785b10502156c71c84b90d46012488f42818f8209e213fc0d3249a09ee18d81ee84f3355413acf6f048b123c7c9424189323dba11fce9917f200dc699423d847a3d6c2498d38847b126439b422986be0d5210ec1cf0c920c740a99032842f136426d861283e318c423084ce83df0234361853283d70c7c18d85d4832306440dc81af1a2106462f58e0a82d31a343d5416587da02320b0cf771f5e12646ae414f94f2078c568413ba29226940a640f1826a195a063ce3103763d2205fc4c30062112c53c81e30ee500c672781b51e59006e23885a2802b053c88b8015017e059400d808d01a600c415140bf829e059402e8015093e03c44a78160802b053c0b2805d0f7200540a7843902ca017426081f1093e078c22e83a30816034c00d808d017e39247788191077a) (q (ReplayFast.packedGroup 6 0x19348e18321051e137c16f908d05021c9439688ab04161a9c74e42d1890641b48438e8f123e073c51b8c211a150b3e78a8269022a355a165c6a30216158c3da82aa859302dc057850e858f3e042478fa2855b34c46b48d6b1a76345c02c803723010aae351810b0ac6157c2fb90b10c410a866978f2d091e3cd2140cf731f2e123c6ac4245870e03a4560423b844e1a8c08590b10ac605e4119d0990abd076e08585630abe17dc0cbc06300f905e6351810b0ac605e43da82f90cba0c04184830705562a620bcc10b0d46007c33182f904da018c32e86610abe158c2fb807c81970f24046407da1fa4224287401f8cbe197400f8fcd05021934351865d04d6091400f8e8f047601f41508d55005a032c22c88550fb647040d98e5c81971a8c32e8245003e3a3c72e82810cba198c135801f00fa0a846aa802d02f2032c74e417990021f640d991c0819700b43268936803f0a0403e817900b61fec083829904660ab4065861b0d460a8408d824504ae09ac330865f0c6218bc326906d210e3a3c11d891f0852007c7228c271aee146437a86810b5a398200fc1db032e0afc0d98bc11a3633dc00f86f50b5a356a15fc2f50ab226b20cbc3bd032d05e6156807d0542046c140824504ae09ac33186a31a2a39ac0168e8f1c82286c0d98ea3212a1e6c74f40cb855a01f4150811b0502091411982570cc6198432f86a30c9a0dfc02e80cb0f72107c1dc82bf1d4205e484542bf86fe017401b805b05321ffc400882110a60c2c22c82cb0af2139476f42ad8cc63a9403e82570466091473682670cba0a6437b8fd5133a0aae077808c854308cc1228e6d0cba37e411982451cda095c6e982ab00aa1a8c1508233048a39b403e86631d1e37146dc81b305290aae11982451cda09ac67e42a184660914736807d04d604b467e428180fa0a04096828104660914736807d04ae198c330865d0d460a846e08de31b9e015414a81b31d1e36d2150c6610cba3dbc1408051048a01f412b86630cc21a8c746802b052a19540d987fb020e393c8c48f751d821a0428c42958056258c32a428184d6198469a4245850219841228f588503198413582451a6a0914330865d1ede1984331807d048a0a04746802b0dee19547b882918ff6041c0ce42878fb20a42140c2571d8109163518245091e01f412b826b0cc6197410e8ec91d26016c02a87fb020e310c7ca8f9b04ff26743cd82c518963e62122c26b1a7e095c135827f048a346a13fc7fb00fa09ac331865d04fe016c6aa427f84d63452122c07d00c2041c2638ea9058a09ac4ce8d5684771a8c11984d10196157a119c66301a609ac330823f1d3201f412b865d0d4635140ff8ecd1f4e19543fd810718863ea48cc8deb0a321a047d6879b02c107fe7af8d45091e3e0a0f5c2331ec5074e75f848f1d8d061e0c38f64833b131c0c8c2c5133901f613380d31e06099c13586630d4619840b286310cbe197431790871e3609ac13381651d1e391c73a8d25005641b473682571d76015477a8f1718ce05e448f81eb227a29e40d98a1b212201f478c87d509f642341e4802882f3158c02e87b9077e0ee427280430b2905963ca8efc81f3123c77e40ef8f0a12ea06ccd23091e3bea065c0cb0322059432e86a30896034c31780d90d7e183c1de83af0cbe19742e4826704d6034c33186610d4603bc18188b901f226743d788c7123e29e45cf8b7502f22432077c6c30d7e1344317863316ca2d4448f86bb0ed211fc3ac873c819706442688165077a0bd41dc865f0cba17240ce86bf15ae07fc30d861901de0ef41d782670cc6198432e865f060630e406880cb1172074c1fe80f914ba17344ce8fd70f5e247c46341ff8cba198c133865f0b920ee435f8ad709a20ef417a85c901de0a1c7f4419d83221a8c32f865d0cc2112c135821d20da39b4747891f050229e20c8c6a302ca0ee432f865d0b92134413380d30cc61ee42ae84d11f7632ec78786bf09a60bfc181889482cb005433180d303223a640ff86a3089609ac330865d0cbe183448f81650466009c26e86bf047609140ce804102f605fc0e18bd2848b0e745c3419d833a0d142478d0882cb0644351826704d618bc0b2419183fe1344122827f03210a066fc81db1cb90646351826b0aba1974330865f0c5e247c8438e8f19720644140427f8d4613441ce81ff0896198432f86bf04fd0a060e582f484f7475484342458cba197c12284d103fe09ec35f86a30896198432f827f84fe247c57d427f8d46157213dc26b0cba1a8c10e41ff84f607fa06cc26b01b208ca13dc65f0cba091607b805c83ff09ac32e86a303fe41b410e42339f0e123c6a441ff83fe08cc26882f5047b1afc21e423b99ea123c6cb40ef89a203ba119c1ff0d4609ac32e906d043a1afc04a8ad6843b09146aa41ff89a2034c35183bf076606940ff85070aba39520ffc3b30a6107de2218311133907ae6eb81db1c8d059689d814a81b3099c4fa40d3802a198c06c862f0d46197433080d302ca1abc0f580010a7614bc567808d060a1b0477b875f13ea3bfa0f5c0d9084e0596351853b0a8e2b92095cffb18890366351853b0a8e154450986a30aa20dfc29786610cba17442fb861f06fd034e351853b0aa2034c1bf805d0675034e351853b0a8e154429786610cba197c31780d3025617443dd83970a16) (ReplayFast.packedGroup 6 0x34c00686610d4610cc015805d84b2453402e406381b23bca02ec7a11ed500ae006801f01a61a8c015405b9d72074c1348d1880a700dc014836b1d023c2c14c8fb880733a6411f80271d0200d67958f33005b123c696402b8cc63a64330865f0c5e19347b58ed71e8a00dc10787fb020e00ac4ce82c5098e3e3c2418160805703fc7de810500b237d2010c6f71fa900360068035005a0dfc30786a30465003601a802d00560964134805300720034010806313d6016c4ea805d13e227940798dd680c7197401a802b04d20964016805300b603bc4ce8cdd137d01561e991f280431ed41bf400d80a600d4016837f001a00ac32e865f0d821ed401c837f04b209a407b805b15ae0c146eb805d0041014e01582690cc619741e486a3005a157c01a837f0bee198432e850f0056003412c801f00aa09a461c855f0cc20dfc32f85f709a218bc24186630c9a014c37b806d00c63a0c341842313cd01b66ee8dfd1bf61db43cd8dfe80c710a46ca8d9921de360a029ce751bae362477a84dd085101463da8014805b00ac134813f1872198c32e80ca801b197432f8fcd0d46197c32e86610cc6007c01a802b04d2003485a86a30cbe19743308663003e00d4015800d01ee0144351865d0cc2198c015826904b218bc24180530072016c02e8f1313e20a3c016405d883a1c7c176405b80c643f2029c6a30cbe19743308663003e00d4015800d00a2157c2fb850f00a60156031908880a71a8c028865f0cba1984331801f006a00ac1348259001a157c8b38a450c5e120c31991f914020d9c4c28ffb12460bb427c8e43133a020a028c6a30cba1984331802b04d209643178483027204fc1e48f13005b3dbc74e8f931bf243bc76d400d86fe028488b855d027e028402e812b23f20032015c0150d4600b48a68253006a007c33186610cba197c015866100a61a8c0168253006a007c331865d133a183c17586210bee0142029c6a3005a45341298035003e198c330865d0cbe186c02a805b0abe0b24471802b80a601b413a802b0dee015c7ca405b84a6198c32e81371872032a02ac6a30cc200b48a68253006a007c331865d00aa1564028d14d054201446928d351a2a3554211829900b61ffc41086f7061606446ab4051a29a0a840368275037e0bd40e780710ec2014414a807a80ab197c32e86610502198c2af84d105420154015804f00a21d8202acd251a6a34546aa842305320d0410887b50761014e6928d550dee355a016c035003e198c330865d0cbe1a8c31791c30002158c01680531cda41b474781cf0f6a01548e682bf033e432c30a405599fa0b2c68d40538c5e007c35191c30002158c016855f006a198c330865d0cbe01540298d1b0502091467e40538c5e007c35191c30002198c330865d0cbe014a02ac02b00ae0154764402b85020a840df802b00f73a342478e92805700ac4b18e8080a717dc1648d35050205e408182a0805b18bc00f86a3238600042b1855f0bee00d433186610cba197c029913b059204540168d3b1a8634c468b8d1f006e3a043fd81071166131c03d8d12805b00b47988e911eba00ac74081bf050e2002016c07d005a123c02a8f391d2e3a040df896280a7007c35186630cc2197c02980f9022b0b1c6b540f981f204b47988e911bca00ac08a412d805a123c6f48f391d2e045674087fd21f503e669d8d431a62345c6818d1f006e3a0414882ac80a7197c00f86a30cc23a3c01a86631eee35747a88fd91d4a398c0168e810ffa014a036c7911df900d6036803501f209a412c8dd302363aea07cc0f91ba6045468d40f984a644f2036c0350d46042c2b1855f0bee134400f86630cc2197432f862f0c9a44ec164819700da0a04150821d02f2238c12980f91a2a34fc6928d5703f20d0414c805b0d4e08443fd8727174903e609680f882f33b242478d1a80db01b401a826904b205e475d406d8d46198432e81db0d46065c317913b006a01b403ececb091e347a036c6a30216158c32e86610abe17dc036807c832f18bc351913b006a19840cb8ec504b2094c3d2812d1a75065e01a8661032e34d4760812d04a63bd20cbc0350cc209a412c81791d6d00d6351801f0cc2197c317823b055607ec89d8035050209a478b40358cba1984085855f0ac617dc0cb86610216158c317913b0cba157c2fb82c90cc60a8401a8d350207345469f80371d021fec08388b3098e343c03dc2c5020500d6317913b0216158c30c855f09a2198c330865d0cbe18c403d8055024200d46ca8c8d1d1a3d6437a8e81230e1fec08388b321f2393c7ba87c30d3d00d602a862f2276198c2478e931b323a043fd8801020e214c13f80351f2a38ac33e800f1c76394a0fdc6a30216158c11d855f0bee007c33186610cbe18c40fd8dfd059e09a46eb42cf99fa2ff46e28de11bba01ec02a848f02423a046f38d710ff641b437a81070b5a43e46ff41fb8556007c33186610cba197c0fd811505973564122c64d1a5e34d468a8d550eda00dc6ad862d0f36355a0fdc65f0cba1a8c15581fb0476089c00f826905e23ba40778bf30216158c07b879b06ea09141b98f1883f70b2c351810b0ac608ec00f86630cc2197c317864d133a2c3c1678059100e423416881fb04d239d477483a7041e00dc77a41fb80b2201c33e822703f6042c00f86630cc2197432f86a30c5e))))) (q (q (q (ReplayFast.packedGroup 6 0x421c8e482710c5e0b540ca85a9211e021c1528409256601d411280091706179414381ee80eb00040438215052e008c0a180b7084a176a023c001190d004e03880a10002073c1de83bf002618ec317868f0d261a5c3ce8271054a011c1ce874500ea0cd46f9809515ae07f406c87b280eb06a40bf82d502ae16da009c071210e02840e783bd00e20004009800700ea09c4847847f00ee05fa06cc2a5047e1bdc179407785aa0cd48a5839d01b101c60508001082a07c48478277077a0edc1df83ff02e201c43e0879d038604ac0b586330c5e037404a87690baa0af402a829700ee267411d87ae80e3028420a81f10002423c13b83b707fe058c00081f1211e09c403881f50f8a06ac2338157081907d60f88001049e01140a181f50de50ffe05080010d6e46944a291cf048a0014005800720760ffc0d582d50b1104ae14380010f8238f461d80490b0e10641ec82910256179405b80b3028510c62c8802c88533bf4781875f1de9109e2138f5f1eb212447b64427884e3e0c1048fa4884f1d7c24b8f9082f30bfc36e401582f2005207bc0f7002910968c3801483ef07dc00a4419965e0052206c6bd0029102651d801488071b9c00a43ff8e7e00521fec68300290fd63aa801487e7383400a43eb87d600521f7c50d00290fb624d8014872f0e5c00a43e988ae00521f1c9010029093e127801487a3169400a415d82ba00520dec1bd00290f3e2398014879b499c00a434f869e00521e5ca4d00290ea61ff8014873f16bc00a43878a9600521bfd11f00290df6245801486ef478c00a43758b0200521b9d1e5002907560ea801483e707cc00a4371a21a00521b5d24100290c46188801486bf24ec00a435192a200521a5ca0f00290d262218014868f30f400a43459282005205ac0b500290d066048014867f45d400a433da0de005219dc85b00290ce64be8014866b247c00a4331a4160052196d06b00290ca687a8014864f44dc00a431fa466005218dd29d00290c562298014861749ec00a4303a41e005217fd24d00290bf688d801485db44e400a42e1a2ae005216fd10b00290b6e3a38014836f06dc00a42d989ce005216ac60d00290b4e2fa801485a31ec400a42cf8f6e0052166c55b00290b2e2ac8014858f155400a42bf8c4a0052156c62100290aae30f80148533187400a42958c360052148c61900290a1e2fc801484ff17dc00a42759dea0d34692426d873a36ea122c6ad09e508fe34c86f2831f063c0a5423b8c1e0052119c569002908c600a860f043908b64248014843b10740794211802a212417a420b986a2e5a0fec6bf164d07ee0348a5483e312f4304407da39a01f20f5d1cd1a5d03fe07f801483b71a3c0e9d087000201a40fe419f8002052a0cec0010d1227d20cbcd2509263bf2081c001012e040a03ec07d1a1d0646333846c830f18f47c841798ae613e20b0c1d903ae008a09bcf731f2e08247e2412d980e066c8a6876506f904ae3e0846903e2162a08ac00d2085040e022814c81f33294006826e81e7003466c40ef85ca0bd206cc66d2245034e78082091df1020e186873a80fb06d46974031841200c203dc4711f2101b677a8c971df9018e1fb83b9175a084c7fd80ad003d018639589e280bb13a4024858b1ccd016e18084c680a73e9c7b7875f1f2500de01b84b5009f1a1401cc00d0d4900de05284ab005900d6000814c805b3dbc7e082091f2500ae211811b13b5009e4e486bf13a5007e18c91f4801b034c00686610d4600b48a682590cba07ac12980630056007c39e879b0dee061c6a5401f81a6003432f86610d4600b48a68259004e007c3b68034805b00ac33180d3001a3a6400f86610cba197c351862f005a3cf47b18fb91d9e00dc74087fb020e00e4241913b1a9237b48b480d90f363f3a01cc01f01a6003432e802d1e7a197c7dc86631d3219847b180371d021fec0838ecf0d4607ac7c3826900c2131c7818ea900d900b6015800d003e034c33186610cbe1a8c029805d133a1e6c162804f005a00e402d402d9dce3cac7998269005900e603d807d04d200e439e87fb06e61a044c7407d8eda3c3203dcf0b04d2009a027c05d133a0b14015879b0cc6034c0068e99003e198432f86a30c5e1934241913b20da421c747823f0b36013c041807d100e202c406908d112e1f64107807b1e82392c7a186810e220ddc3ad407d845a08c43408f4306e2395a02ec0530cc6034c0068e99003e198432f86a30c5e193402e848322763a3c11f807d1d9a03646ed8def236236da06cc0591f5101f6403908d041e20343ec8f3b00f70d046a690fb1be1017606986610d463c0c13481fe80a700ac33180d3001a3a6400f86610cba197c351862f0c9a0be414c826d0906014c3fd810700f6042c02e807d058a0414166407d85f20a6402987fb020e01f202ec62f090626743cd82c500ba020e75e8ed30eda3b5203dc64d0cbe197433080d3003e00343318e9905f20a6402987ff10421fec083862f0d4609b4241802b0dee01ec7d4407d8dee3e242638ed080f726743cd82c5061601742118ebc80bb131c7c68f330eda3e2a029c0530416428c795402b8cc6034c0068e99003e198432e865f0d4618bc015800100ba09b42418fbb1ed63b5c7878f8f00a61fec37b8107033a3ef2036c2c5133a3eda02ec0d3001a1984351805c8057) (ReplayFast.packedGroup 6 0x281414d829306de469a00ac0cb0266028404d8155026200540e68187046506a639989ca802b016423780cb05aa02840aa86cf0c7a3db4226844f026209fc15681331e8e149c04d81c1002a396c0bf8337205e06a412d82511d363b64868820e835318f409886cf0f1a1bcc21184fd229e367c09b812707610556047809b019604cc02c846f014204b40c881c107da00548a8855f08de041431e8fc31ce61d8c7a38155064227c42918ccd16d90646047809b019604cc05081cd020a06540988e73030e0bea099c05908de02841de81c70266062e367863d026e38bc2bf8f6c82df39cc17889f0819700fc4d292550cde09fc193832309d205bc13283ef019505be0b789a504fe0c9c19182d5055a00fc235864d09a2400c33792550966016405083550f361b3c31e8fc31b3e3a6c7e08fc50cf61a9c0fc829f0e4e1cac363418785aa38842d580fa82df26940b5c27f07f9016604780590c8a029c04d80a1025e12cc235862f0906061a097c2ed061615ac2af812b89d20d42094c5f10a0901660948059025e04aa0aaced91f860b5c6fb412f825e029c13291df09060d5417f8cd482631b3c314863d08963db202cc12900b204c4095413385fe1b7a098c2d5014204c4099812f014e023c8d5815504fe0ab424186cf0de618f47b68e2f0afe3f143c78cd482ab028409dc0a70abd04ce053809b05aa02841df81cd1c4216a407d855e8263026c16a81310bbe04bc2e986cb0b4e071c053914d045209ba098c1c1014e0b5470d412f814e0b542b584090382383a095c129014e061a094c00d014e1a943448f59014e00343528689022a1a1404381c104b209ac13182691dfa3b2479a8e931c563e547cc851b115208ba090c37304fe157a02cc059014e0df401a839701420ccc7af4059806a0bb4050805906fa0e5c1b88628823b150c2a68ae481732eec72940b19f8616647ca40ad8e0a1c0c7e0405f80be11d204ece2b1c4a0824717409184123f2202cc0a100b2029c22589cc80b3029c26889a5014200d4158805904d2098c048844b013a0af462b80b105760fe4367409d814e00d405084d1134a0ac402c826904c609ac048844b025a037c060812f042e361c5a786ff07462d5a048c4d10122364c15e80c081233bcc228811b1bbd016605384d1134a023c02c91ab084d016605384d1134a00d402c84510c85016605382b109a2269405080911d323d7c02c914d084d01662688fa90c863b346f580df00b20a3c876409184b60d72013c091023a12b423d86891b8e0bb401a8327057e175c0138ce5049a16c41de818b043209741098e1d21ee086c098828d0f460d4a013c2d5120a04741a0837d0122371c01a802720c210741de8c8b04a606f404e8e1d0b621dfc06f828907ce2fd2013c11d012212b401382f90fc5009e01a8091023a12942568327050e0b543f180010bce0d042378699015a02e44e489cb004e14d43f540b98e6a1ccc09080b90d7e19e456b40ad9aaa34d46a284d7015a272208ec09102331a2401c409182320bb4193827f0122062c8524091801a0b541c385b3057e371c01a839901b6024425c411985aa05bc1c385b50382040c25c80da820719841cf40fb84fe076481b407785aa01da06dc2d50072045480f40d98cca416a04ac56b0811021e01c811521c101de16985fa806b0c9c15f828704fe021c0818dbb007200d41de8076806b0afc193828704fe040c06c82ed010e02546dd8039097203ec64186dd065e0b540e7848701b6429c01a84b9039e121c23d832704fe0a1c176837d020a47dc52781190256272208cc119023a1db4094412b9402272c29a8faa81b70654157800f078e01048aa82b501b603e47fd92b920c1040e19382ed010e025415f831d038e07041e790e506e20c74050832704fe040c056911282070c74050832704fe27244e58535222502de37789c8815b18a429b8732810f021c15f82ed064e09fc6414087810e02b40e6832704fe0bb40c8828701b202dc25b842681b336ec0538038816f16c41aa40ad864e09fc176819105aa028415f8287070e20bc1de80a704d60efc89581e51f563dcc24b8fc4810f0c9c13f828705da072c0e88117015a43cc3338087082a16c405b82bf05da320c8d48ced17e902de17683272126040c13f82870bce1b7433382ed0d6a33bc87982bf0d6e46a405b842b07f2456a05bc2ed0dbe1054879839b17ea305420282f9016e079409440b7938a14944e94087815a0bb4193909302061ad413f8cef21e607441cd82870bce0e1c16a8699094a16cc36e874f04ce0da41df8086815b07440e58117032a0e1c16a8f4d064e09fc14385e705da1adc18e865d065e02b436e8dbb0dae1a941a183bf077a09844c886410b6215945fa83d322b602f414b8105016e079409940b793922714500837b11ce21b44b489ca80ef0c9c14382d5068201dc36e40958092424a03bc0a703860f3c888874f0f360c9c14382ed0bce0e6c028872f0eba1e7c04a903b0842010418e89910e321a6403b4095850e179c2eb839b02fe424c18e89910d32197460f82570aca055431b82b70296021e38c8077940227148f0837a80c31b3403086ce80eb0dd4057814a808f08ec00e4013808e004c0b14047814201c40238001038601d41c3831d0206103409d4075814201c402381c3231201cc1de8001229a)) (q (ReplayFast.packedGroup 6 0x284108826b02aa031c7a586f71e91031e0dd80c70dee153c8d18e32818f06d406391a31cb9061e03882cd0596019c232800102ca09ac0508ee90422028400081b50376391c8d18e1280433c6c0108fd081a7001400085991cda050a038c07101a6000406886f280e3034c16682cb00ce1194000802d00e21e341088431026f01441ce807e81a70b3416580771f920b34165806708ca00040ab807704da060405980d30df604da0c0c2cb073a46a20abc2cd02ae060401b82a483031c04166800101a21e220abc0010de504de7bf82091f41019e318862f0476019c09b81f70f5a0f4c0ab817d850e06020abc0050476019c31781370f5a0f4c00082cd059600341ee913f0dba055c31782cb059a000489d848304f5055e0ab84311e35055e85286f2826f0b2c166800100ee00e4379406780ce0b4409b406782fa267407e8157059a0004033813781a204da033c41d050e31f419d83d70f0a019c8a681f082fb0bfc16691ab026f055c4ce82cd009e07c4050821102ba01fc0168665026e056621e872b029d055e16680b5059a0b2c0008203214a25140f78170827f0b3402740d1800a0b340ed40b3800a0b340e9406d8b121e4a022c2d505a6425a009c0050002050c165826d0d0e1a24166823b17aa0d24118827d01320b4485b81ef04f100161668005008a04fc16a801320da0a442f74013800a0a440094005800a0a54022813f059a01b408c85ee80db0a54009c045027e0b346ae8fc9069a3dda002c0050dea18e409f8045059a004c01c81f080271bd431c8631059642b4000813f048a02cc02282cd170611fc03982a720860a940fe806d00260bd2036c13f01a10016002806d059a00e400086850d12011409f816502ab09e437b8f9502aa3dc203fc2cb00fb08f4261400580fe08440368005008a04fc1668001054a07f40f8807d239246e4068c6f70c8d01f61668045027e07c48a682cb02ae0844000856b0b5217b4020817d00fa17b41ab827080ff01b416582cd002501b616682cb00ee0ab2002c0010bca001435b85e5055a0e740eb83df03b2011409f82cb059a01b401180e100a203cc0f8807308aa00740ac8013038d01b60688001000a0b2c0f740459d5e0b3416591490002061c46986310dea18bc022813f00da01fc380813f059a0b2c7578001030e452446986310dea05e41088d53197e06e4717823b0b15061e46986310dea18bc8b6908f2292421c64b82d5061615ac21283d907ca0aec744406d9e22112469282d3092a319c0368efd05aa16b42bb417985960b34038413181ce11c42a940cb88b606a2045c051024101de028807700720bfc6dd40778262320c06580770666022c0bc831d23be062a0bcc0770abd04c606580770abe04c2065c0770116157c2134077811609b40c380cb00ee05e2065c00113ea109a045c6b7211e33bc8e791a5209e032c2f6800b000e06440f28001030e09b48f68005210e0e0c045807117d507962af819083bb3c4469284951df9064667780e385a60bf2065d1cf209e192205fc9f106421e3204bc0cb1e69022e14a8291128a0a8c76e4077852a0a44000818704da0e740c8904f014204e424182f500ee19a415986d723520a14356864b03b901de05f819101420bd413684830116025c1ce8139027e413c35b8001000a061c148826f03ca45940ee872f0c4e01dc1e085b51906038c5d441e58f0a24a205fc1870322413c136848301420bd40458097073a04e409f86b70002001414a829104aa079405f80dd1dba07742ef856f22ca0b9c30b41e5852207940d181a1071a189c2d941918d6e0004002826d030e0a44122842503fe01c40f88bd7128a473c333916d0b0a0c5c13885ed070606420ffc0012276453428f814283fb09d478841f99ca6393c1048e5a83eb26fc1848a9883cb0a4400c815b256210920eec78d0aa6039c2388f910df63e520e3c2f50ac2191a0c8cba90781062e35c8fad0ed63e920c3c26d007105be8528465134a119c317802f082904ce16a82d323d1033e0ff80cf1a6a1d7c69f413185da325c2c1412185ca2dc2086c10d0d0a1a1c31c862f0002047c17f813104d2099c12e812102de332c16a833d02660a040798ffb03c905be0e781d102a6157c2cd8349052203cc2a083df1ff61f140bf8797050206a4238876d1e6905562478d5682630bfc3438387002e04c2099ce67096601240e841318d0a18e431782fd04ce09a412e823b01e6150416981cf03a204847fd8242824341048048cd4823f1a1c19f410d8d0e043412e8ea2821b1a1c1348d5b0d0a3e643458ee1023e123c7ba8eaf1b4a00042af8fd31f3204346ff84f51f9e08343fd8107098e0b14082411f8d0e047c7cc849304d2356a08fc6871f59033e0ff849309323d6201dc05908de0b5413f8341002a15ac01d80dd030e0cf2015c4b506e1005601580510029032e7a382091e5900ae0508121057d005602c80a1002a096404380db032a0e1c04d855f04d200e4342808700ca06a4015816f1e2a148c6eb402b80720fc4082401585aa0284065812d00b211bc09980150dc21b3c0d481310c7a32f4660827f1eda3d1c156917f0382062c717879b0af615f438d85b30ae2026c0c88e2100560b2417182eb229e199408f8748805714ec23780cf0ec6453c28e8521005a1f7c45e870d084600ac08d81dd011a) (q (ReplayFast.packedGroup 6 0x46740d5810f020225fc1aa410f821e0cfa086c10d0071043e087811f80a22e72087c11f132e0dc40028115058e0c4c18c86dd01be041411d805105b20c6c1bb874b03de043c5008fcc823f007c18981d4803f04c400f8063823e00e200fc1310796007c169811305da15ac25484af0416005c38a8334803f007c015c00506e1007e1df81310056073c0ca819b033207441f583cb003e1b7403190ab063205fc5ee91ba803f04c401581cf032a07441f583cb02720fe403182e9003d04e609c85d307f904e61f580df079604c41b884a9002e4634098802b07d60f2c02882d9063610d417181ef021e28047f0413182620f2c09c813f80b211bc16a82d3022615ac16180dd038246ca09cc131014e0054098c3bf026104de145872d12f104c60e7813103e216c419f4131839e07440a98131026b0b4c1fe413180920144404412b814e17b2089ce59013304ac089809908c61184009817305a6402c1de81cd00ca1914071829109d213dc2f285890ada15bc5b18a0b0046096c6bc83f50a260412095c3bd05a6004c1b990c5078603b40b990091b62048c94a843507b6096c1b040ed85a60ef40108099022605cc1699009039a098c03283670c8a161409582fc813305cc2048595013202542ec874120160ef40e6806501da013c35286390a8206aa076d00b02e602546d884090bb2004c076831b0247004c08ec63d00f606a2089c0130abe038a081c001037a004a07ac23b068103b666583470785036e1ee8a0c812302447cd40438ad6036c021409181223dda069c2d50b6a46bc2db40d1812a004c06e892303e1032620a84b90092040a063c0df0082000403a80e0818b13140d440b7818a153405b40c5823a2722056c22103da0d62021c31d058e02ac04a80a30ad60b4c16a85e509d6010c05640b3864227c40fe40ad866a0c740f88005210e25fc18a812081470cd439c856b05a605b40b9910102ea0b5400282c723d2036c0f880a30bca02ae5e08cbf069a3232051c4c90996035c23e802281330b4c0b6894a80ff08ec0b44071800a00041db8a0880cf06e40df8e1880bb19841bf400980ce017400484931f4d0026004805d01463e1a033c00900ba028c6a4405d82e2002413c805d000a045419f812080bb01741488fd080bb00247578cc30072043401781d104c2014e1e482bd011900be02e80ec8013002422481190549002631e8fc1005e0024661906d1006001c733840309d20bb2017c63d02323de2004c02f1986002400882411ec50046002855e8013325c16a8011049e00240039087170618bc232858907a100be31e8d371abe19843448053005e11a2029c6890cc2330c8368803229a44ec0038d1d19fe11ac20184e909e2352467c81130c9e02ac07a8d62802300443e04037890211fc31786948027004c116800501c605ba016c1bb036a00b2019c27f05f900b671584d51ca5006e0cb8f0280270014009802d000a0afc0098001003604d41d48077006610a40298703009e438a019c005033a004a00dc0050026006c2cc8032805b04640674013800a109c00d800100263c0c6f58fa52332019a009c005063a006c0098037026a0afc1d4802c806f37dc24b8de0805b01dc056401b803600142138001006e18d416a8001000a006c213868f06d600b201bc005003600dc2418426803700e400d800500021a2434284290dfa3e543af8f70803700dc00d800500023d7c781807100fe18e434486850d0e3e0c7d690e31f5e3e9c131826b1d323cec3b690ef1f560a3c3c78bfe80ff00e4038c005006e109c241800500023c0c7d2868f00cf1bec7d4403781ca019a00dc005003626cc00d8037092e01c48a68ed880e3039400d859900cf00140cf403780364534760401b800a109c01b801b1d8100de01b8005084e1d7c00d8ec8806f0014213801b1d9900ce6f08de70ebe37aa009c0011e22125c77a40058596000400980050b3202cc255802d84da1bca002c06705a60014010c23b0559001600982cb000a10dc00081230de6019c00282cd0596004c01f84690f360cf4091866b01ee10dc0bc8051042201fc0988f92800b004c16582cd004201dc0508211000a04dc0164005859a00cc027800480670b3400dc68b0071001616680670026008401982cb00ee04e4002800105e200dc13182bd07922d0c5a2801b168100de009813900023372019c56b01b50086000803300420b2c166826d007200041668033006e019c0bc821106160b6409840379f3a3e8437d8f00806700cc033830b00260b2c01b826d03021aac8b2863303ee1da403880eb0db901c6033801302721ca436c4033802604e4019813f00e100ce35b80670af20014000810b02ae36a47908e031ef602ac14e84dd0066194c3f280c880e31adc00080208027001416582cd0002050c0388013013205942f7807702a90266033800505960b3400080b30402031431c8f570089004e03880010026198433386f2802701c400280010286019c16582cd0f3a11a4004800b000e000c0638045192e02640098038818f3d5c9588639202e40143794099859617b40bc81a280e30b3402780d1000a00040a182cb059a01c41758271211e07c2038c0d1000a00040a182cb059a26740f8809908d1019e1668071009e019c165826d059a00e4038406780e2034c03882cd0596019c232818702aa) (ReplayFast.packedGroup 6 0x7c403e9062814b00044e240a380c6030a044c133008501e620e808880cf028c04a405f80d608aa02ec0511711016602c81ca80b7007c566404b85a607ca020c00100d22eca014c23b06be2b5c473886d159e1acc05e854d0be61afc9218041051e2394413882d09a203ac186891315762aac192872d074249d401487fb020e436402586e1187d012e35f88bd10e620b42a6804b0e161c1c62c852900b61a6c31e860700be0de202bcacf10e621c44348ff3117601745678a9900821bac02b8ad680bb107402e808d06be2b5c3598c61017a244c555405d8d8a173c56b86e105a203fa02bc28710e222ec2a685cf011a10041a282d10e2e31546c5404b8d7e153443688bf02221aca020cacf18b62a62016c00109a229c473b88e710da29dc3598c5b017a12fc4898a6a805701640e740279cc606cc6ae402587ee24ba011c0b714d9004e0008104801f13d48d6400d839640ec0bf4005813e024c0114001804e08440098001000a0924002802b04760c7c16d8159029e0094064800d0aae00b47d3400d818e17c4006801300020fac06a806701ce029c00781c9037206ec04686c11a4e1c1429540258056001418f80c704760b6c0a781590aa602f435b812911ce21b4359822d0985003616c80270422001400080c902960534057800d004a191c2b0800d801a00046838041001a000400280c90296009c1f080570421010603c800d004e032c11a80010e420014064814b01fa004c1088e09014a0004002814d0082012c02e827081970ebc00640a58e5e494a03cc00d070a08ca006c15d019e29bc013821102ba000400280790196029400680130d42095c07080e7034a062431540e1800208cc3ae8564819f009c108855300020014064814d017a052c07280130c16078c55d8185081e077c3f78869019e0fac19384c3005a179c4b440cf83c62aec0c28001000a009c0d2862a81970eac1d28aba814b009c10880c900ae07aa03cc15d00020014064814d0026009c108807907d60c9c176831d11f2155c016909322b901e600080050192052c119838b000a1052033c005000207ec0c74057800a00040a580f10299003e00980a5001e00146a2400f819e001472a800f000a01e420a80cb0026000402b806705a609fc8e5814c80cf009c00283270349015e002811706da015c1308bf880af001476680570026042c070400f804e08440df8005019e392c03c80050002052c0a6800f00cd03868ac9160819f06cc0138210819700140648d3d0002009c0a5814d042206cc0dc8e51001e38a2064c0a50025031e013843d1469030e0098021060502ce66580ad803e180204ec23b0bc9018e16a83e2806300c4031800a8123004c059408ba18e19ac2f2858902a101f665f8c9d092a2f02018c013024100b61ce807c8017002c2138005006200b421380910236049c0458763015e1d5a048c02d03e201c404b8423084e001400f89c4811707c4002811b1fe21d8a018c60116e1002e04581f1005a0be42138005035a00c404b809d035e07e403280a900162ebc04e81f1035a06bc0fc8065176600c404b825f075e0ecc05680530b2a102417f86650185022e21381f100d600140458090805b109c002802d023a332a016c1f10f1a007c3008265012e00b4018c1bb013900b63c6842703e2007c13280970c0205040da8e5b006200b205dc71505c102e6665832d078502de0b38a1c816308ec6b640a78daa33a456b40a188560ab204dc147239101d603a8f10810712e406740759a4a1274781406f814e01bc3d94071838a0162037c027003e01bc665803b00e23c0c25a855e80e300ec01380b680df029c2cd8d7d004e007c77e8471035101ae0e08058804f001417e827f0142009c18e806b21e6004c0008375082a1ad40818c1500e20d72035c00501c5009e00280e3004e058c00280a1002600041ba806b045a031a035c06b000a0284009802702c600041ba8041029603548db902280d7004c0008375004e058c0208005014201d415f814b02060fac01a83cf019203843cd806f01060422013c0a100020014009814b06ea007c035809b064e0fac01a8195004e0a1c14b86df01622df42ea8fcc81631b7c09b800103de02341828f2481370014009800106ea02840a5822d236e472a047c2d1021d0166053808f08de01646d8408f8142007c065855f0076332c09180a10196157c01d801f199602ec148869904d6013c01c8263022a073404d808f04b219c4600813d0b3e00bc0d4848908e2196c05880b90a923e6437586e30ea2323a065c0a107da047c00f8ccb022a032a08fc01f01420fb4665811f0eed008613f80208197032c08fc53b035102ee050802101760afa087c115009e0d22080c23b0531007e1b8801f01420ff405dc27f0275012631e8fc6803f047c00f8001009210ac05d82be803f0124087801f039e47240008415017705ac2af404980a20fa40878101082a0b1c0f8800102560ed436891c703a2073c06f83d70092064c11c80bb06260412095c10f020207c400f833f118e0ff410382de8203040415f8339094604c409c812b067e0eec00f906904760ddc65c4139876a0eec00f810f038601cc24390670356056c20492b30bb504c6080801f233a07440e7815300e6121c0d5841307220f548e34101803e10ac0e7807320ce121c0e88153059e)))) (q (q (ReplayFast.packedGroup 6 0xc0400140098e3a32b2003c06f03b9000e001813500ba000400181b700a2007c1c940038002271400380010006272420f82ff13a639dc47587cf11ca209c46f882b0be602dc00489bb081600344e08c19074e1cb442c81e9011a0be40fa841d070203ac4e18325201e48ec93a8ccb02be081402c818311320de43a7822717ea03e40388124801b000420f89bb0816000c4e482ff13a602dc08986cf001a270c48289cf018a088a006c0010006272473b88eb0f9e00241d18b5f203626fc489808c8013000420f80bd0006272417f89d3088a06a2003c0010006107c077400384760d0400080a5083e003c0018017006600340468007066a0254033801d00d62f9400a8008800f006c003401d8002022200bc23b04fe0aac000800309ea008400b812f00020294007808d060a107c05780cf083a1e8c1908f150dd626fa00bc001001e0234052841f0006003466180158d82274a006c23b04fe0d2c18f82d1001a13d4274806c801b00341a7801a801b0d3c003c00d20da08c4003400d847607c4048841d0039000e018800f000602940178015002e021c20f800d0122073c1f88059210e0ef465c400d800202940078003011a00bc057853b006200541828017010e107c337800d006a01d474c800906420a7c1f88d9b203a421a006c23b000600bc00a801704fe13a45f3800d005500c611d8003014a005400b80870b6a07c420a8567009900be00080a5083e048200ac0010006005c0078015005e120c03484a7008218bc31c80d3148a14f4168843e805f000400b80030062003c052841f0642021c05f888d007e00bc23540318002000c00a8017014a107c20e83f1090616e43b280490c2a19bc4468977007e03dc05490cd046e030c3cd82f705e209944c285a0800700044e78003015e107403d40038002029420f800f0006006c01f846b111a12cc190802f933a1bca00dc23b1b62002c0798001083a27c4190806f0061000e11d800f014a107c001801b003a107401b8090803708ec052841f001e000c13f841500fa07c427a84e908921794045856701ee012a001c23b20da000a00bc23b001e029420f8017239200bc02780038072000c10e8007800227c419081648007000411d827f0cc2399c680823102a2001c4f883210006418c00d40398c7600e2027c001014a107c00b91c9019100be00b91c9005e1a7c02781150015013e11d806504fe19142f284e9055500be0008065002e4724017800b12ee00fc06880a8805f000400780a5011a013c1828269016201bc0d34017800208ec00780a5083e0234182802f002e005403280a9176600fc024916300a6023c1b2405380020294007808d060a107c05f878d062209948a7835480930004052800f011a0c1420f81150eca1e3430a8265012d005e11d80a5083e003c0468305005e09fc00b81150b56029c20a4017814a005c2b38049009e10540f8804d889202d4025404984760004052800f011a0c1420f87a7214e0b4419081dd02ca00e43378d010a72014a017c001047609fc24380731d1e16a484391ab07e21cbc3d7832107be015403a85e509d207f2007c23b014a107c13f80f5005e003c08c8049009a121c8e480730b521ebc05880fb07a60f741ef85e500aa0184337809b0a010186000831d09d613b41608121042a388202ac001002a303a026c00101ea003c05283f3083e0464017812100c218f402c802b23fa3f12006c3bd00190126000823b001e03d48dc91ab00e602941f9841f00421e6c1538007023200bc13f812100c218f402c802b1f8a0d6c365400f8476000401780f507e6003c02480f302ee0f6c1e983dd0b76280402686c9050209a4131909b00a9013611d827f0cde340428484f50555012611d80a507e600bc07a827f00921124041807d082a13a402640838002029420f8121000203d4052841f00760322024c001014a107c01780f50105003e00080a5083e00bc07a8049001e020e00581f1002a0482007c23b014a0fcc07a802f009200cc13f8449065213a4007826500fa01362f285670097000420f86cf1326274a024c23b01e609ac130826707a60f7415c80551a0213f4041402f847603d405180490d2241b407983d307ba00bc135826104ce0ae402a84fd0a06020a017c23b01ea012407983df07ba0f4c051804f016200e405283f30d2241b413f80d5055603b4086897f009600bc03580e108460592025c23b04fe0aac2ca804b0099038611d802f00d60a8206ac001139e029420f8615034a167a024c0010146029420f80f50086273c024812281a301c41aa4049847600044e78df32392007420d863d00921d648eb89d88197000409040438476000419e867f21fe04cc8d580430f5e0f7c09740a3847600040658765014a0fcc07a80a3022a1c8c3a7827f055a1e7c3cd87f3016e118433680d1229a32248ef827304e218f4838839b05f21dd44f7922a819708ec1f980f50146045413f920100164484155811309d2162406a807c814703d405181150195028e07a9201066a028c23087f281970004052841f0196048206ac001014a107c09980c8819708ec13f82ad0f3e0fcc07a80cb027e033e057800100f6273a065c001014a107c0f8807d025e032609189ce818f0a0c11b830d05dd02de0009044815f00044e5407b847618f4079801d00f502960b580a4814f) (ReplayFast.packedGroup 5 0x584002802f00ba035a017c4790ece068406e401d8056001c00583b9003e006c004905b01b219b4028800300c6255c030801d1b4d00ae0db80068017001c00f801b00160b4c2b58009013e00ac2048051001206b41e6874d00f9007e0038135003d00ae2589121059e0402010c06108be368200fc007003602ec209800b07ee007c1c783ad00a20944217401f800e006c00583f70176104c38a81ad05521ea4032838909aa0e1400c81d7043e249c402825b059e036a005d2b30015006e19f800680171b7c87583fb059e05f2004c01f000f06b406540038036000c31e8037001e00c4017800700e61044375800d0e1a22ec45e87ed102e21c47f9888b05ba05142948183078a022423780c301ba01441688ad123de2b5a003c01b0062001c00582f500b6002402a400b8036000c018800b144e007e02880c28017001c001841d00ea006c31e8037006200bc00f802105a22b5c027808d00161e6c008804300d231d42f08fc500f21b7a008c07b0111002e20e80751f85001e001841d00ea006c01b800f00621b8416c823301fe289c1688ad70022002c36086f7011a0a0c18680c70bd2001a005c00300ea18f40378fc104fe01d427a84eb001600ec0f880ab0b59002e03a80470015004631e805b00ee004435f8fb08007006c02b841d006200dc038801f01ea016c02a86e100560b4456b80390d7e17cc046828301d60c3483880c701062aec01e803f006a103c022891318ea2aac282895b1fe6000a041c031011200dc03880f500b6007c02b841d00aa1b8401582d115ae00e4046823301d60e041868abb118e301401e808311fe2aaa02bc031003601c4018801b00e600dc375801f00aa015a039ca21003e2a62038c0ad144d015e07a805a80130b6437081b700a200dc0178009011a007436e804f00e22bb202ac037005e182c02b91be806f00c4516801f00e5002601b833f07f230cc187842d007a0154004808480df01bc369406d84260d82024c04917bd0176266809c80531314036805c800700a4001405780ae000a016c02d0005000600080b881130004059408784760282041c24700050206246800280fb08ec6184075847603ca039c733000501c633a800280df1544001406d8182000a035c23b06ed01a611d814880cf0004040406198e6000a02eca3f000500f601e800280b300046354055800231b2029c00112c1013e8938002809b1fa4001404ba27a000a024c00121b501060008c56807f000460d403993ba000a01bc23b216500d6000908880630784001402f81d2000a015c23b0f59007600080de8037079c0014017860e000a00ac3090005003e2a18002801b)) (q (ReplayFast.packedGroup 4 0xfc43e386e114de44ec1198407074607c4435894708c229e2003c00314ee003c0098a6b00ce001c2e382c71bd5001e0008003001e0bfc53f8a1d117622f44388ff3090a212c0c68a6d022629e2002c0ad0003000c0058007000a00040d68e09036e003402c802100120c640034009800e0cc40038005001606b40008e09001a01640db8008801b00040028e09001606b413f800d0092012a006c0050002001c0438d0a8017001c1d980050002342a002c00700a20012004c6dd000207bc0264005800a06b4035817a800b01ac00381ad1842001452f9074800b009c000c003000e06b40048005065a0064000800b002e003403185fd00a6008200bc00b003206b40bd400d80a2001a005c003001200640498007000a06b400583f7004a13841dc836714160f6c83b821304b6098c12581b1085e0d5400b800d0f360bbc58140018006006453c80090126027c0b08007000a0cb4000801b003a29b44cd8a7e803b0fdc01283b914160f6c028807e8037001c00c8005035a006c0bd805f07ee0cac1b18051082e096c217401b8032001c0d683b902f5006609a80068017000c0038a79000a0cb40d68395004638d2002c0030016002400f801b0e2a001c0d6802b003a1d04002801902da0cac601804100da008636e8020800b15ac1698093013e) (q (ReplayFast.packedGroup 2 0xbfc53f8007083a002445e88c51fe61f3c0c68a7905fa00040018a77002a28741638011013204b4536800b819a29ba004c003000e107453b800f002a0bfc53f800900660b1c040863d0d821c3404686e120e1002607a80010006001c20e8a77001e005450e82ff14fe020431e801100ea1adc386803b025a) (ReplayFast.packedGroup 1 0x2800314e2001400182ff14fe3a9c00a800109a21e0447587cf000e29ac53b802d005229b4075800a800f000c17f8a7f14a600060018a7504fe)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33796 : (runProg 6 (evenMask 217) (s33796,get4 s33796 0) p33796).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1.H1 := by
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
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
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
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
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
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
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
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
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
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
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
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [20, 60] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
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
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4121 := (m.poolC true [13, 14] [16] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [12, 60] 1 0 (by decide))
  have Z5899 := (m.poolC false [17] [12, 60] 1 0 (by decide))
  have Z5903 := (m.poolC false [18] [12, 60] 1 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6515 := (m.poolC false [27, 53] [60] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6609 := (m.poolC false [39, 53] [12] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6611 := (m.poolC false [39, 53] [60] 0 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6629 := (m.poolC false [43, 51] [12] 0 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6631 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6673 := (m.poolC false [53, 54] [12] 0 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6675 := (m.poolC false [53, 54] [60] 0 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6679 := (m.poolC false [53, 57] [60] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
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
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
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
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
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
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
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
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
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
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h14 h16 h44 h56 h60 h64 h78 h79 h80 h84 h103 h108 h120 h124 h127
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s33796 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3495,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4831,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1535 93),Z6150,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2383 45),Z7159,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R Z164 u20 20),Z3716,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u29 Z1057 29),(R (R Z5088 u14 14) u78 78),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R Z1813 u103 103),Z6518,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2590 49),Z7513,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z4015,(R (R Z348 u79 79) u103 103),(R (R Z348 u79 79) u103 103)⟩,⟨(R u56 Z1211 56),(R (R Z5185 u14 14) u78 78),(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨Z1968,Z6746,Z1968,Z1968⟩,⟨(R u56 Z2853 56),(R Z7659 u64 64),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨(R Z511 u78 78),Z4378,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1385,Z5606,Z1385,Z1385⟩,⟨(R Z2157 u44 44),(R (R Z6952 u44 44) u108 108),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R Z7767 u64 64),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3547,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z927,(R (R Z4907 u14 14) u78 78),Z927,Z927⟩,⟨(R u16 Z1620 16),Z6254,(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨(R (R Z2484 u80 80) u108 108),Z7248,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩⟩,⟨⟨(R u84 Z184 84),Z3761,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1117,(R (R Z5108 u14 14) u78 78),Z1117,Z1117⟩,⟨(R Z1843 u44 44),Z6582,(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u84 Z2664 84),(R (R Z7549 u44 44) u108 108),(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨(R u16 Z364 16),(R (R Z4130 u14 14) u78 78),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨(R Z1251 u120 120),(R Z5245 u79 79),(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨Z1995,Z6818,Z1995,Z1995⟩,⟨(R Z2942 u125 125),(R Z7677 u64 64),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨(R Z559 u79 79),(R Z4592 u103 103),(R Z559 u79 79),(R Z559 u79 79)⟩,⟨(R u60 Z1417 60),(R Z5830 u103 103),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R Z2210 u44 44),(R (R Z7017 u44 44) u108 108),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u127 Z3245 127),(R Z7793 u64 64),(R u127 Z3245 127),(R u127 Z3245 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3615,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z979,(R Z4930 u79 79),Z979,Z979⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6386,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2515 113),(R (R Z7313 u44 44) u108 108),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z263,Z3830,Z263,Z263⟩,⟨Z1146,(R (R (R Z5130 u14 14) u78 78) u103 103),Z1146,Z1146⟩,⟨(R Z1870 u108 108),(R (R Z6631 u44 44) u108 108),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u56 Z2749 56),(R (R Z7590 u44 44) u108 108),(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨Z398,(R (R Z4155 u14 14) u78 78),Z398,Z398⟩,⟨Z1322,Z5422,Z1322,Z1322⟩,⟨Z2039,Z6853,Z2039,Z2039⟩,⟨Z2992,Z7709,Z2992,Z2992⟩⟩,⟨⟨Z593,(R (R Z4755 u14 14) u78 78),Z593,Z593⟩,⟨(R Z1462 u124 124),(R (R Z6002 u44 44) u108 108),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u45 Z2298 45),Z7085,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3320,(R (R Z7818 u44 44) u108 108),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3652,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u84 Z1030 84),Z5022,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1755,Z6454,Z1755,Z1755⟩,⟨(R u113 Z2551 113),(R (R Z7381 u44 44) u108 108),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z298 u78 78),Z3874,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1181,(R (R Z5152 u14 14) u78 78),Z1181,Z1181⟩,⟨Z1946,Z6682,Z1946,Z1946⟩,⟨Z2787,(R (R Z7616 u44 44) u108 108),Z2787,Z2787⟩⟩,⟨⟨Z462,(R Z4194 u79 79),Z462,Z462⟩,⟨Z1354,Z5476,Z1354,Z1354⟩,⟨(R (R Z2080 u103 103) u120 120),Z6872,(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨(R u127 Z3042 127),Z7742,(R u127 Z3042 127),(R u127 Z3042 127)⟩⟩,⟨⟨(R u16 Z782 16),(R (R Z4776 u79 79) u103 103),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨(R u93 Z1493 93),Z6082,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2324 109),(R (R Z7130 u44 44) u108 108),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3372,(R Z7847 u64 64),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3501,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z904 u20 20),Z4849,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u29 Z1555 29),Z6178,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2395 45),(R (R Z7181 u44 44) u108 108),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z172,Z3722,Z172,Z172⟩,⟨(R u93 Z1082 93),(R (R Z5092 u14 14) u78 78),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1818,Z6534,Z1818,Z1818⟩,⟨(R u113 Z2604 113),Z7518,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z4024,(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨(R u56 Z1221 56),(R Z5213 u79 79),(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨Z1972,Z6756,Z1972,Z1972⟩,⟨(R (R u56 Z2862 56) u64 64),Z7663,(R (R u56 Z2862 56) u64 64),(R (R u56 Z2862 56) u64 64)⟩⟩,⟨⟨Z522,(R Z4390 u103 103),Z522,Z522⟩,⟨Z1402,Z5645,Z1402,Z1402⟩,⟨Z2179,(R (R Z6975 u44 44) u108 108),Z2179,Z2179⟩,⟨(R Z3181 u64 64),Z7772,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3568,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z953,(R (R Z4911 u14 14) u78 78),Z953,Z953⟩,⟨Z1647,Z6270,Z1647,Z1647⟩,⟨(R u49 Z2490 49),Z7257,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z189,Z3765,Z189,Z189⟩,⟨Z1125,(R (R Z5115 u14 14) u78 78),Z1125,Z1125⟩,⟨Z1850,(R Z6598 u64 64),Z1850,Z1850⟩,⟨Z2705,Z7553,Z2705,Z2705⟩⟩,⟨⟨(R u16 Z368 16),(R (R Z4138 u14 14) u78 78),(R u16 Z368 16),(R u16 Z368 16)⟩,⟨(R u93 Z1281 93),(R (R Z5260 u79 79) u103 103),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2000,Z6826,Z2000,Z2000⟩,⟨(R u60 Z2950 60),(R Z7686 u64 64),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨(R Z563 u79 79),(R Z4632 u103 103),(R Z563 u79 79),(R Z563 u79 79)⟩,⟨(R u60 Z1429 60),Z5903,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2230,(R Z7026 u64 64),Z2230,Z2230⟩,⟨(R u127 (R Z3259 u125 125) 127),(R (R Z7799 u44 44) u108 108),(R u127 (R Z3259 u125 125) 127),(R u127 (R Z3259 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3619,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z1017 84),Z4955,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1712,Z6406,Z1712,Z1712⟩,⟨(R u113 Z2519 113),(R Z7342 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z270,Z3854,Z270,Z270⟩,⟨Z1153,(R (R Z5136 u14 14) u78 78),Z1153,Z1153⟩,⟨(R u109 Z1905 109),(R (R Z6646 u44 44) u108 108),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2768,(R (R Z7598 u44 44) u108 108),Z2768,Z2768⟩⟩,⟨⟨(R Z403 u80 80),(R (R (R Z4160 u14 14) u78 78) u103 103),(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1329,Z5434,Z1329,Z1329⟩,⟨Z2043,Z6858,Z2043,Z2043⟩,⟨(R Z2996 u124 124),(R (R Z7713 u44 44) u108 108),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R Z612 u80 80),(R (R Z4759 u14 14) u78 78),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1475 29),Z6030,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2303 45),Z7090,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3331,(R (R (R Z7822 u44 44) u64 64) u108 108),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3672,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u84 Z1034 84),(R (R (R Z5058 u14 14) u78 78) u79 79),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1761,Z6470,Z1761,Z1761⟩,⟨(R u113 Z2555 113),Z7490,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z309,Z3878,Z309,Z309⟩,⟨Z1192,(R (R Z5159 u14 14) u78 78),Z1192,Z1192⟩,⟨Z1951,(R Z6698 u64 64),Z1951,Z1951⟩,⟨(R u56 Z2794 56),(R (R Z7636 u44 44) u108 108),(R u56 Z2794 56),(R u56 Z2794 56)⟩⟩,⟨⟨Z488,(R Z4232 u79 79),Z488,Z488⟩,⟨Z1358,Z5501,Z1358,Z1358⟩,⟨(R u45 Z2084 45),(R Z6880 u64 64),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z3049 u124 124),Z7746,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u16 Z786 16),Z4804,(R u16 Z786 16),(R u16 Z786 16)⟩,⟨Z1500,(R Z6098 u64 64),Z1500,Z1500⟩,⟨(R u45 Z2330 45),(R Z7144 u64 64),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3384⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3527,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z908,Z4863,Z908,Z908⟩,⟨(R u29 Z1567 29),Z6202,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u127 (R u109 Z2420 109) 127),Z7212,(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩⟩,⟨⟨Z176,Z3737,Z176,Z176⟩,⟨Z1096,(R (R Z5096 u14 14) u78 78),Z1096,Z1096⟩,⟨Z1824,Z6550,Z1824,Z1824⟩,⟨(R u113 Z2614 113),(R Z7530 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z356,(R (R Z4052 u14 14) u78 78),Z356,Z356⟩,⟨Z1230,(R (R Z5227 u79 79) u103 103),Z1230,Z1230⟩,⟨Z1976,Z6774,Z1976,Z1976⟩,⟨(R u49 Z2895 49),(R (R Z7667 u44 44) u108 108),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z531,Z4519,Z531,Z531⟩,⟨Z1408,Z5736,Z1408,Z1408⟩,⟨(R Z2184 u108 108),Z6987,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3198,(R (R Z7776 u44 44) u108 108),Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3578,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z959 u20 20),(R (R Z4915 u14 14) u78 78),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R Z1655 u80 80),Z6350,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2507 113),(R (R Z7273 u44 44) u108 108),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3774,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1138,(R (R (R Z5119 u14 14) u78 78) u103 103),Z1138,Z1138⟩,⟨Z1857,Z6610,Z1857,Z1857⟩,⟨(R u113 Z2720 113),Z7557,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z372,(R (R Z4145 u14 14) u78 78),Z372,Z372⟩,⟨(R u93 Z1293 93),(R (R Z5277 u79 79) u103 103),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2031,(R Z6838 u64 64),Z2031,Z2031⟩,⟨(R u60 Z2962 60),(R Z7696 u64 64),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z568,Z4739,Z568,Z568⟩,⟨Z1442,Z5939,Z1442,Z1442⟩,⟨Z2235,Z7039,Z2235,Z2235⟩,⟨(R u127 Z3293 127),Z7803,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3635,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u84 Z1021 84),Z4977,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1730,(R (R Z6422 u44 44) u108 108),Z1730,Z1730⟩,⟨(R u49 Z2526 49),Z7362,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z285,Z3860,Z285,Z285⟩,⟨Z1160,(R (R Z5141 u14 14) u78 78),Z1160,Z1160⟩,⟨Z1924,Z6662,Z1924,Z1924⟩,⟨Z2778,Z7608,Z2778,Z2778⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4167 u14 14) u78 78),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1337,Z5452,Z1337,Z1337⟩,⟨(R u56 Z2049 56),(R Z6862 u64 64),(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R u60 Z3002 60),(R (R (R Z7717 u44 44) u64 64) u108 108),(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),(R (R Z4763 u14 14) u78 78),(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u29 Z1483 29),Z6050,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2313 109),Z7099,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3341,(R (R (R Z7826 u44 44) u64 64) u108 108),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3680,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u84 Z1038 84),(R (R (R Z5062 u14 14) u78 78) u79 79),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1770,Z6486,Z1770,Z1770⟩,⟨Z2575,Z7501,Z2575,Z2575⟩⟩,⟨⟨Z319,(R (R Z3979 u14 14) u78 78),Z319,Z319⟩,⟨Z1197,(R (R (R Z5166 u14 14) u78 78) u103 103),Z1197,Z1197⟩,⟨Z1957,Z6719,Z1957,Z1957⟩,⟨(R (R Z2836 u103 103) u120 120),(R Z7642 u64 64),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z500,Z4326,Z500,Z500⟩,⟨Z1368,(R Z5560 u103 103),Z1368,Z1368⟩,⟨(R u109 Z2121 109),(R (R Z6894 u44 44) u108 108),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u60 Z3067 60),(R (R Z7750 u44 44) u108 108),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R u16 Z796 16),Z4815,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u29 Z1505 29),Z6118,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2335 45),Z7149,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3463⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3538,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z923 84),(R Z4881 u103 103),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u93 Z1590 93),Z6238,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2469,Z7240,Z2469,Z2469⟩⟩,⟨⟨Z180,Z3756,Z180,Z180⟩,⟨Z1108,(R (R Z5104 u14 14) u78 78),Z1108,Z1108⟩,⟨Z1831,(R Z6566 u64 64),Z1831,Z1831⟩,⟨Z2628,(R (R Z7539 u44 44) u108 108),Z2628,Z2628⟩⟩,⟨⟨Z360,(R (R (R Z4121 u14 14) u78 78) u79 79),Z360,Z360⟩,⟨(R u84 Z1238 84),(R Z5236 u79 79),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z1987,Z6810,Z1987,Z1987⟩,⟨(R u113 Z2928 113),(R (R Z7671 u44 44) u108 108),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z547,Z4556,Z547,Z547⟩,⟨Z1412,(R Z5794 u103 103),Z1412,Z1412⟩,⟨(R Z2188 u108 108),(R (R Z7002 u44 44) u108 108),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R Z3209 u125 125),(R (R Z7780 u44 44) u108 108),(R Z3209 u125 125),(R Z3209 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3595,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z969 84),(R Z4924 u79 79),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6366,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2511 113),Z7307,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3823,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1142,(R (R Z5125 u14 14) u78 78),Z1142,Z1142⟩,⟨(R Z1866 u108 108),Z6622,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u56 Z2738 56),Z7570,(R u56 Z2738 56),(R u56 Z2738 56)⟩⟩,⟨⟨Z386,(R (R Z4150 u14 14) u78 78),Z386,Z386⟩,⟨Z1309,(R Z5296 u79 79),Z1309,Z1309⟩,⟨Z2035,Z6845,Z2035,Z2035⟩,⟨Z2982,(R Z7704 u64 64),Z2982,Z2982⟩⟩,⟨⟨(R u16 Z576 16),(R Z4743 u103 103),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u84 Z1450 84),Z5982,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R Z2239 u108 108),(R (R Z7061 u44 44) u108 108),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R (R Z3316 u120 120) u124 124),Z7809,(R (R Z3316 u120 120) u124 124),(R (R Z3316 u120 120) u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3644,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u84 Z1025 84),Z5002,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1737,Z6438,Z1737,Z1737⟩,⟨(R u49 Z2531 49),(R Z7376 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z294 u78 78),Z3864,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1169,(R (R Z5148 u14 14) u78 78),Z1169,Z1169⟩,⟨Z1937,Z6674,Z1937,Z1937⟩,⟨(R Z2782 u120 120),(R (R Z7612 u44 44) u108 108),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4172 u14 14) u78 78),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1348,Z5459,Z1348,Z1348⟩,⟨Z2071,(R (R Z6866 u44 44) u108 108),Z2071,Z2071⟩,⟨(R u60 Z3009 60),(R (R Z7734 u44 44) u108 108),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4772 u79 79),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1487 93),Z6066,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2318 109),Z7115,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3357,(R (R (R Z7831 u44 44) u64 64) u108 108),Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z141,Z3686,Z141,Z141⟩,⟨Z1042,(R (R (R Z5066 u14 14) u78 78) u79 79),Z1042,Z1042⟩,⟨Z1799,Z6502,Z1799,Z1799⟩,⟨(R u49 Z2586 49),Z7508,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z323,Z3994,Z323,Z323⟩,⟨Z1201,(R (R Z5173 u14 14) u78 78),Z1201,Z1201⟩,⟨Z1964,Z6726,Z1964,Z1964⟩,⟨(R u56 Z2846 56),(R Z7651 u64 64),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R Z507 u78 78),(R Z4338 u103 103),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1381,Z5593,Z1381,Z1381⟩,⟨Z2136,Z6946,Z2136,Z2136⟩,⟨(R (R u60 (R Z3077 u44 44) 60) u64 64),Z7754,(R (R u60 (R Z3077 u44 44) 60) u64 64),(R (R u60 (R Z3077 u44 44) 60) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4820,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1528 93),Z6134,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2358 109),(R (R Z7153 u44 44) u108 108),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3496,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4836,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1552 u78 78),Z6154,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u45 Z2384 45),(R Z7162 u64 64),(R u45 Z2384 45),(R u45 Z2384 45)⟩⟩,⟨⟨(R Z165 u20 20),Z3718,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u93 Z1070 93),(R (R Z5089 u14 14) u78 78),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1814 u103 103),Z6522,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2591 49),(R (R Z7515 u44 44) u108 108),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z349 u103 103),Z4016,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1215,(R Z5208 u79 79),Z1215,Z1215⟩,⟨Z1969,(R Z6747 u64 64),Z1969,Z1969⟩,⟨(R u56 Z2856 56),(R (R Z7660 u44 44) u108 108),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨Z512,Z4382,Z512,Z512⟩,⟨Z1394,Z5623,Z1394,Z1394⟩,⟨(R Z2159 u44 44),(R (R Z6964 u44 44) u108 108),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z3158,(R (R Z7769 u44 44) u108 108),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3563,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z928,(R (R Z4908 u14 14) u78 78),Z928,Z928⟩,⟨(R u16 Z1623 16),Z6258,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R Z2485 u80 80),Z7249,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨Z185,Z3762,Z185,Z185⟩,⟨Z1118,(R (R Z5109 u14 14) u78 78),Z1118,Z1118⟩,⟨Z1845,Z6586,Z1845,Z1845⟩,⟨(R u84 Z2670 84),(R (R Z7550 u44 44) u108 108),(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨Z365,(R (R Z4132 u14 14) u78 78),Z365,Z365⟩,⟨Z1254,(R Z5253 u79 79),Z1254,Z1254⟩,⟨Z1996,Z6821,Z1996,Z1996⟩,⟨Z2946,Z7678,Z2946,Z2946⟩⟩,⟨⟨(R Z560 u79 79),Z4595,(R Z560 u79 79),(R Z560 u79 79)⟩,⟨(R u60 Z1420 60),Z5845,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R Z2211 u44 44),(R (R Z7019 u44 44) u108 108),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u127 Z3246 127),(R Z7795 u64 64),(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3616,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z980,(R Z4931 u79 79),Z980,Z980⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6390,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2516 113),Z7314,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z266,Z3831,Z266,Z266⟩,⟨Z1147,(R (R Z5131 u14 14) u78 78),Z1147,Z1147⟩,⟨Z1871,(R (R Z6634 u44 44) u108 108),Z1871,Z1871⟩,⟨(R u56 Z2750 56),Z7592,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R Z400 u80 80),(R (R Z4156 u14 14) u78 78),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1323,(R Z5423 u103 103),Z1323,Z1323⟩,⟨(R u56 Z2040 56),(R Z6855 u64 64),(R u56 Z2040 56),(R u56 Z2040 56)⟩,⟨(R Z2993 u124 124),Z7710,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z594,(R (R Z4756 u14 14) u78 78),Z594,Z594⟩,⟨(R u29 Z1468 29),Z6006,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2299 45),Z7086,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3325,(R (R Z7819 u44 44) u108 108),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3654,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u84 Z1031 84),Z5027,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1756,Z6458,Z1756,Z1756⟩,⟨(R u113 Z2552 113),(R (R (R Z7382 u44 44) u64 64) u108 108),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z299 u78 78),Z3875,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1184,(R (R Z5155 u14 14) u78 78),Z1184,Z1184⟩,⟨Z1947,(R Z6686 u64 64),Z1947,Z1947⟩,⟨(R u56 Z2790 56),Z7623,(R u56 Z2790 56),(R u56 Z2790 56)⟩⟩,⟨⟨Z469,(R Z4196 u79 79),Z469,Z469⟩,⟨Z1355,Z5479,Z1355,Z1355⟩,⟨(R (R Z2081 u103 103) u120 120),Z6874,(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨(R u127 Z3043 127),Z7743,(R u127 Z3043 127),(R u127 Z3043 127)⟩⟩,⟨⟨(R u16 Z783 16),(R Z4782 u79 79),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u93 Z1494 93),Z6086,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2326 109),Z7132,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3373⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3503,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z905 u20 20),Z4854,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u29 Z1556 29),Z6186,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2397 45),Z7183,(R u45 Z2397 45),(R u45 Z2397 45)⟩⟩,⟨⟨(R u84 Z173 84),Z3724,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R u93 Z1083 93),(R (R Z5093 u14 14) u78 78),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1819,Z6538,Z1819,Z1819⟩,⟨(R u113 Z2605 113),Z7522,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z353,Z4028,Z353,Z353⟩,⟨(R Z1222 u20 20),(R Z5220 u79 79),(R Z1222 u20 20),(R Z1222 u20 20)⟩,⟨Z1973,(R (R Z6757 u44 44) u108 108),Z1973,Z1973⟩,⟨(R (R u56 Z2864 56) u64 64),Z7664,(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩⟩,⟨⟨Z524,(R Z4392 u103 103),Z524,Z524⟩,⟨Z1403,Z5658,Z1403,Z1403⟩,⟨Z2180,Z6977,Z2180,Z2180⟩,⟨(R Z3182 u64 64),Z7773,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3572,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z954,(R (R Z4912 u14 14) u78 78),Z954,Z954⟩,⟨Z1650,Z6278,Z1650,Z1650⟩,⟨(R u49 Z2497 49),(R (R Z7258 u44 44) u108 108),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3767,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1131,(R (R Z5116 u14 14) u78 78),Z1131,Z1131⟩,⟨Z1851,(R (R Z6602 u44 44) u108 108),Z1851,Z1851⟩,⟨(R u113 Z2708 113),Z7554,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z369,(R (R Z4139 u14 14) u78 78),Z369,Z369⟩,⟨(R u93 Z1286 93),(R Z5263 u79 79),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2001,(R Z6828 u64 64),Z2001,Z2001⟩,⟨(R u60 Z2958 60),Z7689,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R Z564 u79 79),(R (R Z4733 u14 14) u78 78),(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u60 Z1432 60),Z5907,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨Z2231,Z7028,Z2231,Z2231⟩,⟨(R u127 (R Z3260 u125 125) 127),(R (R Z7800 u44 44) u108 108),(R u127 (R Z3260 u125 125) 127),(R u127 (R Z3260 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3620,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1018 84),Z4957,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1723,Z6410,Z1723,Z1723⟩,⟨(R u113 Z2521 113),Z7345,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z276,Z3855,Z276,Z276⟩,⟨Z1154,(R (R Z5138 u14 14) u78 78),Z1154,Z1154⟩,⟨(R u109 Z1906 109),(R (R (R Z6651 u44 44) u64 64) u108 108),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2769,(R Z7604 u64 64),Z2769,Z2769⟩⟩,⟨⟨(R Z404 u80 80),(R (R Z4162 u14 14) u78 78),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1330,Z5436,Z1330,Z1330⟩,⟨(R u56 Z2044 56),Z6859,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z2997,(R (R Z7714 u44 44) u108 108),Z2997,Z2997⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R (R (R Z4760 u14 14) u78 78) u103 103),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u29 Z1476 29),Z6034,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2304 45),Z7091,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3333,(R (R Z7823 u44 44) u108 108),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3674,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u84 Z1035 84),(R (R (R Z5059 u14 14) u78 78) u79 79),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1762,Z6474,Z1762,Z1762⟩,⟨(R u113 Z2556 113),(R (R Z7494 u44 44) u108 108),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z310,Z3879,Z310,Z310⟩,⟨Z1193,(R (R Z5160 u14 14) u78 78),Z1193,Z1193⟩,⟨Z1953,Z6702,Z1953,Z1953⟩,⟨(R u56 Z2797 56),Z7638,(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨Z489,Z4314,Z489,Z489⟩,⟨Z1359,Z5510,Z1359,Z1359⟩,⟨(R u109 Z2110 109),(R Z6882 u64 64),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u60 Z3054 60),(R Z7747 u64 64),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R u16 Z787 16),(R Z4805 u103 103),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u29 Z1501 29),Z6102,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2331 45),(R (R Z7145 u44 44) u108 108),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3385⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3528,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z920 84),(R Z4868 u103 103),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u93 Z1580 93),(R (R Z6206 u44 44) u108 108),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2435,(R (R Z7231 u44 44) u108 108),Z2435,Z2435⟩⟩,⟨⟨(R u84 Z177 84),Z3738,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1099,(R (R Z5097 u14 14) u78 78),Z1099,Z1099⟩,⟨Z1825,Z6554,Z1825,Z1825⟩,⟨(R u113 Z2615 113),(R (R Z7532 u44 44) u108 108),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z357,(R Z4054 u79 79),Z357,Z357⟩,⟨(R u84 Z1232 84),(R Z5229 u79 79),(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨Z1982,(R Z6778 u64 64),Z1982,Z1982⟩,⟨Z2916,(R (R Z7668 u44 44) u108 108),Z2916,Z2916⟩⟩,⟨⟨Z541,(R Z4522 u103 103),Z541,Z541⟩,⟨Z1409,Z5745,Z1409,Z1409⟩,⟨(R Z2185 u108 108),Z6993,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R Z3205 u125 125),(R (R Z7777 u44 44) u108 108),(R Z3205 u125 125),(R Z3205 u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3579,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z960 u20 20),(R (R Z4916 u14 14) u78 78),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R Z1656 u80 80),Z6354,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u113 Z2508 113),(R (R Z7274 u44 44) u108 108),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3803,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1139,(R (R Z5120 u14 14) u78 78),Z1139,Z1139⟩,⟨Z1860,Z6611,Z1860,Z1860⟩,⟨(R u113 Z2726 113),Z7558,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u16 Z373 16),(R (R Z4146 u14 14) u78 78),(R u16 Z373 16),(R u16 Z373 16)⟩,⟨(R u93 Z1299 93),(R Z5283 u79 79),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2032,Z6840,Z2032,Z2032⟩,⟨Z2965,Z7697,Z2965,Z2965⟩⟩,⟨⟨(R u16 Z570 16),Z4740,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u84 Z1444 84),Z5954,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R Z2236 u108 108),Z7054,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3294 127),Z7804,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3639,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u84 Z1022 84),Z4984,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1734,Z6426,Z1734,Z1734⟩,⟨(R u49 Z2528 49),(R (R Z7363 u44 44) u108 108),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z286,Z3861,Z286,Z286⟩,⟨Z1161,(R (R Z5142 u14 14) u78 78),Z1161,Z1161⟩,⟨Z1925,Z6666,Z1925,Z1925⟩,⟨Z2779,Z7609,Z2779,Z2779⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4169 u14 14) u78 78),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1341,Z5455,Z1341,Z1341⟩,⟨(R u56 Z2050 56),(R (R Z6863 u44 44) u108 108),(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R u60 Z3003 60),Z7724,(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨Z618,(R (R Z4766 u14 14) u78 78),Z618,Z618⟩,⟨(R u93 Z1484 93),Z6054,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2314 109),(R (R Z7100 u44 44) u108 108),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3351,(R (R Z7828 u44 44) u108 108),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3682,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u84 Z1039 84),(R (R (R Z5063 u14 14) u78 78) u79 79),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1788,(R Z6490 u64 64),Z1788,Z1788⟩,⟨(R u49 Z2576 49),Z7503,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z320,(R (R Z3980 u14 14) u78 78),Z320,Z320⟩,⟨Z1198,(R (R (R Z5167 u14 14) u78 78) u103 103),Z1198,Z1198⟩,⟨Z1960,Z6720,Z1960,Z1960⟩,⟨(R u56 Z2841 56),Z7644,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z501,Z4332,Z501,Z501⟩,⟨Z1369,(R Z5564 u103 103),Z1369,Z1369⟩,⟨(R u109 Z2122 109),Z6896,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R (R u60 (R Z3073 u44 44) 60) u64 64),(R (R Z7751 u44 44) u108 108),(R (R u60 (R Z3073 u44 44) 60) u64 64),(R (R u60 (R Z3073 u44 44) 60) u64 64)⟩⟩,⟨⟨(R u16 Z797 16),Z4816,(R u16 Z797 16),(R u16 Z797 16)⟩,⟨(R u29 Z1507 29),Z6122,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2337 45),Z7150,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3464⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3540,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z924 84),Z4887,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u127 (R u93 Z1592 93) 127),Z6242,(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨Z2475,(R (R Z7241 u44 44) u108 108),Z2475,Z2475⟩⟩,⟨⟨(R u84 Z181 84),Z3758,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1110,(R (R Z5105 u14 14) u78 78),Z1110,Z1110⟩,⟨Z1834,Z6570,Z1834,Z1834⟩,⟨(R u60 (R u56 Z2633 56) 60),(R (R Z7546 u44 44) u108 108),(R u60 (R u56 Z2633 56) 60),(R u60 (R u56 Z2633 56) 60)⟩⟩,⟨⟨(R u16 Z361 16),(R (R (R Z4122 u14 14) u78 78) u79 79),(R u16 Z361 16),(R u16 Z361 16)⟩,⟨(R u84 Z1239 84),(R (R Z5239 u79 79) u103 103),(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨Z1989,(R (R Z6811 u44 44) u108 108),Z1989,Z1989⟩,⟨(R u113 Z2933 113),(R (R (R Z7672 u44 44) u64 64) u108 108),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z548,(R Z4560 u103 103),Z548,Z548⟩,⟨Z1413,Z5796,Z1413,Z1413⟩,⟨Z2189,(R (R Z7009 u44 44) u108 108),Z2189,Z2189⟩,⟨(R u127 Z3242 127),(R (R (R Z7781 u44 44) u64 64) u108 108),(R u127 Z3242 127),(R u127 Z3242 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3596,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z970 84),(R Z4927 u79 79),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6374 u44 44) u108 108),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2512 113),Z7308,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z244,Z3826,Z244,Z244⟩,⟨Z1143,(R (R Z5127 u14 14) u78 78),Z1143,Z1143⟩,⟨Z1867,(R Z6626 u64 64),Z1867,Z1867⟩,⟨(R u56 Z2746 56),(R (R Z7571 u44 44) u108 108),(R u56 Z2746 56),(R u56 Z2746 56)⟩⟩,⟨⟨Z389,(R (R Z4151 u14 14) u78 78),Z389,Z389⟩,⟨Z1311,(R Z5298 u79 79),Z1311,Z1311⟩,⟨(R u56 Z2036 56),(R Z6847 u64 64),(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨Z2989,(R (R Z7705 u44 44) u108 108),Z2989,Z2989⟩⟩,⟨⟨(R u16 Z577 16),(R (R (R Z4751 u14 14) u78 78) u79 79),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1451,Z5990,Z1451,Z1451⟩,⟨(R Z2240 u108 108),Z7082,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3317,(R Z7811 u64 64),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3645,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u84 Z1027 84),(R Z5004 u103 103),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1749,Z6442,Z1749,Z1749⟩,⟨(R u49 Z2532 49),(R (R Z7377 u44 44) u108 108),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z295 u78 78),Z3866,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1170,(R (R (R Z5149 u14 14) u78 78) u103 103),Z1170,Z1170⟩,⟨Z1940,Z6675,Z1940,Z1940⟩,⟨(R Z2783 u120 120),(R (R Z7613 u44 44) u108 108),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4182 u14 14) u78 78),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1349,Z5464,Z1349,Z1349⟩,⟨Z2074,(R (R Z6867 u44 44) u108 108),Z2074,Z2074⟩,⟨(R Z3025 u63 63),Z7738,(R Z3025 u63 63),(R Z3025 u63 63)⟩⟩,⟨⟨(R u16 Z729 16),(R Z4773 u79 79),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u93 Z1489 93),Z6070,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2319 109),Z7120,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3359,(R (R (R Z7832 u44 44) u64 64) u108 108),Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z154,Z3688,Z154,Z154⟩,⟨(R u29 Z1044 29),(R (R (R Z5067 u14 14) u78 78) u79 79),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1800,(R (R Z6506 u44 44) u108 108),Z1800,Z1800⟩,⟨(R u49 Z2587 49),Z7510,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z329,Z3996,Z329,Z329⟩,⟨Z1203,(R (R Z5176 u14 14) u78 78),Z1203,Z1203⟩,⟨Z1965,Z6737,Z1965,Z1965⟩,⟨(R u56 Z2847 56),Z7652,(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨(R Z508 u78 78),(R Z4340 u103 103),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1382,(R Z5600 u103 103),Z1382,Z1382⟩,⟨Z2145,Z6947,Z2145,Z2145⟩,⟨(R (R u60 (R Z3078 u44 44) 60) u64 64),(R Z7758 u64 64),(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4824,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1530 93),Z6138,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2360 109),(R (R Z7154 u44 44) u108 108),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3498,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z883,Z4838,Z883,Z883⟩,⟨Z1553,Z6158,Z1553,Z1553⟩,⟨(R u45 Z2386 45),Z7163,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R Z166 u20 20),Z3719,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u93 Z1076 93),(R (R Z5090 u14 14) u78 78),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1815,Z6526,Z1815,Z1815⟩,⟨(R u113 Z2602 113),Z7516,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R (R Z350 u79 79) u103 103),(R Z4019 u103 103),(R (R Z350 u79 79) u103 103),(R (R Z350 u79 79) u103 103)⟩,⟨(R u56 Z1216 56),(R Z5210 u79 79),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z1970,Z6754,Z1970,Z1970⟩,⟨(R u56 Z2859 56),Z7661,(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨Z518,Z4384,Z518,Z518⟩,⟨Z1396,Z5633,Z1396,Z1396⟩,⟨Z2170,Z6973,Z2170,Z2170⟩,⟨(R Z3179 u64 64),Z7770,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨Z35,Z3564,Z35,Z35⟩,⟨Z934,(R (R Z4909 u14 14) u78 78),Z934,Z934⟩,⟨(R Z1628 u64 64),Z6262,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R (R Z2486 u80 80) u108 108),(R (R Z7250 u44 44) u108 108),(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩⟩,⟨⟨(R u84 Z186 84),Z3763,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1119,(R (R Z5110 u14 14) u78 78),Z1119,Z1119⟩,⟨Z1847,Z6590,Z1847,Z1847⟩,⟨(R (R Z2675 u120 120) u124 124),(R (R (R Z7551 u44 44) u64 64) u108 108),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z366,(R (R Z4134 u14 14) u78 78),Z366,Z366⟩,⟨(R u29 Z1255 29),(R Z5256 u79 79),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1998,(R (R Z6822 u44 44) u108 108),Z1998,Z1998⟩,⟨(R u60 Z2947 60),Z7679,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R Z561 u79 79),Z4616,(R Z561 u79 79),(R Z561 u79 79)⟩,⟨(R u60 Z1423 60),Z5883,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R Z2212 u44 44),(R (R Z7020 u44 44) u108 108),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3254 127),(R (R Z7797 u44 44) u108 108),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3617,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z988,(R Z4932 u79 79),Z988,Z988⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6398 u64 64),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2517 113),(R (R Z7325 u44 44) u108 108),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z268 u14 14),Z3832,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1148,(R (R Z5132 u14 14) u78 78),Z1148,Z1148⟩,⟨(R u45 Z1873 45),(R (R Z6638 u44 44) u108 108),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2754,(R Z7596 u64 64),Z2754,Z2754⟩⟩,⟨⟨(R Z401 u80 80),(R (R (R Z4158 u14 14) u78 78) u103 103),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1327,Z5425,Z1327,Z1327⟩,⟨Z2041,(R (R Z6856 u44 44) u108 108),Z2041,Z2041⟩,⟨(R Z2994 u124 124),(R Z7711 u64 64),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z599,(R (R Z4757 u14 14) u78 78),Z599,Z599⟩,⟨(R u29 Z1470 29),Z6010,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2301 45),(R (R Z7088 u44 44) u108 108),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3327,(R (R Z7820 u44 44) u108 108),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3656,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u84 Z1032 84),(R Z5034 u103 103),(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1759,Z6462,Z1759,Z1759⟩,⟨(R u113 Z2553 113),Z7384,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z300,Z3876,Z300,Z300⟩,⟨Z1186,(R (R (R Z5157 u14 14) u78 78) u103 103),Z1186,Z1186⟩,⟨Z1948,Z6690,Z1948,Z1948⟩,⟨(R u56 Z2791 56),Z7624,(R u56 Z2791 56),(R u56 Z2791 56)⟩⟩,⟨⟨Z473,(R Z4210 u79 79),Z473,Z473⟩,⟨Z1356,Z5492,Z1356,Z1356⟩,⟨(R Z2082 u120 120),Z6875,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u127 Z3044 127),Z7744,(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩,⟨⟨(R u16 Z784 16),Z4799,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u93 Z1496 93),Z6090,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R (R u109 Z2328 109) u125 125),(R Z7136 u64 64),(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,Z3375⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3505,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z906 u20 20),(R Z4860 u103 103),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u29 Z1564 29),Z6194,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2409 109),Z7204,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z174,Z3733,Z174,Z174⟩,⟨(R u93 Z1088 93),(R (R (R Z5094 u14 14) u78 78) u103 103),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1821,(R (R Z6542 u44 44) u108 108),Z1821,Z1821⟩,⟨(R u113 Z2612 113),(R (R Z7524 u44 44) u108 108),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z354,(R (R Z4050 u14 14) u78 78),Z354,Z354⟩,⟨(R u84 Z1228 84),(R Z5223 u79 79),(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z1974,Z6759,Z1974,Z1974⟩,⟨(R (R u56 Z2865 56) u64 64),Z7665,(R (R u56 Z2865 56) u64 64),(R (R u56 Z2865 56) u64 64)⟩⟩,⟨⟨Z528,Z4436,Z528,Z528⟩,⟨Z1406,Z5693,Z1406,Z1406⟩,⟨Z2182,Z6982,Z2182,Z2182⟩,⟨Z3183,Z7774,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3574,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z957 u20 20),(R (R (R Z4913 u14 14) u78 78) u103 103),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R Z1653 u80 80),Z6282,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u49 Z2505 49),Z7269,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z218,Z3769,Z218,Z218⟩,⟨Z1134,(R (R Z5117 u14 14) u78 78),Z1134,Z1134⟩,⟨Z1854,Z6606,Z1854,Z1854⟩,⟨(R u113 Z2713 113),Z7555,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u16 Z370 16),(R (R Z4142 u14 14) u78 78),(R u16 Z370 16),(R u16 Z370 16)⟩,⟨(R u93 Z1287 93),(R (R Z5269 u79 79) u103 103),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2002,Z6831,Z2002,Z2002⟩,⟨(R u60 Z2959 60),(R (R Z7690 u44 44) u108 108),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z565,(R Z4734 u79 79),Z565,Z565⟩,⟨Z1440,Z5915,Z1440,Z1440⟩,⟨Z2232,(R Z7030 u64 64),Z2232,Z2232⟩,⟨(R u127 (R Z3261 u125 125) 127),(R (R Z7801 u44 44) u108 108),(R u127 (R Z3261 u125 125) 127),(R u127 (R Z3261 u125 125) 127)⟩⟩⟩,⟨⟨⟨Z87,Z3632,Z87,Z87⟩,⟨(R u84 Z1019 84),Z4964,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1726,Z6414,Z1726,Z1726⟩,⟨Z2522,(R (R Z7346 u44 44) u108 108),Z2522,Z2522⟩⟩,⟨⟨Z277,Z3858,Z277,Z277⟩,⟨Z1155,(R (R Z5139 u14 14) u78 78),Z1155,Z1155⟩,⟨(R u109 Z1917 109),Z6654,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2770,(R (R Z7605 u44 44) u108 108),Z2770,Z2770⟩⟩,⟨⟨(R Z405 u80 80),(R (R Z4163 u14 14) u78 78),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1333,Z5441,Z1333,Z1333⟩,⟨(R u56 Z2046 56),Z6860,(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R Z2998 u124 124),(R (R Z7715 u44 44) u108 108),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R (R Z4761 u14 14) u78 78),(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u29 Z1477 29),Z6038,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2305 45),Z7093,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3335,(R (R Z7824 u44 44) u108 108),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3675,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u84 Z1036 84),(R (R (R Z5060 u14 14) u78 78) u79 79),(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1763,Z6478,Z1763,Z1763⟩,⟨(R u113 Z2557 113),Z7495,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z315,Z3881,Z315,Z315⟩,⟨Z1195,(R (R Z5163 u14 14) u78 78),Z1195,Z1195⟩,⟨Z1954,(R Z6706 u64 64),Z1954,Z1954⟩,⟨(R u127 Z2828 127),Z7639,(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨Z495,Z4316,Z495,Z495⟩,⟨Z1360,(R Z5524 u103 103),Z1360,Z1360⟩,⟨(R u109 Z2115 109),Z6887,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u60 Z3056 60),(R (R Z7748 u44 44) u108 108),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R u16 Z794 16),Z4811,(R u16 Z794 16),(R u16 Z794 16)⟩,⟨(R u29 Z1502 29),Z6106,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2332 45),Z7147,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3460⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3531,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z921 84),Z4874,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u93 Z1581 93),Z6214,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u16 Z2450 16),Z7233,(R u16 Z2450 16),(R u16 Z2450 16)⟩⟩,⟨⟨Z178,Z3739,Z178,Z178⟩,⟨Z1101,(R (R Z5100 u14 14) u78 78),Z1101,Z1101⟩,⟨Z1828,Z6558,Z1828,Z1828⟩,⟨(R u113 Z2616 113),Z7533,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u16 Z358 16),Z4070,(R u16 Z358 16),(R u16 Z358 16)⟩,⟨(R u84 Z1233 84),(R Z5230 u79 79),(R u84 Z1233 84),(R u84 Z1233 84)⟩,⟨Z1983,(R (R Z6799 u44 44) u108 108),Z1983,Z1983⟩,⟨(R u113 Z2921 113),(R (R Z7669 u44 44) u108 108),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z542,Z4532,Z542,Z542⟩,⟨Z1410,Z5754,Z1410,Z1410⟩,⟨(R Z2186 u108 108),(R (R Z6994 u44 44) u108 108),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R Z3207 u125 125),(R (R Z7778 u44 44) u108 108),(R Z3207 u125 125),(R Z3207 u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3589,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z967 84),(R (R Z4919 u14 14) u78 78),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R Z1657 u80 80),Z6358,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u113 Z2509 113),(R (R Z7275 u44 44) u108 108),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3806,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1140,(R (R Z5121 u14 14) u78 78),Z1140,Z1140⟩,⟨Z1863,Z6614,Z1863,Z1863⟩,⟨(R Z2731 u125 125),(R Z7565 u64 64),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z380,(R (R Z4147 u14 14) u78 78),Z380,Z380⟩,⟨Z1304,(R (R Z5286 u79 79) u103 103),Z1304,Z1304⟩,⟨(R u56 Z2033 56),(R (R Z6841 u44 44) u108 108),(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨Z2978,(R (R Z7698 u44 44) u108 108),Z2978,Z2978⟩⟩,⟨⟨(R u16 Z571 16),Z4741,(R u16 Z571 16),(R u16 Z571 16)⟩,⟨Z1445,Z5958,Z1445,Z1445⟩,⟨(R Z2237 u108 108),Z7058,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3300 127),Z7805,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3641,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u84 Z1023 84),Z4992,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1735,Z6430,Z1735,Z1735⟩,⟨(R u49 Z2529 49),(R (R Z7370 u44 44) u108 108),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z289,Z3862,Z289,Z289⟩,⟨Z1165,(R (R Z5143 u14 14) u78 78),Z1165,Z1165⟩,⟨Z1931,(R Z6670 u64 64),Z1931,Z1931⟩,⟨Z2780,Z7610,Z2780,Z2780⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4170 u14 14) u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1343,(R Z5456 u103 103),Z1343,Z1343⟩,⟨Z2067,(R (R Z6864 u44 44) u108 108),Z2067,Z2067⟩,⟨(R u60 Z3007 60),(R Z7726 u64 64),(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4769 u79 79),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1485 93),Z6058,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2315 109),Z7110,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3352,(R (R (R Z7829 u44 44) u64 64) u108 108),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3683,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u84 Z1040 84),(R (R (R Z5064 u14 14) u78 78) u79 79),(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨Z1789,Z6494,Z1789,Z1789⟩,⟨(R u49 Z2578 49),(R (R Z7505 u44 44) u108 108),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z321,Z3990,Z321,Z321⟩,⟨Z1199,(R (R (R Z5170 u14 14) u78 78) u103 103),Z1199,Z1199⟩,⟨Z1962,Z6723,Z1962,Z1962⟩,⟨(R u56 Z2843 56),(R (R Z7645 u44 44) u108 108),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z505,Z4334,Z505,Z505⟩,⟨Z1374,Z5570,Z1374,Z1374⟩,⟨(R u109 Z2128 109),Z6914,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R (R u60 Z3074 60) u64 64),(R (R Z7752 u44 44) u108 108),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨(R u16 Z802 16),Z4817,(R u16 Z802 16),(R u16 Z802 16)⟩,⟨(R u29 Z1509 29),Z6126,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2356 109),(R Z7151 u64 64),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3465⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3542,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z925 84),(R (R (R Z4904 u14 14) u78 78) u79 79),(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R u127 (R u93 Z1594 93) 127),Z6246,(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R Z2482 u108 108),Z7243,(R Z2482 u108 108),(R Z2482 u108 108)⟩⟩,⟨⟨Z182,Z3759,Z182,Z182⟩,⟨Z1111,(R (R Z5106 u14 14) u78 78),Z1111,Z1111⟩,⟨Z1837,(R (R Z6574 u44 44) u108 108),Z1837,Z1837⟩,⟨(R u60 (R u56 Z2639 56) 60),(R (R Z7547 u44 44) u108 108),(R u60 (R u56 Z2639 56) 60),(R u60 (R u56 Z2639 56) 60)⟩⟩,⟨⟨(R u16 Z362 16),(R (R (R Z4123 u14 14) u78 78) u79 79),(R u16 Z362 16),(R u16 Z362 16)⟩,⟨Z1241,(R Z5240 u79 79),Z1241,Z1241⟩,⟨Z1990,Z6813,Z1990,Z1990⟩,⟨(R u113 Z2934 113),Z7673,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z554,(R Z4590 u103 103),Z554,Z554⟩,⟨Z1414,Z5809,Z1414,Z1414⟩,⟨Z2204,Z7011,Z2204,Z2204⟩,⟨(R u127 Z3243 127),(R Z7786 u64 64),(R u127 Z3243 127),(R u127 Z3243 127)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3613,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z971 84),(R Z4928 u79 79),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6378,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2513 113),Z7309,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z247,Z3827,Z247,Z247⟩,⟨Z1144,(R (R Z5128 u14 14) u78 78),Z1144,Z1144⟩,⟨(R Z1868 u108 108),(R (R Z6629 u44 44) u108 108),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u56 Z2747 56),Z7580,(R u56 Z2747 56),(R u56 Z2747 56)⟩⟩,⟨⟨Z391,(R (R Z4152 u14 14) u78 78),Z391,Z391⟩,⟨Z1316,(R Z5301 u79 79),Z1316,Z1316⟩,⟨Z2037,Z6848,Z2037,Z2037⟩,⟨Z2990,Z7707,Z2990,Z2990⟩⟩,⟨⟨Z579,(R (R Z4753 u14 14) u78 78),Z579,Z579⟩,⟨(R u84 Z1453 84),Z5994,(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨Z2241,Z7083,Z2241,Z2241⟩,⟨Z3318,(R Z7814 u64 64),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3649,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u84 Z1028 84),(R Z5013 u103 103),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1751,(R Z6446 u64 64),Z1751,Z1751⟩,⟨(R u113 Z2549 113),(R (R Z7378 u44 44) u108 108),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z296,Z3868,Z296,Z296⟩,⟨Z1172,(R (R Z5150 u14 14) u78 78),Z1172,Z1172⟩,⟨Z1943,Z6678,Z1943,Z1943⟩,⟨(R Z2784 u120 120),(R (R Z7614 u44 44) u108 108),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z455,(R (R Z4183 u14 14) u78 78),Z455,Z455⟩,⟨Z1350,Z5474,Z1350,Z1350⟩,⟨(R (R Z2077 u103 103) u120 120),(R (R (R Z6868 u44 44) u64 64) u108 108),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R u127 Z3037 127),(R Z7740 u64 64),(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩,⟨⟨(R u16 Z732 16),(R Z4774 u79 79),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R u93 Z1490 93),(R (R Z6074 u44 44) u108 108),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2321 109),(R (R Z7121 u44 44) u108 108),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3368,Z7833,Z3368,Z3368⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3708,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u29 Z1051 29),(R (R (R Z5068 u14 14) u78 78) u79 79),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1811,Z6514,Z1811,Z1811⟩,⟨(R u49 Z2588 49),(R Z7511 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z332,Z4012,Z332,Z332⟩,⟨(R u56 Z1205 56),(R (R Z5178 u14 14) u78 78),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z1966,(R (R Z6741 u44 44) u108 108),Z1966,Z1966⟩,⟨(R u56 Z2850 56),(R (R Z7653 u44 44) u108 108),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨Z509,Z4362,Z509,Z509⟩,⟨Z1383,Z5601,Z1383,Z1383⟩,⟨Z2154,Z6948,Z2154,Z2154⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7760,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4827,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1531 93),(R (R Z6142 u44 44) u108 108),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2361 109),(R (R Z7155 u44 44) u108 108),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3500,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z900,Z4840,Z900,Z900⟩,⟨(R u29 Z1554 29),(R Z6166 u64 64),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2393 45),(R Z7166 u64 64),(R u45 Z2393 45),(R u45 Z2393 45)⟩⟩,⟨⟨(R Z167 u20 20),Z3721,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R u93 Z1077 93),(R (R Z5091 u14 14) u78 78),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1817 u103 103),(R Z6530 u64 64),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2603 113),Z7517,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R (R Z351 u79 79) u103 103),(R Z4020 u103 103),(R (R Z351 u79 79) u103 103),(R (R Z351 u79 79) u103 103)⟩,⟨(R u56 Z1217 56),(R Z5211 u79 79),(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨Z1971,Z6755,Z1971,Z1971⟩,⟨(R (R u56 Z2861 56) u64 64),Z7662,(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨Z519,Z4388,Z519,Z519⟩,⟨Z1400,Z5636,Z1400,Z1400⟩,⟨Z2171,Z6974,Z2171,Z2171⟩,⟨(R Z3180 u64 64),Z7771,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3566,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z936,(R (R Z4910 u14 14) u78 78),Z936,Z936⟩,⟨Z1645,(R (R Z6266 u44 44) u108 108),Z1645,Z1645⟩,⟨(R (R Z2487 u80 80) u108 108),Z7254,(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩⟩,⟨⟨(R u84 Z187 84),Z3764,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1121,(R (R Z5113 u14 14) u78 78),Z1121,Z1121⟩,⟨Z1848,Z6594,Z1848,Z1848⟩,⟨(R u49 Z2682 49),Z7552,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u16 Z367 16),(R (R Z4136 u14 14) u78 78),(R u16 Z367 16),(R u16 Z367 16)⟩,⟨(R u29 Z1267 29),(R Z5259 u79 79),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z1999,Z6824,Z1999,Z1999⟩,⟨(R u60 Z2949 60),(R Z7681 u64 64),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨Z562,(R Z4630 u103 103),Z562,Z562⟩,⟨(R u60 Z1426 60),Z5899,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2229,(R (R (R Z7021 u44 44) u64 64) u108 108),Z2229,Z2229⟩,⟨(R u127 (R Z3258 u125 125) 127),(R (R Z7798 u44 44) u108 108),(R u127 (R Z3258 u125 125) 127),(R u127 (R Z3258 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3618,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z1016 84),(R Z4935 u79 79),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6402,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2518 113),(R (R Z7336 u44 44) u108 108),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z269 u14 14),Z3835,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1149,(R (R Z5133 u14 14) u78 78),Z1149,Z1149⟩,⟨(R u45 Z1886 45),(R (R Z6642 u44 44) u108 108),(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨Z2759,Z7597,Z2759,Z2759⟩⟩,⟨⟨Z402,(R (R (R Z4159 u14 14) u78 78) u103 103),Z402,Z402⟩,⟨Z1328,Z5432,Z1328,Z1328⟩,⟨(R u56 Z2042 56),Z6857,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R Z2995 u124 124),(R (R Z7712 u44 44) u108 108),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z605,(R (R Z4758 u14 14) u78 78),Z605,Z605⟩,⟨(R u29 Z1473 29),Z6014,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2302 45),Z7089,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3328,(R (R Z7821 u44 44) u108 108),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3671,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u84 Z1033 84),Z5042,(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1760,(R (R Z6466 u44 44) u108 108),Z1760,Z1760⟩,⟨(R u113 Z2554 113),Z7489,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z308,Z3877,Z308,Z308⟩,⟨Z1187,(R (R Z5158 u14 14) u78 78),Z1187,Z1187⟩,⟨Z1950,Z6694,Z1950,Z1950⟩,⟨(R u56 Z2793 56),Z7635,(R u56 Z2793 56),(R u56 Z2793 56)⟩⟩,⟨⟨Z475,(R (R Z4222 u79 79) u103 103),Z475,Z475⟩,⟨Z1357,Z5497,Z1357,Z1357⟩,⟨Z2083,(R Z6877 u64 64),Z2083,Z2083⟩,⟨Z3045,Z7745,Z3045,Z3045⟩⟩,⟨⟨(R u16 Z785 16),Z4802,(R u16 Z785 16),(R u16 Z785 16)⟩,⟨(R (R u93 Z1499 93) u125 125),Z6094,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2329,(R (R Z7138 u44 44) u108 108),Z2329,Z2329⟩,Z3382⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3506,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z907 u20 20),Z4862,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u29 Z1565 29),Z6198,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u127 (R u109 Z2411 109) 127),Z7209,(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩⟩,⟨⟨(R u84 Z175 84),Z3735,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1095,(R (R Z5095 u14 14) u78 78),Z1095,Z1095⟩,⟨Z1822,Z6546,Z1822,Z1822⟩,⟨(R u113 Z2613 113),Z7525,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u16 Z355 16),(R (R Z4051 u14 14) u78 78),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1229,(R Z5224 u79 79),Z1229,Z1229⟩,⟨Z1975,(R (R Z6772 u44 44) u108 108),Z1975,Z1975⟩,⟨(R (R u56 Z2866 56) u64 64),(R Z7666 u64 64),(R (R u56 Z2866 56) u64 64),(R (R u56 Z2866 56) u64 64)⟩⟩,⟨⟨Z529,Z4516,Z529,Z529⟩,⟨Z1407,(R Z5727 u103 103),Z1407,Z1407⟩,⟨(R Z2183 u108 108),Z6984,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3195,(R Z7775 u64 64),Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3575,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z958 u20 20),(R (R Z4914 u14 14) u78 78),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1654,Z6286,Z1654,Z1654⟩,⟨(R u113 Z2506 113),(R (R Z7272 u44 44) u108 108),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3773,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1137,(R (R Z5118 u14 14) u78 78),Z1137,Z1137⟩,⟨Z1856,Z6609,Z1856,Z1856⟩,⟨(R u113 Z2719 113),(R Z7556 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u16 Z371 16),(R (R Z4143 u14 14) u78 78),(R u16 Z371 16),(R u16 Z371 16)⟩,⟨(R u93 Z1292 93),(R Z5271 u79 79),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2030,(R (R Z6832 u44 44) u108 108),Z2030,Z2030⟩,⟨(R u60 Z2961 60),Z7692,(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨(R u16 Z566 16),Z4737,(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R u84 Z1441 84),Z5935,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨Z2233,(R Z7035 u64 64),Z2233,Z2233⟩,⟨(R u127 (R Z3263 u125 125) 127),(R (R (R Z7802 u44 44) u64 64) u108 108),(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩⟩,⟨⟨⟨Z88,Z3633,Z88,Z88⟩,⟨(R u84 Z1020 84),(R Z4971 u103 103),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1727,Z6418,Z1727,Z1727⟩,⟨(R u49 Z2525 49),(R (R Z7355 u44 44) u108 108),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z283,Z3859,Z283,Z283⟩,⟨Z1158,(R (R (R Z5140 u14 14) u78 78) u103 103),Z1158,Z1158⟩,⟨(R Z1920 u103 103),Z6658,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2777,Z7607,Z2777,Z2777⟩⟩,⟨⟨Z406,(R (R Z4166 u14 14) u78 78),Z406,Z406⟩,⟨Z1335,Z5447,Z1335,Z1335⟩,⟨(R u56 Z2047 56),Z6861,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z2999,(R (R Z7716 u44 44) u108 108),Z2999,Z2999⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R (R Z4762 u14 14) u78 78),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u29 Z1481 29),Z6046,(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨(R u45 Z2312 45),Z7097,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3339,(R (R Z7825 u44 44) u108 108),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3677,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u84 Z1037 84),(R (R (R Z5061 u14 14) u78 78) u79 79),(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨Z1765,Z6482,Z1765,Z1765⟩,⟨(R u113 Z2558 113),Z7496,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z318,(R (R Z3978 u14 14) u78 78),Z318,Z318⟩,⟨Z1196,(R (R (R Z5165 u14 14) u78 78) u103 103),Z1196,Z1196⟩,⟨Z1956,(R Z6710 u64 64),Z1956,Z1956⟩,⟨(R u127 Z2831 127),Z7640,(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨Z499,Z4318,Z499,Z499⟩,⟨Z1364,(R Z5534 u103 103),Z1364,Z1364⟩,⟨(R u109 Z2116 109),Z6890,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u60 Z3061 60),(R (R Z7749 u44 44) u108 108),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R u16 Z795 16),Z4814,(R u16 Z795 16),(R u16 Z795 16)⟩,⟨(R u29 Z1504 29),Z6114,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2334 45),Z7148,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3462⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3536,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z922 84),(R Z4876 u103 103),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u127 (R u93 Z1583 93) 127),Z6218,(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R (R Z2456 u44 44) u64 64),Z7235,(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩⟩,⟨⟨(R u84 Z179 84),Z3741,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1107,(R (R Z5102 u14 14) u78 78),Z1107,Z1107⟩,⟨Z1830,Z6562,Z1830,Z1830⟩,⟨(R u113 Z2617 113),(R Z7538 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z359,Z4100,Z359,Z359⟩,⟨Z1235,(R Z5233 u79 79),Z1235,Z1235⟩,⟨Z1984,(R Z6805 u64 64),Z1984,Z1984⟩,⟨(R u113 Z2927 113),(R (R Z7670 u44 44) u108 108),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z546,Z4546,Z546,Z546⟩,⟨Z1411,(R Z5762 u103 103),Z1411,Z1411⟩,⟨Z2187,Z7001,Z2187,Z2187⟩,⟨(R Z3208 u125 125),(R (R Z7779 u44 44) u108 108),(R Z3208 u125 125),(R Z3208 u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3591,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z968 84),(R Z4923 u79 79),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R Z1658 u80 80),Z6362,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u113 Z2510 113),(R Z7291 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3813,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1141,(R (R Z5122 u14 14) u78 78),Z1141,Z1141⟩,⟨(R Z1865 u108 108),Z6618,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2734,Z7568,Z2734,Z2734⟩⟩,⟨⟨Z383,(R (R Z4148 u14 14) u78 78),Z383,Z383⟩,⟨Z1307,(R (R Z5290 u79 79) u103 103),Z1307,Z1307⟩,⟨Z2034,Z6843,Z2034,Z2034⟩,⟨Z2979,Z7703,Z2979,Z2979⟩⟩,⟨⟨Z573,Z4742,Z573,Z573⟩,⟨(R u84 Z1447 84),Z5974,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R Z2238 u108 108),Z7060,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3306,Z7808,Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3642,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u84 Z1024 84),Z4997,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1736,Z6434,Z1736,Z1736⟩,⟨(R u49 Z2530 49),Z7375,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z292,Z3863,Z292,Z292⟩,⟨Z1167,(R (R Z5146 u14 14) u78 78),Z1167,Z1167⟩,⟨Z1936,Z6673,Z1936,Z1936⟩,⟨(R Z2781 u120 120),(R Z7611 u64 64),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4171 u14 14) u78 78),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1347,Z5457,Z1347,Z1347⟩,⟨Z2069,(R (R Z6865 u44 44) u108 108),Z2069,Z2069⟩,⟨(R u60 Z3008 60),Z7733,(R u60 Z3008 60),(R u60 Z3008 60)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4770 u79 79),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1486 93),Z6062,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2317 109),(R (R Z7111 u44 44) u108 108),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3353,(R (R Z7830 u44 44) u108 108),Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z139,Z3684,Z139,Z139⟩,⟨(R u84 Z1041 84),(R (R (R (R Z5065 u14 14) u78 78) u79 79) u103 103),(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨Z1791,Z6498,Z1791,Z1791⟩,⟨(R u49 Z2579 49),Z7506,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z322,Z3992,Z322,Z322⟩,⟨Z1200,(R (R Z5172 u14 14) u78 78),Z1200,Z1200⟩,⟨Z1963,(R (R Z6724 u44 44) u108 108),Z1963,Z1963⟩,⟨(R u56 Z2844 56),Z7647,(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨(R Z506 u78 78),Z4336,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1380,Z5579,Z1380,Z1380⟩,⟨Z2133,(R (R Z6925 u44 44) u108 108),Z2133,Z2133⟩,⟨(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R (R Z7753 u44 44) u64 64) u108 108),(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩⟩,⟨⟨(R u16 (R Z803 u14 14) 16),(R Z4818 u103 103),(R u16 (R Z803 u14 14) 16),(R u16 (R Z803 u14 14) 16)⟩,⟨(R u93 Z1527 93),Z6130,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2357 109),(R (R Z7152 u44 44) u108 108),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3469⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3543,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z926,(R (R Z4906 u14 14) u78 78),Z926,Z926⟩,⟨Z1606,Z6250,Z1606,Z1606⟩,⟨(R (R Z2483 u80 80) u108 108),Z7245,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩⟩,⟨⟨(R u84 Z183 84),Z3760,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1114,(R (R (R Z5107 u14 14) u78 78) u103 103),Z1114,Z1114⟩,⟨(R Z1839 u44 44),Z6578,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u60 (R u56 Z2645 56) 60),(R (R Z7548 u44 44) u108 108),(R u60 (R u56 Z2645 56) 60),(R u60 (R u56 Z2645 56) 60)⟩⟩,⟨⟨Z363,(R (R (R Z4124 u14 14) u78 78) u79 79),Z363,Z363⟩,⟨(R u84 Z1244 84),(R Z5241 u79 79),(R u84 Z1244 84),(R u84 Z1244 84)⟩,⟨Z1994,(R Z6817 u64 64),Z1994,Z1994⟩,⟨(R u113 Z2939 113),Z7674,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z558,(R Z4591 u103 103),Z558,Z558⟩,⟨Z1416,(R Z5821 u103 103),Z1416,Z1416⟩,⟨Z2209,(R (R Z7016 u44 44) u108 108),Z2209,Z2209⟩,⟨(R u127 Z3244 127),(R Z7790 u64 64),(R u127 Z3244 127),(R u127 Z3244 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3614,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z972 84),(R (R Z4929 u79 79) u103 103),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6382,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2514 113),Z7311,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z257,Z3829,Z257,Z257⟩,⟨Z1145,(R (R Z5129 u14 14) u78 78),Z1145,Z1145⟩,⟨(R Z1869 u108 108),(R (R Z6630 u44 44) u108 108),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u56 Z2748 56),Z7589,(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨Z392,(R (R Z4154 u14 14) u78 78),Z392,Z392⟩,⟨Z1321,Z5420,Z1321,Z1321⟩,⟨(R u56 Z2038 56),(R (R Z6849 u44 44) u108 108),(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨Z2991,Z7708,Z2991,Z2991⟩⟩,⟨⟨(R u16 Z582 16),(R (R Z4754 u14 14) u78 78),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u84 Z1456 84),Z5998,(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u45 Z2297 45),Z7084,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3319,(R Z7816 u64 64),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3651,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u84 Z1029 84),(R Z5021 u103 103),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1753,Z6450,Z1753,Z1753⟩,⟨(R u113 Z2550 113),(R (R Z7379 u44 44) u108 108),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z297 u78 78),Z3873,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1174,(R (R Z5151 u14 14) u78 78),Z1174,Z1174⟩,⟨Z1945,Z6679,Z1945,Z1945⟩,⟨(R Z2786 u120 120),(R (R Z7615 u44 44) u108 108),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z459,(R (R Z4184 u14 14) u78 78),Z459,Z459⟩,⟨Z1353,Z5475,Z1353,Z1353⟩,⟨(R (R Z2079 u103 103) u120 120),Z6869,(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,⟨(R u127 Z3038 127),(R (R Z7741 u44 44) u108 108),(R u127 Z3038 127),(R u127 Z3038 127)⟩⟩,⟨⟨Z750,(R Z4775 u79 79),Z750,Z750⟩,⟨(R u93 Z1491 93),Z6078,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2322 109),Z7129,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3370,Z7834,Z3370,Z3370⟩⟩⟩,⟨⟨⟨Z163,Z3710,Z163,Z163⟩,⟨(R u29 Z1056 29),(R (R (R Z5071 u14 14) u78 78) u79 79),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R Z1812 u103 103),Z6515,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2589 49),Z7512,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R Z347 u79 79),Z4013,(R Z347 u79 79),(R Z347 u79 79)⟩,⟨(R u56 Z1210 56),(R (R Z5181 u14 14) u78 78),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z1967,Z6743,Z1967,Z1967⟩,⟨(R u56 Z2852 56),Z7655,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R Z510 u78 78),Z4364,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1384,Z5603,Z1384,Z1384⟩,⟨Z2156,Z6950,Z2156,Z2156⟩,⟨(R u45 (R u29 Z3124 29) 45),(R Z7765 u64 64),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4830 u103 103),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1533 93),Z6146,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2363 109),(R (R Z7156 u44 44) u108 108),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3491⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33796 ok33796)
