import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s27704 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3252619) (lf 57349) (lf 57349)) (node (lf 1417261) (lf 112162400469046) (lf 1417261) (lf 1417261)) (node (lf 16040681615) (lf 1107993270875504708) (lf 16040681615) (lf 16040681615)) (node (lf 13503521126143666995246) (lf 129755526299716) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 9740205138888510980100) (lf 13423370312) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 64325255864357) (lf 123151745450014) (lf 64325255864357) (lf 64325255864357)) (node (lf 6510288981) (lf 107756703318024) (lf 6510288981) (lf 6510288981)) (lf 69826975031351)) (node (node (lf 14161207443) (lf 1144046257687216240) (lf 14161207443) (lf 14161207443)) (node (lf 1564861) (lf 1144024264971288648) (lf 1564861) (lf 1564861)) (node (lf 1843297) (lf 129751902421006) (lf 1843297) (lf 1843297)) (lf 141304224686305)) (node (node (lf 972878684850667668) (lf 9297933715856727310360) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 8412634141899923931268) (lf 882790749048438804) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7986798631) (lf 134151425392676) (lf 7986798631) (lf 7986798631)) (lf 3359035))) (node (node (node (lf 1204359) (lf 3359103) (lf 1204359) (lf 1204359)) (node (lf 1062952877763674276) (lf 123158993305676) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 48933972254741) (lf 16846094424) (lf 48933972254741) (lf 48933972254741)) (node (lf 62129856946281) (lf 135253218738246) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 112709673787531) (lf 16913031292) (lf 112709673787531) (lf 112709673787531)) (node (lf 9002839869819446395028) (lf 8264952087519248678956) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 778333) (lf 1062957271447273480) (lf 778333) (lf 778333)) (lf 7852597337)) (node (node (lf 1237015) (lf 139647641436176) (lf 1237015) (lf 1237015)) (node (lf 1548349) (lf 101165472088072) (lf 1548349) (lf 1548349)) (node (lf 843843) (lf 9002839851673342902292) (lf 843843) (lf 843843)) (lf 3260681)) (node (node (lf 303139) (lf 9298077831044803428376) (lf 303139) (lf 303139)) (node (lf 48933166964805) (lf 828752501791981604) (lf 48933166964805) (lf 48933166964805)) (node (lf 13282160193960349040712) (lf 17181229094) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3424585))) (node (node (node (lf 2483200005) (lf 963877532305375248) (lf 2483200005) (lf 2483200005)) (node (lf 96218744414351) (lf 138554572243056) (lf 96218744414351) (lf 96218744414351)) (node (lf 103367511405016791359471638) (lf 1071984265065775208) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 140753663541480) (lf 135255500439656) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 81604190059559036492267526) (lf 810742501865848876) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 135802102669479) (lf 7896107279136445759534) (lf 135802102669479) (lf 135802102669479)) (node (lf 1827019) (lf 1062968266563715080) (lf 1827019) (lf 1827019)) (lf 2072701)) (node (node (lf 118209782145159) (lf 9371846788543219826704) (lf 118209782145159) (lf 118209782145159)) (node (lf 8523341855) (lf 85221546786828) (lf 8523341855) (lf 8523341855)) (node (lf 1990819) (lf 9076536757075279380502) (lf 1990819) (lf 1990819)) (lf 3244321)) (node (node (lf 15369412773) (lf 16912449566) (lf 15369412773) (lf 15369412773)) (node (lf 128107668906181) (lf 891803996086911014) (lf 128107668906181) (lf 128107668906181)) (node (lf 62129722712141) (lf 1107994367903711280) (lf 62129722712141) (lf 62129722712141)) (lf 3440987))) (node (node (node (lf 2617368583) (lf 1335326) (lf 2617368583) (lf 2617368583)) (node (lf 1369155862660497424) (lf 98961684070430) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 8191327264458147414166) (lf 9932275720) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 7852564533) (lf 1153055660864077932) (lf 7852564533) (lf 7852564533))) (node (node (lf 3288473615) (lf 1080971124630487086) (lf 3288473615) (lf 3288473615)) (node (lf 1405154423445291032) (lf 8265105214304626065460) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 15101305037) (lf 108861046964236) (lf 15101305037) (lf 15101305037)) (lf 14093884496544902529118)) (node (node (lf 48929945346057) (lf 123155503644696) (lf 48929945346057) (lf 48929945346057)) (node (lf 581699) (lf 747682759824424974) (lf 581699) (lf 581699)) (node (lf 15638241445) (lf 130851950936086) (lf 15638241445) (lf 15638241445)) (lf 3359023)) (node (node (lf 15637733541) (lf 112161863598126) (lf 15637733541) (lf 15637733541)) (node (lf 12249124504285601153036) (lf 138005084799024) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 139104127393965) (lf 108863999754296) (lf 139104127393965) (lf 139104127393965)) (lf 3309929)))) (node (node (node (node (lf 548869) (lf 3449251) (lf 548869) (lf 548869)) (node (lf 59926672416805) (lf 131953610063926) (lf 59926672416805) (lf 59926672416805)) (node (lf 130856783528134) (lf 16845946950) (lf 130856783528134) (lf 130856783528134)) (node (lf 16175194343) (lf 17181474884) (lf 16175194343) (lf 16175194343))) (node (node (lf 1006739467) (lf 1335380) (lf 1006739467) (lf 1006739467)) (node (lf 93091568025198314593337364) (lf 1008923970718318622) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6510288969) (lf 127550328537096) (lf 6510288969) (lf 6510288969)) (lf 140204310323415)) (node (node (lf 46732801155093) (lf 9663922192) (lf 46732801155093) (lf 46732801155093)) (node (lf 2056381) (lf 9372026965513663807564) (lf 2056381) (lf 2056381)) (node (lf 141302345474265) (lf 7969669061156398088212) (lf 141302345474265) (lf 141302345474265)) (lf 1157564759124345056)) (node (node (lf 221203) (lf 7379508360984463310872) (lf 221203) (lf 221203)) (node (lf 12027736550504451858498) (lf 738675561106538518) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 15638257863) (lf 1153055656032239652) (lf 15638257863) (lf 15638257863)) (lf 3350935))) (node (node (node (lf 1335435) (lf 3473791) (lf 1335435) (lf 1335435)) (node (lf 1062952877763625100) (lf 14362001492) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 102762089264516544363790356) (lf 16846258284) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1657386792662171752) (lf 8781623065464292442182) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 112711552868493) (lf 17047249022) (lf 112711552868493) (lf 112711552868493)) (node (lf 31339772796951) (lf 7527091331768779194412) (lf 31339772796951) (lf 31339772796951)) (node (lf 778315) (lf 972886377069330440) (lf 778315) (lf 778315)) (lf 1693418338862825528)) (node (node (lf 47832447000599) (lf 1134986279256309776) (lf 47832447000599) (lf 47832447000599)) (node (lf 1548469) (lf 2056200) (lf 1548469) (lf 1548469)) (node (lf 1925349) (lf 9002893894868871446548) (lf 1925349) (lf 1925349)) (lf 3244301)) (node (node (lf 1400995) (lf 1134990677303263256) (lf 1400995) (lf 1400995)) (node (lf 48933166964745) (lf 11007123492) (lf 48933166964745) (lf 48933166964745)) (node (lf 16175145161) (lf 12348489776) (lf 16175145161) (lf 16175145161)) (lf 3440973))) (node (node (node (lf 11074117765) (lf 10939990040) (lf 11074117765) (lf 11074117765)) (node (lf 131403384938639) (lf 819749693805658142) (lf 131403384938639) (lf 131403384938639)) (node (lf 119311441748119) (lf 1130537662727225452) (lf 119311441748119) (lf 119311441748119)) (node (lf 111830139851395719213236274) (lf 135255768875116) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 96216999387271) (lf 918841537910636588) (lf 96216999387271) (lf 96216999387271)) (node (lf 135801968320663) (lf 8855355985369596788782) (lf 135801968320663) (lf 135801968320663)) (node (lf 2056403) (lf 140753998102536) (lf 2056403) (lf 2056403)) (lf 14020088513050138345532)) (node (node (lf 7896026202252887867526) (lf 1134986279256752144) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12819292335) (lf 10403020812) (lf 12819292335) (lf 12819292335)) (node (lf 7852597349) (lf 10066722838) (lf 7852597349) (lf 7852597349)) (lf 3260709)) (node (node (lf 1368103) (lf 100067101294636) (lf 1368103) (lf 1368103)) (node (lf 127557845983428) (lf 1044926383417786406) (lf 127557845983428) (lf 127557845983428)) (node (lf 68727060930605) (lf 15972810800) (lf 68727060930605) (lf 68727060930605)) (lf 3375457))) (node (node (node (lf 4765048839) (lf 11543273516) (lf 4765048839) (lf 4765048839)) (node (lf 3557187603) (lf 1135006070465789982) (lf 3557187603) (lf 3557187603)) (node (lf 9076798001593970114710) (lf 747680004065902600) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 1135041812513980596)) (node (node (lf 3288473609) (lf 1008905283517022260) (lf 3288473609) (lf 3288473609)) (node (lf 12416639129) (lf 9372080995515052818484) (lf 12416639129) (lf 12416639129)) (node (lf 6510338135) (lf 17181016076) (lf 6510338135) (lf 6510338135)) (lf 115457101795695841518534718)) (node (node (lf 31337759285257) (lf 774702701744472088) (lf 31337759285257) (lf 31337759285257)) (node (lf 1630403) (lf 10403037198) (lf 1630403) (lf 1630403)) (node (lf 16443547845) (lf 1153056754604359702) (lf 16443547845) (lf 16443547845)) (lf 3211569)) (node (node (lf 127555698213028) (lf 138550143057966) (lf 127555698213028) (lf 127555698213028)) (node (lf 130306960629957) (lf 1071957876786708536) (lf 130306960629957) (lf 130306960629957)) (node (lf 9298240007368015970476) (lf 134152767569976) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3457387)))) (node (node (node (node (lf 548883) (lf 3219847) (lf 548883) (lf 548883)) (node (lf 90673421238059478307651596) (lf 13422461000) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 130856783495310) (lf 1071965573368102982) (lf 130856783495310) (lf 130856783495310)) (node (lf 17114718443) (lf 1153040265016705092) (lf 17114718443) (lf 17114718443))) (node (node (lf 13624270987) (lf 14362894422) (lf 13624270987) (lf 13624270987)) (node (lf 101716973625493) (lf 1135039055815114782) (lf 101716973625493) (lf 101716973625493)) (node (lf 123709622509721) (lf 17180262408) (lf 123709622509721) (lf 123709622509721)) (lf 1144050111280234678)) (node (node (lf 99516071190675) (lf 100065222246416) (lf 99516071190675) (lf 99516071190675)) (node (lf 2056383) (lf 9371954913417183887446) (lf 2056383) (lf 2056383)) (node (lf 140752589668572) (lf 9002749779680795328532) (lf 140752589668572) (lf 140752589668572)) (lf 3293443)) (node (node (lf 2080563215) (lf 8264961083723387158552) (lf 2080563215) (lf 2080563215)) (node (lf 12027736550504384708614) (lf 10403102742) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16040911015) (lf 140748628820006) (lf 16040911015) (lf 16040911015)) (lf 3293509))) (node (node (node (lf 7158066364012550996100) (lf 10939924496) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 61026184060967) (lf 17046683732) (lf 61026184060967) (lf 61026184060967)) (node (lf 1761367) (lf 16846323828) (lf 1761367) (lf 1761367)) (node (lf 1657386792527921200) (lf 127557845188696) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 7527046280383705464964) (lf 112155286855710) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 30239992635415) (lf 9371864818334892130348) (lf 30239992635415) (lf 30239992635415)) (node (lf 614427) (lf 14496235528) (lf 614427) (lf 614427)) (lf 1024123)) (node (node (lf 84023517546404981246148614) (lf 8855211853688846254096) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 16980091061) (lf 134150821412872) (lf 16980091061) (lf 16980091061)) (node (lf 1925351) (lf 134150351650836) (lf 1925351) (lf 1925351)) (lf 3277077)) (node (node (lf 55528894341157) (lf 12080021534) (lf 55528894341157) (lf 55528894341157)) (node (lf 57729259970569) (lf 1071946881670430756) (lf 57729259970569) (lf 57729259970569)) (node (lf 109412288176133265261412394) (lf 1098979471933243440) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3424597))) (node (node (node (lf 13221798021) (lf 810737553325326360) (lf 13221798021) (lf 13221798021)) (node (lf 1071961176664260750) (lf 1080958476085461022) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 119311441649815) (lf 140753864188020) (lf 119311441649815) (lf 119311441649815)) (node (lf 16577880275) (lf 135256305746036) (lf 16577880275) (lf 16577880275))) (node (node (lf 11745222791) (lf 1144008874291871788) (lf 11745222791) (lf 11745222791)) (node (lf 9076626847213796245654) (lf 900818887158333492) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9224371956932425629850) (lf 9395634188) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 141304224719037)) (node (node (lf 1677910037) (lf 94568200896536) (lf 1677910037) (lf 1677910037)) (node (lf 17248526521) (lf 1062934733606715404) (lf 17248526521) (lf 17248526521)) (node (lf 7315693637) (lf 140747555078166) (lf 7315693637) (lf 7315693637)) (lf 3211559)) (node (node (lf 10847144907794593103878) (lf 117659287601196) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 13758980235) (lf 1130537658029604902) (lf 13758980235) (lf 13758980235)) (node (lf 132507057873101) (lf 1044953867785797680) (lf 132507057873101) (lf 132507057873101)) (lf 3490145))) (node (node (node (lf 11208417415) (lf 13087653934) (lf 11208417415) (lf 11208417415)) (node (lf 16308936883) (lf 1080963973643681822) (lf 16308936883) (lf 16308936883)) (node (lf 5973401685) (lf 1062931982679457800) (lf 5973401685) (lf 5973401685)) (lf 138554908639412)) (node (node (lf 1187982) (lf 1135007172595253302) (lf 1187982) (lf 1187982)) (node (lf 12416622745) (lf 1008906378532257846) (lf 12416622745) (lf 12416622745)) (node (lf 6376054815) (lf 91268994875406) (lf 6376054815) (lf 6376054815)) (lf 9445881521099733975230)) (node (node (lf 5973155865) (lf 83568521101336) (lf 5973155865) (lf 5973155865)) (node (lf 46734412161093) (lf 1071941932995690510) (lf 46734412161093) (lf 46734412161093)) (node (lf 7449944167) (lf 140748494602276) (lf 7449944167) (lf 7449944167)) (lf 3391797)) (node (node (lf 1400875) (lf 112162266251316) (lf 1400875) (lf 1400875)) (node (lf 1062970472097464516) (lf 1130512371275055172) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 69826572574827) (lf 9076897063737167347768) (lf 69826572574827) (lf 69826572574827)) (lf 3342703)))) (node (node (node (node (lf 1204357) (lf 3441021) (lf 1204357) (lf 1204357)) (node (lf 103915460010125) (lf 138551887888456) (lf 103915460010125) (lf 103915460010125)) (node (lf 14430134419) (lf 1130538759688732742) (lf 14430134419) (lf 14430134419)) (node (lf 16040911023) (lf 127556637229126) (lf 16040911023) (lf 16040911023))) (node (node (lf 42334217674757) (lf 16107044931) (lf 42334217674757) (lf 42334217674757)) (node (lf 134702322458773) (lf 8855220876281263800364) (lf 134702322458773) (lf 134702322458773)) (node (lf 123159866687640) (lf 972878680487821320) (lf 123159866687640) (lf 123159866687640)) (lf 7986913337)) (node (node (lf 98966248267922) (lf 117657408552976) (lf 98966248267922) (lf 98966248267922)) (node (lf 1400987) (lf 85222083428360) (lf 1400987) (lf 1400987)) (node (lf 876645) (lf 140747420860436) (lf 876645) (lf 876645)) (lf 3383707)) (node (node (lf 6509813777) (lf 8265042148516679974936) (lf 6509813777) (lf 6509813777)) (node (lf 15503909063) (lf 1098963531296833558) (lf 15503909063) (lf 15503909063)) (node (lf 1908841) (lf 118758396592166) (lf 1908841) (lf 1908841)) (lf 3227975))) (node (node (node (lf 2483101701) (lf 878300893047848976) (lf 2483101701) (lf 2483101701)) (node (lf 61026049777679) (lf 139652339056726) (lf 61026049777679) (lf 61026049777679)) (node (lf 65426780905495) (lf 2097403) (lf 65426780905495) (lf 65426780905495)) (node (lf 141303419347177) (lf 135254426697816) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1171471) (lf 138551552344094) (lf 1171471) (lf 1171471)) (node (lf 93696104730989123407855638) (lf 9372080991117006307372) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1810635) (lf 16375513096) (lf 1810635) (lf 1810635)) (lf 2072827)) (node (node (lf 100615582834823) (lf 9297969740255699828752) (lf 100615582834823) (lf 100615582834823)) (node (lf 4228309023) (lf 698139315498287116) (lf 4228309023) (lf 4228309023)) (node (lf 1990891) (lf 9003056024455457079316) (lf 1990891) (lf 1990891)) (lf 3408159)) (node (node (lf 12148121765) (lf 688158) (lf 12148121765) (lf 12148121765)) (node (lf 12101532535098123517960) (lf 140748495478820) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 16040943819) (lf 972885277557686320) (lf 16040943819) (lf 16040943819)) (lf 3424599))) (node (node (node (lf 1543577607) (lf 83568521404440) (lf 1543577607) (lf 1543577607)) (node (lf 62125695688721) (lf 1008901980485435422) (lf 62125695688721) (lf 62125695688721)) (node (lf 135804116164759) (lf 9529573384) (lf 135804116164759) (lf 135804116164759)) (node (lf 7852679253) (lf 1153055659521900632) (lf 7852679253) (lf 7852679253))) (node (node (lf 1140973581) (lf 819750794189783086) (lf 1140973581) (lf 1140973581)) (node (lf 31339772813337) (lf 8855355988668131672116) (lf 31339772813337) (lf 31339772813337)) (node (lf 8389402717) (lf 140746883989516) (lf 8389402717) (lf 8389402717)) (lf 9445872513900345000124)) (node (node (lf 1677910025) (lf 109961363914776) (lf 1677910025) (lf 1677910025)) (node (lf 17181425852) (lf 1107970729880502284) (lf 17181425852) (lf 17181425852)) (node (lf 6778560549) (lf 108861718052886) (lf 6778560549) (lf 6778560549)) (lf 3326247)) (node (node (lf 15503581351) (lf 139649520484396) (lf 15503581351) (lf 15503581351)) (node (lf 59928551661581) (lf 1269808) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104396091565) (lf 140753863868464) (lf 139104396091565) (lf 139104396091565)) (lf 3309923))) (node (node (node (lf 40133852209159) (lf 12214362166) (lf 40133852209159) (lf 40133852209159)) (node (lf 31339638579237) (lf 1008918473160097822) (lf 31339638579237) (lf 31339638579237)) (node (lf 5973401673) (lf 140748494503944) (lf 5973401673) (lf 5973401673)) (lf 8523800679)) (node (node (lf 3422740499) (lf 1080976073842098252) (lf 3422740499) (lf 3422740499)) (node (lf 499755) (lf 9371954895824997842998) (lf 499755) (lf 499755)) (node (lf 17114603743) (lf 101164599672846) (lf 17114603743) (lf 17114603743)) (lf 17249067261)) (node (node (lf 119309428007063) (lf 1143997876691779608) (lf 119309428007063) (lf 119309428007063)) (node (lf 125907840344261) (lf 140747891392526) (lf 125907840344261) (lf 125907840344261)) (node (lf 7986864231) (lf 118758262374436) (lf 7986864231) (lf 7986864231)) (lf 3424567)) (node (node (lf 11611234443) (lf 131953475846196) (lf 11611234443) (lf 11611234443)) (node (lf 8707854107422429315212) (lf 1071964473856475204) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 69826438324271) (lf 8781541999571487998020) (lf 69826438324271) (lf 69826438324271)) (lf 3457393))))) (node (node (node (node (node (lf 90117) (lf 3375481) (lf 90117) (lf 90117)) (node (lf 26941055131685) (lf 12214501430) (lf 26941055131685) (lf 26941055131685)) (node (lf 14966907023) (lf 1130538759554515012) (lf 14966907023) (lf 14966907023)) (node (lf 13503584177088541573166) (lf 130855037943876) (lf 13503584177088541573166) (lf 13503584177088541573166))) (node (node (lf 9740205143286557491204) (lf 13691543628) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 64325255864341) (lf 131948912214046) (lf 64325255864341) (lf 64325255864341)) (node (lf 5973385289) (lf 108856349163528) (lf 5973385289) (lf 5973385289)) (lf 140204310421719)) (node (node (lf 14161436819) (lf 83572547584016) (lf 14161436819) (lf 14161436819)) (node (lf 1548467) (lf 9298167929425630068808) (lf 1548467) (lf 1548467)) (node (lf 6510321753) (lf 130851414065166) (lf 6510321753) (lf 6510321753)) (lf 17249050865)) (node (node (lf 118759605084310) (lf 6641611576436974796824) (lf 118759605084310) (lf 118759605084310)) (node (lf 1026930679425286276) (lf 891797948303196180) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 6912794663) (lf 135250937036836) (lf 6912794663) (lf 6912794663)) (lf 3391803))) (node (node (node (lf 1335431) (lf 3383707) (lf 1335431) (lf 1335431)) (node (lf 1062944631225090188) (lf 131955086458956) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 64327403610133) (lf 15570526312) (lf 64327403610133) (lf 64327403610133)) (node (lf 62129856946225) (lf 17181491270) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 112711552835723) (lf 17046683683) (lf 112711552835723) (lf 112711552835723)) (node (lf 9002857884217955877012) (lf 8855247897879028072492) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 761939) (lf 1071964470836232200) (lf 761939) (lf 761939)) (lf 7852466233)) (node (node (lf 17044108140563) (lf 774698303697960976) (lf 17044108140563) (lf 17044108140563)) (node (lf 4094074925) (lf 107762541953032) (lf 4094074925) (lf 4094074925)) (node (lf 876579) (lf 9076626827968315326484) (lf 876579) (lf 876579)) (lf 3293449)) (node (node (lf 319523) (lf 9371864807339775852568) (lf 319523) (lf 319523)) (node (lf 57729259987013) (lf 882795697320525860) (lf 57729259987013) (lf 57729259987013)) (node (lf 16175145191) (lf 9003074048749571244070) (lf 16175145191) (lf 16175145191)) (lf 3457353))) (node (node (node (lf 4630683653) (lf 1080971122617221136) (lf 4630683653) (lf 4630683653)) (node (lf 131403384971407) (lf 139654083887216) (lf 131403384971407) (lf 131403384971407)) (node (lf 103367511432038939215052822) (lf 1130537662458789992) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 140753663525096) (lf 17181769832) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 9961448974183116652550) (lf 810742495423397932) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 135802102669463) (lf 8855337970971087274030) (lf 135802102669463) (lf 135802102669463)) (node (lf 2056415) (lf 1071975465952673800) (lf 2056415) (lf 2056415)) (lf 14020088513050675347548)) (node (node (lf 819738705199775878) (lf 8265060158517142978576) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 1564855) (lf 828747552983023628) (lf 1564855) (lf 1564855)) (node (lf 8929278100447367282850) (lf 7305658333195195957270) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3178789)) (node (node (lf 15369281669) (lf 17046683678) (lf 15369281669) (lf 15369281669)) (node (lf 118760746303684) (lf 11141341222) (lf 118760746303684) (lf 118760746303684)) (node (lf 62129722712109) (lf 14496235568) (lf 62129722712109) (lf 62129722712109)) (lf 3473755))) (node (node (node (lf 4764852231) (lf 548894) (lf 4764852231) (lf 4764852231)) (node (lf 1369155862660481040) (lf 963869282075574302) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 9076798002144061571222) (lf 972858889278226440) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 7852433461) (lf 9076897093423981297774) (lf 7852433461) (lf 7852433461))) (node (node (lf 1140957193) (lf 1144009973803499566) (lf 1140957193) (lf 1140957193)) (node (lf 12416639157) (lf 9298167918430513791028) (lf 12416639157) (lf 12416639157)) (node (lf 16980386013) (lf 129751768203276) (lf 16980386013) (lf 16980386013)) (lf 14093884496544902529086)) (node (node (lf 1677893641) (lf 131951596797976) (lf 1677893641) (lf 1677893641)) (node (lf 614467) (lf 882790748645785614) (lf 614467) (lf 614467)) (node (lf 16443613413) (lf 134150485868566) (lf 16443613413) (lf 16443613413)) (lf 3408175)) (node (node (lf 15637880999) (lf 11677630510) (lf 15637880999) (lf 15637880999)) (node (lf 12249124504285601103884) (lf 882806692436803640) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 9298240007368016167116) (lf 118759604551736) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3342697)))) (node (node (node (node (lf 90119) (lf 3473785) (lf 90119) (lf 90119)) (node (lf 59926672416781) (lf 138550679928886) (lf 59926672416781) (lf 59926672416781)) (node (lf 122059348295822) (lf 972886381565771846) (lf 122059348295822) (lf 122059348295822)) (node (lf 17114734831) (lf 8560262135479863541828) (lf 17114734831) (lf 17114734831))) (node (node (lf 9597722763) (lf 688195) (lf 9597722763) (lf 9597722763)) (node (lf 93091568007182266614972436) (lf 1080981565829988382) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 6510288921) (lf 129749620228104) (lf 6510288921) (lf 6510288921)) (lf 140204310192311)) (node (node (lf 10182981044251920580612) (lf 94567664025616) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1564851) (lf 9372081008709192351820) (lf 1564851) (lf 1564851)) (node (lf 1153045214564942040) (lf 8707538824106122330132) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3162371)) (node (node (lf 221195) (lf 9297969744653746339864) (lf 221195) (lf 221195)) (node (lf 12027664485213765386246) (lf 747682760361295894) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 15638257831) (lf 11140464678) (lf 15638257831) (lf 15638257831)) (lf 3547567))) (node (node (node (lf 1597579) (lf 3506559) (lf 1597579) (lf 1597579)) (node (lf 1433647) (lf 15033172052) (lf 1433647) (lf 1433647)) (node (lf 102762974726248130400632852) (lf 15973179502) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 13577312605488510992432) (lf 1153040265150922822) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 112711552835717) (lf 107213926793246) (lf 112711552835717) (lf 112711552835717)) (node (lf 31339772698647) (lf 8264961094718503436332) (lf 31339772698647) (lf 31339772698647)) (node (lf 778267) (lf 1062958370958917640) (lf 778267) (lf 778267)) (lf 1693418338862694456)) (node (node (lf 30238650327059) (lf 6641602564839673528336) (lf 30238650327059) (lf 30238650327059)) (node (lf 1548461) (lf 118757658394632) (lf 1548461) (lf 1548461)) (node (lf 1990885) (lf 108861583835156) (lf 1990885) (lf 1990885)) (lf 3162383)) (node (node (lf 1466531) (lf 8265105198911463276568) (lf 1466531) (lf 1466531)) (node (lf 57729259986953) (lf 11006861348) (lf 57729259986953) (lf 57729259986953)) (node (lf 1080992019110461640) (lf 972878680487821360) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3457357))) (node (node (node (lf 13221601413) (lf 10201096216) (lf 13221601413) (lf 13221601413)) (node (lf 855780147877691534) (lf 918828887084204062) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 122610110881991) (lf 1099009161364930670) (lf 122610110881991) (lf 122610110881991)) (node (lf 16577896691) (lf 17181802604) (lf 16577896691) (lf 16577896691))) (node (node (lf 9731956871) (lf 1008900885470511148) (lf 9731956871) (lf 9731956871)) (node (lf 7010591510958326464662) (lf 1135002771931168814) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1728667) (lf 8707538819708075819020) (lf 1728667) (lf 1728667)) (lf 114852565098911132447113276)) (node (node (lf 963870386017198214) (lf 8855446040869469945872) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 17114325175) (lf 16845471756) (lf 17114325175) (lf 17114325175)) (node (lf 7047258181) (lf 972859988790083606) (lf 7047258181) (lf 7047258181)) (lf 3309861)) (node (node (lf 30239724199943) (lf 109962706092076) (lf 30239724199943) (lf 30239724199943)) (node (lf 7181279307) (lf 1062940781927301158) (lf 7181279307) (lf 7181279307)) (node (lf 62129722466349) (lf 16375513136) (lf 62129722466349) (lf 62129722466349)) (lf 3408225))) (node (node (node (lf 10134610055) (lf 13087637548) (lf 10134610055) (lf 10134610055)) (node (lf 7717969971) (lf 1144013269854748702) (lf 7717969971) (lf 7717969971)) (node (lf 1777753) (lf 891795194289242120) (lf 1777753) (lf 1777753)) (lf 138554908754100)) (node (node (lf 9731948684) (lf 1080962877555081268) (lf 9731948684) (lf 9731948684)) (node (lf 12416639129) (lf 8855337975369133785142) (lf 12416639129) (lf 12416639129)) (node (lf 8523620447) (lf 8707836057283482812428) (lf 8523620447) (lf 8523620447)) (lf 141304358953199)) (node (node (lf 48929945329673) (lf 783709901133430808) (lf 48929945329673) (lf 48929945329673)) (node (lf 1663171) (lf 16845488142) (lf 1663171) (lf 1663171)) (node (lf 16443547813) (lf 91270471270436) (lf 16443547813) (lf 16443547813)) (lf 3244337)) (node (node (lf 15570616484) (lf 139649654702126) (lf 15570616484) (lf 15570616484)) (node (lf 121509793800333) (lf 1098979474550980664) (lf 121509793800333) (lf 121509793800333)) (node (lf 9298226494919463764140) (lf 135252279214136) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3195245)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375485) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 95119232770189) (lf 117661166649416) (lf 95119232770189) (lf 95119232770189)) (node (lf 5839167571) (lf 1098987171132375110) (lf 5839167571) (lf 5839167571)) (node (lf 140203773485231) (lf 8781695121958818873412) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 7453250302387237781643) (lf 15033172035) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 134702591025317) (lf 6641611587432091074604) (lf 134702591025317) (lf 134702591025317)) (node (lf 119311441666201) (lf 882806686598234120) (lf 119311441666201) (lf 119311441666201)) (lf 1112522164304265398)) (node (node (lf 99516071190661) (lf 109960827043856) (lf 99516071190661) (lf 99516071190661)) (node (lf 1466539) (lf 9372026971011221946454) (lf 1466539) (lf 1466539)) (node (lf 140752589668568) (lf 1153011674492731412) (lf 140752589668568) (lf 140752589668568)) (lf 3350935)) (node (node (lf 86441664369572064459407374) (lf 9297978751853001097240) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 14430052551) (lf 16845553686) (lf 14430052551) (lf 14430052551)) (node (lf 16577781959) (lf 7969822193439333613606) (lf 16577781959) (lf 16577781959)) (lf 3342661))) (node (node (node (lf 1089541) (lf 9664225296) (lf 1089541) (lf 1089541)) (node (lf 61027123601455) (lf 123159664394326) (lf 61027123601455) (lf 61027123601455)) (node (lf 65426915254343) (lf 16510050422) (lf 65426915254343) (lf 65426915254343)) (node (lf 132507192107241) (lf 129756868477016) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 918828891648401546) (lf 112163272884254) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 65424633159703) (lf 1135001672419541036) (lf 65424633159703) (lf 65424633159703)) (node (lf 104576584825608356753915930) (lf 15570108424) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 1040507)) (node (node (lf 84023517546408279848181766) (lf 9297933711458680799248) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 16980091053) (lf 135250333057032) (lf 16980091053) (lf 16980091053)) (node (lf 1990887) (lf 135249863294996) (lf 1990887) (lf 1990887)) (lf 3162391)) (node (node (lf 10773132750418740527108) (lf 12214255646) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 57730333745161) (lf 1098968479434702884) (lf 57730333745161) (lf 57730333745161)) (node (lf 16040960235) (lf 1107986671322202160) (lf 16040960235) (lf 16040960235)) (lf 3473749))) (node (node (node (lf 882795696851353733) (lf 819744752580083736) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 1071961176664227982) (lf 1135001672419213342) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 135804250415255) (lf 140753998405750) (lf 135804250415255) (lf 135804250415255)) (node (lf 16309182643) (lf 17181868148) (lf 16309182643) (lf 16309182643))) (node (node (lf 783705509597364358) (lf 1144021519279570988) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 9076653869361651826838) (lf 8265042163909842763828) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1810525) (lf 972854491231944716) (lf 1810525) (lf 1810525)) (lf 139104664527037)) (node (node (lf 13745439023113) (lf 95667712540696) (lf 13745439023113) (lf 13745439023113)) (node (lf 12752224440) (lf 1071941932861472780) (lf 12752224440) (lf 12752224440)) (node (lf 7315693605) (lf 101165136543766) (lf 7315693605) (lf 7315693605)) (lf 3227943)) (node (node (lf 10847144912192639614982) (lf 123156845821996) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1925323) (lf 140748629696550) (lf 1925323) (lf 1925323)) (node (lf 130307900154029) (lf 1062968266563715120) (lf 130307900154029) (lf 130307900154029)) (lf 3514795))) (node (node (node (lf 13355901063) (lf 12080930868) (lf 13355901063) (lf 13355901063)) (node (lf 16308920467) (lf 1135007169977434142) (lf 16308920467) (lf 16308920467)) (node (lf 48934106603545) (lf 1098960780235292680) (lf 48934106603545) (lf 48934106603545)) (lf 2023543)) (node (node (lf 1187980) (lf 1144014371850010678) (lf 1187980) (lf 1187980)) (node (lf 1515673) (lf 8265105215404137693238) (lf 1515673) (lf 1515673)) (node (lf 8523603999) (lf 9529851918) (lf 8523603999) (lf 8523603999)) (lf 9445881521099197104318)) (node (node (lf 48932092846089) (lf 1008889885857398808) (lf 48932092846089) (lf 48932092846089)) (node (lf 97926681079912863791333380) (lf 1130534357884059662) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7986815079) (lf 101166076067876) (lf 7986815079) (lf 7986815079)) (lf 3424565)) (node (node (lf 3154485291) (lf 12080283700) (lf 3154485291) (lf 3154485291)) (node (lf 990904631520952460) (lf 13154607172) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 62129856929839) (lf 108864805060676) (lf 62129856929839) (lf 62129856929839)) (lf 3375473)))) (node (node (node (node (lf 1335429) (lf 3473789) (lf 1335429) (lf 1335429)) (node (lf 130303739076749) (lf 139651399532616) (lf 130303739076749) (lf 130303739076749)) (node (lf 16309182611) (lf 140750777180230) (lf 16309182611) (lf 16309182611)) (node (lf 17114718383) (lf 129755660517446) (lf 17114718383) (lf 17114718383))) (node (node (lf 81000834017446539126980612) (lf 16107724912) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 6936804533563976614036) (lf 9297942734051098345516) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 119311374549144) (lf 1062950674377408520) (lf 119311374549144) (lf 119311374549144)) (lf 7986815065)) (node (node (lf 810731505810817156) (lf 123154966773776) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 2056363) (lf 85222217662472) (lf 2056363) (lf 2056363)) (node (lf 827459) (lf 101165002326036) (lf 827459) (lf 827459)) (lf 3178761)) (node (node (lf 6509764625) (lf 9298059816646293913624) (lf 6509764625) (lf 6509764625)) (node (lf 14430036103) (lf 140747555692566) (lf 14430036103) (lf 14430036103)) (node (lf 7584161895) (lf 129753513033766) (lf 7584161895) (lf 7584161895)) (lf 3293511))) (node (node (node (lf 4630585349) (lf 900827137522073616) (lf 4630585349) (lf 4630585349)) (node (lf 91276186993368266130636814) (lf 131956428636256) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 103367511432038939215151174) (lf 1071975468972752984) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1153054011731837160) (lf 17181638744) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 25840603766799) (lf 139651063988254) (lf 25840603766799) (lf 25840603766799)) (node (lf 93696104703966975552176150) (lf 7379517380278345973806) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 2056413) (lf 16509747208) (lf 2056413) (lf 2056413)) (lf 2089211)) (node (node (lf 118207768879239) (lf 819734302656217104) (lf 118207768879239) (lf 118207768879239)) (node (lf 8523341879) (lf 698140415009931276) (lf 8523341879) (lf 8523341879)) (node (lf 1925315) (lf 1153049057888632852) (lf 1925315) (lf 1925315)) (lf 3440927)) (node (node (lf 11611185285) (lf 14362001438) (lf 11611185285) (lf 11611185285)) (node (lf 119310502125765) (lf 91269867372582) (lf 119310502125765) (lf 119310502125765)) (node (lf 15772246187) (lf 13288128560) (lf 15772246187) (lf 15772246187)) (lf 3490135))) (node (node (node (lf 2617319431) (lf 1080971123154092056) (lf 2617319431) (lf 2617319431)) (node (lf 62125695672337) (lf 1135002771930857502) (lf 62125695672337) (lf 62125695672337)) (node (lf 135804653068487) (lf 1098956382188716040) (lf 135804653068487) (lf 135804653068487)) (node (lf 7852679221) (lf 1153056759033544792) (lf 7852679221) (lf 7852679221))) (node (node (lf 26939175854093) (lf 900815593925050414) (lf 26939175854093) (lf 26939175854093)) (node (lf 3825655861) (lf 9298077846437966217268) (lf 3825655861) (lf 3825655861)) (node (lf 6241820749) (lf 101164465455116) (lf 6241820749) (lf 6241820749)) (lf 9445872513899808129212)) (node (node (lf 3825410071) (lf 112160387203096) (lf 3825410071) (lf 3825410071)) (node (lf 17181425848) (lf 140747891376140) (lf 17181425848) (lf 17181425848)) (node (lf 15906709733) (lf 118757322850326) (lf 15906709733) (lf 15906709733)) (lf 3375405)) (node (node (lf 12282290311) (lf 98967723868206) (lf 12282290311) (lf 12282290311)) (node (lf 12249124504285601153092) (lf 2056240) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 132507057627309) (lf 140753998102576) (lf 132507057627309) (lf 132507057627309)) (lf 3342691))) (node (node (node (lf 40133852274697) (lf 13087719478) (lf 40133852274697) (lf 40133852274697)) (node (lf 64325255864371) (lf 1080976068271767582) (lf 64325255864371) (lf 64325255864371)) (node (lf 48934106505241) (lf 891803990382395400) (lf 48934106505241) (lf 48934106505241)) (lf 8523800663)) (node (node (lf 5570224147) (lf 1144026468625399884) (lf 5570224147) (lf 5570224147)) (node (lf 516147) (lf 9372026953419035902006) (lf 516147) (lf 516147)) (node (lf 1827031) (lf 107761669537806) (lf 1827031) (lf 1827031)) (lf 141304358904033)) (node (node (lf 119309428007061) (lf 6641602569237720039448) (lf 119309428007061) (lf 119309428007061)) (node (lf 125907840311429) (lf 698140415546802196) (lf 125907840311429) (lf 125907840311429)) (node (lf 7449927751) (lf 127554355527716) (lf 7449927751) (lf 7449927751)) (lf 3506487)) (node (node (lf 15772000427) (lf 138550545711156) (lf 15772000427) (lf 15772000427)) (node (lf 1062970472097415308) (lf 1130534361507938372) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 69826438291503) (lf 1153030369411907652) (lf 69826438291503) (lf 69826438291503)) (lf 3482023))))) (node (node (node (node (node (lf 155653) (lf 3408249) (lf 155653) (lf 155653)) (node (lf 24741897609229) (lf 117659958689846) (lf 24741897609229) (lf 24741897609229)) (node (lf 16040648847) (lf 140750642962500) (lf 16040648847) (lf 16040648847)) (node (lf 13503584177088541540398) (lf 134153572876356) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 9740205143287027277830) (lf 13690830915) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 64324987297813) (lf 138546787287070) (lf 64324987297813) (lf 64324987297813)) (node (lf 48933972287513) (lf 393224) (lf 48933972287513) (lf 48933972287513)) (lf 140204310421687)) (node (node (lf 7748434236364146507923) (lf 8855121781696298680336) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1548459) (lf 9372026963314640552008) (lf 1548459) (lf 1548459)) (node (lf 1585320401457348696) (lf 135249460641806) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 17249050849)) (node (node (lf 118759605084308) (lf 7379481339386699038744) (lf 118759605084308) (lf 118759605084308)) (node (lf 1026932878448541828) (lf 10403086356) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16040927463) (lf 17181212708) (lf 16040927463) (lf 16040927463)) (lf 3440955))) (node (node (node (lf 1597575) (lf 3408255) (lf 1597575) (lf 1597575)) (node (lf 1062952877763674252) (lf 138552156323916) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 64327135043605) (lf 16846225512) (lf 64327135043605) (lf 64327135043605)) (node (lf 62129856913457) (lf 8560262136579375169606) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 95117487743109) (lf 17046986878) (lf 95117487743109) (lf 95117487743109)) (node (lf 9002857885867424645268) (lf 9297969755648862617644) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 761931) (lf 140750642249736) (lf 761931) (lf 761931)) (lf 7047159865)) (node (node (lf 30238650343447) (lf 819734300642754576) (lf 30238650343447) (lf 30238650343447)) (node (lf 8389107765) (lf 138001997414408) (lf 8389107765) (lf 8389107765)) (node (lf 106994141370981130044981282) (lf 107762072190996) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3326217)) (node (node (lf 1351843) (lf 963853888913047576) (lf 1351843) (lf 1351843)) (node (lf 40136939708425) (lf 891802896575283236) (lf 40136939708425) (lf 40136939708425)) (node (lf 16175145189) (lf 9076897053841562697766) (lf 16175145189) (lf 16175145189)) (lf 3375437))) (node (node (node (lf 4630814725) (lf 1135014318145765392) (lf 4630814725) (lf 4630814725)) (node (lf 105015105872015) (lf 139654889193596) (lf 105015105872015) (lf 105015105872015)) (node (lf 119311441748167) (lf 1108013062084804712) (lf 119311441748167) (lf 119311441748167)) (node (lf 1990771) (lf 130857722298476) (lf 1990771) (lf 1990771))) (node (node (lf 96216999387275) (lf 819749701120606252) (lf 96216999387275) (lf 96216999387275)) (node (lf 135801968418983) (lf 9298059828740921819182) (lf 135801968418983) (lf 135801968418983)) (node (lf 1826971) (lf 140751984590856) (lf 1826971) (lf 1826971)) (lf 14020088513050675347516)) (node (node (lf 963853893275631750) (lf 8855355968876922372112) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1564847) (lf 882790748511567884) (lf 1564847) (lf 1564847)) (node (lf 1876069) (lf 91269531746326) (lf 1876069) (lf 1876069)) (lf 3195173)) (node (node (lf 99517413499013) (lf 95669054717996) (lf 99517413499013) (lf 99517413499013)) (node (lf 127556839325892) (lf 16845684774) (lf 127556839325892) (lf 127556839325892)) (node (lf 62129722662989) (lf 15570108464) (lf 62129722662989) (lf 62129722662989)) (lf 3490139))) (node (node (node (lf 2617434119) (lf 1597470) (lf 2617434119) (lf 2617434119)) (node (lf 1466419) (lf 1008905279020367902) (lf 1466419) (lf 1466419)) (node (lf 9076770979996205891734) (lf 1062930883167813640) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 68727329169461) (lf 1153056760509939822) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 26939175837705) (lf 819754099167117364) (lf 26939175837705) (lf 26939175837705)) (node (lf 12416639157) (lf 9371954894725486215220) (lf 12416639157) (lf 12416639157)) (node (lf 16980353229) (lf 130851279847436) (lf 16980353229) (lf 16980353229)) (lf 14093884496544902398014)) (node (node (lf 3825410069) (lf 138548666662936) (lf 3825410069) (lf 3825410069)) (node (lf 680003) (lf 1130511268139532302) (lf 680003) (lf 680003)) (node (lf 15906676933) (lf 135249997512726) (lf 15906676933) (lf 15906676933)) (lf 3457327)) (node (node (lf 15637880997) (lf 117659421818926) (lf 15637880997) (lf 15637880997)) (node (lf 130305886871749) (lf 891813891691561016) (lf 130305886871749) (lf 130305886871749)) (node (lf 9298240007368016167084) (lf 129754720993336) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3359083)))) (node (node (node (node (lf 155659) (lf 3539321) (lf 155659) (lf 155659)) (node (lf 59926403915789) (lf 139650191573046) (lf 59926403915789) (lf 59926403915789)) (node (lf 130855441318030) (lf 1044943975603830854) (lf 130855441318030) (lf 130855441318030)) (node (lf 140203907735727) (lf 8707836088069808390212) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 11476770955) (lf 1597524) (lf 11476770955) (lf 11476770955)) (node (lf 101716973740197) (lf 1144031961552699422) (lf 101716973740197) (lf 101716973740197)) (node (lf 5973286937) (lf 134148203610120) (lf 5973286937) (lf 5973286937)) (lf 1144050111280365782)) (node (node (lf 83418980840614172431630340) (lf 95667175669776) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1564843) (lf 1135030259721961556) (lf 1564843) (lf 1564843)) (node (lf 123709958095064) (lf 9002686729286012026900) (lf 123709958095064) (lf 123709958095064)) (lf 3187075)) (node (node (lf 1269907) (lf 7379517368183718068248) (lf 1269907) (lf 1269907)) (node (lf 12027736542807803314182) (lf 882790749182656534) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16577847527) (lf 1098969576328527910) (lf 16577847527) (lf 16577847527)) (lf 3178821))) (node (node (node (lf 1335443) (lf 3539327) (lf 1335443) (lf 1335443)) (node (lf 26941189349415) (lf 16107044948) (lf 26941189349415) (lf 26941189349415)) (node (lf 102762974708232082422267924) (lf 16846274670) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1657386792662171696) (lf 9003074066341757288518) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 774698310208405636) (lf 107214061027358) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 65424767508519) (lf 8265060173910305767468) (lf 65424767508519) (lf 65424767508519)) (node (lf 680011) (lf 1071965570347876360) (lf 680011) (lf 680011)) (lf 1693418338057388088)) (node (node (lf 47832447049751) (lf 7527046280379342618640) (lf 47832447049751) (lf 47832447049751)) (node (lf 2072765) (lf 129752774836232) (lf 2072765) (lf 2072765)) (node (lf 1876163) (lf 129752305074196) (lf 1876163) (lf 1876163)) (lf 3244303)) (node (node (lf 1351717) (lf 11543085086) (lf 1351717) (lf 1351717)) (node (lf 57730333745221) (lf 16845668388) (lf 57730333745221) (lf 57730333745221)) (node (lf 1925227) (lf 1062950674377408560) (lf 1925227) (lf 1925227)) (lf 3375445))) (node (node (node (lf 11074183301) (lf 13087473688) (lf 11074183301) (lf 11074183301)) (node (lf 1071961176664260774) (lf 94563637493790) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 122610110881943) (lf 1108016360619688046) (lf 122610110881943) (lf 122610110881943)) (node (lf 16443662547) (lf 134156391448686) (lf 16443662547) (lf 16443662547))) (node (node (lf 11745239183) (lf 1080971124496269356) (lf 11745239183) (lf 11745239183)) (node (lf 9076653869361651925158) (lf 7379517383576880857140) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 2056395) (lf 90169349013516) (lf 2056395) (lf 2056395)) (lf 141304224719085)) (node (node (lf 963870385950048390) (lf 9298239956233342550032) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 17114325167) (lf 972862741059141644) (lf 17114325167) (lf 17114325167)) (node (lf 7047258149) (lf 1098960780235505686) (lf 7047258149) (lf 7047258149)) (lf 3326245)) (node (node (lf 56628540203047) (lf 112161729380396) (lf 56628540203047) (lf 56628540203047)) (node (lf 1679563) (lf 1071947981182058534) (lf 1679563) (lf 1679563)) (node (lf 68726792233005) (lf 16509747248) (lf 68726792233005) (lf 68726792233005)) (lf 3440993))) (node (node (node (lf 11208351879) (lf 11678277678) (lf 11208351879) (lf 11208351879)) (node (lf 12282405043) (lf 100061195714590) (lf 12282405043) (lf 12282405043)) (node (lf 53332287348821) (lf 10066509832) (lf 53332287348821) (lf 53332287348821)) (lf 134706416615604)) (node (node (lf 9731948684) (lf 1135006073083625524) (lf 9731948684) (lf 9731948684)) (node (lf 1515701) (lf 9298059833138968330294) (lf 1515701) (lf 1515701)) (node (lf 6510338079) (lf 1153051256375050252) (lf 6510338079) (lf 6510338079)) (lf 141304358953183)) (node (node (lf 3825410057) (lf 819738698689265688) (lf 3825410057) (lf 3825410057)) (node (lf 1728707) (lf 972862741193359374) (lf 1728707) (lf 1728707)) (node (lf 15369543845) (lf 11006246948) (lf 15369543845) (lf 15369543845)) (lf 3309873)) (node (node (lf 15570763942) (lf 100067638165556) (lf 15570763942) (lf 15570763942)) (node (lf 130305886822541) (lf 140749837656120) (lf 130305886822541) (lf 130305886822541)) (node (lf 9298240007367613317292) (lf 8781623057767711047736) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3244397)))) (node (node (node (node (lf 1106053) (lf 3391869) (lf 1106053) (lf 1106053)) (node (lf 130303739125925) (lf 123158724870216) (lf 130303739125925) (lf 130303739125925)) (node (lf 7718215763) (lf 1130537660177088582) (lf 7718215763) (lf 7718215763)) (node (lf 16040943791) (lf 1153056757691367492) (lf 16040943791) (lf 16040943791))) (node (node (lf 1155085) (lf 15033983072) (lf 1155085) (lf 1155085)) (node (lf 134702591025301) (lf 7527055302971760164908) (lf 134702591025301) (lf 134702591025301)) (node (lf 123709622395033) (lf 891813885987192840) (lf 123709622395033) (lf 123709622395033)) (lf 1144050110474928310)) (node (node (lf 810731505810817156) (lf 112159850332176) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1466523) (lf 9372081028500401651824) (lf 1466523) (lf 1466523)) (node (lf 140752589652184) (lf 91269397528596) (lf 140752589652184) (lf 140752589652184)) (lf 3449251)) (node (node (lf 2080579601) (lf 900803493995544600) (lf 2080579601) (lf 2080579601)) (node (lf 15503794375) (lf 1044920335768289302) (lf 15503794375) (lf 15503794375)) (node (lf 16577781927) (lf 107763280150566) (lf 16577781927) (lf 16577781927)) (lf 3162439))) (node (node (node (lf 872488965) (lf 13087408144) (lf 872488965) (lf 872488965)) (node (lf 61026184060943) (lf 131955757547606) (lf 61026184060943) (lf 61026184060943)) (node (lf 48934106488855) (lf 16846340214) (lf 48934106488855) (lf 48934106488855)) (node (lf 141303419363565) (lf 130856380121176) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 918828891447050372) (lf 5637693470) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 93694038668630720082395158) (lf 9371954890327439704108) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1827037) (lf 15838576648) (lf 1827037) (lf 1827037)) (lf 1007731)) (node (node (lf 100615582834835) (lf 7527055287578597376016) (lf 100615582834835) (lf 100615582834835)) (node (lf 1564735) (lf 17181138952) (lf 1564735) (lf 1564735)) (node (lf 1892547) (lf 17181081620) (lf 1892547) (lf 1892547)) (lf 3277079)) (node (node (lf 10773348923200854310916) (lf 13422362654) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12101532535098123534404) (lf 1130537657895387172) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 15906726091) (lf 891820483057057840) (lf 15906726091) (lf 15906726091)) (lf 3359063))) (node (node (node (lf 1105927) (lf 900803493189935128) (lf 1105927) (lf 1105927)) (node (lf 26941189365777) (lf 819750793317302302) (lf 26941189365777) (lf 26941189365777)) (node (lf 135804116164807) (lf 9395339272) (lf 135804116164807) (lf 135804116164807)) (node (lf 9224480056519836713138) (lf 17181884534) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1187857) (lf 810743601377476654) (lf 1187857) (lf 1187857)) (node (lf 9076653868811560468630) (lf 9298059832039456702516) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510321749) (lf 1062926485121531916) (lf 6510321749) (lf 6510321749)) (lf 9445872513900345131228)) (node (node (lf 31337759301653) (lf 98966247473176) (lf 31337759301653) (lf 31337759301653)) (node (lf 140750240579768) (lf 1098963530625744908) (lf 140750240579768) (lf 140750240579768)) (node (lf 7852564549) (lf 9076626829067826954262) (lf 7852564549) (lf 7852564549)) (lf 3260711)) (node (node (lf 12282355879) (lf 131952938975276) (lf 12282355879) (lf 12282355879)) (node (lf 1663115) (lf 107762541953072) (lf 1663115) (lf 1663115)) (node (lf 132507057823949) (lf 1108004263508508720) (lf 132507057823949) (lf 132507057823949)) (lf 3162467))) (node (node (node (lf 13356032135) (lf 12080144436) (lf 13356032135) (lf 13356032135)) (node (lf 8929043885775664726162) (lf 1144014369366392862) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 6510288983) (lf 1107967979624251400) (lf 6510288983) (lf 6510288983)) (lf 8523800691)) (node (node (lf 1204243) (lf 1144024269602144328) (lf 1204243) (lf 1204243)) (node (lf 516157) (lf 8855401025763917086774) (lf 516157) (lf 516157)) (node (lf 15101321431) (lf 1098956382188994574) (lf 15101321431) (lf 15101321431)) (lf 9408965512754617893054)) (node (node (lf 101715094462613) (lf 1080947480969068568) (lf 101715094462613) (lf 101715094462613)) (node (lf 97926681115941660810297348) (lf 1098963530759962638) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047274567) (lf 107763145932836) (lf 7047274567) (lf 7047274567)) (lf 3359031)) (node (node (lf 7181033515) (lf 117659824472116) (lf 7181033515) (lf 7181033515)) (node (lf 1062962225558880396) (lf 16845930564) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 62129856897071) (lf 7969885260326791331908) (lf 62129856897071) (lf 62129856897071)) (lf 3408241)))) (node (node (node (node (lf 1597573) (lf 3506557) (lf 1597573) (lf 1597573)) (node (lf 130304812884109) (lf 13690896460) (lf 130304812884109) (lf 130304812884109)) (node (lf 1089988771729391762) (lf 140750776918086) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 9372026984762366017710) (lf 130855172161606) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 9887797121270329483268) (lf 16912769148) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 9002857885867424759972) (lf 7527082324569524437036) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1008925627905540248) (lf 13153894408) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 7986815033)) (node (node (lf 98966046916740) (lf 131951059927056) (lf 98966046916740) (lf 98966046916740)) (node (lf 2056347) (lf 90170355646472) (lf 2056347) (lf 2056347)) (node (lf 827427) (lf 7969822183543728963604) (lf 827427) (lf 827427)) (lf 3211529)) (node (node (lf 158331687862288) (lf 9371846792941266337816) (lf 158331687862288) (lf 158331687862288)) (node (lf 8486466154191170060422) (lf 747687708499165220) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7584161893) (lf 130853024677926) (lf 7584161893) (lf 7584161893)) (lf 3342663))) (node (node (node (lf 2483134469) (lf 918841536031588368) (lf 2483134469) (lf 2483134469)) (node (lf 91277957943850287122169894) (lf 138553498501216) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 103366625961301253300994070) (lf 140751984877656) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 132507124990184) (lf 129757942218856) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 25840603750411) (lf 783720904101576748) (lf 25840603750411) (lf 25840603750411)) (node (lf 93696104730989123407757334) (lf 8855256906177794457646) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1810587) (lf 2097160) (lf 1810587) (lf 1810587)) (lf 2056435)) (node (node (lf 118209782161559) (lf 9371765723749927010320) (lf 118209782161559) (lf 118209782161559)) (node (lf 4228243487) (lf 738675560435449868) (lf 4228243487) (lf 4228243487)) (node (lf 1925283) (lf 1153055654958497812) (lf 1925283) (lf 1925283)) (lf 3490079)) (node (node (lf 15369347237) (lf 15033171998) (lf 15369347237) (lf 15369347237)) (node (lf 128106595147973) (lf 882796796832153638) (lf 128106595147973) (lf 128106595147973)) (node (lf 9224444023324234301610) (lf 972886377069330480) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3359067))) (node (node (node (lf 4764803079) (lf 1134996726496591896) (lf 4764803079) (lf 4764803079)) (node (lf 1369121227842879504) (lf 819754091852234782) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 135804116066455) (lf 675621309442588680) (lf 135804116066455) (lf 135804116066455)) (node (lf 8389566549) (lf 1153051262549065832) (lf 8389566549) (lf 8389566549))) (node (node (lf 1140973577) (lf 900827139535339566) (lf 1140973577) (lf 1140973577)) (node (lf 3825655833) (lf 1008905279020630068) (lf 3825655833) (lf 3825655833)) (node (lf 8389369941) (lf 8707691942095406694412) (lf 8389369941) (lf 8389369941)) (lf 9335178535360133824700)) (node (node (lf 5972893719) (lf 10201235480) (lf 5972893719) (lf 5972893719)) (node (lf 17181409464) (lf 698140415144149006) (lf 17181409464) (lf 17181409464)) (node (lf 16443580645) (lf 127553416003606) (lf 16443580645) (lf 16443580645)) (lf 3391789)) (node (node (lf 8486322024707295297670) (lf 100067235512366) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12249052438445024641036) (lf 127553751547952) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 139104127590573) (lf 7305793459875714990136) (lf 139104127590573) (lf 139104127590573)) (lf 3178857))) (node (node (node (lf 9739988966106397196292) (lf 13423108168) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 64324987412517) (lf 1135019264605519902) (lf 64324987412517) (lf 64324987412517)) (node (lf 5973401625) (lf 11140382728) (lf 5973401625) (lf 5973401625)) (lf 8523800631)) (node (node (lf 10134659219) (lf 138549404860500) (lf 10134659219) (lf 10134659219)) (node (lf 417835) (lf 1008916274136907848) (lf 417835) (lf 417835)) (node (lf 17114587351) (lf 108861181181966) (lf 17114587351) (lf 17114587351)) (lf 17249067249)) (node (node (lf 101165338640532) (lf 7527046284777389129752) (lf 101165338640532) (lf 101165338640532)) (node (lf 1026932878649893058) (lf 747682760227078164) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 7449927719) (lf 129753378816036) (lf 7449927719) (lf 7449927719)) (lf 3522871)) (node (node (lf 15772016811) (lf 139650057355316) (lf 15772016811) (lf 15772016811)) (node (lf 16040681671) (lf 1098986071620747332) (lf 16040681671) (lf 16040681671)) (node (lf 13503584177088541573222) (lf 118760409858116) (lf 13503584177088541573222) (lf 13503584177088541573222)) (lf 3391859))))) (node (node (node (node (node (lf 286725) (lf 3424633) (lf 286725) (lf 286725)) (node (lf 26941055082509) (lf 123157516910646) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040845455) (lf 13288824902) (lf 16040845455) (lf 16040845455)) (node (lf 16175194347) (lf 135253084520516) (lf 16175194347) (lf 16175194347))) (node (node (lf 9740205143287027277828) (lf 13691805772) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 93091568025198314593337380) (lf 139646433132574) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 5973385241) (lf 118753161773064) (lf 5973385241) (lf 5973385241)) (lf 135805995245751)) (node (node (lf 1220629) (lf 9297843639466133225488) (lf 1220629) (lf 1220629)) (node (lf 1548443) (lf 9372081006510169096264) (lf 1548443) (lf 1548443)) (node (lf 141302345490649) (lf 82473304375316) (lf 141302345490649) (lf 141302345490649)) (lf 17248952545)) (node (node (lf 253979) (lf 9297942723055982067736) (lf 253979) (lf 253979)) (node (lf 1630279) (lf 972862741596012564) (lf 1630279) (lf 1630279)) (node (lf 16577798375) (lf 8707836070477622345764) (lf 16577798375) (lf 16577798375)) (lf 3522875))) (node (node (node (lf 1204363) (lf 3441023) (lf 1204363) (lf 1204363)) (node (lf 8707709974640019669132) (lf 139651667968076) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 102762974726248130400632900) (lf 15838961772) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 62129722695729) (lf 8707836089169320017990) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 112709673787525) (lf 17046683715) (lf 112709673787525) (lf 112709673787525)) (node (lf 1499191) (lf 9371756731943835041836) (lf 1499191) (lf 1499191)) (node (lf 778323) (lf 13288128520) (lf 778323) (lf 778323)) (lf 1693418338862825560)) (node (node (lf 47830836387863) (lf 79170474590224) (lf 47830836387863) (lf 47830836387863)) (node (lf 8389107757) (lf 1269768) (lf 8389107757) (lf 8389107757)) (node (lf 1892581) (lf 7969876226739257507860) (lf 1892581) (lf 1892581)) (lf 3195149)) (node (node (lf 1368227) (lf 1008889885857841176) (lf 1368227) (lf 1368227)) (node (lf 57730333745223) (lf 1130512369127571492) (lf 57730333745223) (lf 57730333745223)) (node (lf 15638241481) (lf 1153055656166457382) (lf 15638241481) (lf 15638241481)) (lf 3391821))) (node (node (node (lf 10000375941) (lf 1144021517400522768) (lf 10000375941) (lf 10000375941)) (node (lf 131404458746023) (lf 783720896249823262) (lf 131404458746023) (lf 131404458746023)) (node (lf 135804250415315) (lf 1071986464089030764) (lf 135804250415315) (lf 135804250415315)) (node (lf 7986913395) (lf 134156257230956) (lf 7986913395) (lf 7986913395))) (node (node (lf 9731956875) (lf 918828892922937388) (lf 9731956875) (lf 9731956875)) (node (lf 135802505322663) (lf 9371846805035894243374) (lf 135802505322663) (lf 135802505322663)) (node (lf 1728715) (lf 140753058463752) (lf 1728715) (lf 1728715)) (lf 14020088513050675216444)) (node (node (lf 963870386017198226) (lf 9298077826646756917264) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 2089151) (lf 891797947766325260) (lf 2089151) (lf 2089151)) (node (lf 7315726437) (lf 9076545764274534137878) (lf 7315726437) (lf 7315726437)) (lf 3227941)) (node (node (lf 8412526040113556504708) (lf 98967589650476) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 127557845983430) (lf 972868789379727398) (lf 127557845983430) (lf 127557845983430)) (node (lf 68727060930637) (lf 15838576688) (lf 68727060930637) (lf 68727060930637)) (lf 3318163))) (node (node (node (lf 4764917767) (lf 11544059948) (lf 4764917767) (lf 4764917767)) (node (lf 3691421747) (lf 1080962874132037662) (lf 3691421747) (lf 3691421747)) (node (lf 9076798002144061472918) (lf 1098959680723648520) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 138554908754148) (lf 1153056760912593012) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 3288473613) (lf 98966985932852) (lf 3288473613) (lf 3288473613)) (node (lf 1515703) (lf 9298239976024551850036) (lf 1515703) (lf 1515703)) (node (lf 138553499295948) (lf 134149814779916) (lf 138553499295948) (lf 138553499295948)) (lf 14093884496544365527102)) (node (node (lf 5972893717) (lf 139648178307096) (lf 5972893717) (lf 5972893717)) (node (lf 1614019) (lf 891797947900542990) (lf 1614019) (lf 1614019)) (node (lf 15906676901) (lf 17181098006) (lf 15906676901) (lf 15906676901)) (lf 3178801)) (node (node (lf 12349391012) (lf 123156980039726) (lf 12349391012) (lf 12349391012)) (node (lf 112713566560397) (lf 12349300792) (lf 112713566560397) (lf 112713566560397)) (node (lf 8855504637150434525356) (lf 130854232637496) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3391851)))) (node (node (node (node (lf 286739) (lf 3187075) (lf 286739) (lf 286739)) (node (lf 90673421238059478307651620) (lf 112163608428616) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 130856783528078) (lf 1062958374113345606) (lf 130856783528078) (lf 130856783528078)) (node (lf 16175194287) (lf 8781623064364780814404) (lf 16175194287) (lf 16175194287))) (node (node (lf 11476787339) (lf 14362001475) (lf 11476787339) (lf 11476787339)) (node (lf 103916265447589) (lf 1144037459110920222) (lf 103916265447589) (lf 103916265447589)) (node (lf 123709622509769) (lf 135247849455624) (lf 123709622509769) (lf 123709622509769)) (lf 1144050111280365750)) (node (node (lf 10182981059645083369476) (lf 98965710602256) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1564827) (lf 1135039055815114836) (lf 1564827) (lf 1564827)) (node (lf 1153045214564942040) (lf 90169885884436) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3195139)) (node (node (lf 1269899) (lf 7527091320773662916632) (lf 1269899) (lf 1269899)) (node (lf 98531217821732469624815622) (lf 891797948437413910) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040911047) (lf 1107976775717486630) (lf 16040911047) (lf 16040911047)) (lf 3195205))) (node (node (node (lf 1597587) (lf 878285499884830736) (lf 1597587) (lf 1597587)) (node (lf 26941189316623) (lf 16912449620) (lf 26941189316623) (lf 26941189316623)) (node (lf 102762974726248130400518164) (lf 16375832692) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1657386792662138928) (lf 1153056757825585222) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 918813498284261508) (lf 98966985670686) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 65424767508503) (lf 9298077842039919706156) (lf 65424767508503) (lf 65424767508503)) (node (lf 1007699) (lf 140750776483848) (lf 1007699) (lf 1007699)) (lf 1693417238545760312)) (node (node (lf 84023517438318590189256710) (lf 8264916043329066860560) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12685058221) (lf 130852286480392) (lf 12685058221) (lf 12685058221)) (node (lf 1876131) (lf 130851816718356) (lf 1876131) (lf 1876131)) (lf 3195157)) (node (node (lf 29140078338053) (lf 11677319198) (lf 29140078338053) (lf 29140078338053)) (node (lf 48933166948361) (lf 1062939682415673380) (lf 48933166948361) (lf 48933166948361)) (node (lf 7449976939) (lf 1071957873766367280) (lf 7449976939) (lf 7449976939)) (lf 3391829))) (node (node (node (lf 13221666949) (lf 774708756306296856) (lf 13221666949) (lf 13221666949)) (node (lf 1071952929991475342) (lf 1008900880973791262) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 135804250415303) (lf 140753461534830) (lf 135804250415303) (lf 135804250415303)) (node (lf 16443662515) (lf 135255903092846) (lf 16443662515) (lf 16443662515))) (node (node (lf 11745222795) (lf 1135001675037114412) (lf 11745222795) (lf 11745222795)) (node (lf 9076653869361651925142) (lf 8264961099116549947444) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1663131) (lf 7969732107153134878732) (lf 1663131) (lf 1663131)) (lf 141304224719069)) (node (node (lf 1253401) (lf 10200793112) (lf 1253401) (lf 1253401)) (node (lf 17248542905) (lf 1044920335097200652) (lf 17248542905) (lf 17248542905)) (node (lf 7852630117) (lf 1107967979624464406) (lf 7852630117) (lf 7852630117)) (lf 3162407)) (node (node (lf 10846928735012479320070) (lf 11543412780) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 15772262603) (lf 1098969578946330662) (lf 15772262603) (lf 15772262603)) (node (lf 110016382146554406048989228) (lf 2097200) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3473761))) (node (node (node (lf 13355835527) (lf 11677491246) (lf 13355835527) (lf 13355835527)) (node (lf 12148170899) (lf 1008906378532012062) (lf 12148170899) (lf 12148170899)) (node (lf 48934106603593) (lf 972859988789870600) (lf 48934106603593) (lf 48934106603593)) (lf 1135041812513980596)) (node (node (lf 9731948684) (lf 1008906383028650038) (lf 9731948684) (lf 9731948684)) (node (lf 12416622745) (lf 9371846809433940754486) (lf 12416622745) (lf 12416622745)) (node (lf 8523604055) (lf 90169483231246) (lf 8523604055) (lf 8523604055)) (lf 9445881521099734106334)) (node (node (lf 5972893705) (lf 918817891967811608) (lf 5972893705) (lf 5972893705)) (node (lf 1613893) (lf 1044920335231418382) (lf 1613893) (lf 1613893)) (node (lf 1892455) (lf 972867685371478052) (lf 1892455) (lf 1892455)) (lf 3375413)) (node (node (lf 15570763940) (lf 109963242962996) (lf 15570763940) (lf 15570763940)) (node (lf 130306960629901) (lf 891820488761327684) (lf 130306960629901) (lf 130306960629901)) (node (lf 1957999) (lf 1153040264211398712) (lf 1957999) (lf 1957999)) (lf 3285391)))) (node (node (node (node (lf 1138821) (lf 3416479) (lf 1138821) (lf 1138821)) (node (lf 130303739125901) (lf 131954818023496) (lf 130303739125901) (lf 130303739125901)) (node (lf 16309215443) (lf 1107994370387132486) (lf 16309215443) (lf 16309215443)) (node (lf 17114718439) (lf 118760544075846) (lf 17114718439) (lf 17114718439))) (node (node (lf 42334217707533) (lf 16107462768) (lf 42334217707533) (lf 42334217707533)) (node (lf 134702859460757) (lf 8264925065921484406828) (lf 134702859460757) (lf 134702859460757)) (node (lf 123159866687688) (lf 12348489736) (lf 123159866687688) (lf 123159866687688)) (lf 7986913385)) (node (node (lf 83572884127876) (lf 9664364560) (lf 83572884127876) (lf 83572884127876)) (node (lf 2056371) (lf 85221546491912) (lf 2056371) (lf 2056371)) (node (lf 843877) (lf 9932505108) (lf 843877) (lf 843877)) (lf 3482023)) (node (node (lf 6509813785) (lf 7896107267041817853976) (lf 6509813785) (lf 6509813785)) (node (lf 13490512007) (lf 1071941933532561430) (lf 13490512007) (lf 13490512007)) (node (lf 15503777959) (lf 108862791794726) (lf 15503777959) (lf 15503777959)) (lf 3211591))) (node (node (node (lf 1409359877) (lf 774698305241579536) (lf 1409359877) (lf 1409359877)) (node (lf 61026049810471) (lf 138552827412566) (lf 61026049810471) (lf 61026049810471)) (node (lf 65426915254295) (lf 2097307) (lf 65426915254295) (lf 65426915254295)) (node (lf 141303419363561) (lf 134154915053656) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 918828891648401540) (lf 131954482479134) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 93696104730989123407855654) (lf 9372026947921477763116) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1810643) (lf 15972810760) (lf 1810643) (lf 1810643)) (lf 1007723)) (node (node (lf 118207768879251) (lf 810727103401459728) (lf 118207768879251) (lf 118207768879251)) (node (lf 4228309039) (lf 698136016963354636) (lf 4228309039) (lf 4228309039)) (node (lf 1892515) (lf 9002983966861419020308) (lf 1892515) (lf 1892515)) (lf 3359007)) (node (node (lf 10773348927598900822020) (lf 13690830878) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 12101460469257547055112) (lf 1107975678689460260) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 15906726059) (lf 13153894448) (lf 15906726059) (lf 15906726059)) (lf 3408215))) (node (node (node (lf 1006706695) (lf 918841536568459288) (lf 1006706695) (lf 1006706695)) (node (lf 62125695688749) (lf 95663149137950) (lf 62125695688749) (lf 62125695688749)) (node (lf 118211661586583) (lf 1062926485121237000) (lf 118211661586583) (lf 118211661586583)) (node (lf 2007157) (lf 1153049062452035672) (lf 2007157) (lf 2007157))) (node (node (lf 9346855575561) (lf 819750800632234030) (lf 9346855575561) (lf 9346855575561)) (node (lf 1515577) (lf 8265060178308352278580) (lf 1515577) (lf 1515577)) (node (lf 6510321741) (lf 1107962482066325516) (lf 6510321741) (lf 6510321741)) (lf 9445872513900345131196)) (node (node (lf 48929945346069) (lf 100065759117336) (lf 48929945346069) (lf 48929945346069)) (node (lf 140750240579768) (lf 1130537656284774412) (lf 140750240579768) (lf 140750240579768)) (node (lf 7852564517) (lf 107762206408726) (lf 7852564517) (lf 7852564517)) (lf 3309863)) (node (node (lf 11745419399) (lf 138550008840236) (lf 11745419399) (lf 11745419399)) (node (lf 1679437) (lf 108862053597232) (lf 1679437) (lf 1679437)) (node (lf 139104396091597) (lf 1108019656671526960) (lf 139104396091597) (lf 139104396091597)) (lf 3195235))) (node (node (node (lf 40133315338247) (lf 12215148598) (lf 40133315338247) (lf 40133315338247)) (node (lf 1482805) (lf 112155823800350) (lf 1482805) (lf 1482805)) (node (lf 53332287348761) (lf 11006148616) (lf 53332287348761) (lf 53332287348761)) (lf 7986896951)) (node (node (lf 1543675923) (lf 112163272949836) (lf 1543675923) (lf 1543675923)) (node (lf 499763) (lf 9298167919530025418806) (lf 499763) (lf 499763)) (node (lf 1843423) (lf 1107963581577953294) (lf 1843423) (lf 1843423)) (lf 141304359002337)) (node (node (lf 119307280507029) (lf 1134990677302820888) (lf 119307280507029) (lf 119307280507029)) (node (lf 97926681115943859833552900) (lf 1107970730014720014) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7047274535) (lf 108862657576996) (lf 7047274535) (lf 7047274535)) (lf 3408183)) (node (node (lf 11745468587) (lf 123157382692916) (lf 11745468587) (lf 11745468587)) (node (lf 1062970472097464460) (lf 1062957274601717828) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 69826572574767) (lf 8707755023276515573828) (lf 69826572574767) (lf 69826572574767)) (lf 3441009)))) (node (node (node (node (lf 1138823) (lf 3539325) (lf 1138823) (lf 1138823)) (node (lf 846771849111306380) (lf 117661435084876) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 64327403610181) (lf 14496784472) (lf 64327403610181) (lf 64327403610181)) (node (lf 1974385) (lf 134153707094086) (lf 1974385) (lf 1974385))) (node (node (lf 95117487743115) (lf 16912449603) (lf 95117487743115) (lf 95117487743115)) (node (lf 9002857885867424759956) (lf 810742496564248620) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 123159866572952) (lf 972885277557686280) (lf 123159866572952) (lf 123159866572952)) (lf 7986683961)) (node (node (lf 98966248267908) (lf 138548129792016) (lf 98966248267908) (lf 98966248267908)) (node (lf 9224227824150015983770) (lf 10402267144) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 876647) (lf 8707691946493453205524) (lf 876647) (lf 876647)) (lf 3227913)) (node (node (lf 158336117047312) (lf 918817892505059352) (lf 158336117047312) (lf 158336117047312)) (node (lf 1646665) (lf 1130494776941264932) (lf 1646665) (lf 1646665)) (node (lf 7584161865) (lf 135251071254566) (lf 7584161865) (lf 7584161865)) (lf 3408201))) (node (node (node (lf 4630618117) (lf 107212048072720) (lf 4630618117) (lf 4630618117)) (node (lf 91277957943850287122169870) (lf 139653010145376) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 103367511432038939215151126) (lf 1062977065811017832) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 140753663541484) (lf 130857453863016) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 25840603750407) (lf 878297596391964716) (lf 25840603750407) (lf 25840603750407)) (node (lf 101717107859607) (lf 9371765740242601426990) (lf 101717107859607) (lf 101717107859607)) (node (lf 1827027) (lf 1044953867785797640) (lf 1827027) (lf 1827027)) (lf 2056427)) (node (node (lf 118209782145171) (lf 900799095949033488) (lf 118209782145171) (lf 118209782145171)) (node (lf 8523341871) (lf 747682759690207244) (lf 8523341871) (lf 8523341871)) (node (lf 1990851) (lf 90170020102166) (lf 1990851) (lf 1990851)) (lf 3178785)) (node (node (lf 12148056197) (lf 16107044894) (lf 12148056197) (lf 12148056197)) (node (lf 128107668906183) (lf 1130511269750145062) (lf 128107668906183) (lf 128107668906183)) (node (lf 1941613) (lf 1044943972181000240) (lf 1941613) (lf 1941613)) (lf 3391835))) (node (node (node (lf 1543626759) (lf 1135014318682636312) (lf 1543626759) (lf 1543626759)) (node (lf 11216124826914795126800) (lf 900818886352863262) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 9076798002144061571270) (lf 828743699054886920) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8389566517) (lf 1153056760107286632) (lf 8389566517) (lf 8389566517))) (node (node (lf 26939175854089) (lf 1080959579020197934) (lf 26939175854089) (lf 26939175854089)) (node (lf 3825639449) (lf 1135006070466052148) (lf 3825639449) (lf 3825639449)) (node (lf 8389369933) (lf 1153029266142167052) (lf 8389369933) (lf 8389369933)) (lf 2089087)) (node (node (lf 31337759301641) (lf 117657945423896) (lf 31337759301641) (lf 31337759301641)) (node (lf 565315) (lf 738675560569667598) (lf 565315) (lf 565315)) (node (lf 15638241477) (lf 129752439291926) (lf 15638241477) (lf 15638241477)) (lf 3457325)) (node (node (lf 12416508069) (lf 109962840309806) (lf 12416508069) (lf 12416508069)) (node (lf 12249124496039062568972) (lf 129752774836272) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 130307497500845) (lf 107764488110136) (lf 130307497500845) (lf 130307497500845)) (lf 3211625))) (node (node (node (lf 79791760533807327459983364) (lf 13422362691) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 31339638464533) (lf 117653516222494) (lf 31339638464533) (lf 31339638464533)) (node (lf 53332287332425) (lf 101158828245000) (lf 53332287332425) (lf 53332287332425)) (lf 7986667575)) (node (node (lf 14161191059) (lf 139646433132611) (lf 14161191059) (lf 14161191059)) (node (lf 94905178124558540946620442) (lf 1135017065582329928) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 2089183) (lf 118756785979406) (lf 2089183) (lf 2089183)) (lf 17249067233)) (node (node (lf 118757524684948) (lf 774702704428941336) (lf 118757524684948) (lf 118757524684948)) (node (lf 918844288368394372) (lf 828747553519894548) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 7986798663) (lf 130852890460196) (lf 7986798663) (lf 7986798663)) (lf 3309881)) (node (node (lf 8633859947400709554314) (lf 109963377180726) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 13624729743) (lf 1130537660042870852) (lf 13624729743) (lf 13624729743)) (node (lf 110621361578709332567834670) (lf 127556503011396) (lf 110621361578709332567834670) (lf 110621361578709332567834670)) (lf 3506547))))))
set_option maxRecDepth 524288 in
private def p27704 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xd847e2c435071510ce1b0857f08660e3a7d8cfb10eb1046e00a8021052a046a7e1c0f71a1d3f063e387569f7f16343758f671e6b14e430e444d80e235ac0398d770b0631dc1d4806b19de01540b780dd1e690026226844909a1001e0388d6b00e635dc2c1806b19de00040038009045e07443ac87890f3a0e3c2188433028e0b0c6c14fbd807635d41e08d79073e148c7ddc16f0109148e0748d6c8a3f148c28f8fb9846207427dbc5e51f6b14e43334fb386be155420f837488cf35b463b839f077a0f046bb8d7900ba05cc2338d7f0af603a479a4fb18f121e747a7446798ee35e40b9805d06ce35b40d3824919de037c04287250f121e7463b805d06c20e2c6bc84331b06119c32586138d463602233c68f0c26150a232c465097e119a7d7c64b0ad2150a7d6c42106e93eae24f839309313a261b38e889f2f0acc7cb4fa9807200d46664fa782c210d44cb4fa58afe10e41c742d38f8e1c8a168c2d106160b4a02fc05f032204ba7d1c05f0112004a7cbc1a31f2d3e861a38e6e9f3f20043964f9d88a20e727cdc019002a050a7ccc01502893e5e2bb806503a50a9609887550fde1cd2150c2a506060a827cac4fb0726117a76bc4f50a1919c627b851082970d3476b4147829600840a3466b879a102a2f6c6710a5619aa2f4c5ed0a5217a27c9c4e30e0214427c8c6b109be025c36d85cd04223e3e40d875f8ff61d7a048c411081202440694f8d83e608fa7c5c56d038d3e2604580ac9f0f0d241654f858a8200c27c1c0fd02893e0629385290c393a0611f86b31d013dfe3c487e29efb159475b4f7b8e1a1f720dac1a1007a08340da4f7981fa046a7bbc08b01a53dd627d84d08163022c05846958c9619b2348c6910a661a52310cdc71b9218846e24f7386ce15941f683849ee316540ee4f6f89c23c3276dc3451db53db625a84b908113d961b384e1070914560cd8f648a27145425a8512905b20b43c3c2ff0f161e1a7b5c2b91ed3209c3bcc8090ef13d9e2c686eb0d1d3d964b0819513793d8e347868d059211827b0c3450c393d7e04580ae9ebb063c0574f5b835207e40184f359e9e3cd40424f3980ba3ce27acce7105e604527abc34506a53d5606580f09ea71c6c386c70d0f2a3d3a7a8c5831e9f0d841c6437d86ce0df27a6c36100d20e3a7a5c04f022d3d260d385910a853d1e0d18159056601f47a2c1d31e873a1438d49399e8624e432e89369e87197c33189489e8302043a2c7451e7f204438e476b90021daa79ec5a103a23a143ee4f3b81ce339a799cf291e66020279cc361071a3cde0408f358f2a3cce407871a9043208441187ac9e631a5c61a4f2f83ee092a796c8190f6320243d84e7b8d6239ea795c5430d7a19442684f2986c2068c3a7879503a619fc1c74f27878216aa792c04f0705193e32786669e472064403c6ab0e2b1c544034f2189b21b0a78fc35f06e50e261b083889e3b203c3ca4f1b935e065c4a94f19897a133c1f94f17834206d2362c6b10d893c5607180e919a11b0e35886c2963711a424d4b199e262c6c0a88b189e27058c0ac8b7a9e2316142d5464d8d7a1932787c5630ccd3c3627b850c8c9b19342684f0b83ee023c06940b781fa045a059c0b3002e02da782c6bb09fa1a2c37846db864e173436444a58d760d1c27c86ff0de2163419684e30db616cc08f43e389f23c121efc3df094a0f8a784c4d508fe1412783c4df0b8e39ea782c6bb0dfe3c0e1a386f29e033b1439d4eff92c606544df419b833606644a7435d89ca1b6a08fc6b90db21b6c32585630a85046608c8019023d0d6e1ae830106b53bf6027837e9df739d43e44ef9869a1bd277bc55f06f93bd62a681b49de7113c1ce4ef184da0b32777c0fd02911bd635d86f49ddb0d9c0d2805100613bae2b283e906f92dce2b283e907092dc65b98b7109a13ba62b6805107011e463e387909dcf20443a2474d8c961a4a389c7130e99024e0c780929dcb1384771c3cd07e53b860dd80309dbf069c0ee4edd81fa050a76dc1f704a13b661798ea69daf1aec27f861b0de53b560d3859703b91ca640087289da70cb41ac47318fde1cc23f6c8010fd93b4632586669d9f13841f94ecd89c60cc4765c6b90db53b26408878e8f6b208c3da475d902e1d72763c7b51046204a3ddc7d30f753b1638a87b89d871eec3e9877a9d831e443e3874a9d7f13941fc4ebd86563a7a75dc78f10221f7a75cc65f064a1b1a75bc5b30bc93ad63fc862c8edf2084411876e9d6707dc1264eb18b0e16aa757c1f70bbe06f41104ead8aba19a429985aa9d57163434747f99042208c3f947178e2e1fe2754ce7510253a9e19583529d4b0bcc1a94e6f85de39ba751c2f705713a860d481ab063d3a7e0fb82249d3b0f442684e9b860a093274cc6b90666178436e47198e321dd415c4e9783720cbc10f4771902e1dc274ac36b06da1342749c413087d39e673c86309d2317241084e8f883a1342746c26705713a2e17581829d1315a41c14e878e863a16407874e8fab1c343ea85249d033a043734e83847e3a0641487658ff61d9273fc23f0fe61d8641187609cfb03f40184e7b8c5a1b2473cc7f5102b205c40a473790461cda73bc82b0e7b1f4c39e4e7590462082739c303059939c61768e6f86520d4a736c32f044133966718cd10c463392735c5bd06321342734c3d30811) (q (ReplayFast.packedGroup 6 0x3fbc6bc851b0e4a1e243ce84331b0604ce32581328a3705bc04241338a36145c39287230f121f1c3ce8757071e3f442188435026635aa7f7c36707820e0c02580f312253fb640887d70a49000e00180c29fd70a543364fc582c6343a28fc7971ea1097601380b4801f35ec007825d0a3e360c7e28d7303c635ac0d1805b0b023f4e36887230f8e1d5c5d54fc59f8a35e428f8fcf8d3e360a042c0850002021a28fcfc51af216242ad8fd31ad6016c368871d0e4a1c8c40887890f8e1e3c3f887571f9e35cc0088d75077a16ac30f86331afe35b42be851f046218027edc3bd0b553f4e7f18fc51af23f3e2ad86a31b0a17f46c04fcd86be00ec1ba4fc58b120efc2ad8f3e9ef305d4777425d9af609740074f3f88ce16aa3fec09501e51dfe1b38fda84bb35dc02e825d1ae6078c6b581a30b061dfc7ec81d1054e3a3c7ee8fbb0b0e361431c8fcd0ff93a3e2c18f388eff01741b087590e9e1e24407879d0e360e3c042808108fa0b867ee8d7884bb01747e28d791fba020439287890f3a3ca402e8fc51af23f7404087230f8e1db43bf87250f121e7438e88110f1e0d842ad81a70b160b8415381dd045635b412e82610402187c7938d7506e60f5c2f385390b6635fc2bd838f1b0a19fc7e98d8285c3162c7ee83610ab6119c7938d7506e60f5c1708d830d3236046c286cd0ddb3ed42f142e18b16119c7ee83610dda0b840a7815f02d234fc68784531ddd0b861b0855b1e4e35d417083748ddb3f742ad858b1e4e35d41ba82c91a7e057c170cd850bfa360433182e08bfb192c366866688cf18e46c241338d260b2469f400f9af635f42338fcf1af2003c6b5805b026635cc2fe86d08b5b16b41188d7e8bfb1c8c3e387570e3a20443c785fd0dda0ef46ba835f00760dd41b98fb3084200441ec8d811a1e360c66682950566011c69f81751ef11bb602d81a30b121bb46c18581175707442d687fd9afe08c46b646ed80b6068c0088d750abe16ac6b68d850c6e35fc2be8fb88c07187c36f860b1afe16bc118860280230d7c00846d186d2020434ac033007635d41de855f070517f602d81a30e461f1c3ab85bb83a6073c2be85ad1afd004601d83751f6610840088d81052a343a2d6c40519de08bc6b641339f9e35e402d8173010a1c74408878f0e461f1c3ab805b0d3e1a8c6c28d831b02192c2ae8133054e0aac119845d1a7d04ce0d1858903a615f46bf86370dd616ac1c9868c801f3f8c0d38d7d001e04cc76a4297819a03c2119c58906d20e7434983bd0c9635d407a8d80826735f47e78d790b120da45d6869f0d4636146c18d810aba192c7b3854303fa0f4c2de40fb880a03c207ccf3f0f1d03d601d8fb2802300ec7d98d810aba1a52007c2a71f9e35e40b981a70b120da434f86a31b0a360c6c082c9058a0b1c2ae864b1a7e150c02c8d6d010a1c74392871b10221e2440787d70f1e1fc4399800f0a42004409884311fda0e7401d8fea8023192c5d68ba901ea03dc6878ff10022115422d84d10b760c7c14b86d10cd1004632583690d1a1bb41e98e8e801f16b46c18d810c9615746c28589175a2ea47f7843108aa116c0998131001e03ec07c8ff109a216e46bf80110c462eac29286490ffa205c41286010bfa08cc27986e49fe31b3c3334fef8d1a1b7c3758d7f0c4617f27f6c58906d210c4238839d06ea3fae1de8d749f9f16241b483bf073a11442278d3f1b0601647ef871d0e4a1c8c38d88110f121f1c40787d70fe21d5c3998fcf1ad63fa60d185810566074a7e7c58906d20efc1ce844f1b06114469f8fcf055e3f8a7e7c58906d20efc1ce844f1b06114469f84311f9e3f8e0f18d729f9f01640af8699026236046c28011001e15742d5861f0c6e35fc2d785790bfa19d429244679afa35ec6bb8fcf1af601747ee80810e461f1c3ab8467054e3f646b5858b0e4a1e243ce83611fc634fc7d28d831fd215ec6bf8d850dd618dc0ea83610c3a14e41c584310d193fa66bd8fe79fba3ce27edc04f1fb53f8e02e8fdd01021c8c3e3875708ce0a9c7ec8d6b0e4a1e243f88fe11b0615fc79c4fd98346160c0e9446780ba3f7404087250f121fc43ce836108ce34fc7d28d831fc63ca2233c7230f8e1db439287890fe21c74408878f0fae1c6c40784671ae63f247ec4f299ea235aa233c3611fce360c2bf8f290d3235ac6c0855d0b16069c6b681dd0456098412e861f0b9616ac23383731ae93f9e1b085871fc2114c6b586910d26068c2c186450a4a16bc6bf8fe58dd636127f1c58b034e0d840ee822b1ada36147f1857b1afe1bac348843107153f8e1b0838f08621a4436f86eb1afe16bc31185fe9fc3162c0d382c908a60774348822b0dbe35b46c286eb1afe16bc311857b0bfd3f7e0408fdd806600ec6ba83670abe3f6e1e083829e8b068c0af82ab1e8a02127e7cd771af23f146b98fcf1fb3078c6b54fcf9af23f3c6bb4fd78c6e36127eac22f03a13f1602e836102e61a7c35180851b0a360c6c087250e46161c32587890f8e1e743ab8fd11ad63f4c1648fc51a7d3f4e1b086931ece10c46bf857b071d3f461b081a30b06074c1c782a708621a4a7e7c05d02de3f2a7ddcd771af201746c184330f2a203c38d8fba9f9b1bac2c181a306c23d9c3488539086218741c7822b0f363f040e84fcb810a3f2639287890f3a3d427e3cd771af2) (ReplayFast.packedGroup 6 0x35b40748d6d18ee35ec002839f074a35d42af81e31ad6160c0d185ab08ce343c7ee805d02c6146a3a0c1791f910a961598439054a3f6228dc07d0e461f1c3ab81d104623f8a007c00f1aed119e2af877e858b0d9c025838285571bec04ec4f90a21003e0f3809d1af2003c02e8c76813b0014008c3a918ed003e6b68d7b1ae6003c0088d83013a06762ae8698813b35ec6b9800518ee0e946ba809d02d21dfc687409d86ce35ec002839f0b1631dc7ee85ab07063bdc02583d7199a039403e871d10221c9c6c286391afa082c04e407f90461e0417f40119af6162c002839f08a60b24349852b0b5631dc7ee80e9002201f40a7849a80231c943c487f11fc20b12007cd6d1a7e35ec2c581a71ae600141cf8c77074a3f740af8d7506ce157c793861f01d201f4391871b0f8e203c3b6873307061dfc0258ccd001e0a9c0ee822b08ce3fcc12f400f9a7e343c07b8d7318ee057c002839f026210c40be849a800b35ec0078005033a01bc6778c7700e634fc03a8d6b00aa35b41558d7902c2037c03f808505661c743918d8310221f1c3c787570716145c2be80111afe35d47eb812e855735b41df81a30b12037c1178fdf0e461f1c3ab838b039e16042be82a71b0635fc22786910d26182c29585aa833b01cc03a8c7700aa01bc6778d6b1ae634fc0af82ab00fe35b2097c5890a3501fe0d180df045e02147a181ce800f0d1c37e8358800b35ec007800518ee04bc6b58d770b0601fc0ce8d6d00d633bc02a80df07161d3c407871b01023f740038d788e3f35fc291c5af1af90e2e0d18fd4833b31dc69f8159025e34fc6bb8d6b0b0631dc02a819d1af210d41c5444d81d202121c5c361071e1e54407871b0715067663b8fdd00aa020c39287890f3a0672219c64b0d19067602a8d77025e3ca203fc14f1aee31dc0028055033a01ac0bc813b027205d46778d791a1e037401b807f0e4a1e243ce84330266360c6bf8fe50d2106766bb812f1ad6160c63b836100aa34fc0ce8d79086a0e3c3ca880f0e36053c1c5c523010906760a78fdd1f8104be0f180059ae635dc02a8c77033a04bc6bc80051ad60e2c69f844d1af10e2e21a871e800b31dc7fc8d7718ee06740978d7900e234fc21a806d19de35cc0b9838b000a017c39a87ef0e4202121c5cd7718ee06740978d7900e234fc6b9817300aa01fc39287890f3a3f1a097cd7300aa04bc0388d6b1fba05b47e0412f9fba35cc02a8d3f071604bc6b5438b82be3ff2097cd731a7e057c7ee8055002a00840368cef01ba01fc08b812e85c3156c2d986330bcd04be2c5836100aa1c74392871b10221e24407878f0e1e1e743998fa51b0604bc1e08d75071610c4170438b8e4a1e243ce828386c20e2a097cd0f01ee01b4677858b00aa215414180130c96076c0eb8693130a10c405e812e833b35dc02a819d00e201ac6b58c7719de053c06e8fca8e3f0d847f7419d833a35da170cd0f05c236042aa842506e90b862ae864b0cda199c349826d06620a6a0cecd3f029e31dc6b9836100aa06747fc8d6b0b063fdc3ac874f0f12203c3ce871b071e020c21a82e0833b34fc63b8d7300aa3fec6b5806d18ee053c042871f10021d04677819103393ff60418f431fed3fee2c18f449fdf160c7f78ff69ff301b467780df1ad93fde1558fd8801f003c63b4ff5868e39c24c4c32b043d0a0e6878d731b020a8414189889fe7082c6be4ff186ce0e0a7f7c6d1071d3e7e1c7843109351e660618f9f0f313f9e26384c108bd1a6634c8d808a3f1e3c40880690a3d3f8e7eb8d7e9fb7203c399400f8a46003a7e9c4c708bd153e1b3804b0a9d3f2622982c3028d3f067e480829f7b0f342074fbb82be05cc69f8ef31af13e762d785ce9e7f0a5408c4f3381ee04c2779c58906d23bca34ac3690d293bce1df8f9c97570da42af804b077a0e0a369c36105663e947ec86d19f821e6a34fc3690ab6012c1de854f87da0e0228ec3eb07ce134228dc55f1fb5116e1b48587077e3bca099c57b1e9d003e6bd8133001d0b1e2718f0c858b119c6be423380ba10ca099c51d0a2e04cc16282331b06151428d81330a9e1a7c6bc42338a2e04cc28e8233058b35ac02d8fd284673f8c2a2851b0266153c6bc8173010a119c38e88110f1e069c2a2851b0266153c6bc858906d22eb45d485ab077a35d42aa8d810c96150c2d985b70da20b1476a82330d1e116c1a685fd0de50b1616282c7063d1b462a286d30ccd153e2c483bf1e7d04ce28b8d770266161c7f38fba826735dc099854f1f75180e28b8f38826735dc28d854f1af204cc6ba836700ba1514301808100663ea41f68fbd0701180e28b8f528267017401d8555010204cc6c0454f8a2e3f9a28dc5450a3a145c6be854f0aa236046ba83670a3616241de839d1e6635e43018d830da2016c34f8d6a8da31b4439187c70eae1a7c5d58d6a8d3f078c34f8d728c0716241b383bd073a13ec2d58d7d175a2ea4325845d08aa34fc02c86d10e4a1c8c3c487c70fe21d5c7e88d6b03a60a9c34786031ad93f463258367034e3ebc1e9860709a23fc431f4f3388620ef41b3877f08a2113c1c18ef71a1e34fc6c1804b079a01647ef815301ee0fdc38d84e509c2203c2f6849f0e660bc409882af1ae5146e28b8d7700ba146c2c585871ad6360c7dd8fdd1e65146e02e8d7d0aa235d42a78d810a8a))) (q (q (ReplayFast.packedGroup 6 0xc2cc81ef000a34fc0bc81eb18ee35dc0a483c5071a058c687840d809e02da1c6c05d00060eac2ba83610707003c1c64373842e0c7a0a4c05d00060eac2ba8361057e05e40388373029210c41c78795101e1c6c0b18d0f01d2020401980b6829305e40a480fd1f890dce02e8003075615d41b08179001e3e7a002cc7702b20012061c0e90101001663b8059000616640f781eb000a0e7c0618075077635d41af854b0076020c38e872510221e243c787e30fe20dcc1eb83831b06113c085438380060eec6ba854b073e15cc2d086970c3e189c3128d851b0235f46bf856303bb16cc36685e28217069c00182c11ee21a44115861b0dbe35fc2b886250c09030e002839f18ee0164001859903de07ac6bb83c506c215d40078fa5071e360c218859505821a4c3a686910a5619446c0854903ba000c2ba8361001e0e3c2188367175a2ea40bd804f09320e1427c8f6509a20f9c1f28fa91afa020c313805f8e4a3dfc2d0400598ee000c2cc81ef03d60014153810b1aee0da403a85971daa0e7427d822b0862113c2228d83048a030c687803701ee0e0c1d8805f1ae9100e7bf872480bf000c2278d830ae6111421884fb06d201645d68ba901d201f4392871b0f12203c3f8873300be33bc1ff840509a235fc77586250a4618021c1c05901061c6c40780e90e66017c67780cd0cfa2502061c003175a2ea40bd80c304c319f44ce42458c363be2085c05900060d842ba83ab001e3e941c78d83086216543a686911b02152408581dd9a1e00dc04187250f1236143f186eb0b4218946bf410b82f6126a007c00307561e54407871b0899001602c80051a1e00dc07b800f1aee0da403a8597073a10c409887350fde1c84208400f800a343c07b803700b2000c1b085750756003c04182f105d61c743928acd10221e24397879d1f4a0e3c6c184310b2a1d3408586631b0100160bd800f1aee01d42cb836902f6000c5d68ba9073a13ec222800501870ec46ba8efd093e1384206400582f60012007c00307560016173898c800731dc0ee805b034635ec007858906d200141cf80031a7e01cc34c839d0d2a3bcc6c184fb08ae35e42c083af1aea157c7928d0f1ada05ac122826103a200367a1807c8007000c0ee8d7b001e0da4002839f0566360c0068d79075e35d42af83831af6003c002800303ba0acc6c1800d1af20ebc6ba8d6d0abe058402d81a30b120da41cf839d0d2a13ec22a8f251a1e03dc122826100fa1c7439188110f8e1c3c3ab81d10a4215f46bf840519de3e8c06142619af6157c0078369000a0e7c5d68ba9080509160ee85ad001d003600182a703ba016c0d18d7b001e1624002839f08b6113c03786930d2233bc29585ab0c3e182c6b682451afe08bc2be81d08007003c0028d7b1ada000c2af8d75075e35e40068d3f033b01cc779400d9af635b4001855f1aea00ec0ee805b0346003c006806f19de037c11781cf0e9e203c38d815900f900360028d7b0006157c6ba83af1af2077402d81a3001e116c6c18581033a074a001c1dd00b6068c6bd800f0b120da4002839f175a2ea40018d830b02074c3a7880f0e3600346bc83af1aea098469f8073073a1a5427d84571e4a343c0b5807d0807037c0728cef199a0ffc02584d107d60e02130c005075e35d40ee81a300b616040e987550fde1cd40078369073e10dc0b082608237100c268400d83ba068c02d80031b0616040e9874f101e1c6c3a888110fae00141cf8d7b001e16242d5800d1fba16ec039806f1a7e33bc06f807d029e054c687811b08ce36046ba86470aaa0d7c28d45bb83ba068c02d80031b0616040e98d7b001e3bcc69f819d82b235ec7ee874f101e1c6c0ee805b0821000e002839f1af6003c2c485ab0c3e077402d81a30d3234fc0ce8d79075e05846ba85bb00de33bc11781cf0e9e1d4c3aa880f10021fbc38d872d0e6a000a2ddc005073e003c6bd85890d3234fc0ee81a30c261cd43f787550b7506760ee805b0346003c6bd845b048a01bc0ce81ce8d330da4039845d0739000e00283af1aea077402d800f02c2184c0378cef01be08bc001807c8c2735ec007858906d200141cf839d086209860988f251f8509163a7880f0ece07746bd800f08b601bc67780df045e09820eecd7b1ad6078c006419d845e33ba006c00d03cd030e5d58ccc801b35cc63b800d18ee35e47e78d79001e0da46bd8005075e35d41cf8ba9175a162403a839d09f604bc22a86130abe069c7e88faf0ba23bda006cd6d1af6003c03a8d7308b6360c0ce8005073e35ec00785890b5635cc03a8ef31a7e016422d8d83055e1a547dd8369073a10c40ee8cef01be01f438d880f0e561ccc098800d018608d47f141dd800a0e7c6bd800f0b1235cc03a8ef308b6360c1b4839d088a13ec5d68ba907fe134434c81a7175a2ea438f81dd048a09046c286cf0bda193c194831e8e3f3614367864f06860b3a007c00f18ed146e2928d850c6e18e438f400f801e00146bb83a51aea35ec1cf855f004a0e0e00a8382898320443f5441181d201f2206c3cd09a1004620684c10821003e6bb8005001e146c0088d788f03203c395477f841615441ec8f9c8a3735b40028d7b18ee01741d28fdd1aea119c687851b0ade162c2c28d6b1afe068c11881d10e9e203c38d80e902c601f2152c05d02a603dc152451b98ee) (ReplayFast.packedGroup 6 0x31ac034806718d131ae6a18c7b00ca31aa6a1c05900b601746a14fad8ab200f27d3c05701be01f27d2c1691d221d140424e7d80d639f27d1c58303a13e7e01e80e51e813e7628b81d09f2301b42db4f8b807203947a08f269eff038c0424ccd884a33327bdc5390cd924960c889249ee301fc3ad8210836709fc0d94ec39d8610fa7b1c757073e0b4c0404f538aae0a1403e8745036d3d4610080f101653d1e023811c9e7b1edc21d4f2980960dfa793c54d00793c962b6805107093c1e1a18e6e80bf15d41d580390a9a017a782c5390a5219b2781c54d0ae218943c9803c81af00d402b80d69dfb11441dd87fa80bf017c0404ef98ada01447f84ef788961114268410d821a06da210c55908413bd60278e888f7f1eac3df45bb87ae1d4208dc3ff023515f62be85ba9dd30a047744ef38aba16aa777c3d71dd7156478f4ee98aae06da771c3cf0b7935e613682ce821b35e40864ed580962dca75dc0811e86074275cc3431ce13a6678f8ebb0b4100f601e82071e2d3a46021827f036d39ae05483f49cd304dc08247939dce1f7c2d04713808a1564210827f0f261c4c0db4d8580d2160c2dd442188420dd25d6c5851759360e2ac8f171d820dd2091c1230025360619583531aff0c341124d7d89f63ef26bdc4fb08bd35e6398874887f71ddc15c43f587ea12e41fd4d779dc60f3425a84088b6f09242c88ede842f0ba41a9408d842e16dc046479986860d52031c063026608d43cc41fd83fa150a6bac4c5099e102a6b9c5310bc5023604681fe9adb0d1c1ac4d6b8aca0e1269fc6510215343e78e878899df13841f84ccd8aaa0dd263bc55f07012eb631b85aa9757069c0184ba98aca1c7a5b9c55f1fe12b361e88092932f2e945d384d0893b13dc24e498d88ea122c4cb452380c2148a4c2c57703a125062a585a090ab163c1ce46d18da21e52411c063101120064008788897f12fc263840a902f0f5401848118e0e0d6a407c4e10a2120263c48583045e20063ce872103a11ffe27b866a8ff7165c1ce47f18b120e72391cf0d09ee1c8a226ce9508991fbe1b38f248fd716547b147e980b23d1a3f3c6b11e0d1c3e2bb870e8fcb0c9c7c847e38d7e39aa3edc3271d211f6602b85228eff188c3bf47d780b60e2a369c0690da51f4e0d08ef48db71ac436d44a5894a0f8a3e8c55f1e4d1b2e35886ca836706840d941b7834206da1bbc35f06ed064e0c38192839f068c0e7438f86c20e3a0e8c1a303a11b8e35986e28dd31acc37446e58d661b92370c6b30dc11e2e3588eb88d8f1ac4363439186c20e42364c6b10d911b9e35986e688bb0eb422e477d8f161df23c2c7d30f091f1e3e987d08e231f1c388479b8f8e1e6a3e2c7fb0f891eae3fd87aa8f471fec3d147a190121e823b9c8090ee51f0e40b87c28f07205c3c1470b902e1c2a3d3c8170f4d16c641185b08f7b208c3de477590461dd2393c8110e4d004e40780128c931ffc32445b18fca16c23e2c7e90b611f0e3f385b08a4b1f6c29247c18fb21492259c7c109651efe3e184b28f7b1ef425947858f8a12ca3c1c7bf09650bfe3c282fe8e171e0c17f40138e16004a388c71100251ee636685631f6d1ebe29c85e48267018c099479580d23f62119c3a904651e3e0d28f8a836b154c0da478980d23d421aec6b906b91d9e1b38efc8eb30d1475347558d763c0a3a9c36716e51d461b38ef6820b063408246558d7a19520ffc1a903fd1bbe35d86ee8de31aec37846f38d761bca0e3c1a5038d0dfe1b3837e870b0d9c1c245bd8d7e16f236cc6b90db11b5e35c86d68dab1ae436a439d86d20e7213ac1ab04e910761b6841c8dbb1ae436e438186ce0e02122c4ff04891a662c986988e9f0d2c782474d80ea3b5239ac3671dd11cce2728e9884530c4c18682cc8447088c182822888bb010c22e472f804e02b2396c0cd01dd1cae2d985e28e4b12d4391c4b90815153e2b2854e8e431e243ac471f879a0fda085c58d02151c3e0d182310c4a3cf2367c5b31cd1184e2ba8fb08c0b15d47bd4601898e11a22ffc3cd081117f6228849a8a33205c3d7445d86be152c7d6444d8c9a1344080841c86eb0d7c1ba41d38346074a1c1c5751ea5042e375868c81af035c040408780e2069c1648f708007000c6b6400f8ac617f2002c5751e9d000e3008c77000a021c218800f1aee000c2cc81eb021634fc22e86050005042e00183b302c2113400186050862003c6bb807500060ecc392878902163b5411587f10fc6165c00186a11b0236143258f670d1e35fc36f85710c4a17fc28c85a08217042c001400f80060ecc1b0857500ba0e3c0b7800e82170b0430240878c020e0c0018c77000a0ecc2cc81eb00ea184c69f82bf02161e243928f791a1e00dc0b580e9010d1a5601b816b0105042e08580028c2701d400183b302c2113439287890217042c302c69b1b05042e3f8810a819f033c0184383800631dc002846b0b3235dc1e3860103d60174001857506c20ecc3028d0f02d60e0a302c003076618147d38d3f00e20afc777460580ba000c2ba83610766053c0ba800f1a7e10d41c74601800600143528d728b77068c7dc45ad887612cc3dc88090f81148e2bb838a8a37152c2b886250b4100160028d788823039404041498c9615a47f54005800616640f781eb000a34fc0bc82bf02920e3622881468293)) (q (ReplayFast.packedGroup 6 0x1acc33e8267105a1b92508c6510839265624089948e9f0afc0388edc894b095c802426184c226d455d84a520ee272c3a78959a0ca28623a7c3270e9e2206412881510fb3f54508474f89e60d047fb86e70bee40ea252c9b520ee098430f8abb12b2272c440887d14360d1c25286ff09f2286437883270b9219cc33884d309c21b242f48a111032121c32e87151cc21aac2f682d70c770ca41ab42ab86523f12130c9b5157641dc50b82610e0e144c0c389cb110221f450d84a507c641cc00382ab1432183450783210652134c35889df0b9a27bc568849b067a07cc365874f10263ee44ff4261936a13cc36f8abb20ee1c1c289881108d60b5c84284d309c6422417189ff0c76266c13089948c770b5c1a081251396286433e83270c763ffa844c9ef023217b44ac8a191422197c843c1091a7942164da8ff320ed420e3558fc90dc9420609686e920ff39dc0c9409d8dfe027283ec343209541ee03f875b041d41e627f8754a0ef25640cb8a149fef3fdc4ac42ff8ef20bfa83ac4e10ce141ce27082aaa0e317dc371506f83aa0932354c2670676197c16d867d050e1aa415b81ad0b3207240f4506d820e11ac0c242cd860a0c0418181d5049a1bac166506b8e060d6a834c4d509021412833c2ef06b5419638284e30ce1418e24386aaa0c30cb437c8d6c9f7713ac7dd421183e6095c108505f89be1b6a82ec3cd07e1080e17e8203050d416e238865d0d5541662098471087d1c063808670a0af1ec4215409387aa024a82ac7110f813a8e2778ea2842f0d0c10b505386860d62828c2ed06b5413e066824a8c771ddc3bc8775102a209c40186c90dc61ab42df85ef0b3218ea55dcabb136941363dd843e87c33ad431684a907c21fd2825c2e706a541260dc826f0535411e2758fc09043104c238867b0856208437246f789f21bdc288504589c2143281ec0a52079410e0fb80cd0c360d3412850418b1616aa81fc5f70dcd40f604f8030a0770a5c4ef4093818e024a81cc1b903cd40de2b28ff0a06b13cc7e0503389ba1aac7d886c6a06302a4079502f8b8e0f6a816c26720430c94810473b867213c4096867f03260ae43bc873aa05713cc7dd50298cfa1b947e486a8a04f183c1264ea38cf61b9255dc32b1d462c0c55d5025830e1ac426c8325204701fc409878a95772aec50d502185121dcc80fc8190d8d39e6179818296070d1c7524aff9cf21b0a56ac2f306ad244e50a819912252aee1958aff15762b541a98343061a0c2c30f86df06b61c24279834113fe19f437288270ef2406c4f782db04ce2c0c15b901d8b3207240f6501b8372405480cc6cd04412c0e1958aff06a60d0c4ff84f3068219f437288270e2a1de41858ea30d5a1aa42358657202a2c0c4f7501583720a72581c267057204840c14aff85e63a8a576c32b1f892b567518fb715da2aec7518ad505d20bbc4ff901714312bb63818a1695ab13cc1a0832b06a60d0c80a901916062bb456a867d05b61b944138aff0e2a120433186aaa03340541958353068627fc80bc4f31f82209440a8a1509b21e2c4f7501586560d4c1a189ff143213cc7e08825102a28441958353061a197426e86c30b7e404e0dc8220a00f0bcc4084abb9d463edc75182f315752b063318afe95771c1c50b875909e60d0480386e70dca17dc339867b0cfa13dc5608abb027a1244231900d896e3c32803d00d0bee401a806c75913bd401e3828a19201a03cc4148765104a20541a0832b200e244c05d8259047e07c411285bf201d4036412881506560d4c1a1900d141e02a4270882b0e7a13cc1a0891313fe02ec0c9812d142640462488f0ca01f1b2426e8a10a00f0be48038912a01b137c2e386c30cba2842805c2f30eb140260368030a00f096405d823ea00b17dc75a4faf8a563eba568c65d0cbe2b42751cea312b1098632e82609ff320744cec7c70a0909864ce82611f963f02790cfc10cba209440a8f209d47065c1958ff71d463fe450a500385ba19f47e0865d090e3f2a7fccff90e0e0d641a1881109e60d044ff81251ffe1dec39e8193200302e40784fff85ae0bb44f7867d1d193ff605482249d473a8c0548a17142a3fe4270834109e63ff407780b90dce209441588150e7a064c0938125142627fc27a8eb90a2228444f7870514323fee26e878a9d47283c7fd8a15142e13cc1a08fff1ffa13cc1a086e7104a209c41588150ef21cf4800835b06a61c141a18a1913fe137c2e3812505ba19f475186c8a0030d0416b90010e0a286426f85c70f161b244f782f71d7227fc092867d0571400616b84f306820d647e2834313be27fc092867d03260af41178d511bb61d047864fff89a6138c5088a190b8e3ff43738825102a19743614ffd8bde17dc4ef80cd1db53fee50a8ff99fae286a75aceb50dcd3fde0ca891287c31e9c1f04ff38e0e19c27f7cf8f041d3fae3b2823c9fcb0cb47e24fe38c9a19b27f0c825102a1e2a7efc2a31fbb0c4c1104fd986a60c341104fd7868e1bfc1ac4fd589ba19743634e658cfa39927e8c5cd14813f3e75486c69f971aac7e4c715104d3f1e3d884269f8b0d141ac4fc38d021b927e0c33b1f7719f43724fb984ce01fa3dfc7bf07b53ede179835a9f631c5440c47bb8f7620aa7d7c5390bc5350e1a081930dca048433982ce98f707541254c6b86860ba41ab4c699a86) (ReplayFast.packedGroup 6 0x165c5c284bd098a133c26587e3060e0c3c18a863d03c6157c2d487f117ce0a6c2a1827f02d21a1c80e897a8af30c1c18c8225007e20246158b71097a131426784cb0fc600cc59e8b170aa63c5c3a18e850af22cfc2fdc05b0af915e62d78623167a154c0198f170e8e1fb42e78ee70fbe1d0c7ed88bf169e162c0f18edf21122d0c59e81a1003600741838315009e157c59c829b0a8609fc32288c315261f542bc85fb16b21a1455348bf8ae216841cf83b107560ecc5a28b47169a013c77e87fb0e9a2ce459d8431054e01640a98f32901312f4267818f031a3bb41fc8307063208945a48809031e06347768bf29013082c1ec89cc807f0c1c18c8225099e063418784bd031e202445f81a5035a3bb4463803107f20da45d5803f041642045a98b45168e2cfc83f824d0c4608c45a788e10b522c5c1d288dc807f0da418c830f16a2311c5fb8c0f007e09345e5823110e100fe2bd803f03c22cb461f80e5074a01740408625080625025d5c3070632089445f818f031a06944358030917f20241838319044a0634187818f17b222fc12681a700622dc443548bf96e222fc267818d098a063c615840904620da45d58bc296e32dc48128b5096e3081c1058bae966f2cdc11a822f17992cde26784c5097a132c5b0823116e120264048bd8918f2d045ef84cf031a12f40c781a51dda00c41fc8bd507b2221a404c30706320894267818d061e12f40c79091184e426c1259093034a3bb401883f906d2231c59f8b37168a2d1c0308809074a2c5a463c20b118e22fa849c30f060e0c6411290912136092c61384cf031a12f40c7909d0416424c45f803106ce0fe4463c8c707b22ef41178b62a13b2cfc59b8b3d045e082445f5093984e082c1838319044a309c84d90910a5e133c26284bd07ee102c46390932111426e61383070632089484884cf097a0fdc202818d031e2d2410588c721120d9c7768bc3180e00c4001858300d214bc0da83810e861c361cf870ca13316a41e250979e860202463c18d031e231c4648030a11342245a45093899e12f484983f70701424e1de81eaa12306340c781a700620d9c1b4909116a22fdc607803f21262ebc0f08b2d187e03941d890958aea3ce2849c20710d5424625e84cf06ce0fe484890808f271e4c3e95091897a133c1b383f9041223245a48367211142061b483672102082c464908987b22fca840c18d168a2d1c59e855103be07845a18b17169e00ec1d8805d0c4e15d42d087e105a6020c0a78169022e2ce283fcb5316a2151c1838319044a2d040c6830f031e2cfc1268231117e082459e81a51dda00c45a28369168e01a41d1870e917f06340c788bf117a00c2812c2091679405e0ea82eb03d93ffe2e885d50a853eee35f85b909a13ee61b3836b07e13cb629985270cd93b5e6ff8cb3074a3862583c1d5049d2c0629385310bd618f2365c4dd0cca1b2c7968b00960b3bdc2054b01882611cc2154aef868241fa575c06f08d1094e26b899c849f094c186824e8db7135c7fc86da958f03342054ac5832210fa37dc5d707e1183637d834d8c1a0d32561c68b20392b060ea822904992aee05c80ea943315840e347018cf641621a6c34d0de51bde27186f68d53138c380462b89c23b5a130c9b51576098431586a8942f0d1c37f875e942b1c1c28949df89c63ee239dc26705b602ec39d488189b21e2a43ec65f15811aa64e582f30d5221f450b906b06b61bf4440832913dd220610b8a151ffe286450d89ff09da22023f2c1f304aa1f92354c6a910fb3edc3838a168d53285443e82f30d522b0c4ef833506a52b0e8428b0493bf40ec179906b000e085c5838ac713be2bba354c341142a21f481d84ed0646061c3548ac303e6085c5688aea8d5340ec179906b042e1aa24efc1f304ce4092354c34109da0c8c0c389ff1f762b44412882703e61dc43bc87150d522b12489c419020921f6276827705e60c0c180832d142e28647db84d90dfa286c1a090170f1627fc4098e750dca19cc33d90888c5726d4315887d1225256627d839b0cd521f61308b01143626d41308abb13962564840832705d213cc1a0887d102639d437289df0ce619ec509813d211b0754168508194320cb43828c6a92b327fc4ac8abb13960c9c4da84f3110322047e0500f89e60d0434090808c5709844da8abb0c56272a580c6ff1f6d1d7e19482ef06ad18ae7db908d0c561bfc3829091104a20543af8b07064e3f54580475f8e0a209440a875f0b920c9c807475fa0762b1412b875ea0af415c40c5091a11a0bcc7ab862b0dfe277e50d89df211f17dc802508d8c560c0c1808321065a0ca4179835b0dfe28642e489ef1436197c1a084f30d8a204c73a86e51f8219cc33d89ff2113284c80ec13d059d40161a084f30dcd1d7e279834103e617dc37388290eca400411f462b8c56272c19683211432401440d875f0b9203cc0788095019a08444ef462b939618ac2e585c90b7e283c50c84e50dba0f341fb83f1014e3a22315c2f31eae285427689df067a095c0f990890bee1b9c41487650e2e08f480e862aa11716640f65089943642161a38352a0ef0d1c37c8356a0e70ba47ab503b85e63d5a802c5c90d92136450a4fff864e28627fbc3451cdd3dee38286d91d96158c7bd85e69f731c147654f358a663cd27b8c4df0d913b760f98f7095a3)))) (q (q (q (ReplayFast.packedGroup 6 0x2d82201c03500762d121fcc307061e0d4a119c55b0bce14c42d541239d0e0742076c039006a2cf2072c05d1e6e08ca007cb27060e0c640c7818d001e0e3c776821f01ca0e7c5ec83b3075606fc60f8b491f52000c60381a1040e3c9c20288550e861d2c0768b6908a20b4c41b89230112015c5c881231f4d0396007818d031e0394776838f964e0ec45f940e5801e2f640728b2684bf03cc06940e5831a063c1d983b1075606fc5f98c1f16923ea46158003180e0d9c31282071e4e1d1c3a5876b05a6097c1188bc3034e3bf40188b91009e00f45c2400f969216640c6818f01ca3bb40078053878a0982007c4cf097a063c0c680e51dda0fcc0058567034a003c1b4803100a616cc1fc405381ca2f6459381bf00a6063c0c68eed183e108c5f940e597b22c9c0df805301ca16dc0018403071d003e5ec8b270c3e06fc5a48035001e117484a85b78b32133c26284bd0996265c7c58f0300b6015c02c8c1117822d9c5c785b7057e07ba02fcbef00be2e8a22ec035037e06340c78eed08ba42545f7445d806a301c2ba805d01e9003e029800f183d0e3e7c58f0300ae30ec2028b6c801f2f645938b490806000c2cc800b17b22c9c5a4838f0c82187c0df8369031a063c0d28eed006201342118bf9170215c422e85a10a92003c5fe45398a7217aa007c00b0d9a063c0c68eed001e300434e8be3052617b222ec0350fc20b4c343442386d200d422e87e105a6108c343cf7f007a053c3228b9088bb146c615438f8c3e06fc2018369006a06340c785b30c6a163c1c7871d05a63b243f08bb9034a159c77684230a8630144a08ccd0ae630bc3258c32884706340c781a5006201345c2438f806a3dfc06b8081029e0164322838e88073c9c7c58f030e96015c02c82d31efe053c3228b97071f10145ae40f588062502072c0352129017e02e805e81b7133c2628408810701a438740638112036c031405397b2002c18c818d060e063c0298083162e2c8c2b28eed043e2c747818b2f0b661a845988b350d9a18d42f2408397b2002c0c6818f0d4a1a8434d80831dda03d40728b5517d62ecc7c58f0300b6015c6258bcf16ea0b042db40f596b22edc7c58f0300ba015c6268c17080a2dda072c18f031a3bb41b3800f16b62ee47c58f0300b61ca2041cbfd180a003c600405380161a8434d805316622cd40078b3280a7002c5ec869b0d421a94235803b01ea014c3c68ec91d0a3c743ef851b0846250434380e508ba01741c7847d0105117622e8c128d0f016c0e882590101108e5ec800b0d4a03d40298ec90fbe146c34d86a10aea108a22ec4c50996304460b8c1b17821bac32587ea8847002c072868681eb00ec34d86a10a961c741698ec90fc20dd428d847108ba108c2ba85770d0e0da407a863518a61ca462840f58a961a1c1b480f488470b4c3f0851b08ba1c6c78e8941071e187c211868688bb3134627800f1895108e2c785b306d20b4c3f0851b0e363a1438e8ec90a9603d43ec805b03a208ac202861d16f21bac5bb438f80ba0e3a072cb491856035c2028b6880a700ec1b7845d1f66014c2118b4280a71db40728f7f0102053c029805b179e3cfc5be40538eda0394040805d1efe05840a7818d031e069c0ef874f1706014c3b4476d96722d5414a8119029e05d4041805916751d3e3a78119052a2e623b4c369006107760b98f7f169103d601d80f51e3e0f5c61785630e5231340ee8c528e53158c325800f189e2f4c393c5b31e911a1e60b8c1b001e304a342c18d022d19160c68451028916ee3668319060e1ee42f681c5043d16be0c6818f0a7e3e12260c5310bd5108e0b78f7e87f306ec2f341698ab6026e31985aa807f1e543ab879b0721002e5ec800b184d00f602c815300f9002e5938b4901ca082c0b48307063208940058c07080a03b4485400b899e12f41fb800b01ca082c01f83070632089401e80f3125900f602e80e52112308c028862700be000a005c20b02d200fc01983070632089418a84c1035a154c005803d00ba3e7c1d28bf3185e013c1518b85050a271a01ec00b0b0a039410583070632089401e890b01da101404d8637183500f62a9803d0e960b4c06b85ae813712f418386dd0aa600f43a58791041600cc18c82251826026c26784bd0fa20fe45f783d906ee1974557409b982606b4183831518160ebc5f7804f05462e0c1428423153d002e2a9803d0e8e1ca4072820b006616ec04d800b1f3e0e7c2ae8bad186d16ee2a98033211216ec1cf83bd1f3e017460345af96d2101460344c184160c1c18c8225031a063c0018eed097a133c1fc9089139906d607c808082d32c9c0da822b007e00cc0b48b710006154c78b87470ed606fc12f8623185505a618c830f036a093401f8307044a133c0c684bd031e3bb41fc8169037f03945a44169809a063c0c68eed045600cc2d781bf0c462d24105825f0ed21db426082d30efe01f45c0814f02a605a45c68be30b9f0afc7cd41bf96a62fe410583d9037e07540ef8a9d15520b6c5f445af831e0634776800b169230ac311820b04be1da43939089013515e60c6814f02d2054c5d08b89057e050a0dac809036a000a201c403010106d65938579101230ac2d78b710c46154c0da87470fda173c3b580e504be08c45e1908916e200fc00d801d060e0c6411284cf098a013c204874d13aa) (ReplayFast.packedGroup 6 0xe7c3f884310366000c22d819d0ab230cc5c880f703c62f9c74882af0e863f6c0984083802a03d40054053984e020c029839f0a9e0e3c61140d7834a0124018405380a6308a02fc5650096030a029c083184e063c0298033007600e40a480b50436000a029c0530106017c06b877f06d205ca06bc08300a6017c1b480d702e71a1c07ac04b17e5035e029805f0d0a06340c780d71dda000c6158bd9178615340b940d797aa2ef407a805b17aa2d8c06f808117aa2cdc06b468580aa01d4369405f80a6017c34280550da701bc5ec86d317851a1602f80530d0a1dfe5e1805b17b21014369cb6901be425c3ec468580be152c1b7805317b203d459b868500ae035c06f808081af1c6c1698e850fc2261406b468596c230ac0b9c05b0e1d03d60b58c2b01aa15c43128bc300b603d202fc053010605cc36980d506d21a1c0248c270d0a1f7c7648ee700be02cc10087d300051b4e2028bd90af3037c5b441738106014c1b48687008e2e1402983690d0e020c02380490a9605cc61385790e3a3b24773805f0d0a10140018f510fa51a16615851b17b115e60b1808482e700543ef87e11d923b9c16983750102021402c814f0af22dec2e7864502e515e62bc8089821206da029c083184e036c5ec8053006600ec01c8089031e02d410d8d6b1745017e1eb86d280a7017c0298f73184d030e1f6838480bf309c2d980150d0a017c1eb80a701863b24369c7e302911a160248015099e131425e84cb040202940618ee70fa6265c074909481871a1438e80c28d0b063c02e805b00ae2f045b3824901a5017e0248047009602cc06a805f0e3a0204042805d00b601640a78bef17062e945e08b8f0a963e942e78be480bf309c77386851702017c5d1861f0a9a06dc2f382850ac62ff2342cee71d92309c2a58375212a2e0c5d28ccd036e304c13b81090ac6021433685e705a6192c30f87e1182e15cc4a04423840202d20a4c3ed17e5022613083ed0789020e00587d500da2f0c00587d500da1a140448781084601ac02a83bd0aee1dfc2018035006e2d045a38b3b0da62d4c59c80831e8a15245a1814916a91dfe2bb800b00aa0ef4040871b1d0a26143bf82311e722f5a3bfc577077a3ce46084423801601541de8bdd169e2f24620803508451a1600587d500da02241de87810d0a30345a78bc9006a3a3a342c0890f02002c02a8015077a1dfc3ab82d30102021401a8037029e1a1459c477f81121e041de877f0aea3ce401a8b488eff02243ea87810efe309c005806b00da2f045c78f97182e16343cd8c1a8eff002c035806d00aa08ac4048c0d17821dfc4c24809801601541de8809169e2f2401a85831d7520260058055077a20223bfc00b00aa0ef43ab82d30102021401a877e90132d245e18035212e2612369cb4f16762cfc5ac83ab0da51fb61e382608fd71fa43cd811e8fd3131418783150996195436686f08fc7152c78f47d5811235d23cdc5b30dd618d430e4781980e0eac611413396be04cc5d840d797922f3428d8bbc8113002c00a83bd17b202241cf8c27184640dc1c7408980aa01d4009c07300de2da45c88b491786035c01a8089045e004a06bc08501ae1dfa031c06317751dfe0ac8b3a8edb15941be4769873e0202086c557050a0432009c0130e351d3e2c087e88e530ec413046cb9d0e3c5a352c319060e063c05780b30092088228fc51f1dd51a6e1d282608d0f06340c781a700ea00c2301c559008a3d0478b412382463c5a290c4cf097a063c05980ad00960fc2095c05b01010306027811c8027068c3c08e8503a2073c06085210256004a2ddc5930739151e2a385a081eb0e3c07a8bf288bb2f64615857d17850ef61de8b4101c62c7a1dec0e901ce2c5a13fc3690811097e08486ca837f2e741178b5e82d70c64187818f01a61014126412f87460982007c38701b5002e593812f180e017412f8bd9037e2d240078c23099e1314204800b1d1e2f0c0f0816b0005002e0078c2300160e7c0ee425f831a063c0768eed080507762ad86331e2105ae3018f9e825f003c611825f00160c64183855b02d616cc31981e1043e179c0978f1882d7097c0f1800b0ab6097c2cb816b073e1a1c61b41b3983e0ebc5f9416b801605ac31c8c3682d72f640d981bf02d6097c0ee8b5b17da09fc0b6808484ff1c747738c051f5a07845dc41dd836609841df816b031e06341b4825f034e00c4019800b04fe2d0c5a28b4d03ba1c747648fb30b762d5213fc1b304c20efc0b5825f17b22fcc5f38c1f03ba1c747738fad03c2000a0d9c261077e133c25e816b07e6002c12f8319060e2c84595845d166a1a8c59881e10d9a087c2f44173970e05cc5bf416b97b2097c1838319031e0634776821f164e06fc5a484c5099e0ef420787fb031e06341b481a70062013c7768033060e0c540018b85040e1a6c60f816b0366078c14d8be704fe24ac4bd80cd027a1d3234dc19d03672e4401e871d1dce06cc0f18be68d0f18e42d5445d8c722cd2211c0811e8615f212fc36908461a1c22e825f18551176211845d0015097e18c818f099e131418785ef04bd1a1e2678319098a0c3c25e818f07e61a1c12fc24d04be103a006c05b001a15f2343c00b0ab60c640c68307031e16cc31985e7043e069477045b780b62f0a22ec633025d108e0078c2280c72cfc5e68bc100c6)) (q (ReplayFast.packedGroup 6 0x19f48384237846e1b8a46ec4fb00e90f3e1e7846091b70e4c1e146f38c161bca1aec5d706b9231e1c980108f1f06ac3c742b1856208ea379c4ff0de508de17e8237056d033e06880ce9187124c0c148bf88d6060a41bc65d090e40ca411c1c51ebd2026333829c9003199c14f46b78b521ada3fdc5b304411fae4d5812d12e51f66189830505391f5608880308f8b2644579812714dd1f0e13886548f37137c51045bd87a616f23c7c26f00610f4632e9062879f131c20441ff879e0f440ff4781897a133c29083f683fb3a840fe831e8eff01247c447139e163ddc74b46ef84e20c7a349c52b0a4e1a4a113c227054509fe1b5827e8ddb19442a146d389fe1bba047c08f03fd0a36146831e8d6f07540f646b583f63b8a34fc5c71ee107060e081ee844f0c4c11346078c0e18242a14695837207ba343c4fb081d1a160fb82208c930e4c23244a5867e1292322c33b2051180e0208f528a8f15dc2a340e587520392101c323040516de2758f208b630cfc81f41dd879a07720d9c4e90365020e0ca808280ab015461145af86962b0a12fc32504bd15ee19790148af301146c1451f891226321c5c0610715145e35b85b0898b1ad4324445d8d6e1f1221ac6b70f850a0e279828284a30cec128442389ee3ef2210c4f703a1100e270871e87d3011477543e580d23e8a1dec0730c890e3e19690768267159c09942fb86d21a1a15ec32d13bd01d603a87fa857701443c742af8e6a153c10f428386821b9212ec1d51f0d09462778fc283bb2ea41f941d189c2142a0dfc30d060208820dac7031da506ce2368e9282ef0d2463d417386260c0c809416b849a094404590088293052420741698bc20d720a4cf7700de1022099c0490436071a085c3e507d21342076c2bd05f60aea06dc04704ba3d1a06bc05b1309030e0c6818f01ad026e2b186ec8107065c48d407780d60532007c00f164d018e17981e6807b156401e40578152178a02acc0707462fca029c069010500f60228168806f01142ac8f168067176c057400f984e014c007839f03ba036c1b480330d0e2f6418c818d061e063c01b806f080a2f0c6158031049a08c44364037801e0e7c61380530b12156c04d84cf098a103a009c1591721003e0078c0700262f640198053184e0da4343869f00aa00f40b580d50b6e2fcc1b48687031e063401881a5006e00ec040871b1d0a15f42028062806f00dc5de403d86d200cc343803d00b6015c5b0403d861e0da401986870632092c5ec8579031e063402a8031034a16bc0098053184e1a7c03b8633007a2d8c5de8ba3045e00e446d808107261c6c6028e8502160e2c2c08c00807b06940298c270d3e0da4019868717b200ec040871d0e363b247428037007a0f5c7758f1f037e3e7201ec03306d21a1c0298c270d3e069401b803b01021c6c742858917b2156c0c780b5040216ac3018393037e07440e78581054e1a4c5db4037831e2e7401b803d0c0501560098053184e1a7c1b480330d0e2f6402a806f00ee16242ad8633072e16aa03bc57917e6117401d909680c7063c5d88bf90072180c04082010e3a02d47648eee806f2e745de8039036a3baa009c00f17b200cc00583bd00aa009460386870025003e0198053031a003c01a803700c6100c0768b3908ce07945a68b43023a0a643518b5480c7309c0298033001e00e401d855b00c6030c5d14063984e014c019800f006e00ec02e838717b206340c781a5043607840f280b5015a0fb406a8b81177a2f8c2c188231e8a2d8c5c6806b006209840b683c302ee2132007c00f00c60e1c61380530ab613142d9863300ee178c2f283d7043602a4001866b02662f0c28f81488267063c124806d01a501de0198063184e014c319858500ee04cc02e80d501021c747738ec9070e133c262818f0c363a3c79c85170afe102c0b980b507ae0fb478f8c010f3630120b9cc27060e0c3c100821b1e2e2e745db8f910f360b041aa4133984e16cc1c384cf098a2b1c30e4077831e02bc2f080ac80c70e1c61380530ab6002c012802300c616cc31985850a8604cc03b85b3060e12f43f486eb023d04ce0058c2700a60e1c13080631aea01ac036855b0b6618cc02e83bd01021c6c78e85e300ba3a3c1418f19171610d41e08bc680c701741de80810e363c747428bd900a605cc0318f390a2e15ec5a98f9f03c204ca0b9c3bd001601b40b94063870e018c59b8fa282e73a3c79c857b179901de26784c500ee18720b4cf1f1d823c5a03bc0d1081500f61eb842280672f6401980db00a600f42c58033002a002c61384cf098a01dc124840a807b2f0c02d8033002a002c6138053007a036c2c280770456301c041c583100100f600a800b00962fcc1d28c068067005400580470066014c61384cf098a162401e81c9010606741df8169081e05ac06a8c2b1e260032041c04700962fcc5c2804b0366016c024803301061c7476480030842307a041c695183d01de00d801d0ab60c1c25e85b30c66150c30e87eb0bc602ac2f2403d978600f4029801500160124023804b00ee078c04141318ab23e9207ac90f0212240a041cbf3170a000c5f38713183d01de1df8260807b014c00a800b0092011c025808300ee2f0c029801500160124023804b006606cc5c28003033a078c2ac8b9117ce00f43a28e9080ef2f0c5c2807700f6) (ReplayFast.packedGroup 6 0x1bf4194800d05e202c475c8c46927f1224507464f8b2e3ffa2ebc209040e338a006c2ed011e00342eb83291d7239c41858345002e2f543278117180a20040f6853300da3b7a006c70316720ca475c8e7101620d14006806d1dbe168c580400d8a02127c5ec893f1b86378c71a8cb11bfa36640b6800c96732ce43b6863c8c9f193c7c44c518ac63ed42f540b18c9e02c2625c55d0ac20a72377c63916e60fc2047c5a9011e17460dc82ed03dd090602782a0811f16a431e85bf0dfa023c1e2870305da07bc79283ed1d722f64625408f8b5218f42df800f0a020da41ca832905da305c0f68c510ba23ffc62986ef0482023a629c343068a1d32628c2ed03de07b41948f2507923eac75c903b0e99089e0288226989f145462785010a2a2422627c0831205313633e8a0491ef135c26a88f69897248448f89170b6e2442623cbd91883248448f8917122a242c61d8910987f135448b45398a5614e261dc5cd0b6d305e0d28c1698672d7405a4c2f814e00c2615c52f0a7a17aa60fc26f1cd1130629384c0848b11d44dd40d38d12091200bc017002a034a60dc185030604440a649a589b2135451747d5808e1f524cbc30d06020c2c31e85bd0b4616943f88419082e150c00d8997134a202260bc1a703cd304e05a80f29823385c71883ab1961303e1978fde981b3f4c204400d80760032147c48b051d302e04b89b6934b0bc408b428f88ea2692146c28f0519089e197804b009e089a0b9c17305e215ea602c6390b4a3fc41fa4c01873a14cc20e4bfd8b5218f25a2c18502fa114424b493f8902122449f464f96ba2d1432785630aba18f25fcc5330a4e199a404c1a5035620225fbc48b090225c2404c5410a5e20224cbc1a50a8214bc4cb4bef99a608346b74bed873a1022455c8b31156417c45c4beb9b56364c1188dec934b12044d24b398b521d42400cb3910012fa6278812d03252f9629f852d0cd92db65b6821097c720943714b7785d20d6a5b6cb770eb52d0e16b835a8eef27dc7db8b4309fe0d1c378814b16da3b4c51e89bd0ce62f3c6b6832b13ce1ac419e8961140e274c3ae8267177a1dda5a1c9f706b60b5c17382f316852f062d88ea90d3d2d0e51f8bc1065a0d6419a89bd140e25845a18be2978326f4503896117822d0c51e8283064a197c0ab4be385063da43ae4bdf83aa413a5d7cea90d911fae1338bbc8f8b1fac3e2463b868e18ea5d5c59f04c115ae2b5866895c72eac5d78ae29757197c5d54bdd85ce0bb413a407797aa01da544cbd5166d1fae54487ea97b33c5462a80e719092f5e1a38b7e97ab009c01080d28ddb3a5437684d097a70bcc1c74bcf830e26f2337c5630cdd2da67e486ac96cf3edc28a492b825a2da231dc2ed0c7508161918205050209e45b345578b9224aa255c5571e2d08de73a823709563f025e6c41709a12f2e6438c89074e320a5e4c5931e552f1e179906a97871de433e875c97830ce41a08af8977b07cc191870a9257197c362475d84ce0b64495427d902a1b143ae870b04fa083a5ddceb70b662e120b4c33302d12ea60dd8ba8977304042684bb78ad219b22cdc5f50b3618ba5d9c67f08e21aaa5d8c57907b52ebe3318b0c9757197456e4ba98156087a5d2cea920692e8e20d8654953f19f454f4ba18d7a09cc18f4b9d804e00640574b99804e02ba5cbc66509ba04248104b918bde1b8211bc267046d2e3e2498b8d87260f1a5c5c10914552e260dd81ee83d306940d381e8970f06ec0558222970b149c30e4b8382522da25c0c32b20952dfe1958358846f1acc33e823696fb16a43214b1189e22c425bdc34520952de63318a2a91c3192c347434b86962382599c5890a85175e27285d7079a2cca5bbce750b611cbe023872f1e8d2dd63258f2d0d1d2dc612682eb06260972583c60f160d2db6173835a900f206416f880696d30cec3408f6b04a12d9e3c3881f0d892d8e7548ea282af099c41288270ee21de438a82890572055c3554b61868a0d525afc029003602ba5aec049008e0a6a5adcb5b153e2be25adc67d0cfe2c425acc6f902952d561a281b496a719f47e54b51802a045a5a7c29f009a0a7257ec4e50e3d269e1cf83e893332664246848715f926664d3848313312a260948125151120362b185e48efb1df44064b4d8352069c1264b499f1e1b1230cc4fd0de9185630a86190a852d1e29885e48ddf1af43774b45808e01241504b43940e19f451f4b418832134259fc4ef0d02094423984130252413259ec0b90bde35f259dc8151fa92ce614d856b053d07fe1938fd4839b07fc18f41cb839a072c82a4b3780d6050a11bc3371cea1dd411b807e8de70d1c3794b358b163b7a599c71f07e22cc60258f88965f0d1c37e875e965b3ddc00a8f8886af1c0c1ab4b2b8bee0cfc74185b0847f0cfc2fb823e887f19fc2098471025a10fa591c33d067e2a3a379c6fd0de52c86253851908552c7e20c846087c3096419f85f707c12c767bb80151ebd2c5e02d81d2958f19f435546e3866e1b8a561c3851e4a012c10f4aaf83d218e41ad4aa98b7a150a553c70906b52a7e33d8af295270e8c65340338066087a4efc393135713ec20449978cce0a8a1e7c4fb079d26462cf862e931b0cfc75149858b1a3cd4347497389de16c24a0c4731d2524ae09282b892470724339812105a9238634586f48dc7))) (q (q (ReplayFast.packedGroup 6 0xd65d086bd0d722fa45d08aef006a2f6c11687e105a604ac02d8aef006a2f6c3ee857d0a462fec5b284051a1e2fc2095c03b01d204aa116c54900b615f42bb81d3054e151c2d08c310d2e15ac01d835f01ae0964116805b0afa15dc0e981a302561c741698ec90fc610d47e6456b8d7a1aec6018eab17f510d635c86bb0cc6197432c87c1079610d441286e305da2ba21c1c6bd0d722fa201acbdb00b615f46168aef169a016c5d086bd0d7216345f58383006a30d430285470d2e2ff460681330ad62d5a606c6bd0d7215ac6244bfd8ada1afc35c8293037231245ab83ed0bd518165778ba100b618145f5cb4d0b1a163c35e86b918321a5c5f48c148a8f189c2a34be9852615aa577cba103ca3092368c2a70da12b462798aee8da31b445684b338d7e1af41b48b32974716240f64ba186120c441a94b8398120e8c5fa4b5d978a01a46044b518cae16fc3614b4d8d7e1af40d283670ada150a2a4c54b0a922ffa582c58307163a1c01b48e1865a23824a6c2091e2d251e1048cce928b251c4a685cd1289251e2e585c9128d10462c2859103d5019e0338439072100d601a841095a3160c7a64a5b99020e846414355865236ac1aa4a4980422d42523c0a90445265e19686d691c31c1436c48ad84ce2e0a446c2ef1cde0d6c1a38708909b0cac10b435d865a1c0c1ae482d86823a8a410c6b303e620b42d848179ff6199482b48098682064a221c67b088510fe278843e8d6f0bac35b47ef86722fa23cdc4d90f3509ce1398ba2844b0c6400785bf060e08923e1c03900051bbe2798d428d2b138c7bd416b969a05aa327c4fb160916f627788208b470cec5684463865e406a006c2ed0019023e0c68ba0801b00340478817019a032c23185a320723ae476f451f90ca065c42644638d2a023e047800d1b0603c21fac33f115909c62288c9e848313ec60640a7951a02d2047c329014e18e4649808e81630da40d3864e811f029c31c800d102e032c066870304820f541e380f31d72153c04783cd081213ec28f846304c1029e5fe800d111a18f45ae8589102e0ffc1b48599018e032c06680b90e060ca412083d50dfa09c405383531d721e3c186833518a6312c2de899710121bbc2a182610912269405887c30ce60fd471b89b90cba29221fac9a5032e25944ae89510cba1a9c7d88b008163195c47080b102420fd452389b314922c0440988191cea1c5435782dd208e25e21fac4ed032e064c4b289510e72205458042718c7a0fd460b85a50fde09c477c829a9493296c5398beb12ed291e4b48a4714922fae16e8bea96bb18f47b6888d079a1c7c82e804b0b521bba5a2c29d1dea0a6a446c00d102e031c194888d06a60c2c6194b01864e1b1a546c027022d0906546863907aa14043818fab093e12641e289df079a0902546c63d07aa14042d4849e911b03cc00643d587aa18dc40b82f103da3c1c7c8481781e20032400c01f002a02d23eac481137118260888b0087ab0034194870305de03cc75c80f10116032c1ea81851836202466987d487ab0ca400680f305de0d4c18580f10196022c75c8ff70e06140430483cd10120f5476f880109f6124c13f84090faa2d12400c49719120f3431e83c1077e3db41f846098652003407982ef06a60c2c5ae80f10196022c75c8ff70e0602d41ea8edf2071139e446865d11410f5640485330a6a1f54400436d89d613b42748a8c838b36dc64283a51b75003662781c5079a205c304860f0c6e18d400682ef1d7239bc0f68c531dbe1c941fb86951929071640b863506da003437e850106521c0c1778c4109f6139c75c8e6f061e0c4458283d5038a360462341c5838a02ca620c70305de205c31b800d0dfa3ae43488df50d2a31026fac1991376270c33d8d05997603746824cbf80e23e0a40bc81706da00342808fab0021205e177881703da0034194835318a6004240bc36d001a140465f819d077e382c6fa817d0226044424b8c17102d382e1788df586da003465f83bf0a02127a40bc3690d0e0e6c40b4cbf8c6e0042554c4fb08c10db662782ed030a04440898183001a1bf465f8aa90c1e0ca43818217101233346fa84fb02760db440b840a9beb060c60d807103d92aa662782ed030a04440898183001a2aa265fcc4f05da061408881130306003431b8aa980220da403983290e06085c4048aa91835327e039839c992b007c00a80ac98a3165c2a142418aca3c941c28c510481324e1a98c5303d92aa601883d50d0d09c6189827115512f5664983a31929089e113837e88c7118c64f8bd5197d37b6293839c9b570c2c180829c9b2703fc08b4c05834a3012411c32f0442208c112400d85da00346c1c6371d723e440f64379878a0d9c1bc85429adf3c941e24d6d898613342044ce386523d5a669c4fb04fd33363a681ec838b02bc0e28fdd16b9313e2808c4e99530ec46fe47139eda3ee21b6c36d0a7e14d4347845e801b1c4c036800d05da31ec644c63903d931ee19782ed06a60c348094713801a1c4c17687588e271c4c0064c1f86da14fc29a868f08d1118e2318e0b074a3892602c1a904412f561d18ca888c70eac1d88df4816312dc25a8f6d08c60e72047c1ed0c7a130476f400d811e003417880b1065240ec7388b2d002e301431e81ed206e314c6bb4b398b7e003a058c70301612c0620c8c1e8163) (ReplayFast.packedGroup 6 0x647cc451f935a065c4a843f18f621ea21b4c65d09ba16f213fc8c90b61009625d84c30a210076012801d06560d1c1a982f30a3d00961b4827f112a22ec012889b10e20fc43e48e750b6222a21f8c27f112a0fc429a801d04fe225426c84d7110e23e445047558e123eda29fc3430a7d1c4e1718ef08df713ac2d846d9868a3aca305ce631b4a08c46eb4369803a402c28f402584fe225430588bb003a0cac28f821706d20094454887b10ca411c415873d10121fbc090889109f6307a012c0b9004a0da400846a19192411a309c6f90ea914fe1718d788a773bec834452d867e20821f7c78b08ea3fe21d1c25b0c6100ae7fc856c803b00ac350801c86cf0ca41d188cc803b0da429f80250a7614b41f7802b0a3e00741b38369078603c405c8fb709260cb437c903b042e226c45488710bee234a28fc27f15d10fbe2f28712805714fc01283690e2614fc01585bf04fe098400788e10a7e147c1f78e9509f6125a015c02506d20d9c6bb401d8a7e00941b4801d06ce00ac0568d768bcf1a6c65a454b841a081c6e344a58b96129229fc535003a00ac609453584fe303228fc02506d235b2273c035000608245ed43f58636306a13fc02504fd0e0e754905e824713742098109102d00961c1802502462254383852d0a7e199c2738e528707009409186a91129048e09188f7004a183c1c184eb0bde0fd441587c707e314141f8846b11550fd680283f50dcd0fc6282861304c10e8e1858e6e87070e0c35080248707009430588f5004a0da41b383a30c6e382471183a519790dae194879884bf13ac37041c78a96011474c4123804a0dac1b386fb02460fc45fe8e6b114221ac19388a1004a182c45484d30bde21948028825102a139c3634131801a3eda091c0250bb616fc37d860b0bde22a4450886b10ca1364193802f975e4012012c1230a7614b40178131004a179419686d920a22f92098c123004a14ec2968c030bcd0096012802f068e3b4c017812311360e0c725402f913600bc01286ff181900be01286ff112a147c09180d50a7614b401286f90bca0d1c017801d06ce097c1cf8e7105e6071c08e8003070637946968e01026232d21c1c86b0b92228212fc5350a5a16ac3f9424997ba0c7a091c02502460d1c1958ea515d1048e012805586563f5a012c89b004a14d429d861d045614b41b4836b00aa13dc27087e3081616fc124800f1d2a1ae42f28201006a0da41b38bc516ba2fd460480030b0601142ac812280ab01545f588948487096c3164055804a14d429d861d16ca14d4296836906ce090c14b8bfd112a13dc27084950b5620ec02a859f184a3a52121c36906d620d4066840b09ee2ba2012c5350a7618741158b650bde14b41b4836b0a7e00942f18c1909ee102c1248243019a097c3f9839f092a123c3468823105e211c1c187e1108120be296853b0bc620bc45c819510bd20be1b4882f0b8e386c0298d9a905f22cc0ca8856904722dc421819510b51fce1d1826084bf166429685350b56125424787f30a7614b42f1801d1ebe208c5ec8843108a21044178839107e0e0c12f4c1b806a088260cc5350a76187444a829717f900960128c19080e03c260cc02509ee3032012c6b90a6a14ec30e836906d6102c06680251d2a138c60648bb89d613b445d4c15806a0c6c184822096cb22ac5b24c0d97fa2252601c4e50bc92ff641a8beb833221921d1c36906ce2fac76b83a317f70eac64e4beb86d20d9c6f987571c31182e1b4836b09fe182a5f4c67d1c911b5e19985d90dad2f562cc86ae8df7139437d4bc98cbe36c25c2c6f90eed2dae75490048f330b8c3cc429f86520a7a47dcbd507560ec46ee48f986d60d9c2f080a91d7d0a7e13682e3053d0b2e13682e306860b2a466c2a302f60a72464cefb0a091bee1b583670df522ae1b4836707851fce45088c90fe618a444d47f38fe61fd473a8815119a401445548d391522194448900f10f50096012801d1eba002a073c0e701c603a466a40e79916039c62b48cd91f6417c46948c9919223e42e688cc9193171c2e488c896cb23841304b539dbe07aa5a6c32b1fb12c161a28f2e95df08245824ae98a3e2252549cdab1ce125361958006920f081c675457f9b720e946de40678afe019a268c4fd09a123863098cb106d20d9c6fe83a51c2d20f65a98fc08fc713847dc427f89ee09fa3f0c67b1c911c3e27b84d08c27184c1b483670e1d1d5e1d88a928e1f32741d08ca68c270ebc30946a186d20d9c84c460b8c161022309c36906ce0ea46f94605884a0dda2d0cdd50872352a2bec19712c514c629385310bcd15362a685a08adb0c9c2e484d90d91154e2a9894c8ad70d6c1a9832d0e1115262d98b850bc5151e27188e08a471a5c3508c350076308221ac199120d0b0635e86bb0b2a0b043474383908a171c41e431d96520e945fa41338a2a313c48d412b96520eac60440df8d7e1af41b48c50806b00d40ef8ba080771af435d803a806b00d45e24081826603ca01ac035165100ee2c9844f0d1900d6577803500760eac02d861280772bbc5d081a5070600ec1b3856d0d7e133418e84c3097630246188bc91e6100ee5d08383006a1d5c1698aef0a9200ec1d88bf480772fd402d803b01022f6c604870f01be04ac616403580b62bbc01a83ab045b2f6c291857d185a3024095c40516d5)) (q (ReplayFast.packedGroup 6 0x14bc0d381a50b5607aa116c849101a222206fc0df05da305a06fc0df06860d1415688d7068e23cc4628861045a1b0425e852f0a8219a431f8327034e06946ec8da7104608c45b586c4855b08b436084bd01be0d141a183470a6e14bc2a0868f0cd20cd415688d505b619f46f8834f1ccd0ab619a852f0a8208b436082ad0cd212f406f81e98a820d1c1a185370d1e069c33e8e670c160d3c31b81e8855b0ab411686c1097a037c1a28343068e14f429b852f0a82187434786690aee23444718257120115de29e852f0d8217942bb88bd11be17245f44577834e19f430542ad845a1b0425e80df06860d1c29b852f0a821a3c3348dd7034e3634011802d05660ab46a68db105e6050a116c861045a0cd606f8347114908b606f822d068a21b2116c22d0d66061c06f8343066a15dc3e990650b451f4e83288ec8aef21cc35980df06860cd42bb8fb701be18fe1a78c168b47233c3f588f08aef061c2bb87eb0b4508b606f8343104a08b447688e5208e1b8c47486a911d508b606f8343066a14bc2a0822d0c7e2094815463f91e219b42a3422d904a13cc0c3822d208e21da116c8cb045a23ba2d1c8cb032e213a2bbc8ef032e214a25ec8730cc62222116c1f30646168a103c65f115d071e2f7863e81bf14bc2a084bd0d761ae41848e710cd21f4c11683590e12187c31a8001073e1ae429e81a7034a2ed45e88be1040e08245ab8c491856037c1eb83ed18862ffc2bb81c6845b12f418483590fa614bc25e86b90a7a1c1c2f2822c8fa739c42978541097a1ae433487f3186112f63e9832d097a0bb41a944bd8fa606a40d5832d063e12f400785bf0dba14bc2a0866c8fa71f4c410882f06b60ca43ef48239bb208246c447df8a5e006c0168541034a018c7ac866910461fcc3ef88351a26082468c4835906a08240b18c78906b058c6484823834a37644118d88905f20841ac48238412219a410c1a90356208418f882106a6006c011802d00c60b9c7ac8143163221223e9c00f1d421f4c410c351182d1f4e031835b065214bc00d802d0a82045433488730fa60b9c43b8849004600b40a18861024a31cc0b18d0c80c7069c0d28062902f06a40d5832b180a2ce418f4171902e059c0b7817118bd205e40b8c9902ca318a40bc16d02c63472019c033102e05640b18d08902f00cc631815118dd00ce0b3816f02ba3172014c32b003606a40d2802900663012406c10910e518d63e9863511d91f4e32f87d28fe7230432f88ce8fbf214432f885c8fbb04740be47d38cc623f231ac65d11cd0fd60ea8ef08637251449689310b8e24ca0b5c03506360fd410f863502d5007e00f8015015d1e4e27d83930cd51e3e09682db0cfe0ce4746478d8d6213743c144ad87ba12b4214472789060dc426d842e8d97186c76d4689868a39c22b9c5730de11a0e3448683097518561c98aa88c0f13e437f83470de117c630b8611097517ae01c805b0d96074a2c7c4bf1f2915d60458047003915ce2c68ecb0b66047a2b8c5b30b1e12ea2a8c135027202821e9c4ff07a61844207401d803a39f22a6c01d0f1d150e00e86148a47007430340cf803a033a0fec01d03f905ae00e816a8a370074393450d803a3ffa273c01d2079130e00e8f5a823f007408f44bb803a150a018c01d00610fa602c815f00f90ec63848b66863b104c160c4dd102d092e7548282836f06dc1258a9d0b8e2a8a125c5cd0b922b620dbcadb154a172c573400180022e82095c55b0bc5037e2ad86390bc9035e53885c914e502c628f89d280770bb42f6400180022f6a002cb2907663082000c0d7007630e401a80b101be06dc0018c250256092c3ef87dd1dce3c743e9800100720014592424b9852302431385750a9906de0db86bf0d7215942f286351ad9037e01a822d0a9e000c1038b4a816300ec06b80b101be08b62738c2881bf0e1c01a8c2500062ca401c87d30e863a141168bc5034e037c2b484ba845b016c11640b1836e00d435f86bd0d7215942f285eb016207aa0dbc03506360c2410f854f07e9035e01d8c25049630e401a86bf0d72000c5fa80450ab2035c61685710c4a0b0418e851b038e1f7c1eb8ee70bd606dc2b1887d18610c765c186bd0d72148c7878c30858300d40018bf5008a08043e98ee70fbe0c7428d40d797ea00d400186bf0d721aec31a8b290762130c10085e9177620341eb822b18620fa43c68e8501ae0b02261c3b10c6a00d400180450d7e1ae435d803d0fa60f5c3a185490bc63a14115856301ae12ee61882c18d2e0b02125cbf5185212ec12585730aee0b0661a82c1178912ee01d8c248497092c18ec3b11651092e01a80030c4e154402282090f2500ee0f18c390d7e0c6c18886bb063a092c01d42d5875e0982125c589080a18dc125861c807700ec01a831b0612130c18884bb0d721aec286824d04422f6c616803500062f1461482090462188c54c88bd0fe500ee18d8311007609345ed83170622067416a8821178a208c2f88c34904706745c945f1834230b42c080650566074c39086bb0462236446b8abf166619d42a285a50a4a17c455e4821806a000a3f9c5a516650c7661c8c09099a130c2048bad0abe0c74130450d8c721434384403f8b0601a401f47e3875609823f0c5270d1918661a386188b7b0c4c182829a814300740508c2e81870074061800a8a6b) (ReplayFast.packedGroup 6 0x5a444783dd114e18bc30386730dee15d4445842f06be0d941b0836310fe227c26e90750de6221444c85c707b619a43d287a90cca1ed43d087b110ea11041db8429142e054c42543dd8aea41d431a846f113e221436a86350bd615d41af83630b5a1e941ed83dd0b7e173404a8869065635fc5bf446f8bd6222c217868f08de0982347c5470cae0af42df888b06be0d941b184270f5a1ecc2d687ab030e0f6c45846358aea222c26d9075110918be2ba846b0a2517ae0b4888e8aeb05a444785750e0a222c217887f113e11bc26e83a38daa0e8a2d6c36506c61acc27787bc8a6f0d941b085368ae3167c35343a38d660d941b0836309de19ec2d6416982d217ac235835f06c615c444588330746136c2a887b30f561ff41ee43f187ba0fc421445718ae21ecc3d185eb08d613d4217835f06c2221443f83b5101e167c38388988ae317ac23584f5110a222c2a88705101d05a60b48885111617ac23583a30ae21ecc2a8c551113d15c631785eb092211ac3d1868f10950e8e26d85eb08d60d7c1b28363057a151c2df86570c6905a62f58169092221640ca88b482d30f5c2f5849108d610bc425887f0d1e1e7c3d085190fee154444f8705057a15c40b485bf0b3e0e8c434455186be0d942a845eb8bd615cc45345eb8bd6285444c45eb89ea3dbc2f586ea8a1f138c382850e8dd71b54359835f06ca0d8c442906510c6227c27985c70f7d1b560c388628bd7134c28787050bd6227a21ec36506c210f2216c663085914de29b8f3c8d1f0d7c1b0807b076d1a0e1bf837d002a37b2334c35f06ca0d8c26d846f0c6b0f6c1f884268c5f10bc130460d896e185221ec5370f6e10f22a5c70716fd10be431842f09c6152a2ebc3931fce277a217c42f142a227c2178f6f085e3c3428984d30bae1ac40c3835f06ca0d8c3de87a5110a40bc44c45f193be1bac7ca45eb89be22122ebc4f30aeb1bfc4534543830e150c44545738dfe144a2a5cf0d085f1254217884a8a8713742a1442f891e11ac447854b085e1bdc453442f89e210bc7628827105915c6442835d1131152e247854b111e11ac278842f1d8a209c2b884d30ae6027441688fe8ae7061c1b283630f1a227a2b8c4f1030e14dc358889e8aa3197426e84268a97123c2a584f1111d152e3db846b085e223a2a1c35f06ca0d8c358865d1f8e12ca217c36506c2049c21e442d885a128c21742b3856617aa2a0c7d3136114de1b183650f0514be31787f92009148e03787f08a1b138c36e44e78bae152a25dc0471732045a203c4d91fc2411a1f6c34905ce2b0212ec34304ba42340ea83130ce62e4412641cf89ee17fa030c22f00c2073a00dc01b0eb907a600d81e8840f006c1034379803615ca188c01b0ae90ab600d8550845b006c2b841a9803617c20d3c01b0d05028600d80a0803b006c00e41a580360de20b5c01b0a85047e00d8522819f006c067411580361432086c01b09cd037e00d811e80cb006c25d4031803600c2031c0651fd1015e00d85b30b1a101c37640538082043201ecff90f1500b619f8e80805313cc41e40238c1a1b5200dc01b02d6037a00dc1a9034a008c06f8841065600a4100822116be0f5c1f68c1705e60bb4156839f0a5e1504334801b005a04540d2822d0c6a344401e8d288047069c0d481a501be0cac1108057155e037c195805706221f7c4a681a50402018c06a8537034e006c011802d0a820b9c176868f028604541a780531bb635c46c88d191aa23244020874e8623069406f81a9065608840d3831106b218e40f54841835206944c480de847f07cc11f483f864e417c2e68fee9077172473d483989b23fe47fd48359f9e20b2342c1bd0d0920c627286dc905f19ec751847d16d1208e366809a821b03dc086482189b2197c791878a90130ba434847d393823fec4dc475d831a139c112460596761f2a2a5c54b19a1110e27784428087010c302471385b222b2364c34917bd1b161958b608d6b0d0c389469589e62022102c5d30d69072e106820482af0b6c0ab41a38346072a309c32d0d29089e3b682268aaf0c8c2ab428d806a0a32305c3390eb915ce27e86830de10c061a181b4840f13f40f4c32d068e1be42b9861283570ccc2f08ffc80a7219c029816b83d2182a029c1ab10ce069c0d4805302d60c04813886c82d7006c016886d1f8a0d140b586c480a706ac433832b00ae014c43641e986661f4a0d5c8670656301441081ab0c72069c0d281ea83570cac60288210bb2176c2df800f03560d6444e86c9068621dc828889d0a5e150433488a5206a081c0f446c9904a205444184df0d920c94828887290430cac3058057104106ae0d481ab0d760d1c18f4821906200a412c889680a708ac0d3801b0352069436c86c506562c1460a8001043e3d7c1cf83d707da10140d381a51042014c5cf803d177d20865d3803d17e114f61a38f6080af14f429781a9034a087c02b8c04902f1254786480d84ce24aa3f9c8550cd518fe24a85128c17182c31f86b90fbf205c06f460b865a0d641a38fe5068622942a085370d1e14f430e860b1cca21da3e9c5d918091b161a288168c93123c324458f8726163a336c48f1e191836198866c8c1721b444b85f7114917962cf8e5c87eb0b941fa45a389f218322bbc48f0a2512f61338b96847308e411a8d8a866b13ac37342ad8a6e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x95c3f3485989161a8627586a090af2adc2e38ab8909313ec7f1422d9f0208b23fec5a90d0d1cd62c4845e8d7718e40f7460380b2054c30144bf865641f2159c3931aea0aca157c735055e0882159c39309f6231c42484bf0ff907ee2c082b283bf0cac0fb8ba91d5e0d1476d8b050d7616440ef808f03f60192429ccbd10a3359c0a98d348ff71e142ff45b38b661614319861c83f707ec3fd4379868e0de23efc32b20a51a1e17981ec83b307dc7578ba903b21a1c06747b383ee0cac3ef46bb960a075c3d944d1851a087a261c6bb09a1097e33985ef04bd0c4e18981050985213e73a833f0dc90d2e27e834a8217105c0854087810e1182422c74d1089212e1df8ccc90930e4c392484787860f1c02585a707091fce76f87f2908b2e8c3f9c1ed0fe6079a421c1ed03ce15845d6441183d6104476f41438f162a1200fcf9b003e050a420c3af0af120ce0de81ea88cb119420b8f668fbf3af43ef822082872e640a14687811e0192312c5271ae5188631086871c7a189472246878c46189c71f45b58b6a1a1a40bc4d909ae26823fecfbb0c3917fe2498614875b0ecc1d68c9c8733047c1cc85fe8ff3164c2c383c6844f0df42b482268fef3be411147f38ac216aa3efc0491ebd0246249809087fb0ff477b47db8cc6243a3ecc18d16811f4e25b871e8f671ecc051803081eb03d448b47bf878e0f0c2af83848bbf16042ac82b281230e4c04845d38bbe174c03247b38f6600c2215c65d08551d5e76b875717f637ca3d9c4c31599195620b86548f0b04ec3c2478d89aa135c53b457b8a0204cc2bd8645868e3b622bdc78d0a0204cc2bd891f0c8a243c3d7c2ef0f5d19163d9878d12420d042768501026621341798911208e19f413382db104e1de415b81c90f7e422c32247bf8cc6245a2bdc78d12421efc487850102660bbc61f832b042e39bc488830b061a411c4128815037215ec5a88e6c8f833c2413047bf8f1a248428081330656085c3dec40712211ece3c689088f5f39c47db830b061a118a3d2c9851b5d1e36280832b026640ec3c6479f8cc626e23c6c1990a0204cc3d289c10f1a2f4c4e1478d833226bc3cf89bf09d61bec41587c70f191e960cc89af0a0204cc3cf89bf0f4a26c43d6cfa10d821ea628087548f4b1364195878b102639d437d8b0313851e862f786730c311e7e0cc894d13860cac10b81991366411c41587c709d61e3683489b88f0b04dc01847838cba0b7441e476f891623223aec6630a77411c33e82db1f950f3e29d86fa8123024409d83ce8e9f13ac7fd8839102611ac23f8e7507460982388c4a7058112f616c84bc8c6b19f47b590468b7b0be43828710854316f480c82a08c6306e474b82230d9a1f622ebcefb0df51716598905c836300841ce41af835e06c431a459d8ca2040420e446f8b3a171431842f98aea1c44803891905f2175c237468f869241ba2ebc575065640ec38882f90aea24648038a3504b227922d1cb130cfa2bd2237c5d714690be617c8a36876f14ac3d742f98e2215d417c846f13760edc51a85a30e0e204417488090dce376a1dbc4e1076e28e440b8a131452167c26e865d0a5e2bfc2f785c9039e274403a86d888df1c4417c83451376287c2378a350e0e2dfc347446f89be171c1db8a39068213cc75a85ef0d1211bc4098e750dca19cc1f686e685f31c442ba82f90b5a27944dd8a3909c241d440b870714261d3c51a42f98e22246417c89e51472287c4dd80bb0aa228d43838dce8e9f17dc2cf852e85f30d1c1f185ef13ca287c4dd80bb05f21f9451a854b13a11c463758a328ddb3e3c3ed46eb92321b560cc89ba8d1f246405986d519b10d3637e834c8c6b18d434746e7989a28e236aca1f012e2742362c0ad0c5917ae30785eb0c81068e3f9842282d305a40d1468f82d21f02334c1691fd914960b485248c6b05a4388462f8ce617bc1f645758aea257a316c403206e3b922f5c6c503c61b622a1c4030a863b922ebc25b13a116b637f90748aeb24640ca89ba8aa317dc17cc5c704b21f9c31682f905ea39fa2a1c017206d14fe0848d368a6f122c259c2df104111be3c589f48883197457f443d8a7e32fc35a442f8ede0a0a214c0b916090f767ea8ea9208d0ede37f814a86f318441bc41e987260f344d5416983d205a444941e983d2120444543a38dca1b9c33985ef0bad0d960f9802c86c7048434a43618b321ab21afc0b90f2507a60b4889307ba05a444981e909d61acc1b2836306be218c0c384b30f621544445435f865a05a444981e909d61acc1b2836306be1c0c44c8863030e1e1441581970df6411c425886f20e621e21afc6d5065a05a444981e909d61acc1b283630f0a20ac1af8863032e212c635867d10f10d7e141886283d30e8c447816911260d7c1b2836106c6229c27e8863030e13b41a381e9076e227c37c86f11116065c425842909661ec4213875f0cc621d2214cc1d089e30f21dbc1691126218c276854283d305a444984d309b207a444f43a390c610a41db83a3114d0ede1a38187085205a444984e9076e0d941b1842f024204b443c82e9071e227c35885370f7a19cc4098d790f1621d2217c42902d2224c27483b7087a1ac444f86f9071e30f40bc8b9a885b13fc0f4442982d2224c1eec4d511150ede42583b710c50f6e084842c876f05a40cb889282d3) (ReplayFast.packedGroup 6 0x25ac4b6812104b90d8e37f8966823f3bfc482408792c2021c1b182b30e0e13d47c9851306b60b5c235811f12de26844cf84f30cba20f43f3898e823f1184383851309ea3e4c288854b06860c2c57684b901e641442f681191eaa0434489845308a219544d5811f037a169420844618e0e13d47c9896520a2253c43d88131cea40d43f3895686c70d8c4b0808720ca12cc230895a89671c1c7aa8671096e152c185834301e6051c086810520a20462230c70720a2117e443896486c7021c159c6f312cd021e04389628387138c3828510810f256c0e1888312c241942a4832b052e021c2e38977130e26a4847882b0e7a0acc130837120fa03cc4c980951e5219f443f85f11f7e381a159c6df09ea123c1c9866d056612dc05c836308c1021e043895309be253c84784b31049021e36f84f512ee261c4d4908f0bee20a438b88751336123c1c980870cda179433184b71e6a262c22f8eb91d5517c64c389a90bee0dc470145e587263db4336454983862584832829712ca0de434f88131cea254c847894e86f30c9c4a841c39106258444281c2810f13d4218839f091e0e4c3368f6d096e3e0479a85491f2a021c3338eab1b461b4471641c392c641942f481c3134625f44d0899f0dfe17c41bc85c90cba3984130855d0bc9070e83285e920ca217c27a80d512ce181c37f8379013a3f5c1ad851309720c0c1948741089e04642f68f551226102c6968d5f1c8e031c01881c30006180c65a488392c2220c4ad829712c641944b2894f0dbe257c4478eb9028e1a444ab812d0d023592447c4f309be222c5e089830cbe20d2445c32512a9222673b87ee87070e0c4a84887929e0d044af8b6310f5220e4b08883110b01544b3488392c2256c4b386ff20ca17a44b1885f1c9510ae209842a90ff33a47948e0887070e0c751487d86e2337a43dc4df20be1e2c4bd4879821a03ca423c84701e511e6416867b08f2209c43bc7150ae117c6336848f096e12e42f8851290eb167c31448738b320f122a8c1b905da39c40df8b511b550f8633983ec81b3137c2e3855101b20f82431c523081d21664ab895d0cba20f2410c46b17a91f9e17388108f5719ec4af4247891e0e8a0ebc48f11b5023e0fb81d7048e023c08645dd866617742ae86dc8e9f37fc71883af19651a1619985dd0d0915e6481809712a112ce40a86c30cba257223bc67f104107c623b84b282ef05dc0f840a7808e029a0bbc1771fea06d40bb90610de6065c26b83df137e270427484771ff21d3a0bbcc4f069a06d41b6857907be135c0cb8477137e14143e48e750df605dc4d7474f90c61a7a259c67b09651c4e38989b28af3065c0da8579137611dc5aa81971386270433d84b30d1226c22bcc4d707be065c4e189af131a209440a857913621e2c38989c1060226ca2bcc197138619ec75c8691028e26cc2b4c12905ba0bb46aa43df832e26ea12ec2e704b9097e2b28569132d08a652885cd152106d60da8c4e818b03140648030838f16fc0e341778916135c27588590a0a26cc3e48e75019a07541738177049e097c114434d832e270a118c4fd0699087e0668b06836b0a5c0da81f18e9e256a0dacf1b036a418411881b5129e21cc37984d7068e14042be896503e202c40f983271ce21f9a0f8c9650b8e0d1c19583531ce20b5c100895712ca13b426b8955064a099c3c5865f0fce206440d881d03e21dcc3d587c7050e141483481ad0912087c2bc809507bd21ce37983470a020d2c2f7887512ee21cc4ba48758a0215f443989648fcf061c19e896512ae25543588267204508c60da9061036a065c28089c10de626fc43a89b31fea0b744e089bf0b8e122c26b89b110c608c425e82670cbe208440c881b103a19cc3b987150f561f1c30c82870d5e14142f7859f09521f9c5d84875868e0d2c2f788738fce2e040584871864e0f723b7c257005906d63b781b512b51dbe0da874f832e26da0dac1b512a6094c0dac1b50e9e259c4b1894f211e20ac3e3896709d641a44ae474f832e135c4df89c30df613ac3b741b5836a3c6a129c197135d06d63a782530e060d6c0da830d10de14040588967036a0d0c381894f030e255c82388250fd641444aa486f8e060cb42ec822103ca190a3a7c253032e1c0c1ad81b506860b5c4d989c3208e19f424588270e2a1aac4dc866320a226c221ac43512ed094e129886f0e9e1404058896712ae259461d895c8e9f3ae44b2895512ba259c19f874e90df065c28080b113862704275848b0db5094e4378871129e13b44ae896712ae3f042408253105521c64378eb9129e13b44b2895d12aa120441c46e189d62324370486f832e12fc4e189b3138226e45fb886d89d61e0a435c5cb1fa121a62e68b1490cf0cb400347eb867e1acc3f54865861a06d211cc097135908c64e088630d3e26fa117c22f047233cc1188cf090c70c944d848619fea1c2242fc5c70b96260231ac5c70b96294a043c08708bd17ae7c08bac8b1f0cfc4b5422f9b9236741178d028b1b122c24489948aab1be45eb44d1867618d2116cf3504590de61bc907888e71c1c2f5432f865e412211fc257047d0f6e24383da824711cc09143f586920fd2021c555008508963ac81f7068a089419584d083971ac40e542b3918e0acc2c6858e90bb135c26a899e90b7167c1b883b88baf175c78447e7864e)) (q (ReplayFast.packedGroup 6 0x7a62bd84930f2607a41c98b2d0e3e16cc1e343f38b3e26b44dc85c908810c56249859a80a30f3430484e5034e032c06380a1006204441f9805102fa061414d83150011166e29280f301e2131618881828517025423740078af20a2c5fb81b506ba2704194800713863ae44a784eb13721e0c4d9428b989e0a2c75c89c1129e26cc24589b91fea21b44e1428b836a14042728207137e131428f81ab061a0a2a262c1f3138613ac0da82570bee00b405c81a688df07cc12b86ed0ad910560458030876b13544dc438989b228da135cbf91de5047e3e487cf0f8e047c3d1871704d60e220fcc2f1037207e21c4c46f0b3619a43cb83b504c20e241c984931c2d0ed62cf837110b60ed402e839084d7196420a867704d613122e0c5f706c9163e2408a2c8353135451641a789f61ae427281a7035115e625a89da8ae31bf45bb454b88fe155225acf1b0a9612d22aac4d90055152e09887ac87ab0f541ad45498a022232292c493030912d678d89e9096a12044f144b5865212d483e89dc896b0bbc1c789eb096a1a82266c8c9105912d626a89e289631a4472d44738bee07cc3b742758ca609d222ecb3503cd10be3908524875b095c1d643fb8cfe24f21f6c2dd158d0a2e39985e10516291a0e6c4cd03990eb627585f70b963ad21d3c6fb1412094451a40eb814203aa1c0c68104a21eec0d942ff850e0a240d6810703de20840c2424d83aa3edc81d830505e60d143fe8843049909f61338337177a0fea13dc78f0efa2eca13cc3b70839083e19286b104f9072e0f985c90d62083c13c81cb0af1083e358907b04f62d2410742a182d232c2137c06d002106f66b583c48313326c0b18d1e82d30eb43a74099996630441d38ca6811f013c1c04087811e41440478099010e053c08bc33303720bb431882a1014a05a4137811682d30bb4231830d1ce1023e0b4809906661a140668edb160a05ac04780f282d30bfc0b489f70e06026436b8087029e25345ba81190312021c04c8a3f1716281c33e842f1a4505a64fb82ff010e05a40de8a3e82d328ec4f389bd0bee05a217fc099066641f20dec5550131021e04c81bd0bb20bfc0de8bc7010d0c3e09c813502190a2e149856a837b026416c8087037a0d6c1778776837b021c0de809903ea39ba0dec0990666021c81d8a3b01320fb404380f308ba3b640df81bd035a0c3c18682f3014a027c199821713ce26f42fb86df01320ccc8478825104e1dc47628715140e11cc25b84b515860a2c56b8add087e2b843c285ff108a2b4c234859f06e23ac44c28e12851719f45bc828a88e719f404c83330dba195c145847310921e1426381830bfe11ac2b88ad288e72b84800900e8517099c16d828b20da1aaa22ec0990666085c10d82f303f110be432886e87db418451f42ff81522bf216cc0a90bc22bf2058c70320cd026605880990e064142058c0b1178e026211bc67d085e0a22108c7d9014102c6058823701320d74196870310ce28fc4fb833b0d6603641918fc50cfa279c0f98211137908de503830101310846133818705fe182a04cca3b04220cb481d809884230264179838f147e274c4f3825703e60fb44de418b817211ca04cc0990d1202c404c82ed071e055c51f8961140e0b7433e89e704ae17dc3d28db283130b642a44099813241840ab84e50d720f340c484fb0fb215d20c4ca3f028e1f143488a9f1ac9026614b809882d30d048028a071786209a0abc32d20f902665c289610a96293c5328a5914f22a3c59185f70b9607cc191832d20fa29bc16c82670dc619f411b8825104e20a40ab875b0fd61de432d8661042212c40c4818b056e026422e81688a9725845c2832d20fa152c5508a97156a2aac371867d104e1de4305454b865a41f40c38b8513ce27dc51f854b140d0ace0f98257056515e612b8edc8aeb03cc7aa80a08a971fac5f1454985be2b3a297c2f70e31130e7f5882883530f340d443d389e62c420d4c7d909f635f4335822d073614ba0d3c4fd09ca1ae41e68fbd0cd61f641e9839b01420fdc0ee81a9034e105c3f484c28a2f13fc06685168a5f028438f45178c363ef2239c43f1e021fba230c17d08a606121b0c18303da11ac1b043ed8bee13cc1e5d00100590ace5b6802d012a2aea0fcc1ef03ce162c7aa8ede822704dc09d8878822304440898030812707e404941f5861a0c2c1788462823f0f2c2f985c103ea145a06cc961010e256c15980d90e0e25743548a1512ca123c13083710cba394c43f8e090bda089c2bc40d992b60acc08f847312ba240c1f6852f12ca171c06c846115da254a297c4f503850fb626d8473023e1c144b2865d0b8e1b0c4098e75120603644a9894f200a0a0c81a85ef0ce60fb44ab4473823e259c37b86ff12ca171c5eb846088bf096401643838bee096429742b38566256a1b1c4ef0cf641647638fd485670d8c2a482b30d821c1c1c184731f8a0ca422f438386c628542358549056615d41c1854b10220d0c16b84ef10b10e0e1c183410b1d15261b186a912c90d8e1b1895a8967197c19288348823253c096895686c7047c83282f908220d8a230c5e9016615e46764363a0ca0d8c33884d305f2259c4ae89650c0e19742e386730d86206438a8b4320b50d8e17c811f06c61046277895d09b619ec4b285c70cba1b0c4098e750f6a20b44c6825120b2) (ReplayFast.packedGroup 6 0x10fc5bb89ec81d704b409c84ed01d628b42aa8a2e81d704b409c84ed01d628d42aa8a3681d704b401680eb027209ec14582e90f520ab45208a23016302c4083813501e50ab683e82e91f6e0b3433184270162041c079817d012a0ab423789e0884f41f41748fb7059a17b44f482571b950a2e5058a09052e03cc14589dc827326ec4df89c109d2155209ac2ad02f903ae4d884ed134a27ec4f889f313ea0c9c7ea865d1026206441a87370f6a1ec44fe843f085627b408382e90a2e05f42bc8121027204d419e8193017203aa096cbc7085a129c196907d084e280c51482db04ce04b449589e316b228c2213cbd30cc6109c51c853b1409109e33184d509da104c13d8a09141a20b433d8479104a209c4ff85191d8a1c54213843b0d4e0dbc1c38872885b129c19689b9136e13942168503a0fa26ca216c6630a7610b44e144a7805a26c419689f109ca41f421684a6856717dc15944d193e627e42a589ee895303f40a644a793fa27cc4fa833113d906f60de863c84f7198c16d827a88ff04f474543f189ae0dc423f84ad0f96141425484a707e112b63d38519095909f62e48b0a826300b42b686c702621994533412d830e04b413e44b594163fec50144af891227ba252c4891435128e490891d12162454252890c88ef096c2e044119bca08246d4427d866e099c27482db08ea19fc13e82b9095e3b0a1eac2db04ce13421c0c99d0ef506ce33181b2835311d40d4431d8cf619fc50642458f7a247a0d9c2db176506a616d8476831728e45228a0d0cca0b6c33f83d4816311b418e402d800e00b426a83b5032e2572016c007005a0e044d2402d9fee09dc08f84b5000e140c26a84a3094226941da89cf146202c40f9898d035219ec41382570bee3b14562802c800f001c13b81b2810b0c9c41d4007831626b40038277010a2cbc4df856d103a1f1c344811f09d211d428240858316001c13b8689096a047c4d683271386263441288151faa26e2003c18b000e02c44e040079fea062c00382771fee047c1228085082109162188244810b0ca483e818b137e09dc7fb84b504ae047c177818b09d2053c13f84310d2203542808a750cfe3754647849710960e7c6e0808500ba1c6c78e8f4f0f123d542b78edf1b1d001e1778329031627041c780070e060d7463581f583ea26da003c18b1372062c4df82ef071e120400386eb0d1212d41e589c2800f09dc2188689000d168627589c28b1f26cc35089c28823062c4d643d59e462c020c5c27703663e8413b81b303160bbc1ea87a88317062c1c0c277071e1be41778fe5022d0cc60968380831709dc0c581b38d12045a0c5cff7096a02c42d08475031628c41e58a2c831716dc7fb84b5016216842c783310316263441388291d8a1d940d9843f047b41f450441b383e60cf427682570bee00b40c8823d0366072433986810d6a10420c5c33120fa03c40c58a0c8baf13b428287c920fa1ed421f8a0c8b6f16840cc8921105a209c7628917087e16ce75c89108b4309dc344811e8b1f065c4a8833104ee0bbc4ec8f57096a047c4c688271d8a273c21f84cfa0fa27220e6c4cf039915a6505856d1411154642b8ab087470d041d145498902273a258c65d140508e611c8c0b1495110607880f301920282208ca030e02283208bc11f022e15e21e5c4e9119225ca08bc43107963fd408b844112ce19ec2588eb9028e1a44208800d1ad112c619485010e121e6425844418796253a08bc3cb1fea045c220895c8963259c416882b0e7a1404099895720021fba220c967079f20b441587c709d241a208bc3cb1fea10c4280897908ea19ec08b87031d721264258411792ea0ca483e84e912f20cfc75188271d8a25c438081210cf611d4209843b0862140424c81330d22396c08b896904ae16821e5cff5065241f40cb8431028e1a444e189b30cf615a21e3c4d912c904c6541856d1499047e003811f02620e264dd819712bd047e00385791376065c08f895f1cde28d41a38a390df6209440a87af0712154451b411f9376065c4af85491376065c0cc891912be0bbc276838f13a228d451c81f304ae17dc1e540078af2001c08f83d7026206d21d6c3c7138507d626b89c30faa1a844d9411f87ae06d417785011fea2a9c1eb81b505de0ca40fa84411fea0ca408f858f14860f5c0da84d71e0e1a84504411f89da047c4ec83cf139d047e19e84ed07ae06d41d682571462228c2409069023e166e83e8a0c888311047fa83d70f5206d2220c3d7036a0bbc194844103eb0d6c0fa835288830f5c0da82ef071e01421e3c9ad138226e443889b280a326b44e189bf067e0eb2003c579000e0f1c09884ed1fea01445118a27211e20ac3e39069143901463d48051033213b448e8921211e20ac48b87c720d10f1e0038579189e065c0da8ff512ce0f1c1ae8eb912ca255c4ae85b707ba16fc63d8378878f065c4ae81971fea259c2be908f10561f1c414876509da1f040da857d032e259c3c980b9047e40c428f41e994062724504854b13fd024612a8f8c800f15e40038091136e04c42808ff50eaa014619482ef0d720142048c9b70af607a41ae89c1165e02441308365938626b44dc84eb064e1814784409189f615ec04887930bde02e44e18909135a13ac12a836483d30bbc2808fa1154e26fc27281e904c2270c4dc84eb0bad))) (q (q (ReplayFast.packedGroup 6 0x7d212fc7af136109760798f5502190936276847507021e3a122c57d137d08f626e842a826f04dc51d420b89de1c020b4c46b02d106a62c6899882ef04d442e414b819625620a1c4ed07a504e640b80d8822f09dc08b411f84ee047a04fc10304e9024e04f8092826b053c0bb40eb89d20fba042c4e70005014609088be805700ac4e7802b010a03ac02884ed0056152441c89d681d700ac042832d01d600ac2a486630a76133a075c02b17a62762042c02d138d014601589ac807b13b423a84cc805700ac4dc8199007a245c015c0850056014409a803d01d6081c09c81990cca124c01685ed0faa396437e847f075904e601e8051027103ae09a80850926014401685ed005600f409c80eb0cca3fec4098e75121213b42408e590dfa0e8c490408580a200f417c846d09d204e441c8206805700ac0cc8051005a17b4015803d005a03ac1918187026e04e43328ffb10321dcc38a82f3010a050c4868257067a072c6d8414385e6052c81d82cd03522442042c501154d00ae02884d5007a00b448480eb026e04e412d80850faa17bc015814305e613a42d0810705f2118430c4051978e0142103c02d01d507a609e818280a300f409b81e9033207a409a832d09aa120410389af00a20d1c37c8ad480a307cc12d89c300a213ac1e58b2b136e0d7c36a420796b2135424089c309d641a42c787c91cea1ed412e8121027a1c044dd41e9807a04dc01e81e9026a13b419682f320760e3c48684a3124207cc12b908f1656209c05c81911d8a1e4c380891883d300f448441438e2220e209ac48104c2050c09a81e903322704379836483d313540cc89c1137e096c1f94143826a00f40a1802d1212243c48f888110261bcc73a8921048a0d04751828305d20d0c48c8673027a0b3c18182168287242448e891f09da155209ac261007a04d4381835d016607a40a18199181621f44db41438de6050a0f4c35d0e06097c1be4143805a243c381832d12421f6c29d9053122104d601e8501028604d437c81e9092e081c27280b319d206646054135805a066410584d5138626fc27581350b1e14144d7813d0f9239d412e420b89aa0db428289bb138626fc4d887cd0cf6198c43b4143865a135401e802d0286082c1a386f909fa1bc4339890909da14143e68715121e198c353859f1239082e26a8137124204d481d890c8287140424b8919028607a637c8e3a8287242409b89210fb611e209cc9c10332247a09bc9bf03322472098c13117de082c4a341319b0e241c6e9412d830a060c0268137023903ae4d88199121d00f601e846b01e203cc17980b081af03cc07880b1898a061201ec03d0de604b4193803d068e03ac05882f306a60c0c2d781310cbe220440c87730e2a06a406b84ed062a07a206bc88110361c5c40c87150cbe0d1c1a983030b5e29c406b8139062a0982098c0b105e604b4016813109da0c54268413185e604b419384d9016200f40168a67026229842e488191036197438a871702720c5452f41398b3e1a9c3d08628825b00f4379803d016204b4075802d13f627044d282f3028604e20d9c0f1062203ca0a1c3230f961f343b881430e2a06a40c5c663145d050e40a8568827313b4282412d85d216bc181907c807b03ac05889a505e604e4276812d027a0d0c83e8303059e19cc0a1803d09da269452288c90505050e179812d068602c409e907d06060b3c3398321027203ac0c5412d81d604e40a1812d064613b44d2865f1ff21b1a0d4c2db04ce0bfa0a1c0eb028504e617980eb027202c401683ad027a0d0c83e824d06060b3c3398541138626bc40984eb109d062e01689fb13e627f41258fd4828700b44fd832713e627f41ee89ec827303ac3d4412d948a28bc3ae8a0a81d72f1c5e9832d01d604b45218a2d0cc614ec11e412d825a03ac19681390286062c83e8a0283170c8c276818704ce14b481d89e282870cb483e86630a7613540a1813513b9050e196903a827303ac196859b05b60bcc81d89eb04ae36a2075c02d13f227cc19684d513fa1a8407589ec825b2f4c196907d025904d6275827e825b00b41da812d13720cb409a8a7114ea13ac28287c91cea1bec81d8a54826b198c29d89c2825b0cb45338a6b01d61a8452e40eb89d60ba47ab827f0af102c609c86f3025a02c407584ed0db613b426b8a37099a2912075c139025a02c401684d7026a270407586f3028503ae0758a7e82870db441c4139825a02c41eb85e9005a04e40a184ed10d6062c2f686631c8d062e36d8a2e8287050c27489ba82871b6c4e04139827213b436d89fa8273298c27486db14d104b65e3832d0162135c09684ed027214143e48fb720fa40ec73a86f913ca0e9c51c413989da0cb426b85050f9239d44168bd309ae175c518412d865a02c401689b1137626e427484d70a0a1f3438a81b30a0503ae54281430352204c5368e7516ee1bf4543898d049a295a058c02d025a03ac09a89a5016226e45178a29035212cc5018571146102c6016812d01d604d405889bb146e220440987371cea04e450282e916ee0d0c10b86fd060628e480086ee8273101c51c86fd1f6d02c6016812d01d604d409c818b05d22ddc37e83cf148a02c4513418b84f6269450584b30de6062a09cc4e9134a0fbc4e04135934a27ec4d889f313ea0c9c7ea865d106a204c4fe87b50dfa) (ReplayFast.packedGroup 6 0x6ec5058819104e1c1c3798511141a134c2589005038e1b0a0ddc00720ca281a0dac11901ea34f20d5c48f0c55069e2ad872a834b1af435f806482d3176c5c340a385e63b647db834706160c3405181b908c639b435d87088277001c57c82db15c904de0038a3e81470cac4268ed9068e402c18681691f6e1c245ec81a501aa04dc0cd825905e6028c5ce813b09263d1c0c2413b84c20abc42281c481473b64186900b109a0bcc1958ba901461ccc09d878503063cb424987f2834b00b434880d5026e066c12c8dcc82d32f64426900b05e641ac0d2819b03562e2409d81a701aa3ddc0038ae3022e05a20d5ced9061a402c7db82f30656035431b86391b0208840dd81e102763ddc117413b85e6008409d87dc834f0bcc83585ec834b001c06a82f90336281c4de873b13ed066e00389e683330ffc77b41978cba394a0bbc00713ed05a664680dd19e9055e1308135854205a4654874e825b1d341378ede8247137c816411781d2038462d40eb83aa2dc204ac00715b900f633d83fa805b001c5ad402b882611c4160400d817611da003c03d001a001c627802b024604b40de802c805700ac0cb80951386001c62784071366087c1a280950a020b9c2b5402b812a259c4a7834109d6001c203888112ae204c73a86e50c5e4012003c4d90056065c62780070056045c1298197012a270c19f81350d821404440865f03e2122c40983891cea0cd42f783cd135604644dc85ed1f5614fa015c11712a606ac627812d111640c44a881f3129e00ac2be81770712061c096809512ce0cfc35884071102255c40983430e6e39d403f900504ca17bc6be80b905ce1bba015c09512ce13ac26c8fe10b610036006802a807b00f40cd80d5005500f60ab80eb012a0d743818135007a3edc48140eb81d6055e48f800d04bd03ae0cc81a501d604b40fc802d065a3d5c16b84e5001a1ae4091907d02ae0e24077c0cd09f6052c1e6821101dd055e0d38957101a253a075c19902ae003408b812301d6065c4d9819709161e7c29d40eb801a3c6c0ab80eb001a045c091812d034e255c4a7895304a2061c16c88250fd6147a0d3c1970e250696627802b8af600aa0ccc1a5012a06644e141a5834a025449041a5801a02541a6896682730f347ba40eb825a00344b1896512be1bec16c81a71052254405c8765047d025604a80eb0a2e04b2091c1a512a903ae2bd8207012a2d641228095024607d40da8435027203ac17c4123812a048c0158c4e83b30b9c166907c82470cac1a386cb0c361b6410281d8812b418404a814f022e048c0d2c1971361048e1268123012a04d413f814f022e1bcc14583df032e122c16f85371102197c33988190c321c5435785990b3e26d430b8611072617b42ba827303490a2e0cb89be824702541268123032e26e2126c24d012909fe04a8245829e313a04ac245012a313c09680a901e6313a122c645012b00ac3798c4f0a3e097c12280f3012a11bc4a9427b8b160b4213ac31d0dcd097e126896484bb07cc385422586e209820fcc0a90bc20ccc74f417782ee0894096819703f21364003c12d001a26c40038116844b1bcc0bb8197044a07c44e1424d832e2702112c177025a07e60cb835d138105de096800d02ee0d741e381ab12aa001e00381bd815208920d5c11712a905de006812d086206ac1ae86fd02ee25920d5c1ab001a04b41ae83c712ce12cc4a741ab825a0d74006896482ef09dc28085ed051e126432f8e58825b00340da8389037a06ac01e800d026a05dc09c84ed025a25548218006837b003409a811712aa05dc0d5800d026a04e4276812c82ef418401ec03d001a06d41c4403d801a06ac09a8177007a259a0d5c00d026a253a096c3ef12c9047e013811e801b00ac096800d01e6029405480f10b5221343fe8ed918a63e440de400d805604b44a6800c823f0bc4088832e801b0984015812d2062047c513884d05e63edc500906b001a289420389f0823f0a5c26b811f13d612944e1833d09da14143e4873701e203cc05c809503260484179817d020e0fc4518411f852e03cc0fc84d709d604b40158489035600f4282811f0f96205442689ed05e622048358a0a83f3025427584d7005612240d5850513661f2c175830f02fa26e40838371095906ae26b84890d4104b6096802b0a0219143aa412d8056418442681ab025a282452183390cfa411c41387790e2a07e412689f904ce0b6c1ea82b7024207241798360849b4184521811f066228b20fcd061148621345049047104e1de433e83390eb23fdc16b89f904ce0adc0e480cd160904b60d584ed005621340fa81f904ba135c09682f3049a2774847882b0f8e41a4501424d87aa0144350412d835607d40fc825d09ae00ac2769061109a283416d824d14720bcc13b8a310cc6120483487cd0e2a1abc2cc859f03de0984249812c84bb00ac16c9061109a0cac4f08a01144e423c133867d05b60f54413892b02421c5450f82f31db2230c18682af141e24fc42288fb0d5907e601581f505b206ac276884d0af2024c12f84d703f2423c41587c70a0a09d4257803d01e609744fa80a508321fea13ac475023d07e60159061109a07e44fe425f83f227c20fad00b005506ae4df802b20c2213412f81ab05b2270c4d989af0f1a17dc33e83d50dc204842358e788357418442681f70356)) (q (ReplayFast.packedGroup 6 0x2ec0e482730596048410542cd838e0d24177819b071e04dc1668eb90483028c12a86c1054208142fb86e310521d9438b80911322090405c82610f2607d21a4c22b05de0bee671819a84870cec12142bf83720d5213fc5570cbe201a13ec27f0e3e09f4211424385ba19f41f69083100a128459042418b96090a09ac90f066a27c204cc03301b1001e10f800702ed01c677c8b44800b0bcc1a481e3171a090415f80711dbe0d240f18261013204d446e8457075a3e6c17d800506fe14743968bd9038d00160028c24875b078c13080990692115c09a82bf1f360bec1d6837e84830d242cb85950b2209021e3c0990fd90d2615f82f3028d03ae1a480ea814703540fc8133005b00b405181c686af0cb41ab43af867e130c3744397872e27e21aec49102fd08160de83af055e08141ae80d8877b0a8433e8136840b0bcc157906b0379025e06a8335012e08121dac08702650ebe0a78133010e0aba1ccc39901b10eb6000836c8757392472786231b990e9e0f7904103cd062e32f818a874b34340ac8c6687470564632439b8a561f821ccc11902e10e5e32f8663161d07f60d281fc8713125406b438185ce0d141a983050d910dc67fd81f086db13841e6870e812f071c04b81f486cb1a5c65c436181ea24e469e435f9bbe37841d28c96869b12f415043478baa0e6408a4335812e0712199c5b907ed026604c8c1107660ea470c43318cda3fc2191c4e30bb90c761cd839709350c661de8b18859f113c1dd85ba858341440ca891d05823ae450481250e0a1bfc5168a41148607a624381e88583021c43042b785ce0b3a14fc9f9021228b214dc29b14b6321a14dc57f075e0ea46da428f97960a3c6de83b31b7d0a3e1d483ab1ba1091e3b687f683d30b7433e833b0cba0fb441b852f100507164d681f9053e0adc14f824712a207e44e7829b13aa1c144eb865d09ba07a44e49035104a209c40a8ec50d8610fc14781c513a107a64e7829f03f21c144eb84dd048e25441748eb9138e12cc4e8849103d10ade37f89d8853f091c7db8950848f0a6c12389d9053e27544e581f90dee275c1f185ef0dfe13e440789cd09be171c43a87f5102a18ec3c589c6853f07e412389d90dfe144c0fc824713b21bdc4eb86070ce611ac24789d1139e13c409389410f6e1ed428c8803047a059482d424783f20a7c123848f13a2273c156c127105a1eec105424783f20a7c14d84f30682144c38289d7048e2744093847d105a209c4158ec50e7a110c0c9838701721c8a123c1f913aa13d43369045139e134c4e6865d0b8e1b0c4098e75048d0a7e14d89d50682272c2cf82ad13ae0a7c4e88479105e197c16e89c71d722722156d06503f10a7e0fc89cf053627544e582ad0b3e000427990030cba13744e482b7139a138414f85bf0d86204c73a85b1032a2714077890a856f137432e85c706e21b0c40c8eb90f620f6c4e3429f939e053c0fc84e1079a100c82e87d91e96012c7448ff1053e157c4e381091a710ab627b81f8853707e414d8951055a1aa44eb42ad939e07e4383863f1396120c37989d9055a0bbc40842ad939e197426e86c103f2271c2f684b31cb212444e8429b83f21c1c0a782ad13ae0a6c37989d8853713cc14d42ad8d5207e214dc9cf12a21b0432e900313920dac4e381190bda421a147c9d70b8e2732145cf6b050508b61e684f70ffe08b4207427f89c21714201427d992a21543ff424d8a4e2d1a122c4e120b908fe11f8a990b9a2b2211fc5c90b8e2a52114c5510452172c13e422990d22c22103c9cd0b9228920ddc6351496172453e4189845229ea0abc9d510d6288a064c31b057a0ab410385cb056d03160c680c50192033a0a1c127025229c2064c015018503160a1818d060e0314064800b20fa011c0508b3716320362061c00b01860c64183800f0b7e08842904143860e40ea09dc317006a0a6a08fc3c902ad044e64781591a9d024e0c4816d02ca3192016c02d02260bcc0be808701260bcc1958353068e0d6c384884d01e2032c08882eb0bda05dc08f82db1bd1047e04381bb051500b619582f306a60d1c043884d206200b4145824d04fe0b043cd84b31eaa0a3c08f8878805b0bcc1958353068e213401686911bd60b6c07880b9019621e409d811f048904ee16d8143023e04ec11f88891f810c5600087d886271064489831306060882187c4dd03e1001e0038b8a85ff001c54f4087800e021a06cc00701b10bae0038ae285b3001c5e742cd800e2c8a160c00715e50ade003894a855f001c51e42ad800e250a150c007140d0a3e0038ace8517001c57b427f800e2be2139c007150109be0038af084bf001c5864253800e28ca128c007137909360038a6e848b001c532423f800e2b820cfc007033d087e0038960840f001c4974205800e2ab20fcc00713a507d60038a2083e3001c51541c7800e246a0dec007147506ee00381bb140e1c1c3798691140a0c7472a41bb800e281c7f98007140e12c450184e1140206ec3d88a15091e12444ff89570e4e05940de41c589223dba0dec007140e06ec38a87070de6283450184b10906137435785990c82190c2f785bf0d86204c73a9005136506ee00381bb1416206450381bd141a1bfc02a90751392417c50041bd837606f450489b31032209c84789dd068a39c425a89ec837b001c50389b309ee) (ReplayFast.packedGroup 6 0x25410f802d038a0f6c12e402f805e020c09b402f801a0a8412883390d1205dc133805100fe00bc40c87150ee6204c3ba82db0cbe1e3c143828904a606b411880d30172087c0b380950d5e0ad42cc81c903d502e6028807f005e20643b9800d05421a240bb82670512041c14381ad05b2207c358825106721e1c01681c504060bcc6d885251de607ba041c00d054201440178ba504a101fe0288345001a0a8417a82f706420c941ed835302ee00b416b821f04a20da404a904304d501461578087065a40ec099402f80fe07143ac82d7005a087c00682a1005e253409b83bd0676094404a903509e6209c41587790e7a03b40c981c9085100be03f81c515da1b04384802d208604ca006c251005e0c0404381c716ce1be409b84f3037a0cb40518b7b001a066a017c02f03360e04028808304a100be1a182e7005e3a9c0e2402f85ce0abc0178343012239c40bb4091837a095c15785c90402094419e82d904ee072c6d683b70cde2f22028c2af005e06f412882d9054e087c01682e9038a172402880d507023c1c0cd8177067a095c0f981cb041e31fc3b180f1033e02e439f8f8d04763a142fa8b1680a30abc01781c716ce01440cd81d9076101461a1836902ee071c01681c503e6094405d833d030200bc0de85c905d20b641a181cb041e209439c8763100a423c04881370bde13fc1a586f504a619cc32f84f10d5601440c9407f83fe07c2017c34304a201fc1c0819b097e071475c802f02ee07d4173907d06b60c0c37e813706e2204c39b8e75131a40143778b3d04a501fe0e3807f0402028a03fc3df038a071c12880bd0336095405d807e817b09441a18369038a02fc36083cd0c1e02f412989df035204f407540bf83ea417c05f88130c1e39d41f0828280ff07140cd81f30de604dc128834109e60b64359834307b607c47ea88130e6e39d43b0807f03260a0c11d8265124502fe0cd87e5005e071a05ec6f3026e09441a1838106d20c040bb82af061e12ca017c2510de604dc04382af20be092c75c81770686094416c819b0de604dc19f81f3010e0abc2e684df04020f6c358867520be19e4409802f0e6e39d403f85f904ca09a417386ef017e02f411a81af107d090e2438242812b0a840928250800f0ed410f8177000e0d34175825f04de025418782dd20590d361a682ae874f046469b4379997a1a6c711436788d6123c5d586ac815302a410f4305804e006436240a981b202a483a42b380de0d7a054c6ff12ce0c1407880d90dfe259c18280f30152253c1a084f30e0e258c38280b9019a257c1b382b30b9211cc4c342b392ca13cc1bc82b312a50d9e4c083f112fd0c164a780d91ede11ac38289650b7a1eac4168825102a0c143ff81cf017217bc8078957068625747ea8e7111150c1641688271d8a13bc1c3843b08262572145d07d028d08de27080f101e601ac05084f7079a06345dc42058c962eda0fccc870d3636e20eac3a907423202058c42b05e600a40588bd881c3038462c4181805a07e40ea825b0302041c1a28e6f0c3e0814179903b06b60c840bb82a10dfa099c16d865f026e08dc12841d584b600b417481f920760d6c0ea86b7060a0d9a0c0c251005206041748184830300b401481f905420bcc344833906b606040bb86fd0242099c16d826b826e0ef4145402984d61254016802903f307e412a819a805309ac24a825b08d61adc014425b837a096c051426b88d609ac1d38029805a07e4150825b04aa06f4102819b0d120bcc0bb835b0cbe0b6c37e8137005209421d3c26b005a0ba410b835b03f20c1412a819b03aa0d9e421868e84d7401c07080e909220354179835b0dfe1c145ec8c59074e32d421683c504d632e41cb836702e61dfa1e2c2f3078a1a1a1d3c2f30a9e0e9c20c8686874f156c2d583a704360932216c6230c4e32dc6598843079607547c8442b81c203a462c44279c0e388434d8cba878b07bc03a83c4883301d4139440f84ea32ea203c67f0cf62bea1ffcc8505aa36da1fdcf6f01b10fce3b4870d0e350fc67518825102a0f6c7ea43ef97761c7a1f1cb2d0a850f7e379813687bb06544db43db864e07121eac60d1e190e7e48a8225124d0dd61cf837487730e7c7a74261877209821e9c48d04c101e603c8260879f11ec13043a9875209821d0c3a104c10ece1d98260837711c40dd40c98b7e03221e5c6370bd50f261e08750857f0bb415f434789f60d1a123cf29048d069e31981a6853711642ce413b861204ea0e5c327039506be0d081ae811f157c047428f84c20a6c3a8828e878b3be413943af890a0982011c0231d950eb65689004871f01ac5754369838e39bc28a423d83ee0cac1a2831e80f701ec13041bb86d208f432e84dd05ea1ec480f418983760622198cf6506610d7e2c4835783320e720b8c18502e203620b0c1611082355a1aac35f04c10d26043870506b50bfe0cc8c0085f732dc0b18d2e85df32140b18d16859b066424d42cba0ca021a105c087041500f601e8918822b175408a81a51799042e0858114835306a424f85ed02320bac0038d3684e70f143ab8260841704cc16681c70d82028c17782fb071e07cc09b820b040a17dc5b385bd05fe1a44277845f01723412105c1c705de0e3c09b80a305f607cc12a82cd06860dac1ab85bd037a263433d84ef0bee209c22f83af1d8a)))) (q (q (q (ReplayFast.packedGroup 6 0x8243a3876b04c603a465c40f7952627e2070c0e1196d02160bb8c7c80fb04746db406186f2382202cc045006e10447748dcb0412391a029c05307520b546fd4053995e0e8465240438d3638aa009c15303c615842af855b0aba169c00180bf00c2004c029813d03b2154c3a1874b1d0a3c743c8805900fa329c63e8c6101ee07bc1f28aef008605e4153822b18b203ec544407d8b4e16942af81e302a6158400180610026014c2ae813d017e156c0ec85530e863a1478e80590e961e4434d8d2b084a010c0ba825b0109016664e8d951be6016c3ca82a7033610c4349867f084d014e03080130ac2000c0a981e30abe156c2ae85a70a8a06740298e01193a36547028d251aae08240fd86031c0e00a4227849a80a701840ce8387002611ac2b080030ab615742d3852701ee0164723807f00a634b202cc1e300c2067407b8059002615842af80bf0006054c2ad855d0b4e15142a982090e960b4c3c8810f00fa053c04283770936113c0b08425033d058668a8d0703f634ca042c0fb010a071a02cc05b00b23512087c02900f6068406c40f780c2004c2b0855f017e000c0a9855b0aba32d465c8c6118da154c142842501ee1d24398810e80c315842af80bf0006054c0f1855b0aba16942d3852b0a8a05840c38061196a32c42a9841f0e961e441bb80fb010a096c0e3406182c201e416a8d991c66154c3a18e850bf638d42028cff00c20e2c15385811c723d9c017416180f237f47008c9d1b2a154c10487430e963a1416985fb1c06101467d838b1f4e16041d78e070d32058203cc0791bfa32741d48df280f301e416a869b1c2d01e665383a11961004e0bd8013039601e20bac5610006054c2af80bf0b4e156c0ec85530e961e442a2817506ed01e62b0800302a6157c05f85a70ab607642a987431e3a3a1406c849f00f2126a0ecc1f11c0101e621881e30abe169c03c8ca718fa01a40cd40798862169c000855f02a6078c03c81770bf603840cd8c071c4614240ac8d5908a6002421384010b021f5c67e41cb8ab6157c0bd85a70343091424f41779b2a1a6c6cb40e182ee380a009c17b0abe156c2d3819d002612e40d08cef093d004e2af855b20ba169c0bd819d0002036400980e08353112c24e401380262c9a0d0c17b01b2127c284819281c305ec06c819d0abe054c0f1855b0b4a169c15981a1045e093c07881af01c206a448e86231c0506a62d380f101c2071c042893482a7078c2b0855f0ab615742d285a70a8a000c6db8dcb07fe370c6c58c85023a06746a480531a2e05ec0ac815283430ff424d4153833a35246e38db70342258c0a98dcd0c8e16042ef80630b8610ba0a9c31d08b5014e212815300a5048e0fc8dbc810b03ec09183d70ac2156c19180b3010a0712091c0fb0b4e0894091419f82a6358a0c3ccb905aa38da091c2d70ab615742d285a705e60bb4173812281c301ec0708c8482470f5c06c812300f632d465c83970b8e28ba091c949127224ec49b80f5024505d607d85a707ae156c0f883d903b202cc2d3811d0ab607c41ec81d90aba157c09e856101f608941eb85a5064605d4392818712720e5c12c85c70f662b2a0bac5a703c615840018201006e1d0c742811d02ea156c60a80fb07ae07c41ec81d90d4a169429485270a562e745ee823d013a18720c3c2f10976303a0bac175194e31f46c28cb682eb1a6c0bb85fb1b2d0476642869b1b7503ee17681a90b4e157c2ad855d023a021c1758dcb1c8e04f431180fb1c9904762b08003039606a42d382250abe156c2ae84f5033e07c409e83d90b8e07640fa8187008e046408e849102ea2c7a0fac2cb15bd061e0c382850d3631820cfc1cb0352169c11283d70ab6067c1ec85c70b9603c420280c719ca07d408c901109c628ba0fac1f301b240441ae84e30f0a029455941f385f6188c177419f996a07c416a819e83e3179c70d41ef8d361e5463e41d998aa1a6c67041cb85e60b9c0a383d701b2169c24d8119006507267aa87f0835f357c0ac8cb4835b0e5c09e41a98b4a169c1128a2c833f309c0008e4b1c6614240788f5506bd066e1c8858318fa1a6c6ca41939ace056465e4191880a09ca0c3cd2b050a387a0c0c2251bfd05de34d8e1c82af13841f784030c5a093400a839d039d04f670f8cb90d36381209bcd01032201fa099c729196904267078df90752328a076c1911aa503ae03984a881a7034c6558cc107423282069c0d31c1a0ea46fb40d385aa1a6c71340c182e21d9c08f40238a66149c2988022817f000c3e18045193902f607e80c08173197412140a3880e168a04ac157038a172c10340918122058c0a88c7081230e8c6854083821226c203fce331c3609c46af40518ea2349a017ce3b1c120b5465e400d9e5203ca003c00d00fe001c03f817700a24184017819b005a071404182f30121020e379805080ff3fd4028c00d054200bc0cd8337026e1acc02882db05ba05dc10f820b005a0abc0e283db05b209440f984f3206a2094415870b0e7a01fc15481c720021a52028c251001a0a84028826702ee082c15782f7026e13cc7e08825102a3f540f8407f90561cf4414876505fa0cdc05d80a304aa0ac40c94051826e0034150802f03360cdc02882af1256021c1298241038d014609b84f3030e1acc00682a1005e066c19b83bd1f82209441387790572) (ReplayFast.packedGroup 6 0x3862c2817a80fb0ad408483a10571014e26584c90899010e0298e1100863312016c129024a26ea00ec0f1003a01f4070800d00590386070811d18ed038600e809500fa01d40ec402d80ea00b203ec01d03ce000403e811b012a003a042c31901b101f600e80c700fa0064609407d83ce000426580cb05fd00b604a802c803b031c06581e700ea000400d807d00620074042876701fe046c139817b01c2043c0888bf90359043e3b3820f01fe09cc0978b1a81c3038408781d8810b01d4065807d003a031c018801b041e079c000808502f23c94166840904e6131c08281e506163a9a0bcc3130935021603a807d003605f41bf8085037e3b62042c1e501e6086410981e7000209cc08d8103069e0c7a03ec01910f10076065801b018e079c03a8001003a00c4080811b010a31dc0ec817f02f201f431180e082ff0bb419741799d5a06b2042c24704e501d603a808502fe083c0fc862502f609c413985650d9e178a0b2c16518c101d631c80750eda09ca03ac17f010a17f431c808502fe08ec0bc876d04e601d40f6408583f60212096c16302a231ca042c76d025a021416c8272810b04b4042823304e50216096817f041e1b3c04285670436178c830827317b23ac407d817b0b16079421382d10812180401e4085840205fc096820f0d9e09cc2ad8eb101f605ec2c585e3084e10242b78c69010a1b34263813d08d209242de87431d0a19fc0e94249817e12ac001412d825a07e4312412d825a07e42f4421580de0d5a0ccc397053e34c2096c1f91f5e0cac0bd817f03ce16fc00084bf001e04b403a839d03d607b40108215069e0922096c5bf001e06641fe82db1db604b4419417f83f607e4312817b0eda047a04cc17f01310b6e2f1872b0b690b6631c81c702f50b4e11283af1bf90b1e0fd8eb0857b10dc2de42b98d36330a15ace2902120b546564223a0a60d0c739416188ca2aa2098c223026104e6108818f02c204e2158c225122d0abe1e1807884df157c137418f8396063c74e4245842205ec09787348477082c0fa823b03aa072c15a82b1048a0aba15ac23b05620914105811e8563082c1798184855f18e42ad862511b616aa122c04f0ea5001e122800685533b3400342a3a00e001a150c3d5000d0a261b38006850f0c14003428587c6001a11bc237000d06ae0d5800684fb09f4003428399de001a140c5ad000d09ee1b6800684ef0e24003426f8662001a135c577000d09a68068006845b08b400342678ae6001a0ebc1d7000d070e0e1800684cb18b40034263942a001a12fc50f000d073e0e7800684bb1ffc003425ba08a001a12bc66d000d0956354800684a7192400342518c0e001a127d075000d092e4078006804b0094003405580aa001a121c547000d0906211800683a30744003423f8842001a11dd011000d08d6408800684630af4003409d813a001a117c613000d08ae391800684533d94003421f9dca001a108c4f5000d083e2838006841712440034209891e001a103c4f7000d080e24a800683ff13e400341fb8e0e001a0fcc705000d07d6289800683e3144400341ef8a16001a0f3c509000d075627180068397138400341c785961892032c0070b22138428d833300c903e64d380f900b1068e06c80a90297001c1e6814b038d03be003800109ee138406680ef0345071e00384e10cda3b3c1fb811d206d06f67b7800683730fec0034157800e0f3427084f702ae09f464a8bbb049a2fb20dbc403000d03de01e80f683433c34003419f8ce2001a0bdc0130b55048e091817b03aa36d20cdc3290545061e1a18e73042d05ee09181d505aa320a040c08103d504561e684fb022905de3f8801518ed056e0ad8c96809b079c0f6804d1431052e27083cd09ee052c3368315014105d60c78161831a00c2098c1310389054e009812f04f616aa097c0131d61047602580f281f7004c5d640f7819217a472440ed86520bb473881b91b56026c7ec40e980be09ca043c3eb042101fe02d8f630bf5016601c8768805b380471e812f1c35004e016801306b500b601680458dfe001a016c55b005a149c2d380131bca157c70085610006157472380451dd2371c3a582d30d4632d4074869b07d201fa016c0870ab6157c2d385a501ee00b4122832b00b203b45ec80c881db03cc02cc5a50ab6158400980f70b4e00b42af855d048a151c043832901da0cac18385090006016400080b3052e03c41e582b301f6043e311807c810f156c2b080131fb216942ad855d0b4e03dc016850d0abe091400985610a4e043c04388011eae41f43f9410f8ab615742d385a501ee00b4286855f048a08a42b0800300b2004c2948527041a2a4c1a980ed068a14f407d85f7047e2a6a07dce4d0502379a043c00319ce336c140810e805b15742ad8709010e0cb4418802d093d03de2d2855d0ab6157c2b0801301ee001c04b824501f6043e54980ec81f71584001855f0aba169c14080fa812f0b1c003402d838e00b412d80b3012e334207bc0130abe169c08740ed969a06da02cc0130ac215742d2805901ee16940de85a70002004c2af855b023a14241228be71bbe288c11283550566067467c80ed137104762d280130aba09dc0de8f0d1bd2138c1cb410f9bbe378c16a8c9681f7061c70240598b4a15742ad855f0ac2004c0018a9313f20a047028dcb00b2)) (q (ReplayFast.packedGroup 6 0x36e1c380db01f60e1c06e80b1055d03ae12182f881bb1d4406dc38701620f1a06bc67b06c606ec0aa883681973b543e940c1832a245a05ec67b138502c6007849a8117087c1dd82648017063400580a10185012610381c3007602d41a780490196006c08681fb001e081c0e1808b015f03b408c408b8656003c08280991226066c26483730275012619580b503f6003c06c82070386022c0578b9d163a012c02380490eb21ecc04786251f5e1b6405e80b10b9e0c5c2b180ea816b0d6c05a830306160d6205ac1f5001e081c0e1808b01ae0ca419580db0bda200405a801900960374060814481bb081c0e185ed001e038c06c40d7801e022c06b80b5014e03741ac40eb8336038e09b812d0749037600783431f36214c06c40d795da2c74065810d06b20c3406b805f1e4a088206bc3590686067c25b820701ad01de0a1807681af07d40e1800f00760bb408c8105028e03061358451026e04f205ec0c517ba08f2058c0c5068a2f740fe409f840e1b3c0958272811f069c0c840778d22028c63a407381c2073a026c99705520812021cd3f049d00a609780e10da5003e03b82f30546003c0ff80451f4242142f68137065607c40e585e9012a391a007c029097e01dc021820301820a8c007817b01c2093408481710129003e026808f00ee0bcc039800f0086080c06082a302ae17a404a8de50d3a38f2026c07700e6003c021820301820a8c04f8157013e010c0608203054601dc0bf804c813f12fc014408f805201dc039800f0086080c06082a3097e055c04f40298182010c03982750d22023c10182a3029e37345d58028813f17a404a8e48811f03043488275011e390402182030182148c07d809e811f0304021869104ea080c151808f02f6162412e809f808601dc10182a302f62fe43128e49012a05cc09b8e50811f030434882751c8101de0ea81f9033d01ce17980430406003c06082a306b60d2402283c5079605c400e400f868a0a8c00781f915da1d7c127822e801f023c0218203000201dc03981cb068a0304151824f1cde02c41a8800f04fa001c0fb8ef90441003e2df800f04f6027c11e828704f102c60e5875907f20a1c13e827904f5023e80b83450086080c151817b01c2162c74d903a80ef01cc02182030882008407740738546010c101900b0bd2013604a81088087013402182e91d72061405e81828087010c1e382f3018206140758182809b047c021c2a3009a01cc02182e9030a061c2c5817b03420f0c009804f0451010e026807301823edc17980d7030a060c0de8043011e03dc8058076811f030412880b104ea323c07180dd19ae33dc0238f5e8087035c15180e1011e010a039c0c10546099c097839b10120f0c0c2804f021d0136060826700e62024348818503060b244268eb9009901ce0bc809701820a8c1798183037a01cc2f48759109a01da039c0c105e6060c039818501fa07d406b85bd029a085c75c818706561cbc0f08bd902ca04c20a6c0c1029905e62c482a302f5010e147804301622472060c0c1054605e41058269048905e6179820b030a0e4c0bc40c185e6082c0de820b171e030207bc1f903f6094407b4077840601dc039814d01fa061203bc277040601dc11541ad923e0cd4512419988920512089cc751c92350401c81128317126c03c413b804a126a05bc087041200940c5804b070a02dc0a382e5027608da0c5c1c105ca051a043c49b08a209cc0438f2882ff130429c868c82fb137c26d894882f30f1c1e1804f04dd03ee12780fb039d05c61e6820710c6073a0a1c14315ea0494545416588e2245a09bc18b13e619744fd409181260242043c3e7042203c4000806b010d04ce7218e230fc632f2091c63d003901660a5849a808300e40014025840604641018025026e016409180f103460594642800303e631840488133008210140f18553194e31f43a1858300d21c320b2c20302ca068a091c1a30232048c642813302cb0a7c63041338c4e32ca091c1e50123059464b40598406068c02c81190122079404940918406016408c80f1026e048c04882728247080c0d184050c420b2c09940598406068c02c812305dd01660918203026e068c012816300b208c410181a3026717b40cc405981e2035400181f30072101402e8d2a807300e42a9874500b1024e0b1816d1a3502466b79031057500961018119022203cc09982090406024c0788091004a08dc04581470fbe02d209bc1fb16f904ce10482030a6a0242091c2030231044610181a28127080c0d182090232024c04883510515043e11481a082130444084810f03b104460848cb51c7a1f8c70d408f811e05c2014c96300522472084c111021204cc71e4111996a0424614811105aa38cc0f38e4a822332d461381a105660424680846b06de001c2c48387026e0374078839e8213042408881b7000e012c5b98e3c8223380408487511c79043e2af837d0abe0b140db4109996a380408881090d06309c0874109821211440d74111876638ca084c3b31c66309c0848c290222046e222827a8223309c084810f985206dc13d804b1fe214ac29381b10839042606c820b0d0503fe70a8e2f0d363322016c95f005a281203cc20700f2096c00640d39c7632f41d48e2280f3098c08f807900fb16240bd40438246010c03a80d30c4601f206fc1d501bd) (ReplayFast.packedGroup 6 0x111418e871f0f0202ac01b4041840e007400186df039624741e681bd007a06ac0008bab0032102c327807d089e11445b78c45172a19f44924019840e0f340e587d9019e031413d8ef7082e073c0b5837b003100f6001803d001500e6139811f0072309401dcc231ded00e601c8ef7164e1ca45f9403996521ca45fa402383aa008a01bc1cb027100d61738222805b003c21e4027801e0e32009c013058d009610482a08043082430a401d800607ec11a825500760a8c176811906c207ec11a825500760bb409b8dd9040e000c0fd81f1046a0bb40e58255007604dc79d80b315da2c7408b400d801a359a00dc00301b900561e682070816034400a8417039e082400c8ff1049e07ec0228f80803308240e782730b0a0072002c1bd16522c9c13d8005053632ec1e681cb040e00240298cb90032067434b8cb28033003c08083cd040e102c0358198800b000c1038c6d000a008465d8019194e10e40e182f8803331b4002802119760094007849b0776087c1e68283077e32cc1ca8b29164e09ec0e582070032107432683648033000c59380270032006c0164025800608fc15e8cb0804306f40018b29164e09ec00280250b2628440108019004e19441e682cf01160a0c016c5d30159009602181ce800b2ca4593827b079a072c10384310fb2009422a84471356102c65383c7055e08fc2af816100ae0a9c0db803f000a076c63e402596522c9c1e681cb004a3bdc0de402584a632ec5948b2704f6105c10383cd03961f6463689ab0816329c033879d0e42018c63e806d0b22007400281dd00c900761e6828304e60d1c0bd400b801602a4007802d001b04a409389b28017003c0a386911ac9001602584148007000c0fd800b0039000e005801d000a01140014005801a08241c980050541000e0058003003b03c405a80f28007003c00581f90006051c00e84bf0bd10076006800f0006051c75c800b004a0b9c1cc400383f2002c006800f01e203cc00e800300be17a4047809f006a0efc0578098800700dc75c869104ea000a01bc00b001a003c08c80250131000e07883ab080a000a00ec29703f2003c00580d9001a3d5406a801d17f217b441184331d72050c03b80a31dbe351c0b6805b1aaa0a4c089401d801e002c06c801d058226fa01ac0f1018e03cc007800b01b23d5431085e90136086c10e80a5003a1534024829c803b0464071400b801a081c7aa81cb0016096c0d5824b01e6028407880cd00060eec1df839520ba023400d801d0202040c04e868d006a07ac0f68081069e0a3201ac74d18a60ada00ec00d00060e54103825b1eaa002c07883bf019a09ec184803520fa2d4a00dc6bd083609ea002c01b078e0abc2af8005023a08a2002c005003a095c006401d801a003c29a87be800b03c41e382af0abe00343fc81a5053601ac005827a8007000c0028cb1003a057402c401d803a0014636401d80060014658805902ce001407880f30622318200dc2691af5000e00e8005000631b401b801b192e003c0a88c6105ca046201bc2d702b6007200dc00d0412006c348840e803703cc0788045050202d2001c003003a06cc0484003800a006c01b80f303ca078c63e800f034600341e080bf000601a42c18c9d01e20c4463080390f2e0ee201cc5591d923b9c0448374806f003c139804101e5001600d800f00de016400280f3006e00e4139804180be02da01cc1e303ca03cc07883110072160c02e800d01aa1f0c1f94037800a01bc030801b00ba003402083c103ca000c3e181e3006d01060308059000a058c6838d4901e601bc00d805d001a035407480251abe0a44020400580b20184002816f1ab5001603783c700360034002804d0396211a026c00d001e095c0a34005800a0a9c161804d03ca1f0a026c0d5009a36640728d9e809b017400680d5009900e60b18d14806f003406a87690e3a3b9c6a48d571a8a00e407c803700fe357c1eb820105c23582037c00f034605b40308d5301e203cc188809280c3056402cc00f034501367b18794803b0444006401b994e003c07880f3034605640b18d59062234aa006c00d01e201bc0008079001e006c0e5800b0599006e00d800d01e2101403c82cb003a067c03a8122803b006c0798079001e079c043802e80370034078800100f2006c15981e70039006e00681c901e201bc0a5807901e6003c00d80a7010900760068079033a00ba006c04d001a05ec03081c70462018403c804d001a038402c8f6d003a07c2030c04d00e600360068272809b07ec030800d809a003202cc00f0422062a026c079001e0162017c02f009a16640998cbd001e00043948e09186e032c00780d28197046c24d404d997a00bc0008d67186e390c07e84671a6a214c1e480f71c46013472a80cb0b160a946d040cb81ee1f4406d82110216032c234404d800230dc1e480f71c46157c0078587025e036c108810b088e14745b98ef91c9601346748169000608347688981032e25fa07bc1cb001e162407b81a9042a3ef207ec02f00c201f400781a9186e03f40c980d881fb16240e58007079a18cc08a886281ef01f40e586331daa1c7a069c0d90ece2142017c0d3005e03dc71d8e43076632f207bc0f7042207bc0e5875081ef08fc0bb40a9801e02a2023c047151a02b2077c21104120742076c921032a270a06ec3351221))) (q (q (ReplayFast.packedGroup 5 0x3b202ec01d00f9016e00e80e080b3007404a4023803a008a02bc01d12c5014e001828480a301ec009404d803a0622024c2390025010e1c18012803f000c00f40418006030a01fc01d1ef900f60738012806f007477f8012806b02ec0094031803a17a2013c2590025006e0ef8758802b0654009c003002a003c06c8013090e03040134013803a000c01881f90026005400780d90036245448e817d006a171c48b865d0d86206438a83ed12223ae42f680f5006e06ec1048918806f000c01881f9001e24e41d34035800600c40fc891e8063081c0018015001e0364018825f006a3ae448882dd006e121c1768dee806f000c48b4031840e070c0188eb9006b000c49c85ed001e06d2018c0130412006c36f803c8027081c0e18003122e0074001891d002624645d580b1002a003c06c83cf0036245459f822512223ae402080f502320142009c01d000610c400a8915123a2eac01a8075006e00c4009817b0ea2162c158801b1c0e37cc6ca867d007d00c600e8003002a245448e8e3d0b8e03244a48031030100de00e8003006e24745d58015001e0364228807d008635744848125122100d601b802f08a2114c00e8003123a2eac00d8015009205ec3a8858b006a244433e80fe8093000c00d8e5f008219f42d94037840e000c00e8015001e036448e803703de0f4c25b82451756395a01bc003122e000c00e801500ea003c06c8915123a04240648bab05a600c600a8751044e010200dc0030036005400780ed01b1006e022801b0fbe00740018015001e0364128801b0d16246423e867320c2011448e81c5063617a4059803104fe33b475c81348063000c00e8015016617a418d81ad19d9006e001801d04a219cc8308045002a003c06c8055038a0c6c2f4891f00060054059891520be33b440c801b0e2a0b741e88916804f000c4844015802a0a041038003038600c40548919004e12fc0e28003006e25241568928806f0074001847d0cf62474193827f01ae3ae449b4031803a000c48e81bd041200045d5803703f200c4021c01d04120b9c0a98eb90083000c00780f5008100c61038209027e050422884530892063c018800303f2003c25f804301ea03ec0204043803a0b9c1a1832904da0fd45a78071039a1ee414140418006003c49c85ed023234e201bc003003a0824007836b005e114c08c80f51a7605ec2c58034802b005414080278006248200bc207079a003c0e586b903f21f6400b823f166e009c205401781de00ba00ac0410dbe003c01e81ab0002000c00e820703560f340de8037002e09940a48f77130a101400a838e806f081c00e8003079a072c205822d0c9e) (ReplayFast.packedGroup 4 0x48404b800d00aa001c005805f136627040f489b8801b000c005814f006606f400f80970021002e75c800d05ce001c4dc84870006005468e8c5f00a208244d889bb0cc600ac69089c10016418405e8d22802b001c041400d9d72001c16f89b08007001c00689b91d72001c00181f9008a041c02f89c1017226ca008c03100b200f2006c14f0231000e0a781190022005414a800305c6053c5248f790019005600b82990022053c5248f83003600a4127801520c2008c00484330059006e15585d10fbe117200bc011029e090c15f8a4900523e0c1278015800e012402680311996315c0af8cdc802300440288cbc8023053c008840d03ad0046008804f03ad00460a78d930041002e79685ed1e0a0cb40fc80de801309d40054007802a002405480070356003c06c40078022000400780d9037a001c00c801a8023004400b800f01b20a044b34017806a17dc1d68121002e009405440179756010a008c00f12a5002600a800f00ad001e00480010396005c1208007002200fc01c40178032014a004c001079a072c0fc823f005e012c00b800902820102025c0b1047d011e02e80fa80730f340e582090071004602e805b0021001e00783cd000e1c7c12e864f00960c740ba4003800603aa009c3dd002500a60018046803b0074014405f8006)) (q (ReplayFast.packedGroup 2 0x11c4b580271b890026001800f00ae02a40028209175603640e5825d079a011c000803a800b000c00781b88007001c006846b0016053c01b89b305ba000c10489b900a22eac004805f0cfa0a2440587a304c20894002801280132eac0288045003a331a001c00b0006053c0048147008a214a006c0030066) (ReplayFast.packedGroup 0 0xc00380a9000a08240078057000200245d580d90032))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27704 : (runProg 6 (evenMask 217) (s27704,get4 s27704 0) p27704).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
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
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4185 := (m.poolC true [13, 62] [16] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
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
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6291 := (m.poolC false [10, 63] [60] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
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
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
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
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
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
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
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
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h14 h16 h40 h60 h64 h68 h78 h79 h80 h84 h88 h96 h103 h104 h106 h124
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s27704 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3854,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1095,(R (R Z5129 u14 14) u78 78),Z1095,Z1095⟩,⟨(R u103 Z2019 103),Z6562,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R Z2810 u39 39),(R (R Z7743 u40 40) u104 104),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R Z164 u20 20),(R (R Z4152 u14 14) u78 78),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1322,(R (R Z5293 u79 79) u106 106),Z1322,Z1322⟩,⟨(R u60 Z2254 60),(R (R Z6819 u68 68) u88 88),(R u60 Z2254 60),(R u60 Z2254 60)⟩,Z3018⟩,⟨⟨(R u65 Z447 65),Z4718,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1484 93),(R Z5773 u106 106),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2435,(R (R Z7147 u40 40) u104 104),Z2435,Z2435⟩,Z3304⟩,⟨⟨(R Z614 u80 80),Z4964,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1761,Z6194,Z1761,Z1761⟩,⟨(R u49 Z2590 49),(R (R Z7543 u40 40) u104 104),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3880,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1143 u88 88),(R (R Z5160 u14 14) u78 78),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2151,(R (R Z6604 u40 40) u104 104),Z2151,Z2151⟩,⟨Z2841,(R (R Z7774 u40 40) u104 104),Z2841,Z2841⟩⟩,⟨⟨Z277,(R (R Z4184 u14 14) u78 78),Z277,Z277⟩,⟨Z1357,Z5438,Z1357,Z1357⟩,⟨(R u45 Z2297 45),(R Z6843 u68 68),(R u45 Z2297 45),(R u45 Z2297 45)⟩,(R u60 Z3066 60)⟩,⟨⟨Z512,(R (R Z4767 u14 14) u78 78),Z512,Z512⟩,⟨Z1500,(R Z5986 u68 68),Z1500,Z1500⟩,⟨(R u49 Z2497 49),Z7245,(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3355⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5027,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1820,Z6358,Z1820,Z1820⟩,⟨(R Z2651 u20 20),(R (R (R Z7611 u40 40) u64 64) u104 104),(R Z2651 u20 20),(R Z2651 u20 20)⟩,Z3654⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4028,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1186,(R (R Z5188 u14 14) u78 78),Z1186,Z1186⟩,⟨Z2213,Z6658,Z2213,Z2213⟩,⟨(R (R Z2891 u88 88) u104 104),(R (R Z7806 u40 40) u104 104),(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨Z321,Z4318,Z321,Z321⟩,⟨Z1395,Z5545,Z1395,Z1395⟩,⟨(R u109 Z2319 109),(R Z6864 u68 68),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3158⟩,⟨⟨Z558,Z4867,Z558,Z558⟩,⟨(R u29 Z1569 29),(R Z6054 u88 88),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2519 113),Z7318,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3471⟩,⟨⟨(R u84 Z924 84),(R (R (R Z5071 u14 14) u78 78) u79 79),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1858,Z6414,Z1858,Z1858⟩,⟨Z2737,(R Z7658 u88 88),Z2737,Z2737⟩,Z3737⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R (R Z4122 u14 14) u78 78) u79 79),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R Z1226 u20 20) u32 32),(R (R Z5240 u79 79) u106 106),(R (R Z1226 u20 20) u32 32),(R (R Z1226 u20 20) u32 32)⟩,⟨Z2237,(R (R (R Z6756 u40 40) u68 68) u104 104),Z2237,Z2237⟩,⟨(R u60 Z2961 60),(R Z7847 u64 64),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨(R u16 Z361 16),Z4408,(R u16 Z361 16),(R u16 Z361 16)⟩,⟨(R (R Z1434 u20 20) u32 32),Z5638,(R (R Z1434 u20 20) u32 32),(R (R Z1434 u20 20) u32 32)⟩,⟨(R u109 Z2357 109),(R (R Z7001 u40 40) u104 104),(R u109 Z2357 109),(R u109 Z2357 109)⟩,(R Z3232 u64 64)⟩,⟨⟨Z574,(R (R Z4916 u14 14) u78 78),Z574,Z574⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6118,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2552 113),(R (R Z7373 u40 40) u104 104),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3536⟩,⟨⟨(R u84 Z1019 84),(R (R Z5106 u14 14) u78 78),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R Z1948 u40 40),(R Z6484 u88 88),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2780,(R (R Z7697 u40 40) u104 104),Z2780,Z2780⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3861,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1108,(R (R Z5134 u14 14) u78 78),Z1108,Z1108⟩,⟨(R (R u103 Z2024 103) u104 104),(R (R Z6572 u40 40) u104 104),(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨(R u103 Z2819 103),(R (R (R Z7747 u40 40) u64 64) u104 104),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R u1 Z195 1),(R (R (R Z4162 u14 14) u78 78) u106 106),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1330,(R Z5298 u79 79),Z1330,Z1330⟩,⟨(R u60 Z2259 60),(R (R Z6823 u68 68) u88 88),(R u60 Z2259 60),(R u60 Z2259 60)⟩,Z3042⟩,⟨⟨Z475,(R (R (R Z4751 u14 14) u78 78) u79 79),Z475,Z475⟩,⟨(R u93 Z1488 93),Z5813,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2473,Z7181,Z2473,Z2473⟩,(R Z3311 u124 124)⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4981,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R Z1786 u39 39),Z6238,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2604 113),(R Z7565 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3884,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1147 u88 88),(R (R (R Z5172 u14 14) u78 78) u106 106),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2158,(R (R Z6612 u40 40) u104 104),Z2158,Z2158⟩,⟨(R (R Z2861 u40 40) u64 64),Z7778,(R (R Z2861 u40 40) u64 64),(R (R Z2861 u40 40) u64 64)⟩⟩,⟨⟨Z289,(R (R Z4188 u14 14) u78 78),Z289,Z289⟩,⟨Z1363,Z5445,Z1363,Z1363⟩,⟨(R u45 Z2303 45),(R Z6849 u68 68),(R u45 Z2303 45),(R u45 Z2303 45)⟩,(R (R u60 Z3074 60) u64 64)⟩,⟨⟨Z522,(R Z4782 u79 79),Z522,Z522⟩,⟨(R u96 (R u93 Z1527 93) 96),(R (R (R Z6000 u40 40) u68 68) u104 104),(R u96 (R u93 Z1527 93) 96),(R u96 (R u93 Z1527 93) 96)⟩,⟨(R u113 Z2507 113),Z7254,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3375⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5040 u106 106),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1827,(R (R Z6370 u40 40) u104 104),Z1827,Z1827⟩,⟨(R u84 Z2673 84),(R (R (R Z7635 u40 40) u88 88) u104 104),(R u84 Z2673 84),(R u84 Z2673 84)⟩,Z3674⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4050 u14 14) u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1193,(R Z5210 u79 79),Z1193,Z1193⟩,⟨Z2219,Z6680,Z2219,Z2219⟩,⟨Z2916,(R (R Z7810 u40 40) u104 104),Z2916,Z2916⟩⟩,⟨⟨Z332,Z4336,Z332,Z332⟩,⟨Z1406,Z5555,Z1406,Z1406⟩,⟨(R u109 Z2323 109),(R (R Z6883 u64 64) u68 68),(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R Z3182 u64 64)⟩,⟨⟨Z562,(R Z4887 u106 106),Z562,Z562⟩,⟨(R u93 Z1590 93),(R (R Z6070 u40 40) u104 104),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2524 49),(R (R (R Z7335 u40 40) u88 88) u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3493⟩,⟨⟨Z936,(R (R Z5090 u14 14) u78 78),Z936,Z936⟩,⟨(R (R Z1870 u68 68) u104 104),Z6426,(R (R Z1870 u68 68) u104 104),(R (R Z1870 u68 68) u104 104)⟩,⟨Z2749,(R (R (R Z7663 u40 40) u88 88) u104 104),Z2749,Z2749⟩,Z3758⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4131 u14 14) u78 78),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u29 Z1260 29),(R Z5245 u79 79),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2241,(R Z6766 u68 68),Z2241,Z2241⟩,(R Z2994 u124 124)⟩,⟨⟨(R u16 Z370 16),Z4450,(R u16 Z370 16),(R u16 Z370 16)⟩,⟨(R u96 Z1445 96),Z5652,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u45 Z2383 45),(R (R (R Z7015 u40 40) u64 64) u104 104),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3237⟩,⟨⟨Z579,(R Z4922 u79 79),Z579,Z579⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6138 u40 40) u104 104),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2556 113),(R Z7397 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3546⟩,⟨⟨(R (R u84 Z1037 84) u88 88),(R (R Z5113 u14 14) u78 78),(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨Z1967,Z6518,Z1967,Z1967⟩,⟨Z2784,(R (R Z7709 u40 40) u104 104),Z2784,Z2784⟩,Z3806⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3868,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1119,(R (R (R Z5150 u14 14) u78 78) u106 106),Z1119,Z1119⟩,⟨(R (R u103 Z2028 103) u104 104),Z6586,(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨(R u103 Z2827 103),(R Z7753 u64 64),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4168 u14 14) u78 78),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1347,(R Z5308 u79 79),Z1347,Z1347⟩,⟨Z2275,(R (R (R Z6828 u64 64) u68 68) u88 88),Z2275,Z2275⟩,(R Z3048 u124 124)⟩,⟨⟨Z488,(R (R Z4756 u14 14) u78 78),Z488,Z488⟩,⟨(R u93 Z1492 93),Z5856,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R (R Z2485 u80 80) u104 104),Z7212,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,Z3325⟩,⟨⟨(R u16 Z729 16),Z4997,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R Z1791 u39 39),(R (R Z6262 u40 40) u104 104),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2614 113),(R (R Z7577 u64 64) u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z3978 u14 14) u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1155,(R (R (R Z5177 u14 14) u78 78) u106 106),Z1155,Z1155⟩,⟨Z2189,(R (R Z6620 u40 40) u104 104),Z2189,Z2189⟩,⟨(R (R Z2866 u40 40) u64 64),(R (R Z7797 u40 40) u104 104),(R (R Z2866 u40 40) u64 64),(R (R Z2866 u40 40) u64 64)⟩⟩,⟨⟨Z296,(R Z4219 u79 79),Z296,Z296⟩,⟨Z1374,Z5480,Z1374,Z1374⟩,⟨(R u45 Z2310 45),(R (R (R Z6856 u40 40) u68 68) u104 104),(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨Z536,Z4809,Z536,Z536⟩,⟨(R u93 Z1533 93),(R Z6018 u68 68),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2511 113),(R (R Z7269 u40 40) u104 104),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3417⟩,⟨⟨Z901,(R (R (R Z5060 u14 14) u78 78) u79 79),Z901,Z901⟩,⟨Z1834,Z6386,Z1834,Z1834⟩,⟨Z2705,(R Z7640 u88 88),Z2705,Z2705⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4070,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1198 u88 88),(R Z5218 u79 79),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2224,(R Z6706 u64 64),Z2224,Z2224⟩,⟨(R u113 Z2933 113),(R (R Z7815 u40 40) u104 104),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u103 Z345 103),Z4366,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1410,(R Z5610 u106 106),Z1410,Z1410⟩,⟨(R u109 Z2328 109),(R (R (R Z6974 u40 40) u88 88) u104 104),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3197⟩,⟨⟨(R u16 Z566 16),(R (R Z4906 u14 14) u78 78),(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R u96 Z1645 96),Z6082,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u49 Z2528 49),(R (R Z7342 u64 64) u88 88),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3500⟩,⟨⟨(R Z959 u20 20),(R (R Z5096 u14 14) u78 78),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u109 Z1906 109),Z6440,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2763,(R Z7667 u88 88),Z2763,Z2763⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4136 u14 14) u78 78),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u93 Z1287 93),(R Z5254 u79 79),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u60 Z2245 60),(R Z6774 u68 68),(R u60 Z2245 60),(R u60 Z2245 60)⟩,(R (R Z2998 u106 106) u124 124)⟩,⟨⟨(R (R (R (R Z404 u68 68) u80 80) u88 88) u104 104),Z4506,(R (R (R (R Z404 u68 68) u80 80) u88 88) u104 104),(R (R (R (R Z404 u68 68) u80 80) u88 88) u104 104)⟩,⟨(R u84 Z1453 84),(R Z5688 u106 106),(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u45 Z2395 45),(R (R Z7099 u40 40) u104 104),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3260⟩,⟨⟨(R u16 Z584 16),(R (R Z4930 u79 79) u106 106),(R u16 Z584 16),(R u16 Z584 16)⟩,⟨Z1723,Z6154,Z1723,Z1723⟩,⟨(R u49 Z2576 49),(R (R Z7511 u64 64) u88 88),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3564⟩,⟨⟨Z1042,(R (R Z5118 u14 14) u78 78),Z1042,Z1042⟩,⟨(R Z1971 u104 104),Z6536,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2789,Z7730,Z2789,Z2789⟩,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3876,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1138,(R (R Z5155 u14 14) u78 78),Z1138,Z1138⟩,⟨(R u109 Z2122 109),Z6596,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u103 Z2832 103),(R (R Z7770 u40 40) u104 104),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z266,(R (R Z4175 u14 14) u78 78),Z266,Z266⟩,⟨Z1353,Z5427,Z1353,Z1353⟩,⟨(R (R Z2291 u106 106) u124 124),(R Z6832 u68 68),(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,(R u60 Z3056 60)⟩,⟨⟨(R (R Z508 u78 78) u106 106),(R (R Z4762 u14 14) u78 78),(R (R Z508 u78 78) u106 106),(R (R Z508 u78 78) u106 106)⟩,⟨(R u93 Z1496 93),(R Z5962 u68 68),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2491 49),(R (R Z7237 u64 64) u88 88),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3341⟩,⟨⟨(R u16 Z786 16),Z5016,(R u16 Z786 16),(R u16 Z786 16)⟩,⟨(R u103 Z1808 103),Z6282,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2628,(R (R Z7605 u40 40) u104 104),Z2628,Z2628⟩,Z3645⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4000,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1167,(R (R Z5182 u14 14) u78 78),Z1167,Z1167⟩,⟨Z2209,(R (R (R Z6628 u40 40) u64 64) u104 104),Z2209,Z2209⟩,⟨Z2877,(R (R Z7801 u40 40) u104 104),Z2877,Z2877⟩⟩,⟨⟨Z300,(R Z4248 u79 79),Z300,Z300⟩,⟨Z1383,Z5508,Z1383,Z1383⟩,⟨(R u109 Z2315 109),(R (R (R Z6860 u40 40) u68 68) u104 104),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨Z546,Z4836,Z546,Z546⟩,⟨(R u29 Z1565 29),Z6034,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2515 113),Z7280,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3462⟩,⟨⟨(R u84 Z920 84),(R (R (R (R Z5066 u14 14) u78 78) u79 79) u106 106),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R Z1844 u40 40),(R Z6398 u64 64),(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R u113 Z2719 113),(R Z7645 u88 88),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4095 u106 106),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1211,(R Z5230 u79 79),Z1211,Z1211⟩,⟨Z2231,(R (R (R Z6740 u40 40) u68 68) u104 104),Z2231,Z2231⟩,⟨(R u60 Z2949 60),(R Z7831 u64 64),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨(R u16 Z355 16),Z4375,(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1416,Z5621,Z1416,Z1416⟩,⟨(R u45 Z2332 45),(R (R Z6981 u64 64) u88 88),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3207⟩,⟨⟨(R u16 Z570 16),(R (R Z4911 u14 14) u78 78),(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u96 (R (R Z1656 u80 80) u88 88) 96),Z6094,(R u96 (R (R Z1656 u80 80) u88 88) 96),(R u96 (R (R Z1656 u80 80) u88 88) 96)⟩,⟨(R u49 Z2532 49),(R (R Z7362 u40 40) u104 104),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3506⟩,⟨⟨(R u84 Z969 84),(R (R Z5101 u14 14) u78 78),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1943,(R (R (R Z6462 u40 40) u88 88) u104 104),Z1943,Z1943⟩,⟨Z2775,(R (R Z7686 u64 64) u88 88),Z2775,Z2775⟩,Z3773⟩⟩,⟨⟨⟨Z150,(R (R Z4143 u14 14) u78 78),Z150,Z150⟩,⟨Z1309,(R Z5280 u79 79),Z1309,Z1309⟩,⟨(R u60 Z2250 60),(R (R Z6805 u64 64) u68 68),(R u60 Z2250 60),(R u60 Z2250 60)⟩,(R u60 Z3004 60)⟩,⟨⟨(R u1 Z420 1),Z4608,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u29 Z1470 29),Z5701,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2411 109),(R (R Z7120 u40 40) u104 104),(R u109 Z2411 109),(R u109 Z2411 109)⟩,(R u96 Z3294 96)⟩,⟨⟨Z601,(R Z4936 u79 79),Z601,Z601⟩,⟨Z1750,(R Z6166 u64 64),Z1750,Z1750⟩,⟨(R u49 Z2586 49),(R (R Z7539 u40 40) u104 104),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3575⟩,⟨⟨(R u93 Z1076 93),(R (R Z5123 u14 14) u78 78),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1975,Z6554,Z1975,Z1975⟩,⟨Z2802,Z7737,Z2802,Z2802⟩,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3858,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1096,(R (R (R Z5131 u14 14) u78 78) u106 106),Z1096,Z1096⟩,⟨(R u103 Z2021 103),Z6564,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R Z2811 u39 39),(R (R Z7744 u40 40) u104 104),(R Z2811 u39 39),(R Z2811 u39 39)⟩⟩,⟨⟨(R Z165 u20 20),(R (R Z4154 u14 14) u78 78),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1323,(R (R Z5294 u79 79) u106 106),Z1323,Z1323⟩,⟨(R u60 Z2256 60),(R (R Z6820 u68 68) u88 88),(R u60 Z2256 60),(R u60 Z2256 60)⟩,Z3037⟩,⟨⟨(R u65 Z452 65),(R (R Z4733 u14 14) u78 78),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u93 Z1485 93),Z5781,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u16 Z2448 16),(R (R Z7148 u40 40) u104 104),(R u16 Z2448 16),(R u16 Z2448 16)⟩,(R u96 Z3305 96)⟩,⟨⟨(R (R Z616 u68 68) u80 80),Z4966,(R (R Z616 u68 68) u80 80),(R (R Z616 u68 68) u80 80)⟩,⟨(R Z1762 u106 106),Z6198,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2591 49),(R (R Z7544 u40 40) u104 104),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3881,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1144 u88 88),(R (R Z5161 u14 14) u78 78),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2152,(R (R Z6606 u40 40) u104 104),Z2152,Z2152⟩,⟨Z2844,(R (R (R Z7775 u40 40) u64 64) u104 104),Z2844,Z2844⟩⟩,⟨⟨Z283,(R (R Z4185 u14 14) u78 78),Z283,Z283⟩,⟨Z1358,Z5439,Z1358,Z1358⟩,⟨(R u45 Z2298 45),(R Z6844 u68 68),(R u45 Z2298 45),(R u45 Z2298 45)⟩,(R u60 Z3068 60)⟩,⟨⟨Z513,(R Z4769 u79 79),Z513,Z513⟩,⟨(R u29 Z1505 29),(R Z5990 u68 68),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2501 49),Z7246,(R u49 Z2501 49),(R u49 Z2501 49)⟩,Z3357⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5028,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1821,Z6362,Z1821,Z1821⟩,⟨(R u84 Z2661 84),Z7624,(R u84 Z2661 84),(R u84 Z2661 84)⟩,Z3656⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4036,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1190,(R (R Z5189 u14 14) u78 78),Z1190,Z1190⟩,⟨Z2214,Z6664,Z2214,Z2214⟩,⟨(R (R Z2892 u88 88) u104 104),(R (R (R Z7807 u40 40) u64 64) u104 104),(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨(R Z323 u39 39),Z4319,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1396,Z5547,Z1396,Z1396⟩,⟨(R u109 Z2320 109),(R Z6865 u68 68),(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R Z3179 u64 64)⟩,⟨⟨(R Z559 u79 79),Z4871,(R Z559 u79 79),(R Z559 u79 79)⟩,⟨(R u96 (R u93 Z1580 93) 96),Z6058,(R u96 (R u93 Z1580 93) 96),(R u96 (R u93 Z1580 93) 96)⟩,⟨(R u113 Z2521 113),Z7323,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3488⟩,⟨⟨(R u84 Z925 84),(R (R (R Z5072 u14 14) u78 78) u79 79),(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R (R Z1866 u68 68) u104 104),(R (R Z6418 u40 40) u104 104),(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨Z2738,(R (R (R Z7660 u40 40) u88 88) u104 104),Z2738,Z2738⟩,Z3738⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R (R Z4123 u14 14) u78 78) u79 79),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R (R Z1227 u20 20) u32 32),(R Z5241 u79 79),(R (R Z1227 u20 20) u32 32),(R (R Z1227 u20 20) u32 32)⟩,⟨Z2238,(R Z6757 u68 68),Z2238,Z2238⟩,⟨(R u60 Z2962 60),Z7849,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R u16 Z364 16),Z4418,(R u16 Z364 16),(R u16 Z364 16)⟩,⟨(R u96 Z1440 96),Z5645,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u109 Z2358 109),(R (R Z7011 u40 40) u104 104),(R u109 Z2358 109),(R u109 Z2358 109)⟩,(R Z3233 u64 64)⟩,⟨⟨(R u16 Z576 16),(R (R Z4917 u14 14) u78 78),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6130,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2553 113),(R (R Z7374 u40 40) u104 104),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3538⟩,⟨⟨(R u84 Z1024 84),(R (R (R Z5108 u14 14) u78 78) u106 106),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R Z1950 u40 40),Z6494,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨Z2781,(R (R Z7705 u40 40) u104 104),Z2781,Z2781⟩,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3862,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1111,(R (R Z5136 u14 14) u78 78),Z1111,Z1111⟩,⟨(R (R u103 Z2025 103) u104 104),Z6574,(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨(R u103 Z2821 103),Z7748,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R u65 Z221 65),(R (R (R Z4163 u14 14) u78 78) u106 106),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1331,(R Z5299 u79 79),Z1331,Z1331⟩,⟨(R u60 Z2261 60),(R (R Z6824 u68 68) u88 88),(R u60 Z2261 60),(R u60 Z2261 60)⟩,Z3044⟩,⟨⟨(R Z481 u14 14),(R (R Z4753 u14 14) u78 78),(R Z481 u14 14),(R Z481 u14 14)⟩,⟨(R u93 Z1489 93),Z5816,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R Z2482 u104 104),Z7183,(R Z2482 u104 104),(R Z2482 u104 104)⟩,Z3317⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4989,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R Z1787 u39 39),Z6242,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2605 113),(R (R (R Z7570 u40 40) u88 88) u104 104),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3885,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1148,(R (R (R Z5173 u14 14) u78 78) u106 106),Z1148,Z1148⟩,⟨Z2159,(R (R Z6614 u40 40) u104 104),Z2159,Z2159⟩,⟨(R Z2862 u64 64),(R Z7781 u64 64),(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨Z292,(R Z4196 u79 79),Z292,Z292⟩,⟨Z1368,Z5449,Z1368,Z1368⟩,⟨(R u45 Z2305 45),(R Z6851 u68 68),(R u45 Z2305 45),(R u45 Z2305 45)⟩,(R (R u60 Z3075 60) u64 64)⟩,⟨⟨Z524,Z4800,Z524,Z524⟩,⟨(R u96 (R u93 Z1528 93) 96),(R Z6002 u68 68),(R u96 (R u93 Z1528 93) 96),(R u96 (R u93 Z1528 93) 96)⟩,⟨(R u113 Z2508 113),(R (R Z7257 u40 40) u104 104),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3382⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5042,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1828,(R (R Z6371 u40 40) u104 104),Z1828,Z1828⟩,⟨(R Z2675 u124 124),(R Z7636 u88 88),(R Z2675 u124 124),(R Z2675 u124 124)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4051 u14 14) u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1195 u88 88),(R Z5213 u79 79),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2220,Z6690,Z2220,Z2220⟩,⟨(R u113 Z2921 113),(R (R (R Z7811 u40 40) u64 64) u104 104),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u103 Z333 103),Z4350,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1407,(R Z5570 u106 106),Z1407,Z1407⟩,⟨(R u109 Z2324 109),Z6927,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3183⟩,⟨⟨(R Z563 u79 79),Z4894,(R Z563 u79 79),(R Z563 u79 79)⟩,⟨(R u93 Z1592 93),(R (R Z6072 u40 40) u104 104),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2525 49),(R Z7336 u88 88),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3495⟩,⟨⟨Z953,(R (R Z5092 u14 14) u78 78),Z953,Z953⟩,⟨(R u45 Z1879 45),Z6430,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2750,(R (R (R Z7664 u40 40) u88 88) u104 104),Z2750,Z2750⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4132 u14 14) u78 78),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u29 Z1267 29),(R Z5246 u79 79),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2242,(R Z6770 u68 68),Z2242,Z2242⟩,(R (R Z2995 u106 106) u124 124)⟩,⟨⟨(R (R (R Z401 u68 68) u80 80) u104 104),Z4454,(R (R (R Z401 u68 68) u80 80) u104 104),(R (R (R Z401 u68 68) u80 80) u104 104)⟩,⟨(R u84 Z1447 84),Z5668,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u45 Z2385 45),Z7017,(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3242⟩,⟨⟨Z580,(R Z4923 u79 79),Z580,Z580⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z6140 u40 40) u104 104),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2557 113),(R (R Z7493 u40 40) u104 104),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3547⟩,⟨⟨(R (R u84 (R Z1038 u68 68) 84) u88 88),(R (R Z5114 u14 14) u78 78),(R (R u84 (R Z1038 u68 68) 84) u88 88),(R (R u84 (R Z1038 u68 68) 84) u88 88)⟩,⟨Z1968,Z6522,Z1968,Z1968⟩,⟨Z2785,(R (R Z7710 u40 40) u104 104),Z2785,Z2785⟩,Z3811⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3873,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1127,(R (R Z5151 u14 14) u78 78),Z1127,Z1127⟩,⟨(R u45 Z2084 45),Z6590,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2828,Z7755,Z2828,Z2828⟩⟩,⟨⟨Z244,(R (R Z4171 u14 14) u78 78),Z244,Z244⟩,⟨Z1348,Z5418,Z1348,Z1348⟩,⟨Z2277,(R Z6829 u68 68),Z2277,Z2277⟩,(R Z3049 u124 124)⟩,⟨⟨Z499,(R (R Z4758 u14 14) u78 78),Z499,Z499⟩,⟨(R u93 Z1493 93),Z5859,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R (R Z2486 u80 80) u104 104),(R Z7214 u64 64),(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,Z3328⟩,⟨⟨Z750,Z5000,Z750,Z750⟩,⟨(R u103 Z1796 103),(R (R Z6264 u40 40) u104 104),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2615 113),Z7581,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3641⟩⟩,⟨⟨⟨Z35,(R (R Z3979 u14 14) u78 78),Z35,Z35⟩,⟨Z1157,(R (R Z5178 u14 14) u78 78),Z1157,Z1157⟩,⟨Z2197,(R (R Z6622 u40 40) u104 104),Z2197,Z2197⟩,⟨Z2867,(R (R Z7798 u40 40) u104 104),Z2867,Z2867⟩⟩,⟨⟨(R Z297 u78 78),(R Z4220 u79 79),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1380,(R Z5492 u106 106),Z1380,Z1380⟩,⟨(R u45 Z2312 45),(R (R (R Z6857 u40 40) u68 68) u104 104),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨Z537,Z4811,Z537,Z537⟩,⟨(R u93 Z1535 93),(R Z6022 u68 68),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2512 113),(R (R Z7270 u40 40) u104 104),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3422⟩,⟨⟨(R Z904 u20 20),(R (R (R Z5061 u14 14) u78 78) u79 79),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1838,Z6390,Z1838,Z1838⟩,⟨(R u113 Z2708 113),(R Z7641 u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3712⟩⟩,⟨⟨⟨(R Z87 u68 68),Z4074,(R Z87 u68 68),(R Z87 u68 68)⟩,⟨(R Z1199 u88 88),(R Z5220 u79 79),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2225,(R Z6710 u64 64),Z2225,Z2225⟩,⟨(R u113 Z2939 113),(R (R (R Z7816 u40 40) u64 64) u104 104),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z347 u79 79),Z4368,(R Z347 u79 79),(R Z347 u79 79)⟩,⟨Z1411,Z5612,Z1411,Z1411⟩,⟨Z2329,(R Z6975 u88 88),Z2329,Z2329⟩,Z3202⟩,⟨⟨Z567,(R (R Z4907 u14 14) u78 78),Z567,Z567⟩,⟨(R u96 (R (R Z1653 u80 80) u88 88) 96),Z6086,(R u96 (R (R Z1653 u80 80) u88 88) 96),(R u96 (R (R Z1653 u80 80) u88 88) 96)⟩,⟨(R u49 Z2529 49),(R (R Z7345 u40 40) u104 104),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3501⟩,⟨⟨(R Z960 u20 20),(R (R Z5097 u14 14) u78 78),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z6446 u64 64),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2770,(R Z7668 u88 88),Z2770,Z2770⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4138 u14 14) u78 78),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u93 Z1299 93),(R Z5256 u79 79),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2246,(R Z6776 u68 68),Z2246,Z2246⟩,Z2999⟩,⟨⟨(R (R (R (R Z405 u68 68) u80 80) u88 88) u104 104),Z4510,(R (R (R (R Z405 u68 68) u80 80) u88 88) u104 104),(R (R (R (R Z405 u68 68) u80 80) u88 88) u104 104)⟩,⟨(R u96 (R u84 Z1456 84) 96),Z5693,(R u96 (R u84 Z1456 84) 96),(R u96 (R u84 Z1456 84) 96)⟩,⟨(R u45 Z2398 45),(R (R (R Z7110 u40 40) u88 88) u104 104),(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3261⟩,⟨⟨Z585,(R Z4932 u79 79),Z585,Z585⟩,⟨Z1735,Z6156,Z1735,Z1735⟩,⟨(R u49 Z2577 49),(R (R Z7514 u40 40) u104 104),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3566⟩,⟨⟨(R u29 Z1044 29),(R (R (R Z5120 u14 14) u78 78) u106 106),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1972 u104 104),(R (R Z6538 u40 40) u104 104),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2791,(R (R Z7733 u40 40) u104 104),Z2791,Z2791⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3877,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1140,(R (R Z5156 u14 14) u78 78),Z1140,Z1140⟩,⟨(R u109 Z2128 109),(R Z6598 u64 64),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u103 Z2833 103),(R (R Z7771 u40 40) u104 104),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z270,(R (R Z4176 u14 14) u78 78),Z270,Z270⟩,⟨Z1354,Z5429,Z1354,Z1354⟩,⟨(R (R Z2292 u106 106) u124 124),(R Z6834 u68 68),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,(R u60 Z3060 60)⟩,⟨⟨(R Z509 u106 106),(R (R Z4763 u14 14) u78 78),(R Z509 u106 106),(R Z509 u106 106)⟩,⟨(R u93 Z1497 93),(R Z5966 u68 68),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2493 49),(R (R Z7240 u40 40) u104 104),(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3351⟩,⟨⟨(R u16 Z795 16),Z5019,(R u16 Z795 16),(R u16 Z795 16)⟩,⟨(R u103 Z1809 103),(R Z6291 u64 64),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u60 Z2633 60),(R (R Z7607 u40 40) u104 104),(R u60 Z2633 60),(R u60 Z2633 60)⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4012,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1169,(R (R Z5183 u14 14) u78 78),Z1169,Z1169⟩,⟨Z2210,Z6638,Z2210,Z2210⟩,⟨(R Z2888 u88 88),(R (R (R Z7802 u40 40) u64 64) u104 104),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨Z308,(R Z4252 u79 79),Z308,Z308⟩,⟨Z1384,Z5522,Z1384,Z1384⟩,⟨(R u109 Z2316 109),(R (R (R Z6861 u40 40) u68 68) u104 104),(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨Z547,(R Z4842 u106 106),Z547,Z547⟩,⟨(R u29 Z1566 29),Z6038,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2516 113),(R Z7282 u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3463⟩,⟨⟨(R u84 Z921 84),(R (R (R Z5067 u14 14) u78 78) u79 79),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1846,(R Z6402 u88 88),Z1846,Z1846⟩,⟨(R u113 Z2726 113),(R (R (R Z7652 u40 40) u88 88) u104 104),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3722⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4108,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1217,(R Z5233 u79 79),Z1217,Z1217⟩,⟨Z2232,(R Z6745 u68 68),Z2232,Z2232⟩,⟨(R u60 Z2950 60),(R Z7832 u64 64),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨Z356,Z4382,Z356,Z356⟩,⟨(R u60 Z1417 60),Z5623,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u45 Z2334 45),(R (R Z6984 u40 40) u104 104),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3208⟩,⟨⟨(R u16 Z571 16),(R (R Z4912 u14 14) u78 78),(R u16 Z571 16),(R u16 Z571 16)⟩,⟨(R u96 (R (R Z1657 u80 80) u88 88) 96),(R Z6098 u64 64),(R u96 (R (R Z1657 u80 80) u88 88) 96),(R u96 (R (R Z1657 u80 80) u88 88) 96)⟩,⟨(R u113 Z2549 113),(R (R Z7370 u40 40) u104 104),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3527⟩,⟨⟨(R u84 Z970 84),(R (R Z5102 u14 14) u78 78),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R Z1945 u40 40),(R (R (R Z6464 u40 40) u88 88) u104 104),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2776,(R (R Z7687 u64 64) u88 88),Z2776,Z2776⟩,Z3774⟩⟩,⟨⟨⟨Z159,(R (R Z4144 u14 14) u78 78),Z159,Z159⟩,⟨Z1311,(R Z5281 u79 79),Z1311,Z1311⟩,⟨Z2251,(R Z6809 u68 68),Z2251,Z2251⟩,(R u60 Z3005 60)⟩,⟨⟨(R u1 Z421 1),Z4620,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u29 Z1473 29),Z5704,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R Z7129 u40 40) u104 104),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3298⟩,⟨⟨Z607,Z4953,Z607,Z607⟩,⟨Z1757,Z6170,Z1757,Z1757⟩,⟨(R u49 Z2587 49),(R (R Z7540 u40 40) u104 104),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3578⟩,⟨⟨(R u93 Z1077 93),(R (R Z5125 u14 14) u78 78),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1976 u104 104),Z6556,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2805,(R Z7740 u64 64),Z2805,Z2805⟩,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3859,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1101,(R (R Z5132 u14 14) u78 78),Z1101,Z1101⟩,⟨(R u103 Z2022 103),(R Z6566 u64 64),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R Z2812 u39 39),(R (R Z7745 u40 40) u104 104),(R Z2812 u39 39),(R Z2812 u39 39)⟩⟩,⟨⟨(R Z166 u20 20),(R (R Z4155 u14 14) u78 78),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1327,(R (R Z5296 u79 79) u106 106),Z1327,Z1327⟩,⟨Z2257,(R (R (R (R Z6821 u40 40) u68 68) u88 88) u104 104),Z2257,Z2257⟩,Z3038⟩,⟨⟨Z455,Z4747,Z455,Z455⟩,⟨(R u93 Z1486 93),Z5785,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R (R Z2456 u40 40) u64 64),(R (R Z7150 u40 40) u104 104),(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,(R u96 Z3306 96)⟩,⟨⟨(R (R Z617 u68 68) u80 80),Z4969,(R (R Z617 u68 68) u80 80),(R (R Z617 u68 68) u80 80)⟩,⟨(R Z1763 u106 106),(R (R Z6202 u40 40) u104 104),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2602 113),(R (R (R Z7545 u40 40) u64 64) u104 104),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3593⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3882,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1145 u88 88),(R (R Z5163 u14 14) u78 78),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2156,(R (R Z6608 u40 40) u104 104),Z2156,Z2156⟩,⟨Z2847,Z7776,Z2847,Z2847⟩⟩,⟨⟨Z285,(R (R Z4186 u14 14) u78 78),Z285,Z285⟩,⟨Z1359,Z5441,Z1359,Z1359⟩,⟨(R u45 Z2299 45),(R (R Z6847 u64 64) u68 68),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u60 Z3072 60)⟩,⟨⟨Z518,(R Z4772 u79 79),Z518,Z518⟩,⟨(R u29 Z1507 29),(R Z5996 u68 68),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2505 49),(R (R Z7249 u40 40) u104 104),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3359⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5036 u106 106),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1822,Z6366,Z1822,Z1822⟩,⟨(R u84 Z2667 84),Z7630,(R u84 Z2667 84),(R u84 Z2667 84)⟩,Z3671⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4044,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1191,(R (R Z5192 u14 14) u78 78),Z1191,Z1191⟩,⟨Z2217,Z6666,Z2217,Z2217⟩,⟨Z2893,(R (R Z7808 u40 40) u104 104),Z2893,Z2893⟩⟩,⟨⟨Z329,Z4322,Z329,Z329⟩,⟨Z1401,Z5549,Z1401,Z1401⟩,⟨(R u109 Z2321 109),(R (R Z6868 u64 64) u68 68),(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R Z3180 u64 64)⟩,⟨⟨(R Z560 u79 79),Z4872,(R Z560 u79 79),(R Z560 u79 79)⟩,⟨(R u96 (R u93 Z1581 93) 96),Z6062,(R u96 (R u93 Z1581 93) 96),(R u96 (R u93 Z1581 93) 96)⟩,⟨Z2522,(R (R Z7324 u40 40) u104 104),Z2522,Z2522⟩,Z3489⟩,⟨⟨Z926,(R (R Z5088 u14 14) u78 78),Z926,Z926⟩,⟨(R (R Z1867 u68 68) u104 104),(R (R Z6420 u40 40) u104 104),(R (R Z1867 u68 68) u104 104),(R (R Z1867 u68 68) u104 104)⟩,⟨Z2746,(R (R (R Z7661 u40 40) u88 88) u104 104),Z2746,Z2746⟩,Z3739⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R (R Z4124 u14 14) u78 78) u79 79),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1254,(R Z5242 u79 79),Z1254,Z1254⟩,⟨Z2239,(R Z6759 u68 68),Z2239,Z2239⟩,⟨Z2965,(R Z7851 u64 64),Z2965,Z2965⟩⟩,⟨⟨Z365,Z4422,Z365,Z365⟩,⟨(R u84 Z1441 84),Z5646,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u109 Z2363 109),(R (R Z7012 u40 40) u104 104),(R u109 Z2363 109),(R u109 Z2363 109)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u16 Z577 16),(R (R Z4919 u14 14) u78 78),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6132,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2554 113),(R (R Z7375 u40 40) u104 104),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3540⟩,⟨⟨(R u84 Z1030 84),(R (R Z5109 u14 14) u78 78),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1956,Z6498,Z1956,Z1956⟩,⟨Z2782,(R (R Z7707 u40 40) u104 104),Z2782,Z2782⟩,Z3801⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3864,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1114,(R (R Z5137 u14 14) u78 78),Z1114,Z1114⟩,⟨(R (R u103 Z2026 103) u104 104),Z6578,(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨Z2822,Z7749,Z2822,Z2822⟩⟩,⟨⟨(R u65 Z226 65),(R (R (R Z4164 u14 14) u78 78) u106 106),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1335,(R Z5302 u79 79),Z1335,Z1335⟩,⟨(R u60 Z2262 60),(R (R Z6826 u68 68) u88 88),(R u60 Z2262 60),(R u60 Z2262 60)⟩,(R Z3046 u124 124)⟩,⟨⟨Z483,(R (R Z4754 u14 14) u78 78),Z483,Z483⟩,⟨(R u93 Z1490 93),(R Z5845 u106 106),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R Z2483 u80 80) u104 104),Z7185,(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,Z3318⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4992,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R Z1788 u39 39),Z6254,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2612 113),(R Z7575 u88 88),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3886,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1149,(R (R (R Z5174 u14 14) u78 78) u106 106),Z1149,Z1149⟩,⟨Z2160,(R (R Z6616 u40 40) u104 104),Z2160,Z2160⟩,⟨(R (R Z2864 u40 40) u64 64),Z7788,(R (R Z2864 u40 40) u64 64),(R (R Z2864 u40 40) u64 64)⟩⟩,⟨⟨(R Z294 u78 78),(R Z4200 u79 79),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1369,Z5476,Z1369,Z1369⟩,⟨(R u45 Z2306 45),(R Z6852 u68 68),(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R (R u60 Z3077 60) u64 64)⟩,⟨⟨Z531,Z4804,Z531,Z531⟩,⟨(R u96 (R u93 Z1530 93) 96),(R Z6010 u68 68),(R u96 (R u93 Z1530 93) 96),(R u96 (R u93 Z1530 93) 96)⟩,⟨(R u113 Z2509 113),(R (R Z7267 u40 40) u104 104),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3385⟩,⟨⟨Z883,(R (R (R Z5058 u14 14) u78 78) u79 79),Z883,Z883⟩,⟨Z1832,(R (R Z6372 u40 40) u104 104),Z1832,Z1832⟩,⟨Z2681,(R Z7638 u88 88),Z2681,Z2681⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4052 u14 14) u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1196 u88 88),(R (R Z5215 u79 79) u106 106),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2222,Z6694,Z2222,Z2222⟩,⟨(R u113 Z2927 113),(R (R Z7812 u40 40) u104 104),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u103 Z336 103),Z4356,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1408,Z5588,Z1408,Z1408⟩,⟨(R u109 Z2325 109),(R (R Z6951 u40 40) u104 104),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3195⟩,⟨⟨(R Z564 u79 79),Z4899,(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u93 Z1594 93),Z6074,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2526 49),(R Z7340 u88 88),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3496⟩,⟨⟨Z954,(R (R Z5093 u14 14) u78 78),Z954,Z954⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6434,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2754,(R (R (R Z7665 u40 40) u88 88) u104 104),Z2754,Z2754⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4134 u14 14) u78 78),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u93 Z1281 93),(R (R Z5251 u79 79) u106 106),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2243,(R (R (R Z6771 u40 40) u68 68) u104 104),Z2243,Z2243⟩,(R (R Z2996 u106 106) u124 124)⟩,⟨⟨(R (R (R Z402 u68 68) u88 88) u104 104),Z4462,(R (R (R Z402 u68 68) u88 88) u104 104),(R (R (R Z402 u68 68) u88 88) u104 104)⟩,⟨(R u96 (R u84 Z1450 84) 96),Z5670,(R u96 (R u84 Z1450 84) 96),(R u96 (R u84 Z1450 84) 96)⟩,⟨(R u45 Z2386 45),(R Z7030 u64 64),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3243⟩,⟨⟨(R u16 Z582 16),(R Z4925 u79 79),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6142,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2558 113),(R (R (R Z7504 u40 40) u88 88) u104 104),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3550⟩,⟨⟨(R (R u84 (R Z1040 u68 68) 84) u88 88),(R (R Z5115 u14 14) u78 78),(R (R u84 (R Z1040 u68 68) 84) u88 88),(R (R u84 (R Z1040 u68 68) 84) u88 88)⟩,⟨Z1969,(R Z6530 u64 64),Z1969,Z1969⟩,⟨Z2786,Z7714,Z2786,Z2786⟩,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3874,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1128,(R (R Z5152 u14 14) u78 78),Z1128,Z1128⟩,⟨(R u45 Z2089 45),Z6592,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R u103 Z2829 103),(R Z7768 u64 64),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z247,(R (R Z4172 u14 14) u78 78),Z247,Z247⟩,⟨Z1349,Z5422,Z1349,Z1349⟩,⟨Z2286,(R Z6830 u68 68),Z2286,Z2286⟩,(R Z3050 u124 124)⟩,⟨⟨(R Z506 u78 78),(R (R Z4759 u14 14) u78 78),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u93 Z1494 93),Z5871,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R (R Z2487 u80 80) u104 104),(R (R Z7219 u40 40) u104 104),(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,Z3333⟩,⟨⟨(R u16 Z782 16),(R Z5014 u106 106),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨(R u103 Z1797 103),Z6270,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2616 113),(R (R Z7589 u40 40) u104 104),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z3980 u14 14) u78 78),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1158,(R (R Z5179 u14 14) u78 78),Z1158,Z1158⟩,⟨Z2198,(R (R Z6624 u40 40) u104 104),Z2198,Z2198⟩,⟨Z2868,(R (R Z7799 u40 40) u104 104),Z2868,Z2868⟩⟩,⟨⟨(R Z298 u78 78),(R (R Z4227 u79 79) u106 106),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1381,Z5502,Z1381,Z1381⟩,⟨(R u109 Z2313 109),(R (R (R Z6858 u40 40) u68 68) u104 104),(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R u45 (R u29 Z3124 29) 45)⟩,⟨⟨Z541,Z4817,Z541,Z541⟩,⟨Z1553,(R (R Z6026 u64 64) u68 68),Z1553,Z1553⟩,⟨(R u113 Z2513 113),(R (R (R Z7271 u40 40) u64 64) u104 104),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3427⟩,⟨⟨(R Z906 u20 20),(R (R (R Z5063 u14 14) u78 78) u79 79),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R Z1839 u40 40),Z6392,(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R u113 Z2713 113),(R Z7643 u88 88),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3716⟩⟩,⟨⟨⟨Z88,Z4081,Z88,Z88⟩,⟨Z1204,(R Z5223 u79 79),Z1204,Z1204⟩,⟨Z2229,(R (R (R Z6723 u40 40) u68 68) u104 104),Z2229,Z2229⟩,⟨Z2942,(R (R (R Z7817 u40 40) u64 64) u104 104),Z2942,Z2942⟩⟩,⟨⟨Z353,Z4370,Z353,Z353⟩,⟨Z1412,Z5615,Z1412,Z1412⟩,⟨(R u45 Z2330 45),(R Z6977 u88 88),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3205⟩,⟨⟨Z568,(R (R Z4908 u14 14) u78 78),Z568,Z568⟩,⟨(R u96 (R Z1654 u88 88) 96),Z6090,(R u96 (R Z1654 u88 88) 96),(R u96 (R Z1654 u88 88) 96)⟩,⟨(R u49 Z2530 49),Z7351,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3503⟩,⟨⟨(R u84 Z967 84),(R (R Z5098 u14 14) u78 78),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z6454 u88 88),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2772,(R Z7671 u88 88),Z2772,Z2772⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4139 u14 14) u78 78),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1304,(R Z5257 u79 79),Z1304,Z1304⟩,⟨(R u60 Z2248 60),(R Z6777 u68 68),(R u60 Z2248 60),(R u60 Z2248 60)⟩,(R u60 Z3000 60)⟩,⟨⟨Z406,Z4588,Z406,Z406⟩,⟨(R u29 Z1468 29),Z5694,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2409 109),(R Z7115 u88 88),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3263⟩,⟨⟨Z594,(R Z4933 u79 79),Z594,Z594⟩,⟨Z1736,Z6158,Z1736,Z1736⟩,⟨(R u49 Z2578 49),(R (R Z7523 u40 40) u104 104),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3572⟩,⟨⟨(R u29 Z1057 29),(R (R Z5121 u14 14) u78 78),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R Z1973 u104 104),(R (R Z6540 u40 40) u104 104),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2794,Z7734,Z2794,Z2794⟩,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3878,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1141,(R (R (R Z5158 u14 14) u78 78) u106 106),Z1141,Z1141⟩,⟨(R Z2133 u106 106),(R Z6599 u64 64),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2835,(R (R Z7772 u40 40) u104 104),Z2835,Z2835⟩⟩,⟨⟨(R Z273 u14 14),(R (R Z4182 u14 14) u78 78),(R Z273 u14 14),(R Z273 u14 14)⟩,⟨Z1355,Z5434,Z1355,Z1355⟩,⟨(R Z2293 u124 124),(R (R (R Z6840 u40 40) u68 68) u104 104),(R Z2293 u124 124),(R Z2293 u124 124)⟩,(R u60 Z3061 60)⟩,⟨⟨(R (R Z510 u78 78) u106 106),(R (R Z4764 u14 14) u78 78),(R (R Z510 u78 78) u106 106),(R (R Z510 u78 78) u106 106)⟩,⟨(R u93 Z1498 93),(R Z5974 u68 68),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2494 49),Z7241,(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3352⟩,⟨⟨(R (R u16 (R Z798 u14 14) 16) u32 32),Z5020,(R (R u16 (R Z798 u14 14) 16) u32 32),(R (R u16 (R Z798 u14 14) 16) u32 32)⟩,⟨Z1815,Z6350,Z1815,Z1815⟩,⟨(R u60 Z2639 60),(R (R Z7608 u40 40) u104 104),(R u60 Z2639 60),(R u60 Z2639 60)⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4016,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1170,(R (R Z5185 u14 14) u78 78),Z1170,Z1170⟩,⟨Z2211,(R Z6651 u64 64),Z2211,Z2211⟩,⟨(R (R Z2889 u88 88) u104 104),(R (R Z7803 u40 40) u104 104),(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨Z314,Z4314,Z314,Z314⟩,⟨Z1385,Z5528,Z1385,Z1385⟩,⟨(R u109 Z2317 109),(R (R (R (R Z6862 u40 40) u64 64) u68 68) u104 104),(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z548,Z4848,Z548,Z548⟩,⟨(R u29 Z1567 29),Z6046,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2517 113),(R Z7291 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3465⟩,⟨⟨(R u84 Z922 84),(R (R (R Z5068 u14 14) u78 78) u79 79),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1847,Z6410,Z1847,Z1847⟩,⟨Z2731,(R Z7653 u88 88),Z2731,Z2731⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4114,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z1222 u20 20) u32 32),(R Z5235 u79 79),(R (R Z1222 u20 20) u32 32),(R (R Z1222 u20 20) u32 32)⟩,⟨Z2235,(R Z6748 u68 68),Z2235,Z2235⟩,⟨(R u60 Z2958 60),(R Z7836 u64 64),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R u16 Z358 16),Z4384,(R u16 Z358 16),(R u16 Z358 16)⟩,⟨(R u60 Z1423 60),(R Z5633 u106 106),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u45 Z2335 45),Z6987,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3209⟩,⟨⟨(R u16 Z572 16),(R (R (R Z4914 u14 14) u78 78) u106 106),(R u16 Z572 16),(R u16 Z572 16)⟩,⟨(R u96 (R (R Z1658 u80 80) u88 88) 96),Z6106,(R u96 (R (R Z1658 u80 80) u88 88) 96),(R u96 (R (R Z1658 u80 80) u88 88) 96)⟩,⟨(R u113 Z2550 113),(R (R Z7371 u40 40) u104 104),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3528⟩,⟨⟨Z988,(R (R Z5103 u14 14) u78 78),Z988,Z988⟩,⟨(R Z1946 u40 40),(R Z6470 u88 88),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨Z2778,Z7688,Z2778,Z2778⟩,Z3793⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4150 u14 14) u78 78),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1316,(R Z5283 u79 79),Z1316,Z1316⟩,⟨(R u60 Z2252 60),(R (R (R Z6810 u40 40) u68 68) u104 104),(R u60 Z2252 60),(R u60 Z2252 60)⟩,(R u60 Z3006 60)⟩,⟨⟨(R u65 Z434 65),(R Z4666 u106 106),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1477 29),(R Z5769 u106 106),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2420 109),(R (R Z7137 u40 40) u104 104),(R u109 Z2420 109),(R u109 Z2420 109)⟩,(R u96 Z3299 96)⟩,⟨⟨(R (R Z612 u68 68) u80 80),Z4957,(R (R Z612 u68 68) u80 80),(R (R Z612 u68 68) u80 80)⟩,⟨(R Z1759 u106 106),Z6182,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u49 Z2588 49),(R (R Z7541 u40 40) u104 104),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3579⟩,⟨⟨(R u93 Z1083 93),(R (R Z5126 u14 14) u78 78),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u103 Z2015 103),Z6558,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R Z2808 u39 39),(R (R Z7741 u40 40) u104 104),(R Z2808 u39 39),(R Z2808 u39 39)⟩,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3860,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1107,(R (R Z5133 u14 14) u78 78),Z1107,Z1107⟩,⟨(R u103 Z2023 103),(R (R Z6570 u40 40) u104 104),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u103 Z2816 103),(R (R Z7746 u40 40) u104 104),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R Z167 u20 20),(R (R Z4156 u14 14) u78 78),(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z1329,(R (R Z5297 u79 79) u106 106),Z1329,Z1329⟩,⟨(R u60 Z2258 60),(R (R Z6822 u68 68) u88 88),(R u60 Z2258 60),(R u60 Z2258 60)⟩,Z3041⟩,⟨⟨Z459,Z4749,Z459,Z459⟩,⟨(R u93 Z1487 93),Z5788,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2467,(R (R Z7180 u40 40) u104 104),Z2467,Z2467⟩,(R u96 Z3310 96)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4977,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1765,Z6206,Z1765,Z1765⟩,⟨(R u113 Z2603 113),Z7547,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3883,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1146,(R (R Z5164 u14 14) u78 78),Z1146,Z1146⟩,⟨Z2157,(R (R Z6610 u40 40) u104 104),Z2157,Z2157⟩,⟨Z2853,Z7777,Z2853,Z2853⟩⟩,⟨⟨Z286,(R (R Z4187 u14 14) u78 78),Z286,Z286⟩,⟨Z1360,Z5442,Z1360,Z1360⟩,⟨(R u45 Z2302 45),(R (R (R Z6848 u40 40) u68 68) u104 104),(R u45 Z2302 45),(R u45 Z2302 45)⟩,(R (R u60 Z3073 60) u64 64)⟩,⟨⟨Z519,(R (R Z4777 u79 79) u106 106),Z519,Z519⟩,⟨(R u29 Z1509 29),(R (R (R Z5998 u40 40) u68 68) u104 104),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2506 113),Z7250,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3373⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5037 u106 106),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1826,Z6368,Z1826,Z1826⟩,⟨(R u84 Z2670 84),(R Z7631 u64 64),(R u84 Z2670 84),(R u84 Z2670 84)⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4048,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1192,(R Z5208 u79 79),Z1192,Z1192⟩,⟨Z2218,Z6674,Z2218,Z2218⟩,⟨(R u49 Z2895 49),(R (R Z7809 u40 40) u104 104),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u103 Z330 103),Z4334,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1404,Z5550,Z1404,Z1404⟩,⟨(R u109 Z2322 109),(R (R Z6873 u64 64) u68 68),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R Z3181 u64 64)⟩,⟨⟨(R Z561 u79 79),Z4874,(R Z561 u79 79),(R Z561 u79 79)⟩,⟨(R u96 (R u93 Z1583 93) 96),Z6066,(R u96 (R u93 Z1583 93) 96),(R u96 (R u93 Z1583 93) 96)⟩,⟨(R u49 Z2523 49),Z7330,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3491⟩,⟨⟨Z934,(R (R Z5089 u14 14) u78 78),Z934,Z934⟩,⟨(R (R Z1869 u68 68) u104 104),Z6422,(R (R Z1869 u68 68) u104 104),(R (R Z1869 u68 68) u104 104)⟩,⟨Z2748,(R (R (R Z7662 u40 40) u88 88) u104 104),Z2748,Z2748⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4130 u14 14) u78 78),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u29 Z1255 29),(R Z5243 u79 79),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2240,(R Z6761 u68 68),Z2240,Z2240⟩,⟨(R (R Z2993 u106 106) u124 124),(R Z7852 u64 64),(R (R Z2993 u106 106) u124 124),(R (R Z2993 u106 106) u124 124)⟩⟩,⟨⟨(R u16 Z367 16),(R Z4442 u106 106),(R u16 Z367 16),(R u16 Z367 16)⟩,⟨(R u96 (R u84 Z1444 84) 96),Z5648,(R u96 (R u84 Z1444 84) 96),(R u96 (R u84 Z1444 84) 96)⟩,⟨(R (R Z2381 u78 78) u106 106),(R (R Z7013 u40 40) u104 104),(R (R Z2381 u78 78) u106 106),(R (R Z2381 u78 78) u106 106)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u16 Z578 16),(R (R Z4920 u14 14) u78 78),(R u16 Z578 16),(R u16 Z578 16)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6134,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2555 113),(R (R (R Z7376 u40 40) u64 64) u104 104),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3545⟩,⟨⟨(R (R u84 (R Z1036 u68 68) 84) u88 88),(R (R Z5110 u14 14) u78 78),(R (R u84 (R Z1036 u68 68) 84) u88 88),(R (R u84 (R Z1036 u68 68) 84) u88 88)⟩,⟨Z1957,(R (R Z6502 u40 40) u104 104),Z1957,Z1957⟩,⟨Z2783,(R (R Z7708 u40 40) u104 104),Z2783,Z2783⟩,Z3803⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3866,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1117,(R (R Z5148 u14 14) u78 78),Z1117,Z1117⟩,⟨(R (R u103 Z2027 103) u104 104),Z6582,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨(R u103 Z2823 103),Z7750,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4167 u14 14) u78 78),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1344,(R Z5306 u79 79),Z1344,Z1344⟩,⟨Z2273,(R (R Z6827 u68 68) u88 88),Z2273,Z2273⟩,(R Z3047 u124 124)⟩,⟨⟨(R Z484 u14 14),(R (R Z4755 u14 14) u78 78),(R Z484 u14 14),(R Z484 u14 14)⟩,⟨(R u93 Z1491 93),(R Z5848 u106 106),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R Z2484 u80 80),(R (R Z7207 u40 40) u104 104),(R Z2484 u80 80),(R Z2484 u80 80)⟩,Z3319⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4993,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1789,Z6258,Z1789,Z1789⟩,⟨(R u113 Z2613 113),(R Z7576 u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3976,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1154,(R (R (R Z5176 u14 14) u78 78) u106 106),Z1154,Z1154⟩,⟨Z2162,(R (R Z6618 u40 40) u104 104),Z2162,Z2162⟩,⟨(R (R Z2865 u40 40) u64 64),(R Z7796 u64 64),(R (R Z2865 u40 40) u64 64),(R (R Z2865 u40 40) u64 64)⟩⟩,⟨⟨(R Z295 u78 78),(R Z4202 u79 79),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1370,Z5479,Z1370,Z1370⟩,⟨(R u45 Z2307 45),(R (R Z6855 u64 64) u68 68),(R u45 Z2307 45),(R u45 Z2307 45)⟩,(R (R u60 Z3078 60) u64 64)⟩,⟨⟨Z534,Z4808,Z534,Z534⟩,⟨(R u93 Z1531 93),(R Z6014 u68 68),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2510 113),(R (R Z7268 u40 40) u104 104),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3413⟩,⟨⟨Z900,(R (R (R Z5059 u14 14) u78 78) u79 79),Z900,Z900⟩,⟨Z1833,Z6382,Z1833,Z1833⟩,⟨(R u49 Z2682 49),(R Z7639 u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4062,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1197 u88 88),(R Z5217 u79 79),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2223,(R Z6698 u64 64),Z2223,Z2223⟩,⟨(R u113 Z2928 113),(R (R Z7813 u40 40) u104 104),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u103 Z342 103),Z4362,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1409,Z5593,Z1409,Z1409⟩,⟨(R u109 Z2326 109),Z6952,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3196⟩,⟨⟨Z565,(R (R (R Z4904 u14 14) u78 78) u79 79),Z565,Z565⟩,⟨(R u96 Z1639 96),Z6078,(R u96 Z1639 96),(R u96 Z1639 96)⟩,⟨(R u49 Z2527 49),(R Z7341 u88 88),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3498⟩,⟨⟨(R Z957 u20 20),(R (R (R Z5095 u14 14) u78 78) u106 106),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u109 Z1905 109),Z6438,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2757,(R (R (R (R Z7666 u40 40) u64 64) u88 88) u104 104),Z2757,Z2757⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4135 u14 14) u78 78),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u93 Z1286 93),(R Z5253 u79 79),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2244,(R Z6772 u68 68),Z2244,Z2244⟩,(R Z2997 u106 106)⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),Z4494,(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨(R u96 Z1451 96),Z5671,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u45 Z2394 45),(R (R Z7087 u40 40) u104 104),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3258⟩,⟨⟨(R u16 Z583 16),(R Z4928 u79 79),(R u16 Z583 16),(R u16 Z583 16)⟩,⟨Z1712,Z6146,Z1712,Z1712⟩,⟨Z2575,(R Z7505 u88 88),Z2575,Z2575⟩,Z3563⟩,⟨⟨(R (R u84 (R Z1041 u68 68) 84) u88 88),(R (R Z5117 u14 14) u78 78),(R (R u84 (R Z1041 u68 68) 84) u88 88),(R (R u84 (R Z1041 u68 68) 84) u88 88)⟩,⟨Z1970,Z6534,Z1970,Z1970⟩,⟨Z2787,(R Z7717 u64 64),Z2787,Z2787⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3875,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1131,(R (R Z5153 u14 14) u78 78),Z1131,Z1131⟩,⟨(R u109 Z2121 109),Z6594,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u103 Z2830 103),(R (R Z7769 u40 40) u104 104),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z263,(R (R Z4174 u14 14) u78 78),Z263,Z263⟩,⟨Z1352,Z5426,Z1352,Z1352⟩,⟨(R (R Z2289 u106 106) u124 124),(R (R (R Z6831 u40 40) u68 68) u104 104),(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,(R u60 Z3054 60)⟩,⟨⟨(R (R Z507 u78 78) u106 106),(R (R (R Z4761 u14 14) u78 78) u106 106),(R (R Z507 u78 78) u106 106),(R (R Z507 u78 78) u106 106)⟩,⟨(R u93 Z1495 93),(R Z5954 u68 68),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2490 49),(R (R (R Z7230 u40 40) u88 88) u104 104),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3335⟩,⟨⟨(R u16 Z784 16),Z5015,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u103 Z1798 103),Z6278,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2617 113),(R (R Z7597 u40 40) u104 104),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3991,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1161,(R (R Z5181 u14 14) u78 78),Z1161,Z1161⟩,⟨Z2199,(R (R (R Z6626 u40 40) u64 64) u104 104),Z2199,Z2199⟩,⟨Z2871,(R (R Z7800 u40 40) u104 104),Z2871,Z2871⟩⟩,⟨⟨(R Z299 u78 78),(R Z4240 u79 79),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1382,Z5505,Z1382,Z1382⟩,⟨(R u109 Z2314 109),(R (R (R Z6859 u40 40) u68 68) u104 104),(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u45 (R u29 Z3125 29) 45)⟩,⟨⟨Z542,(R Z4831 u106 106),Z542,Z542⟩,⟨(R u29 Z1564 29),Z6030,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2514 113),Z7275,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3460⟩,⟨⟨(R Z907 u20 20),(R (R (R Z5064 u14 14) u78 78) u79 79),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R Z1840 u40 40),Z6394,(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨(R u113 Z2714 113),(R (R (R Z7644 u40 40) u88 88) u104 104),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3718⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4088,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1205,(R (R Z5228 u79 79) u106 106),Z1205,Z1205⟩,⟨Z2230,(R Z6726 u68 68),Z2230,Z2230⟩,⟨Z2946,(R Z7822 u64 64),Z2946,Z2946⟩⟩,⟨⟨Z354,Z4374,Z354,Z354⟩,⟨Z1413,Z5620,Z1413,Z1413⟩,⟨(R u45 Z2331 45),(R Z6980 u88 88),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3206⟩,⟨⟨Z569,(R (R Z4909 u14 14) u78 78),Z569,Z569⟩,⟨(R u96 (R Z1655 u80 80) 96),Z6092,(R u96 (R Z1655 u80 80) 96),(R u96 (R Z1655 u80 80) 96)⟩,⟨(R u49 Z2531 49),(R (R Z7354 u40 40) u104 104),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3505⟩,⟨⟨(R u84 Z968 84),(R (R Z5100 u14 14) u78 78),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1924,(R Z6458 u88 88),Z1924,Z1924⟩,⟨Z2774,(R Z7685 u88 88),Z2774,Z2774⟩,Z3767⟩⟩,⟨⟨⟨Z148,(R (R Z4142 u14 14) u78 78),Z148,Z148⟩,⟨Z1307,(R (R Z5278 u79 79) u106 106),Z1307,Z1307⟩,⟨Z2249,(R (R (R Z6798 u40 40) u68 68) u104 104),Z2249,Z2249⟩,(R u60 Z3003 60)⟩,⟨⟨(R u1 Z408 1),(R Z4596 u106 106),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1469 29),Z5700,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z7116 u88 88),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3293⟩,⟨⟨Z595,(R Z4935 u79 79),Z595,Z595⟩,⟨Z1737,Z6162,Z1737,Z1737⟩,⟨(R u49 Z2579 49),(R (R Z7531 u40 40) u104 104),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3574⟩,⟨⟨(R u93 Z1070 93),(R (R Z5122 u14 14) u78 78),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1974 u104 104),Z6550,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2796,Z7736,Z2796,Z2796⟩,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3879,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1142 u88 88),(R (R Z5159 u14 14) u78 78),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2150,(R (R Z6602 u40 40) u104 104),Z2150,Z2150⟩,⟨Z2840,(R (R Z7773 u40 40) u104 104),Z2840,Z2840⟩⟩,⟨⟨Z276,(R (R Z4183 u14 14) u78 78),Z276,Z276⟩,⟨Z1356,(R Z5436 u106 106),Z1356,Z1356⟩,⟨(R (R Z2294 u106 106) u124 124),(R Z6841 u68 68),(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,(R u60 Z3062 60)⟩,⟨⟨(R (R Z511 u78 78) u106 106),(R (R Z4766 u14 14) u78 78),(R (R Z511 u78 78) u106 106),(R (R Z511 u78 78) u106 106)⟩,⟨(R u93 Z1499 93),(R (R Z5982 u68 68) u88 88),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2495 49),Z7243,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3353⟩,⟨⟨(R (R u16 (R Z803 u14 14) 16) u32 32),(R Z5022 u106 106),(R (R u16 (R Z803 u14 14) 16) u32 32),(R (R u16 (R Z803 u14 14) 16) u32 32)⟩,⟨Z1818,Z6352,Z1818,Z1818⟩,⟨(R u60 Z2645 60),(R (R Z7610 u40 40) u104 104),(R u60 Z2645 60),(R u60 Z2645 60)⟩,Z3653⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4024 u106 106),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1172,(R (R Z5186 u14 14) u78 78),Z1172,Z1172⟩,⟨Z2212,Z6654,Z2212,Z2212⟩,⟨(R (R Z2890 u88 88) u104 104),(R (R Z7804 u40 40) u104 104),(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨Z317,Z4316,Z317,Z317⟩,⟨Z1394,Z5531,Z1394,Z1394⟩,⟨(R u109 Z2318 109),(R Z6863 u68 68),(R u109 Z2318 109),(R u109 Z2318 109)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z554,(R Z4861 u106 106),Z554,Z554⟩,⟨(R u29 Z1568 29),Z6050,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2518 113),(R (R Z7312 u40 40) u104 104),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3469⟩,⟨⟨(R u84 Z923 84),(R (R (R Z5069 u14 14) u78 78) u79 79),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1852,Z6412,Z1852,Z1852⟩,⟨Z2734,(R Z7654 u88 88),Z2734,Z2734⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4116,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1224 u20 20),(R Z5237 u79 79),(R Z1224 u20 20),(R Z1224 u20 20)⟩,⟨Z2236,(R Z6753 u68 68),Z2236,Z2236⟩,⟨(R u60 Z2959 60),(R Z7842 u64 64),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z359,Z4406,Z359,Z359⟩,⟨(R u60 Z1429 60),(R Z5636 u106 106),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u45 Z2337 45),(R Z7000 u64 64),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3211⟩,⟨⟨Z573,(R (R Z4915 u14 14) u78 78),Z573,Z573⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6114,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2551 113),(R (R Z7372 u40 40) u104 104),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3531⟩,⟨⟨(R u84 Z1017 84),(R (R Z5105 u14 14) u78 78),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R Z1947 u40 40),(R Z6474 u88 88),(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨Z2779,(R (R Z7689 u40 40) u104 104),Z2779,Z2779⟩,Z3794⟩⟩,⟨⟨⟨Z163,(R (R Z4151 u14 14) u78 78),Z163,Z163⟩,⟨Z1321,(R (R Z5292 u79 79) u106 106),Z1321,Z1321⟩,⟨Z2253,(R (R Z6818 u68 68) u88 88),Z2253,Z2253⟩,(R u60 Z3009 60)⟩,⟨⟨(R u65 Z441 65),(R Z4671 u106 106),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u29 Z1483 29),(R Z5772 u106 106),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R (R Z7145 u40 40) u104 104),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,(R u96 Z3300 96)⟩,⟨⟨(R (R Z613 u68 68) u80 80),(R Z4959 u106 106),(R (R Z613 u68 68) u80 80),(R (R Z613 u68 68) u80 80)⟩,⟨(R Z1760 u106 106),Z6190,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u49 Z2589 49),(R (R Z7542 u40 40) u104 104),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3586⟩,⟨⟨Z1091,(R (R Z5128 u14 14) u78 78),Z1091,Z1091⟩,⟨(R u103 Z2016 103),Z6560,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2809,(R (R Z7742 u40 40) u104 104),Z2809,Z2809⟩,Z3840⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27704 ok27704)
