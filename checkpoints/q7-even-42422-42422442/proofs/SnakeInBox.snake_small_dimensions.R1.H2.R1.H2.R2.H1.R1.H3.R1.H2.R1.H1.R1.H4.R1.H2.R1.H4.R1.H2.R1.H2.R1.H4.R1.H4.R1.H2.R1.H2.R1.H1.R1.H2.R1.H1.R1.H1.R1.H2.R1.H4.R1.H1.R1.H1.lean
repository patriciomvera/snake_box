import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1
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
private def s32369 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 864770297789153296) (lf 8560172037099036901396) (lf 57349)) (node (lf 24741897609229) (lf 918813493921644560) (lf 1153055658313941062) (lf 24741897609229)) (node (lf 8707854109071898083468) (lf 14362001448) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 132507057627309) (lf 891797947900542990) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 81000833945388945089052676) (lf 86869740642334) (lf 108862657576996) (lf 81000833945388945089052676)) (node (lf 9002857885867424645268) (lf 95667980976156) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 134704470319301) (lf 11677532206) (lf 134704470319301) (lf 134704470319301)) (node (lf 135805928259798) (lf 16846274670) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 12147925139) (lf 1008906383028650038) (lf 108863999754296) (lf 12147925139)) (node (lf 2056371) (lf 1080950779504033822) (lf 2056371) (lf 2056371)) (node (lf 2056415) (lf 100060793208886) (lf 2056415) (lf 2056415)) (node (lf 3440927) (lf 140754334679156) (lf 3440927) (lf 3440927))) (node (node (lf 999886538786652302) (lf 131952335093872) (lf 1153030368606601272) (lf 999886538786652302)) (node (lf 117111747289221) (lf 7896161313535881281566) (lf 117111747289221) (lf 117111747289221)) (node (lf 1925315) (lf 1080980466318344264) (lf 1925315) (lf 1925315)) (node (lf 3490127) (lf 9076536752677232869390) (lf 3490127) (lf 3490127)))) (node (node (node (lf 7158066364012550996100) (lf 878288799225069596) (lf 6125057705276382412822) (lf 7158066364012550996100)) (node (lf 61026049777679) (lf 9664315408) (lf 9076897076931306881104) (lf 61026049777679)) (node (lf 62128917192783) (lf 100067101294636) (lf 62128917192783) (lf 62128917192783)) (node (lf 131407344877742) (lf 140747891441684) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 7526974222789667537028) (lf 1335336) (lf 1153022670682914852) (lf 7526974222789667537028)) (node (lf 135802102669463) (lf 864776895194464284) (lf 135802102669463) (lf 135802102669463)) (node (lf 65426915254295) (lf 131953073193006) (lf 65426915254295) (lf 65426915254295)) (node (lf 1693418338862825528) (lf 1130512371275055172) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 1237015) (lf 105561438314560) (lf 17181474884) (lf 1237015)) (node (lf 12953559221) (lf 783713201815928862) (lf 12953559221) (lf 12953559221)) (node (lf 8389369933) (lf 117659958689846) (lf 8389369933) (lf 8389369933)) (node (lf 3522861) (lf 107761535320076) (lf 3522861) (lf 3522861))) (node (node (lf 1297089473536049168) (lf 711647908646338576) (lf 1153056756886061112) (lf 1297089473536049168)) (node (lf 44535120453701) (lf 864785690750451752) (lf 44535120453701) (lf 44535120453701)) (node (lf 16443613413) (lf 7896161338824648720460) (lf 16443613413) (lf 16443613413)) (node (lf 3277145) (lf 7969876223440722624526) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1543626759) (lf 10469269532) (lf 129752439291926) (lf 1543626759)) (node (lf 12282405043) (lf 7084261378811794538524) (lf 9076897090125446414440) (lf 12282405043)) (node (lf 132506252353741) (lf 1008900880974069804) (lf 132506252353741) (lf 132506252353741)) (node (lf 132507057856721) (lf 16845668388) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 96216999387271) (lf 94568939749420) (lf 9076843009546522525732) (lf 96216999387271)) (node (lf 3825655849) (lf 8855355975473992138780) (lf 3825655849) (lf 3825655849)) (node (lf 1777753) (lf 918833285130944564) (lf 1777753) (lf 1777753)) (node (lf 141303352131776) (lf 1044943975603830854) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 118209782145171) (lf 954875276826345539) (lf 127557845188696) (lf 118209782145171)) (node (lf 12953575583) (lf 7084369466302363254814) (lf 12953575583) (lf 12953575583)) (node (lf 15101321431) (lf 918839885421969472) (lf 15101321431) (lf 15101321431)) (node (lf 3440955) (lf 8560172032700990390284) (lf 3440955) (lf 3440955))) (node (node (lf 810742502000967812) (lf 954842291477217296) (lf 9076770969544670511172) (lf 810742502000967812)) (node (lf 5167996939) (lf 100060390408232) (lf 5167996939) (lf 5167996939)) (node (lf 16040911047) (lf 15033172046) (lf 16040911047) (lf 16040911047)) (node (lf 3178857) (lf 8707908115977032499214) (lf 3178857) (lf 3178857)))) (node (node (node (lf 1187975) (lf 918823944785068062) (lf 9076734915458884042774) (lf 1187975)) (node (lf 93091568025198314593222676) (lf 954848888546983964) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 16309182611) (lf 98967723868206) (lf 16309182611) (lf 16309182611)) (node (lf 8389566549) (lf 1107976778201088038) (lf 8389566549) (lf 8389566549))) (node (node (lf 14026940559) (lf 963869287243235380) (lf 7305793449980110340134) (lf 14026940559)) (node (lf 417835) (lf 117658213859356) (lf 417835) (lf 417835)) (node (lf 123159866687700) (lf 8265105214304626065460) (lf 123159866687700) (lf 123159866687700)) (node (lf 3195149) (lf 1130531064315183192) (lf 3195149) (lf 3195149))) (node (node (lf 1286299) (lf 963886881576763476) (lf 17181818990) (lf 1286299)) (node (lf 581699) (lf 963857187447832606) (lf 581699) (lf 581699)) (node (lf 1153045214564942032) (lf 117660629778496) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3227975) (lf 9076897039547911536652) (lf 3227975) (lf 3227975))) (node (node (lf 57727112241189) (lf 7822230214356251344912) (lf 9076734941847163109446) (lf 57727112241189)) (node (lf 100344827939107644646129676) (lf 8322089000) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16108036326) (lf 1080981566635507798) (lf 16108036326) (lf 16108036326)) (node (lf 3219847) (lf 8560036929110215540756) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1138821) (lf 918841536031588368) (lf 7969885233938512265236) (lf 1138821)) (node (lf 11068532865973856059428) (lf 1008885487811231760) (lf 8781623070961850581072) (lf 11068532865973856059428)) (node (lf 61028197523471) (lf 131949717749800) (lf 61028197523471) (lf 61028197523471)) (node (lf 1080994218401956012) (lf 1044920335231418382) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 95118293049483) (lf 13087522846) (lf 129753378816036) (lf 95118293049483)) (node (lf 65424767508519) (lf 7822230220953321111580) (lf 65424767508519) (lf 65424767508519)) (node (lf 134705007206597) (lf 963865983540903982) (lf 134705007206597) (lf 134705007206597)) (node (lf 135805122822326) (lf 16846340214) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 117110136283283) (lf 13087719478) (lf 129754720993336) (lf 117110136283283)) (node (lf 9224227824150015983770) (lf 6641602572536254922782) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1728667) (lf 12214403126) (lf 1728667) (lf 1728667)) (node (lf 3277089) (lf 7969633027961332547596) (lf 3277089) (lf 3277089))) (node (node (lf 2080612369) (lf 1597564) (lf 9002947957855609290808) (lf 2080612369)) (node (lf 1026937276495052932) (lf 116558836432926) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 8929278100447367282850) (lf 14362001480) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3375445) (lf 114358739402766) (lf 3375445) (lf 3375445)))) (node (node (node (lf 4630683653) (lf 878296495806578716) (lf 7305649325995941199894) (lf 4630683653)) (node (lf 131403384938639) (lf 116557896908816) (lf 8781695132953935151192) (lf 131403384938639)) (node (lf 62127843418185) (lf 7896071249239915102252) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129856913489) (lf 16845553686) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 7527046286980976582788) (lf 810742495423397932) (lf 9076680879959936892964) (lf 7527046286980976582788)) (node (lf 7010591510958326464662) (lf 7896071240443822080028) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 103367511432038939215151126) (lf 7896026217641687826484) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1024123) (lf 1130522266879852612) (lf 1024123) (lf 1024123))) (node (node (lf 10256632915856606773254) (lf 112163272884296) (lf 129755660517446) (lf 10256632915856606773254)) (node (lf 12685058205) (lf 783713204902936606) (lf 12685058205) (lf 12685058205)) (node (lf 15101305037) (lf 12214829110) (lf 15101305037) (lf 15101305037)) (node (lf 3277107) (lf 127552744914956) (lf 3277107) (lf 3277107))) (node (node (lf 1351843) (lf 6715326490739862650896) (lf 8707755023276515573828) (lf 1351843)) (node (lf 57729796874311) (lf 94566321848360) (lf 57729796874311) (lf 57729796874311)) (node (lf 16443547813) (lf 8265105227498765598796) (lf 16443547813) (lf 16443547813)) (node (lf 3473755) (lf 7969885230639977381902) (lf 3473755) (lf 3473755)))) (node (node (node (lf 4764917767) (lf 89620801191966) (lf 7305739397988488773654) (lf 4764917767)) (node (lf 16308953267) (lf 7822131141761518780444) (lf 1153055660998295662) (lf 16308953267)) (node (lf 131956429430988) (lf 8265096202707324796972) (lf 131956429430988) (lf 131956429430988)) (node (lf 1085498367919587536) (lf 11141341222) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 711647915559436422) (lf 13087637548) (lf 101166210285606) (lf 711647915559436422)) (node (lf 4362543145) (lf 963856087936253980) (lf 4362543145) (lf 4362543145)) (node (lf 53332287348809) (lf 1080962874132201524) (lf 53332287348809) (lf 53332287348809)) (node (lf 3195139) (lf 1107994370387132486) (lf 3195139) (lf 3195139))) (node (node (lf 12416376981) (lf 112158508154947) (lf 135254426697816) (lf 12416376981)) (node (lf 864796144030826654) (lf 8264961087021922041886) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 6510338137) (lf 1008911876090347584) (lf 6510338137) (lf 6510338137)) (node (lf 3408193) (lf 8707754992490189996044) (lf 3408193) (lf 3408193))) (node (node (lf 8412526040113556504708) (lf 774698305577123856) (lf 9003056050843736145988) (lf 8412526040113556504708)) (node (lf 1053954476615417994) (lf 12214255656) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 15503777959) (lf 8265105231896812109908) (lf 15503777959) (lf 15503777959)) (node (lf 3408241) (lf 9003083042754686468110) (lf 3408241) (lf 3408241)))) (node (node (node (lf 80396297311661228071944203) (lf 107212987547678) (lf 8707908120375079010326) (lf 80396297311661228071944203)) (node (lf 134702322573477) (lf 85770228793372) (lf 134702322573477) (lf 134702322573477)) (node (lf 64327135158341) (lf 8264961095818015064110) (lf 64327135158341) (lf 64327135158341)) (node (lf 134705544077493) (lf 16845930564) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 1543675923) (lf 98966986260532) (lf 8560181054193896308774) (lf 1543675923)) (node (lf 94905178124558540946620442) (lf 1080949680798302236) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 761883) (lf 1008905280899776564) (lf 761883) (lf 761883)) (node (lf 3211535) (lf 1130533264412213352) (lf 3211535) (lf 3211535))) (node (node (lf 1286173) (lf 116561319788628) (lf 7305793459875714990136) (lf 1286173)) (node (lf 1630403) (lf 918821190637289502) (lf 1630403) (lf 1630403)) (node (lf 827427) (lf 131954281152576) (lf 827427) (lf 827427)) (node (lf 3408201) (lf 81373390077966) (lf 3408201) (lf 3408201))) (node (node (lf 1333122668064743462) (lf 7084369458605781860368) (lf 8781623065464292442182) (lf 1333122668064743462)) (node (lf 130305886871693) (lf 112158508154920) (lf 130305886871693) (lf 130305886871693)) (node (lf 15906726059) (lf 131956428636256) (lf 15906726059) (lf 15906726059)) (node (lf 3441021) (lf 118757188632596) (lf 3441021) (lf 3441021))))) (node (node (node (node (lf 1138823) (lf 1008885487810928656) (lf 8560226080294565445652) (lf 1138823)) (node (lf 130304812884133) (lf 7822338300747308433424) (lf 8781695128555888640080) (lf 130304812884133)) (node (lf 1712209) (lf 8264925065921484406828) (lf 1712209) (lf 1712209)) (node (lf 62129856700463) (lf 1107970730014720014) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 112709673787525) (lf 100066497314856) (lf 17181212708) (lf 112709673787525)) (node (lf 93694038668630720082395158) (lf 98966515908636) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 8117540287063797563540) (lf 8265096203806836424750) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 7986815065) (lf 1130517868027969592) (lf 7986815065) (lf 7986815065))) (node (node (lf 12147925125) (lf 105564055650368) (lf 108864805060676) (lf 12147925125)) (node (lf 4362575901) (lf 7822194193255813709854) (lf 4362575901) (lf 4362575901)) (node (lf 1810525) (lf 963870381587415094) (lf 1810525) (lf 1810525)) (node (lf 3309863) (lf 82472767504396) (lf 3309863) (lf 3309863))) (node (node (lf 6509813777) (lf 6641530507245635469328) (lf 9076770962947600744504) (lf 6509813777)) (node (lf 47833655336967) (lf 117658348077086) (lf 47833655336967) (lf 47833655336967)) (node (lf 7047258149) (lf 16107044936) (lf 7047258149) (lf 7047258149)) (node (lf 3539285) (lf 130851414065166) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1351813) (lf 918841536836894748) (lf 9076536757075279380502) (lf 1351813)) (node (lf 1071961176664260750) (lf 123154966773776) (lf 1153051261475323992) (lf 1071961176664260750)) (node (lf 62127843418129) (lf 105564659515436) (lf 62127843418129) (lf 62127843418129)) (node (lf 1657386792527921232) (lf 936833944711200790) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 43433863553039) (lf 107213927022636) (lf 8781541981979301953572) (lf 43433863553039)) (node (lf 9076653869361651826838) (lf 918820090991411228) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804116164759) (lf 7527136372163099492404) (lf 135804116164759) (lf 135804116164759)) (node (lf 14020088513050675347516) (lf 1130537660042870852) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 10671546503) (lf 13086867528) (lf 17181491270) (lf 10671546503)) (node (lf 4362592311) (lf 7527082316872943042590) (lf 4362592311) (lf 4362592311)) (node (lf 14832738461) (lf 963875879145504832) (lf 14832738461) (lf 14832738461)) (node (lf 3506485) (lf 17181016076) (lf 3506485) (lf 3506485))) (node (node (lf 1351717) (lf 7822131135164449013776) (lf 7969930296323065118788) (lf 1351717)) (node (lf 57730333745221) (lf 1080959575597105192) (lf 57730333745221) (lf 57730333745221)) (node (lf 7449927751) (lf 131955086458956) (lf 7449927751) (lf 7449927751)) (node (lf 3408225) (lf 9076689875064563744782) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1368199) (lf 878296495940796446) (lf 8560172038198548529174) (lf 1368199)) (node (lf 29140480991253) (lf 711654511353249820) (lf 29140480991253) (lf 29140480991253)) (node (lf 131956429430928) (lf 8855401020266358947884) (lf 131956429430928) (lf 131956429430928)) (node (lf 16443662547) (lf 891803996086911014) (lf 16443662547) (lf 16443662547))) (node (node (lf 783713206178758790) (lf 13087653934) (lf 127554489745446) (lf 783713206178758790)) (node (lf 12953526453) (lf 7896161312436369653788) (lf 12953526453) (lf 12953526453)) (node (lf 6510288981) (lf 8265060178308352278580) (lf 6510288981) (lf 6510288981)) (node (lf 3416479) (lf 1130533262801600592) (lf 3416479) (lf 3416479))) (node (node (lf 1515669) (lf 117653516173379) (lf 134155988795496) (lf 1515669)) (node (lf 141300197728441) (lf 864777995108745246) (lf 141300197728441) (lf 141300197728441)) (node (lf 141302345490649) (lf 7896161332227578953792) (lf 141302345490649) (lf 141302345490649)) (node (lf 3522881) (lf 9002947933666353479692) (lf 3522881) (lf 3522881))) (node (node (lf 88859811084653856798556166) (lf 774698309066784784) (lf 9076897070334237114436) (lf 88859811084653856798556166)) (node (lf 59928820162629) (lf 963875879145439272) (lf 59928820162629) (lf 59928820162629)) (node (lf 7584161833) (lf 8855446078252865290324) (lf 7584161833) (lf 7584161833)) (node (lf 3252619) (lf 6789140490831622602772) (lf 3252619) (lf 3252619)))) (node (node (node (lf 11476787339) (lf 963857187447791646) (lf 1153055655092715542) (lf 11476787339)) (node (lf 134702591025317) (lf 7527046286976412385308) (lf 134702591025317) (lf 134702591025317)) (node (lf 64327135043605) (lf 7822284274044454305838) (lf 64327135043605) (lf 64327135043605)) (node (lf 1103514964915290292) (lf 16846028880) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 14161191059) (lf 12080144436) (lf 8560262118987189125158) (lf 14161191059)) (node (lf 1548443) (lf 810734797835272222) (lf 1548443) (lf 1548443)) (node (lf 104576584825608356753915930) (lf 12080611380) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3277077) (lf 1130534364192292972) (lf 3277077) (lf 3277077))) (node (node (lf 990878240020267148) (lf 14362632278) (lf 9002893914660080746552) (lf 990878240020267148)) (node (lf 46734412161093) (lf 8855355976573503766558) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990885) (lf 1080976068271767624) (lf 1990885) (lf 1990885)) (node (lf 3391821) (lf 90169483231246) (lf 3391821) (lf 3391821))) (node (node (lf 11745468587) (lf 100065222246416) (lf 8707908146763358076998) (lf 11745468587)) (node (lf 130306960629957) (lf 131948912164904) (lf 130306960629957) (lf 130306960629957)) (node (lf 68727060930637) (lf 16845471756) (lf 68727060930637) (lf 68727060930637)) (node (lf 3383707) (lf 7305739396888977145876) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1204363) (lf 107212048400400) (lf 9076770943156391444500) (lf 1204363)) (node (lf 1062944631225090188) (lf 112159850332176) (lf 9003074071839315427408) (lf 1062944631225090188)) (node (lf 44535523155985) (lf 810742499248603180) (lf 44535523155985) (lf 44535523155985)) (node (lf 131957436268774) (lf 16845537300) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 95118293049477) (lf 117658683621416) (lf 8560118002699601379364) (lf 95118293049477)) (node (lf 93696104730989123407757334) (lf 7822239228152575868956) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9003002018649834291348) (lf 117659421818926) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 7852597305) (lf 1130537659237564472) (lf 7852597305) (lf 7852597305))) (node (node (lf 117108525670533) (lf 963877535526600768) (lf 129755526299716) (lf 117108525670533)) (node (lf 8389107765) (lf 774706005648179230) (lf 8389107765) (lf 8389107765)) (node (lf 6510321693) (lf 8265096208204882935862) (lf 6510321693) (lf 6510321693)) (node (lf 3522857) (lf 7969732107153134878732) (lf 3522857) (lf 3522857))) (node (node (lf 6510092317) (lf 702640711941718032) (lf 9076843020541638803512) (lf 6510092317)) (node (lf 117661100425350) (lf 1080950780309930014) (lf 117661100425350) (lf 117661100425350)) (node (lf 15906709733) (lf 1008918473160114252) (lf 15906709733) (lf 15906709733)) (node (lf 3473751) (lf 7305739393590442262542) (lf 3473751) (lf 3473751)))) (node (node (node (lf 13221601413) (lf 1008913529384468508) (lf 101165136543766) (lf 13221601413)) (node (lf 3691421747) (lf 711654505716105244) (lf 8781713156148537688168) (lf 3691421747)) (node (lf 62128917192721) (lf 7822338316140471222316) (lf 62128917192721) (lf 62128917192721)) (node (lf 141303419363561) (lf 1071941933532561430) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 81605370723237347941498886) (lf 954857684640227372) (lf 8560262117887677497380) (lf 81605370723237347941498886)) (node (lf 31339772813353) (lf 85770229055516) (lf 31339772813353) (lf 31339772813353)) (node (lf 9076798002144061571222) (lf 8265006135112823734324) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 141303419248833) (lf 936857584546742342) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 14429642887) (lf 13087244360) (lf 130855843250256) (lf 14429642887)) (node (lf 4228309023) (lf 8264952079822667284510) (lf 4228309023) (lf 4228309023)) (node (lf 6510338079) (lf 7822338327135587500096) (lf 6510338079) (lf 6510338079)) (node (lf 3506487) (lf 9076626823570268815372) (lf 3506487) (lf 3506487))) (node (node (lf 55528894341157) (lf 819734300642836496) (lf 9076734940747651481668) (lf 55528894341157)) (node (lf 12101532535098593321030) (lf 954862082686615592) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 16577798375) (lf 1080981565829988430) (lf 16577798375) (lf 16577798375)) (node (lf 3539297) (lf 8560262105793049591822) (lf 3539297) (lf 3539297)))) (node (node (node (lf 13355835527) (lf 864777994370547742) (lf 8707754997987748134934) (lf 13355835527)) (node (lf 64324987297813) (lf 819740897712603164) (lf 64324987297813) (lf 64324987297813)) (node (lf 14430150867) (lf 123156845821996) (lf 14430150867) (lf 14430150867)) (node (lf 16309182643) (lf 1130522264866586662) (lf 16309182643) (lf 16309182643))) (node (node (lf 5435957263) (lf 918833285130903604) (lf 7305739406784581795878) (lf 5435957263)) (node (lf 499739) (lf 116558702215196) (lf 499739) (lf 499739)) (node (lf 123709622509781) (lf 1008905279020580916) (lf 123709622509781) (lf 123709622509781)) (node (lf 3547567) (lf 1130537660848177232) (lf 3547567) (lf 3547567))) (node (node (lf 118759605059732) (lf 8322138179) (lf 135255768875116) (lf 118759605059732)) (node (lf 140750441922748) (lf 8855301933377975222302) (lf 140750441922748) (lf 140750441922748)) (node (lf 141302345474257) (lf 116561118134336) (lf 141302345474257) (lf 141302345474257)) (node (lf 3227973) (lf 9003056020057410568204) (lf 3227973) (lf 3227973))) (node (node (lf 1035923583015338118) (lf 95667175669776) (lf 8560226107782356140102) (lf 1035923583015338118)) (node (lf 100344827939109294114947140) (lf 12885426216) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 131957033582820) (lf 131955623329876) (lf 131957033582820) (lf 131957033582820)) (node (lf 3449251) (lf 8560027921910960783380) (lf 3449251) (lf 3449251)))) (node (node (node (lf 24740957921293) (lf 1008913529518686238) (lf 8560036937906308562980) (lf 24740957921293)) (node (lf 9002857885867424759972) (lf 774704906136551452) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 102762974708232082422267924) (lf 105564793733166) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 7986798679) (lf 16846225512) (lf 7986798679) (lf 7986798679))) (node (node (lf 46732801122323) (lf 954863187500105782) (lf 9076870032243798425638) (lf 46732801122323)) (node (lf 1564827) (lf 86866653413406) (lf 1564827) (lf 1564827)) (node (lf 2056413) (lf 8265006136212335362102) (lf 2056413) (lf 2056413)) (node (lf 3490077) (lf 1108019657007087732) (lf 3490077) (lf 3490077))) (node (node (lf 1302559) (lf 123156242071648) (lf 7969885253729721565240) (lf 1302559)) (node (lf 97926681079912863791333380) (lf 963857187447881758) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990887) (lf 123151745400904) (lf 1990887) (lf 1990887)) (node (lf 3539277) (lf 7969732108252646506510) (lf 3539277) (lf 3539277))) (node (node (lf 15772016811) (lf 8265006115321614434320) (lf 1153049061244076102) (lf 15772016811)) (node (lf 8117504253868195217548) (lf 116556554731560) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 68726792233005) (lf 738675560569667598) (lf 68726792233005) (lf 68726792233005)) (node (lf 107212047712272) (lf 1153022669609173012) (lf 107212047712272) (lf 107212047712272)))))) (node (node (node (node (node (lf 155659) (lf 878307490117713936) (lf 9002893894868871446548) (lf 155659)) (node (lf 59926403964965) (lf 79170072281104) (lf 1153056757825585222) (lf 59926403964965)) (node (lf 61028331806791) (lf 1080987063388209192) (lf 61028331806791) (lf 61028331806791)) (node (lf 1080994218402152652) (lf 1130512367651176462) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 86321394720907) (lf 107212987924510) (lf 114360215797796) (lf 86321394720907)) (node (lf 1499191) (lf 7084360458003596869660) (lf 1499191) (lf 1499191)) (node (lf 117112149942421) (lf 7896125293534955274286) (lf 117112149942421) (lf 117112149942421)) (node (lf 135805928259766) (lf 16375832692) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 14295408787) (lf 100063880175670) (lf 114361557975096) (lf 14295408787)) (node (lf 1400987) (lf 86869740421150) (lf 1400987) (lf 1400987)) (node (lf 1826971) (lf 1008906378532159542) (lf 1826971) (lf 1826971)) (node (lf 3473695) (lf 6051171644292049518604) (lf 3473695) (lf 3473695))) (node (node (lf 999903581552459926) (lf 16107044931) (lf 7969930289725995352120) (lf 999903581552459926)) (node (lf 1026937276964839618) (lf 8265096195010743402526) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1925283) (lf 116556554731592) (lf 1925283) (lf 1925283)) (node (lf 3178833) (lf 1153012773601722382) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1409392645) (lf 89620666974236) (lf 90170020102166) (lf 1409392645)) (node (lf 11142112669538808283150) (lf 8265096187314162008080) (lf 1153055658985029712) (lf 11142112669538808283150)) (node (lf 53331750412305) (lf 864785691287486508) (lf 53331750412305) (lf 53331750412305)) (node (lf 1974385) (lf 140754333892628) (lf 1974385) (lf 1974385))) (node (node (lf 7527046280383705464964) (lf 783720904101576748) (lf 7305793448880598712356) (lf 7527046280383705464964)) (node (lf 135801968418983) (lf 7527136358968959959068) (lf 135801968418983) (lf 135801968418983)) (node (lf 65426780905495) (lf 11677958190) (lf 65426780905495) (lf 65426780905495)) (node (lf 1693418338862694456) (lf 936856485035114564) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 30238650327047) (lf 107215269625920) (lf 114362497499206) (lf 30238650327047)) (node (lf 12953559213) (lf 7822203200455068467230) (lf 12953559213) (lf 12953559213)) (node (lf 6241755165) (lf 1008906380411404342) (lf 6241755165) (lf 6241755165)) (node (lf 3359023) (lf 108861046964236) (lf 3359023) (lf 3359023))) (node (node (lf 303139) (lf 6346391609265000529936) (lf 7674737355146901635140) (lf 303139)) (node (lf 48933166964805) (lf 94562832187432) (lf 48933166964805) (lf 48933166964805)) (node (lf 15906676933) (lf 8855392030659290234956) (lf 15906676933) (lf 15906676933)) (node (lf 3359067) (lf 8560172033800502018062) (lf 3359067) (lf 3359067)))) (node (node (node (lf 2617368583) (lf 10940022812) (lf 130851950936086) (lf 2617368583)) (node (lf 12148170899) (lf 711654507863588892) (lf 1153055660595642472) (lf 12148170899)) (node (lf 123709085556881) (lf 1080958476085739564) (lf 123709085556881) (lf 123709085556881)) (node (lf 141303419347153) (lf 891802896575283236) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 96217938927759) (lf 94566322036780) (lf 1153049058962374692) (lf 96217938927759)) (node (lf 35737953542185) (lf 918820094212669468) (lf 35737953542185) (lf 35737953542185)) (node (lf 53332287348821) (lf 98961281581108) (lf 53332287348821) (lf 53332287348821)) (node (lf 141303352131776) (lf 1130531063107223622) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 100615985488007) (lf 954875284275494988) (lf 129756868477016) (lf 100615985488007)) (node (lf 12819292335) (lf 819741998834958366) (lf 12819292335) (lf 12819292335)) (node (lf 15101321375) (lf 112163071557696) (lf 15101321375) (lf 15101321375)) (node (lf 3473723) (lf 9076680866765797359628) (lf 3473723) (lf 3473723))) (node (node (lf 1026919682631049378) (lf 1008885487810969616) (lf 1153040265016705092) (lf 1026919682631049378)) (node (lf 15772262603) (lf 100060793061416) (lf 15772262603) (lf 15772262603)) (node (lf 16040911015) (lf 131949717749838) (lf 16040911015) (lf 16040911015)) (node (lf 3211625) (lf 9003056021156922195982) (lf 3211625) (lf 3211625)))) (node (node (node (lf 1187973) (lf 918821190502998046) (lf 8560262110191096102934) (lf 1187973)) (node (lf 101716973740197) (lf 963856087935942684) (lf 101716973740197) (lf 101716973740197)) (node (lf 8929188018558074372242) (lf 819750794525327406) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 8389566517) (lf 12349300792) (lf 8389566517) (lf 8389566517))) (node (node (lf 14026940557) (lf 1008905283517022260) (lf 7969876236634862157862) (lf 14026940557)) (node (lf 1007667) (lf 8855446047466539712540) (lf 1007667) (lf 1007667)) (node (lf 778333) (lf 8855401024664405458996) (lf 778333) (lf 778333)) (node (lf 3244301) (lf 1130533263338471512) (lf 3244301) (lf 3244301))) (node (node (lf 1302683) (lf 1008922871206674499) (lf 135256305746036) (lf 1302683)) (node (lf 614467) (lf 1008893184392626206) (lf 614467) (lf 614467)) (node (lf 1153045214564909264) (lf 1008911877969543232) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3260743) (lf 1153055654421626892) (lf 3260743) (lf 3260743))) (node (node (lf 57728185999399) (lf 8264952072126085890064) (lf 1153035867104346182) (lf 57728185999399)) (node (lf 100344827939109294114897932) (lf 589864) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16108036324) (lf 131955757547606) (lf 16108036324) (lf 16108036324)) (node (lf 3375485) (lf 101165002326036) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 1204357) (lf 79170072240144) (lf 8560181044298291658772) (lf 1204357)) (node (lf 11068532865973856059404) (lf 1080943082922901520) (lf 9002983999846767853648) (lf 11068532865973856059404)) (node (lf 100949364644900102929465414) (lf 16107044904) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1067481769849749676) (lf 1071941932995690510) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 112710479093899) (lf 94568939094056) (lf 130852890460196) (lf 112710479093899)) (node (lf 65424767508503) (lf 8264952078723155656732) (lf 65424767508503) (lf 65424767508503)) (node (lf 121510330671253) (lf 1008901980485697582) (lf 121510330671253) (lf 121510330671253)) (node (lf 7986913385) (lf 2097403) (lf 7986913385) (lf 7986913385))) (node (node (lf 10537312389) (lf 107215269199936) (lf 134152767569976) (lf 10537312389)) (node (lf 1548349) (lf 7084324430306089467934) (lf 1548349) (lf 1548349)) (node (lf 2056395) (lf 7822338321638029361206) (lf 2056395) (lf 2056395)) (node (lf 3195173) (lf 8559928838321111941132) (lf 3195173) (lf 3195173))) (node (node (lf 4362330141) (lf 5829873768000938803216) (lf 9076734934150581715000) (lf 4362330141)) (node (lf 8412670172895966150788) (lf 8265105202209998159902) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7315726437) (lf 1080987063388209224) (lf 7315726437) (lf 7315726437)) (node (lf 3391829) (lf 118756785979406) (lf 3391829) (lf 3391829)))) (node (node (node (lf 4630814725) (lf 878297595318222876) (lf 7969732112650693017622) (lf 4630814725)) (node (lf 855780147877691534) (lf 117657408552976) (lf 9003056061838852423768) (lf 855780147877691534)) (node (lf 44535388905489) (lf 8265006130714777223212) (lf 44535388905489) (lf 44535388905489)) (node (lf 62129722695761) (lf 1130511268676403222) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1171471) (lf 819749694678155308) (lf 7969885242734605287460) (lf 1171471)) (node (lf 9076653869361651925158) (lf 8855301932278463594524) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 103367511405016791359471638) (lf 8264961099116549947444) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2056435) (lf 1044942876092203076) (lf 2056435) (lf 2056435))) (node (node (lf 10671546515) (lf 5235081251) (lf 130855172161606) (lf 10671546515)) (node (lf 12684992669) (lf 95668115193886) (lf 12684992669) (lf 12684992669)) (node (lf 15101304989) (lf 918839882200711232) (lf 15101304989) (lf 15101304989)) (node (lf 3375413) (lf 130851279847436) (lf 3375413) (lf 3375413))) (node (node (lf 1368227) (lf 7084261372214724771856) (lf 9002902928456405270596) (lf 1368227)) (node (lf 57730333745223) (lf 11543085096) (lf 57730333745223) (lf 57730333745223)) (node (lf 15369543845) (lf 117661435084876) (lf 15369543845) (lf 15369543845)) (node (lf 3490139) (lf 8560181040999756775438) (lf 3490139) (lf 3490139)))) (node (node (node (lf 4765048839) (lf 107212987236382) (lf 7674674279463350894614) (lf 4765048839)) (node (lf 16308920467) (lf 7895918118056491204636) (lf 1153056760509939822) (lf 16308920467)) (node (lf 123159329734800) (lf 8855392013067104190508) (lf 123159329734800) (lf 123159329734800)) (node (lf 1153054011731804368) (lf 16845684774) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 783705509597364358) (lf 1008901980485607470) (lf 108862791794726) (lf 783705509597364358)) (node (lf 106115288719541) (lf 1008892084881047580) (lf 106115288719541) (lf 106115288719541)) (node (lf 6510288983) (lf 98964368588852) (lf 6510288983) (lf 6510288983)) (node (lf 3219847) (lf 1130522267685158992) (lf 3219847) (lf 3219847))) (node (node (lf 1515671) (lf 112163273277516) (lf 17181638744) (lf 1515671)) (node (lf 1581121) (lf 819742001921966110) (lf 1581121) (lf 1581121)) (node (lf 6510288977) (lf 1080969471202017344) (lf 6510288977) (lf 6510288977)) (node (lf 3440961) (lf 7969930265536739541004) (lf 3440961) (lf 3440961))) (node (node (lf 1368103) (lf 7527046280379342618640) (lf 9076843027138708570180) (lf 1368103)) (node (lf 1679437) (lf 918839882200645672) (lf 1679437) (lf 1679437)) (node (lf 9076870068535266164902) (lf 8855401042256591503444) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3457393) (lf 1153055654555844622) (lf 3457393) (lf 3457393)))) (node (node (node (lf 9597722763) (lf 954852741804097566) (lf 9003056025554968707094) (lf 9597722763)) (node (lf 103916265447589) (lf 10469310492) (lf 103916265447589) (lf 103916265447589)) (node (lf 46734814781461) (lf 100067235512366) (lf 46734814781461) (lf 46734814781461)) (node (lf 134706416615636) (lf 13288824902) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 3422740499) (lf 98964368547892) (lf 9076689888258703278118) (lf 3422740499)) (node (lf 1564861) (lf 131951865233436) (lf 1564861) (lf 1564861)) (node (lf 778323) (lf 123157382692916) (lf 778323) (lf 778323)) (node (lf 3244303) (lf 1130534363923857512) (lf 3244303) (lf 3244303))) (node (node (lf 1946329101) (lf 14228414548) (lf 7674728341350577111096) (lf 1946329101)) (node (lf 1663171) (lf 7822338308443889827870) (lf 1663171) (lf 1663171)) (node (lf 106994141370981130044981282) (lf 12885917760) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3424585) (lf 9002677718788222386190) (lf 3424585) (lf 3424585))) (node (node (lf 1333122668064743460) (lf 819734301850910736) (lf 9002983994349209714758) (lf 1333122668064743460)) (node (lf 130306155323589) (lf 13690830888) (lf 130306155323589) (lf 130306155323589)) (node (lf 9224444023324234301610) (lf 15033401440) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3473789) (lf 127553281785876) (lf 3473789) (lf 3473789))))) (node (node (node (node (lf 1204359) (lf 1008885487811190800) (lf 9002947938064399990804) (lf 1204359)) (node (lf 130303739076749) (lf 8265060158517142978576) (lf 9003056057440805912656) (lf 130303739076749)) (node (lf 44535523156041) (lf 7084360466799689891884) (lf 44535523156041) (lf 44535523156041)) (node (lf 61030076637231) (lf 140747018821646) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 95118293082253) (lf 13086818344) (lf 7231952429390097743908) (lf 95118293082253)) (node (lf 93696104730989123407855654) (lf 819740898920677404) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9003002018649834406036) (lf 116559910174766) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 7986815033) (lf 1130522266074546232) (lf 7986815033) (lf 7986815033))) (node (node (lf 14295408773) (lf 107215269249088) (lf 114362363281476) (lf 14295408773)) (node (lf 8389140541) (lf 7895981169550786134046) (lf 8389140541) (lf 8389140541)) (node (lf 6510321749) (lf 1008906378532208694) (lf 6510321749) (lf 6510321749)) (node (lf 3375401) (lf 90169349013516) (lf 3375401) (lf 3375401))) (node (node (lf 6510092319) (lf 7084252365015470014480) (lf 1153040264211398712) (lf 6510092319)) (node (lf 98531217785703672605851654) (lf 8855446048566051340318) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7315693637) (lf 1015880) (lf 7315693637) (lf 7315693637)) (node (lf 3359063) (lf 134149948997646) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1613957) (lf 107212853329948) (lf 91269531746326) (lf 1613957)) (node (lf 1071961176664227982) (lf 1080943083728535568) (lf 9076897081329353392216) (lf 1071961176664227982)) (node (lf 62128917192777) (lf 918828887084433452) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507192107241) (lf 972862741730230294) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 43433863667727) (lf 918828892922937388) (lf 9002902910864219226148) (lf 43433863667727)) (node (lf 9076653868811560468630) (lf 954848888547246108) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135804116066455) (lf 864790089736650804) (lf 135804116066455) (lf 135804116066455)) (node (lf 14020088513050675216444) (lf 1130538759554515012) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 12282224791) (lf 116561319460936) (lf 118761215164496) (lf 12282224791)) (node (lf 4362592303) (lf 810734799580200990) (lf 4362592303) (lf 4362592303)) (node (lf 1826911) (lf 1080969471201968192) (lf 1826911) (lf 1826911)) (node (lf 3522869) (lf 7305739392490930634764) (lf 3522869) (lf 3522869))) (node (node (lf 29140078370853) (lf 8264852992934283558928) (lf 8560226106682844512324) (lf 29140078370853)) (node (lf 57730333810761) (lf 11677319208) (lf 57730333810761) (lf 57730333810761)) (node (lf 7449927719) (lf 13691224140) (lf 7449927719) (lf 7449927719)) (node (lf 3473761) (lf 7969930266636251168782) (lf 3473761) (lf 3473761)))) (node (node (node (lf 1630343) (lf 810737553727979550) (lf 7674737329858134196246) (lf 1630343)) (node (lf 31339638464533) (lf 86871887822876) (lf 31339638464533) (lf 31339638464533)) (node (lf 1728595) (lf 963864886579478572) (lf 1728595) (lf 1728595)) (node (lf 16443662515) (lf 1130512369261789222) (lf 16443662515) (lf 16443662515))) (node (node (lf 1187857) (lf 864790095440904244) (lf 134151559610406) (lf 1187857)) (node (lf 105565532897460) (lf 8265096193911231774748) (lf 105565532897460) (lf 105565532897460)) (node (lf 5973385289) (lf 918833288352202804) (lf 5973385289) (lf 5973385289)) (node (lf 3449251) (lf 1071971070926241872) (lf 3449251) (lf 3449251))) (node (node (lf 1777813) (lf 123156241842254) (lf 135255500439656) (lf 1777813)) (node (lf 106115624304824) (lf 7822284265248361283614) (lf 106115624304824) (lf 106115624304824)) (node (lf 141302345490641) (lf 8265096213702441074752) (lf 141302345490641) (lf 141302345490641)) (node (lf 3547567) (lf 8560262104693537964044) (lf 3547567) (lf 3547567))) (node (node (lf 100617059360903) (lf 94567664025616) (lf 1153055658179723332) (lf 100617059360903)) (node (lf 44535388872717) (lf 1008911876090232872) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129453998121) (lf 1008922873085821012) (lf 62129453998121) (lf 62129453998121)) (node (lf 3375481) (lf 7231862348601457147924) (lf 3375481) (lf 3375481)))) (node (node (node (lf 13624270987) (lf 963877533244899358) (lf 91270471270436) (lf 13624270987)) (node (lf 134702859460773) (lf 7895981168451274506268) (lf 134702859460773) (lf 134702859460773)) (node (lf 102762974726248130400632900) (lf 8265006131814288850990) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 134705476960436) (lf 14496784472) (lf 134705476960436) (lf 134705476960436))) (node (node (lf 14161207443) (lf 13087703092) (lf 9076770953051996094502) (lf 14161207443)) (node (lf 2056381) (lf 819741997224230942) (lf 2056381) (lf 2056381)) (node (lf 1827037) (lf 864791188845625398) (lf 1827037) (lf 1827037)) (node (lf 3162391) (lf 1130537662727225452) (lf 3162391) (lf 3162391))) (node (node (lf 990895282651873428) (lf 14362001475) (lf 9076680890955053170744) (lf 990895282651873428)) (node (lf 55531042086981) (lf 918821193724297246) (lf 55531042086981) (lf 55531042086981)) (node (lf 1876163) (lf 112158508154952) (lf 1876163) (lf 1876163)) (node (lf 3440973) (lf 6789140487533087719438) (lf 3440973) (lf 3440973))) (node (node (lf 11611234443) (lf 7527136352371890192400) (lf 8781695123058330501190) (lf 11611234443)) (node (lf 130305886822541) (lf 639016) (lf 130305886822541) (lf 130305886822541)) (node (lf 68727060930605) (lf 1130512367516958732) (lf 68727060930605) (lf 68727060930605)) (node (lf 878287698908119056) (lf 7674674278363839266836) (lf 878287698908119056) (lf 878287698908119056))))) (node (node (node (node (lf 1335435) (lf 10939924496) (lf 9076843000750429503508) (lf 1335435)) (node (lf 1062952877763674252) (lf 954842291477528592) (lf 1153051260938453072) (lf 1062952877763674252)) (node (lf 53331750412361) (lf 98967589650476) (lf 53331750412361) (lf 53331750412361)) (node (lf 1080995317913796782) (lf 1130512368053829652) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 112710479093893) (lf 131952334995496) (lf 8707691955289546227748) (lf 112710479093893)) (node (lf 101717107957927) (lf 8264961085922410414108) (lf 101717107957927) (lf 101717107957927)) (node (lf 1761367) (lf 8855446057362144362542) (lf 1761367) (lf 1761367)) (node (lf 7852466233) (lf 1130538758749208632) (lf 7852466233) (lf 7852466233))) (node (node (lf 117110136348821) (lf 1008911876090257472) (lf 130855037943876) (lf 117110136348821)) (node (lf 4094009373) (lf 94568603549726) (lf 4094009373) (lf 4094009373)) (node (lf 6241820749) (lf 116560447045686) (lf 6241820749) (lf 6241820749)) (node (lf 3391789) (lf 8560027917512914272268) (lf 3391789) (lf 3391789))) (node (node (lf 6510092305) (lf 7822122127965194256400) (lf 1153049060304551992) (lf 6510092305)) (node (lf 126457193447558) (lf 131951999451166) (lf 126457193447558) (lf 126457193447558)) (node (lf 16443580645) (lf 1080976068271784012) (lf 16443580645) (lf 16443580645)) (node (lf 3490135) (lf 7969822180245194080270) (lf 3490135) (lf 3490135)))) (node (node (node (lf 11074183301) (lf 1080971123422527516) (lf 108861718052886) (lf 11074183301)) (node (lf 3557187603) (lf 6346391615862070296604) (lf 1153051262549065832) (lf 3557187603)) (node (lf 101553310987325458780586000) (lf 7896125292435443646508) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 132507192074449) (lf 1130537656955863062) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 87420906365067) (lf 963864889196724268) (lf 9002983975657512042532) (lf 87420906365067)) (node (lf 3825655861) (lf 10469572636) (lf 3825655861) (lf 3825655861)) (node (lf 9076770979996205891734) (lf 8855301945472603127860) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 17248944352) (lf 1130517868967493702) (lf 17248944352) (lf 17248944352))) (node (node (lf 14429905047) (lf 589891) (lf 134154378182736) (lf 14429905047)) (node (lf 4228243487) (lf 8855247890182446678046) (lf 4228243487) (lf 4228243487)) (node (lf 6376054863) (lf 7896125303430559924288) (lf 6376054863) (lf 6376054863)) (node (lf 3522871) (lf 1153022669072302092) (lf 3522871) (lf 3522871))) (node (node (lf 88255274414891845003001860) (lf 864770297587630096) (lf 8560262135479863541828) (lf 88255274414891845003001860)) (node (lf 1663051) (lf 1008905279020367912) (lf 1663051) (lf 1663051)) (node (lf 15638257863) (lf 14362001486) (lf 15638257863) (lf 15638257863)) (node (lf 3195235) (lf 8781623034677966864398) (lf 3195235) (lf 3195235)))) (node (node (node (lf 11208417415) (lf 878307491057238046) (lf 9002902903167637831702) (lf 11208417415)) (node (lf 93091568025198314593337380) (lf 864776894657396764) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14295916691) (lf 131952938975276) (lf 14295916691) (lf 14295916691)) (node (lf 9224480056519836713138) (lf 1044926383417786406) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5435957261) (lf 98961281540148) (lf 7969822193439333613606) (lf 5435957261)) (node (lf 1007677) (lf 8265105201110486532124) (lf 1007677) (lf 1007677)) (node (lf 14564384981) (lf 12080234548) (lf 14564384981) (lf 14564384981)) (node (lf 3383707) (lf 1130538760359821392) (lf 3383707) (lf 3383707))) (node (node (lf 237595) (lf 13087244366) (lf 17181802604) (lf 237595)) (node (lf 140750441922744) (lf 864777998195752990) (lf 140750441922744) (lf 140750441922744)) (node (lf 141302345441489) (lf 8265105220901695832128) (lf 141302345441489) (lf 141302345441489)) (node (lf 3260741) (lf 9076842996352382992396) (lf 3260741) (lf 3260741))) (node (node (lf 1035927981061849222) (lf 7084360451406527102992) (lf 8707800060372300988486) (lf 1035927981061849222)) (node (lf 100344237589254090412032012) (lf 5235081256) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 131957033582820) (lf 14228095060) (lf 131957033582820) (lf 131957033582820)) (node (lf 3506553) (lf 7231871355800711905300) (lf 3506553) (lf 3506553)))) (node (node (node (lf 42333143965709) (lf 1080953531370700830) (lf 9002758795676143108132) (lf 42333143965709)) (node (lf 9002857885867424759956) (lf 94568469331996) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 102762974726246480931749908) (lf 954858784151896110) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 7986667575) (lf 15838961772) (lf 7986667575) (lf 7986667575))) (node (node (lf 46732801187861) (lf 954863182198366262) (lf 1153055656166457382) (lf 46732801187861)) (node (lf 2056383) (lf 954849988058611742) (lf 2056383) (lf 2056383)) (node (lf 1810587) (lf 864791192335286326) (lf 1810587) (lf 1810587)) (node (lf 3522845) (lf 1130538762775740532) (lf 3522845) (lf 3522845))) (node (node (lf 2080563215) (lf 123153624596547) (lf 8560181064089500958776) (lf 2080563215)) (node (lf 97926681115941660810297348) (lf 1008893184392675358) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1892547) (lf 131948912164936) (lf 1892547) (lf 1892547)) (node (lf 3359055) (lf 8560027918612425900046) (lf 3359055) (lf 3359055))) (node (node (lf 15771984011) (lf 8855301925681393827856) (lf 9076870049835984470086) (lf 15771984011)) (node (lf 8707800064226900869260) (lf 14227767336) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 132507057873069) (lf 747682759824424974) (lf 132507057873069) (lf 132507057873069)) (node (lf 774698305241579536) (lf 7305793440084505690132) (lf 774698305241579536) (lf 774698305241579536)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 107212047974416) (lf 9076680871163843870740) (lf 77978150488493595035746308)) (node (lf 59926403915789) (lf 954842291477479440) (lf 8560262142076933308496) (lf 59926403915789)) (node (lf 44535523106831) (lf 123153624596520) (lf 44535523106831) (lf 44535523106831)) (node (lf 1080994218402152620) (lf 936833944174329870) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 95117487743115) (lf 10940039198) (lf 118758262374436) (lf 95117487743115)) (node (lf 31339772796951) (lf 810733699665920028) (lf 31339772796951) (lf 31339772796951)) (node (lf 134704738771141) (lf 8265060175009817395246) (lf 134704738771141) (lf 134704738771141)) (node (lf 135805928128694) (lf 16846323828) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 99516339626131) (lf 12215148598) (lf 118759604551736) (lf 99516339626131)) (node (lf 2056363) (lf 10603528222) (lf 2056363) (lf 2056363)) (node (lf 1728715) (lf 1080963973643829302) (lf 1728715) (lf 1728715)) (node (lf 3178785) (lf 78074720927756) (lf 3178785) (lf 3178785))) (node (node (lf 999903581552459918) (lf 1335420) (lf 8560226100085774745656) (lf 999903581552459918)) (node (lf 954875284410613892) (lf 8855392005370522796062) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1990851) (lf 14227767368) (lf 1990851) (lf 1990851)) (node (lf 3211601) (lf 101164599672846) (lf 3211601) (lf 3211601)))) (node (node (node (lf 2483134469) (lf 107212853018652) (lf 6789140491931134230550) (lf 2483134469)) (node (lf 11142328850567594852390) (lf 8855391997673941401616) (lf 1153056758496673872) (lf 11142328850567594852390)) (node (lf 62127843434513) (lf 864785691690139692) (lf 62127843434513) (lf 62127843434513)) (node (lf 62129856946281) (lf 747682760361295894) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 7527046286980976582794) (lf 878297596391964716) (lf 7969876235535350530084) (lf 7527046286980976582794)) (node (lf 135802505322663) (lf 864776895597117468) (lf 135802505322663) (lf 135802505322663)) (node (lf 103367511432038939215151174) (lf 7527091336166825705524) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1693418338057388088) (lf 1130517868833275972) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 47830836371463) (lf 12885450816) (lf 118760544075846) (lf 47830836371463)) (node (lf 12953559197) (lf 7895990176750040891422) (lf 12953559197) (lf 12953559197)) (node (lf 8389369885) (lf 123157516910646) (lf 8389369885) (lf 8389369885)) (node (lf 3457327) (lf 114358605185036) (lf 3457327) (lf 3457327))) (node (node (lf 319523) (lf 6420178585559972954128) (lf 7969885260326791331908) (lf 319523)) (node (lf 57729259987013) (lf 918828887084204072) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906676901) (lf 954875279510765644) (lf 15906676901) (lf 15906676901)) (node (lf 3391835) (lf 9002893891570336563214) (lf 3391835) (lf 3391835)))) (node (node (node (lf 4764852231) (lf 10469531676) (lf 134150485868566) (lf 4764852231)) (node (lf 16308936883) (lf 7526983236581629083676) (lf 1153056760107286632) (lf 16308936883)) (node (lf 132505178579089) (lf 11543363628) (lf 132505178579089) (lf 132505178579089)) (node (lf 141303419314385) (lf 1130512369127571492) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 96217938911371) (lf 11544059948) (lf 1153051257985663012) (lf 96217938911371)) (node (lf 4362543157) (lf 112160655638556) (lf 4362543157) (lf 4362543157)) (node (lf 48934106603593) (lf 954862082686779444) (lf 48934106603593) (lf 48934106603593)) (node (lf 141303352131776) (lf 1130533262130511942) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 118209782210711) (lf 1008918473160097859) (lf 130856380121176) (lf 118209782210711)) (node (lf 12819292319) (lf 7822239229252087496734) (lf 12819292319) (lf 12819292319)) (node (lf 14967038111) (lf 954868679756595264) (lf 14967038111) (lf 14967038111)) (node (lf 3506491) (lf 7969885229540465754124) (lf 3506491) (lf 3506491))) (node (node (lf 1026915284114751620) (lf 9664004112) (lf 8707908145663846449220) (lf 1026915284114751620)) (node (lf 13758980235) (lf 1008906378532012072) (lf 13758980235) (lf 13758980235)) (node (lf 16577781959) (lf 16107044942) (lf 16577781959) (lf 16577781959)) (node (lf 3285391) (lf 9076842997451894620174) (lf 3285391) (lf 3285391)))) (node (node (node (lf 9664774276) (lf 918841536971112478) (lf 9002983967960930648086) (lf 9664774276)) (node (lf 134702591025331) (lf 1008892084880736284) (lf 134702591025331) (lf 134702591025331)) (node (lf 1744981) (lf 819750794927980590) (lf 1744981) (lf 1744981)) (node (lf 7852433461) (lf 16845832248) (lf 7852433461) (lf 7852433461))) (node (node (lf 114358941237388) (lf 1008905279020490804) (lf 8560172046994641551398) (lf 114358941237388)) (node (lf 352283) (lf 1008892086760243228) (lf 352283) (lf 352283)) (node (lf 761939) (lf 963869284625989684) (lf 761939) (lf 761939)) (node (lf 3260685) (lf 1130537661385048152) (lf 3260685) (lf 3260685))) (node (node (lf 1269907) (lf 116559172304980) (lf 17181868148) (lf 1269907)) (node (lf 680003) (lf 1080950779504295966) (lf 680003) (lf 680003)) (node (lf 1153045214430691536) (lf 123158187999296) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 3293511) (lf 1153056753933271052) (lf 3293511) (lf 3293511))) (node (node (lf 57728185999397) (lf 810727106085814288) (lf 8560262136579375169606) (lf 57728185999397)) (node (lf 114912724082829) (lf 112155421147176) (lf 114912724082829) (lf 114912724082829)) (node (lf 16040960235) (lf 14362312790) (lf 16040960235) (lf 16040960235)) (node (lf 3391869) (lf 108861583835156) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 1335429) (lf 954842291477438480) (lf 9002902902068126203924) (lf 1335429)) (node (lf 90673421238057828838834188) (lf 79173159288848) (lf 9076770976141740277840) (lf 90673421238057828838834188)) (node (lf 100948774286038799349235726) (lf 1015848) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1080994217999302828) (lf 1071934784895041550) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 86321394720901) (lf 98966985670696) (lf 134151425392676) (lf 86321394720901)) (node (lf 65424633258007) (lf 8855247889082935050268) (lf 65424633258007) (lf 65424633258007)) (node (lf 134704470204565) (lf 11677581358) (lf 134704470204565) (lf 134704470204565)) (node (lf 7986913369) (lf 1130511270958104632) (lf 7986913369) (lf 7986913369))) (node (node (lf 12147990677) (lf 918839882200670272) (lf 135252279214136) (lf 12147990677)) (node (lf 4362575925) (lf 774706002158518302) (lf 4362575925) (lf 4362575925)) (node (lf 1663131) (lf 8265060179407863906358) (lf 1663131) (lf 1663131)) (node (lf 3162407) (lf 81373255860236) (lf 3162407) (lf 3162407))) (node (node (lf 6509813789) (lf 702640709391581200) (lf 8560262128882793775160) (lf 6509813789)) (node (lf 1630279) (lf 8855401012569777553438) (lf 1630279) (lf 1630279)) (node (lf 7852597349) (lf 15033172040) (lf 7852597349) (lf 7852597349)) (node (lf 3424597) (lf 127552879132686) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1155205) (lf 878301993364799516) (lf 8560027923010472411158) (lf 1155205)) (node (lf 1071961176664260774) (lf 8855446040869469945872) (lf 9076843038133824847960) (lf 1071961176664260774)) (node (lf 62128917192781) (lf 8855301941074556616748) (lf 62128917192781) (lf 62128917192781)) (node (lf 1657386792662171728) (lf 891797948437413910) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 25840603766799) (lf 864785690951942188) (lf 8560181053094384680996) (lf 25840603766799)) (node (lf 9076653869361651925142) (lf 864776898684125212) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135804250415303) (lf 100067638165556) (lf 135804250415303) (lf 135804250415303)) (node (lf 2056427) (lf 1130531062973005892) (lf 2056427) (lf 2056427))) (node (node (lf 12282159251) (lf 10939383880) (lf 134153707094086) (lf 12282159251)) (node (lf 864795044384964764) (lf 7084360459103108497438) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 14832804045) (lf 105558351347776) (lf 14832804045) (lf 14832804045)) (node (lf 3391797) (lf 134149814779916) (lf 3391797) (lf 3391797))) (node (node (lf 1400995) (lf 7526983229984559317008) (lf 9076689904751377694788) (lf 1400995)) (node (lf 48933703852101) (lf 864786790262095912) (lf 48933703852101) (lf 48933703852101)) (node (lf 7047274567) (lf 8855446073854818779212) (lf 7047274567) (lf 7047274567)) (node (lf 3318163) (lf 8707754993589701623822) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1171591) (lf 774708756708950046) (lf 8560117995003019984918) (lf 1171591)) (node (lf 8929043885775664726162) (lf 8264852999531353325596) (lf 1153056760912593012) (lf 8929043885775664726162)) (node (lf 131955422757008) (lf 116559775957036) (lf 131955422757008) (lf 131955422757008)) (node (lf 1153054011597586640) (lf 882796796832153638) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 783713206245908618) (lf 11678277678) (lf 114360350015526) (lf 783713206245908618)) (node (lf 12416639157) (lf 1080949679992717340) (lf 12416639157) (lf 12416639157)) (node (lf 5973401673) (lf 12080185396) (lf 5973401673) (lf 5973401673)) (node (lf 3260675) (lf 1044949473161969744) (lf 3260675) (lf 3260675))) (node (node (lf 1777815) (lf 13690830915) (lf 129757942218856) (lf 1777815)) (node (lf 1441187619047702584) (lf 100066161770526) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 12986944728738600517712) (lf 105561438404672) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3473729) (lf 8560226075896518934540) (lf 3473729) (lf 3473729))) (node (node (lf 30239724216359) (lf 8264916043329066860560) (lf 1153049061109858372) (lf 30239724216359)) (node (lf 44535388921925) (lf 105558351282216) (lf 44535388921925) (lf 44535388921925)) (node (lf 1908841) (lf 963886876812034132) (lf 1908841) (lf 1908841)) (node (lf 3482023) (lf 6051207677487115059220) (lf 3482023) (lf 3482023)))) (node (node (node (lf 11476770955) (lf 954849988058832926) (lf 9076843001849941131286) (lf 11476770955)) (node (lf 134702859493557) (lf 7084324429206577840156) (lf 134702859493557) (lf 134702859493557)) (node (lf 64327403610181) (lf 7527136368864564609070) (lf 64327403610181) (lf 64327403610181)) (node (lf 134706416615604) (lf 16845946950) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 10134659219) (lf 107214464319540) (lf 8560226090190170095654) (lf 10134659219)) (node (lf 1548467) (lf 10469998620) (lf 1548467) (lf 1548467)) (node (lf 778315) (lf 1080962874937835572) (lf 778315) (lf 778315)) (node (lf 3260687) (lf 1130537662458789992) (lf 3260687) (lf 3260687))) (node (node (lf 85837127663780156267462668) (lf 14227767363) (lf 7969876246530466807864) (lf 85837127663780156267462668)) (node (lf 1728707) (lf 7896125284738862252062) (lf 1728707) (lf 1728707)) (node (lf 1892581) (lf 112155421147208) (lf 1892581) (lf 1892581)) (node (lf 3490121) (lf 6051207674188580175886) (lf 3490121) (lf 3490121))) (node (node (lf 1400875) (lf 819734302253563920) (lf 9076770970644182138950) (lf 1400875)) (node (lf 114912724033677) (lf 117653516173352) (lf 114912724033677) (lf 114912724033677)) (node (lf 1941613) (lf 16107143280) (lf 1941613) (lf 1941613)) (node (lf 3506557) (lf 134150351650836) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 1335431) (lf 1080971122617221136) (lf 9076734914359372414996) (lf 1335431)) (node (lf 846771849111306380) (lf 8855355968876922372112) (lf 9076843033735778336848) (lf 846771849111306380)) (node (lf 53331750412365) (lf 810742495758942252) (lf 53331750412365) (lf 53331750412365)) (node (lf 61029808201775) (lf 1130494775867523092) (lf 61029808201775) (lf 61029808201775))) (node (node (lf 112710479126669) (lf 13086867496) (lf 7305739405685070168100) (lf 112710479126669)) (node (lf 93696104730989123407855638) (lf 7527091322972686172188) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9002984002601856041108) (lf 8265105211006091182126) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 7986683961) (lf 1130531062167699512) (lf 7986683961) (lf 7986683961))) (node (node (lf 14295670933) (lf 954868679756505152) (lf 118760409858116) (lf 14295670933)) (node (lf 4094074925) (lf 8264916051025648255006) (lf 4094074925) (lf 4094074925)) (node (lf 6510321741) (lf 12214452278) (lf 6510321741) (lf 6510321741)) (node (lf 3424553) (lf 7231862344203410636812) (lf 3424553) (lf 3424553))) (node (node (lf 4362313745) (lf 702640711539064848) (lf 8707908139066776682552) (lf 4362313745)) (node (lf 98531217821732469624815622) (lf 1008893186271871006) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7852564549) (lf 954875276826361932) (lf 7852564549) (lf 7852564549)) (node (lf 3408215) (lf 135249460641806) (lf 3408215) (lf 3408215)))) (node (node (node (lf 10000375941) (lf 954870333855924252) (lf 6789149499130388987926) (lf 10000375941)) (node (lf 8781505959233624260750) (lf 131951059927056) (lf 1153055659521900632) (lf 8781505959233624260750)) (node (lf 53331750363153) (lf 94566322077740) (lf 53331750363153) (lf 53331750363153)) (node (lf 141303419363565) (lf 1130522263792844822) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 81604190059559036492267526) (lf 918841537910636588) (lf 9076689887159191650340) (lf 81604190059559036492267526)) (node (lf 1515577) (lf 963856087936204828) (lf 1515577) (lf 1515577)) (node (lf 9076798002144061571270) (lf 7822284277342989189172) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 14020088513050138345532) (lf 140750642962500) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 14429708439) (lf 117660831105096) (lf 127557308317776) (lf 14429708439)) (node (lf 4362592287) (lf 7822230222052832739358) (lf 4362592287) (lf 4362592287)) (node (lf 6510338135) (lf 12885491776) (lf 6510338135) (lf 6510338135)) (node (lf 3359031) (lf 7969822179145682452492) (lf 3359031) (lf 3359031))) (node (node (lf 55528357437477) (lf 711647914283483152) (lf 8707800059272789360708) (lf 55528357437477)) (node (lf 99135754527527676485877828) (lf 864790088797028392) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 6912794663) (lf 1080980466318344270) (lf 6912794663) (lf 6912794663)) (node (lf 3490145) (lf 8560226076996030562318) (lf 3490145) (lf 3490145)))) (node (node (node (lf 10134610055) (lf 810734798842003486) (lf 7969885235038023893014) (lf 10134610055)) (node (lf 64325255864357) (lf 783712100156768284) (lf 64325255864357) (lf 64325255864357)) (node (lf 5839167571) (lf 117659287601196) (lf 5839167571) (lf 5839167571)) (node (lf 16577880275) (lf 936839992360697894) (lf 16577880275) (lf 16577880275))) (node (node (lf 1140973581) (lf 864790088998453300) (lf 135251071254566) (lf 1140973581)) (node (lf 516157) (lf 8855392004271011168284) (lf 516157) (lf 516157)) (node (lf 6510288969) (lf 112162266251316) (lf 6510288969) (lf 6510288969)) (node (lf 3482023) (lf 1098992666072973339) (lf 3482023) (lf 3482023))) (node (node (lf 14564139157) (lf 123151745400899) (lf 17181769832) (lf 14564139157)) (node (lf 1153027620231151800) (lf 7896071241543333707806) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 123709890961617) (lf 8855392024062220468288) (lf 123709890961617) (lf 123709890961617)) (node (lf 3178821) (lf 8707836057283482812428) (lf 3178821) (lf 3178821))) (node (node (lf 819750800901554310) (lf 7084333429808762830864) (lf 1153056757691367492) (lf 819750800901554310)) (node (lf 59928820162573) (lf 1080969471201902632) (lf 59928820162573) (lf 59928820162573)) (node (lf 7047028777) (lf 123159530176596) (lf 7047028777) (lf 7047028777)) (node (lf 3408249) (lf 7305649324896429572116) (lf 3408249) (lf 3408249)))) (node (node (node (lf 7453250302387237781643) (lf 1008895937332641822) (lf 7305658340891777351716) (lf 7453250302387237781643)) (node (lf 134702322458773) (lf 8264916049926136627228) (lf 134702322458773) (lf 134702322458773)) (node (lf 102762089264516544363790356) (lf 8855301942174068244526) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 2023543) (lf 16846094424) (lf 2023543) (lf 2023543))) (node (node (lf 7748434236364146507923) (lf 100066497462326) (lf 9003056034351061729318) (lf 7748434236364146507923)) (node (lf 1564851) (lf 864777994169024542) (lf 1564851) (lf 1564851)) (node (lf 1810643) (lf 7527136373262611120182) (lf 1810643) (lf 1810643)) (node (lf 3211543) (lf 1108016360619688046) (lf 3211543) (lf 3211543))) (node (node (lf 990895282651873420) (lf 14362894422) (lf 1153029269094957112) (lf 990895282651873420)) (node (lf 46734412128261) (lf 112160789856286) (lf 46734412128261) (lf 46734412128261)) (node (lf 1876131) (lf 13690830920) (lf 1876131) (lf 1876131)) (node (lf 3457357) (lf 7231862345302922264590) (lf 3457357) (lf 3457357))) (node (node (lf 15772000427) (lf 864770298527350800) (lf 9003056051943247773766) (lf 15772000427)) (node (lf 130306960629901) (lf 963886874261880872) (lf 130306960629901) (lf 130306960629901)) (node (lf 62129722466349) (lf 140754333827084) (lf 62129722466349) (lf 62129722466349)) (node (lf 734173610343907344) (lf 7969822183543728963604) (lf 734173610343907344) (lf 734173610343907344))))) (node (node (node (node (lf 1597579) (lf 9664225296) (lf 1153049057888632852) (lf 1597579)) (node (lf 1062952877763625100) (lf 1008885487811280912) (lf 9003083079038570184784) (lf 1062952877763625100)) (node (lf 62127843434569) (lf 7084369473998944649260) (lf 62127843434569) (lf 62127843434569)) (node (lf 131957436268718) (lf 1130531059751780372) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 112711552966797) (lf 10939760680) (lf 8781478931584518651940) (lf 112711552966797)) (node (lf 105015777091751) (lf 819740902410338332) (lf 105015777091751) (lf 105015777091751)) (node (lf 65426915254343) (lf 1008901982364893230) (lf 65426915254343) (lf 65426915254343)) (node (lf 7047159865) (lf 140754334187576) (lf 7047159865) (lf 7047159865))) (node (node (lf 117110136283269) (lf 1008913531800387648) (lf 134153572876356) (lf 117110136283269)) (node (lf 8389107757) (lf 7084333437505344225310) (lf 8389107757) (lf 8389107757)) (node (lf 8389369941) (lf 8265105215404137693238) (lf 8389369941) (lf 8389369941)) (node (lf 3457325) (lf 8560036924712169029644) (lf 3457325) (lf 3457325))) (node (node (lf 1297071879068286992) (lf 702640715028725776) (lf 9076897063737167347768) (lf 1297071879068286992)) (node (lf 1035945575395639430) (lf 10604216350) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15638241477) (lf 112158508171340) (lf 15638241477) (lf 15638241477)) (node (lf 3539287) (lf 8560117990604973473806) (lf 3539287) (lf 3539287)))) (node (node (node (lf 13221666949) (lf 89620667662364) (lf 118757322850326) (lf 13221666949)) (node (lf 7717953587) (lf 6420178592157042720796) (lf 9076870068527682142312) (lf 7717953587)) (node (lf 101553901283135817486237712) (lf 112161729380396) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 141303419363537) (lf 1107970730551590934) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 96216999387275) (lf 1008900880973979692) (lf 9076770951952484466724) (lf 96216999387275)) (node (lf 35737953558569) (lf 7896125283639350624284) (lf 35737953558569) (lf 35737953558569)) (node (lf 9076798002144061472918) (lf 864790092823658548) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 17248944320) (lf 972886381565771846) (lf 17248944320) (lf 17248944320))) (node (node (lf 100615985488019) (lf 1597512) (lf 135253889826896) (lf 100615985488019)) (node (lf 12953575607) (lf 810734802667208734) (lf 12953575607) (lf 12953575607)) (node (lf 6376054815) (lf 8265060184905422045248) (lf 6376054815) (lf 6376054815)) (node (lf 3359035) (lf 7305793435686459179020) (lf 3359035) (lf 3359035))) (node (node (lf 99517413499013) (lf 79169669365776) (lf 8707836088069808390212) (lf 99517413499013)) (node (lf 5302231115) (lf 98964368425000) (lf 5302231115) (lf 5302231115)) (node (lf 15638257831) (lf 1080987063388209230) (lf 15638257831) (lf 15638257831)) (node (lf 3260771) (lf 9002983963562884136974) (lf 3260771) (lf 3260771)))) (node (node (node (lf 13355901063) (lf 86866250981406) (lf 7969930271034297679894) (lf 13355901063)) (node (lf 93091568025198314593337364) (lf 85766739132444) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16309215443) (lf 11543740460) (lf 16309215443) (lf 16309215443)) (node (lf 2007157) (lf 1071947981182058534) (lf 2007157) (lf 2007157))) (node (node (lf 9731956877) (lf 954862087988478004) (lf 9002839861568947552294) (lf 9731956877)) (node (lf 516147) (lf 8855401011470265925660) (lf 516147) (lf 516147)) (node (lf 15101272279) (lf 8265096207105371308084) (lf 15101272279) (lf 15101272279)) (node (lf 3391755) (lf 140751447654427) (lf 3391755) (lf 3391755))) (node (node (lf 253979) (lf 639043) (lf 134156391448686) (lf 253979)) (node (lf 140750441906360) (lf 105563719991326) (lf 140750441906360) (lf 140750441906360)) (node (lf 1013431976714764496) (lf 8855401031261475225664) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3162439) (lf 1153049057351761932) (lf 3162439) (lf 3162439))) (node (node (lf 8486322024707295297670) (lf 810727102596153360) (lf 8781587036667273412678) (lf 8486322024707295297670)) (node (lf 100344827885064449117683724) (lf 116553870278696) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 131957033582820) (lf 1008923972597448790) (lf 131957033582820) (lf 131957033582820)) (node (lf 3539321) (lf 7305658332095684329492) (lf 3539321) (lf 3539321)))) (node (node (node (lf 42334217707533) (lf 1080971123556745246) (lf 101166076067876) (lf 42334217707533)) (node (lf 9002839869819446395028) (lf 7084333436405832597532) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 102762974726248130400518164) (lf 1008901980485648430) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 135805995245751) (lf 16846258284) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 10182981059645083369476) (lf 963870386754863158) (lf 1153056755678101542) (lf 10182981059645083369476)) (node (lf 1466539) (lf 963857187447570462) (lf 1466539) (lf 1466539)) (node (lf 1827027) (lf 105565330604086) (lf 1827027) (lf 1827027)) (node (lf 3359007) (lf 140753863868443) (lf 3359007) (lf 3359007))) (node (node (lf 86441664369572064459407374) (lf 15033172035) (lf 9002902921859335503928) (lf 86441664369572064459407374)) (node (lf 97926681115943859833552900) (lf 1080950779504345118) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1892515) (lf 8322138184) (lf 1892515) (lf 1892515)) (node (lf 3408207) (lf 8781388847497343172622) (lf 3408207) (lf 3408207))) (node (node (lf 8633859947400709554314) (lf 864770301614358544) (lf 1153052359779008582) (lf 8633859947400709554314)) (node (lf 8707854109071898132620) (lf 1080981565829988392) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 132507057823949) (lf 10403037198) (lf 132507057823949) (lf 132507057823949)) (node (lf 810727102260609040) (lf 7674728321559367811092) (lf 810727102260609040) (lf 810727102260609040)))))) (node (node (node (node (node (lf 1106053) (lf 918813493921603600) (lf 7674737328758622568468) (lf 1106053)) (node (lf 11068316684945203691532) (lf 963849490866438160) (lf 8707836094666878156880) (lf 11068316684945203691532)) (node (lf 61028331806735) (lf 15033172008) (lf 61028331806735) (lf 61028331806735)) (node (lf 8855504637150434525356) (lf 972862741193359374) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 112709673787531) (lf 10603749406) (lf 127554355527716) (lf 112709673787531)) (node (lf 31339772698647) (lf 810733700068573212) (lf 31339772698647) (lf 31339772698647)) (node (lf 119311307415701) (lf 112161863598126) (lf 119311307415701) (lf 119311307415701)) (node (lf 1112522164304265398) (lf 16510050422) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 117108525670547) (lf 12214362166) (lf 127555697705016) (lf 117108525670547)) (node (lf 2056347) (lf 6420241643651337650206) (lf 2056347) (lf 2056347)) (node (lf 2056403) (lf 100063880216630) (lf 2056403) (lf 2056403)) (node (lf 3211553) (lf 7231763265011608305676) (lf 3211553) (lf 3211553))) (node (node (lf 8191210140077751713934) (lf 1015875) (lf 8781587028970692018232) (lf 8191210140077751713934)) (node (lf 1026932878448541828) (lf 954849990743326750) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1990819) (lf 1008923970718318664) (lf 1990819) (lf 1990819)) (node (lf 3244369) (lf 107761669537806) (lf 3244369) (lf 3244369)))) (node (node (node (lf 4630618117) (lf 774708756574732316) (lf 7231862349700968775702) (lf 4630618117)) (node (lf 11142328850567594852366) (lf 954842294161932304) (lf 8707908156658962727000) (lf 11142328850567594852366)) (node (lf 53331750395977) (lf 7822284272944942678060) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129856946257) (lf 10403102742) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 7527046286980775231620) (lf 810742501865848876) (lf 8560172045895129923620) (lf 7527046286980775231620)) (node (lf 135801968320663) (lf 7822284264148849655836) (lf 135801968320663) (lf 135801968320663)) (node (lf 103366625961301253300994070) (lf 819754093462863924) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1693417238545760312) (lf 972885282054144068) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 47832447049751) (lf 13087801408) (lf 127556637229126) (lf 47832447049751)) (node (lf 12685058221) (lf 8264925058224903012382) (lf 12685058221) (lf 12685058221)) (node (lf 15101305045) (lf 131953610063926) (lf 15101305045) (lf 15101305045)) (node (lf 3506479) (lf 118756651761676) (lf 3506479) (lf 3506479))) (node (node (lf 417827) (lf 6641539514444890226704) (lf 8560181070686570725444) (lf 417827)) (node (lf 48933703852103) (lf 1080958476085461032) (lf 48933703852103) (lf 48933703852103)) (node (lf 16443547845) (lf 116561923440716) (lf 16443547845) (lf 16443547845)) (node (lf 3440987) (lf 7674737325460087685134) (lf 3440987) (lf 3440987)))) (node (node (node (lf 2617434119) (lf 13087506460) (lf 135249997512726) (lf 2617434119)) (node (lf 12282388627) (lf 711654508266242076) (lf 1153055660864077932) (lf 12282388627)) (node (lf 132506252353681) (lf 7896161321232462676012) (lf 132506252353681) (lf 132506252353681)) (node (lf 1153054011731837160) (lf 140754334023716) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 96217938911367) (lf 11543273516) (lf 1153055656032239652) (lf 96217938911367)) (node (lf 3825639465) (lf 954848888547295260) (lf 3825639465) (lf 3825639465)) (node (lf 5973401685) (lf 1008905279020531764) (lf 5973401685) (lf 5973401685)) (node (lf 3162371) (lf 1071965573368102982) (lf 3162371) (lf 3162371))) (node (node (lf 1237141) (lf 1080976073842098252) (lf 134154915053656) (lf 1237141)) (node (lf 12819226783) (lf 7896026205547059920926) (lf 12819226783) (lf 12819226783)) (node (lf 1843297) (lf 963875879145553984) (lf 1843297) (lf 1843297)) (node (lf 3375425) (lf 8560181039900245147660) (lf 3375425) (lf 3375425))) (node (node (lf 1026919682161262724) (lf 7084324422609508073488) (lf 8781695121958818873412) (lf 1026919682161262724)) (node (lf 15772246155) (lf 1080963973643681832) (lf 15772246155) (lf 15772246155)) (node (lf 16577781927) (lf 1015886) (lf 16577781927) (lf 16577781927)) (node (lf 3375473) (lf 1153049057485979662) (lf 3375473) (lf 3375473)))) (node (node (node (lf 1006739467) (lf 89620801503262) (lf 9076770944255903072278) (lf 1006739467)) (node (lf 99517816152213) (lf 1080949679992406044) (lf 99517816152213) (lf 99517816152213)) (node (lf 48933972369477) (lf 7896026214343152943150) (lf 48933972369477) (lf 48933972369477)) (node (lf 68727329169461) (lf 13154607172) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1204243) (lf 1080962877555081268) (lf 7969885243834116915238) (lf 1204243)) (node (lf 1007659) (lf 123155772080156) (lf 1007659) (lf 1007659)) (node (lf 761931) (lf 117659824472116) (lf 761931) (lf 761931)) (node (lf 3162383) (lf 1130538760896692312) (lf 3162383) (lf 3162383))) (node (node (lf 1269899) (lf 116556554731587) (lf 17181884534) (lf 1269899)) (node (lf 1614019) (lf 10603790366) (lf 1614019) (lf 1614019)) (node (lf 843877) (lf 1080969472007602240) (lf 843877) (lf 843877)) (node (lf 3375433) (lf 6051198666989325418510) (lf 3375433) (lf 3375433))) (node (node (lf 10920940896786378440740) (lf 98965710602256) (lf 8707836089169320017990) (lf 10920940896786378440740)) (node (lf 130305886871749) (lf 1008918473160097832) (lf 130305886871749) (lf 130305886871749)) (node (lf 15906726091) (lf 1080987064193646688) (lf 15906726091) (lf 15906726091)) (node (lf 3416479) (lf 114359142055956) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1597573) (lf 963849490866397200) (lf 9076689878363098628116) (lf 1597573)) (node (lf 130303739125901) (lf 9664266256) (lf 8707908152260916215888) (lf 130303739125901)) (node (lf 100949364644900102929465358) (lf 7084333445201925619756) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1957999) (lf 1130534357884059662) (lf 1957999) (lf 1957999))) (node (node (lf 95117487743109) (lf 107214463729704) (lf 135250937036836) (lf 95117487743109)) (node (lf 65424633159703) (lf 810733703155580956) (lf 65424633159703) (lf 65424633159703)) (node (lf 9003002018649834406084) (lf 7896161322331974303790) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 7986913337) (lf 1130512370469748792) (lf 7986913337) (lf 7986913337))) (node (node (lf 14295474325) (lf 918841539252813888) (lf 17181376568) (lf 14295474325)) (node (lf 4362575917) (lf 7527046288075924013086) (lf 4362575917) (lf 4362575917)) (node (lf 9224371956932425629850) (lf 112162400469046) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3227943) (lf 6051207673089068548108) (lf 3227943) (lf 3227943))) (node (node (lf 4362330129) (lf 6420169578360718196752) (lf 9002983986652628320312) (lf 4362330129)) (node (lf 47834058006599) (lf 963857189998084126) (lf 47834058006599) (lf 47834058006599)) (node (lf 7047258181) (lf 131949717749832) (lf 7047258181) (lf 7047258181)) (node (lf 3473749) (lf 129751902421006) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1220741) (lf 878307490923020316) (lf 9002749780780306956310) (lf 1220741)) (node (lf 1071952929991475342) (lf 1008885489690476560) (lf 1153049062452035672) (lf 1071952929991475342)) (node (lf 53331750395921) (lf 864785694777147436) (lf 53331750395921) (lf 53331750395921)) (node (lf 1657386792662138960) (lf 1130512368188047382) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 43432789811215) (lf 94568939323436) (lf 8707755005684329529380) (lf 43432789811215)) (node (lf 9076626847213796245654) (lf 105563585773596) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 119311441649815) (lf 864790089333997620) (lf 119311441649815) (lf 119311441649815)) (node (lf 14020088513050675347548) (lf 1130534361507938372) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 14429642899) (lf 5235081283) (lf 135253218738246) (lf 14429642899)) (node (lf 1564735) (lf 810734799177547806) (lf 1564735) (lf 1564735)) (node (lf 14832803997) (lf 954868679756546112) (lf 14832803997) (lf 14832803997)) (node (lf 3424565) (lf 135249326424076) (lf 3424565) (lf 3424565))) (node (node (lf 1466531) (lf 711647911196475408) (lf 1153030369411907652) (lf 1466531)) (node (lf 57729796874309) (lf 95662343831592) (lf 57729796874309) (lf 57729796874309)) (node (lf 7047274535) (lf 123158993305676) (lf 7047274535) (lf 7047274535)) (node (lf 3375457) (lf 9002902898769591320590) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1237127) (lf 774706001822973982) (lf 7305793441184017317910) (lf 1237127)) (node (lf 1482805) (lf 8855148809891132719132) (lf 1482805) (lf 1482805)) (node (lf 1080987069898653840) (lf 8265105209906579554348) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 16577896691) (lf 1130511269750145062) (lf 16577896691) (lf 16577896691))) (node (node (lf 783713206245908614) (lf 11677491246) (lf 118758396592166) (lf 783713206245908614)) (node (lf 12953526455) (lf 10469621788) (lf 12953526455) (lf 12953526455)) (node (lf 53332287332425) (lf 918833285265195060) (lf 53332287332425) (lf 53332287332425)) (node (lf 3293443) (lf 1130531063778312272) (lf 3293443) (lf 3293443))) (node (node (lf 14564139159) (lf 13691805772) (lf 130857453863016) (lf 14564139159)) (node (lf 141300197744825) (lf 7527136360068471586846) (lf 141300197744825) (lf 141300197744825)) (node (lf 123710025179345) (lf 12885540928) (lf 123710025179345) (lf 123710025179345)) (node (lf 3506497) (lf 8707800028486463782924) (lf 3506497) (lf 3506497))) (node (node (lf 56628003282983) (lf 8855211853688846254096) (lf 1153051260133146692) (lf 56628003282983)) (node (lf 59928551710789) (lf 954868679756480552) (lf 59928551710789) (lf 59928551710789)) (node (lf 7584161865) (lf 117661971955796) (lf 7584161865) (lf 7584161865)) (node (lf 3539313) (lf 90169885884436) (lf 3539313) (lf 3539313)))) (node (node (node (lf 13624254603) (lf 954870333990141982) (lf 1153049058022850582) (lf 13624254603)) (node (lf 101716973625493) (lf 774704902646890524) (lf 101716973625493) (lf 101716973625493)) (node (lf 48933972254741) (lf 864786791201767470) (lf 48933972254741) (lf 48933972254741)) (node (lf 134706416484532) (lf 13959913552) (lf 134706416484532) (lf 134706416484532))) (node (node (lf 12013707411) (lf 12080930868) (lf 9002947947960004640806) (lf 12013707411)) (node (lf 1548459) (lf 774706000279437342) (lf 1548459) (lf 1548459)) (node (lf 680011) (lf 131953475846196) (lf 680011) (lf 680011)) (node (lf 3195157) (lf 140754334580840) (lf 3195157) (lf 3195157))) (node (node (lf 846763051944411276) (lf 14228676692) (lf 8560172056890246201400) (lf 846763051944411276)) (node (lf 1613893) (lf 8265060166213724373022) (lf 1613893) (lf 1613893)) (node (lf 1925349) (lf 954875276826345544) (lf 1925349) (lf 1925349)) (node (lf 3375437) (lf 6125057700878335901710) (lf 3375437) (lf 3375437))) (node (node (lf 3154485291) (lf 8264961079325340647440) (lf 1153040265150922822) (lf 3154485291)) (node (lf 130306155323533) (lf 123151745400872) (lf 130306155323533) (lf 130306155323533)) (node (lf 68726792478765) (lf 10403020812) (lf 68726792478765) (lf 68726792478765)) (node (lf 3539325) (lf 7231952420594004721684) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 1597575) (lf 79173159247888) (lf 8560262109091584475156) (lf 1597575)) (node (lf 1062952877763674276) (lf 918813497142902800) (lf 1153049061915164752) (lf 1062952877763674276)) (node (lf 62127843434573) (lf 8264952087519248678956) (lf 62127843434573) (lf 62127843434573)) (node (lf 132507192090799) (lf 10403086356) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 112711552868493) (lf 116559171977256) (lf 7969822192339821985828) (lf 112711552868493)) (node (lf 93696104703966975552176150) (lf 819740899323330588) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 9003002017000365523092) (lf 963865986091106350) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7852597337) (lf 1130533261190987832) (lf 7852597337) (lf 7852597337))) (node (node (lf 99516339626117) (lf 954870336271843392) (lf 127556503011396) (lf 99516339626117)) (node (lf 4094074909) (lf 8855211861385427648542) (lf 4094074909) (lf 4094074909)) (node (lf 8389402717) (lf 7896161326730020814902) (lf 8389402717) (lf 8389402717)) (node (lf 3457321) (lf 7305649320498383061004) (lf 3457321) (lf 3457321))) (node (node (lf 6509797393) (lf 7526974222785304559632) (lf 9003056044246666379320) (lf 6509797393)) (node (lf 126458200121538) (lf 123155906297886) (lf 126458200121538) (lf 126458200121538)) (node (lf 6778560549) (lf 963882476215320652) (lf 6778560549) (lf 6778560549)) (node (lf 3424599) (lf 17181032462) (lf 3424599) (lf 3424599)))) (node (node (node (lf 11074117765) (lf 963877533110681628) (lf 9076545764274534137878) (lf 11074117765)) (node (lf 1466419) (lf 9664692240) (lf 1153056759033544792) (lf 1466419)) (node (lf 62127843385361) (lf 11543314476) (lf 62127843385361) (lf 62127843385361)) (node (lf 132507192107217) (lf 1130531059885998102) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 81605370651179753903570950) (lf 107213927071788) (lf 1153030367264423972) (lf 81605370651179753903570950)) (node (lf 35737953558581) (lf 1080949679992668188) (lf 35737953558581) (lf 35737953558581)) (node (lf 8191327264458147414166) (lf 7896071253637961613364) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 114852565098911132447113276) (lf 140754334285892) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 12282159239) (lf 131954482479176) (lf 129756331606096) (lf 12282159239)) (node (lf 4228309039) (lf 7896017198347805163550) (lf 4228309039) (lf 4228309039)) (node (lf 6510338127) (lf 918839882334961728) (lf 6510338127) (lf 6510338127)) (node (lf 3424567) (lf 8560117989505461846028) (lf 3424567) (lf 3424567))) (node (node (lf 29140078338053) (lf 86871082516496) (lf 9002947964452679057476) (lf 29140078338053)) (node (lf 12101532530700077023300) (lf 98960878764072) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 16040927463) (lf 14227767374) (lf 16040927463) (lf 16040927463)) (node (lf 3514795) (lf 9076734911060837531662) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11208351879) (lf 878300893987373086) (lf 8560181045397803286550) (lf 11208351879)) (node (lf 64325255864341) (lf 810733698323644444) (lf 64325255864341) (lf 64325255864341)) (node (lf 7718215763) (lf 8855446056262632734764) (lf 7718215763) (lf 7718215763)) (node (lf 16577880243) (lf 972868789379727398) (lf 16577880243) (lf 16577880243))) (node (node (lf 44531361898509) (lf 107214463893556) (lf 17181229094) (lf 44531361898509)) (node (lf 499755) (lf 954848891231698972) (lf 499755) (lf 499755)) (node (lf 12691792317210438565960) (lf 963869282075787316) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3514795) (lf 1098992666543030352) (lf 3514795) (lf 3514795))) (node (node (lf 1777849) (lf 131954482479182) (lf 130857722298476) (lf 1777849)) (node (lf 1153027620231151800) (lf 8265006123018195828766) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 141302345474265) (lf 954868682440998976) (lf 141302345474265) (lf 141302345474265)) (node (lf 3195205) (lf 9076770938758344933388) (lf 3195205) (lf 3195205))) (node (node (lf 1035927981531652258) (lf 8264925050528321617936) (lf 7969930297422576746566) (lf 1035927981531652258)) (node (lf 59928551661581) (lf 105561438289960) (lf 59928551661581) (lf 59928551661581)) (node (lf 108807456308923179341512744) (lf 1080980467123880020) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3424633) (lf 7969732111551181389844) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1155085) (lf 1008893184392585246) (lf 7969741127546529169444) (lf 1155085)) (node (lf 6936804533563976614036) (lf 8855211860285916020764) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 102762974726248130400632852) (lf 864786794288775214) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7986896983) (lf 15570526312) (lf 7986896983) (lf 7986896983))) (node (node (lf 1220629) (lf 918834384642531382) (lf 9076843010646034153510) (lf 1220629)) (node (lf 1564843) (lf 86866250760222) (lf 1564843) (lf 1564843)) (node (lf 1810635) (lf 7822284278442500816950) (lf 1810635) (lf 1810635)) (node (lf 3277079) (lf 1108019656671526939) (lf 3277079) (lf 3277079))) (node (node (lf 8117414155484147122316) (lf 1080987063388209187) (lf 7674737348549831868472) (lf 8117414155484147122316)) (node (lf 97926681115943860034904130) (lf 954849988058923038) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1925351) (lf 117653516173384) (lf 1925351) (lf 1925351)) (node (lf 3490125) (lf 7305649321597894688782) (lf 3490125) (lf 3490125))) (node (node (lf 11745452171) (lf 7822284257551779889168) (lf 9076843028238220197958) (lf 11745452171)) (node (lf 8707854109071898132676) (lf 1080980466318344232) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 68726792429613) (lf 698140415144149006) (lf 68726792429613) (lf 68726792429613)) (node (lf 878288798419763216) (lf 8560117993903508357140) (lf 878288798419763216) (lf 878288798419763216))))) (node (node (node (node (lf 1335443) (lf 13087408144) (lf 1153055654958497812) (lf 1335443)) (node (lf 1433647) (lf 79173159338000) (lf 9076870055333542608976) (lf 1433647)) (node (lf 44535523123217) (lf 8264961094718503436332) (lf 44535523123217) (lf 44535523123217)) (node (lf 131957436235950) (lf 1130537656821645332) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 6346382602072256233604) (lf 13087244328) (lf 9002839860469435924516) (lf 6346382602072256233604)) (node (lf 135802102669479) (lf 100066027552796) (lf 135802102669479) (lf 135802102669479)) (node (lf 48934106488855) (lf 123156980039726) (lf 48934106488855) (lf 48934106488855)) (node (lf 1693418338862825560) (lf 891820488761327684) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 7822230220957683957892) (lf 105564056027200) (lf 135253084520516) (lf 7822230220957683957892)) (node (lf 8389107741) (lf 7527055295275178770462) (lf 8389107741) (lf 8389107741)) (node (lf 6241820701) (lf 963870384137617462) (lf 6241820701) (lf 6241820701)) (node (lf 3506477) (lf 101164465455116) (lf 3506477) (lf 3506477))) (node (node (lf 1297089471254331408) (lf 85771570872336) (lf 1153055657374416952) (lf 1297089471254331408)) (node (lf 1035945575395639430) (lf 810742494416699432) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15638241445) (lf 13690847308) (lf 15638241445) (lf 15638241445)) (node (lf 3211609) (lf 7305793436785970806798) (lf 3211609) (lf 3211609)))) (node (node (node (lf 13221798021) (lf 107212853706780) (lf 127553416003606) (lf 13221798021)) (node (lf 92487031301390908245950482) (lf 6641539521041959993372) (lf 1153052362060709992) (lf 92487031301390908245950482)) (node (lf 101553901350691461298454544) (lf 963864884029276204) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 141303419347177) (lf 11007123492) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 87420906365063) (lf 1080971124496269356) (lf 9003056033251550101540) (lf 87420906365063)) (node (lf 4362543159) (lf 8265060165114212745244) (lf 4362543159) (lf 4362543159)) (node (lf 9076798001593970114710) (lf 105565196386356) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17248813248) (lf 1130522267014070342) (lf 17248813248) (lf 17248813248))) (node (node (lf 118208171532435) (lf 112155421147203) (lf 17181573200) (lf 118208171532435)) (node (lf 12953575599) (lf 98966650126366) (lf 12953575599) (lf 12953575599)) (node (lf 6375989279) (lf 8855355995265201438784) (lf 6375989279) (lf 6375989279)) (node (lf 3391803) (lf 7969876222341210996748) (lf 3391803) (lf 3391803))) (node (node (lf 125906229502117) (lf 79170072018960) (lf 9002983993249698086980) (lf 125906229502117)) (node (lf 7181279307) (lf 12080021544) (lf 7181279307) (lf 7181279307)) (node (lf 16577847527) (lf 123153624596558) (lf 16577847527) (lf 16577847527)) (node (lf 3309923) (lf 9076770939857856561166) (lf 3309923) (lf 3309923)))) (node (node (node (lf 13356032135) (lf 107212987498526) (lf 8560226081394077073430) (lf 13356032135)) (node (lf 93091568025196665124454420) (lf 918820090991149084) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 14430134419) (lf 8264952088618760306734) (lf 14430134419) (lf 14430134419)) (node (lf 8389566579) (lf 1130537658029604902) (lf 8389566579) (lf 8389566579))) (node (node (lf 114908697059469) (lf 954870335466537012) (lf 9076626837863919976486) (lf 114908697059469)) (node (lf 516139) (lf 963856090486456348) (lf 516139) (lf 516139)) (node (lf 15101272277) (lf 116560312827956) (lf 15101272277) (lf 15101272277)) (node (lf 3178765) (lf 1044953871208480856) (lf 3178765) (lf 3178765))) (node (node (lf 221195) (lf 1597518) (lf 135255903092846) (lf 221195)) (node (lf 565315) (lf 86866653675550) (lf 565315) (lf 565315)) (node (lf 1153045214564942040) (lf 963875881695756352) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3211591) (lf 9003074034455920082956) (lf 3211591) (lf 3211591))) (node (node (lf 31338833174565) (lf 810727102998806544) (lf 9002947965552190685254) (lf 31338833174565)) (node (lf 100344827939109294114947084) (lf 123151745351720) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15638249700) (lf 123159664394326) (lf 15638249700) (lf 15638249700)) (node (lf 3187075) (lf 7969741118750436147220) (lf 3187075) (lf 3187075)))) (node (node (node (lf 42334217805837) (lf 89620801880094) (lf 107763145932836) (lf 42334217805837)) (node (lf 9002857884217955877012) (lf 8264925057125391384604) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 119311307530437) (lf 1080959575597318190) (lf 119311307530437) (lf 119311307530437)) (node (lf 135805189939383) (lf 15973179502) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 10537312403) (lf 1008906378532012067) (lf 107764488110136) (lf 10537312403)) (node (lf 1466523) (lf 1008893184392364062) (lf 1466523) (lf 1466523)) (node (lf 1827019) (lf 918834384642572342) (lf 1827019) (lf 1827019)) (node (lf 3408159) (lf 140753864188020) (lf 3408159) (lf 3408159))) (node (node (lf 855771350710796430) (lf 15033983072) (lf 9076689898154307928120) (lf 855771350710796430)) (node (lf 125908377247941) (lf 10603839518) (lf 125908377247941) (lf 125908377247941)) (node (lf 1990891) (lf 639048) (lf 1990891) (lf 1990891)) (node (lf 3457359) (lf 9002749776382260445198) (lf 3457359) (lf 3457359))) (node (node (lf 1417261) (lf 105562780467216) (lf 9076897071433748742214) (lf 1417261)) (node (lf 8707854107422429315212) (lf 117656066375720) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132507057823917) (lf 16845488142) (lf 132507057823917) (lf 132507057823917)) (node (lf 878300893047848976) (lf 7969876226739257507860) (lf 878300893047848976) (lf 878300893047848976)))))))
set_option maxRecDepth 524288 in
private def p32369 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1fbc93687218ea61c82994c1ef044d1b6e2d581c88907120c2874425884a1b6a993c06b013d4c96327866ca647193c2d3866c83bb0d141a381dca6430d0c154531f8ada15bc30d531d8b460fcc3065315a62a484c902869b23094c5698a920b0d32460a98ac69d0d2e4622782cf05262a3e2298dc06b01951a2603580a28d0b1a142bc8688a63344dc89c862522694bd617492f50fc503ce0b180f30a1d159619f92ba87170d9c29385290715158e2b284f30ac51cde3ec873682eb05840ba53178a86157298ac0d51e494c4e0b3816101414bf603580c8a5c74bf489a4f0581b2036c78252e1a5c24b8a988c1ad03e60082987c33f06a54c362da839386c20e4a8c8d30d0d321a5c8c8530da33a1a74919530b86c2012c1ca530984820c22513c68f0d1a46324f0ca2713ca19844f04a278cc6199451347c188fe4bea30ec61d0f814c1e009801901914c16742868b1d114c0e2028a02a60311cc97fc7e90f1b1f643c64a2595aa2e140c48a24a4c71aa493152fda2761a2c89e52fb86ce4be60198388a5ef162435586550a1d4bd63f8873ca5e70ccc1a647d78fd21a8c369c6d30fad4bc633d91e0a5df145c357437986be0de23aec7df0eb91ac635486b08d5f1aa435752ed8d520c6435846518d561942975c35f0b1e0ebc1bc46518ca2143a054c3bd0a2a0f6a052c0a5001202a2611c34518450f8e18e85f90d69060e0b1818287bb0f7427383e2a5d3144c267854ca5cf14842f892628f371e6c380435d835200c42d48271038d0d6e1ae82eb06b51b2e01e83848d93001436586c8a5cb01bc1f280a2a5c74504883869522a54b8697091050d264522970c69d0d22443296fc59d07054b561b492d489131204244850ea1ef14b41fe50f386d216ec1ce50f1a1e643c434a90f6a1e71a7434990f2a41b48348c191850d22462a906d20d240a1a5490a520d8d3a1a4c906439986d20e6296ec367035200fc01052db8b460fc41c54e0f83e20852377c7e10ddd382e7078e0b0a1d4b662d5803f070d1c2e3f0870a895f193c3434399895e0e6296bc5bb25994b56257839ca5a712b434352d1804201d60b380748f431f143d052cf86d20e62966c36907354b2e2e085c904594b1e1b492c68e07103436a8702a593179430c52c78b920e6a962c5c703b54b0e0d581dc8df314ac37c52c1865605ca3bdc77b0fe21eba95fc119020e008295ec1030226008295dc1f1046105ce2978172a57314b4248439f86d20e7a95bc3690b920e7a953c161254d4ad60d585c903b94ace19283588dc71f4437152a582c24a92958c7f10ef54abe3ad86f18f8a1bc2956c64f0cd51cce29483f88db31b6439947578fc21d5a3c9c5c903b51dfe3f887928dab1b543bf471b8fce1c6a955d25f0f614aa63c987f10fc51e6e36987968e731e6c3db8738a54f14c4952c32502e94a8e19192848f3f1d5c3f0879ea4a714c492952a18eae1f843e1529f82c6059c064529b8cc60c6435946d188821b446c8528b8ba206cc84346d1a5161b4494d832515754a761608be2a5371b4455d852908820584929817507de17845f185d1186e45342f98d92a5331cbc3ec87e88e4707c411645e38ada1a0a2f0c5e10ada178a368d28b0e46110c22085530da14a5e2bc857f0c314a562b6856f0c314a4e36b87eca4d716fc34146d19b221b4494747cb8daa1f2a3f2c31b24d51b460b181831b26308c09a8d091b1219ec92c8ccd24fa198c15d87e50da21f5435092918ba22f8a947ca0f03122d9a946c32306a549f618b927ca4b30b4492c528b88821af2944ca0f031e2d9a943c1ad035e0c22942c1f104354a0e1628ccca5030f14287462f8ba218ba63fc6a918fd49fe02680650012032293ec6a90a4a198c359527b866232ba93cc7c7069903ce0798182a4ef1d24396c7e70e5949d61b5836d0a1d49ce263845508ed49c69308630a4df17cc3e4526d8be6082a935c5250be61ad292dc24103e20c9c18447c98d520b14331834d0d621f1e92f87488db71aa418e85f30c5a1f1c3e486db0da21dec3f286b509c6496a6bec3291a0b04349284a0b9416063c5b24cc9864e086a657c239052931fe29286b29847058c09981828e1b166c2ec461f8b4e0e2230ec7df0e19033e30e85770c3d03360668011019d1c8e2218441082231fc5078723031e34d2391c723068a2d9a391c4410e4636423a8c6d90ea11c8e68484410886104463f8a0f184634d40ca8723068e2d9a391c529065e34d415f834d0e8e1b6c391832f1afe32040589270984714a46118abb062234d2611c2eb24a2308c1878315021a32ba611d25318460c349354c7f8a520d041a7833d067e31fc50747258f9a1c9263fcb6705f20bac0c48d7d156e31fc6bd8d0502ea4944058808b021a03349378cc89afb0cbc6be926d0db61c8c6bf80af190249c6308822703de2aec9298c369afb0be41758ab91afa341c0ba9251015e022c08680cd199649be15d8f84a4db35fc9368611190149b63e38abb24a618b42f98c36a4d7494c928810d182949a611387c724cf1fc439140ed81da00820c2c1630309499622c8492a4c718b435a92618f92497e3f387e48dfb1fc437e525d80ee086a92dc4e7081d49661908352a4af0c9c10b525585be082a929c161013a1be619581748daf1b5c37c417382c2043c0b9525182c205ca927c6110c5d) (ReplayFast.packedGroup 6 0x4b3c3f8d3a1215a0ebc851476187660eb4853443f809e420c3f892cf087e01940a680d30296425c7b990950a960e9c2028d790ac64e9484e93670bc21d8431193b6887f013c96787f1210601940a680d30296051c3e690971ee6426484a8fd10a9601142d6840507261d7c3b087570f0e1d4c21f843b212618ac1e5929b21354ee62d68392a76f1e1c21f53b58b1e175a9d9c5c1073d4ec684c83a921294ebe7bd83a91eed4eb684083a9210d4eae7bd83af1ee94ea67bc83b31ef54e8e1e992eaa7430ea41d090a6a15f0f2c1e983d5214642bc94dc5a3070d1fc615a804f21064b3c0a6939f0fe24a6c2b193a727464e949d053a7a706178294dd2cf253642042028f70a74b18e42f0529b9af2152c84247f1a1064a6c6bb8bdb0fca0a9c84087f121091f7e15a827d1faa3c5c3ef90b2a7472f6c1648d2ca743289c7bb840721614e7e841939da1020e9c84253338106008294dd33325354e5e94b92c4a7071ae41ad53458a8606129a1c3890b4e3dfa999c40525cf3de434e8f7aa53742ac34e90aca4f73df4501929b080a3de47b3927b1e054a6e8558f171faa49ee2a5816b14122654936c52b02e13df606c80db1e05289e20284031ef91f363e690ab075242e23f8c49d211d1f9e27e84928fcb421c0f190728fc3170c0ec47df82d6095c54247d98fb242ac1d090a48fb30eb41d390a28fa31bc400247cd87660e9c85647c58d524b9a388c1632705122e2df848a8b6316c438847bf863a4cca3dec31d24d91ede1b393968f6b0d9c9a246b78d16289a1f1c6a907c502a620a80a883771aa435b41a3834606ea0b6c15b02d90dde1af837686fb0d7c1be47ad856e49ea0bec15d02f90e561b0839483a306940e847ab8d521f923d4c6a925351ace35486b28d6b1aa435a475387624d0a39dc7530e751c663a987188df71d4c37d47418f6e1d023d3c7b70f691e063db87808eef1edc3bb476d8f6e1db2367c7ad0d9d1dd63e687748e2f1f3438b476b8fb21daa397c7d90e5d1c563ec87148e7f1f9c39f46cd8fce1b32034c7e700d11dc63f387708e871fc43a147358fe21cd211fc7c5047d1c263e287088f0f1f443c346e18fc21b82363c7df0d8d15ae3df856a8f4b1ef42b544f18f4e13c23d1c7a909e11d0e3d184f08e831eac278473f8f4a13c2174c74105d11ca63a182e88d9b1cfc174423f8e5208fa002c6cd00091b1e36380048d9f1b3c002539b8afe18129b2c16126c94e662e08396a6cf01149b3533d89b24cf2158c36905610a061b4828083bb06ac0ee46db83521b6a986c04b26191b2e1b386ca87330cfc946405d80ba0e6296dc36725b54b7e1b392dea5ab017496a46f982c21be207ac16501e9196e355865a83fb06b40fe41d9835607620ebc1ab03ad0f261b583c882df05840b7417182c205c20bbc16102ed07260d481c8838f06a40e341c38352070a0e2c1a9038907560d581d4870b0d9c1c245eb8d5a17aa126c1af0499118e1b68462838306a40e0418182c606020c3c163030d05fe0b1817e98ff0c7c63f438786ce0e1a1c1c36707050a9e02d82a6a56b017c95a52d986ce4b629cbc3ed070d4e5622c84b4a72704ac010421d8dce1d5210cc21905de08723a2c4f105d21d143d5534380524d0a9c8c053271f1704966533786d24cda152c5a30549496e1a1925a8e8b1edc3a2538d82f602da9c5c05126ad4e2627a84b4a70f0f141fe429b85360c229c2c5bf269649aa962c5bf0d01187630e85d6854f06ac15392c4a70706ac0ee817ea6af06ac9ab53378b8a4cda9c0c7b10f171f9c3c5534386be163c9a1537d86c24df214fc5c7053e12ba30dc05f256d03c6078850e8917186c34044838916120a1bdc35f06f51c460d2936704421c429bfc5a125594df624f83948f2f13c43cb87d90f4d4dee02c839ea6af171c9ab53798b8e1a029bbc5e70a1d4dd62968492a6e716ec1cdc36900a60e6a373c7df0dcd1b762ce86dc8007000c09453718b7a177a36ec4870db91cf63f8873d05d14cd62dd9334a6df16e42ef85710d054db6074846f005203f29b5c32704fd4da612b847101f94d9e2d8840907251e4e3278682893306ac3c94495892a13d424c438986ce0e229b2c52f02e14d8e09d8680a6c30bbc115535f8bbe15c4340535d867a0aa41768352a6b716f49ac46f38fbe1bca152c36705490fce2bd857d00410a9601c83f285470a8c152830887e70fcc1c347bb8fc21eec2b541db8356076a9acc59d0bbd4d5e14f81daa6ab18cc96446dd86ce1b729a9d2f90c054d4632786808dbb00f41c440698dba01a23b2c3670b3a0e22388c7650e2207429a7c7570ebd1c463d68710a69b13fc1fb461b8afe186a9a5c57f0c414be62bf866a897b0da497c44bb897613f425e534980be4b1a9a3c45909714d1632785a70b114d0e237837a8c3f169c24292fa873b0d9c30f42b18b8a014c1ce42af855e0bd41585341805a0374344533f8b36177a375c7d10dd50e5e1b483968def1f1437b428180b20e6a13ec28105da09f299ec5270a8215723c9c05f0f254cee09a854509714ce6087852f09254cde2568396a66b16742ec4c198ce632f418e8c128ce70c4c186830f183119be0d480370381183633985710cdd1826306856f0c114cce354852100fa0f8c2fc820b26631fac38ec7cd0e394cbe33186651aad4cb635e8562a657)) (q (ReplayFast.packedGroup 6 0x1b7c02885bd043a076c99f828304fa1b9420290a31faa42cc074802904ae11c409480fd0dde1bd2372caf9058e2cca36fc76102ae054c2b387090fbe49ec0bd87f1005a1b9403086ed0dbe1fc437487598b724d7a374c7090fbe49ec0bd82af0dd206049cf84fd09e61c4624b84e08ddb4cfc2bd857d0b6e16e44c882af0dd206049cf84fd0dd91c2684a83a121251bb6374817f05ea0bac1a080f504ee008404386ed084e336468982b917dd1bb65f282c91a6d1ba65a182c115f11b9693d80d914421b7e2029080816f10fc84180b71eda1b949d78f77074e3de40a981570c3e4d6c7b38f731efe09f47b78257050e408451386de8dcb014c87990788dc732240938c648dc3014403245698b724d4205bd0830ace02dc0a9939c843b01442de8710816f159c002802d087e420c05b81570c3e15a42ce83890f82137c10e46df994e0abc363c5b926b108762ce86c7005a0e1c1b3817b043a018404380950bbe15f42db8021132203d417682f506a605fc5a88a4703322dea10ec17b01b209f44f6817f068a0d0434286bf043a4282363d025205e1a3c2ef85b9206115a62b393ad2105087610e841b080a27bc14590b4843b277c16289f4833f091c07a40b78ace00141b3802d087e420c3e6936701b205ec2ce8389070e02dc8108990816f14b43e6819f016e01844d7817f273e0bac1a08a1d02e627d40cc8998816f14b40168065010e02dc010419f8afa219c99f87e7030102de22d80f50926092c121866c81031f9483e4005887e420c002821d02a63df40cf80811e063dd47b383d302d6039450089950a6205c2040c43f000a08740a990831efa067c2b386e101023c5c20286e48103420c21f8005043a054c0cf8f7d0ace02dc1af86e10082019c01383d30dca10147ea938d01d2020436f86e30d8e1d642b483788dcb24b4501893100c6018485746c988e235ba05bcf7d0dc2010478a8fd32146019c074802302f60d8420280b70dd224ac36446e19e1e40a48138cc100ce009c1e98405008a020436f86e30eba1d641c9419f9efa067c9d58a1f24f5067e2b387df00821b941d084051e2a3f4c033802302d605ec05b86e90dda1b843848081084e067a372c04121463c5c9c6802707a6019c0bd80810dbe1b943738709016e106c0cf47dfa0520e84813421d800a10fc8418761043a3c0c7ba8f6d1ef21f7c7bb8049093e28247bd90830ec2281a504c0270b5a4e8c9a783948fbf014c8798cc31ef5087610e8a1f210600143b0843f0fbe42ac815840502f635dc5af84a302fe42f41a286848fbf420c7be821d143e00143b0843f0fbe1f6484e817b205a264450493a50ac540b66bc939f16bd1f7e8418f0f2052409c2a5840507a635e46b6852907f210ee27f855c843b159c84180050ec210fc7be843b00824204202821d0fb3101424f8d768f0f127c25090b488773c3c815902d2052409c2a5840507a6009c9d1843b0f0e1d6210ed0a521723c649508027043a4e8a3b0c7d900a643cc3b090a5075e42e2002c033000a1f7c78190b702a6055c30f8f671ee63dfc13e816b04ae2a149b292d182e214c41c250b7887e1f7c00290831ef242dc7bd8a079ef210fc7b68a1f1eee127c8418f7d01ca281a85bcf6d0066330c7bb8049093e16b41ca87630f42152c7e6c4d70d2e11949a14cc385621a447c047df800a00cc8418cc3143e42dc0a981570c3e3df47e687dea16f330c50f800521064c0c2b193a513224ea27e6c4052741330e002803306ce10fc8418567216e054c0ab861f1efa09f43ef8405140624b466180611f9a42be7e8817b16bd3f460c084fd1fa13f367e6902504ae40ba660d2d11e1d1f7e13e8f17212a3f5485990af0fbe095c0b88531198142de2b38005087e420c85b8151260649b49cf93a9080a40a49c6817b14854ea68418f7d27430394501539f8a8606029c6cf1702d63f52981d0831efa0014504c0e514114b460b58fcca5433c648158067271942de8418f7d0ace0014072908314061014858d0ad21561a7484a4a0994124c0c84ec54b215541de84b90b903c641da4c8c407080a42c2246c48d0739159e02992ce800b00cc84180050b3a0e242b38f03143e3ddc1d38f7902a6055c30f8f6726ca09f47be8f731efe05ac12b80e51321287e02990f28acf00cc002859d07120e1c296843f21064274030805300a24a840a981570c3e137c9b2827d1efa17849ac85b70b72159c4f6817f03020cbc1a084ff07fa17b431f90b7080a26644ef8a1f13ea0c5c3e452a1a13a014c9cf50218b6e4d627e8c17f03020bd417b84ff01ea4b424f6c9af083626ca2b3c2af04fa3f4481092a10ace10144f652a19e2e3f5485890b301ae101c9505367a0560e9c8144005887e420c84e805300a200149d7509d8066039403250799ef64ea40ab861f1ee61a647bf4e45878a01d237bce431c8a143a002c7cd02ae4ec40a9909d06c20ea4022902d1e3641e47ec828701d205ec0338023034a04a437b8004a543095c4ef509d8f9a42b49d8861f0d3242ca810c17b20413f460bd90248acf0a1c144903087270de42b38392887f4a840278fd121e610fc017802d213a420a950c04f1fa243cc21f8033210605343ec527b9eee0e847ba4fd1a136420c21f8033005a3f44017909d829a018c93d4fd1809e3f4284dc04f259d426695093b49fa3) (ReplayFast.packedGroup 6 0xd6415a82f7090633bc5758d271bb21e8611c87318632199c07d825d0e621cbc36b87e902da06ec03b85ed0435120e22985592769114e08d83231b1e110c208925b090642843d0855b0aa6114c6778db115d6349c6e28b9b063208e43d482bb0cc60ef41a087e90fd64d14397877501be42d412e907701ee03ec24a8dd888a7057485086a919de36c45758d271b8a0c6411c87a9077a14fc15d86630fc61fa43f587430e5e1dd4229825d20ee03dc07d84911bb11e8608d83231b1e110c20893ab0f420d641978db11b22349c6e28ca117360ef40598703275e378a381c53f024e0e3c381817ca14b166430185770bb1428629085251581427692f87a889074ed4852811b0646496c20884430ab6154c2418dc5077a14845758dd91b220dc4269866118fe1fa43f5878d0eea11f483b83db01ee42da241cdc5077a1484191925b0d522bac0ad831f0906197463f87e30fd61dd483b81150922114c22c87430a76378a241c3bd0a42427496c90770eea1fac35a85ed0432085c04282fd06060c140fa83c9090609fa84ec115092941de1b790770bda0f6283bc36f25b20f6c03b82188237110c208937d276e15646f6811b1b6136d628e8d058cc21aca08dc3210a42341408d8c5b07c61fac3ba8dc50bf214841de90a09a0b34146da83bd18b642746c84db5988636d483b85f9063a4ec29dec66118fd4eee1b780f70921046e08d9250a76f4df49dac2d106b52ba62fc8ae8a763148433081bb0fd61dd41ef83dd077a0dc46bd53af8a8213742af53ad8f1a11ca8fdc38f23f54eae19f8358a75313348f653a3867e08c29bec44326fa36c29d0c52b053d4df66f68dc518b633bc18e85f90a420ef4208937d0cc606ec3f58775214342841ef539d89fa123a9c6c2390e794df618e85f90a421044295832502ea01dc1ef87750fd6198c0dd51958a8246529b3c3150a3601fc9afc0fb02d94d6e0619344a69f137c293855ea32b13642af4de18da61fa26c7cd8f0ab64baa6c7c41108860cf42f08f7525d615642a982cf06a60bb417882f306460c946d88d8f0c1237b462d85f92285363e304934f232a363c26684d31bc2375c09d8459096e0ab49aac5c50735465662d85210bf20f8c9a19194a69f0eec1de850f1af613342698db908b236d28cac3df07b201fc55b8a8d0762299c1639194a6871ddc3f6530d8b52070a981c7e90da61a9a975c2cf06b54b9e7dc817b20c54a862fc83e300fe49ee3f5877507bd496e0498174a1e736442ea8c0aa16f05ac7ff50b5a166086c10c807103ea16a418183c90ca219b2859c5a10cda42c62bf8602a15f00ec0e050a5888636c2850c07f15d542762fc852107c61fac3ba83df07b201fc1b88ad4a133167c0e150798a564a9283bcc431b3601fc5664bb181662ec2818c52b02e940be19e82cf06ad40b62cf902b80620712076c05501d9409e3a1878908f503be077824ca04b01649c747a38daa1e8a3c2c0570f09408619283529f9b00dc0e24f81a69e4c327b9c5ab1ee53dfe14a873909513df62a28184800705ec0014f7b807616a413a81c6894b1e542524f7980720e127bac33d24b13dce01f83888f6f16ac3db448d807a12323dbc0390f6d3dbe13781c68b2f165c1bc4f6d878617aa7b3c24105593c5e2dd85de9e1f167426f92fa9e0703740324d87806201926b7c63b0bc1340631d85d8998711dc660c78d09e1329e2d481c698cb09041a182ac97cb13cc25c4b618ada4b32513c32725091bce04b83fa8dcf04bc07a40b58062014451340418b3e0712001c0410dce1bcc00180b496bf13f42ae437b88de0dea5a1c04f00c92be60268064944f16f42cf81db03b2071c92d81c4941316ac0e34a0786460d4c501c2f7043527b62d581c4932b00c40e0499180a60192496c03300c9100608683290a6249421fdc3fb09ee1002495c6010c911e1611487e08dd34264374478388c2195c07a404980924df22f4c2cf06a510f624f902483fb083c2f481fc86ab0cf41aa4393804e0f4c21e87850f061d5c3ae83928fe3090413b47e78b8e07623f2c0f500411f7e0bd84a316f11f6683e8693211d1f362bb860283fb01b40fe47c1879a1d0a3d0c34106b11e1e2db93548ec714c414f476187a24baa384c5990bb51bd617781748ddf149c24846ed8a520fda084c10901e91ba601393a28dcb0bac15946df806610fe2ce8386816f16e42ef40059ee200140ab8567016e10fc8409083080a408c83e817b17b62d7c0bf83450682340415e8d2c853f0c94928421d868205fa002c5670dca3ddc21f8f6d1ef2127c00280b72106152c6c385631aee4e9451340058ace02dc002802d087e420c10e86df1eda3dec7bc8f770b5a127c02483950ec61e842a58fcd09ae3dd423686910d3a3dfc7c0829f1ee51b7e10e8567016e10fc84186df27161ba42028d770dda1f6425190bc8ddb40ac24e90308dd340a4855909d0f0e05ec6c3939f16c11b7e84190230dbe42c210ec567016e0014016843f210608740a886e51eda3d9c7bd8f6f1ef23ddc2d7804b093e152c1ca875f0ec61d5c3d087531f9a3dd2372c567016e10fc841908120461b7e3ec9084843b08749738f72843b159c05b843f21060874840840517b5087684090770fca1f648124129848603d205bc005087e420c05b876102a6055c2b387f124f61f7c020817b0e12))) (q (q (ReplayFast.packedGroup 6 0x28c00881d50abe15040a48d091b12049ca2642e9a7063642148d3db186e17a4148835b056a0b44a3142918bd2519c19f834f1b1a0bd4148929d032227ac9e98d071782318ca1a831d0a2e0b1c0f78cff199a0f8c2fc810d0fd609dc38e81b104110a462f49467067e0d3c6c6819105ea5144666829113d64f4c08693d902de09dc04685a903890a462f48be305d2364c640831d03de0734a35829121920a340ea805b207151ae0e6910d2192075e2e381d6a8cf17a41a99259056a518e6668d8d28a306340c8831528c6519c4f593d31a0e2f04a1a8517036633fc35985f90fd21fac397871d28a151a603b816ea8cf0634a3183150472519c12d81b317c5519e39787e91b26519628b87a8a8c7198c3328ab902e6360a3dfc1ef0f7d516e333825ca8ab117c07a53db864a516a5dbcb67176e4f6c0f68bb7186e4a3c55d832502e614ac928810d199a361407b85e91a1208e418a82bb0cca097439787e91b6a364aa1ec02f00c950e6506818915714f8e2e88be0976f2d9c0f68bb7186d4f1e19082d106ad4a2e02b81d498f731ec31185e1019e2f8c2e8923e98f74f8c640422783de02cc1134bb79b2617cc5db82d10c4617845f19455199a070c9454bb798f62edc9e35069a0d205ec7e05321a6421fa29f1c6111afd35ce2fa8d72976f2edc1908be3287a33325dbc321064a31ec15a82cf06a22eda5eecf2902d63faa5dbc6230bc24f8c52e8be1176e2f042f985250cc608e438080fb17ba456c26f86090886158a63dc62318f60c94a1c83510bc24f8c52e818d17bd50e63118cc78d760d6a63dcc3718f617d46634c7b98f6331ea2d94351ae93316a1186a698f7516ca31817328ca01dc6c9831d0a420f8c3f587ed0e3a1e9ca188cc728723314a2c8c7a998f31f4a2c8cc6a87314e42169438a8cb05cc0b78175021a14446658cc5198e0c746da8539085a134485a5463849e05cc1e586230c121834a318665248e188c35d5463849e18343118d830cc61aec9235461862a06cc1638260a8bf04340b7545d8b4a0712a2dcabb031a3632a2cc33f24b14d9e18d93670cce1bec3f7942ca8af148435a54558c4617845f185d12299514e3eb8c7ea8a3098412d80f705c205bc03b820ca89f01dca20473780b60752394d09122b6070e2d281c28e4b073414842e98d52364a148c33902ba0ba439487370e4a0a42a26d033039a3202a25c1cd0445512694c825aa32b149c8ca544787be13b42a6544583660824a21c2e104b5510607b816ea87f08e415d825aa87b188c2e882c70bc2441aa1dc513287313442a654378d06454aa1ac095254d50ce2688476a86307bc105542f8366096aa16c5f90a4206eaa15c52107c550a61a682dd04b9509e07b8474a84b0ef41ef54238db21f72990c78d08ed074e0e993208bf717fc2fd8588a8430b0c97941ed83da2d9a2f4c33d0bd128163d387da83db07b45028d34a83f0cac049816f01fe042c03093110e61507622185290ab950660479418a8370b0c1a65419810a0082a0bc24104f5505627f83fca8271e341dd847306de0fe2559c23915650f361e68472a823131c306918ea81f0fe4a06c5a307113dfe3a087ec940b4fac0c794051b1e3dfc9608a050cca494c19a8a010a360c344de82c3141a502e93c86b2a813097439687490699501e36c8790a80b064c6c654038472500633387009eff0cac6c7852b24a204344ee4ab5869a1f1c35a4ab38672130426e84df156a2acc29e81270cf611547bf53ffa6860f629fec3bd07b14f8611c870186324f8214ac3390a7a049c33d817d052a1cdc38053fb89ba158a9fcc5a7070d4fde2959250a7eb03347c94d8f8656363a9f9ca93059a2a129f8c45b01e94fbe37d8790a7d7062c55d53e98ea21f729efc4470ac5363e295925a8e63024c3984291852205ec111473182de086c10a810b27c907b69ef832302ba364c9f58d8d1b1e14949f782b5059e0b446848ccd17c60ce411c81ed27ae0d6464082f70e62361426f85631afe111c6c885e1019e1744308923e83db0b446668663059e342411c8be3056a149418f86a906461ae493e8d910fc61fa42e8873d0e5e1b4c35086a703da4fa412d867b09821cc407b81b11b12361410b821508b2149c1528490a7df0c8c9e3c353067a34249c18d9117c64e9c9e353ed8a7e02cc0be53eb9b260c8c0c68517157605cc0498d8502de03dc0868ccd0632199c35987e90e5e4fa41a982f7067a085468481b10472097a9f4c2b5059e097411c8d08a7cf08549f2c5a5038d4f8e2e89154a7bf4f6c9ef8323251e2aec0b9852b24a203dc0868323205e342466682391b0a364c33383190a3a0aec9f0c25d0e5e1fa435953df86461ae46c88a0f251e364c55d817324a636146ba86610a3a10c42f886af0fd61f2c5f193dd8ba218c29edcd8d0322283a9ecc10d04f54f5e19193aaa7ab116425b53d39a06063454953d18cba09ea149c1cd05254f3e049816ea79b158c08dc44702351e8629287a0a797018406853c9a4b2045417a827aa78f17441609106a78b0ef420753c388760ff29e0c11504f54efe2e886a0a76f015c01053b18ae242c29bec4310f894d6e3308663198942d63f687a70a9942863008097043541de28e87a89b1f2aec04990788907150c6114453868e4d6a08dcded02360c8c6c784530a221564293852b06b6) (ReplayFast.packedGroup 6 0x1fdc0c588029d4f07b474fce9f25060e941d88ebc9d3f3a7c75583ab1d4d4a0e9418ec0a53b15cc2ba80208347168c01981a2a5070e8c76f526f87520ebc74f4f17906621a40c589129ae700c46b94e738b7a16ca71fc63f0bb5385e0b2816706ce00cc0104d8187e64b325cfc3a11d551bae18182f90dd522ce2d18033070d22960d480310041228e12a8b9e8e1702dc25c46eb845a22ca2c8cc2b14da063458540478afe182a012c6eb1cee0094023869d1cc504760f08e3e808f1bac73b88a3004a011c6c083b10766399c3748e6e808f00943758e7711461c2c724804707624a0a023c8a50b5e011c260830305e213ec28486911d0e16442eb86230d2e3a0c2d0864f26fe19b408e8271092208541c086088b231f0c3ab8590914b0784937470b9cee4e2c3488e868b2300cc0178e670ea6385a012c6eb1cee00942c88e6b006602e605c8e668b23164401286eb1cee00c471f81e1258e39222c8c6eb1cee00946f78d8102c200cc0178e671c2e0ebc0b585911bfa0354031898c8b23229473740478b1e1644733803f1c7d009673980250dd639dc45186e91cce059c0b2804700420da473580b9874a3602023c8a3004a1ba473383f30dd639dc6f781a9035638fc72481e11b020e9473592d5271e0a047138e7f1bfa035402380b88dd3168c0d1c3eb070d00963758e771bde228c181816505e2059c7378f17004206a40d585750b06085471f8e49004a16442d781e10dd24a7498e85d70f861c2c0d1940d090e121470b82591d054c762ba83a9071239ac24293371d061a2c743529d8dd639dc2e78d808dd339bc6f7850d09f6399c1fc83af0dd2188c3034f179cde1bac73b8def0a1a13ec1b38e6707f20ebc1e989288dd73c5c1f986eaa5134d641f9c16502ce0fca78bc8a32512228c0198e670b32058c7378f171cd64a661d081eca51f15dc30552898c8217826c1c5990e1f19042ec46eb914616ce2cc85de817316cc033822103a21c3c37580b908124b3473548a39146360c941c0331ccd360e6f78e7b1146360c102926f806238fa6c1c4fb0a1a0dbc1ff8def1cf60f5c45182f10606086c0b08a71005e05ac70b4d8182c607b2680c5bd03b1228e1788303043635cc45148b382ce058c06848a39a020bc4181821b0a1a059417c84fb02ce058c73d8def1cfe38fc459820507fe0d9c01081ab045a3924451822101a237f2680c2f10606086c286816509f6059c73d8def1b0238fc10288b307fa0ffc1b38021035639242be8575111607846808e76916738fc102816502ce22cc1eb8e6706ce00842ba83869b030bc4181821b1ae705940b381c5035215cc01048b382ca059c45988b500412296070929e914705940b388a511460082520c19b148135c62d185a1091d34b60fb82309a0f0d9c1b583f699ff1454a124145868a15140a2818299970d14099817e8f33151409a81808dab103436a8798986b151409a818298670d140a1817e982b141427f84b89543136c5504be18a722d724c9c993031a26aa520c19703222902558c6a915612ede2f383c88523148493d942c83db0a445b381ed280a34d25d1c30f28612ae694c826095671fa439794609417016425f4233882a34b2117c23305ee08ba4e4c10f26c926f6194945e87c7145485a83e283db0a445b389bd052207b469a42e988aa1d0a0f6cb67031e283c55d852b157227ac6c48a6f199a0ba45d18d930cc607b44e4810f282236120f6c1ed16ce29bc6c98c37061e2e8c19a84df1566282a5d1ca6f25052ae65b3833514de07b49448447088630dc6668d911aea0c3c2fa87c91b252ac67bf86b49543043c248446788ce1d0a4e4c30d16ce063c19a8a6f0a560a440f68171005a037407181c1139200145058c3503662f82339c4470d790ba61488b670ce60ba4537c52b1af919ce14886731a692836331831d0be61ac43f487eb0e5e1c74a224673856a07b43398a0d14de364c505c1ed186e2d9c19a834d199a1d2492f8db50a562d9c0c78663285a2ac45058d81154235c2558ca0f0a56111c558855d09fa36140878493092205c401c85a7012a0e1a558c4df1b0929be9f58b66941b07b43398b67031e0cd40c58ab105060ad414889c927e629bc9378ab89393188c33989c927c628346658c35069a1d343a587cb0da62e8c99684c109be33fc3534ba38822110c6b986309393188c339834d0e921d2c92f86d3176e2e8c60a89c90ba21ea433186a70a4213046198c6388864cb25dbc52b0c4619cc2f98ab30d62043c26f865d02e24cb424a931d082217cc1a687490e9a497c3e586b10c621a5c8a14ab38be60d343a4925f26b61ac2558c29105a52a860878a85812a05c2500c6bd0abd27ae2a084dd0ab927762fc87c885d30ba44dec18b1a690ba69f58aa085232d9c0f68bb705220ba418583250642364435c8c63056a0b3c6839439137a277454286630ac611045588189139227ac5598a00956329bc5498ab1156706cc11c944928592a164ee82b51566062450749dd950a06244ee4d07888e2f0267fc6630cca360a631cb6703da2edc6c89383052126f64de818914b90ba60f68b67176e0a441748d910d72111c9c18bc182ae158a395c7350e550ba61748bc095672acc5494bc1a51e2aea174cbe303da2d9c5db82910a56494417482cf1b221ae49d581550ac6111c08590790882)) (q (ReplayFast.packedGroup 6 0x143a76fc6111b813b4e01682149d9b01443f34ec9846208ac2e18ec780a2076a760d145228218948a14ebd83ae4ad40ea805b09753ae618986b29d5704d40ac4ea7822a09f2751c2cd04693a7e30082189d0f173c3534e7f829e060a73bc5cf0c6139ce215837107b939be08a82431cc1389e0d78e269cd713cca0a4e6782624e4a731c2f527a1398609593f09cbb107c1c7840c9cb72d0c0ac4e5789b6116499c4e3d8baa07aa063c0c71c793806a1593431c0139560d882769ca30a4c39d87ee8f0306140358e088e9f1e043a74e4d8cd609ea724c2c9057e2f12700c5210bf23802721c333066a2c9a71fc2bf169138f606280209c7304040104e3384f209ec01d81c49c631f2c3a64e2d8a42149455f4e2784860082712c0671aa5385e116823100ae076a708c17524a200d43444e0b8ae215b434341bf837e0862704c183030a01540654bdba1de2f6c90946558caa1622703c05103a9098e1318308914b14bc4524e0180fa1064a124def8bf237ba04ec32b013a086a6fec71d174537ee2f8843124e237da6fcc50507ed37de2f894569bdf01f4105471f8eee1c7a67fc10d065205da550c32924a11c0e19c87028e1321e4a0f439387420e4a0eec5132865017e02f81dc8b6316c43844a0d88b22a821bdc41519fd08fe1638a0c82bf00a41bd406982be01a20d3c1a7047d165e02993d2805700ac2cb4d81863a50b26bdc32b24b535ce1a093448f930c4c3e44b9fa4f24bb25a3d1910d161a4c348918e95ef0c940b949ed807e27b236dc03f0db526a61a08c3492a7510c103491d8a86137c2af4911a5b20a9410a48a5a4a205d403592be90f3024c4de40fd812a2722033c32902e5008e033802301f921ce2a186b90ac1219e0998345055120de0c281ec8dd708b4118806b276d0fc61898db487cf14c40ba429987ce0fc4287429785320b7414b41dd8b920e7c2a281dd03051b5629d84550daa129a30ec5a5042207122d9c5a126a507462ad86ba823b18740e840b9831634f2025c04b00a64a746c0404b809639ec0b180b9023a009415281ed0b6349bc75c83a51d45047605c804b023a0be40288303009a08ac0b18e6b1cde37f41d489528173012c73d81a3017239aa025ce770bc239ec32086330b6616f42dc804b004a01340278e871c4d012e2d985bd1cf618cc320811d054a012c0038061106d012e3758e6b1cde39fc7248e671bfa012c1d085b08b6716cc73d483782c2059c04f860101411f462c78378823b047473d43f3806e0fca2ccc5991c7d1e1e3148d7a8e1717540f64709973e3b3211ac13b02b1047611a8e63023a018411a82ff05f2229402882a9009a001c17883531c4e37f40b1817b0e1237bc06c870b1cdd1c264d582bd13510fce2d2821303890476012802d1bf20fcc6b982f9046a0bc41a981650a0613ec0b381630f0e00840d5811d00ca4f4c2ee87090c7e18cc2b092d710ce39ac3e8891108123b4a3c3c02505f208d4178835302c2058c1b487871d56038c0f68e6b106e0e3c78b483990d2062c419483782c213ec439883713d620be417818b032620e2417c82f031a247241bc83703162462439c4fb02c621e44f588728f0f05840b18786914b05940b3804f004a00b46b988a5023a06ac70b802106d2058c0a68ea6914b013c012802d1bf20fcc2ef487982c2058c37bc85b1042066443c42358a0614240b18157029608d437b81ab26ae385c25c8e73256e3a9a3c3c78710b6065441047878312063c417470b87de4c4a37bc14b02ae140c28486f70f0e16643858a1e8f0f08d437b8369114a047237bc2350dee4a7c384c0dd00491bde11a86f70b32052c281850902ae12dc18182f905fe058c05b82b30f0e018c1f992890e1218cc1158df7168e394472b93db1c991e1e70480648def052c281850902ae12dc11a816502ce058c3c381ed1d3e068c96e80051c863b7c1d38e54846b052c0ab8163009a0144029823503da2bdc37b8e311c660e9c71646f782ae052c026805100a608d4030800702a213ec2848af71d3e1bdca06835d09251e1e0b18e5b1ca2395c1d581ec846b140c28484b706060be417f81630b321e1c05b8235056637dc5a38e611bf6394472e84090fbd2d1e5a38e011d923b1c75e8221051e12846334b478a06143427d850902c6381c77a8e0b051e128c0bd8b469c0f058c3718e071c22127c1478d208dc7088420486e3164137de281830305f208d428484b71c6637dc7128e2d1c7238f424e8221250535ce1098d72973f2e7c760529d800e382601680249bf305940b3929c8def1bdc0b18e551bf24f8c7218e509bf338240f08dfa8def140c28684fb0a12058c84186f71bf24f8e202817b01b226ba76fcedf03c2395a72ace5503c23b32743c5030242142425f82f9060608ac7378dfd1cd6392473f8e87122208842518c88823b39dc08e8e48a7b70e8c0f64e439d82078472153d986060bc40b081670142029401b8216a7a7038c9adc02d00c94c760ab827a914b05940b388a484df09bc24952d5800e0342963c18d169d38165e98a6503162bfa5edc1e121052ebe292831f0d692bde0d1805302ae3a7a4a9cbdb175e02cc57b4911880e1014763486790ce24440c989528fa3143428184fb0a12381470584031c0103f63e880fca50710246444def804a37bc06a804d1bf93aae0b081630fe6) (q (ReplayFast.packedGroup 6 0x9f297cc5a125f2182a719ce330af219aaa9ac59b0b3e09e2a99c5170a26355a833c67b20cd54c626584d1170109a61938268928714542898942aa5f132c2688dce9deb090c77a40478ae2011a77ac301048a3bd2a96c53107ed54ae24884930cd20e1aa94c387001a1622698c4d51a61549e04880208213090c08455258b4a40aa373c2430dcd4a3e2b6928eaa4727b42488275091d5486193827aaa37546c0c981991471547e28b85190a262b5aa8ec6610521546ea8d8af49c7300d471c52c7aa3a4b1c551551d83260664522551b831a296aa8cc5a30705545e0178e38aa2b090c13f54fba9f60b2415f8af2aa2704b49375511804a143a53cc311061e0c4c53c550f93ee19844fe550d80a6361a135c03115f1098e1358262aa17132c2688d509483090c52054538cc2514a520c10101e9264e2cf80b6931729044c981990326262aa84c5170a2a2dcaa83c42707c554161109144aa0715e42b6866aaa03175435343e7812a0f9aa08c1ef0cc217e4a0854ff9e4e081484254fda9fa26ec0c88af4a9fb064c0cd89a0a9f72bd41608b40961b2c342698b109a5f13542688d2e85270cdc14954f98a2e14542898da4a83f13d407a464f84f6193c726d41f1c990a462fc831d052153de2978d7aa9eb004c003811ea9e714f4093817c8ce316142b986708e570cd45cb425d8e56097279bcf3702d63fda254c4a90f5108960f78224a9e327b40e1866f07f550b60be812128593fe60b58ff8a9df06cc4e654ed831e2ce2a71cbd3031e2bfaa62c60d19d24592a48c66f215e05baa40c5a90cd933a6a4094c519d1520633194e2941b14bc50654438a5e12429f5c099021605ba9dbc00928854df60a58182a4c3002400380c88cab49d432a850e9dbb09341844e5184aa094c7f64def95ca06546b14ab18cae0932394c2bb233d0d5e6f480d31bd60d5c6b28195031e0c4c5738b970e52494c9608daf1baa10c429085f126fa3b7c64f8347186a37042278ddf077a14ec76e845515611ca61ab8d65032a2b9c6f58c591b8238046d784010e510d5e6f58de906ae37bc9298daf086214842f88e51180e1abc93093dc9bdf0d5c6f58de918b217cc57b8dd50a3a39446f781ef193e0cfc9e38c07047e33aa728caf70cc237526f7cdeb1bde4faca0843579bd62b9c0c48b97068226a49e38ceb29da0c8c9eb902f06ae327c6038d25276e0ad411c949129023942a76cae703122e5c1a093c719d631646f48deb047e301a9afc31726bd53ae0d98bd2a6bf147c9af4a4d82b6057452654db8a62042ca6d54e986260adc83b87c78f8e4bcaa73cb27031229faa72c5d11bf51ca66758c0718b206cc6f487291bd5538e3308cdc8e5317cc39446b18be61ac2a70c22121ad537e186825c8f5b04843d654dd8be61f22a6dc09b02e1536618986b4a9af117c07a83010a1d4bde2e292f6a9ab11541b88472a96315b4a5854d386723492366c1ef062a1b32a68c5210f511ac633186b0813b180404e534b8af24d2aa67c72d04b9486e90d90b3244553360a68182a997169430154c98cf6131c351542d85c208dca168222a98f006400980caa5734ae49918492a98b19946e954c3866e4e32329c6530cd9196632c845f04995276a61949d1971530e16282bb19f1530611c825aa97f18dc10c54bd88c2196aa5dcc350d0952e6355824b061152de35d93d6a96b0c646fb54b3a52641daa58c56f0c4152be01680a0a95b091c15654ab868252a61918358a94f0cc469254a585de08b2a51c0fb0cca0972a50c5bb0b11527e17682aca93b0afc65553b7a76e327a128c251040d4646099935c90cf332c099919110cd526e10a94998b4a524aa4bc217006e52562cf81c6a92700c40e35491a4fa33aaa2dc0fb28b5500629280fb2801523e2b6866c941300fc504548da4ee096aa45c59b0cd9522602680caa90f086c10b8037194d521627f83f8a9073494a40c67b1bbd51fe33d914884170c3c105422d846208b402b92fc8147004400380a2a8fb1a148d0547b803a003c04f547986523f32a31d463006209da7e6c10d1f9a26f29a1c3dd268650aaa3bc321261d12a627284a8a8eb07dc0458e448407080c35854738b3e166c13e54719a92380469e546f8e761f72a36c1ad035608b2a35c31d0be61ef4998d3310d61519e884907d040a3c7aa31c277283e0712a2fd3310419515e02692fca8a315dc3024143828604f4010544da892016c1154f39a89a3ce434c8f5aa89b1a3c3458f36a89308c411594458b86076aa21c007019550e66928c07039a327a704c0091c1150ce1a08780a863193c2f1866a851b0a34351542d83960aa27e6d41f1f9a09daa12c7e31b69507e13b85a904f535e620c842b1af150563b8878b07b613bc2395411863a082c99881ba9bdf37bc6f5540584f2169471953f3863a36d29f5c077254d3e3e7c782051ee137be6f78daea7c707bc103402b87a200aa9edc52d07ed37be18e8d81266237ba9e8c5c50d054ede19b8d24a72719ec22a84c7024e12a29abc34124b14d4e0f290d0a323464415652dda4de1f9c15652b789e6124294fc50709f2124294ec04d00a208aa0e9c13703a509a617e8269042d4a262bd85810c314a0e27f808900e949be12082a8a4b7060c02a8184822f0c9c08b809902dd46462e3805703b143be2dc86829e2f013498d4ef588c6) (ReplayFast.packedGroup 6 0x57c201858d004611b42d687871dd116b635694ca8b1b163473483f30b5a0f4c6f845ad880601240c380231ad9163602481871cd219240afc59f08061ab40af86031cfa11b61e886271b35057e0118d6d07a20f4c73e83f302bd0de6022840527710746774856922b1009e013837882bf18fc6fa40499c3613040d28e1b0982074427c8507091e01247568eed02be1a6c74a415f88da1654260838d0046140428381511c3a057c3ad86f1029612dc71b849f26da198c6e640499c36008c2d6858d1c563ac470f80491c76052c7158e2f1c35387e011875f0eae057c70f81511c5f1a7474c4e2b8d2e386a714d4491c0d386e70c8e74834b16a40d24e198046380e28082fb1be70534ab54bc380462f8a387c03b1edd165e70c8f7b1d0906963558f7b034909be6bf86111b2107462f086451d15069694f866a81cf156c07341878a1613e41fc83f307ed039e32286ba8047165c018802301ce525450481a51d8655fc028804f1c5e394c0268e030a020bec180806102ae061c74741a581ce282401894951cd20e9473c40e78b2e039c7364187830e0ad40f18287055226e457980af1785039e01182fb009e014418080e707560e940d282b505521c3c13782f3060238d40e88e2a8e1f0bcc1808e591c9e07460a981d084df0a1c0f18bc8834b0bcc18081a502ae054c74681d18c3e09ea0d2c59709f2141cabf8e931ee60d7413740e780460bec0268501009e061c0288597060a0c04283822b01ce39e42dc85b7056612fc7408dff1c961b8c71440e78046005c35686ab035216242cf8e78804700c42cb830505e6008c1b385730af607140e380e727a6086c0d2957f0e1e3b8476183a31d5906961b3857b01ce0bcc180958f03a24cfc77781a5074a39b20d2c3671cd1039e17983011d4a5604ac7933f00873b0c75683a11d9d008e0188065060a142c17983010046010c0738ea92b2a2822073c0310b2e142c18280650046010c7388e69074239b2021d3d301c201d2011c03100ca165c18282f305f60c0428381a90042039cac28ea927a60384ac8824f2a2e03d40a5812d28c6512410d8e07034639d475f8e531be6380c7508e1b034a010c1af846f00453afe1d18e689d5300c40328597060a142c17984f91d4a27b496c809721420ff42f085ed1d523afc75d83ab1d9d3afe1d983a71d853aa675f8ee1075255ba752cea51d523afc1d08eca9d530eb41d18eba9d4b3a8475283a71d51165e01880532a1a0da4182850b035255c42cb80e100ea0084ac886e70acd564618282f30382071c2d2821aab0b05340a980f4aae35644ac695992ae2055c99b9584ab335634a5083690d5a142c18382f30a0213e41808507035216ac50484bd25ee0454aca849306ba4834acbc3b31ce9565630f958eab27055c73a403f807e27b2ac8c0532b1a2d841d883af03520da4182850b0602141c018950d038a39d40a6815301ea0084a0c807501c239c2ac7c15326392d860298b60ab1b39e4a50c1a90b3e5282969c6ab0b8a4b4aaa4c6ad0d560da4aa4548185e60bec9e8c55b06a61afa9bcc6ab26f112b635584ac8dd31aac9e844ad8b8a12b4340403f807e0c1417986e88f6f1aac13894808dd31edc374821aa9431ab4355836929410de61eb8378890b1214335558b85e60bec1a986bca1df1aac8775571ab163aa41d78eca9d273a4c1d58e8e9d3755c474d86991df555c63499570ab170ec41d98ea4ab133b6cac3c6931d21561675995838d263a32ac0d58107520ebc75055819d760e94752557faafe0e941d58ea8aaff3afc1d88ea0aafb110c1c3557b8b8a0a02abcc50105f655aaabbc56d0d0155d635686ab03520d9c2d58588aae7087c31055718d163a62ab7cee303463b2a2c6c58f0b1a3ac2519c447088202945194f3180a2361a519c63d1e61285e2d39264942b285c51985f91429285e2fa85f3142d55b6192816e84cf099c077411d8b5e0472ab5c18303d955a62a194fd8682060aa71d4fd29c6270aab3d14b22620e8c890530b812a0fea2dac5b52615559684191891fe709647f9556380a20aa26d1c52d07fd312e62585f91b45491e2a093d4a39f473c92354f5a9ea50f29add54b26b548c602881d8a39f48c423691ce975317d45d44b9f861a17cc5cf52658a4e136493253778a4a15349558c7e9ae335c430186ad26ed55862e882c10d4d557e1688cc6a783090416693c0aabb1f5c75c42d989a2198429086a908aa14d4a1d87af0f621e2c92f84730d661abc16c83cf0e85556e19185e8aab314644cf54f3856e0d32990d0770cce4c828c8c2cf23214e4e29e93929af310bc6bc41d18c860742a5ec33929e539860818e609c5b145c716491d8a4e2472125c24b297951b6181804b0bda0bc410d49dd863a2772375d46d0dd5254e18a89528e630cac39854b982ca52e2aabc333066231aaa82c279091a09da7c5cf8b2a0a433aaaac31d0d65554e17582ac92c3258449a84c31265258626484cf12c11b9e08086e6aaa314e429a8b90aa9f50ac4e3554d86920c22aa5c011000e027aaa4c5c90b1117ae15384b483f707ec2f555478ada0e7aaa1c1a92a853d36808816b1e99042622d8108aa8b0db42c2857b0d0612faaa1c1ad042d55062d2860aaa7f3dcc1fd553d9432109c507553b8bda012a373c45f0dcd54e62308e4caa6f4b641c186cb0b4e))))) (q (q (q (ReplayFast.packedGroup 6 0x212e412818d1095200e0cb8199100538ae484867b12e937360008216916b22d44c4494780020c1417982169247207c0c8888890b738ac42d48158b0215cc1b3947b0c0a0fea12cc259102a10bc4a347f78a6237323f9c7f70fe6064441047f7831a1fda12cc42d04b124661898df690b7200c0c8885a8c33186448c490f921e064c432490b9106064c491483b90fa063441d46198c32242a3fbc1970fed38be3ba87b288170e3c2054e2b8336064c3fb4e2189c216d20d2ce2110be219442881a51105388e2a6909d0f61252e28b85151295388629b853910d1387e1b3836d0a5a125a489c9130836242a70ec5730b0a19b4033866a9c37105c1de927a9c33198422792189c2b0da42a28135028a5512702c51f1bff19949394df5836641f26f8c36b06ce14c42228dcd812a0fe21ffc5810ae60dac1b38531012a0ffc6bd86049b3b15cc2c2866c86ab0b2c1aa4d9b8a5e125a41ac32110692a162988a8487bb37dc2f887eb0eea0f726c5c28f22fd300e330896897bf0b040e690de92d30c4ca054917863249e483b48df8cc2237a41ac241059609ea404c241059610e619e82a885e310541f14259887220220b1c7b704b249d44b4815306ce3ad4178816105fe058c1b6827b1c42125c1688471106a245c0c5886e92d3096493a83671d6a0db40a98e21092e11c44b488df8cc6237a12cc30105e600043db8bc317be000472383671d6e0db4711849704b12f7e0008e4702aa3a7412a88f2978709fc0aa827892630dac1b68eff1e02143a476c81f032a211a45fc017001e4c4c01248b5929e50ac464482f931220bc4a385f9117d20be2f885f311691f4611c9400853b0a7489247c38a8212da3dbc5b512791e1e1a08f7c8ec344a484082051e451d7617b82148e1f043ca2146f7aab64b0a364c01700c916d636485b50e1e1b243b083ab0b6a0d9c88b86f70eb91d861b385b506d24442387c68d0e1d16d63ae86c907460ec41d6857b0ae60da489185b5224d1d6e1b3875a8ebb0da41b395668eb71d6c1d183ab23991d6e1b48367235e0ec48fc47558a8614ac2af470f86d20d9c38791a70766468a387c3ab074e46ca37bc57b0ae616d2378c34718691b4627992508d930da41b3868d224a45041d291148d1b15ec2b985de8c330e3c48945d992d21994476425988e2096446f45d7868e06122e1c5291a0d16de201895e8b6b19142ec45af8a4a4ffc5d745ad868e060a2d5c66126ed16a68db855b23a5165e2ab855124e9164e29b89308057100c015437d88e20df214ed149094640f214dc29d053515de2b685770c0d163e22c92b727a9162e19293aa8a170c742f985170d69121e24194ba804f164c01343798baa173c580437789224fe42494307a2f61a548fb4271a5b2025c4f6422b845609c418383b320ae05ec7d54307a0aa05ec7d44271874e0ea4973422b845605ec7da8fb307563e9a115d05f20a60eac82e41d19f6605ec82e41a589aa0f8a0c3c5270ab9057ea8d8e04809344d40f29102807f20bc37b402b87423e0401540238046300c2e78bde804717442ea8d8a80033864011803f1d960004aba8a0902be3a441388ed90d2e1a34024415f8d2a1a74024cedb0b723b3a022c6d10abd00fe01f80008047000450482f306020124011861f090e4c72011c04500460476732869d1ce9011602480010b5613e4283835d008901267b98000806f39b4744849d1ce9008eac68023000255d450489ed25b23dcc01b811505e61404180850704f6187c73c85b90bc212d430081d11d2e1a54771403780023dcc96c85ab0a0e0d74387815726e9008e00089ed0bda0c14179821b009239b400089ed0bda0c14179821b006e008c2028dfe8047008c6bf4049800227b4a86809725b1011638784928003011400094a11cd9000600080451cd900060008e791c320da40248411030e1aac0d481a5023a1a5c3488ef31df616b40af85c50bf504761b486ad0a160c1c28084f903523b8c77285a50d164bdc7734001804608ac0008eeb0a020bec08e40018046140417d80011d5e0476812883680030bec18080010932047499b814d02ae0ab208ec1a9000255242d48e850d2e39d2000c04907a20da4208818700461ab435581a91d0217042c485a90002397c08e86971cb1047672f84f90a0e054c70a84970d91000600081e31d0a399434b9592800316bc2e0862b0b161ab42eb87c30eae1d840009573023908ae02486270c1e17b420881871cd219241e88db0809301240228e6d0046140417d950d01c220da024c0451d7652847678049008a3aeca508ecf06d21ab428583070a0213e40d485a925ee1edcac4415f8d5a5502024ced90d161a5c76d84ad1d95011602280491ce10116356815f008a16dc30c86391d1501160af8e69008a0f4c115837707e618d46fa43779cd201141e88e7c845716d411540458092061c02285ad02be0c14179822b0b6a01dc10d8031252a0712115c6ad060a0bec30c80cf0b8608aa022ce79008a39a402481870046163c2da8dff080a0de46ce875f0eae1f441bb80290cc2165a2dacdf1006f00dc236c04d1e0501160af8e69178611b4022458d8b861882022c623008a008c3558e7d1cf237fc2c980270f0a1d54725875d03c616d4732849b06ba4b14982446d82be18d47454045808a101406b839282bf3a0402481871cd2) (ReplayFast.packedGroup 6 0xfc2bd85e906da0cfc0f88e1686db15ec2c281a5064617a4341836706da18cc1a089a906a649647158d9d26fa13cc8b185d9092e123a319c633034a005c00e87f901a2024cab680e50c86054450347f9908e165c71b897e8d93208405988328d6b065c415468d85963d9a30cc88f0cc6227a040c0810c0f244c0ef9352834b003c0d286c88bbb1fe40cb88248b870b3c09982ae8b6b165c3f9897e8b270d043f9436b8a2e0da63d484cb216906960d285810ae6181400781c506d216d44588893127224dc2f9908903da06cc1a0925911ad0da60d283690822165c4bf84c106d622c449c8593126e145c85a850a86d715cc2bd81a50bba1604302859712fe0daca1a85c31076212c2e9883f2299170e1b480e1029a08721b5c1a506d2165c22441a58ae60da4208859712fe16142228805129606944d4890b0f62497c2e185b509b619ac1b545c3916224a4a15893886d715cc00781c506d618621fac157029612ea0d2c59712fe0da422288050822038449e83f50b6a2bdc0a6821d034a063442343f592fe13844b085b5116224a41f1893886d70c843ad8bc286d324f42da860706d60da440a81530ec50da6303836b0d1a0374a1a85b50af615cc00781c50bba05341fa815706d2170c841468d86ce21441fd43698b2e25fc01f8369043a20ec42585d3242247642048fb48b87012444a43f58b2e25fc20d843312ad0dae01f836b0d1a19221b5c8bf127a16d42cb897f0c0e20a420d836b07ea256a1b5c59712fe0dac1b383f909e620cc0c68869029a53f21fac8bf0bda165c4bf85170d6a1fb436b893d1052106c02586070b8601dc1fa883124e922de19e949f0bd120c62cb897f0a2e22fc49e85b50c0e15cc2c288b710660c740b6818d01ee21a41a0854524b220c427048298bda012c45f893d0b6a13042cb897f0c0e170c41483f524ea14cc4c48517216a1ad2414c8bf127a16d4260859712fe181c1b5836707f21444402854d0f62497c4c486b58d6a2ebc18e8828917f181c49e83250a6222fc2da482f864a17a2303c59712fe216c2bd85730bbe16042b988c9105e181a464d1371192253c2fc898891bf081489b482f807e16042b9860b0c91170e3db82f305f616de0ab83528b2f00fc2c0857306d21edc31986b90aae15442ad85970c0a170c4178e7b24ea3b1477885b71da1165e2cb83230f6e18cc2ad85510aae1ae447685ed009649d446f958a91db24cc2e193d911da49d22cbc3230f6e18cc2a885570d7216042b98933012e180c476859705f2237c1a948ed860a373246fc1570f6d18ce3db85b182ae0d6a0b1c2cf270500fe4c4893d007e25fc3db84df0b6229bc338852b11be18cc2a781631261237e2d8803f12fe14ac0b087b70b2e0bcc45fc15324a118ce01f897f0f6e137c2d88a6f0ce20da41b388df23a6488c1d092008b6300fc4bf87b7251215ec2b985850b6211042e186350c66137426f866b0d02055c34548318cda387a2d8c5b110624a2401f897f0d721edc22385550a9e22fc93a82fb05e60d62418d289007e25fc2d886b90b0215ec2b9862127ae182c2ef864c8b63249c4768831126a00fc4bf87b703da4a24223857b0ae60da41b385df0b6244fc2cb95811d9d20c64768831126b00fc4bf85810af6114c3104933802e009493a82f3060a000410a4839929e24f4209895e906307b441c84131062062c4324913a1920784883490f86e216a2485c54d03da13042da48b5859e0e623adc2f524b100fe485893d124e4a2401f894f0b6a1d6c0ab835b0c7222d2485c5810af6064c0cd8889103e18841a380c302fe05343db485b90b6253a45ac36906ce109c441d13522260e94891485b882a257a3adc75b100b14dc4af475ba51200fc42d8927100a18f44a5863b0eb61ec492f819b0332207c423887911691d6e208854d0eb624f242fc4f3097d216e402832110b50d56190835490b74a2431e85810af64eac3104805a51218ec31e88050ae61614336800f06b6071c16788571312198c47948578af6005c0ed836906ce490c8e9920121f6431c1d281e111252016944863d007e249c2b985850cda10440c987f71006201442f8e15127224a449982d9126920162b985850cda151c1b385b509c23854485890f10ae21bc331837123a5200e1b3836d021e366a3fbc199108d18664c488f320ee25ba01fc7f725120dac1b3803f0c3254b431a913e8c3300fc9448df10b0215ec31e86210b16216c1a3881f06d2066c61a8619226100fe2a39289108e065c441803f088a1fcc40188051352388201fc7f7108e244c4418017001e0d9c68383fb007e0192489c9132511220e3fb92891106244e31a8637227d220e944836b06ce4f6c6d184450c7a1fcc40194ab28f51fde1b5836708221fdc1fb93db2a5a0fec4238913007f13cc0c680770a8e16042bd8621110600fc2ebc0c30bad220e19f94591c76220c437885729664d7a71dc0c30309244e40f8197108d1fde48984111c761fdc4234e3b903e108c4af4913832e207c94486351c6e06642c0857b0c42030c1a3817f1226052c1ad4e37831a22223fbc36b06ce1fda345ce370d164914347919a8d171a2c34c91a09c6f467c92686932485176646f85d890a316042b98604907f21440c688290be620fa428c8510be6220a6d1c36b06ce368a24bc155092d38d644181911031)) (q (ReplayFast.packedGroup 6 0x7e006801f0a4e14ac08f4439835606bc21c48578afa005496684ba90a3229c33188c0909714e429f8dc0908f23a43328964907f0bac154483b8cc2237241cc417278920ce03e807b14f520c650a89cb139e17c44e845ab89a216aa050c011000e0282416c127057619ec19c8cae90330044003881890570904166827a90530e3c9d448258d52147439f4821868e4d1240fc347018605fa007c347001d20662a1858d017e060240ad077255650ea402c59b2559200e1e68742806b0c942959031006a49423ffc18524b6162201ad569006a35ca007c543268a003c0c147f985160a1c86a47f7a08e0a2481947f3913222ec0d988e0806b01ac01a800e8fcb06143dbc2eb02e91c264f6952507f51bde02c92ce8db70fec36d90828dd7115429a84a68dd315049ca45e78a52110c2b040ed825a04dc1ff406f8bce01bc1e4400f801e03b2364c00f2a511ad60078e268bf7003c71c4143801e050a2c6c00f1ccd031e00780c68b13003c45244ad801e1baa242c00f0bf5101600792bc8807003c95f4301801e506217dc00f0e110bce0078fd08453003c988411d801e1622010c00f0041017602e8fbb080a47a202ec403080e3ea2021c6bb06ad00de0708af880573a2c01b802b023a08a425694810086017402182fb06020aa496982f3090a163476d83af1d6516362c683af2b0d1636242958285e7010c17d830105524b4c74d404386020bcc2e680430c3e1aac17d8353029a1afc1548e9b0d061a142b6933d25f508a611484ad9c060472114c2291d1600dc015811d05e60bec9e885cd2692010cac582f305f60d4c35f80330d6a1ab42c642299d1600dc08e802b0a020beca408df30b9a4d2402180332b160bcc17d83530d7e12b411486b58c92137ca0644ad85f60bcc1a986bf05f60c04256814d055a13749bc4671801e053401987e48c671154302c51d2641176601983848b871f9c15681d4823b00dc08e802a89f34d5425b42a18c1a4c8c24840e795f20012015ce8b006e39e4015814d0b8500ae745803705f60bcc1a984f905f63a2c01b82f306a61afc7878e8b05f600dc17983530d7a4dcc07385bd0055039e745803705f60bcc1a986bd26e61aac35f830101ce0ab426e868081cf3b1c015c6390c7e039c01582a08b870bec179835309f3140427c86bd0d7e19142ae402b805639b22cbc5bd1d8d0b2e31f8604806f00dc1658e788b23052c0ab84b8895b014418282fb1c510b2e2568e8b0b22165cac983ab07621a4434b8e6d1cd23a2474286e905964c8a2cbc6bf0ab639d41d586911cda4d5474444ad8b2200dc73c8037095a565c73844ad9ce2165c1d784ac890b1aac2d38484895b39a4256861f2609010eac080428b2f39e473883a91cd9164628082fb029655aa2c2c0511a0100de9b980368af719142f0403782ae00da015ce4b1ce239f4740802b1cd10a860008e40806f3a2c15080371cd915ce6dd8c990c22378a137c26f190100de2f086390c8a141c28084b51cea00dc7388e81074e100c6bb42a18a02141c8778573054212dc73690ef054216e4abc80e726b239a41d08e708ae71aac2dc8680892f0bf4177827686cf0d9c2c88a7503162c521ffc00f010e549a1ebc00f011a4cca1b6c36d07ae3d2c1e88f3e87af0f541eb91b086db481c7aa83d3237902e69638b6f01722afa1b3c367031a064c536436794760664585403f859a319200ec30d2835003e2bd858507fe058401f801d0f6e13742958a6f0ce21a0400784830a8638ac93a85d91df5003e0078889031e00740f683ff007e29bc33887b706ce207c4b788f306da19944a78839121d0076007897f0326222470a897507fe00fc00e84c312dd00761ff803f092e0db44a1880510b615343d8925f07fe00fc00e800e892f003c0cd881e87ff0ffc4bf87b70982137c26e800f108e25bc0c58889090624247158989057e514a1ffc7f7001d0db66f883fe84b3030c66541a58f1a1dca01fc0670ae616143368802803b25bc1f88988802f15142eb400f924e125c2cb897f001e0db40d2883b11a2096401f8017003a03443198f90834b06941b685970b031aeca5542598b2e25fc46885c302f20634364800f84b20db40d285810ae6003a2e1c0ab0b862222346c31f02d9170e0d2859386460d0410e814b06a5003e04994350c0606942b9800f140e086416881c684b3207c2cb897f0b26064457b825909e635f42cb836d0ce20694191857b0ae6003c2ec86bb205e176c0e3885684b3069437b925315ee0db42cb897f1c3a09641a089a90b861ad40c189610d7648dc0a7835a84b30db42c085730c06165c4bf82591c6a21bc432887d0be238622dac33d0d19164e0d2803f0b261bdc2ee45938b2615ec00b81d90b6a170e33a89a90b8638aa2c9c6f70b251c8e2e891528def069401f857b0dee0cfc0f888b51c2d1bde0d2857b002e1bda2c9c59712fe164c3f986b58af616144d486808c6718444af46199f2e53848b045dd867e1c8a2c9c59712fe164c1b6859712fe15ec2b9800f24b2071c2ed90d5211e454c0f085dc86db06942cb897f0af6005c2c2836d092e18cc34192c30ff20d044d492591c5636748b185d90c324b043ff86b521aa065c0e6882c8fff206433187fe8ff3165c4bf836d124518ceaad81a4892f0694191803f0af6005c19f87230bd2076a1b6c1a50646) (q (ReplayFast.packedGroup 6 0x3f404a940f0fed006e266849b003e06a400d8d9f16ea0e3c0c7818b14322b146c78d7d187a3354031856703822fac0d990aa8037133424d801b16fe0e3c209856723ad006e266801f0352063c19a809f0036371c5108d8f1afa31144ee8cda813f126c04f41a989362d746a18d4f013f104c1c791d721361bdc0e8401f899a14442958527003e2abc6b58d43013e356200fc4cd03522bb45628ad90626198400f8db4835313340c58b9d16ea2e2404fd3bd0cc2007e1b884552601006e5bf8acf0316353a00ac9f3132e062c4d6400d835622840d488230afa15d42ef88a1035206ac0a5815102ae006c1668439001a42140f090ce801b006c166815702a2005400680650716052c21c857d0b0e007c341809e803f22842be858703520784811828f0d06007a21cc015001a06ac032857d0b0e43448a0903f07160a3ca1b438b91ea135426684d3120223f434388f8813f06ac86a90d102ae1a44867401f8352423a00dc01b087222842be809f0646007c1c5401b8aea15f42ef801b123e15d42c3866d10de22840d581a91113423486981e122a10e2e21c834f071522160d98952856705bc0b882eb035f13cc0c1401b86960b4c0a58151069610e42be81ab002a161c0d786bf003614ac0b8925105d60acc34093d313d521fe0b58f1e90fb05ec822487b8a2e135429b841b1c4521d62fc915890df198c469486b8a5627aa434c543123a137c322818690cb1af448e4861839a43e242bc32907cd214e2f984210a2e498a428c517216a41da426c2c9180521261a385431cfe1d52421c7e90fde1cbc3a89428907b0b1c84f44d9858a25a225cc45909b212e201dc9ed007612522f5c4990bd5179632585e50c9920ee0de86b48da31b440c14837848e5152413c5f92685206e28b86630fae1ea23fcc2cf0d091ede0c0817f09e61eda3faca0907f51e0e26e81530f061a02024c04921051fce46f8f248e6321e439846eb89861baa374c0fb1c090df6014837c8d63136437443e98b364c9205ac001016901be1f4806e8b3f167ca4942ff85fe3bd232dc3150d61182e29d8e5c84c7000413142498492196a04ec1f10139179e04b8e9e887322842be85750bbe10e22ccd3a102a24e0a2c1c61122c110e60d5843921ae07848aa438b90d2027a0ddc2b70472537a0d6c4dd1d55029e31b822e803f550c2cc81ba80371fcc26e857d0b0e006c24181350d06215a00dc84303161fcc26e83110696160c2ba81ab001a06b42c381a910fe1fd429285e7088e27ac99e85630a520e2c435866b10c24ef433087ed0dae006c305863f014e01dc0b5821510920c9c5ed801f07a6400a053c1af03524d7c0b6885301ee4daa00dc861001a006c3fc884d014e17e403f8f5e8ff306b40d492570432214c03b935e8bcf21fc2a085830aea00342c386bd10f646542af85e710d619ac1c5860310c217c48e747f5831606543fa47f7888620f23f9c8430fe6062c24188848fe71fcc15f89048fe7210c0ca818b069626144b888851036241433d86c912d619ce293891d09be19ca364c51d0cc2131caae46738ce64c5a343c575001a149c22c933d2afa1242286c1870a4e4e7227dc5171d710d462a084b885970884866409f86a20b2c04f833d05d615f42c381af03521a0c27d82d1028e09da27dc1ab05a20fde1fb84fb0fee40e227dc28f0ff243221fbd10d0ff2411a1a8c09f067a241216fc1b321190b2e04f833f067a23bc4628905119a22840d581a9039a06cc83942ab83de4bd204fc02b013d06ee0d581a91cf239040f08e4a813f20ec1fb8325064205441a888510376160c2be85750b0e055c336809f0556125416f86c8813f15d42c3866d0bda15f400681a900360b2c04f80e30bbe193428685f3113613ec473450d91d2227427dc1b311190b7e1fb83210aea161c41d83510cda052c1928851037615f400a81a9073613ec49680e301c2111422182cb043a219416f88270be6063443f44fb8afa4d642ba81570bda0034326856309f614b41c444fb8aea161c33682cf02ae052c0a885ed035213ec16583fd10ca0b7c27f88270be606349be887e89f715f49ac8575001a161c0d4801b013e037410e8389092613f422c8687000a1fcc14e88370456132443a43f7907606ec2f68575001a06b400a8587035e006c184850909f60584286802510de029c07183f705a20544336815726ea0e22428c83b05a220ec2ba81ad0b0e06bc43e83090cda2144741487d8aea161c1a8866d10a24592423cf2d02d63fb241dc8a1035206ac411c87d01010b2e796820521190aae4238663107506ee2be85750bbe012c9438321064a0c2c1558351059606ec46085750b0e19b4331888b115e175492141bb856a160c2be85750b0e19b40a8814b02ae4bac4448823113a224429282390cc606ec3f187e90e6a1cbca2d8897092a1b249ba84fd08b2060c44c882d109122360d4908c911306cc21cc1a921210b2e19088ee85570aac1ad84390b0615d40d581a901020b2c88444398aea161c446889d0cda198c88542ab8afa06ac2c381af035221f4040888d0576224421c9363055521f62be85750bbd21be00680150036058404f802490d306b40d783232a8654ec184486591ce198c4c042df91c6198c4bc420b8fd61fbc38e875104160b7c1a6485b8366431241ec5292785209e41e85f3104d) (ReplayFast.packedGroup 6 0x5cca6d89c905da0bac0458e6107160084026817e9193011429a88c911a22334406840111ab229c3fe48cd92da011429a88c911a2145c29a853106be0d941b083630802536c0cd88a711aa215414f92a501ee022c46688da91a322044b3881711a2234e0cd892091a3536c289853106be0d941b08363053e4a9407b808b12b2233623a838b08461e2410e92b101561032464c0451192064440b48c982ba14d42008191101a13943fe48bb922a139446a48b1868e031c0bf48a78a3a2312450c01b0a762552272c6a906be0d941b1851d0cce139244dc35f06ca0d8c28988a6827b22441a2852f02fe061409e84ff07ae17ec3ed4891817e30ca446c68710d9222e445854c835f0d040d7488b9c5e0f6a42ec5f907c11f6e0e893648ecf13fc2fd4485864a0d0424244bd80a6551c25e4687868206bc14f453f8f16509a1f7d3810a990ed600d87ff12350a5e0e68296808b25f400dc04512e61a1c29f83b5111a0fbc00d836312762114448852b20f20a7c192807701ee06944a683e712ba20740578703205e241a0d2c35f06ca0d8c0d246879176006a29fc7db07de14fc343853d10ba049c483833d0242006c28f815b076a0b3c81782ed130e1d9c156485d8036147c0ad880f0d52261a343c4c7003514fe00d868710ba131c29f468780361314443853f911a0fbc00d836106c635ccab480ab02421b544ae43b5911a222c1f7801b008a25cc49d8987108a14fc26293bd076a1a1a445c3ef003605a4295829f01ee261c3ed889102ba14f4445488d87de006c022888d12e624ec29f8987098a10dc21486710cc220744a6878d286a1fa463f8844911b24ec20885630982006c44685610a66150c443815d0dea261a446c52912ba104c4a647678d5219d425243b5a4be1da200dc01b124a21c44b68845076a137c0ad893b008a25cc2b1853f12ba261c26686a90a4a22c21dac987008a25cc49d84cd09be10440ad86a90a4a0ed4443891d0a7e22c44ae43b5808a25cc49d84cd06be0d941b083630a7a203c2528743024e1d9c4838687076a0b3c29f8693232512961b28361094921c657b896c8fb701144b9476d899a07b23b5c443262d069628d83db034a11d2343c35f06c22292338c35f06ca1a1a022c4dd00890f9629484410ab90ede33a84b8808b150402283e50a56157c2ae83ef076e25321eec76d0fb50ede83c8077006a10444c3853f06c60d7c29083db0eea1fac41381ed0be20f743578319076e19844668d8f103916be1af83630a424ffca1543b78b9e10ac1af836106c60f643b9876b076d0f962d7801b124a21140c483e48b5f0114338894d108a261c2d7893a8ce30fbc29f93cd103914fe35c8982808b1504294855d0886011429f881d0312211229fc01b124a0f964d48886808b1504294855d0ce20f9402283ef80362492022c5290aba00d4022925300360d7c42c884f20f20c9444083ed07de22842f991bc87cb1504294855d003614fc492815d02c200ac294854120f20a7c1f280f70a1e116444689868ce311044c1401b91a214a4338801b1276260c42284410316221c98b84df130e21c44b6480f86ca0d8444d46719276203c311834b0d7a006c49d89870ce246544b646718d5221144ae897302b6149426688b08037006c4a6893b0ce2203e43889868ce325b4338893b0b9e188c1a580fd09be1af448e91951192133440746719276261c438852b02d2006c4c1894d12da1ed422084df262e19c2468c01b129921c626987fe901f21c40c7880e91630d941b188b10a761d0c3b348cd9152019c45c40458a5201142ae48c986be0d8491791ef266a470a458c35f06c2173c20e83b48973150425c401fa9b6007a44fc03907391be6015850e8ce3063c443401b91621be4338889f07960d2c49d898311924cf400d89729193221c223818f103922feabd84b69163227c4c185430df219c40c38447103a1be40ca884512ba261c70092c1118d1be6458896c801f0cac37c808924a2026400748b1917e22c2462c35f06ca41dc460c667260122fe4b688bb89a624ea338c4df098222c44b644a58ce21292458c7ff130d22be93c942a914f330423a48a58b9e0ed244fc98706be0d8c2f88521062637dc3f58775113e0f62450c4d302e621b244fc429113d16be2f885ae913f105c49745af86be0d8c21485ae913b0c4c20b86110f89226e3388795094d2266a1585f9112f1fac3ba83e09123224444348958d7252a2449c5430a561582278c51d098e13c2448c0351089223e045809b00a60082446c96d11171aa41af836506c61474330902690df1d0ca124823850e439a29fc53f12b920662f88bae8fff0d7c1b286610a3a4c041f847b5908a253407e881c8deb147427846878cc2147423944f186be0d941b186a90cc213969d684f088f311e4272847c8ce30d8c1b2873e8cab2d044f4819119f117ee1eb86f500e9163607f83d687d70faca8c4589861e0d322c3c1f700e915f619581748aeb0ae4a01400d801a2062076c00d01d9003e006800e890b00343ff4035801a00d221cc00d0ce10f5e00683d687ff00341ff4405801a1952201c00d0bf5050e0068142871700342c640c7801a031a180c00d0b110bce0068484851f003420241d1801a100a0d5c00d060106a600682f2823b00343da409f801a0472010c00d0041007e294855d09fe)))) (q (q (ReplayFast.packedGroup 6 0x219a23ac2ed10cd016e94581d500b608721b2c5d128c20b1c6624363858a245a113c529088221ca01dc1c1261a00ea0d2c6b90b1501162e7841d249d006e00d804503322494113834108ea0c84113801b008a14640ad836506c6261c47886a9186a49f40d28f7e88eb089c1a0801b008a14640ad836506c6261c3548c3512e6069426584f10e8212944b687ed0cf649f463f890711e219749e04227803601140c68886834b0694022413f8c220cec113401b803604fc4be435fa4ee06ea09fc13f1089026e045809b00410ace0b982eb186904fe4c3813f0566129c57b87b503362492159c54b0a92145c354835f06ca0d8c15984750e861dbc23d44758a960acc0ae84a725822bdc23a819b115911ee1ed8077139226f44b688f1118e0caca20835f06ca199c83b92ff08f5129e268896c834b14d40d24475a58205cc4e487fb08ea213a242c173139211d617682eb011a020c27243b5950a025429894db01fe1d9a1b0c06b009a00b401042f18dce26f4171c06107ad05260a48799021603fc46842b38bf216ba12fc32b279d052609a8c350f320acc17a82eb017e4944a0f83d6827f05244228987027e25ca0d7c53705e104fe02281af110e145c09f881d033626a4492413f828a241c2a285d7119e0cdc09f89250ffe0afc4b6806711e2198c4b4413fa86a04fc4a641af82ba14e40c986f510e224920d2c53712a104fe00d897d06be0d942a283410f0e12140c1925b12ba02ac4b6813f07ae10540d2956d0a7e1df2094c7c72855041622f813f020a04a20d2c36106c614dc2064177884215320a4c8451002097c0d786d9029206940bb8535076a201c253835f06c615341f187b105c61fea1dac5350db20d7c1b1819b121a10bc2a683e30f6222b4171c771065651a41ed4177834a05240d786d90036204c4a2801b12360ed44b1852f02ee0b8c2fc92c111790b8e1af8363112e53620bbc01b00ee01f40bb832b117906960a481af0db2006c1af83632ada01dc0d28813128a0b8c3b983da85c7006c57b82e312c506960a4956d15ee06bc36c86a9034a11d440382d9094f105440544758db211d42538423127d129e253819110c5129e14f84f306c20d8c3438341030a048405586d5127d11d629a956d00ee0d7c1b18788834b14d403b835f06ca0d841b1880d128210bc1ed876f0efe1d0c253815d024222320a4c1af0db20d7c1b180f7021e043433886eb029201dc0d2853508ea25043c4c42f111511d60d285350db20d7c1b284750f161ec4462854d085e23620d2c01b12c625140d2877388322552338c10d021e006c338810f021a1dcc07b86d90f1220340cd89148f1314d41af836508ea1e2c3d888c50a9a10bc3fe4149821a043c0d786eb02921dce4a088a711b11bae086810f11aa20320a4c10d021e006c0a486718ee6258a0a4d2a509e6043c217814903220b6443641498682060c0a49020835f006c1af836506c2205c4a4897b085e14d428a867101ee043c4b38475034a1e2403b807d0efe230c253832b0242066c0c88175124206bc4404671803625ec338956d11a519c600d897b0a2a14d4217835f06ca0d841b1807707b61dbc3bf84a70242066c0c889210d0e220212fc8010036097c57b92c102e6272417682eb011a020c27286710db2252428a897a8db3006c28b8521128919c603b801b06be0d941b1867112f6251443b88bd0d52057429e85f90e861dbc1f0467180ee0d941b185350ce2057445d86a903261d0c3b788aa8ce319c444044e59cc22344271c38b02fd097e400825f00361b6428884e309d253e46be84e512f51b664c386d901ee0d7c1b2896d08ea1e243bf8671021a006c3758773914e2392375c10d01fe042c07b83610dd60484466871f91a21eda36cc01b06ca0d8436c896312ce21b44a085350ce205bc159832b024222e425392a928551b6600d86d912f6251443b8773011a020c38f82db12351dce00d835f06ca26f40b788e50656199c45e847325fe360238fc01b06be0d8c03b808d0106024c1c588bd103e17e446583e10e3e2e8a36cc9870a6a0d941b08671137a05bc19586d90f2a129c09082b3114e215236cc35f06ca1e2c92f84730cce2364a1588a88ce301dc049894d118e0d7c1b1889885c71dcc3c6867085b70e2c343425f90020d7c1b2836102ba14f440788591192228446b88db1292097cab6807705b6129c3ca87710152256216dc127105e240a12fc35f06ca0d8c07b810d08ea226c475878f0f220b6c17187750db2217433281a507b2081412f48db9002203c4b348d7901e0bec46148c98a2614544a048a19002216440788ba90bb10544ac4859901e006c4bd480f8a7a057400d835f06ca0d8c35488591afa26f443c851100ee1d0c252880f0ede1f8c33a8121024e22844558193117a21744a248ab86be0d8c456885d121922862da88f7285622aa42cc6a90a7a05741b2836309ca53e442c8743101e1e240938671105e23ea272c01b12c613944724801803614c440080fd286a02546be8a8529b603fc3b388c910ee25ec450896311ca057427248c981ee232446689868ecf05d417588d102fe1f9409887670715234605f80bb004123361b2886d0c0a2152464c53510b222ee0c9892090b305740c988ba900301144648af710b206440c9880090b3232457b8045103a23340cd8858919b) (ReplayFast.packedGroup 6 0x218e43b886316a121de05780b1163921ce27a8df890e3112c325486d86622d32206c537077a105420648679442106c5074863815a31ba42ec66319bd21667f484712229215609a8545117e4cea429cccd157603ec6c2484f89a231c2422d32f197a198465a48399422105450d48139026283240ec4f517c9205e4ff8a3707e228a2409d3f91cad11de3308476901f08a403a480d886a108c6bf480b886a108c2178d6c900f022425f403f827600fa25fc139097d06e604481b8900313446a247ff8272014c25b477b8a2e14546d9475f884610bc69b47438a2614545b541178cce2daa082c105031a1b3c08b899e85270b041494105820a26dc367c197022e0414309c19114a5077626881dc88cf0ef423383d889d7109c97444bf825e00820eec42d0a2a19842f892ef0fd21fac3f6878d0eea1e9c2a684ed09d60f7ca2781dc822f1dec1958af70dd612fc3bd8af7022e28a40828117136e14e4929953d146e20544f3440f825e03fc0ac41178ef6103c08b8067065612fe6be810d05a21b9c4de84f509e60224010813900a612fc22bc75b0c9d103e0c88105173a0644929810516ea1dec0828af703222cfc5c484d10ff62dfa1cac537082a50ea054c53902ba02cc20a83bd28761ebc3d892b10e861dc4207840d08ae02a430a861306e60dc4367875f07291fee29b841510a11dee082877b0ff61ff60c989b68ff71dec4ff47c7882a27d23bdc1050322066c5ae47018ef650ea2eec4eb0c0904164d48104856f08e415b87008afb022403a84f70af904163cc8c3505ea1edc195810503361f1c3fd87c7028a0acc2ee47c78f3205143fe472989a2355a2eec5470d7e183465f8cfd265e1ca2082cc3505ea1edc3c48799026a0acc929832b028a15142a385dd0f8e0b4c0828d7d021a26f435f84f5011200842258059097e50c413f83f3132619323e3cc3505ea1e643db832b0ff61edc2a382b30d7e18343e345dd8f3205143db85470d8617743fec2d3020a0d844de45dd986a0bdc17a879905660cac2ee87fb821a09ac13b45dda4a60cac2ee87c793c245923e2d355268d1ede4d487b70f77066c0cb8aae8f6f26a43c3c9ff0ecf06644cf46d589a6199435346cd89a2311a128c71b061a0ccc0f782510d9906e604c8020836f06dc0dc801a8da3184499445af8c2220e2013c02708f9031e1a381f106561e242c588b1018e0e2c94181848b1704ac07f86d08ad701ec6f244318ae24e6a03dc07b0ece162a03dc56b086216bc113807a8b5f378c218856b0b1616bc36a87b714551b562a1833f26fa0e622eed0b3290d16be2c584310ad628ac2ee86d5044e16ba36ac7871456033406786d50ae63e423dbcc551b121eac2e785f3086e49c23c3c4310ad6150c6b983411c122be22eec58b0bba01ec3b3c5af145501ee218856b0d72162c0b48a2b068252ac48e93c7014a01ec3c7860d1ec517766f1858b063e28ac6d594e5180116be0c48b908b1710c42b585af0b162b8457b8a6f27420694929878f01ee17746718dcb18a22ff418c8ab31b6917766738c55047e30022c5cae1086215ac2d78a2b0b160cfc0b08af70a5629bc1929079274206943c7860d01fe1d9c97e8e1100ae07c445a85dd1d0a4a5c76e476795ee18343c787670f763e4c0578cd7187e36e411f8bec8ecf05441cc45af886215ac2c58ae1086215ac57b8a6f0c1a29bc57b878f1456033436a8fcb0d72033c2b98fc88b1700d4570456b945635840ca8d61086216bc515856b0b161edc515458b8a860d1c0c28183018a0e2ca6d8ae08ad71d9c2b58ae114de1f14960858b0f0d1d9e3b3800f15c11f160c787bb96f22db47008b128b5f28ac6b081951ac210c42d78ae0830f137c0c345af945616bc3dbc18f17211e1e0c787868b5f29bc2d7854309061ed43db851d1b9d1ede3c78969094a0afc65447b582e627243c0c2eb0f01162e28e85211b410f6e1b883da8a670afc97944e5889a224a218cddf1456065c2188ae089b3044c0ac4431945606445c88a2b0f6a0d2c26c808b09ca0c9457b833f0f6e162c41792591b7618343c7913b0a661e2421847b78f6a0d2c26c808b145652dc3b347b59bbe35840cd8a2a8f4b22c427e80ff033d1e3e67386671b9d19c619986708f130cac9f54787894a2cda3b3cdbb0a6731547008daa89b335846ef8a2b032e2b84515819115ee1e1c26c8b2516262e0418e81ef1b6a1d9c3f592a708021c7403b8b37040e06cc57e44d9945606443c38af706821e3c95384010f0214cc26c87888f1f28ac62a8dab0f7e32623c3cb9115ee28ac3c38dbb084614dc3c4cce72a5e21446e747878dd626f408682db81120b6a218c1f10c7a190c70b82170ada071a00dc4310035022e29892a729b60a7c04580ff071622c23b9c34120411dbe2e882c70d4d1b5636a8b2501622de203dc76f00fa01ec539476f987601e455e4767964a2db43df8b128deb04340ac46eb82160264ab646d981ea00822b5c3351721003e295800e8037006c2b546cf80361eea316c01b0f4910c600d86ce85ab02c430882d485af173c35242d58be210c43e2862d05ae0b5493446d5815a02bc64446cb9ef21b2c93644258c2202c421246718662319a2d7c3331931152606394748a7f065c57044f1863a214a272c423085e365a26cc4231b75129e29b8dba894b198c26c447b8482)) (q (ReplayFast.packedGroup 6 0x353c19b8403155e1e640558d3517b2073411181bd1861088e28c81ef04461c9c3d3871e96d7132c6984b41888a1afc9124ad581324d5c56a4ae98cf627c256ac9ff032e4d5c5578329080205cc4ff8d6b1a86356421787bf05b230c4082856a947718446a7471f8a6e106c47644c9857e273a04cca3b0132066466d84c903320ed454844c98e3e14dc5488cd519ce33c412f841518360f8c2648ccc8e3f0524548425f84be35ec3c480ff09ee1c7a563c0970c0254fc2f34ab9871e47ba556c37f27b528ee51d809895432b542108ac694e718449254a3b88f6100c1a5854703322a7c4e88ae10d0a19ec50dc6bf22cd285626584d115a1284620a854c92cb14dc567475d861e4f8a0dec32712ca30d404781bd0eb927a66e386111bd902fe04b83270c0202fa201cd7d137a0234041840293a3018c4b240998132066c4ec49cf8cf61b2204cc0991397066c4f34997899615aa4c9c423159d237626a84d11b091fd601693268133066c3fa8099080235f42798c2311ba28da344d3b70d1123764e989f111ba28623fac19b0ecd1f4e35f947c813304344de8aa101320224279838b29120602351c445012e18043fa85e68953198c35187d30faa1dfc92f84a893130cec9f6420384720c543a482030e5a53024c3c82d28de53224c2c0ed048e0ffa4c1c5f900fe517ca15498189b608d24bfc325292121fe43f8fe284071aa43a387490e7a497c101497d888a53c236cc06302a21b6236dd0770cce03ec55c41c3a106070c36d497b825a52b2368c0b30da125e628e886e92eb4cc410446e585da1b924b9c2ed01e9252e58a894b167125c600492d492df33a48cf496d8b860aa23cbc4550f2e4e4a05fc219043606f417b81f30716060c0bf84fd017e24ec453496ba3ee472c94c921492cf508c36a49658f321b9c4684403871613d4279818303020bd405f88d1080603d24b1c4db08b225524b0c5c12599257e05e8d2c907f0bb441f4247848e040c9f8495d92a22b9a4adc1cd21a90e061ff838092af1744163895692b33b7c64f4957a20e426483e494b83662bfa1fec6e9280e252a16bc4cd05ad0e061fd83fd07020f140104939858a24e2318c5cf083a18c223dc2cd068a11ea3cdd3930f3652f24aac8550f3122a6454864892a3062c5cb494f83662f124a1c1f10e61243e1668942911707c4487471f8126234438f81311115253608581708e7319ec160812727261ce414b494b862e528a4a4d35f27de1ba2487c259068e243a4a2c0610041250e1209478837703ec0dd4941816616ba37fc6ff297924fe3a88589858a162249ec2c525e524ee0808111004106ee33281ba92730b245dd4937863a37ea23bc45508ed21be22a886e926b06f401049338e161a9a497c5f9125e50aa498c2c9069924be6fe87ea92530ccc25249278cf6457a174c53b05d10f360ae853d098e11541e643db8a360ef420983da924b0b1446f4923858e50ba205c53b077a104c205492180ee0f823edc52709251bde37b83968acb159411692610f991bde37b85c08e8346ec8e584a120a117062e09349045d0c0633d881a83a3108c6ca414383ee008209ec891027a02ec18087db03a20bb404683d702864fc21e6c3cd0e81247e6258dd69237105416c491583ee0462489c2fd05de09ea488c67b1791240648087b2921f030ca26881e921b3534a158c24921719ec5a644a78a6a129a484c5371a9d241e58b85f917312416aa789fc82330d0c98441078232041c481c0bd01820082480c7cb27b923f621683e291f73dd454848f98f4e1c9a278c61109e123dea6787b091eb01fc1de841511e7198c1484225866e07341124469a7fa11a497747778a2a1e9c3bb944691e3133c42848ef835e2dfa476c4d50a9923ae2fa8ae891d317e46f648e78322267a472c1ef2719233651b942b13a506fe2ff81be859744e41658f88906717c42fa8b188f8f20cc4cf807f13a51d7e3af87c6910f221c466488b8452222a440c16529ad00a601493688deb0b4437a486d861a2202367c33510d9165606986ce86fb16541be420b861e082a471c333066a2c7a405c333066a2caa1bac80b2a7908ce1198d37083634aa119c42704650dce29b8b7e80370dd41b9801a91c314dc59041f583e607d41e448df861e4bca46ec2bf02530c4c09448db87e24aac1ca48d98356039246bc1dd16a5235662d85f118b91f1e3e389f283f70f1c0fd48d398f230c43df8d42919f29e44408c18917707c445d8e16919b27644db80b31441232e5a3922a917f22fc84148c9a5b2244410b48c7a01a402c34c8ff0918b14b41bf849088bb117425d48c38452085245fd0cd03c244d245ec2551fe522ee0e38635042d22e63498699244122b63328b86915713cc9a648a9a962071a453c2fd01ea08a22f1c5710bc5117622e8682914307cc03a489b806600bc2484603809e014c9ea424988ba09222d2c21b0b4a180a44cd34926aa0aba41bc4f9103905060a08836849319f41244897a10a433c0f09140910f225c0568886912f2dfc0588b2a9127525c10d485990b2451a3e6c1f106464f9c95146598ada1f32284c5090cb1192e0f8929d00ca00c476945e58c96179431045a58436169410a488d80560c2232cc5070cb20c22445c021037201d2443c0af191915f60f9857c91030c6418b8aac90ef33dc67a837119e5) (q (ReplayFast.packedGroup 6 0x264c4284bc5859e331a5e1c86d0f0d2eee15d94c890db21b45dd88e7013226a423a8bc31b9e376ca978d1b06030aec1804bc381f654bc5e18d211bca0aeca014bc381f61154302890d1a512eee43688e7013226a450a847515b2165453d447591ce0d0423a459595c22bb454f8667057619ec2ca486d91ce02645dd819918f221b46ac8145033203ec6b58d610c67130c319486d813221b40cc8d5902b635ac67e8c310d5241dc155c33704720aaa5ddcaaf11ce02645408333094a2bb256ac4c310a1243611c82bb07f91eee168930e8b930c84168925905ea2432178c75112610a1614287bb049e239c04c4285850a1eec2e4806715aa0bc4a984ad595aa17242008bba96d3109c20d8b6897770a145ce8b75050a23ba2e4c2850b9226964d28b5c8f771eec1278bbb0132061620089bd1afa13cc1a39341030924c61878930977717241428b7996ba066c4db47bb8b921e1e3dd8786920b106c0f645c98642093c1688bbb0b920c84168925905ea24345bc8285120a07b25ddd30f01312e8e0cb8a3696f34d5c1428b9c95ab0a1458d4857a5524e4a3ebc6fd24ce50b439e45958fae5552142c595050a019c0bc8857032635ac6188d431a5e06bc6a74a3d832227fa060c5b5131e03044704595947a0a162e483210a8e0b4456a92590bd20bd4142890d16f10a160c6824f050a16525bcc18d15b12b561688ad506b524062fa842d120215325b6c19113a52d0626a8aba96431ec492f8b9d28562dd246ac8d518791b3626586cc963f10846a74277927609da13cc27900022b1a583c661154d11fe44d8064853311fc14c4ad5a8ee1afa22ec49908ba076a563c24103a6245449d4a7da2ee128c8c543738a720dca4d6d5350bbd24560b3891491cf207c098812b04b2030c1a3806302851a7e2ea869e86fb296415f8a5a80530df495780289083134461346c39c1602da2dac1f7017a0f14043807488bb171c25d43dba5964dea13fc1c504fd050e0a19448872b117425b420d824e419a0d3d50326a216d2091c41b1a9502a604c81a7015208342b58879024508362e481239722063457040a9834e1a1c04c83db0d8608347ba832105a20d4c17a88e705ee0bc40c6884115da2a7c56780a915b2136c70381ed14d613540e690ce81531aa428a8661072a1ebc3d886fd24be262497781230bda497405448e785e2063453e420d86420b440c68191020a0cec0ae88e713a604344de81ef00ee0832361c2d106420264361835305ea0dcc4d68ac7022a09ec0f6865d084e2e7426a9376958f26b4110c373173a2e241108b7e935b0bc452946c3813204143438b9d136e1efc58d420d946e2334354831d0bf208321edc1a70d0e0f6c0c681910d8626b456282f1143126b62008191031a0b4419089ad1eea496417a82f7214229f64868ad9050b2b3c53d8aed050a2a7a4d6c401133d268e0c6899e931f039403083fe87b7069c04c83db16ea0b4419084010d860d4c17a82f703da428448689051739243608a9462920b0dcc5298b7f1712106c2d543db96ea10041ed475f80c62512393cb7f0c222e6a316c4d117090f6e4db828d832e294a106c7e30fd61cf438e82371caa08320d3c1a70d0e02641ed862d032615ac0cc8a4b10f226f4589828d171d18b604c81a707b62d542b58d5f031a2aa443c80671852542c0d78d4687b7069c4c7809916da064c69d428d80ee24ba0d3c1a70326069c1ed806705190f6e0d38539131e02640c68191155e0ca4086816f07b618b44d68329021a05bc1788077138e27dc48285f909a21fb43af87768c5b0ca4086816f0dce0b8c4f943db865204340b7807713fa35046ab887903da109c97487b10ee2497c1ed890c834f1c9c4c786870132069c03389a4834f066c0cc8b9d2a1218b40d392c68c5b0ca4086816f0c5a268c4d6c0930209268e194810d02de01dc37382e3136250444d1462d865204340b786e705c626b20d3ca4911b6291a075c62d01d6069a539c1ef2895263e4c7809914e50a360c68aae850b0c740f786a9067605742688db50cc21f8c3f486fd0e7a1b4c4c48285051929ce42b8a3d831a064c557498f8132263a4eac445158d263e4c78b5c934b0664529498f8332215c52948e180c6008242bc85711c1262e28b8513170d256e97481ec91c310044c5484f8326294a393c09916b91a1e63085958132328c343859516560634393887915011dce28b850b086642d2393cb2b031a2a042e4d25905ea1c9a2cac5c908022bdc2ca819113b116564d28b1f164610bc26882d9164a23842ca83e3160d1c9e16883211f991b0e2a3955e8d0f328c04c86870326066451e806708022c8c58f88db16411a1e58e818d032229f44ea832900ce0f9c43c884f18da303c0d78c6e8b9317240c68191131d172651e8197134906f6166813b0cfe0abc2e484ba813302640de8c6126ae31e2111c579291d06f611189a9068206f43438475859e11d42f4468799ce1a14656867b195a2efc02d895a88171dcc0a581510d0d088e0de8099197d015e02b8c32844310542d541bd81322b549ab847b19fa151c6a781bd0d0a358433d82210d8635a40678a72844311ec67e81bd1ac21a146a7890908062abc110841b1a69088667e867b099614642a3854d0f5e4ac45a08d4319fa19ec2a38d35071e102c20682210d7e43f495a9202837b) (ReplayFast.packedGroup 6 0x98404a8a8501fa32f45eb81b30386152c422860d21760b1c0aa909e804f0674013811f01fa098400b828505e20c0416181ed163e048a161c11f01fa0984161801717c223c40f64301997613c465942f1aa66359c6a68c770e5214fa161c30118e1067608f8a8501fe536c1614027823e03f41309533002e2f841f382ef06162a1407f80f729b602540698169050a2cb4585819d16a62d6c5a887070cce41dc3ab87e90fd61fb43c6871d0f4e205c3fd8903163a07bc57a81b303864f8c4ba854b0836009a161c5b51289098608f83e705de0c2c54280ff01ee536c04a80fd002e0a140c987fb120609845848b1916222bbc33390770586210a130c0170326262c13082f10326005c1428b3512522c8a178c2f10cce219c83b42f183260a143438af10666341417887ee84c3064c00b8285167a2e1c5948b0303660b0c46f87490e5a19941304867858a210a278c4f10d0d205e208895a8ff739144a2472584720ae439247b78182091e09682468ef72a440d98a6a8da3005c58d45d7836642b229fc33b02ee23e43684537858637d2159c017056505de29b817686d714dc50842e5984e2f3c0d981c285670a1459f411f802e047c557818d16b9047e0c989a481e3047c0b280f081172ccc0c68a86802f0b94045836b002e2bdc29f4017802e0b942b582b3011514fe4d4853e86d7022c00b82e5145626a4159c2b30f0d0b961b58017050a1dec1728c1b0ff61eda172c5d701160dac1728af70336350c6b5880d9c02353a172c36b0bae022c4e48077002e274c50c88cd146e1fac2fc877505c90dae04585d715ee005c1038099102e20340cd853506d635aa40bc535146e2884507851708360da23fdc9d3085e30f23dbc53506d231723d2c28518351b366018a968baf175c00b8285032e14d45488aed0a2e264c1b445d7802e5564142853513ce28dc43383688a931f1c50c44cb857619ec16b44c39162040c0ac441588b64dd2155c3bd11e50a4e29a83691539005e0458963002e130c00b82930556022c142858b0a6a145c6568d151a1e10541b4401789960a4c155808b12c612141428ae1002e31546d588f51b75132e14988e718060262261c58b1a410a4e149808b0b1634a2149c2930a92022a149c4c311ce175c04c82390a3214d46518dc7082a132c33d854d05261eba2ebc2ab1b65130e155808b090a132c5e140178132005c67342ab81160ed447380990b16130c4b185d719320c643548ae11a423154a32815b0555175e04588e70132162c2618963094e145c6018d1506d2106c684458b9996224409980bb048e2382261c08b098615264b18de48987239c6518099076a2bb46e38d290a3208e433d84c305271cd41498c0c89871ebc38f8d92884731e44d48c9887df300c6854301984e35142788d5481871994910408b81860c0404c808b1bb636dc64985170a6e108c1b4892917d9030e04580c31451074621781d08603030c04587b7040e28a46ed8c4d1b6e38046d34207a9b6081c09585490715081e1a388b1030603fc2c5813189fa25ca045c0c3011604c410389a90de2350c4ff8c3118f21efc6b542078116030c103856a85cf14d46d98d29085e2eec502943a85cb28841bd8a18840f130c29a851306ea15343d787b10e360adc4288a3718ba36cc6e3831500fa0ef460681b3040e0b9417382e8856f0a1460d8cdb19aa06bc678413181860adc2b586f1028a02640cd8131146d0ade1a5808b0a26030c29a84c306ea15343d8925f0336205a098c9d929d227c2045c51301861edc14285310262022c24d89a9186a051461f8d2f121227fc6188d4f05d633f433283150846494411c82bb0a9a03dc47b408b82621edc06185310a260a142b584a72a5e11540458099056e1fec14f80f70c0a371c6ff842307dd0ade51b88db13fd04c63db80c30a62144c0988c350de20514175809924a203dc0cd8a3713e2199c15b41318186144c253952f026202643d283330336129451b41318f6e030ca97856b29b604c42eb86cd03360c044f848db853e21b607b86048117022c4ff8cbf0ff735ac5f28d4e8f4b27646468be519451b360cd8a368baf0a144e54131984604cc3d240c381861edc1da814917b5030e142860d0d9a1edc1da81492a5e030c62a8de51b7606bc6d540c3818602641da81310bae353c6e38301105e34522ebc0c301320ed414285d70ff635ac332832529220b7c60641319a8630f46d98d9f060220bc09846cd8f6e05241da8bdb0f6e030c04c8149076a21b436685d7188921b646d87b7018602640a483b5094e54bc1998513123621b42528dc690db144c436491b894a36ca46dc7b7018605241da891b1912320c46d8c9692373234643891b1945175e62e87fb187904c668781af1a51030e2eb881f018613cc27f813102560f5c2fd894d00412eee3328bba987f32fc4d48ce698770ccc54049939326267a619c2c7277d30661428a909807132c1804bed9ab226a46e74bdb9b4e3134a978db7035e376a5e1cac514f62b3c0d78aec942b19ec54f486d882a15343dc875112491edea8f8a150332065c4368bc30f6e27dc4d484cb14551ede0cb84c30f6e28aa5e1ca15032e21b45148a15032e21b41428787135228ac22a89e701f6181451b4a1595b221b45e189a9142a2f6a5f2c42310a12f6e4d4856b0a6a0a144cf8a9115da)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5de0458027286a0ada08bc027011650d400b8b9d11de2dd2045c0270402005c04582cf02760cf42f482ed06160ab433a811702ee0de440d82c7031a29aa0bbc017004e022c19e820102760b3c2f4830b05da0ab433a836b022f0a141498af1167a2cd4597819d0cc21fa4369869e8117005c159808b06f2045c0c6817728ca1fa43978663024629aa0bbca95035e2a5a08bc177002e0acc045837902ba0a143068201088a25f412d8663031a2a0419d82df022d096e060812f0cc651943f4872f031a29ac18a81b3058e518412d80f7046e51521bcc18d15d9022e00b82b32a3e0a14678831d0a72005c142808b0f62497c6da8cde81171534482808a8567547c14283cd167d05de0138017050a151c0bb94350c121aec4bf83790a720f641f782b30bc20f8a159c2b318150fbe2a386bb0bc230341f1c1b30e16430a1ecc017050a07b41ec877319dd0f6667683f919a50de62a386bb167e2dd45ce85f910b62c12159c8fd17d505de14280170a8e1aec15981770a7218341f1818d07b206cc1bc43e38cc619946ed4379932a431a0bbd51f19e233bc28587ed0f4e05dc04542b38a8e1aec142860d002e0acc0f685e106f22e743319242822f2984534811714b10f665338a690ee629721e6cb9d14a62e245a68b0501f615d21b5c28507b10a4e5298b89160a2d9c07d87568403009c14282930a2a0dac29c84f1105e0f342ca81af07c610843c78dcf02ba0fbc1008d10884350ac3f1873502ba108423545959bca14fe6ed87431a510f3629c851519e250ac1f187e90fda1e3467383cd19bd13c6149836b031a14e428a8aed07c62b64a1587e90f1a1fb41e68ae0884311541f7436b852614541e5801716420dac5bf43cd8d5219841e643f98a2a23f44808bbc87df50ac3f186a90f820f9a149c027002e0a141499435105e33545ba8dab07f20fbc6d243f98e86343a149c017050a0fe41498421031a2e22210c0fb0cca06342108b8f28ca1fa4397946115f910860c680fb0c662e72149cad9050a005c013829307f219943068421059e2b144be8a6b0ef620f2210d51f0b290a4e142801709e214fc0c68017050a13c429f85392a3e0a4c56b8ad115420da2149c017050a13c429f853905262b7456f885108422b22149c017004e0a14278853f0c1a1d0c14982cf0b551b3616381b30ba2427c84c91968b5719942a386bb233e0b1c5354293aa3e2a74693829308421b3229fc53f170e2e1411f8afa8a7f14fc2d58b8f171a08fc57e45ab81f614d431986e917321e2c3d8943b086607b229fca4b149e294429a8773148513c6278818d2a3e2a3c5448a8d063a36d43f687a702ee2a1a278cb3b167a28fc59b8b350a6a16ac2108b3288d720b468d43f9967e0f660c68a90822f08e4354831520ee199c3f187e90e7a1cbc0f7812314a9009e08b802718610dee1b89414823f0b1c4424027822e009c08f801706f60f641fc846b0a9613c4087936500ee209c1b78a0d132d13c626884f089f71684336446b802e045c1bd83f9004e0f640d784fb0a7d0f665a7819113e50dee08b8027023e005c394880306f607b41ec87fb1a5d0f66a1587eb0eea1fb43d385f907b2109c1f187770a7201dc4e48b5286f7200c3948117002e0dea100c4ef02ba50ac3f587750fd21cbc3f185f9063a1aa419c82bb0472500ca1f873d08d608041f0437b86f607b45b5950690071ca408b8027002e0a140f68cb110f634da3fdc10f26ca023440947578cca0b1c2ea896728c11d0e33282bb130d1ca608b8d6a8e4b1994a6a4707815e353229fc9ab1c022d4227dc19113e913c64fb819116a50fe65ad819113f90dee29a853916a909860f7872482470c540d98122822f064c3688193002e2de40c9811f022e005c159826107f213ec1bd81ed10f62dda1bdc01706f613c413043f9802e047c08b837b05660984a1587ef0ea21fb43d387eb0eea17e4187812f027604e41eb89c907f20bc45a244f1a8561fb43d387eb0eea17e41fcc3d903d90986159811f022e005c1fc84fb170e005c1428b0304c213c227dc10f09b611640b9936502b20bb404180610db113c6162801709a2199449982c5061e1f543ee872d0ea211f612d82dd12610fe600b82b3023e045c142812f027604e45a583d7066208e44e48b870cca0b141878b0304c2523449843e7918250aa1ecc4270a2a0dc427584ed07b10dee0c98027002e2dd21afc35f05e10c0692a858885e30cc4a7942c38be636ca08bc11f004e005c0c98117021e4d9403b8b9d16ea50ac2fc87eb0eea0dec5bf41178326005caa88027050a151c3a186bf0c1a54c4161854d16ea2e7408b87e30fd21e345c486a90cc23bf4401845517210b0e3d8925f173a045ea1584fb022e2cc2130cb3d03662c0a0e1c2c71c7906766da8b3c82470ae4a60409585d65292013c027024628f400b80948247005c0c9809596f2009e08f80fd04c254cc54280f7050a009c6098c2f184e02540e1836f10820b9204ac11f29b62a1407f809507ce0bbc1308027185e0a1460987fb1206309461684210585009e08f80fd04c254cc54280f7050a009c2228123197e06742a581c306de0b945e7884515661ea2172c66720ee4bfc23e41c3812a536c54280ff088a14c41fc83c5128906761308017023e2f8404a80fd050a20541724123850a009c08f897d088a) (ReplayFast.packedGroup 6 0x494c0498a190526005c92980931432005c960809314520b9c16cc0170126041416c856a88d70b9c557801708ee031c235819116b911de00b92532582024c082856b08d606445ae8d591a8602642178426879f0f3c357446b812627fa234c2eb03051086063801685cf119c576819101a635ac5ce801708422bdc06389a91bb60264173856a88cf024c51b443589b2130a219c161021a0b343f8800102310b9e41782e6885b0c9c166891507f209043f881d31269109e29a8ad488470bbc7224421a4a6005a1c0c445070102a6054856a883707c42b2440d8a2e02a21f3c5bd055d0f3650a8ae086e73edc7d9849d1f4d0c561b883e682e319bc857817084c30c5413042e585da554a16fc1cd20e505fe33d8cfc80b34b3c84d805902fd0ace1c58180850b29b454181b314b509be3548667198508ce15f8cac8443108c59540a98a6a0da2049c017012608cc04980a9002e0884aad81ed1a1232044d480cf04de1a146c4805b17c619ec43042218442024e05480170a8e024ca5b8284812702a4159809305be10cc26a818d012614641b981af0a9a1ecc3e5862f16090b7e049818d17350ace00b82850152151c2c04285812605a400b8199031a26946b5828510f6353a119c88b03d902a605481ed002e08ccaad80a9050a26a46c98d0918063622119c0a90443024c0cc8d348153005c0548233017e024c0c684d516d20acc5ba801706460dcc1108b3f173a496416881151cc64dda119c0a90126063400b824f0d462da4119887b173908ce1b983cc8153024c0cc8017050a093c35182df1352258c484823301510b7e00b8285049e1a8c049819905be164c05582e51b3e21ec6d942e5894e146421382e5079b146426a854d0f62497c93e8dc685cb21ec38f87af256210341c78de485bf129c28c823316d615343d8925f24fa35aa159c18d02d22692054cd6b1ab223c465f4093802e0bec55d8017012602fc15980a9109e2abc567945905bd02a656281ed002e109c4278a81155e2b3c529955b077a02cc54f870301520b7e548887b15d90ace55d8017012602fc5628017012602fc15982df13522aba16fc017050a259428a842715da0da457042b3802e222c1428965158a145421388ed0f721d445408a6b03bb0c34a1040bf8c02179c1e689d5012e11140ee90f7017e03941e293ca83bb18042f383cd012e289a049c0170a8e024c1598aeb0126005c2a381dd05671aec100d2b305ee1cc20eec201002e024caad81dd04022bb433194650fd229ac3698b412ac1080604985470d760d6c1688a9083bb2a5c54e887b1525024e00b82df056610846bd887912864b0428881dd05ca10d429c80931aaa359c69f90770fda1e9c2758d32812714e40ae8017012621e44a192c11af61444195816f05ca03dc20d842d0402119ca5a87e30fda4ac43d3894110021532233c42d0a7235346ab8701128108062168c7718e21aa42f894b504021f8c3f5877508ce31ba20dc5391a8234e420d8d2a886b0b7c159801708424b0419581dd16b62d3c46b8b5885cb32c45968cbd197632d43438cb30be214e40ae842d077a25043be877124be11a441241dd8842005c049832b02de03dc960894310f20acc16f8547032610d40ee8b99170a2dc4333862d0d8a1834172820107a63d8a0eec01710f2250c960832b086a064c6bd851108d607744948b9c83bb2c8c0ee8b2888d72dcc47184a4886b064c5988b3b167a1a1c44e8b3288432abc42782b38566005c12f8aae8567005c12f8aeb002e222c12f8c3b050a0b7c159842112321fbc3a8801d14d5108600b825f15890ace00b825f0565106e21988f085bf005c9298aaf002e494c427801724a60b7a172c51d05c9070e0d981c287f30b3456343818a5a0e021f7c3170db50f8e18e898287b3147423b41d183a220e2185c011061500eea91803a85e30c341784337866e29ca1e6c6a312f90dee186893c86f321e4487436b84b211ea19cc68718bd02a612780a8861700642fd401f8886007a16fcaeb0a8e1b0400b888b019e2a042c18ace856f2a043088ace85672bb40cc8d6a850b222c04c408b871e2292013c7f32105005e142818d002e07b401382b3056e022c43d8af7159d0ade013808b15ee2bb2159c02701162bdc60c429181c23b22142c01716ce005c1428b3f173a21ec5bf428d967e2e7458286630f5205de2ea82c72605022e0458c4d011605dc5b684d1051a009c0458177052250d429c801718ba30f44288293884e07b2148c18d14f50a3604587a484b70bbc9d1419d858e54020bbc6d10117022c0c88177002e2e22045c08b02ee28a208bc15d13b2045c4f84177802e07b40ce8191050a067421a802702ee005c12d8665051a03dc14f956d0a6201dc14984ed173a0a445ba4293899e144c2a688510f620dec5b9428d899e08045ce425b8a262cf418e8db50fda1e9c38f8b328403177442841af8e4e2caa0cec08b141e022c2688017050a06740d785390402106c510420190a228da0d7c51313ca2784aaa87ed0f4e1c7c4ef419d934e26d443d89ae82ef05dc00b8191051905de0458017134626da091d4ff2285045e19c88e4811723740138017011650d441794f9022e14e40bb819d28ca1fb43d3854d03da109ca3287e90e5e198c5f581231a1d0676013808b02ee0a14306897f181a376c0d986652119)) (q (ReplayFast.packedGroup 6 0x131c3548d7d0a22100464289bd00ee057429e818f18e620bc634879b0f2e4e4c06c8795282a497c1e740ad80d202b40c8834124b211da0c8c49b00d202b40c881938d0a0b5450d4191802e308c2798d7d19d502b600b806908f6064457b8dd500d211ec0c88af70326066c00b82d109361a1416a8e07015a2d245ef8afe815b005c056879b1a49064e00b836919b906460c8842504de064a0c8c01708d62e540c88a2e88f720bc0e8c017015207440cd4477802e33aa212c017084911ae00b846715ee374a233c01706be28bc00b818f172910962128329084e10bc0c78173170510be00b80671445109e00b8e24884b005c0618cb886d3005c4f18cab031a2ce21afc0171ac509be00b826f031e2d2471f89ce84df005c26489ee8327005c5ab89f9031a33e2061c01729da278a034c35f06d201a4061819309060b9c07b810f04dd103662585f30be230e21b4c069032600d41af82e7021e35621afc0690326030c1b482e686670bac70842e78a56150c936878124a109be18c866306be346a11dc0171a49064e034849b03260d2c35f823b047b1a1416a91668477332c11d8f17139108ee00b834b0d7e093ca62419380d2102c0544043808628c2061cca300d202642418543146e08ec0c9844107ca137c127860d09361a146948dc71b26376c33d841f0185064e0348099032608f4199830d0906126c342854318ba34a46d9867b03de08e46e3853b077a1ed4127860d1bb61154332851b1dee3be43a2423d8a56120c19592c124a2093c306849b0d0a34a46ed82c50cf6131c332923302aa467211dc09900d2120c067849b0d0a34a44f489268327026403480351ad5045e35e891d0c1a21149264099802e37aa034c11700d2064c405809906320b14252834d09ce1d1c958888716fe182c5b34117936e01a60c9818f13b201a404c8193101608ec26f92c1047a03344e48077021e0b14331815d06321aa412784a50f920d344e988870a4217b43a3874904a2286408b8f6b08820f944559323026d08f63e48a350be6274a11dc2c5122e28a20dbc4cd1d0d01a600b819301320c647218069164e26cc16284a525e6139c3a392b116c62dec058860a80d3064c0c780170132064c721826f02ba0c6435489d71022198c1628a1d01664b044e489cd00ee07bc46f84a50f921d1c3a484e70bde1bf4933873d0e361cb40348989265208f411d8953024a18540db426f831e005c72183631445064e13782e70b32064a137cb5d05ce064c04c824f04de27fc20680cd10c6234c210c4df0a56043c22083e509fa231499c82a1026e19b40bf85791f6e3efc1cd81ed074e3ec209bc9c902e6091c04d813700a21b92206cc7913fe093c422860d015a4fd2137d2c11ab20264173851d08aa14ac195925101ee494c29e815d1a86131c13783bd1a9d0b9e054801715ee093c1734199802e06621bac017015e02b464542e7893633a4306882f05b31a148b182d5802e520a0c9c19305b20b5404c93a101ee2bdc16d8c9285ab064c16c809918ea0b54607823f17590b56960837518e1064e16c819305aa4e8407b8af701320b6c5c442d583260b9c16c809916b20b54585842516a10b56295832b258249441b48b5283270b9c16c819315ee0264206809905aa4e8407b907900ee2bdc16d8c4d03de198ca3542d595ee0b54206cdd906d24e8216ad253274203dc16d8af705aa369a0c9c19305cd0dd6295832b24a20da607b82da85cf276416c809905ce4e8407b8af705b628a2173c2d901320c644fd82e713ee4b044e489c700ee07bc995865a85cf14744fd852b0f520b6c3f580f70e3a49b492880770656271c0f787bc85b3005c04c804305b10b6e22a84c70c090b6600b866313f228b457b8a2320ee131c3f486d30ede270a14fc017193d026604c8293946e063c5ce41d1831e2e5a0cdc017146106664a78c1e81df03bcaa64099802e02642988d6b064a2bdc929829f01ee28dc62e8deb173a328c6ed80ad03321ae4817879b1a5106666f68ddb098e19941b28c0c832f371451084371afd064e0568d69019a033c51d8f908323348c0c6c0ad0f35041600b8dc08133005c6e3853b019a35ac1928af7013237ac5ce8db31bb6221c35c815d077a146c22a8e13205e1cfc37f8d2881332bdc066853b173a328c6d98ded1bb6221c067815d13d20262054c0171ac9026622a851b077a16bc70687a28127352400bc0170152066c0498766802f0264054819b0126005c0c980c7136d02660c8818d013202a40cd8093002e04145158199133e4b049298a2906ea109a0c8c0a90336119a0c6c0a90336024c3fe40a9831a005c0c89459116a02a40cb8093020a28ac0e8829313cd06360c680990322005c19185e90152065c049810514560744149cc0313e106360c680a883a302a40498ba2831b065c049818d136d0646054816901261e1a054c2e708d602a40c894590126005c082856b0a6a145c0e88a90832311ac00b82e7015206441a08323012604142b580990bd20d4c3428a15081a152c0ab914883a30da404989928323184c049899e815311ac04982e7002e04142b592c10f12494c0c8842101320a4c07b863303a2145c0498017020a02a216ac2d51b6d0a4e16d956c8323005c92982e70526064416c842f16e90b660c8801724a62dd40c8801725820b645c44293802e) (ReplayFast.packedGroup 6 0x21c2009c02b00d2003c2b589a924a6010c417819b022e178c0c98ebd065605840098ab1030a02dc1a78309019a4e14225864903fa3c120c2c6eb105e178c0e3832b20420bdc09bc185026d010e00b80428327045c03486eb105e075c2f181c7016e055c09bc0170102301a08bc0690dd6003c2b589a90326036407f8137022d06969f38a06826f064c007856b027204da0c9c0690dd60194007856b0656064609c815300a6494427a885e830b18fc449413780a612ea08bc021019a15f206cc789065649440b78807103901a6007856b00d20cac0b9852b24a2150426e855f01b227ac32281510c1a045c09b91070d36450209bc6990d2e441208bd15122161a748a340d980d214ac007856b0a821374500409d8cda17fca434069802e0cac0b9860d19d21afc8b24035802e5312007c00f065201a43dd800f00d202740c28017013a003c5378467006a1004033890f01b2063c2138d3d1856195433088571b01036600b8b5704de2e0a01ac00f14de119c04e890f006902760078a6f065201a424d81f10866064a01ac01713f209bc217400f813a00d4007811724a64e8407b8af719e2306c66f84c701b24fca08bc069013a003c0d28035022e279c5df8cf119aa33bc60d85d1126d045e034809d001e0c9419f93a101fe042c83c81a502c207c441784ad252e0934446400f801e01a41038035167e04dc0c7803513cd003e01a809d001e045c0c889e719e2335459f8c1b00fa120c1194117801e00d408b4191831e279a09bc035197d003e01a809d00d2003c65f836913cd047e59e8b0916663804598411793b632f46588cb31c02304a057c51d062902b69ba849509fa0fb42ae4035815a2bdc034809d274203dc01a80af022e0c6433182db1a362e2411c82bb04ba20b208bc53f173902be9d080f715ee069445a82cf0c1a02bc33182db1bb22fec3668c4c815f37b46068ddb03223172056c117093601a404e8685015e047c09b8663058a08b411f92c1139202b41039341104102b63678b4d015a2c6a11fc2c5047e031c10382930662132462689dd1b4d0a4e610807d1a1d08fe5a684c9171108b624d868515d226dc36483471452288426f80591052283a09bc09d00d2126c09b84df02e634a45ce82eb05de19ec4108dc707b620a46c941379a5208dc6ed411f815e045c16c818f0cc60cd416289f1023e4b0405689d2823f27c43a18a28815f01a408b8d6b015e27fc5ae80c7040e30c44068d42815f33f44ff823905760a540578d4e822f08b404e8117090608fc08f92c1026e0a4c4db8b75163638045bf4293866a063c149413789be043c29581368527286429084a4823f08fc04e82930cc6120c2958b8905b60fc407b87e90fd649b4928872f0e3a01dc1958b1b023e2c12149c09d047e063c19a852b14520b6c1f880f70fde49443a8832b13a624c44e2423f813a120c149422d813a120c5ae8117013a35ac4ff8483045a091c96089c91862353c70080af1a860d84210422d8cc60c6429583cf1ab230c416d8db501ee1fa43f5926d0e5e1c7403b811f17b104de1f2813709fa4ae208bc069013a045c35e836506c608b4178867b047e2d321b2c20709c908fe6938335047e537468d92c118410d8e116817f05e3027424d822d0d0a045c35e8663249a183426f891d0eda48da08bc117093608b4342809d00d20b1435e82d91a5219ec8d0884917390b660c78a36822f08b40bf849b0d0a02744ff811719f62d6c15d82390e0e0a5211fc33506c508de5dd93e905e108b611f8069013a08b416c8483046e2e6c5c483f11bc20d9211bc23f031e28d404e8069045a0b64331823f031e0cd41628237173e274a11fc069013a08b416c8d690a560f3c618823f17b10f3e195925101ee0b6c6ac422d8686120c295810f09be05cc4e486bd05de157c27e84912672169c336929704590b6616c809d09062e721b2c4c70cca1dbc58242d99ad60b640c78a3482ab1994263923502aa467a16ccd6b06ca35ac19a82c5061a1994263834d0e961b4c353876f0b9e2f8a11bc069068602742958161065607c492880f706ca199416c823706121af43068f0086cb063c51442d9866a0b1418686652811080e29e815d0d5225e204ec477002e027457b860d19d2126c10182d886af005c60342e7802e2e5a105c013260e5122101c82f0139064633284c706c902b618c834d12d213a4101409d8132198c0348191041602a40cd8207013a0b9c00b818f15fe02b45b142e7802e063c58a419d899a0672105c0990cc6005c0cd80a901320b9c19c82c51b5e01f62fc807d041650aa19cc01718b10b9e00b806901520264063872b058a25a42908dae83870b140d9847c832302a404c80690cc6064400b86c506ae28b410389b3066a537492989cc8323005c3628357145a284c2f88a1d089e105c90d418d95f23dda056c4cd0386067438c87dc80d301a40568a6f18c202b453780690322279c57b803514de20bc59f8cdf031a32b20c8c0ad14de01a40c88483079e0ce41ec810f05cd0f6666f84c919590f3e03480ad14de33c219cc0ad00d20ce20c8c0ad00d2064419c80ad00d229bc1b4c18f167d0ce65378cbe832302b4537806913cd036697f83d8815b005c03480ad0672275c4de8d7d00ce32742798c9101b22c9c6118c69099250cc63940d9802e32740338c910cc2))) (q (q (ReplayFast.packedGroup 6 0x30e292807f285617e41de87eb0fda1dd436b83e1277605b200ec017003a030c08f8ce115b63774162927d0fc61fbc39a87510316237c5c58c9504b2207c68e82d50f59047e061801d023e2b84229848319ce19cc162815b0ce20c3c18a81ef11be1d1c09f94c30d52379209fcd1f122e345a08fc26f0187030c35f828d047a162c01a40c3827e114c241801d0d0a06ec061811f08a6120caab85890e961b4c3a687cb0a86061c2088443038607742fa81b71cee35fa0eecd0f099635d20e1c2c5142a0b5c55d40c388a6120caab81c3047e030c0ee8362847f0d4457641c38a86120c00684df030e111c967823e837704fc241868508a600340dd8623259e0b620ddc48303760f6467841bb8a86061c2238cee827f00740e181bb058a04fc0c582f117121ba41fe879105ba24fa178c4df16fe06dc5ba844316ce133420e9132836f0c3c291841700fe17d41de83df0ef21d443908300827f0b1452983350b121d1c3a6874b24ce1cd43e586d3105a2a7c09f8ad90cca06dc55d413f848e2b3c09f8a8105e2110c06042f1958a105c2fa8e771575070e0e1833315d90a4e3428828838700740dd830f0cc60a4c93e87e90fde1cbc3a881c303162c12149c01d03762bac52982c5066a0a4c54082f1122e2b62178cacf088e137c17880c1048e1a1450a8abb0dee20a2178c33513ba2b12149c2c511be04a43e489170e922b142f68ad90e36137c3fb80770ef61d720ddc2f11521007600b801d1bbe00746f2832b003a09bc22984830ce2150c0dd81dd8a4a12920ddc2c5094a245c2908ad106622af200ec017003a37ac00e81bb0c460cac0ee84830a862bb435e934f06c1077600e833315da007600b832b003a0a340ce927d0fde1d440ee428d802e25720cec01715cd00760dd862306561af400e927d0fd21fbc3c687510dd20dec0c5819d08a62474186419d97122cac26f8b7f16ce1bdc2668ab8803b06ec31186bd003a120c48e8350803b06ec31186bd0656294c29e801d09be06742218acf158a2aec14984cd071e2a0437b91ee83770cac1468de5002e377c5708de324fa062c3f4872f088e2e4424185431a42061c0dd8dce851b005c1468deb051a0cac57683331bda0d8e2a18483088e061c1b0cd29121a376a199c18b17390a36195833324fa1fbc3a8828d06c2005c0eecc591116327c0ee8c0686c3005c4a8428d866649f43f4878d0dd21fbc3a8828d08a60d84432830c86c3114c2a18447030e0c36162830d25e6324a146c333031614945b384cd05190cce00b833315cd0d4656c84c9153d0cce1998a7b15d62b644ea851d098e0b6c1f88ac50fd21e343928852866706742238aea833b137c331932d14f61a8c56285210f521fa43698a6b033a2aea195ccf119ce005c675832b0c462a44178848310ca0f62198c443030d0cae6788ce7002e33ac54882f10906150c67783d9088e061a18acc8f192e1f4463342f183162cfa16cccad18c2033c6668cdb0cf618448fd429386f61d3c4a0426f95c2062c5c8401d94a62b6419a84c70cca29ac00e93e90edd099e0228e3106f508fe6f18d911a4e371411bc67b1051047e08f8a9f046e2b6208fc11f06f631ac4868c92823f1d243a5878b0da61ba468d84cb1b09030e6f18d271bb2243457540a3801e15ac3cc83331869010e009800f0ad6030c26e85410a56157c0218799186a1af417583e51c21010e061852b001e15ac2a084dd047e0f9402184591136204a021c0c3001e15ac26e8541047e0f940098267023e028c061800f0ad6150426e823f07ca1b2c29589eb0abe1914169860d0085099e05180c3001e15ac2a084dd047e0f94365860d0a5627ac2af864513c20b4c021425da0ca05ec7de404382e607b49aa80428147030c007856b0a82137411f83e50d9614ac2af89eb0c8a004c09d80a304ce097408fc845031e047a12ec60d04b9099e30689e104b9028e295800f0ad627ac0a8926d01464f4a12ec89903da010e021914707624472126c84513c2063c116423f801e15ac06184dd0a8214ac500422d845a2cd43308b3c823f047c116c663115905ce09c88cb168e465c34a92408273197435b8b47245a1a6c8cc40c38026003c2b581730d7e04e400b80c3028a527416982068273395c1f4937307ea04e2061c017205a183467480c3218d05ce007856b045a052c0ab8151047e14bc72b845902e62724506889b05da169c991838728aa223c25d423f802e08b40a881570c1a33a435f9243246a36341d983b12446474c105803325a108ce00b8c2b28e2358a116c00f0ad6075c09cc52f021e11644e484db1136204c20781590272026a0ebc6bf030a081a061c19303ae538c0c794ef0185082e1f68f78840f005c306896e83fb0e6c25d41d7802e30aca758cb88327005c4a54185802e24e465c82c717a5036600b8d8c802701a4375800f0ad626a41958161002607c419f882f27ae1f3404484bf0326106c0eb81850c6a49ac4a3821701b2099c18441d7867e142494b86bb24d60d420c9c06900264f5c417832b067e07c4375800f0ad626a40b084dd00561aec1848185041609320c2c5710af222ea009c06924a6003c2b5801309ba150429589eb0abe1ae42264117822e2fe43318bb8822f19843328bbc808747d48e483a32455004e03486eb24a6045c021882f0bc6019400980b7270a) (ReplayFast.packedGroup 6 0x49608a898081f3018403180e301c2203c3af400d9556003456e401b8ada38ca006c0af003600341ec848509e1003600d80af0696137c006848501fa53dc03389c916fa2e649968b71162e33bc03b84110555003605784df0036126c5278acd0906003469392cf024a2ada057c0af15d6062c6ec8d9117360d8c241845301f20484093838f1b89049e26384551a4e328415f867b09561e7439d8297181503e6241849b0d0a150c229800d03024b3c6e2838f1a4e328433d928b1816073487540af86c603e409384c11bb211545378cef1b1e04c405784831a4e13246f640af962e2d945cc80af16e104c61da8a8510da2e62093c0f906c60d2c5cd86bd0ea9049633d829281f305a400dcded15d6006c29e817914de33bc16280f905c6349c093867b0eda12a207ccd8f069633bc16280f9066a245c19a840d0f9103e62218a850117054c996401b8a7a05741ec858b0d520c4c00d8d7d0802019c28883db079e21bc1de84328037162c189834b0d8a164c67782c50cc6022c1e782070c1a115426382db0d9214741f880f90406055491a86770cf21fa4542814f0f1a0f6c838847307820efc092801a8117162c19a80fd29ee0f6c4ee84d0808b022c311804511ce018c0a6815302ae18cc0678267068208741a9818302622342133c6c122c1022e2c68623008a099c35d92eb06b61fe4011808a84cf011431186c111ce18cc0679160846f1074214858281170b542f09244808b1b5426e84830c46174411b808b09be003422980cf259e1c8426e868505b234846dd804504ce1f3c673875114de2b84188853285b3249c68a838f05b2156c8fe47218c4618442b9871f1b6e13246e346d58c461744045848308a6173c36a86850e4215cc38f84cd28fd1c8622980cf0bc2453a38fc6111a2908de36a8483046e022c22986231476033c2e786850e3a178491e471d82fe358236ac4dd0b19174606c82370c461af406c845318f516363cc89550176117c3af410b801a150c295858d021623443f245cf8b9e4a42232c67b1a1108deab48d73017604ac3af42218ba2300209fcacf071e2aea045c23708a605e4646846509361374110813f190e022c640446588a608dc00686d5190232346438c9908ca120c1b8838f259e326463586850b9e19ec8fb92df23591b562298c99191a00349678c81083a0e3c36a423788a61c74649800d0906114c26f8963259e1a146358c8d046e326238ec45319011b562298c99090631ac221868525e1022e241845306e21c7463587690faa0afc26985cf01161b5464c89d118c11c76229925f1232328a38cc6610a3a557213cc24104f2505a097c12f02065152253c1930312129c0d9847c8e0f06cc23b44cb88d6062426547038a16062425247018ada514237fc7c700f22b12161c8d50dfe17d416146ff91d236c2374ca710be62b0a372c833161e17cc5b946db920e2dc236cca7711d62b02368cf9102f6410a366c00f0ad51ade16483568d5b02a42f380a90d5a0b1423b46ad833602a415a8195033a193e120800f021a0ca4033856b0fe2193c09d8f31055d1aae0c5836486bf0d941af818b0b111a9e16085468d3f0b5411d82e70a26049c14f81cd029640da34bd503267d1a561f081cd0a8d1a1e7a090010e8205ac28c467188be515445382ed042d0ff61d691c885970b2c98c83fc8cdf052c36c4667aa72290232dd20523ca4a648dd4017802e19561898ab483b301840ec44d787621d4c3cf84d6802f005c7214633802e2562317c017287118b600b8e3e8047005c0114615802e33a2309c0170e55182e00b8a4c8c0b005ca6945ff802e529a2fdc0172939179e00b8e488bbb005c68e45af802e23fa2d5c0171821166600b8b268b2b005c64e4593802e25da2c5c0171bcd162600b8ae48b07005c6cc44d7802e135a2c0c0171b9115f600b8c688aeb005c54d4565802e32aa2a6c0171a19152e00b8d028a8f005c67c453f802e348a29dc017170514e600b8d188a6b005c6a94531802e3242296c0171ba9148e00b8c4e8a37005c5c54519802e2b6a28bc0171b51145600b8d5a8a27005c6ef41a1802e0682285c01716dd142600b8b4889e3005c5c944ed802e34f2275c017182d13a600b8cd089cf005c67044e5802e307a271c0171629136600b8c4089ab005c61544d1802e315a267c0171891132e00b8afe8987005c5e944ad802e3012253c01714e9129600b8abe88fb005c545447b802e2b4a235c01714c9113e00b8be6887b005c6df4433802e36f2217c0171595109e00b8d12884b005c5f74421802e321220dc01714fd103e00b8c9487fb005c64d43e9802e322a1f0c01718e50f6e00b8dac87b3005c57143cf802e37421bdc01716f50da600b8cd886cb005c5ca4363802e37a21b0c0171b5d0cc600b8c7c85c7272412382e2815b149c26f87f7051e02b218ac31506560cc40f0904d093e45ea1a8c1e503c641ea199d0f5217e077c8cb4331a1b2127c81a432ba31a078486d4315a12e10f484a430d936e294c0ca8b5c860301ac06e94ae85e302849e942dd8a5635f402142d9871e10748ee42d79afa01a2045c41d011509be8d88f791e95096635586ad013d08fe1758a02847b0bdc0f984e283bb005c6f741c3802e2b9c0ca8d648377005ca7341b7833a0624173416d803a02a209fc5290ed5047e1a1897b0181)) (q (ReplayFast.packedGroup 6 0x102c1a08abb1b2605dc44a86b9044e30dc48e93c71aea36149b38ccc82ef03642418d9117c61a142f081770e45083e1078abb1b1234d406c81ed032a120c5078d091b2619cc2648d84841f362406c852b041e34240bb800f1afa33340f682bb0816121469a8d85098e1c646c9420f81b2120c0f6420188ee14b407d819c83eb13fc2af41f39ee65412034cd8f14de01a20d2c387142e0e120bbc4651b1104de1ce85a7023a12241e18386825f11543f187e928260ba2089c31d115d0436385815e81e7149420d851d0a4214c407e8420811f0d5c04780f308ed023e19185e90226023c4d4810d0ad604bc0cd82b9026e087c0e6805b0d0a0b5486a4137868215ac191864b07d20cc4266867b0baa107c1c786a507ba0ee2097c54b0a7e15d418c8525099a05da089c10d011e06dc0cd40f3821a023c0cd9357036d023eaad808f05a2516492c806103aa03cc11f81ab0dce1a1416a823b053e2f7c1ab40f380c2023c92c82f505a20c8c0798085042609da079c12f01e6190c31f85ed011e496417b832321422324aad8099065e0bd49ab82d1021a08540728137022602ac716827b0cba1abc3f186fd05ce212c0be8121034a056414084db2a0506960f6819d11060fbc1e3816b07523ca209bc68505aa159c098c40d03d9044e08a827504760d5c29682c10cc2442a079c6bb025d023e047928d06820bdc191930f2ab60434097806100c607540d28077012e038c1808113042e04dc1b190a5010203ca089c59f2932071c0f9931f06c604c4165408f825e023c35d40f388d612b42128297089d02760b5841a811f04bc1a7808f03e2556c089408f81e6023c04e80e303e502760798085011e0434aad86a3025e0d3c191806101c61d7c0a881571c0e052c180821d05ce027431f86710d0a1a7c1ab409d83ea083c94d94b903da027424a861504ba44ec1d983fc83eb19c432493b3045607b20f9c213292a22a2079c32301e6526c10d40f382ae07cc17e80f303231d7c22f81f881e7052c03186a303ea07cc18282fd025e0d3c0c8820101ca01843af81f901a213f40794201aab60b5434281f305fa0434097819d0c8619142b382191412329c070875f02a208749f881ed0c2a10cc0b58f60832307cc17e84f503f1043617d86eb15ee0c8c009800f021a26f4168856b01121b9c25f80210dea115c0c8412f878204bc100819a825f0f040cd832327560a7c191902f04760c8c1ac835b05a20ad49d594ab205e0bdc17a819d05ce11dc3178105013208e43d080b3052a14b428984db025e3af47c182f712e215249f3823e8a9301340d543c181a60f04a5581b687834ed4009437b878233ba14bc525052d0dd61ba84d4833306642b24375832a29ea058c3750b3202c41bd44a589da0654252450f8b1206241b244f185d608c2104c39b07e906d618e81b50bee08220dcc7ff0371135e166864e860717041cd41f783e20ab419f945902273b2403180dd0f99040e089833f02060bbc1a981f705fa137c148c31103f301843374113820607dc0fc83050606149c21884430aa60f24287845b0ebd040e08182ad067e0a42081c1030a4e10c435c833f055a516426f83110926124411185a70cda4a5c70b4103867e4a7419f82ad0206044c481944888630cfc1ac82ef055a0a445e0835a87df3f9c7f283a91fd50f8e4858b9085c3199456b42c38ae255da156c33f05c20b3c9c1839905860f8c1568f75132a0fbc218939712be091c3af44d184464d42218c60d0782302c163909f0366316a1f7c11b27064cf430683c118160b1c88543c18cc619946eb42c3859e0b0c1f18f75073213c2161c2cf07de0f8c3318623055a19d41cc82c325da1fa43698c33073220bc1e08baa87df0f8c331862305c20ab47ba8443059e0e64218939707dd10c6221852913d50fbe21885b904461c041f744318c464d4434085710862176c1f7d31922a218a48ae43e3905e23ec16782e11eea0e649c18c1b19de135c67842e19eea11dc7ba8bc505c21a8c222882f0a9202641ab8339033a06cc1f787b70a590b861b0809929a2556c19c882f01321fa439783190cc60d5c0ce84d103660b841f144eb89d650ac27445499eea14f623b82c706ad14ce8a68627229d05de33181770d650ab616782ac8a23088c99f44d186ae248c19c42ad855a0d0c4af84d089e3317460681b312ad135e2f987ab0fd61f2c66d863119990ab6156835a89a325ec3af44ab895613445d48be889a317cc2f88ba4895736c45d385f918110f065358beb181a0f045f942ad86864c3c17684d1055a178425544d1a61e0d0c17682ad0c7212ae0a692e0895313b40c7850a88a7034c4de8042887707fc37f8548886710cc7fd900b07624022219c433202e0e8c800443387560e947ff440d881a10cc90a83a1239510ce1d483a5237110368f091ad075e47da1f8d3890abd0f6e354809887b33ca47868f271e420f3e23784d6878f3c8c0b58fe48783149403f8296866b0cd45f843bf835e2fcc0598bb2866b2ec4580426784ce35a2188c4f516bd0b8ea0687f685b73f840b58f1c85b3127424f906c857f43740f083328557244460042978be2386c40c42938a3a2132057c0af1b95099e51d8c78846f05ac5544207803a21120b4c4f70875055640e89ea829f14a4a42941c826308dc0f6412783e6021403a83c70b49) (q (ReplayFast.packedGroup 6 0x1b1c22293750132116c354898f11a2030416a8143085e04140adc23923d9050e2ee852309ce146c130840e825305440ab849500c2018c0ea94451d8e0cfc2b6895f070e10543af4127932a225c1ac8995024e449c1d388bf01c2068c10e9087032610bc8348f29040a148a093c0e3021222fa05dc09d0372066c00b82d1011e2654030835702ae088c2888ec7073e225c05d80e3117e0ecc084c3a7224d02ee1ab8017011e0b444ca81b90336088c763851102ae225c04e84af00c20e7c57b80630296054405d85a709020e1c093865303f216d4084412780460ecc22288be82130b642ee8519081e073416d40bb86b20b64343852309ce0e8c2eb409d8372066c00b82d1011e265403083570296055c0a8845d0176042404e8223024e4b342c7412784464c8c0fe41098c1a185444440bb8a2203ac30a83fd01764472075c49508b24dd436f40bb8c1a18548a383ad074602ec2bd92d7240102ee9b991de814f225c45f83b3075a445a04ec459092613cc41b401785a606e40cd80eb00c2018c0a5815702a20c9c00b829702121b9ca8a8567073a029a00bc15702960d5c0dc819b00c2027400b81090dce3dcc2b380a78d7e1a1416a9203246e0e8c8ea409d83aa4e2c2cb845d11ce0b5435f870b2489005e1ab83590372066c0758017017e17843629154802f06e40cd806300c203ac193875f014e08a40d5821b01520bec04e80e5017617b404c8e2d056a005a04ec0eb0372066c03081ab05f6054407084490c82190c31b8619203a02747ae40a7845206ac10d8903057216d4053812681e74214811817b1ee2038484183b3074e421c9b9908081d706e40cd80eb11ce0d5c0a582b505a602a42ff80f309c60d941878293069a14ec3a4810924be1d7ca1585b50a1503ce0dc819b06ae0d6407582d3015204a403080630296055c0a880f30606056c217843703221b9c22e84bb028608bc2df82f505d61e4c2f1827e8323062c2c080670a31056e9738597045e18e48a540f3804603ca094c14b0bfe239c030806301ba02f448189bd0d6a0644084815b0252142428d84c90a75056e355858882530a4c0c5847a81e717843628fc702f641ba075c357056a381c075854709aa0f8434a835903d21c4c9338337044a02ac30786bf0c3103ae0a583570372066c03082d3056a17fc079812901d503ce2d5859505260c3c07985310caa0fa408485ed0bf20d8c1c08420825307342ff809906260d343a6871706b207a2075c24f0b5e14fc272857d0d520c4c14981ef06b20d3409485390e8e1d243a6854d00ce042438d925f0e2e15d41ff81b518fe2ebc0f581e902b6197c10285ef039e1cf40758f1083730dc406981b901510dc6168808f132a034c0ab8371081a42149ad808f132a034c78980d51ee210bc57c856b13524982206c2d115ee183430a908c86e30b4404780d3029605441b8956d08162bdc3b181930c1a18549a0887d1f250dc6168808f03360d5c20d81b308fa01e41b8808f029626a410e87f905aa103220dc08f067106e60ab84550696066c229841b001e35f4200856b09ea13cc03e86e7037111560cd834b038510362068f2e889f4d542c8443ba31e45c41d1917c81b3174c06c43b187620362215c42b01b1107620e80d88827104c06c443789a60362219c43701b10ebe1d780d8885f133406c4429898a03621d5c3ab01b10ea61d480d8874f0e9c06c43a5874a03621d1c3a301b10e861d080d887230e4406c43b3876603621acc5d501b10b6616c8358865f1f1c197415589ba05520a7c443029d07b667f81ec84f30de426b410b859a09e207fc0ff0215107e1a5801c88370d2c02142d79af60b5a206c0dd0fe91016069804287fb167497d43f1829a1e0a12cc259080904de29385410972116493285c509224b340038136875b0eb406c43ef8a3a149423d43e98be62ad21eec99b031627da1e1c99f031627fa1e0c9f5031626621dccaab03122d621c7cb4f03122a8a1bac2f528c5015602a8a0a86e3129c26542d985b2418c251922c86b3415c8f284a123ed0c7618e8a34869f15041f84233883e03620eec6e50db505de96c95371d4e1204334889b070d01f619c836100fa05dc04c85f905a226f403b80670f7e50ac3f594770eea14c473980d880fb034c0bb81dd0152063c23384a909c61ab403e41dd801e15ac4de87990de21a220bbc17706ea05dc0ee84a5046638040ca842e82ef0b4419c93570e0605dc3df850e86634c6429993190c5218ac8ab432f887630f218eca210c22276218cc68502e50c165e78a5b01f62ed2174cae103163542165c903045d0aee0d588d101c90ae60d5890301c90a5e0d588c2852b01cc072428188520362057c0af1aa909de282845f1142008213ac03100a6159c2a084dd04ea0c9c03280e5283a1b9c2238127004109d61cd856d292509762d192fa84730e3c06c42278cc2217210bcae91455084e06c88e7068e089c61a8213088214a410b422b879a065438e4227868e30d437b42178a860d1ca669316842b0b543e942138ad60b543428105071e44ba107c37101b107b6952804283770ad429e81b7011e1d6ca3c4177a8ee06ea06cc0d91a6a07b44d4817682934edc57c40d982922aec0ca8a0f01b207b42e881771b2213743cc8447062221520a4c17703da05241a582dd01b105de10781ed01b2) (ReplayFast.packedGroup 6 0x93c09b820d0a82113c1ac819105a2093c09b85e108b218341bd9150841b15042f0956927aa1f0c306837b0622046c6058359245610dc5124137849e0644075814b2ad20b3c0ab87f9041a04da110c22106b22ff209bc19102ae03ac09b87f90ace093c2f0814b05b209b46f18265083a36ea084c109226909b62f0856705b215aa132c443226904de0ab80eb0322093c3fc814b2ad20b3c09b820d8b9e0d641068bfc826f03ac0c8826500c2093c2f081512742052cab482cf02ae04dc136826f20da406c13b80e301c23d6c7e2816b02f6292a13bc311242a03cc1d691ca84df17849d09569079a378c5c88dab05022f749e9830120be05ec7da426da45a405c1e68b9102d64b9c06e8f5284cb064412785e101d6052cab482cf02ae15ac3fc842f2282083621781d50b9e0d641068bc684c7173c51a424f832203ac0ab814b0d7208dc2b393df0ad6093c130c42f0539093e0ab814b032203ac35c87f9046f4ebc112c4f5103a4d543e141f583ea28e20e7c1cf07ba26c20e7c189039d005600a8195071d0876800816b1e8108261c7818f148908165538a49031e266a100d0b71e7d049e0938359037207d64c6818f14b506e60c4818b1375049e1ac81271341064605381b8824f2bd40ca8a3881e700cc0d28384817f02fc0c4818b2a1d02fe05f818f160e35aa05fc3dd0cc22672053c0bf032203ac0ab815100c6029c0798127088e0c442b381a5040e176430681cd839a07d48db83a3241507d61d383a1237d07368f591ab075a477a0d2c52706ed05fe1d483a5236d049e0ab814b01d6064409380a701e6107c0a885e1001a1af42b1922f203a41bc2b380e323f23d7424f8236826f159c16c4131a39248ac1d191f481e703ac0a5815702b603cc05f80eb02a2018c0d2854100c2049c0a58157088e038496b938f26aa258460a881d110204dc0d7821d22360ec48a740f3817e03ac0a88063034a150409381910296055c25b84f506224ebc223857b036a173c0798aea801b173c00680f383ea062c0ea40a7859a0644075814b02ae029c07986850ace04c422380e10bc205fc0c583cd22a645241d5912e82ff1a1438e81f51f8a05ec836413181e6055c0a580eb0ace029c166806100c602fc093819102a2158c1888a41040217640e681310b2e178431f817f00820b2c2b38685040a009c06e820903160f3436890d5208e44bc3718f9484131a1438e8d6b10ea350a102ca7b031630c2013c02702460e9c3b041f586b2173c5ea41cd862208042ec85630ace4e94098417f8356229c66441318d0a05fc0e6818b079a04c20e6c6850e3a0d644b5417f8d0a05fc0c58bd882ff298c52c842f041903ce373875f02ae0184166814b017e03ac0a88063034a150424d80a70322056c22380e301c2178409b93550bc612dc1ca850504ee16fc2bb81cd01e504de0ab814b01d6056c07080e3088e1d7c05f815100c6069424d80610322305425d820901f207349c7856d0aee03ce0e280f307b21b44133818b14f63e3c102817b2081029e166806100c602fc09380eb0296055c0a880a70a821b9c3af816702b6111c07185e1005604dc0bf8c150976082407c81cd271e15b42bb821d038a06bc586908b22ae0814795417fa6aa12dc1ca85050b7e073410e81af22560eac8a7415b8a820c4427c8154814f0b34342812702ae159c0538b5116aa05fc217815a814f159c1668685024e03ac0a58157014e0c442238224814f0b340308063017e049c0c880eb0296055c0a88a410ebe08040fc80a727be158c07181f5039a08720fac4f703e9029e2b38685014e08962f081d505b22e4210ec1af019e4512053c20103f217642b38685088e05a40538597274a18fc10e836d16e9087606e822f1f160a7459240a783f2176432d80a700ee08748d283af23ad08761d283a904dd029e0e680a68403149ca9540a783f2029a0e6c9030b0d029e2ec81670d0a381c1a481cd01ca01c413180a7053a21645fa41f9885e10dc5c041cd96ea176436782b50cba0d74136829725f229e41b6834d161a1d2492f8d81173902fe09381b901d6055c2218563283a1504281850109fa018403185290322052c0a881f9017e07343af83ff0b6a4e1c0a787090c7e124c072807104020b3400e832d05362f646b0842f112d0806169834904ca09b418441f981d6055c631414f85c6053a0e6ca41033e0b4a09bc541026e4f520dcc127037207340c883c2839b06440e681eb831e062455741e996a2065452341d586b2173c58041cf832a2d4a0e6c1270373064418641b5a22e449c1d19140832744541d59110832303ac16e812982a214ac92882ed24da055c07180830521049e0a88157029603ac093939f15f205440ab814b01d6049c2a18183068e4edc9cf41278a86060c17a939f00c60384468831101e903ae00b82cf01760b3402181c3033502ee1ab8017059e0b340ab81510176050435f812706b204a48aa851101d504a630686150402407a093c06102a2049c01a40bb8176005c16681570252050e3068615228d04a600b82cd00c20b3c0a8824702da049e1eb93648177005c16782cd02a2049c21782470a2a1d7c20f808326c9005e0ab801705a2027405d860d0c2a451c093c437085e160205dc09d0372066c00b82d1011e018c1ab814b02ae054405d84950252159c09385e10dbe))))) (q (q (q (ReplayFast.packedGroup 6 0x1c2c0a2416f864e086c11f9513045105163209154827b111c099c26f01d603fe35f910e818b045413786bf1ff23cea03cc447011d017e296820f06c1004e537801280af04f40cd816f081606740a28ccb059e023c0998f750bd246442b582e500ae017c16184d1018a4edc98d81c904ae03fc07b81c309b210f403c8292838708e4187912c81ff0f1c43f8e51057103160a2816f02660b3c2f482e523223dd4268805705da308c27984fd199603fc06282d9086905be09e819b01fe070c0338404827b051423a80ff027a05ba15fc2ed12d90a4e292868d0df61fbc1878c7e81ff0d1461a829300aa03fa149c36b26ae050a07fc133068a0a4c2f482cf23220b9430d860d0c2a171c15f856b225a411424f84e101fd0afe47381d8852705b40a1416f86d605b20a1c19b0286070a02cc059047244ba0a1c05503a103fe92c8142819b11e423980f709de24840b740b1833603340588f928147067430a860d108d023615f909e81130ee42ad83e8810719844da40699e3e440c06b8f8480ab015420583b50802010a02ac40b00aa01a42a1852b014603fc9369251011a020c1c5846880ab0154044832904bf031c4ca82568113015404484030197524412b80c786721c1c1ab408980aa102c184819a80ab10cc21c825f0336494c20580130d9a031c22982d70f3209e42a2808909ea1afc22580cb00aa4dbc1e0829288730d5c219c40b00d1105e31d844c84ff105c13f83ad074e46a220bd207237a0e848f344159ade4e4488c914d074a44a213ac39b0ada038c13a902a87d30fa420a91f10742483a20ac3af074a476a1f4d1c523520ea48da43b987720fa421c83ab23510ee68de9227074a479a102c433085636c20eec415031207720e7d12122620e8c8a5417182f62e22094c1cf0409022e2958d7b0252022c23592a500ee31540b880671b5636ec6f28dcf082e0ef4a8e41718a5611ac6bd8ce7180225fc1dc408b888650d454281290c46022a094cde314de11b42958d7b02e214ac6bd8129270635ac6298ce50a6e2ffa236c44714de11f4087878f0c1a11b223ed3a108d711ac6b0447b85de0bac7648231258a25ea236c10f02a6159c00f85d9039911ae2958d7b18aa29bc673812902e214dc60041a1979e2f4452d89491769030e5e58bcd14b6030c5d0400382f6000c38281a088cf05ec82d4075859a090403a858705ee0bbca31814725b911966148c27183a2c2c5d08739181d117621b8b8885c30b8454744578a8212642f587c288ab36c46e185f91885113ea39827d2a06177a1bec2c906f910e61f491c4884f176414780f2884b08e45e642e385c6378a20ac6d914f617d43744225882a137409d8224882b09e40ce84250336062420a442584f206747ba836b08430b9c0c580a8804717840119154882b0514173440f8a6a083c276412d9276103c096875e881f0b34120946305d625b2206c08f0b910fce8c2916b074a45da19dc33b0fad0fa61d883a323e10f8621785cf22810f7611c91d8836b06d40c9c193074a0ec489243d985d64d821e0cd790466160a1dcc1b304ad0326129901280d701ac06480ca84272a9c1078aa28193084c06443b7860647821ccce0f05d64aea1c7c42f0ad50e061c0838f1f6a0e9c7d5438f87660eac7d343819f663ea41d48fb886ef0ddc7d08fa9074a3ee21bbc3711f3e0ec47d5437187460eac7d1436985122a7a1b2cf071e120ec4785435d86ba3cfc1d28f4486bb0eac1d88f3c869b3ebc7e183a51f490cdea81817286270c940ab930e861f11dc331809885a707541ac85cf0312299a0c7c3b9031e0b4a184c405080201f20f4c1e9031e062455242b5a66e0ad2181c30307560e8c8e54303a45a0e948e042e38cf6349a16dc13707310b660a984390e21005e49d8159059a005a169c195149d0b2e22385e0857b0f044d7407b80f6026212bc257210a0af484083a721060eac843857b21210a8601982a0857b0e6c12b90850b7617148438691211d0a865b0838684af055c12b9087054241fc1d29081266e1f6215ac61b055d0a860ab907d04ae421c30f86992119095e9b9908104ae0a8484183a11e1e41fa150c2b504af17841508257049e178212bd3732102420c1d0907f0c3e423436e8fcf07fa41f413e825709b6139c15cc23906d10ad62ad909085431914848429d82ae0534333429b841e4732149c359242d0a464f686ed07e61cca007c52b001e4ebc2b5427fa3b60e8c8da4277831601fc497859884df179c13784c28127109404982bd084d09be2f386a684db0b6c0ef8f3684cb08fc95d411d8dde1f6c2df811c841b137420f413783220b440a880eb2742052cab48157049e178409b820d04ca0364136826f152209dc21b8cde84ef183480b922b02d608b47a992e7005a11b2137c0eb0322093c2f08137041a099406c82d102a2055c0a5826d0c1a4e841378ad90cca10dc915426f81d6064412785e1026e083413280d905a205440ab814b04da18342a093a12ad20b3c15a826f1712346c6ed86630a4a4f84835818902d605ec5148f591f865074180426f81f610dc80b426d8a4e499422c82a109710996106814b01d6064409b82d102a24e8416782b504ca173c6068a6b177e2f24292927d27c21fa407d86d317f60edc35042658cba499408b420d849e302c0ab814b01d606440a893a105a2) (ReplayFast.packedGroup 6 0x16c1738099067249f40f787e3059e212c08280b30675025601a805b064a032a01ac0350151016e01a955b015100d602c819b002e00d417d828c806b00d404c809506720d8435b8112806b0d2c00b81330d7e0b9c02d805903360de401a409b874e440203ec01705cd016e0c5819c806b03f401a4057816a0ce200bc357002e01640cd807d013e265402b805b0146026c06382de814701f404f899500ae066412b409f811e005a03ed357002d01ee1e883d51e85015689e83a1223d005e00b825f00b2066c053807a802f01640cd804506c601f4031832700c2015404f8019020204ac121829d002d027e00082ba80ab01640cd8061014e01f402a819d00ae39bc0d580c4813701640cd88e7053d01f602c819b00ae01540ce85fb02da258c61a82eb05ee015c04c823b08ee1e84296407b80ae09bc02c819b13a2085202cc07d0136034c4d4834100f6015c34282d500b2041203ec1b7013e01f404d409f8136027c57b860c813f027c04d840b01a62bdc088409f81360c94075930e8137034c0a140958c26015c2ff407d8802023c03e40938502081451a408da1060ecc1d690a680eb02341a8833280d3063c51a40439432005600a8208807f048c1b68c3c8047010c02b802300d200fc03a84db02a61afc0a088350126112c22887630c7a17a430a80a3012a02c2049c00101c603843af85e90846112203ac13b020e2264021802300d200fc12484bb0cfe01d422c93d509e6124c247809300021aea049c1a3020e112c228837f0c7a027c0fd8f6d051e0bf417b956280eb010c01186bf1eea008c02181070d7e01a411a8cc7000220bca7a4043804600ac034803f0276120c2a084dd0ab202e40838899046a4f543e1802f00ea141422f80f1008607b40b1820b089a178404d804d02160754049811701b20dea049c093069a0eac233410b821604c4116869b25cd042e21d904d1f3a05ec11640b989ba04ec05c84b926aa491a05cc02300d2156426e8541005604ec083807501c2018c44c82350f86141422f80f106161d7a011c13b00f201a405c8001004502e609d807925d6050a049d1bf23d60e94915406980d24fec09d81071132015c0498069007e02e422c84db1cae26049ea84bb022a13cc24781850d8e04348cd40b98126050c034809302ba09e40ce86e7048204ec0838057007e0184031813d004603dc0a981bd02160bac193896d12060304072807706be0d9c05c83ef28564a4c346410b8482042c092415d820e075a09ec107105609f40118327205a54943264093a5d601a609d809309ba04f435f833d00d2018415682bf0bd101a604984dd00d21afa09ec2cf0d7d04662ef80b707cd044630a80b0813b45ec1fe9168812704ec04984bb013a0444083806900c20ab43f3935c80d30cf40839021011e015c0cd927f26b606ec03441118d7e027609d815a812704ec0838898807f00fc26e85410276024c01f84dd0c1a3a8c246809c807f00fc088813b0d7e3dd415682cf26ba088c0ec41118222183402b813b03a20b3c2f4935d05ca4d2408c411180ae3dd40e8403f807e041e1678190807f041c0118111020e04f43069503027600040ae803f03b20aba0aed2ad100a1684326413d82860cf49e3860c822304ec26d81112692046425d411182760abc0888118824b26b42f2411989b619f40929323291606d2088c13b1131041e26e813b046d01d611293af02761b9c26e8541059a226425b85050a0e08944f58235022201d40de81072462202435e4075859a09040e9842d00424f4c01b8074820f0894166813b113213742a089eb07ca191407fc5d90369037e10791be813b04ec26e82cd113208944f58237037a027432281b4813b0b3444c870d0369024e3e2924680f3137411b406780ce04dc9c140678002112c0cd8189033a0c940bc8af7105e1b34200860d0c2a02c404e930e8003111c04c8093088e03fc0548001088e0a7c083800100f2111c033892f04ee01dc4e4819c80cf041c35480ff00f2111c22285830a16057405980b900ce043c4e484e900ee037c7b482510e922492083c00101fe01e42238445053e041c2c1806112c64b3c28b82390d7e44c2083c92f00fe12140ce4001888e11141b08447013210440008119088e000419c844700f202642fc942b0fd61dd4082852f088e02642908411077a4ff41ef836f00ee4d940ba810705d60bbc1188637082903fe03c8af701fe111c04c8001082204660ce8521067204141de92a081ff111c222836080f3111c2228361088e0264290841100020ce42fc942b0fd61dd4296820f00f102d6a1583608127111c000833880f34ff4082400182de01e407f9349088e111407080e301d651b40e192d9016a000451382650c7a06140e4919a8003038ca3680ff02de03840e18445000206c40f88063088e03ac0df819d027a01e420885ed04224f9408c8099018a2ebc05c815f013238b40ce81cb0fd21fac38a877501261c2c0f341c9a2ea0e948c0409381264ff4207818b0c59070ea5f8398837f250c0b7c2fb00f2111c07f813d00a234040af86bf0e16455209ec0ff088e015c4738e0680b7239c02d40ff80f2111c09e80eb030a03fa09ec13d01c606fc19380e1088a018c3cc823d070e159c10d86410c8645540a2d131074a448209ec44701c60bec075806300c2057c09e816f0c86)) (q (ReplayFast.packedGroup 6 0xfe031814f006e17640658061004a044496780fd01e2042401b80cb01e2018c0a785d901ca016c0388061004a044496780fd0c7e1a5c0e6820719920104081803e80b700dc07280cb00c2009408892cf01fa13f409b806301a2016c07881ef0c7e39ac0eb808d0d2e0734103893b144e113ca39902a83df016c01b80cb01e2009403080fd0ebe044496784fd026e018c091814f048e067634292e0830f1a1490683b3074e0c1a091c1d7011a042604a810383f210bc21b82e880b7009403080fd006e0394068806300b6053c081814081630364084914080b7009427e806300c2016c046c28f0349016e030802509fa075c09180fd006e0394068813700b651dc0a0405b816200dc030802502224b3c09b813103ee183404a8609132a0734046833100b6045a091c02500c203f401b80e501a20444967813700c602c4098810328b20ab434282e306f618340a785d9060647fa058c037028101e60bb81b4806f00042f08137004a02c41ad80e300c600dc00080eb00c2044496780fd09fe13cc27e81b50bb20e1c0bb80f303ae272494a841f028e161c13386d116b9009609b806300c206740128079000200dc07192d7259e4d241cd896103de1e642b6865901020e1c091939100020e6c32c8ec1030e023c1df914e811f0ec404741879f1a0ec47c3412384320cd45d38f8f06c901e60128123030e04dc03c41a385620cdc1cf4123a6e60092049d227238a0eb4907407987364d5419b4025833a04dc0308079041a0004071802504220404091811b026207cc76086091ae21414049412380c6067410881f1041a038c4e4800100f204dc0fe9105083e17840da914103464b6410c8257024607945d04213826206d2108c19d0bb206d4051820d80f206740c38204841345e48c183a122d908162ec81ffa24a44cc1d09114812b02548d891a5075246ea04ac09523ae0e94902409587420ebc8f24079833a01e41d383a3012a061c2ec9112812b067404a85d9000207ea0f9c063006e000409b8061019e027e98782ad288a0f6204ac0e300c600dc0008079075602540ce8137139207c40f981fd083e027c21782c7196d07f6080813702ee07ee2f081b483e7000409b811b020604c4067914f07c215ca04fc09f084a2f420f8c1d108b2051c0d2409f81c600041d5811b0206011409880cf013e068c50384ab1f820efc91c409f819e0e8c1d58371077e471a03cc095033a027c051807881f305ac109409388b603e203cc0e3026e018c0da91270bb2068c96c83870126040410c82570b4e05dc0f288a32259005e03c801683df09d400b40138026005a0f3c457002d0226044801683af109c00b408b8116005a08ec11d002d07561068016801f003c00b41d3846e005a0e8d247002d072e148801683931f0c00b41a5834a005a079c0f3002d070e3778016837f0b7400b415b82b6005a0dec733002d06ee3768016829f053c00b41b9869e005a0dbc86b002d040e0818016836310c400b415582aa005a0d6c311002d05a60b48016830f061c00b40ad815a005a0ced41d002d066e365801683330f9400b419590d2005a00fc01f002d063e1f88016830b06b400b417d8a1a005a0bcc6b1002d05d6243801682df16a400b416d9466005a0b1d3a1002d057eab4801682bb27ac00b4143a32a005a0a0d32d002d04f624180168237046c00b4133a73e005a098d3a7002d04ae9c18016824b49b400b4121a67a005a089d317002d04462a08016821b154400b410b8a9e005a083c4df002d041626e80168203149c00b40fd8a86005a078c6b9002d03ae2218016819b110400b40cb8ac6005a063c561002d03162af80168177157400b40b98ab6005a05ac557002d02ce2aa80168163154c00b40a98a56005a053c529002d028e1658016813f005ca0e8187013e0eb4891409f8bb2444204ac137012a440204cc3ad22d1025600b941d026e018c1d383ab07460254223803701c602642f0916e8133005c1d585d903461b7c96c89c928ce3e7410c8a7b1e6e051c9cf9247209a05ec24f8b12812b005c09b81870bb245aa049c0170886064c96c80e30ec1023e00b844327220a8488c8625223501fe1d3912a80fb0a64a06405f867e4e8c17785b680b71e14303405983ea2f640dc81951341015e9fb8016806b41448e584a3234d006e10280931431005e02b801700b2066c05d801a802f067400b84208037331c02f836100fe00d4099840d012a00d403e8605026601fc190809900b6149402c819b0002023c16892590dce0bd44c781f30156212c29693bd0fc61fb437e86d702fa0484a3180f70d1a01dc1fd8153003650149bf81fc812b00d403e805b026601fc04c808f0b9202543f193bd0a5902563bf823b0a5a4e4c289407f806a04cc20d805b006a026423b927d0fd21cbc0ff809e80bf00d4099808f006a026402d852500be1fb436b807f0d1a03dc04a87e90e5e027e18f823b08ee0c3c063943e80ff01fc19c4095806a04cc19082d106ea496202fc3cb00b600d4099809924fa31fc9de942b0cba017c27584cf06420b449e4405f806a023c099405b833a015e01a813300b2066ca1a8099011e015c3f487eb0f1a1dd402c819b286a0d842908325011e2bdc19c852d00be17e43308437019900d601a8f75012a067423b8317002e182c02c803503360ab414f833d07b6) (q (ReplayFast.packedGroup 6 0x2fe14480be81a3406c7f0828903be02fe4dc8af30312296205ec125017e02f47e98fd907623f5a05ed0f102d602f205fcf191e360ec478a40bd817e034485380bd215103461d8846f21820a2454c40bfa17242f405ec1e301630a2452c40ad826e00bc0c2802d024a008c018808b012e04440828025015a165c05880bd21563f54033c46f171204a403385e0817b04440828025026e025c016802f004606140568597024a02fc7ee81df01a202f452c825505124034402900e81a3402421b80c2817f094c0888105004a04dc0458097005a00c40178023030a02b42cb80b1017e02f40b58f4508de030e5c48189138102fe0ef90ca817b04dc017802d024a00c42278a56816304947fd8f3d214643840b5825303be2a7c52b828904fa20148d640ad826e00bc0c2802d024a008c018808b012e04440828025013e0d7434e9009215605ac0f281f51472263403382d2813f469c8f2900b1e8e11bc0b58a6105822a6204ec111020a0094032409ba2d245e48bd83cf1fe102664119054812f0444082802502021164301847e8117044408280250116180c496408b9ee60ff40888105004a02140198137011642b484a802300222be4032818d097e0acc028902920ea02360bd81e30119022e045836f022204140128085026e02748bc803300222be403283b3097e0acc7cc805122ee41240bd90d90416078479980d51341022e1fe8111020a009404280330116008c0088af900ca12fc1598fab00a2415c0bd90e903be02361438af281171a741fe8111020a0094042803323ca0e7434c91ea810b00cc4c8407f897616e4088839480f301fc1d9807880ff01fc1d383ad234d01fe03f91b280230024008806481070e941d1922e80ff0e8c8ec4079812a0eac1d891a280e34dcc0888105035a12d403885e3022204140d680b7096901c6082813b035a072202dc41d046628d2024c0a702ce4a0201fc45903850056082815d0196029c024815d0242016c01f8105035a05440a3815526fe01c44aa801480e304140d6811100b6051c25b81550b8a05440ae80a70256008c2f190b10d0500560888105004a057405381b700e2005498a407182220414012815d014e04840db8a19025200dc00f80de802b005420c81e880b7057405381050196012402d8105024204dc9bf92e080db0f0c186405b826e04140ac815d014e0484a8c80cb0092016c01380950d36073202dc4b302e5012631f90a4807f00f496d4037817e020c094401f886e04a200cc061004a13f408892cf0032007c01b81b50336043c079403780c2006400f8037004a044496784fd00c610fc01f870f040900fe0128111003210bc045402780da082200cc03700c2009408892cf0032009c307805b0092021401f404980e200dc09b801901ba01840128111259e016c1c080270c1e01e403f8049010b192415281b480932f640588049080e352a03fc25b261d01e6013860f00320374117807900c6071c4ca856d25760d0c763407980e200dc00c8061004a0444967805b004e183c27981b5026e018c03082a502ee19241988097010e1ad449d9463064235a2038c05b004e183c09b801901ba01840128111259e13cc27e8063083e06d4138807102ee025c04383ff0d6a24ec5209463092e03b4278873680e304dc0128111083e016c03092cf09e601e4013860f026e006406e822f004a044420f805b00c2025c043812d0339016e013860f026e006406e8037004a04440318061026201c436f82a50eca09c40438985015a00142cb8569045e016c7c58c79010a441202dc11100fe021438e805b03be4352042c0fd29f6062c1be407f82224b3c04d910280e300dc030802502224b3c01dc03b03fd01b603683a7013101b68b583a322ed016e2178bd0807700ec1d383ad222100ee89183a32225009e0128111006e032c01393a500c24b3c8a2807f2271009e01b8061004a04449678027026e006406e80370196018401d80cf013e1af201dc025022200ec03180fd00c24b3c01b80cb01e204241c482c3026e0e740b9403b806e032c07881370032037403b80250222140c28084f309fa018c030805b00e2021c042806d034a00ec07b8115000a107c14288cf065a35ac292868d01861bec04087ef288a0a8c09c86b280e3185c0308025026e13f4147811d25c1016e01b8061004a044496780cb0c6a03c400c80fd0a06140427f84fd026e018c9a587e1258a016c3af8123048e06ec1388081030e0aac906922d075247b202dc13700c6021c042806d034a051c08a82af065a03ba00cc037004a018c00c805b00e2032c27e863f1cd610fc0d2817d022a1442038c03700c2009408892cf00b6032c0788071017a062c5708a6b027e10bc04640bd9a9e35845ec842f047202361ac91e480e3009401b80cb00b603c40308111259e03f409b8b5d17222dfc58282c9085e08e48bc405b806e039402d80bd00c2009408892cf019e1784013803f8ae610bc8a085cf21e5009e013803f24120eac8ee403f87660ea48f44027a45247cc1d39210803300dc072805b017a009401f80cf00c6053c2ec801900c2044496780fd0bc20254081802700e218244ca902b066209fc7ba8e0b1b620b8c22a8413076d01c609b8063029e009408885e1140e556c2d98318804f009c1918296804f0254304833104fe009c48f842918a1) (ReplayFast.packedGroup 6 0x46434b80b7089e0074103871d23fd023e0088105011e159c1d783a123f1023e00883a1020a287c8984089813a023c000808907d24e44198409d80020272047c001011e02761fe833100660e243119294811f00040448331011e18ac88b83a12722449a047c08900020cc49c880448113188c2f040838742449a025c04b07520ebc7fd404ba0160e848004047a01e0ea480a40458002035200ac09f1e95003608080a71ef1001e11382e080030054051801901724554075800d0706000400380110cb20272003c007008a4e440a2404581724e440c94007800e011402586250172446c1d88ec0808b001c8ad80b90112023c760400d800e000494a80470146012c006856d017a48fc922923b008a0fac1cd91cd23f203840418fc7081204140a687df20dd02f60038001252a011c051804b0ada456c1f5809d87360512025d1550c4a4582023c0010ada03ac05c839b0bb207ea006c0010ada03ac2f0800d01720e6c07f400d808e00340598018808f15b42b881110d0100362b8856d018a04143404007801a038c0758019002a04141c183850ae215bc0058463000d0036051811b01d600046d880e3003202e40708015020a054c031814d00c202bc09281a9001a0a6a004c1110202116437c4007821602cc004800700560f24a884015820e0062008c011029a02f2008c0bd021a02d405c809d01e218fc4598015020e011c025801081e7041c0218129006e10ac107911281271b34037809281df024c8e89241075e4882008c15302ae1b340838011295e03bc30d93372a1a0204157827d0556045c8b140ef817e03bc135827d022e09340408183027a0d1c70340ef83023c1401b404b8bda012c2d0866b01db19440088bb680e70284967406f827a019a023c0bd017200542b380bd020e027405c8015116618d431f80f102ae054c031806f017e011c422827d0c3a20ac13d8685048a03ba023c06102a6055c05c80150bda012c08680b501da1a1416180f30d02063c2bf80470ebe2364039825881e74a3c2e382fb107e20ac20f40ed80c2054c0ab81070172005431a863f021a02d407680ef03aa526408b82fb024a4944040928f01ba0f5c23d81d881df018c030827d2a4a18741798e4d1056172c17a883b12be381a076c061002a011c12582fb0ebe236420f807305fe5482037c1070bda012c08680b501721684335806f0ca102fe05f80e581ca0ebc1d091f481cb46ac1d491c881bf444c88b83a9222102b60569010817f484c0bf91de813b22cc05f809d0bc202f400d80b901ab44d4068d113074a448a064d1e1242a0e948dc40c3811a01a41ee409d817a041405e815301860272037c06f052a2eda04ec609013a057c35e409d81924ec404e8659017a02e408381570b66034419181f72ab64a3434081d905ea3934a4c80810556045c91040d1801a44d2064c6bd2762027405f865903ee1a0406481d906464ec404e80bd017222cc083955b02ae16cc94682f51c9a52640408911022e25ac1d491fe8193196496488b30ae608848f983a1238d030e17d8608817f02fc32c8396817f041405ec0bd0bc202f400c88b3089a01e400a8566817b22cc321863f00f202c61c680250acd01a62e78068815b401c1d28ffc813f3d141d48f52813b18fc2f0409b813215ac11c842f23ad01c60388078813308cc2098a18812b18fc065407980f20252049c22b042d022e0c481ae809300941c68105014e01b422c889b03a205e4015804880db0414012838d0bc2022c0da406780ce01b2046c1e90579012608884bf09620122045c10500660e241ce83fd004600941c685e307ea05ca033c1eb061900be0ee8830803f010c094820f003d009e22c81c3028e074200fc60d003e09348df4025804e0414033802f035a06dc09b8111004a2554018c12702560b4c1314027820a019c0178169011600540dd81ad036e025c09b8111004a009c01891bb2366255400d812b003d00c60828067022200946c39373020a0444033802f035a022c04b8137096a12dc8b490a3054e20140a390e1235609f40ef8116804f0414033802f02d2022c00a81bb035a04440db8097026e0094011801100ca50f44aa81e7295e00c40ac802709664dcc049808d00360f440958042811b420c8c290ed20223d3406f407f917a0322013c1ad022212d4013936f013d019e0458097026e0414027804d00a601443cc802300ce01fc1bb905723ca05ec22e40678b9a0ddc03380990762413c04690e081334154873809902f6078c5794067a2d20ec48bc402f8116025c09b8111020a009424d809d005a00c40178023030a056405680b100ce026c84983cf212d02c67f88fef1fea4dcc1d88ff68137049424d80670b9a026c24c84b3016245b43489172816317341e78f35065605ac4c680d524fe3e6a033c125016212cc8b4917900ce45ea058c0b122d24dcc8b740b181624dcc2bd81b8816304948c6846f1e6e2b62056c105026e02740178159030a00b409280230062022c04b8111004a126c056849909664dcc05e80bf0162034406190f101bf077c52c8a61051211bc91640c384da030c0b5846f1ea503461e780d102d61a4c7ab40d183ca29841078a5f0332173c53340b1824a03440f2869d21c6080405891c081a304948e5821d06d2439205fc0d103ca037c1d89005017e3f6a06fd0191fbe)))) (q (q (ReplayFast.packedGroup 6 0x8c08280190c8a003c9b981d3037204d40a3814b0b721a0c09593730372201400c8657008e007a010c021020a4dcc0384021820a008403c4027820a009c082803f022a040422c848f04460e6a010c38d0049001608280210ace041c06685d9021602e40028157025615ac0a686cd0052060c0218129011a083c11c91ae80530014082806f004202e40ab8153006e00a432082eb05ea041c72684fb0d1500a617580350052041401080cd0172055c095814d000a012c9428040809704ac323814902660d242c282ae806f00a40828021019a02e4002815702561b34025823f006d012e17c80210af2360c06680b3021602e40ab800501da1a2a020c6cd006f0cbc0498f64806b041401080cd000a1b3401a832f02d900d60108637000a033420b8029020a02e40ab8153029a041c10c823f1e6200d4345860d04d209cc7268a27269500d634285bf0d02195c15440298042033400281050d9a0bc2010c1050ace00a40ab8107006609740028041006e043405a812b029a021c09e85ad0266531c0268055270e0082014c005008200dc014804b020a055c095814d006a18fc1fd802d0dc20abc02a813300fd0156026806a806b15ac04980348097055c09581050d9a041c99b8685058604f497d92ad00c604143ac402982ae04ac0a98105000a1b340838029266e1a14161813d25f64ab43ac804a805300dc082800502ae04ac0838093231600a430f83fd00ed00a608281570256024c0838567029a41840a9901501d2462c1e591b9019200a434b9220806f00140ab812b006e015402b40779172485202bc105012644f202ac037020e1764082800502ae04ac2b586cd266e1a14161813d255a015411c80f323bd012e0258057017e04a434c8471236500de0028099006e01560828685027a055c09586cd011900de08381050082001400881570256053436680370126176402a403580ee0ea41d0803480ef46b41d791f680ab015489740378bb20e5c15a8a1f2a0603bc01b842b0086036c09983011e7100de50c8217006e4564099830100f501060828567008204140028157025615ac0a686cd020e188c03b808701fa04cc06380a70bb2026418080931eca480c8ea80db07220e4a043c10500ff1b340334077820a0014037c15702561b34037868480c7039401b82330119010600281050d9a055c095856b0ace0534020806181fa16b40a48132808301dc8f140058002000c002913e803b000489f4005820e000404385d902ae054c0a68003020a007406e80410c1a027450f859f0eb20184002807f19e2018c8c4904b14fa1e3a031c68f227501863ac913c8083007404381070bb2055c0308153020a0104031809d8ace0112031c27d008e40b412181aa8083041c082809c803b021c00881070bb2055c095806302a6000c082801d00820276a818697072e0112020c00104fa244c66481c500820b0c2b3805701921a3c05f401d824a041c00085d900060414306801d040e05bc80980f91ea1021e0ab812b02a6000c0008107020a130405389d5150a021c3849083013a183400e88cf040e01fc6b58cb5196e32cc1428ed51dae147c0978db4813b018c0a9814d02ae0004083827d073a06f428283c514821d7a043c153150a04142b3806300c205340ab80030002041c06e808707fe027435a8a41053a141423082eb039611ec2e1926f04fa113c0408685113e0aac064409d8006000408381050c1a081c89d408f836e1b3203fc07f2ac900e601c803d0249020e15b8aea80ef08e4046404b809602b202bc05707e5011600080450106037a02bc09d07420ebc8bd404784f609f4193902c80070414083800302ae015c02383fd00ee04ac361808f0e3a0aac16490fe811f0ff488f40778bc2011e02b8157020e0414030815300c601dc7b985d9073a12f4a0692fb150a09f42b68e0b083e02240ed8081008e33bc5e38bfd17ee24345334047950a000409583050e3a011c80d4077820a000c000856701bd015e02b81570006041c0828001011e4bec03b408f8ade15b402b808f02ae000c0008107020a0e5c04f85d90b46192431082c3023d027e00080de813b45bc1d4916880af055c047812b0006041c08283fd02a6053408c859b28e602740ea80570eb20b9204ec8452239023e2f08157011e17a419e82ad05da01840a6896c811f055c0478091820e00cca06839d0bb23dcc0828153097a2a1413e841f011233bc6a58aab015e357407d8239118d023e0ab8003020a000403bc14d056a037a001c15700020dbc047800303760eec1fd8091010e21cc379930b00ee041c082800100c2054c0a680dd0ebe04cc07a8a41033e0bb417a82fd0382107c1a99449000a0684232828503660c6c65a8cb7197a080c5964003820a159c1d783a1224e027408285670742053481d81570262054c08381050146166ca39809f016e055c0988063029a054c0308107020a1d6406982af05ca340402b821f0686107c103800312f6240c7d740b7994a21dc68582c50cca45f204fc2830b2e382c04f40a382ae05342ef80b7023216f4687809f813e0a2c14390ea813f362c86c409d820a041c047856707420f441e9820f1e92053406e9059026605c47d6408f820a159c04785e101070ebc041408f811e054c54281050ace018c0a68157075e0e842fe8601025651748938107020a) (ReplayFast.packedGroup 5 0x2e42d840078016001c00dc00500b6065a005c00b003e041c010814d0036069c306401b80160b3c09e801f0056001c00a810700360c841fc8834803700c49098011804a2782005c01f020e002ca2c860c801700142f080210d0a4b8a003c011003e041c01080050002000c15681b128b203040fb802b021a18340b2800b0dee006c044807d0e02178496480bf00be03440a980dd1e9a001a00dc60d0d0a00a2008c01f020e0084002801b0002000c15681b128b200443068685011200a6171837b2441006e16d8005003e006c013c14d02bd006e226801b065e1824052802f1e9d007e0108019000a15ac00f8027063a033c014401f803e009e19f813706a60bbc94e80210ace00644968212803f00842b380190ad61b3400280cf004e04f41a08175003e457c8a2849d2255007e00f842f2291009e0678027005310bc8a240278116020a010c0970041009600381890459008e041808b06390086002806c803f15cc33d82e30e3e31aa00ac0050bc1004e00c8069011a08e421791e4801b173c5664009800a00042264005800a003400980cd0dbe00240068013143e19140e740138012159c0068001001215ac0098009001a00043668015011a10bc11c812723c9005609b812a802704f40048685036a0034000803316860982006c24f025600242b380230026002400280190ad6008400f92d90132003436f80330bb20e1c03280e70b4e013c0288ea700ea0c5412a89df0856333a006c005001a10bc36f8019013200540198af90702035c4df401f8042004c004800500321b3400680a70226007c02c801900662be41c0806500a215ac012842f003200548f280d704722882012c3a90766439c0f19178803f00cc00f4021800a006404240138012001400c86cd001a06b40b48013037a00840ac81c3009e008c50f81a28047001401d4021803250f40a38053009a026c099808c80270014009848d007a4c5400fc00502d2032c00683fd087e18fc87b4013803200cc72d400d800a002400c86cd0026007c03c800d022615ac06580f1011a10bc11c9124803f00b400f87650042029c04a88ab01750086016800900321b34010401f805a002400c86cd003e00860508064803f00243ac81950026002400c86cd019605a4078863f0ad64e94a2b8aad00420dcc055801f0032221a010c019011a10bc02e401fa6e208ba009c00900321b3400980192a964b3a009c00900321b340099399143e24aa009c01900e5002608881050332007c082801900420584054808f03da004c0cd803925ca0022010c01f0bb2050c08280f112c60064033401f803e0414012838d0369007e01080cd004e)) (q (ReplayFast.packedGroup 4 0x3fa48928f27047200140b5800c802300140248007071d003e0038005001201242b58003085e44ca004c137002a000c0049133226a1a74881400b828e002a001c14d0005002e0588003000e002c0008005001e1134024856b0d9a0054009400f8006001c005815b000215ac04780050bc2003a001c0070016000c0008005020a02e40df856b0ace17840084007800a0004003400b800200140308007803204140ab85e10ace02440224003800e000c07e85ac80070004001800a80230004002800f8186016c0464007800e000e00c80030039001e00380010017003c0334007800200140c88017027a04cc70385e104d61a141fb80811791000600f8027000a178400f800101720042000c021005204dc000800b000e001400d80cf0046484434991868023007c0128107001600041aa80110c1a001c00280cf00464922010c025026e00040058007003e041c01080050916178416192ad0036008c01580b906aa0044924402ba422461c34c921c8053000400580070052007a012c001001600840128021003e1a14000800b000e00a6002801b019e008c90f80b92495009610b83cd03120f8a000c137003e000c0008021000a17840a6802526ba1a1489e82e30556036489a4025800e381c76688b68017007c0a98162800f007c189801f000e) (q (ReplayFast.packedGroup 1 0x104400340018002000c0028140800f00540038003000a0024024856b001e002c21791408017000c00a80050092159c0da83ed000e1b342b5800b0022) (ReplayFast.packedGroup 0 0x2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32369 : (runProg 6 (evenMask 217) (s32369,get4 s32369 0) p32369).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1.H1 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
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
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [24, 60] (by decide))
  have Z1480 := (m.upC 28 0 [20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [20, 60] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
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
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4185 := (m.poolC true [13, 62] [16] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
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
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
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
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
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
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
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
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 54] [60] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6167 := (m.poolC false [6, 63] [60] 0 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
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
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6617 := (m.poolC false [39, 57] [12] 0 0 (by decide))
  have Z6619 := (m.poolC false [39, 57] [60] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [12] 0 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6701 := (m.poolC false [57, 58] [12] 0 0 (by decide))
  have Z6703 := (m.poolC false [57, 58] [60] 0 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [57, 63] [12] 0 0 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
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
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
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
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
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
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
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
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h16 h24 h60 h63 h64 h68 h76 h80 h84 h88 h100 h103 h124 h126 h127
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u12 := (R u76 Z565 76)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s32369 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4007,Z7251,(R u1 Z3 1)⟩,⟨Z1101,(R Z4859 u100 100),(R Z7795 u64 64),Z1101⟩,⟨Z1976,(R (R (R Z5407 u63 63) u84 84) u127 127),Z1976,Z1976⟩,⟨Z2776,Z6134,Z2776,Z2776⟩⟩,⟨⟨Z269,(R Z4247 u126 126),(R (R Z7503 u24 24) u88 88),Z269⟩,⟨Z1359,(R (R Z5114 u63 63) u127 127),Z1359,Z1359⟩,⟨Z2170,(R (R (R Z5550 u63 63) u100 100) u127 127),Z2170,Z2170⟩,⟨(R (R Z3046 u124 124) u127 127),(R (R Z6480 u24 24) u88 88),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨(R u76 Z488 76),Z4494,(R (R Z7634 u24 24) u88 88),(R u76 Z488 76)⟩,⟨(R u93 Z1495 93),(R Z5204 u84 84),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2320 109),(R (R Z5664 u100 100) u103 103),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3463,(R Z6708 u64 64),Z3463,Z3463⟩⟩,⟨⟨(R Z772 u80 80),(R Z4714 u126 126),(R Z7704 u64 64),(R Z772 u80 80)⟩,⟨Z1756,Z5292,Z1756,Z1756⟩,⟨(R u113 Z2516 113),(R Z5770 u100 100),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3686,Z7093,Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4124,Z7307,(R u65 Z34 65)⟩,⟨Z1167,(R (R (R Z4882 u63 63) u103 103) u127 127),Z7815,Z1167⟩,⟨Z2038,(R (R Z5453 u63 63) u127 127),Z2038,Z2038⟩,⟨(R (R Z2839 u103 103) u127 127),(R Z6230 u64 64),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z295,(R (R (R Z4310 u63 63) u84 84) u127 127),(R Z7521 u64 64),Z295⟩,⟨Z1396,(R Z5138 u100 100),Z1396,Z1396⟩,⟨Z2199,(R (R Z5583 u63 63) u127 127),Z2199,Z2199⟩,⟨(R (R u60 Z3074 60) u64 64),Z6536,(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨Z512,(R Z4547 u126 126),(R (R (R Z7651 u24 24) u64 64) u88 88),Z512⟩,⟨(R u93 Z1527 93),(R Z5227 u103 103),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2337 45),(R (R Z5697 u63 63) u127 127),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3534,(R (R Z6972 u24 24) u88 88),Z3534,Z3534⟩⟩,⟨⟨(R u16 (R Z802 u12 12) 16),(R Z4768 u84 84),(R Z7732 u64 64),(R u16 (R Z802 u12 12) 16)⟩,⟨Z1819,(R Z5316 u84 84),Z1819,Z1819⟩,⟨(R u113 Z2553 113),Z5796,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3729,Z7130,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4185 u63 63) u127 127),(R (R Z7338 u24 24) u88 88),(R u1 Z99 1)⟩,⟨(R u93 Z1281 93),Z5062,Z7840,(R u93 Z1281 93)⟩,⟨Z2070,(R Z5483 u103 103),Z2070,Z2070⟩,⟨Z2878,(R (R Z6356 u24 24) u88 88),Z2878,Z2878⟩⟩,⟨⟨Z332,(R Z4362 u126 126),Z7555,Z332⟩,⟨(R u60 Z1422 60),Z5161,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨Z2242,(R Z5608 u100 100),Z2242,Z2242⟩,⟨(R (R Z3314 u126 126) u127 127),Z6578,(R (R Z3314 u126 126) u127 127),(R (R Z3314 u126 126) u127 127)⟩⟩,⟨⟨Z554,Z4595,(R (R Z7667 u24 24) u88 88),Z554⟩,⟨(R u93 Z1582 93),Z5247,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2409 109),(R Z5723 u126 126),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3593,Z6995,Z3593,Z3593⟩⟩,⟨⟨(R Z930 u84 84),(R Z4792 u84 84),Z7752,(R Z930 u84 84)⟩,⟨(R u45 Z1880 45),(R (R Z5353 u84 84) u100 100),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u113 Z2613 113),(R (R (R Z5831 u63 63) u103 103) u127 127),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3793,Z7158,Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z172 68) 76),Z4218,Z7375,(R u76 (R u68 Z172 68) 76)⟩,⟨Z1333,(R Z5081 u84 84),Z1333,Z1333⟩,⟨(R u109 Z2128 109),(R (R Z5520 u63 63) u127 127),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u60 Z2958 60),Z6442,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R u68 Z386 68),Z4446,Z7588,(R u68 Z386 68)⟩,⟨(R u29 Z1477 29),(R (R Z5182 u63 63) u127 127),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R (R Z2289 u100 100) u124 124),Z5638,(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,⟨Z3373,Z6632,Z3373,Z3373⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4652,(R (R (R Z7684 u24 24) u64 64) u88 88),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5271 u100 100),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2485 u80 80),(R (R Z5742 u63 63) u127 127),(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3645,Z7034,Z3645,Z3645⟩⟩,⟨⟨Z993,Z4831,Z7774,Z993⟩,⟨Z1949,(R (R (R Z5380 u84 84) u100 100) u126 126),Z1949,Z1949⟩,⟨(R (R (R Z2679 u84 84) u100 100) u124 124),(R Z5858 u126 126),(R (R (R Z2679 u84 84) u100 100) u124 124),(R (R (R Z2679 u84 84) u100 100) u124 124)⟩,⟨Z3868,Z7221,Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4016,Z7258,(R u65 Z20 65)⟩,⟨(R Z1117 u24 24),(R Z4863 u100 100),Z7799,(R Z1117 u24 24)⟩,⟨Z1996,(R (R Z5413 u84 84) u126 126),Z1996,Z1996⟩,⟨(R Z2784 u126 126),Z6146,(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨Z281,(R (R Z4252 u63 63) u127 127),(R (R Z7507 u24 24) u88 88),Z281⟩,⟨Z1369,Z5120,Z1369,Z1369⟩,⟨Z2179,(R Z5560 u103 103),Z2179,Z2179⟩,⟨(R (R Z3050 u124 124) u127 127),(R (R Z6488 u24 24) u88 88),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨Z495,(R (R Z4512 u63 63) u127 127),(R (R Z7638 u24 24) u88 88),Z495⟩,⟨(R u93 Z1499 93),Z5209,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2324 109),(R (R (R Z5671 u63 63) u100 100) u127 127),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3472,Z6894,Z3472,Z3472⟩⟩,⟨⟨(R u16 Z779 16),(R (R (R Z4732 u63 63) u126 126) u127 127),Z7709,(R u16 Z779 16)⟩,⟨(R Z1762 u100 100),(R (R Z5297 u63 63) u127 127),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2521 113),(R (R (R Z5778 u63 63) u100 100) u127 127),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3707,(R (R Z7110 u24 24) u88 88),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4132,Z7311,(R u1 Z44 1)⟩,⟨Z1193,(R (R Z4888 u63 63) u127 127),Z7819,Z1193⟩,⟨Z2042,Z5458,Z2042,Z2042⟩,⟨Z2846,(R (R Z6248 u24 24) u88 88),Z2846,Z2846⟩⟩,⟨⟨Z299,Z4319,Z7529,Z299⟩,⟨Z1407,Z5142,Z1407,Z1407⟩,⟨Z2212,Z5592,Z2212,Z2212⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6544,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R Z533 u12 12),(R Z4556 u100 100),(R (R Z7655 u24 24) u88 88),(R Z533 u12 12)⟩,⟨(R u93 Z1532 93),(R Z5233 u126 126),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2357 109),(R (R (R Z5707 u63 63) u126 126) u127 127),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3559,(R (R Z6976 u24 24) u88 88),Z3559,Z3559⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4772,Z7736,(R u113 (R u65 Z866 65) 113)⟩,⟨Z1824,(R (R Z5325 u84 84) u126 126),Z1824,Z1824⟩,⟨(R u113 Z2557 113),Z5802,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3738,Z7138,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4190 u84 84),Z7344,(R u1 Z103 1)⟩,⟨(R u93 Z1293 93),Z5066,(R Z7850 u64 64),(R u93 Z1293 93)⟩,⟨(R (R Z2077 u100 100) u103 103),Z5489,(R (R Z2077 u100 100) u103 103),(R (R Z2077 u100 100) u103 103)⟩,⟨(R Z2889 u88 88),(R (R Z6402 u24 24) u88 88),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R Z348 u103 103),(R (R Z4368 u63 63) u127 127),(R (R Z7567 u24 24) u88 88),(R Z348 u103 103)⟩,⟨(R u60 Z1431 60),(R Z5166 u103 103),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨Z2247,(R Z5613 u100 100),Z2247,Z2247⟩,⟨Z3319,Z6594,Z3319,Z3319⟩⟩,⟨⟨(R u76 Z594 76),(R Z4615 u126 126),(R (R Z7671 u24 24) u88 88),(R u76 Z594 76)⟩,⟨(R Z1604 u127 127),Z5253,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u16 Z2442 16),(R Z5727 u103 103),(R u16 Z2442 16),(R u16 Z2442 16)⟩,⟨Z3615,Z7004,Z3615,Z3615⟩⟩,⟨⟨Z934,(R Z4803 u100 100),Z7756,Z934⟩,⟨(R Z1920 u103 103),(R (R (R Z5362 u63 63) u84 84) u127 127),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2617 113),Z5838,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3827,Z7167,Z3827,Z3827⟩⟩⟩,⟨⟨⟨Z218,(R Z4224 u103 103),Z7383,Z218⟩,⟨Z1342,(R (R Z5086 u84 84) u126 126),Z1342,Z1342⟩,⟨Z2144,Z5527,Z2144,Z2144⟩,⟨Z2992,(R (R Z6456 u24 24) u88 88),Z2992,Z2992⟩⟩,⟨⟨(R u1 Z408 1),(R Z4462 u126 126),Z7599,(R u1 Z408 1)⟩,⟨(R u29 Z1483 29),(R Z5188 u126 126),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2301 45),(R Z5645 u126 126),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3384,Z6656,Z3384,Z3384⟩⟩,⟨⟨Z671,(R Z4668 u126 126),Z7688,Z671⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5277 u103 103),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2494 49),(R (R Z5749 u63 63) u127 127),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3653,(R (R Z7041 u24 24) u88 88),Z3653,Z3653⟩⟩,⟨⟨(R (R Z1014 u4 4) u24 24),Z4838,Z7778,(R (R Z1014 u4 4) u24 24)⟩,⟨Z1960,(R (R Z5388 u84 84) u126 126),Z1960,Z1960⟩,⟨(R u113 Z2714 113),(R (R Z5865 u63 63) u127 127),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3876,(R (R Z7231 u24 24) u88 88),Z3876,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4029,Z7266,(R u65 Z24 65)⟩,⟨Z1139,Z4869,Z7804,Z1139⟩,⟨Z2030,Z5426,Z2030,Z2030⟩,⟨Z2797,Z6162,Z2797,Z2797⟩⟩,⟨⟨Z286,(R Z4266 u84 84),(R (R (R Z7511 u24 24) u64 64) u88 88),Z286⟩,⟨Z1381,(R (R Z5126 u63 63) u127 127),Z1381,Z1381⟩,⟨Z2184,Z5567,Z2184,Z2184⟩,⟨(R u60 Z3060 60),Z6504,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R u76 Z499 76),(R Z4522 u103 103),(R (R Z7643 u24 24) u88 88),(R u76 Z499 76)⟩,⟨(R u29 Z1503 29),Z5215,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2329,(R Z5681 u103 103),Z2329,Z2329⟩,⟨Z3505,(R (R Z6920 u24 24) u88 88),Z3505,Z3505⟩⟩,⟨⟨(R u16 Z786 16),Z4755,Z7716,(R u16 Z786 16)⟩,⟨Z1774,(R (R Z5302 u63 63) u127 127),Z1774,Z1774⟩,⟨(R u49 Z2526 49),(R (R (R Z5785 u63 63) u100 100) u127 127),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3715,(R (R Z7114 u24 24) u88 88),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4156,Z7318,(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z1198 u88 88),(R (R Z4897 u63 63) u127 127),(R Z7826 u64 64),(R Z1198 u88 88)⟩,⟨Z2046,(R (R Z5463 u63 63) u127 127),Z2046,Z2046⟩,⟨(R (R Z2866 u24 24) u64 64),Z6262,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨Z310,(R Z4332 u100 100),Z7535,Z310⟩,⟨Z1411,(R Z5148 u100 100),Z1411,Z1411⟩,⟨Z2231,Z5599,Z2231,Z2231⟩,⟨(R Z3180 u64 64),Z6560,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u76 Z543 76),(R (R Z4560 u100 100) u103 103),(R (R (R Z7659 u24 24) u64 64) u88 88),(R u76 Z543 76)⟩,⟨(R u29 Z1554 29),Z5238,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2364 109),(R Z5711 u100 100),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3569,(R (R (R Z6981 u24 24) u64 64) u88 88),Z3569,Z3569⟩⟩,⟨⟨Z883,Z4777,Z7741,Z883⟩,⟨Z1832,(R Z5336 u84 84),Z1832,Z1832⟩,⟨(R u49 Z2587 49),(R (R Z5813 u63 63) u127 127),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3759,Z7143,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4196,Z7356,(R u68 (R u65 Z117 65) 68)⟩,⟨Z1315,(R Z5071 u126 126),Z1315,Z1315⟩,⟨(R (R Z2081 u100 100) u103 103),Z5495,(R (R Z2081 u100 100) u103 103),(R (R Z2081 u100 100) u103 103)⟩,⟨(R u113 Z2927 113),Z6414,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z352 u103 103),(R (R Z4420 u63 63) u127 127),(R (R Z7572 u24 24) u88 88),(R Z352 u103 103)⟩,⟨(R u76 Z1451 76),Z5172,(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R u60 Z2254 60),Z5620,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨Z3331,Z6612,Z3331,Z3331⟩⟩,⟨⟨(R u76 (R u68 Z605 68) 76),(R Z4627 u103 103),(R (R Z7675 u24 24) u88 88),(R u76 (R u68 Z605 68) 76)⟩,⟨Z1645,(R Z5260 u103 103),Z1645,Z1645⟩,⟨Z2467,Z5732,Z2467,Z2467⟩,⟨Z3619,Z7013,Z3619,Z3619⟩⟩,⟨⟨Z959,(R Z4811 u126 126),Z7766,Z959⟩,⟨Z1936,(R Z5367 u84 84),Z1936,Z1936⟩,⟨(R u60 Z2646 60),Z5843,(R u60 Z2646 60),(R u60 Z2646 60)⟩,⟨Z3854,Z7204,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4231,(R Z7396 u64 64),(R u65 Z232 65)⟩,⟨Z1348,Z5093,Z1348,Z1348⟩,⟨Z2156,Z5535,Z2156,Z2156⟩,⟨(R Z2996 u124 124),(R (R Z6464 u24 24) u88 88),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4467 u63 63) u127 127),Z7612,(R u65 Z441 65)⟩,⟨(R u93 Z1487 93),(R Z5195 u84 84),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2312 45),(R (R (R Z5652 u63 63) u126 126) u127 127),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3417,Z6676,Z3417,Z3417⟩⟩,⟨⟨(R Z719 u80 80),(R (R Z4690 u63 63) u127 127),Z7694,(R Z719 u80 80)⟩,⟨Z1723,Z5281,Z1723,Z1723⟩,⟨(R u113 Z2508 113),(R Z5757 u100 100),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3672,(R (R Z7083 u24 24) u88 88),Z3672,Z3672⟩⟩,⟨⟨(R u93 Z1070 93),(R (R Z4848 u63 63) u127 127),Z7782,(R u93 Z1070 93)⟩,⟨Z1967,(R (R Z5393 u84 84) u103 103),Z1967,Z1967⟩,⟨Z2748,(R (R Z6056 u24 24) u88 88),Z2748,Z2748⟩,⟨Z3881,Z7239,Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4044 u126 126),Z7276,(R u65 Z28 65)⟩,⟨(R Z1144 u88 88),(R (R Z4875 u63 63) u127 127),Z7809,(R Z1144 u88 88)⟩,⟨Z2034,(R Z5441 u126 126),Z2034,Z2034⟩,⟨(R (R Z2834 u103 103) u127 127),(R (R Z6188 u24 24) u88 88),(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨Z290,(R Z4290 u84 84),Z7516,Z290⟩,⟨Z1385,Z5131,Z1385,Z1385⟩,⟨Z2188,(R (R Z5576 u63 63) u127 127),Z2188,Z2188⟩,⟨(R u60 Z3067 60),Z6524,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z503,Z4532,(R (R Z7647 u24 24) u88 88),Z503⟩,⟨(R u29 Z1507 29),(R Z5220 u126 126),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2333 45),Z5688,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3515,Z6952,Z3515,Z3515⟩⟩,⟨⟨(R u16 Z793 16),(R Z4760 u103 103),Z7721,(R u16 Z793 16)⟩,⟨(R (R Z1813 u100 100) u103 103),(R Z5308 u126 126),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u113 Z2549 113),(R Z5791 u103 103),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3721,Z7119,Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4172,(R (R Z7332 u24 24) u88 88),(R u65 Z68 65)⟩,⟨(R u29 Z1255 29),(R Z5057 u84 84),Z7833,(R u29 Z1255 29)⟩,⟨Z2050,Z5474,Z2050,Z2050⟩,⟨Z2871,Z6278,Z2871,Z2871⟩⟩,⟨⟨Z323,Z4343,Z7546,Z323⟩,⟨Z1415,(R (R Z5155 u100 100) u126 126),Z1415,Z1415⟩,⟨Z2238,Z5603,Z2238,Z2238⟩,⟨Z3310,Z6570,Z3310,Z3310⟩⟩,⟨⟨(R u76 Z547 76),(R (R Z4584 u100 100) u126 126),(R (R Z7663 u24 24) u88 88),(R u76 Z547 76)⟩,⟨(R u29 Z1565 29),Z5242,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2386 45),Z5718,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3578,Z6990,Z3578,Z3578⟩⟩,⟨⟨Z901,(R Z4787 u84 84),Z7746,Z901⟩,⟨(R Z1843 u4 4),(R Z5345 u84 84),(R Z1843 u4 4),(R Z1843 u4 4)⟩,⟨(R u113 Z2603 113),(R Z5824 u103 103),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3764,Z7152,Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4211,Z7365,(R u65 Z127 65)⟩,⟨Z1327,(R Z5076 u84 84),Z1327,Z1327⟩,⟨(R u109 Z2110 109),(R (R Z5502 u63 63) u127 127),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u113 Z2939 113),Z6424,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u16 Z362 16),Z4435,Z7579,(R u16 Z362 16)⟩,⟨(R u29 Z1471 29),(R (R Z5177 u63 63) u127 127),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2269,(R Z5627 u103 103),Z2269,Z2269⟩,⟨Z3339,Z6620,Z3339,Z3339⟩⟩,⟨⟨(R (R u76 Z614 76) u80 80),(R (R Z4643 u103 103) u126 126),(R (R Z7680 u24 24) u88 88),(R (R u76 Z614 76) u80 80)⟩,⟨(R (R Z1656 u80 80) u88 88),Z5264,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨Z2475,(R (R Z5737 u63 63) u127 127),Z2475,Z2475⟩,⟨Z3635,Z7024,Z3635,Z3635⟩⟩,⟨⟨(R Z985 u84 84),(R (R Z4825 u63 63) u127 127),Z7770,(R Z985 u84 84)⟩,⟨Z1945,(R (R (R Z5372 u63 63) u84 84) u127 127),Z1945,Z1945⟩,⟨(R (R Z2675 u100 100) u124 124),(R (R Z5849 u63 63) u127 127),(R (R Z2675 u100 100) u124 124),(R (R Z2675 u100 100) u124 124)⟩,⟨Z3861,Z7209,Z3861,Z3861⟩⟩⟩,⟨⟨⟨Z261,Z4236,Z7495,Z261⟩,⟨Z1355,(R Z5100 u126 126),Z1355,Z1355⟩,⟨Z2160,(R (R Z5541 u63 63) u127 127),Z2160,Z2160⟩,⟨(R u60 Z3007 60),(R (R Z6472 u24 24) u88 88),(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩,⟨⟨Z469,Z4486,Z7628,Z469⟩,⟨(R u93 Z1491 93),(R (R Z5200 u84 84) u103 103),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2316 109),Z5658,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3456,Z6703,Z3456,Z3456⟩⟩,⟨⟨Z724,(R Z4702 u126 126),Z7698,Z724⟩,⟨Z1735,(R Z5286 u103 103),Z1735,Z1735⟩,⟨(R u113 Z2512 113),(R (R Z5763 u100 100) u103 103),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3679,Z7088,Z3679,Z3679⟩⟩,⟨⟨(R u93 Z1083 93),Z4854,(R Z7786 u64 64),(R u93 Z1083 93)⟩,⟨Z1972,(R (R Z5401 u84 84) u126 126),Z1972,Z1972⟩,⟨Z2754,Z6114,Z2754,Z2754⟩,⟨(R Z3988 u84 84),(R Z7247 u64 64),(R Z3988 u84 84),(R Z3988 u84 84)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4008,Z7254,(R u1 Z12 1)⟩,⟨Z1102,(R (R Z4860 u100 100) u103 103),(R Z7796 u64 64),Z1102⟩,⟨Z1983,(R Z5408 u84 84),Z1983,Z1983⟩,⟨(R Z2781 u126 126),Z6136,(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨Z275,(R Z4248 u126 126),(R (R Z7504 u24 24) u88 88),Z275⟩,⟨Z1360,Z5116,Z1360,Z1360⟩,⟨Z2171,Z5553,Z2171,Z2171⟩,⟨(R (R Z3047 u124 124) u127 127),(R (R Z6482 u24 24) u88 88),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R u76 Z489 76),(R Z4507 u126 126),(R (R Z7635 u24 24) u88 88),(R u76 Z489 76)⟩,⟨(R u93 Z1496 93),(R (R Z5206 u84 84) u126 126),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2321 109),(R Z5667 u100 100),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3464,Z6887,Z3464,Z3464⟩⟩,⟨⟨(R Z773 u80 80),(R (R Z4719 u63 63) u127 127),Z7705,(R Z773 u80 80)⟩,⟨(R Z1759 u100 100),Z5293,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u113 Z2517 113),(R (R Z5772 u100 100) u126 126),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3689,(R Z7106 u64 64),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4126 u84 84),(R (R Z7308 u24 24) u88 88),(R u1 Z40 1)⟩,⟨(R Z1169 u24 24),Z4884,(R Z7816 u64 64),(R Z1169 u24 24)⟩,⟨Z2039,(R Z5454 u100 100),Z2039,Z2039⟩,⟨Z2840,(R Z6232 u64 64),Z2840,Z2840⟩⟩,⟨⟨Z296,Z4314,Z7522,Z296⟩,⟨Z1401,Z5139,Z1401,Z1401⟩,⟨Z2209,(R (R (R Z5586 u63 63) u126 126) u127 127),Z2209,Z2209⟩,⟨(R (R u60 Z3075 60) u64 64),Z6538,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨Z529,(R Z4548 u126 126),(R (R Z7652 u24 24) u88 88),Z529⟩,⟨(R u93 Z1528 93),Z5228,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2338 45),(R Z5700 u126 126),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3536,(R (R Z6973 u24 24) u88 88),Z3536,Z3536⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4769,Z7733,(R u49 (R u1 Z840 1) 49)⟩,⟨Z1820,(R (R Z5317 u84 84) u100 100),Z1820,Z1820⟩,⟨(R u113 Z2554 113),Z5798,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3733,Z7131,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4186 u63 63) u127 127),(R (R Z7339 u24 24) u88 88),(R u1 Z100 1)⟩,⟨(R u93 Z1286 93),(R Z5063 u100 100),(R Z7841 u64 64),(R u93 Z1286 93)⟩,⟨Z2071,(R Z5484 u103 103),Z2071,Z2071⟩,⟨Z2880,Z6366,Z2880,Z2880⟩⟩,⟨⟨Z334,(R Z4363 u126 126),(R Z7556 u64 64),Z334⟩,⟨Z1424,(R Z5163 u126 126),Z1424,Z1424⟩,⟨Z2243,(R (R Z5609 u100 100) u103 103),Z2243,Z2243⟩,⟨(R (R Z3315 u124 124) u127 127),Z6580,(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩,⟨⟨Z555,Z4596,(R (R Z7668 u24 24) u88 88),Z555⟩,⟨(R u93 Z1590 93),(R Z5250 u103 103),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2412 109),(R (R Z5724 u63 63) u127 127),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3594,Z6999,Z3594,Z3594⟩⟩,⟨⟨(R Z931 u84 84),(R Z4794 u84 84),(R Z7753 u64 64),(R Z931 u84 84)⟩,⟨(R u109 Z1905 109),(R (R Z5355 u84 84) u103 103),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2614 113),(R (R Z5833 u103 103) u126 126),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3794,Z7160,Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z178 68) 76),Z4219,Z7377,(R u76 (R u68 Z178 68) 76)⟩,⟨Z1335,(R Z5082 u84 84),Z1335,Z1335⟩,⟨Z2133,(R Z5522 u100 100),Z2133,Z2133⟩,⟨(R u60 Z2959 60),(R (R Z6450 u24 24) u88 88),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u68 Z392 68),Z4450,Z7590,(R u68 Z392 68)⟩,⟨(R u29 Z1479 29),Z5183,(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨(R u45 Z2297 45),Z5639,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3375,Z6636,Z3375,Z3375⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4655,(R (R Z7685 u24 24) u88 88),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5272 u100 100),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2486 u80 80),(R Z5745 u126 126),(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3647,(R Z7035 u64 64),Z3647,Z3647⟩⟩,⟨⟨Z998,Z4833,(R Z7775 u64 64),Z998⟩,⟨Z1950,(R (R (R (R Z5381 u63 63) u84 84) u100 100) u127 127),Z1950,Z1950⟩,⟨(R (R (R Z2680 u84 84) u100 100) u124 124),(R (R Z5859 u63 63) u127 127),(R (R (R Z2680 u84 84) u100 100) u124 124),(R (R (R Z2680 u84 84) u100 100) u124 124)⟩,⟨Z3873,(R (R Z7227 u24 24) u88 88),Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4019 u103 103),Z7259,(R u65 Z21 65)⟩,⟨(R Z1119 u24 24),(R Z4864 u100 100),Z7800,(R Z1119 u24 24)⟩,⟨Z1998,(R (R (R Z5414 u63 63) u84 84) u127 127),Z1998,Z1998⟩,⟨(R Z2785 u126 126),Z6154,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z282,(R Z4254 u84 84),(R (R Z7508 u24 24) u88 88),Z282⟩,⟨Z1370,Z5122,Z1370,Z1370⟩,⟨Z2180,(R Z5561 u103 103),Z2180,Z2180⟩,⟨(R u60 Z3054 60),(R (R (R Z6492 u24 24) u64 64) u88 88),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R u76 Z496 76),(R Z4516 u100 100),(R (R Z7640 u24 24) u88 88),(R u76 Z496 76)⟩,⟨Z1500,Z5211,Z1500,Z1500⟩,⟨(R u109 Z2325 109),Z5673,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3489,Z6895,Z3489,Z3489⟩⟩,⟨⟨(R u16 Z780 16),Z4751,Z7710,(R u16 Z780 16)⟩,⟨Z1763,Z5298,Z1763,Z1763⟩,⟨(R u49 Z2523 49),(R Z5779 u100 100),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3708,(R (R Z7111 u24 24) u88 88),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4136,Z7313,(R u1 Z45 1)⟩,⟨(R Z1195 u88 88),(R (R Z4893 u63 63) u127 127),Z7820,(R Z1195 u88 88)⟩,⟨Z2043,Z5459,Z2043,Z2043⟩,⟨Z2852,Z6256,Z2852,Z2852⟩⟩,⟨⟨Z300,Z4323,Z7532,Z300⟩,⟨Z1408,Z5144,Z1408,Z1408⟩,⟨Z2213,Z5593,Z2213,Z2213⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6546,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u76 Z539 76),(R (R Z4557 u100 100) u103 103),(R (R Z7656 u24 24) u88 88),(R u76 Z539 76)⟩,⟨(R u93 Z1534 93),(R (R Z5234 u63 63) u127 127),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2359 109),(R Z5708 u100 100),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3563,(R (R Z6978 u24 24) u88 88),Z3563,Z3563⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4773,Z7738,(R u113 (R u65 Z872 65) 113)⟩,⟨Z1826,(R (R (R Z5326 u63 63) u84 84) u127 127),Z1826,Z1826⟩,⟨(R u113 Z2558 113),(R (R Z5806 u63 63) u127 127),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3739,Z7139,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4192 u84 84),Z7345,(R u1 Z104 1)⟩,⟨(R u93 Z1299 93),Z5067,(R Z7851 u64 64),(R u93 Z1299 93)⟩,⟨(R (R Z2078 u100 100) u103 103),Z5490,(R (R Z2078 u100 100) u103 103),(R (R Z2078 u100 100) u103 103)⟩,⟨(R Z2891 u88 88),(R (R Z6404 u24 24) u88 88),(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨(R Z349 u103 103),Z4403,(R (R Z7569 u24 24) u88 88),(R Z349 u103 103)⟩,⟨Z1440,(R Z5167 u103 103),Z1440,Z1440⟩,⟨(R u60 Z2248 60),(R (R Z5615 u100 100) u126 126),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z3320,Z6604,Z3320,Z3320⟩⟩,⟨⟨(R u76 (R u68 Z599 68) 76),(R Z4616 u126 126),(R (R (R Z7672 u24 24) u64 64) u88 88),(R u76 (R u68 Z599 68) 76)⟩,⟨Z1606,(R Z5256 u126 126),Z1606,Z1606⟩,⟨(R u16 Z2453 16),(R Z5728 u103 103),(R u16 Z2453 16),(R u16 Z2453 16)⟩,⟨Z3616,Z7009,Z3616,Z3616⟩⟩,⟨⟨Z936,Z4804,Z7757,Z936⟩,⟨Z1924,(R Z5364 u84 84),Z1924,Z1924⟩,⟨Z2626,Z5839,Z2626,Z2626⟩,⟨Z3829,(R Z7171 u64 64),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4226,Z7385,(R u65 Z221 65)⟩,⟨Z1344,(R (R (R Z5087 u63 63) u84 84) u127 127),Z1344,Z1344⟩,⟨Z2145,(R (R Z5531 u63 63) u127 127),Z2145,Z2145⟩,⟨(R (R Z2993 u124 124) u126 126),(R (R Z6458 u24 24) u88 88),(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨(R u1 Z420 1),(R Z4463 u126 126),Z7603,(R u1 Z420 1)⟩,⟨(R u93 Z1484 93),(R (R Z5189 u63 63) u127 127),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2302 45),(R (R Z5646 u63 63) u127 127),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3385,Z6660,Z3385,Z3385⟩⟩,⟨⟨(R u16 Z682 16),(R (R Z4670 u63 63) u127 127),Z7689,(R u16 Z682 16)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5278,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2505 49),(R (R (R Z5752 u63 63) u126 126) u127 127),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3654,Z7050,Z3654,Z3654⟩⟩,⟨⟨(R (R Z1015 u4 4) u24 24),(R Z4839 u100 100),Z7779,(R (R Z1015 u4 4) u24 24)⟩,⟨Z1962,(R (R (R Z5389 u63 63) u84 84) u127 127),Z1962,Z1962⟩,⟨Z2731,(R (R (R Z5868 u63 63) u126 126) u127 127),Z2731,Z2731⟩,⟨Z3877,(R (R Z7232 u24 24) u88 88),Z3877,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4031,Z7269,(R u65 Z25 65)⟩,⟨Z1140,Z4871,Z7805,Z1140⟩,⟨Z2031,Z5432,Z2031,Z2031⟩,⟨Z2803,(R Z6167 u64 64),Z2803,Z2803⟩⟩,⟨⟨Z287,(R (R Z4276 u84 84) u100 100),Z7512,Z287⟩,⟨Z1382,(R Z5128 u100 100),Z1382,Z1382⟩,⟨Z2185,(R (R Z5571 u63 63) u127 127),Z2185,Z2185⟩,⟨(R u60 Z3061 60),Z6508,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R u76 Z500 76),(R Z4524 u103 103),(R (R Z7644 u24 24) u88 88),(R u76 Z500 76)⟩,⟨(R u29 Z1504 29),Z5216,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2330 45),(R Z5682 u103 103),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3508,(R (R Z6947 u24 24) u88 88),Z3508,Z3508⟩⟩,⟨⟨(R u16 Z787 16),Z4757,(R Z7717 u64 64),(R u16 Z787 16)⟩,⟨Z1788,Z5303,Z1788,Z1788⟩,⟨(R u49 Z2528 49),(R (R (R (R Z5788 u63 63) u100 100) u126 126) u127 127),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3716,(R (R Z7115 u24 24) u88 88),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4160 u103 103),(R (R Z7320 u24 24) u88 88),(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z1199 u88 88),(R Z4899 u126 126),Z7830,(R Z1199 u88 88)⟩,⟨Z2047,(R Z5464 u100 100),Z2047,Z2047⟩,⟨Z2867,Z6266,Z2867,Z2867⟩⟩,⟨⟨Z320,Z4334,Z7536,Z320⟩,⟨Z1412,(R Z5150 u100 100),Z1412,Z1412⟩,⟨Z2235,(R Z5600 u103 103),Z2235,Z2235⟩,⟨(R Z3181 u64 64),Z6564,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u76 Z544 76),(R Z4564 u100 100),(R (R Z7660 u24 24) u88 88),(R u76 Z544 76)⟩,⟨(R u29 Z1555 29),(R Z5239 u103 103),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2382,(R Z5713 u100 100),Z2382,Z2382⟩,⟨Z3570,Z6983,Z3570,Z3570⟩⟩,⟨⟨Z894,Z4779,Z7742,Z894⟩,⟨Z1835,(R (R (R Z5339 u63 63) u84 84) u127 127),Z1835,Z1835⟩,⟨(R u49 Z2588 49),(R (R (R Z5816 u63 63) u126 126) u127 127),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3761,Z7145,Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4202,Z7362,(R u68 (R u65 Z118 65) 68)⟩,⟨Z1321,(R (R Z5072 u63 63) u127 127),Z1321,Z1321⟩,⟨Z2083,(R Z5497 u126 126),Z2083,Z2083⟩,⟨(R u113 Z2928 113),Z6416,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z353,Z4426,(R (R Z7575 u24 24) u88 88),Z353⟩,⟨(R (R Z1461 u84 84) u124 124),Z5173,(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u60 Z2256 60),(R Z5623 u126 126),(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨Z3333,Z6614,Z3333,Z3333⟩⟩,⟨⟨(R u76 (R u68 Z606 68) 76),(R Z4630 u103 103),(R (R Z7676 u24 24) u88 88),(R u76 (R u68 Z606 68) 76)⟩,⟨(R (R Z1653 u80 80) u88 88),Z5261,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨Z2469,Z5733,Z2469,Z2469⟩,⟨Z3620,Z7016,Z3620,Z3620⟩⟩,⟨⟨Z979,(R (R Z4812 u63 63) u127 127),(R Z7767 u64 64),Z979⟩,⟨Z1937,(R Z5368 u84 84),Z1937,Z1937⟩,⟨Z2647,(R Z5845 u126 126),Z2647,Z2647⟩,⟨Z3858,Z7205,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4232,(R (R Z7489 u24 24) u88 88),(R u65 Z233 65)⟩,⟨Z1351,Z5096,Z1351,Z1351⟩,⟨Z2157,Z5537,Z2157,Z2157⟩,⟨(R (R Z2998 u124 124) u126 126),(R (R Z6466 u24 24) u88 88),(R (R Z2998 u124 124) u126 126),(R (R Z2998 u124 124) u126 126)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4468 u63 63) u127 127),Z7616,(R u65 Z447 65)⟩,⟨(R u93 Z1488 93),(R Z5196 u84 84),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2313 109),(R Z5653 u100 100),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3422,Z6680,Z3422,Z3422⟩⟩,⟨⟨(R Z720 u80 80),(R (R Z4691 u63 63) u127 127),Z7695,(R Z720 u80 80)⟩,⟨Z1729,(R Z5283 u126 126),Z1729,Z1729⟩,⟨(R u113 Z2509 113),(R (R Z5759 u100 100) u126 126),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3674,Z7084,Z3674,Z3674⟩⟩,⟨⟨(R u93 Z1076 93),Z4850,Z7783,(R u93 Z1076 93)⟩,⟨Z1969,(R (R (R (R Z5396 u63 63) u84 84) u103 103) u127 127),Z1969,Z1969⟩,⟨Z2749,Z6068,Z2749,Z2749⟩,⟨Z3980,Z7240,Z3980,Z3980⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4046 u63 63) u127 127),Z7281,(R u65 Z29 65)⟩,⟨(R Z1145 u88 88),(R Z4876 u103 103),(R Z7811 u64 64),(R Z1145 u88 88)⟩,⟨Z2035,(R (R Z5442 u63 63) u127 127),Z2035,Z2035⟩,⟨(R Z2835 u127 127),Z6200,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨Z291,(R Z4298 u84 84),Z7517,Z291⟩,⟨Z1388,Z5133,Z1388,Z1388⟩,⟨Z2189,Z5577,Z2189,Z2189⟩,⟨(R u60 Z3068 60),Z6528,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨Z504,Z4535,(R (R Z7648 u24 24) u88 88),Z504⟩,⟨(R u29 Z1508 29),(R (R Z5221 u63 63) u127 127),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2334 45),(R (R Z5692 u63 63) u127 127),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3528,Z6953,Z3528,Z3528⟩⟩,⟨⟨(R u16 Z797 16),Z4761,(R Z7722 u64 64),(R u16 Z797 16)⟩,⟨(R (R Z1814 u100 100) u103 103),(R (R Z5309 u63 63) u127 127),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u113 Z2550 113),(R Z5792 u103 103),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3722,Z7121,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4176,(R (R Z7334 u24 24) u88 88),(R u65 Z69 65)⟩,⟨(R u29 Z1260 29),Z5058,(R Z7836 u64 64),(R u29 Z1260 29)⟩,⟨Z2052,Z5475,Z2052,Z2052⟩,⟨Z2872,Z6284,Z2872,Z2872⟩⟩,⟨⟨Z328,Z4346,Z7549,Z328⟩,⟨(R u60 Z1417 60),(R (R (R Z5156 u63 63) u100 100) u127 127),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2239,Z5604,Z2239,Z2239⟩,⟨(R (R (R Z3311 u124 124) u126 126) u127 127),Z6572,(R (R (R Z3311 u124 124) u126 126) u127 127),(R (R (R Z3311 u124 124) u126 126) u127 127)⟩⟩,⟨⟨(R u76 Z548 76),(R (R (R Z4587 u63 63) u100 100) u127 127),(R (R Z7664 u24 24) u88 88),(R u76 Z548 76)⟩,⟨(R u29 Z1567 29),Z5243,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2393 45),Z5719,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3579,(R Z6991 u64 64),Z3579,Z3579⟩⟩,⟨⟨Z907,(R Z4788 u84 84),Z7748,Z907⟩,⟨Z1871,(R Z5347 u84 84),Z1871,Z1871⟩,⟨(R u113 Z2604 113),(R (R (R Z5827 u63 63) u103 103) u127 127),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3767,Z7154,Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4212,Z7367,(R u65 Z128 65)⟩,⟨Z1329,(R Z5077 u84 84),Z1329,Z1329⟩,⟨(R u109 Z2116 109),(R (R Z5505 u63 63) u127 127),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2942,Z6426,Z2942,Z2942⟩⟩,⟨⟨(R u16 Z368 16),(R Z4439 u103 103),Z7581,(R u16 Z368 16)⟩,⟨(R u29 Z1472 29),Z5178,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u76 Z2272 76),(R (R (R Z5631 u63 63) u103 103) u127 127),(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3341,Z6624,Z3341,Z3341⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4644 u103 103) u126 126),(R (R (R Z7681 u24 24) u64 64) u88 88),(R u45 (R u29 Z628 29) 45)⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z5266 u126 126),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨Z2478,Z5738,Z2478,Z2478⟩,⟨Z3637,Z7025,Z3637,Z3637⟩⟩,⟨⟨(R Z986 u84 84),Z4827,Z7771,(R Z986 u84 84)⟩,⟨Z1946,(R (R (R Z5374 u84 84) u100 100) u103 103),Z1946,Z1946⟩,⟨(R (R Z2676 u84 84) u124 124),(R (R (R Z5852 u63 63) u126 126) u127 127),(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩,⟨Z3863,Z7217,Z3863,Z3863⟩⟩⟩,⟨⟨⟨Z262,Z4238,Z7498,Z262⟩,⟨Z1356,(R (R Z5101 u63 63) u127 127),Z1356,Z1356⟩,⟨Z2161,(R Z5544 u100 100),Z2161,Z2161⟩,⟨(R u60 Z3009 60),(R (R Z6474 u24 24) u88 88),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z478,Z4487,(R Z7631 u64 64),Z478⟩,⟨(R u93 Z1492 93),(R Z5201 u84 84),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2317 109),(R Z5661 u126 126),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3458,Z6704,Z3458,Z3458⟩⟩,⟨⟨(R u16 Z729 16),(R Z4703 u126 126),Z7699,(R u16 Z729 16)⟩,⟨Z1736,(R Z5287 u103 103),Z1736,Z1736⟩,⟨(R u113 Z2513 113),(R (R Z5764 u100 100) u103 103),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3680,Z7089,Z3680,Z3680⟩⟩,⟨⟨(R u93 Z1088 93),Z4855,Z7792,(R u93 Z1088 93)⟩,⟨Z1973,(R (R (R Z5402 u63 63) u84 84) u127 127),Z1973,Z1973⟩,⟨Z2764,Z6118,Z2764,Z2764⟩,⟨Z3991,Z7248,Z3991,Z3991⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4012 u100 100),Z7255,(R u1 Z18 1)⟩,⟨Z1114,(R Z4861 u100 100),Z7797,Z1114⟩,⟨Z1984,(R (R Z5410 u84 84) u126 126),Z1984,Z1984⟩,⟨(R Z2782 u126 126),Z6138,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z276,(R (R Z4250 u63 63) u127 127),(R (R Z7505 u24 24) u88 88),Z276⟩,⟨Z1363,(R Z5117 u100 100),Z1363,Z1363⟩,⟨Z2176,Z5554,Z2176,Z2176⟩,⟨(R (R Z3048 u124 124) u127 127),(R (R Z6484 u24 24) u88 88),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨Z491,(R (R Z4510 u63 63) u127 127),(R (R Z7636 u24 24) u88 88),Z491⟩,⟨(R u93 Z1497 93),(R (R (R Z5207 u63 63) u84 84) u127 127),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2322 109),(R Z5668 u100 100),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3469,(R (R Z6889 u24 24) u88 88),Z3469,Z3469⟩⟩,⟨⟨(R Z774 u80 80),(R (R (R Z4730 u63 63) u126 126) u127 127),Z7706,(R Z774 u80 80)⟩,⟨(R Z1760 u100 100),Z5294,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u113 Z2518 113),(R (R (R Z5773 u63 63) u100 100) u127 127),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3690,(R (R Z7107 u24 24) u88 88),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4128 u84 84),Z7309,(R u1 Z41 1)⟩,⟨(R Z1170 u24 24),Z4885,(R Z7817 u64 64),(R Z1170 u24 24)⟩,⟨Z2040,(R Z5456 u103 103),Z2040,Z2040⟩,⟨Z2841,Z6242,Z2841,Z2841⟩⟩,⟨⟨Z297,Z4316,Z7524,Z297⟩,⟨Z1404,(R Z5140 u103 103),Z1404,Z1404⟩,⟨Z2210,Z5589,Z2210,Z2210⟩,⟨(R (R u60 Z3077 60) u64 64),Z6540,(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨Z530,(R (R Z4551 u63 63) u127 127),(R (R Z7653 u24 24) u88 88),Z530⟩,⟨(R u93 Z1529 93),Z5229,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2339 45),(R (R Z5701 u63 63) u127 127),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3540,(R (R Z6974 u24 24) u88 88),Z3540,Z3540⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4770,Z7734,(R u49 (R u1 Z846 1) 49)⟩,⟨Z1821,(R Z5318 u84 84),Z1821,Z1821⟩,⟨(R u113 Z2555 113),(R Z5800 u126 126),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3735,Z7134,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4187 u63 63) u127 127),(R (R Z7340 u24 24) u88 88),(R u1 Z101 1)⟩,⟨(R u93 Z1287 93),Z5064,(R Z7842 u64 64),(R u93 Z1287 93)⟩,⟨Z2072,(R (R (R Z5487 u63 63) u103 103) u127 127),Z2072,Z2072⟩,⟨Z2883,Z6368,Z2883,Z2883⟩⟩,⟨⟨Z340,(R (R Z4366 u63 63) u127 127),(R Z7560 u64 64),Z340⟩,⟨(R u60 Z1426 60),(R (R Z5164 u63 63) u127 127),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2244,(R Z5610 u100 100),Z2244,Z2244⟩,⟨(R (R Z3316 u124 124) u126 126),Z6584,(R (R Z3316 u124 124) u126 126),(R (R Z3316 u124 124) u126 126)⟩⟩,⟨⟨Z557,Z4603,(R (R Z7669 u24 24) u88 88),Z557⟩,⟨(R u93 Z1591 93),Z5251,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2421 109),(R Z5725 u103 103),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3595,Z7002,Z3595,Z3595⟩⟩,⟨⟨(R Z932 u84 84),(R (R (R Z4798 u63 63) u84 84) u127 127),Z7754,(R Z932 u84 84)⟩,⟨(R u109 Z1906 109),(R Z5358 u84 84),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2615 113),(R (R (R Z5834 u63 63) u103 103) u127 127),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3823,Z7161,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R (R (R u68 Z190 68) u84 84) u100 100),Z4220,Z7380,(R (R (R u68 Z190 68) u84 84) u100 100)⟩,⟨Z1337,(R Z5083 u84 84),Z1337,Z1337⟩,⟨Z2136,(R Z5524 u103 103),Z2136,Z2136⟩,⟨(R u60 Z2962 60),(R (R Z6452 u24 24) u88 88),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z4451,Z7591,(R (R Z403 u80 80) u88 88)⟩,⟨(R u29 Z1480 29),(R Z5185 u126 126),(R u29 Z1480 29),(R u29 Z1480 29)⟩,⟨(R u45 Z2298 45),(R Z5641 u126 126),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3376,Z6644,Z3376,Z3376⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4666 u126 126),(R (R (R Z7686 u24 24) u64 64) u88 88),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5273 u100 100),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2487 u80 80),(R (R Z5746 u63 63) u127 127),(R Z2487 u80 80),(R Z2487 u80 80)⟩,⟨Z3649,(R Z7036 u64 64),Z3649,Z3649⟩⟩,⟨⟨Z1004,(R Z4836 u126 126),Z7776,Z1004⟩,⟨Z1954,(R (R Z5382 u84 84) u103 103),Z1954,Z1954⟩,⟨(R u113 Z2708 113),(R (R (R Z5862 u63 63) u126 126) u127 127),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3874,(R (R Z7229 u24 24) u88 88),Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4023,Z7262,(R u65 Z22 65)⟩,⟨Z1120,(R (R Z4866 u100 100) u126 126),Z7801,Z1120⟩,⟨Z1999,(R (R (R (R Z5417 u63 63) u84 84) u126 126) u127 127),Z1999,Z1999⟩,⟨(R Z2786 u126 126),Z6155,(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨Z284,(R Z4262 u84 84),(R (R Z7509 u24 24) u88 88),Z284⟩,⟨Z1376,Z5123,Z1376,Z1376⟩,⟨Z2182,(R (R (R Z5565 u63 63) u103 103) u127 127),Z2182,Z2182⟩,⟨(R u60 Z3055 60),Z6496,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R u76 Z497 76),Z4519,(R (R Z7641 u24 24) u88 88),(R u76 Z497 76)⟩,⟨(R u29 Z1501 29),(R Z5212 u100 100),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2326 109),Z5675,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3498,(R (R Z6905 u24 24) u88 88),Z3498,Z3498⟩⟩,⟨⟨(R u16 Z781 16),(R Z4752 u84 84),Z7712,(R u16 Z781 16)⟩,⟨Z1765,Z5299,Z1765,Z1765⟩,⟨(R u49 Z2524 49),(R (R (R Z5782 u63 63) u100 100) u127 127),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3710,(R (R Z7112 u24 24) u88 88),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4144,Z7314,(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z1196 u88 88),Z4894,Z7821,(R Z1196 u88 88)⟩,⟨Z2044,Z5460,Z2044,Z2044⟩,⟨(R (R Z2864 u24 24) u64 64),Z6258,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨Z308,Z4327,Z7533,Z308⟩,⟨Z1409,(R Z5146 u126 126),Z1409,Z1409⟩,⟨Z2223,(R (R Z5597 u63 63) u127 127),Z2223,Z2223⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6548,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u76 Z541 76),(R (R Z4558 u100 100) u103 103),(R (R Z7657 u24 24) u88 88),(R u76 Z541 76)⟩,⟨(R Z1552 u126 126),Z5236,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u109 Z2360 109),(R (R Z5709 u100 100) u103 103),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3564,(R (R Z6979 u24 24) u88 88),Z3564,Z3564⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4775,Z7739,(R u113 (R u65 Z875 65) 113)⟩,⟨Z1829,(R Z5329 u84 84),Z1829,Z1829⟩,⟨(R u49 Z2578 49),Z5807,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3756,Z7140,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4194,Z7347,(R u68 (R u65 Z115 65) 68)⟩,⟨Z1304,Z5068,(R Z7852 u64 64),Z1304⟩,⟨(R (R Z2079 u100 100) u103 103),(R (R Z5493 u63 63) u127 127),(R (R Z2079 u100 100) u103 103),(R (R Z2079 u100 100) u103 103)⟩,⟨(R Z2892 u88 88),Z6410,(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨(R Z350 u103 103),(R (R Z4418 u63 63) u127 127),(R (R Z7570 u24 24) u88 88),(R Z350 u103 103)⟩,⟨(R u76 Z1442 76),(R Z5168 u103 103),(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u60 Z2250 60),(R (R (R Z5616 u63 63) u100 100) u127 127),(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨Z3323,Z6606,Z3323,Z3323⟩⟩,⟨⟨(R u76 (R u68 Z600 68) 76),(R (R Z4619 u63 63) u127 127),(R (R Z7673 u24 24) u88 88),(R u76 (R u68 Z600 68) 76)⟩,⟨(R (R Z1628 u24 24) u64 64),(R (R Z5257 u63 63) u127 127),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R Z2456 u64 64),(R (R Z5730 u103 103) u126 126),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3617,Z7010,Z3617,Z3617⟩⟩,⟨⟨Z941,Z4808,(R Z7758 u64 64),Z941⟩,⟨Z1925,(R (R Z5365 u84 84) u103 103),Z1925,Z1925⟩,⟨Z2628,(R Z5841 u126 126),Z2628,Z2628⟩,⟨Z3830,Z7174,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4227,Z7386,(R u65 Z226 65)⟩,⟨Z1346,Z5091,Z1346,Z1346⟩,⟨Z2150,Z5533,Z2150,Z2150⟩,⟨(R (R Z2994 u124 124) u126 126),(R (R Z6460 u24 24) u88 88),(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4464 u126 126),Z7606,(R u65 Z434 65)⟩,⟨(R u93 Z1485 93),(R (R (R Z5192 u63 63) u126 126) u127 127),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2303 45),(R Z5648 u126 126),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3386,Z6664,Z3386,Z3386⟩⟩,⟨⟨Z696,(R (R Z4671 u63 63) u127 127),Z7690,Z696⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5279,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2506 113),(R (R Z5753 u100 100) u103 103),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3658,Z7054,Z3658,Z3658⟩⟩,⟨⟨Z1042,(R Z4841 u103 103),Z7780,Z1042⟩,⟨Z1963,(R (R Z5391 u84 84) u103 103),Z1963,Z1963⟩,⟨Z2734,(R (R (R Z5871 u63 63) u126 126) u127 127),Z2734,Z2734⟩,⟨Z3878,(R (R Z7235 u24 24) u88 88),Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4036,Z7270,(R u65 Z26 65)⟩,⟨(R Z1142 u88 88),Z4872,Z7806,(R Z1142 u88 88)⟩,⟨Z2032,(R Z5433 u100 100),Z2032,Z2032⟩,⟨Z2806,Z6184,Z2806,Z2806⟩⟩,⟨⟨Z288,(R (R Z4284 u84 84) u103 103),Z7513,Z288⟩,⟨Z1383,Z5129,Z1383,Z1383⟩,⟨Z2186,Z5572,Z2186,Z2186⟩,⟨(R u60 Z3062 60),Z6512,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨(R u76 Z501 76),Z4527,(R (R Z7645 u24 24) u88 88),(R u76 Z501 76)⟩,⟨(R u29 Z1505 29),Z5217,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2331 45),(R (R (R Z5686 u63 63) u103 103) u127 127),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3510,Z6949,Z3510,Z3510⟩⟩,⟨⟨(R u16 Z791 16),(R Z4758 u100 100),Z7718,(R u16 Z791 16)⟩,⟨Z1789,(R Z5305 u126 126),Z1789,Z1789⟩,⟨(R u49 Z2530 49),(R Z5789 u103 103),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3718,(R (R Z7116 u24 24) u88 88),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4164,Z7321,(R u65 Z66 65)⟩,⟨Z1200,(R (R Z4900 u63 63) u127 127),(R Z7831 u64 64),Z1200⟩,⟨Z2048,(R (R Z5471 u100 100) u126 126),Z2048,Z2048⟩,⟨Z2868,Z6268,Z2868,Z2868⟩⟩,⟨⟨Z321,Z4336,Z7537,Z321⟩,⟨Z1413,(R Z5151 u100 100),Z1413,Z1413⟩,⟨Z2236,Z5601,Z2236,Z2236⟩,⟨(R Z3182 u64 64),(R Z6566 u64 64),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u76 Z545 76),(R Z4568 u100 100),(R (R Z7661 u24 24) u88 88),(R u76 Z545 76)⟩,⟨(R u29 Z1556 29),Z5240,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2383 45),(R (R (R Z5716 u63 63) u100 100) u127 127),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3572,Z6985,Z3572,Z3572⟩⟩,⟨⟨Z896,(R Z4782 u126 126),Z7743,Z896⟩,⟨Z1839,(R Z5341 u84 84),Z1839,Z1839⟩,⟨(R u49 Z2591 49),(R Z5819 u103 103),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3762,Z7146,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4203,Z7363,(R u65 Z125 65)⟩,⟨Z1322,(R Z5074 u84 84),Z1322,Z1322⟩,⟨(R u45 Z2084 45),(R (R Z5498 u63 63) u127 127),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u113 Z2933 113),Z6418,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u16 Z355 16),Z4427,(R (R Z7576 u24 24) u88 88),(R u16 Z355 16)⟩,⟨(R u29 Z1468 29),Z5174,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u60 Z2259 60),(R (R Z5624 u63 63) u127 127),(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨Z3335,Z6617,Z3335,Z3335⟩⟩,⟨⟨(R u76 Z607 76),(R Z4631 u103 103),(R (R (R Z7677 u24 24) u64 64) u88 88),(R u76 Z607 76)⟩,⟨(R Z1654 u88 88),Z5262,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2472,Z5734,Z2472,Z2472⟩,⟨Z3632,Z7017,Z3632,Z3632⟩⟩,⟨⟨(R Z983 u84 84),Z4815,(R Z7768 u64 64),(R Z983 u84 84)⟩,⟨Z1940,(R Z5369 u84 84),Z1940,Z1940⟩,⟨(R u60 Z2648 60),(R (R Z5846 u63 63) u127 127),(R u60 Z2648 60),(R u60 Z2648 60)⟩,⟨Z3859,Z7206,Z3859,Z3859⟩⟩⟩,⟨⟨⟨Z244,Z4234,Z7492,Z244⟩,⟨Z1353,Z5097,Z1353,Z1353⟩,⟨Z2158,Z5538,Z2158,Z2158⟩,⟨Z2999,(R (R Z6468 u24 24) u88 88),Z2999,Z2999⟩⟩,⟨⟨Z455,(R Z4474 u100 100),Z7620,Z455⟩,⟨(R u93 Z1489 93),(R Z5197 u84 84),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2314 109),Z5654,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3424,Z6694,Z3424,Z3424⟩⟩,⟨⟨(R Z721 u80 80),(R (R Z4692 u63 63) u127 127),(R Z7696 u64 64),(R Z721 u80 80)⟩,⟨Z1730,(R (R Z5284 u63 63) u127 127),Z1730,Z1730⟩,⟨(R u113 Z2510 113),(R (R (R Z5760 u63 63) u100 100) u127 127),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3675,Z7085,Z3675,Z3675⟩⟩,⟨⟨(R u93 Z1077 93),(R Z4851 u103 103),Z7784,(R u93 Z1077 93)⟩,⟨Z1970,(R Z5397 u84 84),Z1970,Z1970⟩,⟨Z2750,(R Z6100 u64 64),Z2750,Z2750⟩,⟨Z3982,Z7241,Z3982,Z3982⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4047 u63 63) u127 127),(R Z7282 u64 64),(R u65 Z30 65)⟩,⟨(R Z1147 u88 88),(R Z4878 u103 103),Z7812,(R Z1147 u88 88)⟩,⟨Z2036,Z5443,Z2036,Z2036⟩,⟨(R (R Z2837 u103 103) u127 127),Z6212,(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨Z293,(R (R Z4306 u84 84) u126 126),Z7518,Z293⟩,⟨Z1391,(R Z5136 u126 126),Z1391,Z1391⟩,⟨Z2197,(R Z5579 u126 126),Z2197,Z2197⟩,⟨(R u60 Z3072 60),(R Z6532 u64 64),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨Z505,Z4536,(R (R Z7649 u24 24) u88 88),Z505⟩,⟨(R u29 Z1509 29),Z5224,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2335 45),Z5693,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3531,Z6965,Z3531,Z3531⟩⟩,⟨⟨(R u16 (R Z798 u12 12) 16),(R Z4766 u126 126),Z7730,(R u16 (R Z798 u12 12) 16)⟩,⟨(R Z1815 u100 100),(R (R (R Z5312 u63 63) u126 126) u127 127),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2551 113),(R (R Z5794 u103 103) u126 126),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3724,Z7122,Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4182 u126 126),(R (R Z7336 u24 24) u88 88),(R u65 Z70 65)⟩,⟨(R u29 Z1261 29),Z5059,Z7838,(R u29 Z1261 29)⟩,⟨Z2053,(R (R Z5480 u63 63) u127 127),Z2053,Z2053⟩,⟨Z2874,Z6286,Z2874,Z2874⟩⟩,⟨⟨Z329,Z4351,Z7550,Z329⟩,⟨Z1418,Z5159,Z1418,Z1418⟩,⟨Z2240,(R Z5606 u126 126),Z2240,Z2240⟩,⟨(R (R (R Z3312 u124 124) u126 126) u127 127),Z6574,(R (R (R Z3312 u124 124) u126 126) u127 127),(R (R (R Z3312 u124 124) u126 126) u127 127)⟩⟩,⟨⟨Z550,(R (R (R Z4588 u63 63) u100 100) u127 127),(R (R Z7665 u24 24) u88 88),Z550⟩,⟨(R u93 Z1580 93),(R Z5245 u126 126),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2395 45),Z5720,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3589,Z6992,Z3589,Z3589⟩⟩,⟨⟨Z926,(R (R Z4789 u84 84) u100 100),Z7749,Z926⟩,⟨(R u45 Z1873 45),(R (R Z5350 u84 84) u126 126),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2605 113),(R Z5828 u103 103),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3771,Z7155,Z3771,Z3771⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4215 u100 100),Z7370,(R u65 Z129 65)⟩,⟨Z1330,(R (R Z5078 u84 84) u100 100),Z1330,Z1330⟩,⟨(R u109 Z2121 109),(R (R (R Z5508 u63 63) u126 126) u127 127),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2946,Z6434,Z2946,Z2946⟩⟩,⟨⟨(R u68 Z380 68),Z4442,Z7585,(R u68 Z380 68)⟩,⟨(R u29 Z1473 29),Z5179,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u76 Z2275 76),Z5633,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3363,(R Z6625 u64 64),Z3363,Z3363⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R (R Z4647 u63 63) u103 103) u127 127),(R (R Z7682 u24 24) u88 88),(R u45 (R u29 Z634 29) 45)⟩,⟨(R (R Z1658 u80 80) u88 88),(R (R Z5267 u63 63) u127 127),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R Z2483 u80 80),Z5739,(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3642,(R Z7026 u64 64),Z3642,Z3642⟩⟩,⟨⟨Z988,(R Z4828 u100 100),Z7772,Z988⟩,⟨Z1947,(R (R Z5375 u84 84) u100 100),Z1947,Z1947⟩,⟨(R (R Z2677 u84 84) u100 100),(R Z5855 u126 126),(R (R Z2677 u84 84) u100 100),(R (R Z2677 u84 84) u100 100)⟩,⟨Z3864,Z7218,Z3864,Z3864⟩⟩⟩,⟨⟨⟨Z263,Z4240,(R (R Z7501 u24 24) u88 88),Z263⟩,⟨Z1357,Z5104,Z1357,Z1357⟩,⟨Z2162,(R Z5546 u100 100),Z2162,Z2162⟩,⟨Z3041,(R (R Z6476 u24 24) u88 88),Z3041,Z3041⟩⟩,⟨⟨(R Z483 u12 12),Z4490,(R Z7632 u64 64),(R Z483 u12 12)⟩,⟨(R u93 Z1493 93),(R Z5202 u84 84),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2318 109),(R (R Z5662 u63 63) u127 127),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3460,(R Z6705 u64 64),Z3460,Z3460⟩⟩,⟨⟨Z750,(R (R Z4707 u63 63) u127 127),Z7702,Z750⟩,⟨Z1737,(R Z5288 u103 103),Z1737,Z1737⟩,⟨(R u113 Z2514 113),(R (R (R Z5766 u100 100) u103 103) u126 126),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3682,Z7091,Z3682,Z3682⟩⟩,⟨⟨Z1091,(R Z4857 u126 126),(R Z7793 u64 64),Z1091⟩,⟨Z1974,(R Z5404 u84 84),Z1974,Z1974⟩,⟨Z2772,(R (R Z6122 u24 24) u88 88),Z2772,Z2772⟩,⟨Z3999,Z7249,Z3999,Z3999⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4015,Z7257,(R u65 Z19 65)⟩,⟨(R Z1116 u24 24),(R Z4862 u100 100),Z7798,(R Z1116 u24 24)⟩,⟨Z1987,(R (R (R Z5411 u63 63) u84 84) u127 127),Z1987,Z1987⟩,⟨Z2783,Z6142,Z2783,Z2783⟩⟩,⟨⟨Z277,(R (R Z4251 u63 63) u127 127),(R (R Z7506 u24 24) u88 88),Z277⟩,⟨Z1368,(R Z5119 u103 103),Z1368,Z1368⟩,⟨Z2177,(R (R Z5558 u63 63) u127 127),Z2177,Z2177⟩,⟨(R Z3049 u124 124),(R (R Z6486 u24 24) u88 88),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z492,(R (R Z4511 u63 63) u127 127),(R (R Z7637 u24 24) u88 88),Z492⟩,⟨(R u93 Z1498 93),Z5208,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2323 109),(R (R Z5670 u100 100) u126 126),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3470,Z6891,Z3470,Z3470⟩⟩,⟨⟨Z776,(R (R (R Z4731 u63 63) u126 126) u127 127),Z7708,Z776⟩,⟨(R Z1761 u100 100),(R Z5296 u126 126),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u113 Z2519 113),(R Z5774 u100 100),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3691,(R (R Z7108 u24 24) u88 88),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4130,Z7310,(R u1 Z42 1)⟩,⟨(R Z1172 u24 24),(R Z4887 u126 126),Z7818,(R Z1172 u24 24)⟩,⟨Z2041,Z5457,Z2041,Z2041⟩,⟨Z2843,(R (R Z6246 u24 24) u88 88),Z2843,Z2843⟩⟩,⟨⟨Z298,Z4318,Z7525,Z298⟩,⟨Z1406,Z5141,Z1406,Z1406⟩,⟨Z2211,(R Z5590 u103 103),Z2211,Z2211⟩,⟨(R (R u60 Z3078 60) u64 64),Z6542,(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨Z531,(R (R Z4552 u63 63) u127 127),(R (R Z7654 u24 24) u88 88),Z531⟩,⟨(R u93 Z1531 93),Z5230,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2356 109),(R (R Z5704 u63 63) u127 127),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3542,(R (R Z6975 u24 24) u88 88),Z3542,Z3542⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4771,Z7735,(R u49 (R u1 Z850 1) 49)⟩,⟨Z1823,(R Z5323 u84 84),Z1823,Z1823⟩,⟨(R u113 Z2556 113),(R (R Z5801 u63 63) u127 127),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3737,Z7137,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4188 u63 63) u127 127),(R (R Z7341 u24 24) u88 88),(R u1 Z102 1)⟩,⟨(R u93 Z1292 93),(R Z5065 u103 103),(R Z7847 u64 64),(R u93 Z1292 93)⟩,⟨Z2076,Z5488,Z2076,Z2076⟩,⟨(R Z2888 u88 88),(R Z6400 u64 64),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨Z343,(R (R Z4367 u63 63) u127 127),(R Z7565 u64 64),Z343⟩,⟨(R u60 Z1428 60),(R Z5165 u103 103),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u60 Z2245 60),(R Z5612 u100 100),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨Z3317,Z6586,Z3317,Z3317⟩⟩,⟨⟨(R u76 (R u68 Z593 68) 76),Z4608,(R (R Z7670 u24 24) u88 88),(R u76 (R u68 Z593 68) 76)⟩,⟨(R u93 Z1593 93),Z5252,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2435,(R Z5726 u103 103),Z2435,Z2435⟩,⟨Z3614,Z7003,Z3614,Z3614⟩⟩,⟨⟨(R Z933 u84 84),Z4802,Z7755,(R Z933 u84 84)⟩,⟨(R u109 Z1917 109),(R Z5359 u84 84),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2616 113),(R (R (R (R Z5837 u63 63) u103 103) u126 126) u127 127),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3826,(R Z7162 u64 64),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4222 u103 103),Z7381,(R u1 Z195 1)⟩,⟨Z1341,(R Z5084 u84 84),Z1341,Z1341⟩,⟨Z2138,Z5526,Z2138,Z2138⟩,⟨Z2965,(R (R Z6454 u24 24) u88 88),Z2965,Z2965⟩⟩,⟨⟨Z406,Z4454,Z7598,Z406⟩,⟨(R u29 Z1481 29),(R (R Z5186 u63 63) u127 127),(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨(R u45 Z2299 45),(R (R Z5642 u63 63) u127 127),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3382,Z6648,Z3382,Z3382⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4667 u126 126),(R (R (R Z7687 u24 24) u64 64) u88 88),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z5276 u63 63) u100 100) u127 127),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2490 49),(R Z5748 u126 126),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3652,Z7039,Z3652,Z3652⟩⟩,⟨⟨(R Z1013 u4 4),(R (R Z4837 u63 63) u127 127),Z7777,(R Z1013 u4 4)⟩,⟨Z1956,(R Z5385 u84 84),Z1956,Z1956⟩,⟨(R u113 Z2713 113),(R Z5864 u126 126),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3875,(R (R Z7230 u24 24) u88 88),Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4027,Z7263,(R u65 Z23 65)⟩,⟨Z1131,(R (R (R Z4867 u63 63) u100 100) u127 127),Z7803,Z1131⟩,⟨Z2001,Z5420,Z2001,Z2001⟩,⟨Z2787,Z6156,Z2787,Z2787⟩⟩,⟨⟨Z285,(R Z4264 u84 84),(R (R Z7510 u24 24) u88 88),Z285⟩,⟨Z1380,(R Z5125 u126 126),Z1380,Z1380⟩,⟨Z2183,Z5566,Z2183,Z2183⟩,⟨(R u60 Z3056 60),Z6500,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R u76 Z498 76),Z4520,(R (R (R Z7642 u24 24) u64 64) u88 88),(R u76 Z498 76)⟩,⟨(R u29 Z1502 29),Z5213,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2328 109),(R (R Z5679 u63 63) u127 127),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3501,Z6918,Z3501,Z3501⟩⟩,⟨⟨(R u16 Z785 16),Z4754,Z7715,(R u16 Z785 16)⟩,⟨Z1770,(R Z5301 u126 126),Z1770,Z1770⟩,⟨(R u49 Z2525 49),(R (R Z5784 u100 100) u126 126),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3712,(R (R Z7113 u24 24) u88 88),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4148,Z7317,(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z1197 u88 88),(R Z4896 u126 126),(R Z7822 u64 64),(R Z1197 u88 88)⟩,⟨Z2045,(R Z5462 u126 126),Z2045,Z2045⟩,⟨(R (R Z2865 u24 24) u64 64),Z6260,(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨Z309,(R Z4330 u100 100),Z7534,Z309⟩,⟨Z1410,(R (R Z5147 u63 63) u127 127),Z1410,Z1410⟩,⟨Z2224,(R Z5598 u100 100),Z2224,Z2224⟩,⟨(R Z3179 u64 64),Z6556,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u76 Z542 76),(R (R Z4559 u100 100) u103 103),(R (R Z7658 u24 24) u88 88),(R u76 Z542 76)⟩,⟨Z1553,(R Z5237 u100 100),Z1553,Z1553⟩,⟨(R u109 Z2362 109),(R Z5710 u100 100),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3566,(R (R Z6980 u24 24) u88 88),Z3566,Z3566⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4776 u103 103),(R Z7740 u64 64),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1830,(R (R Z5330 u84 84) u100 100),Z1830,Z1830⟩,⟨(R u49 Z2579 49),(R (R Z5810 u63 63) u127 127),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3758,Z7142,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4195,Z7353,(R u68 (R u65 Z116 65) 68)⟩,⟨Z1307,Z5069,Z1307,Z1307⟩,⟨(R Z2080 u103 103),Z5494,(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨(R u113 Z2921 113),Z6412,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z351 u103 103),(R (R Z4419 u63 63) u127 127),(R (R Z7571 u24 24) u88 88),(R Z351 u103 103)⟩,⟨(R u76 Z1445 76),(R (R (R Z5171 u63 63) u103 103) u127 127),(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨Z2253,(R Z5617 u103 103),Z2253,Z2253⟩,⟨Z3325,Z6608,Z3325,Z3325⟩⟩,⟨⟨(R u76 Z601 76),(R (R Z4620 u63 63) u127 127),(R (R Z7674 u24 24) u88 88),(R u76 Z601 76)⟩,⟨Z1639,Z5259,Z1639,Z1639⟩,⟨Z2466,(R (R (R Z5731 u63 63) u103 103) u127 127),Z2466,Z2466⟩,⟨Z3618,Z7011,Z3618,Z3618⟩⟩,⟨⟨Z943,Z4809,(R Z7762 u64 64),Z943⟩,⟨Z1930,(R Z5366 u84 84),Z1930,Z1930⟩,⟨(R u60 Z2645 60),(R (R Z5842 u63 63) u127 127),(R u60 Z2645 60),(R u60 Z2645 60)⟩,⟨Z3832,(R (R Z7203 u24 24) u88 88),Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4228,(R Z7387 u64 64),(R u65 Z227 65)⟩,⟨Z1347,(R Z5092 u100 100),Z1347,Z1347⟩,⟨Z2151,(R Z5534 u103 103),Z2151,Z2151⟩,⟨(R (R Z2995 u124 124) u126 126),(R (R Z6462 u24 24) u88 88),(R (R Z2995 u124 124) u126 126),(R (R Z2995 u124 124) u126 126)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4466 u63 63) u127 127),Z7609,(R u65 Z440 65)⟩,⟨(R u93 Z1486 93),(R Z5193 u84 84),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2306 45),(R (R Z5649 u63 63) u127 127),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3413,(R Z6672 u64 64),Z3413,Z3413⟩⟩,⟨⟨(R Z718 u80 80),(R (R Z4672 u63 63) u127 127),Z7691,(R Z718 u80 80)⟩,⟨Z1712,Z5280,Z1712,Z1712⟩,⟨(R u113 Z2507 113),(R Z5754 u100 100),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3671,Z7082,Z3671,Z3671⟩⟩,⟨⟨(R u29 Z1044 29),Z4844,(R Z7781 u64 64),(R u29 Z1044 29)⟩,⟨Z1966,(R (R Z5392 u84 84) u103 103),Z1966,Z1966⟩,⟨Z2743,(R (R Z6054 u24 24) u88 88),Z2743,Z2743⟩,⟨Z3879,Z7238,Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4043 u126 126),Z7272,(R u65 Z27 65)⟩,⟨(R Z1143 u88 88),(R Z4874 u126 126),(R Z7807 u64 64),(R Z1143 u88 88)⟩,⟨Z2033,Z5438,Z2033,Z2033⟩,⟨Z2817,(R (R Z6186 u24 24) u88 88),Z2817,Z2817⟩⟩,⟨⟨Z289,(R Z4286 u84 84),Z7515,Z289⟩,⟨Z1384,(R Z5130 u103 103),Z1384,Z1384⟩,⟨Z2187,(R Z5575 u126 126),Z2187,Z2187⟩,⟨(R u60 Z3066 60),Z6516,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨Z502,Z4528,(R (R Z7646 u24 24) u88 88),Z502⟩,⟨(R u29 Z1506 29),Z5218,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2332 45),Z5687,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3512,Z6950,Z3512,Z3512⟩⟩,⟨⟨(R u16 Z792 16),Z4759,Z7720,(R u16 Z792 16)⟩,⟨(R (R Z1812 u100 100) u103 103),(R (R Z5306 u63 63) u127 127),(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u49 Z2532 49),(R Z5790 u103 103),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3719,(R (R (R Z7117 u24 24) u64 64) u88 88),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4168,Z7330,(R u65 Z67 65)⟩,⟨Z1254,(R (R (R Z4903 u63 63) u126 126) u127 127),(R Z7832 u64 64),Z1254⟩,⟨Z2049,(R (R (R Z5472 u63 63) u100 100) u127 127),Z2049,Z2049⟩,⟨Z2869,Z6272,Z2869,Z2869⟩⟩,⟨⟨Z322,(R Z4340 u103 103),(R Z7538 u64 64),Z322⟩,⟨Z1414,(R Z5153 u100 100),Z1414,Z1414⟩,⟨Z2237,Z5602,Z2237,Z2237⟩,⟨Z3183,(R Z6568 u64 64),Z3183,Z3183⟩⟩,⟨⟨(R u76 Z546 76),(R Z4576 u100 100),(R (R Z7662 u24 24) u88 88),(R u76 Z546 76)⟩,⟨(R u29 Z1564 29),Z5241,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2384 45),(R Z5717 u103 103),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3575,Z6986,Z3575,Z3575⟩⟩,⟨⟨Z900,(R (R Z4783 u63 63) u127 127),Z7745,Z900⟩,⟨(R Z1841 u4 4),(R (R Z5342 u84 84) u100 100),(R Z1841 u4 4),(R Z1841 u4 4)⟩,⟨(R u113 Z2602 113),(R (R (R Z5822 u63 63) u103 103) u127 127),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3763,Z7150,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4204,Z7364,(R u65 Z126 65)⟩,⟨Z1323,(R Z5075 u84 84),Z1323,Z1323⟩,⟨(R u45 Z2089 45),Z5499,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R u113 Z2934 113),Z6422,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z357,(R Z4432 u100 100),(R (R (R Z7577 u24 24) u64 64) u88 88),Z357⟩,⟨(R u29 Z1470 29),(R Z5176 u126 126),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R Z2264 u12 12),(R Z5626 u103 103),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3337,Z6619,Z3337,Z3337⟩⟩,⟨⟨(R u76 (R u68 Z611 68) 76),(R Z4636 u103 103),(R (R Z7678 u24 24) u88 88),(R u76 (R u68 Z611 68) 76)⟩,⟨(R Z1655 u80 80),Z5263,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2473,(R Z5736 u126 126),Z2473,Z2473⟩,⟨Z3633,Z7020,Z3633,Z3633⟩⟩,⟨⟨(R Z984 u84 84),Z4821,Z7769,(R Z984 u84 84)⟩,⟨Z1943,(R (R Z5371 u84 84) u126 126),Z1943,Z1943⟩,⟨Z2651,(R Z5848 u126 126),Z2651,Z2651⟩,⟨Z3860,Z7208,Z3860,Z3860⟩⟩⟩,⟨⟨⟨Z247,Z4235,Z7494,Z247⟩,⟨Z1354,Z5098,Z1354,Z1354⟩,⟨Z2159,(R Z5540 u126 126),Z2159,Z2159⟩,⟨(R u60 Z3002 60),(R (R Z6470 u24 24) u88 88),(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩,⟨⟨Z459,Z4479,Z7621,Z459⟩,⟨(R u93 Z1490 93),(R (R Z5198 u84 84) u100 100),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2315 109),Z5656,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3427,Z6701,Z3427,Z3427⟩⟩,⟨⟨Z722,Z4693,Z7697,Z722⟩,⟨Z1733,(R Z5285 u103 103),Z1733,Z1733⟩,⟨(R u113 Z2511 113),(R (R Z5762 u100 100) u103 103),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3677,Z7086,Z3677,Z3677⟩⟩,⟨⟨(R u93 Z1082 93),Z4852,Z7785,(R u93 Z1082 93)⟩,⟨Z1971,(R Z5399 u84 84),Z1971,Z1971⟩,⟨Z2752,Z6106,Z2752,Z2752⟩,⟨Z3984,Z7242,Z3984,Z3984⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4048 u63 63) u127 127),(R Z7291 u64 64),(R u65 Z31 65)⟩,⟨Z1148,(R (R Z4881 u103 103) u126 126),Z7813,Z1148⟩,⟨Z2037,Z5449,Z2037,Z2037⟩,⟨(R (R Z2838 u103 103) u127 127),Z6224,(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨Z294,(R (R Z4308 u84 84) u126 126),Z7519,Z294⟩,⟨Z1395,(R (R Z5137 u63 63) u127 127),Z1395,Z1395⟩,⟨Z2198,(R (R Z5580 u63 63) u127 127),Z2198,Z2198⟩,⟨(R (R u60 Z3073 60) u64 64),Z6534,(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨Z510,(R Z4546 u126 126),(R (R Z7650 u24 24) u88 88),Z510⟩,⟨(R u29 Z1510 29),Z5226,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2336 45),(R Z5696 u126 126),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3533,(R (R Z6971 u24 24) u88 88),Z3533,Z3533⟩⟩,⟨⟨(R u16 (R Z799 u12 12) 16),(R (R Z4767 u63 63) u127 127),(R Z7731 u64 64),(R u16 (R Z799 u12 12) 16)⟩,⟨(R Z1817 u103 103),(R Z5314 u84 84),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2552 113),(R (R (R Z5795 u63 63) u103 103) u127 127),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3726,Z7128,Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4184 u126 126),(R (R Z7337 u24 24) u88 88),(R u65 Z71 65)⟩,⟨Z1278,Z5060,(R Z7839 u64 64),Z1278⟩,⟨Z2055,(R Z5482 u103 103),Z2055,Z2055⟩,⟨Z2877,(R (R Z6354 u24 24) u88 88),Z2877,Z2877⟩⟩,⟨⟨Z331,Z4356,Z7554,Z331⟩,⟨(R u60 Z1420 60),Z5160,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2241,(R (R Z5607 u63 63) u127 127),Z2241,Z2241⟩,⟨(R (R (R Z3313 u124 124) u126 126) u127 127),Z6576,(R (R (R Z3313 u124 124) u126 126) u127 127),(R (R (R Z3313 u124 124) u126 126) u127 127)⟩⟩,⟨⟨Z551,(R Z4591 u103 103),(R (R (R Z7666 u24 24) u64 64) u88 88),Z551⟩,⟨(R u93 Z1581 93),(R (R Z5246 u63 63) u127 127),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2397 45),Z5721,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3591,Z6994,Z3591,Z3591⟩⟩,⟨⟨Z927,(R (R Z4791 u84 84) u103 103),Z7751,Z927⟩,⟨(R u45 Z1879 45),(R (R (R Z5351 u63 63) u84 84) u127 127),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u113 Z2612 113),(R (R Z5830 u103 103) u126 126),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3773,Z7156,Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4216 u100 100),Z7371,(R u65 Z130 65)⟩,⟨Z1332,(R Z5079 u84 84),Z1332,Z1332⟩,⟨(R u109 Z2122 109),Z5516,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u60 Z2947 60),Z6440,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨Z383,Z4444,Z7586,Z383⟩,⟨(R u29 Z1474 29),(R Z5181 u126 126),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u76 Z2281 76),(R (R Z5637 u63 63) u127 127),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3372,Z6630,Z3372,Z3372⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R (R (R Z4648 u63 63) u103 103) u127 127),(R (R Z7683 u24 24) u88 88),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5269 u100 100) u103 103),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2484 u80 80),(R Z5741 u126 126),(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3644,Z7028,Z3644,Z3644⟩⟩,⟨⟨Z991,(R Z4830 u103 103),Z7773,Z991⟩,⟨Z1948,(R (R Z5377 u84 84) u100 100),Z1948,Z1948⟩,⟨(R (R (R Z2678 u84 84) u100 100) u124 124),(R (R Z5856 u63 63) u127 127),(R (R (R Z2678 u84 84) u100 100) u124 124),(R (R (R Z2678 u84 84) u100 100) u124 124)⟩,⟨Z3866,Z7220,Z3866,Z3866⟩⟩⟩,⟨⟨⟨Z267,(R Z4246 u126 126),(R (R Z7502 u24 24) u88 88),Z267⟩,⟨Z1358,Z5110,Z1358,Z1358⟩,⟨Z2164,(R Z5547 u100 100),Z2164,Z2164⟩,⟨Z3045,(R (R Z6478 u24 24) u88 88),Z3045,Z3045⟩⟩,⟨⟨(R u76 Z486 76),Z4493,(R (R Z7633 u24 24) u88 88),(R u76 Z486 76)⟩,⟨(R u93 Z1494 93),(R Z5203 u84 84),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2319 109),(R Z5663 u100 100),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3462,(R Z6706 u64 64),Z3462,Z3462⟩⟩,⟨⟨(R Z771 u80 80),(R (R Z4708 u63 63) u127 127),Z7703,(R Z771 u80 80)⟩,⟨Z1755,(R (R (R Z5291 u63 63) u103 103) u127 127),Z1755,Z1755⟩,⟨(R u113 Z2515 113),(R (R (R (R Z5767 u63 63) u100 100) u103 103) u127 127),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3684,Z7092,Z3684,Z3684⟩⟩,⟨⟨Z1095,(R (R Z4858 u63 63) u127 127),Z7794,Z1095⟩,⟨Z1975,(R (R Z5406 u84 84) u126 126),Z1975,Z1975⟩,⟨Z2773,(R (R Z6124 u24 24) u88 88),Z2773,Z2773⟩,⟨Z4000,Z7250,Z4000,Z4000⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32369 ok32369)
