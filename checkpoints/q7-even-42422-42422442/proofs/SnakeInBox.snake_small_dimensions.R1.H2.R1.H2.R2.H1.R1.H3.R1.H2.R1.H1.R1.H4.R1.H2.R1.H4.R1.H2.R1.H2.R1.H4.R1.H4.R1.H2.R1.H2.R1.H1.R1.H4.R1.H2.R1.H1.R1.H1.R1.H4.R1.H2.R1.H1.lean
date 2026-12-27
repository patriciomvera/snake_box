import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s40033 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522881) (lf 82467130441750) (lf 57349)) (node (lf 88255274414894044026257412) (lf 1144052854756982908) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 106115624304816) (lf 7896161325630509187124) (lf 106115624304816) (lf 106115624304816)) (node (lf 7449927751) (lf 1130534360165761072) (lf 7449927751) (lf 7449927751))) (node (node (lf 13356032135) (lf 3449251) (lf 114361020842016) (lf 13356032135)) (node (lf 97318390292645) (lf 9298113859841822457880) (lf 97318390292645) (lf 97318390292645)) (node (lf 1044949476249731208) (lf 747682759421771784) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 1144045712696983726) (lf 1071986464089030764) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 82814444134824463330082835) (lf 11543273516) (lf 1153029267752779812) (lf 82814444134824463330082835)) (node (lf 12148170899) (lf 109962706092076) (lf 12148170899) (lf 12148170899)) (node (lf 1108007568553951382) (lf 1130500273023090702) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2056315) (lf 936857583271591944) (lf 2056315) (lf 2056315))) (node (node (lf 31337759301653) (lf 900827139937992756) (lf 17181573176) (lf 31337759301653)) (node (lf 1007679) (lf 8264925065921484406828) (lf 1007679) (lf 1007679)) (node (lf 778327) (lf 138004279394336) (lf 778327) (lf 778327)) (node (lf 3211529) (lf 114358739009550) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1597575) (lf 3539277) (lf 792716001547780118) (lf 1597575)) (node (lf 12282355879) (lf 100065759117336) (lf 12282355879) (lf 12282355879)) (node (lf 55531042086981) (lf 8265096208204882935862) (lf 55531042086981) (lf 55531042086981)) (node (lf 1908841) (lf 130852286480440) (lf 1908841) (lf 1908841))) (node (node (lf 80396297311661228071944203) (lf 3539327) (lf 891820483057057824) (lf 80396297311661228071944203)) (node (lf 8707709976289488486540) (lf 6420241642551826022428) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1504262754990112838) (lf 1071941932593037320) (lf 1504262754990112838) (lf 1504262754990112838)) (node (lf 16577880243) (lf 140753864188020) (lf 16577880243) (lf 16577880243))) (node (node (lf 83418980840616371656237060) (lf 622659) (lf 7305793449980110340134) (lf 83418980840616371656237060)) (node (lf 64324987297813) (lf 139649654702126) (lf 64324987297813) (lf 64324987297813)) (node (lf 1549285556453179416) (lf 792714901499109396) (lf 1549285556453179416) (lf 1549285556453179416)) (node (lf 141304224653501) (lf 666609712812425228) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 3825410057) (lf 1144021519950659638) (lf 9076843027138708570180) (lf 3825410057)) (node (lf 2056363) (lf 963864884029259820) (lf 2056363) (lf 2056363)) (node (lf 843877) (lf 1130500274499485732) (lf 843877) (lf 843877)) (node (lf 3293463) (lf 7305793436785970806798) (lf 3293463) (lf 3293463)))) (node (node (node (lf 4630814725) (lf 3539291) (lf 8707754997987748134934) (lf 4630814725)) (node (lf 15637815461) (lf 9371720692151699734552) (lf 15637815461) (lf 15637815461)) (node (lf 127007083520135) (lf 9371909865326282195008) (lf 127007083520135) (lf 127007083520135)) (node (lf 9224444023324234301610) (lf 140750642962500) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 95118293049477) (lf 954846689523949592) (lf 130855843250208) (lf 95118293049477)) (node (lf 105015240155279) (lf 9371756723147742019612) (lf 105015240155279) (lf 105015240155279)) (node (lf 14430134419) (lf 792718755963994124) (lf 14430134419) (lf 14430134419)) (node (lf 16443416757) (lf 1153002877594271752) (lf 16443416757) (lf 16443416757))) (node (node (lf 6641530511650192507012) (lf 783720904101576748) (lf 936856486444302384) (lf 6641530511650192507012)) (node (lf 34638441930791) (lf 138550679928886) (lf 34638441930791) (lf 34638441930791)) (node (lf 1827027) (lf 1130538756333289492) (lf 1827027) (lf 1827027)) (node (lf 141304358887615) (lf 1107962482066194444) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 85837127537679366701088780) (lf 1144021520621748288) (lf 140753059315816) (lf 85837127537679366701088780)) (node (lf 12953559197) (lf 7896071250339426730030) (lf 12953559197) (lf 12953559197)) (node (lf 1990891) (lf 140754334023716) (lf 1990891) (lf 1990891)) (node (lf 3211559) (lf 675621311724306452) (lf 3211559) (lf 3211559)))) (node (node (node (lf 4764803079) (lf 3342697) (lf 1107975676205760544) (lf 4764803079)) (node (lf 15771984011) (lf 8264961083723387158552) (lf 15771984011) (lf 15771984011)) (node (lf 57729259970569) (lf 16844587035) (lf 57729259970569) (lf 57729259970569)) (node (lf 1135037413930598572) (lf 140754334302278) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 1006739465) (lf 864780749122306076) (lf 1153012775078117412) (lf 1006739465)) (node (lf 4362477615) (lf 963856087936237596) (lf 4362477615) (lf 4362477615)) (node (lf 1098999269653250196) (lf 1130534357749841932) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 16577781943) (lf 6493992579054663139336) (lf 16577781943) (lf 16577781943))) (node (node (lf 100615582834835) (lf 1144021519279570988) (lf 9076861030542101807152) (lf 100615582834835)) (node (lf 9076653868811560468630) (lf 14362001484) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8389369941) (lf 140754333909014) (lf 8389369941) (lf 8389369941)) (node (lf 17248821441) (lf 1044949472155336716) (lf 17248821441) (lf 17248821441))) (node (node (lf 53330676293661) (lf 139646433067075) (lf 53330676293661) (lf 53330676293661)) (node (lf 12953575599) (lf 9371765743541136310324) (lf 12953575599) (lf 12953575599)) (node (lf 15906709733) (lf 140748629696550) (lf 15906709733) (lf 15906709733)) (node (lf 3424567) (lf 936845489448812564) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 286727) (lf 3260741) (lf 1062931982679539734) (lf 286727)) (node (lf 12148056197) (lf 6420169582758764707864) (lf 12148056197) (lf 12148056197)) (node (lf 140750441922736) (lf 9298167918430513791028) (lf 140750441922736) (lf 140750441922736)) (node (lf 6912794663) (lf 1107982275759226928) (lf 6912794663) (lf 6912794663))) (node (node (lf 4899151881) (lf 3391869) (lf 1098975073886666784) (lf 4899151881)) (node (lf 103915728511141) (lf 94568469331996) (lf 103915728511141) (lf 103915728511141)) (node (lf 128656485138570) (lf 85221278416904) (lf 128656485138570) (lf 128656485138570)) (node (lf 7315726385) (lf 1108015258624950299) (lf 7315726385) (lf 7315726385))) (node (node (lf 12013723795) (lf 13087653934) (lf 1044949473765949476) (lf 12013723795)) (node (lf 16308920467) (lf 123156845821996) (lf 16308920467) (lf 16308920467)) (node (lf 6510272597) (lf 1130511268139532302) (lf 6510272597) (lf 6510272597)) (node (lf 2072827) (lf 140751448113160) (lf 2072827) (lf 2072827))) (node (node (lf 2214797335) (lf 1008913530995081268) (lf 140753461166136) (lf 2214797335)) (node (lf 1548467) (lf 7379508371979579588652) (lf 1548467) (lf 1548467)) (node (lf 17114603743) (lf 130852286480416) (lf 17114603743) (lf 17114603743)) (node (lf 3457291) (lf 1098956382188863502) (lf 3457291) (lf 3457291)))) (node (node (node (lf 1335443) (lf 3490127) (lf 882787994900561942) (lf 1335443)) (node (lf 15503646887) (lf 116558433779736) (lf 15503646887) (lf 15503646887)) (node (lf 97926681115943859833552900) (lf 9298059838636526469184) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15638257865) (lf 17181925432) (lf 15638257865) (lf 15638257865))) (node (node (lf 11476787339) (lf 10201096216) (lf 1098986069003108384) (lf 11476787339)) (node (lf 26941189349415) (lf 6715398554930970476572) (lf 26941189349415) (lf 26941189349415)) (node (lf 15034097864) (lf 1107970729612066824) (lf 15034097864) (lf 15034097864)) (node (lf 68727329169461) (lf 630578716770140168) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 99516339626131) (lf 14362632278) (lf 1153030367398641702) (lf 99516339626131)) (node (lf 134702322573461) (lf 12080218164) (lf 134702322573461) (lf 134702322573461)) (node (lf 761931) (lf 1130511268542185492) (lf 761931) (lf 761931)) (node (lf 9445872513899808129212) (lf 8707538819708075819020) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 10268885140) (lf 107215269232704) (lf 1153055658179723332) (lf 10268885140)) (node (lf 4362575925) (lf 8265105209906579554348) (lf 4362575925) (lf 4362575925)) (node (lf 942183) (lf 891802896575283236) (lf 942183) (lf 942183)) (node (lf 3391773) (lf 1044949472289554446) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13221568645) (lf 3473761) (lf 1153049058022850582) (lf 13221568645)) (node (lf 127555161342116) (lf 8264925054926368129048) (lf 127555161342116) (lf 127555161342116)) (node (lf 1035937878814244998) (lf 954873077803089992) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 59930564993069) (lf 1044943975603830854) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 94568470126730) (lf 1135014318682636312) (lf 1071984262045827104) (lf 94568470126730)) (node (lf 131403384938639) (lf 8264961085922410414108) (lf 131403384938639) (lf 131403384938639)) (node (lf 46734814781461) (lf 882790748511567884) (lf 46734814781461) (lf 46734814781461)) (node (lf 69826975031351) (lf 7305586267904576503816) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 7822230220957683957892) (lf 864785697394393132) (lf 936857585955946544) (lf 7822230220957683957892)) (node (lf 30239992635415) (lf 116561118134336) (lf 30239992635415) (lf 30239992635415)) (node (lf 1728715) (lf 1130494776001740822) (lf 1728715) (lf 1728715)) (node (lf 9445881521099733975230) (lf 7305703363693911605260) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 103914386137229) (lf 1135017068199903304) (lf 140753327751276) (lf 103914386137229)) (node (lf 16980091061) (lf 8265042160611307880494) (lf 16980091061) (lf 16980091061)) (node (lf 1990819) (lf 1130511269750145062) (lf 1990819) (lf 1990819)) (node (lf 3375405) (lf 81367618813972) (lf 3375405) (lf 3375405)))) (node (node (node (lf 2617434119) (lf 3457393) (lf 882796790993436704) (lf 2617434119)) (node (lf 24741897609229) (lf 7822284261949826400280) (lf 24741897609229) (lf 24741897609229)) (node (lf 110514274869385) (lf 698134917183275016) (lf 110514274869385) (lf 110514274869385)) (node (lf 8523735087) (lf 138004548681836) (lf 8523735087) (lf 8523735087))) (node (node (lf 3288457225) (lf 900827138327379996) (lf 936845490522554404) (lf 3288457225)) (node (lf 4362477613) (lf 7896161312436369653788) (lf 4362477613) (lf 4362477613)) (node (lf 5839052823) (lf 140747891376140) (lf 5839052823) (lf 5839052823)) (node (lf 140204310192311) (lf 1153012773199069192) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 118209782161559) (lf 900827139535339566) (lf 1153056756349190192) (lf 118209782161559)) (node (lf 35737953542169) (lf 117661971955796) (lf 35737953542169) (lf 35737953542169)) (node (lf 8389369885) (lf 96760244731931) (lf 8389369885) (lf 8389369885)) (node (lf 3195139) (lf 8781695091172493295628) (lf 3195139) (lf 3195139))) (node (node (lf 6510092321) (lf 1008922871206674499) (lf 6510092321) (lf 6510092321)) (node (lf 17114325167) (lf 7896071253637961613364) (lf 17114325167) (lf 17114325167)) (node (lf 16443613413) (lf 882802294390292528) (lf 16443613413) (lf 16443613413)) (node (lf 3309881) (lf 7305793440084505690132) (lf 3309881) (lf 3309881))))) (node (node (node (node (lf 1106053) (lf 3211591) (lf 6493992586751244533782) (lf 1106053)) (node (lf 125906229502117) (lf 702645109854011416) (lf 125906229502117) (lf 125906229502117)) (node (lf 614467) (lf 8265006136212335362102) (lf 614467) (lf 614467)) (node (lf 15638257831) (lf 140754334122032) (lf 15638257831) (lf 15638257831))) (node (node (lf 13490004103) (lf 3506557) (lf 108856349229088) (lf 13490004103)) (node (lf 130304812916909) (lf 105563585773596) (lf 130304812916909) (lf 130304812916909)) (node (lf 12249124504285601153092) (lf 891797947497889800) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 202317388120112) (lf 1099009161364930670) (lf 202317388120112) (lf 202317388120112))) (node (node (lf 1220629) (lf 12214362166) (lf 1107999868549251108) (lf 1220629)) (node (lf 64325255864371) (lf 100067235512366) (lf 64325255864371) (lf 64325255864371)) (node (lf 6510272537) (lf 1071941932995690510) (lf 6510272537) (lf 6510272537)) (node (lf 2072701) (lf 5534662810227242549260) (lf 2072701) (lf 2072701))) (node (node (lf 31338296188949) (lf 900819991971561526) (lf 8707755023276515573828) (lf 31338296188949)) (node (lf 1564851) (lf 9297969755648862617644) (lf 1564851) (lf 1564851)) (node (lf 141302345490641) (lf 135247849324571) (lf 141302345490641) (lf 141302345490641)) (node (lf 3457297) (lf 1153011674090078222) (lf 3457297) (lf 3457297)))) (node (node (node (lf 872488965) (lf 3277145) (lf 1071939182068695062) (lf 872488965)) (node (lf 8486322024707295297670) (lf 139648178307096) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1026930679425286276) (lf 1008911876090331200) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1908937) (lf 1044942876092203076) (lf 1908937) (lf 1908937))) (node (node (lf 3020005387) (lf 810737553325326360) (lf 1044943972181000224) (lf 3020005387)) (node (lf 34637770711055) (lf 9297942725255005323292) (lf 34637770711055) (lf 34637770711055)) (node (lf 15034097864) (lf 698136016963354636) (lf 15034097864) (lf 15034097864)) (node (lf 16980549875) (lf 1152998479547695112) (lf 16980549875) (lf 16980549875))) (node (node (lf 117108525703317) (lf 15033172035) (lf 1153055656166457382) (lf 117108525703317)) (node (lf 846776247694688404) (lf 138550545711156) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 778267) (lf 138002669142036) (lf 778267) (lf 778267)) (node (lf 14093884496544902529086) (lf 76969572302860) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 237595) (lf 963875879145439267) (lf 1107999870830952518) (lf 237595)) (node (lf 4094074925) (lf 8264952088618760306734) (lf 4094074925) (lf 4094074925)) (node (lf 1925349) (lf 1130531060825522212) (lf 1925349) (lf 1925349)) (node (lf 3522845) (lf 1107999867072856078) (lf 3522845) (lf 3522845)))) (node (node (node (lf 11074183301) (lf 3162467) (lf 747687700647411744) (lf 11074183301)) (node (lf 127555161325704) (lf 7379508360984463310872) (lf 127555161325704) (lf 127555161325704)) (node (lf 4899528773) (lf 1135023662652096588) (lf 4899528773) (lf 4899528773)) (node (lf 7315497005) (lf 1071965573368102982) (lf 7315497005) (lf 7315497005))) (node (node (lf 385039) (lf 10940022812) (lf 1108015258624950304) (lf 385039)) (node (lf 8781442908838841073806) (lf 7822284264148849655836) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 64327135043605) (lf 114359612309516) (lf 64327135043605) (lf 64327135043605)) (node (lf 13798732086115580952630) (lf 74770549047304) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 47832447000599) (lf 107213927055404) (lf 1062963873080770608) (lf 47832447000599)) (node (lf 93696104730989123407855638) (lf 139650862661696) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1663131) (lf 1130512368188047382) (lf 1663131) (lf 1663131)) (node (lf 141304359002337) (lf 1062926485121597452) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 990895282651873428) (lf 116559171977292) (lf 1153052362060709992) (lf 990895282651873428)) (node (lf 1564735) (lf 8265096203806836424750) (lf 1564735) (lf 1564735)) (node (lf 7852597349) (lf 1130531060959739942) (lf 7852597349) (lf 7852597349)) (node (lf 3506477) (lf 1071938082556870676) (lf 3506477) (lf 3506477)))) (node (node (node (lf 10134560903) (lf 3195253) (lf 1062940778772611104) (lf 10134560903)) (node (lf 59926672416805) (lf 9371810764144247308312) (lf 59926672416805) (lf 59926672416805)) (node (lf 128107132035269) (lf 698139315229851656) (lf 128107132035269) (lf 128107132035269)) (node (lf 8523735087) (lf 138005219770486) (lf 8523735087) (lf 8523735087))) (node (node (lf 3288604685) (lf 963877533110681628) (lf 9002803831672416895012) (lf 3288604685)) (node (lf 106114751783085) (lf 9371909845535072895004) (lf 106114751783085) (lf 106114751783085)) (node (lf 52232641372183) (lf 698140415144149006) (lf 52232641372183) (lf 52232641372183)) (node (lf 17249001705) (lf 1153018270757289992) (lf 17249001705) (lf 17249001705))) (node (node (lf 963853893275631750) (lf 1135002774548742190) (lf 140750642249784) (lf 963853893275631750)) (node (lf 1405158271937314840) (lf 123159664394326) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 16980353237) (lf 16844783648) (lf 16980353237) (lf 16980353237)) (node (lf 3318163) (lf 675618011578810382) (lf 3318163) (lf 3318163))) (node (node (lf 1368227) (lf 1144030864524427348) (lf 1368227) (lf 1368227)) (node (lf 96716463925156082222497824) (lf 7822320306140008218676) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 16443547813) (lf 114361021718576) (lf 16443547813) (lf 16443547813)) (node (lf 3506491) (lf 8781541973183208931348) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1597573) (lf 3375437) (lf 6494001593950499291158) (lf 1597573)) (node (lf 10846928735012479320070) (lf 9371648634557661675544) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1663171) (lf 954863182198439990) (lf 1663171) (lf 1663171)) (node (lf 16577781959) (lf 16846028856) (lf 16577781959) (lf 16577781959))) (node (node (lf 13490135177) (lf 3408255) (lf 130849266139168) (lf 13490135177)) (node (lf 130304812884109) (lf 117658213859356) (lf 130304812884109) (lf 130304812884109)) (node (lf 12249124504285601103884) (lf 1044920334828765192) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 16577896691) (lf 140753461534830) (lf 16577896691) (lf 16577896691))) (node (node (lf 46732801187861) (lf 13423108168) (lf 7231916401692590342182) (lf 46732801187861)) (node (lf 33538930286613) (lf 116559910174766) (lf 33538930286613) (lf 33538930286613)) (node (lf 5704851481) (lf 1130485979774369812) (lf 5704851481) (lf 5704851481)) (node (lf 14020088513050138345532) (lf 936826797213990924) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 3825410069) (lf 1008906383028650038) (lf 1071971073677705284) (lf 3825410069)) (node (lf 1466539) (lf 7896071249239915102252) (lf 1466539) (lf 1466539)) (node (lf 140752589668572) (lf 17180876832) (lf 140752589668572) (lf 140752589668572)) (node (lf 3277077) (lf 1153018271159943182) (lf 3277077) (lf 3277077)))) (node (node (node (lf 2483134469) (lf 3391835) (lf 7305793441184017317910) (lf 2483134469)) (node (lf 11879637129) (lf 774702703892070424) (lf 11879637129) (lf 11879637129)) (node (lf 5839069255) (lf 8265096213702441074752) (lf 5839069255) (lf 5839069255)) (node (lf 15906726091) (lf 1071964473856475204) (lf 15906726091) (lf 15906726091))) (node (node (lf 5167751181) (lf 878307490654584856) (lf 1107994367903711264) (lf 5167751181)) (node (lf 91277957943850287122137102) (lf 810733699934355484) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14430150867) (lf 137998104789004) (lf 14430150867) (lf 14430150867)) (node (lf 16980549845) (lf 1152999579059339272) (lf 16980549845) (lf 16980549845))) (node (node (lf 99516339626117) (lf 16913031292) (lf 1098975073886732336) (lf 99516339626117)) (node (lf 9002857884217955877012) (lf 12214435894) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1810643) (lf 1071941933398343700) (lf 1810643) (lf 1810643)) (node (lf 141304358953199) (lf 1044912086343483404) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 1269899) (lf 1135012670153392192) (lf 1153055658313941062) (lf 1269899)) (node (lf 8389107757) (lf 7896026214343152943150) (lf 8389107757) (lf 8389107757)) (node (lf 1925351) (lf 1130534359360454692) (lf 1925351) (lf 1925351)) (node (lf 3260709) (lf 1153051256509267982) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1105927) (lf 3178857) (lf 114360215437344) (lf 1105927)) (node (lf 11611234443) (lf 9371756720948718764056) (lf 11611234443) (lf 11611234443)) (node (lf 4899528713) (lf 1144052852273938508) (lf 4899528713) (lf 4899528713)) (node (lf 138554371817700) (lf 1107994370387132486) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 95667109314694) (lf 878296495806578716) (lf 1108019656671526944) (lf 95667109314694)) (node (lf 1450033) (lf 7822320292945868685340) (lf 1450033) (lf 1450033)) (node (lf 990909030104334484) (lf 1062926485121359884) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 17114783975) (lf 1062924286098145288) (lf 17114783975) (lf 17114783975))) (node (node (lf 10256777027746147745798) (lf 1008913530458210348) (lf 140751448440880) (lf 10256777027746147745798)) (node (lf 1107989974220161190) (lf 123158724870216) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 6510321741) (lf 1130533258909286422) (lf 6510321741) (lf 6510321741)) (node (lf 141304358772929) (lf 8560172032700990390284) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 35736342732825) (lf 123156241842252) (lf 1153056760375722092) (lf 35736342732825)) (node (lf 4228309039) (lf 9372080992216517935150) (lf 4228309039) (lf 4228309039)) (node (lf 7315693605) (lf 1130534359494672422) (lf 7315693605) (lf 7315693605)) (node (lf 3457327) (lf 6493992585651732906004) (lf 3457327) (lf 3457327)))) (node (node (node (lf 11208351879) (lf 3252619) (lf 140748628738080) (lf 11208351879)) (node (lf 90673421238059478307651620) (lf 963853888912982040) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1044949476249747652) (lf 85221278220296) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1144045712696983726) (lf 1130534363923857512) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1225005489071439880) (lf 1135014318951071772) (lf 140748494667812) (lf 1225005489071439880)) (node (lf 1466419) (lf 95669054717996) (lf 1466419) (lf 1466419)) (node (lf 122609976533143) (lf 1130493675953225742) (lf 122609976533143) (lf 122609976533143)) (node (lf 17181884660) (lf 7305793433487435923464) (lf 17181884660) (lf 17181884660))) (node (node (lf 963870385950048390) (lf 864790095440904244) (lf 140750776483896) (lf 963870385950048390)) (node (lf 1007677) (lf 139653010145376) (lf 1007677) (lf 1007677)) (node (lf 1826911) (lf 138001997414432) (lf 1826911) (lf 1826911)) (node (lf 3514795) (lf 792711602964267022) (lf 3514795) (lf 3514795))) (node (node (lf 10773132750418740527108) (lf 1135024766928781398) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 11806208975238511067168) (lf 963869282075770932) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 7449944167) (lf 1062946276330831899) (lf 7449944167) (lf 7449944167)) (node (lf 3408193) (lf 1153055654958497812) (lf 3408193) (lf 3408193)))))) (node (node (node (node (node (lf 155653) (lf 3547567) (lf 891795194289324054) (lf 155653)) (node (lf 12148121765) (lf 1144052856904466556) (lf 12148121765) (lf 12148121765)) (node (lf 1153027620231151792) (lf 9371900851529957670964) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 7449927719) (lf 1098975073886666779) (lf 7449927719) (lf 7449927719))) (node (node (lf 1122313) (lf 3187075) (lf 1044931877552914464) (lf 1122313)) (node (lf 97318390292621) (lf 8265105198911463276568) (lf 97318390292621) (lf 97318390292621)) (node (lf 630859) (lf 1130494775062216712) (lf 630859) (lf 630859)) (node (lf 7449976937) (lf 1130534364192292972) (lf 7449976937) (lf 7449976937))) (node (node (lf 10134659219) (lf 13087637548) (lf 936857585150640164) (lf 10134659219)) (node (lf 16308936883) (lf 11543347244) (lf 16308936883) (lf 16308936883)) (node (lf 1108003719927611542) (lf 85221681070094) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1024123) (lf 8560181037701221892104) (lf 1024123) (lf 1024123))) (node (node (lf 1677910037) (lf 954862087988478004) (lf 140753058463800) (lf 1677910037)) (node (lf 417835) (lf 9297942734051098345516) (lf 417835) (lf 417835)) (node (lf 8523604055) (lf 129749620097051) (lf 8523604055) (lf 8523604055)) (node (lf 3260681) (lf 1044913185855111182) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1204363) (lf 3359055) (lf 936845489583030294) (lf 1204363)) (node (lf 11745419399) (lf 105563317338136) (lf 11745419399) (lf 11745419399)) (node (lf 97926090784102505085681668) (lf 9371909859828724056118) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1621353597059760200) (lf 138004682096696) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 9597722763) (lf 734172511369134104) (lf 114362363183136) (lf 9597722763)) (node (lf 8707709974640019669132) (lf 774704902915325980) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1504262753647902734) (lf 1130534357481406472) (lf 1504262753647902734) (lf 1504262753647902734)) (node (lf 16309182643) (lf 140754334679156) (lf 16309182643) (lf 16309182643))) (node (node (lf 86321931657363) (lf 1597516) (lf 936856485773213734) (lf 86321931657363)) (node (lf 93091568025198314593337364) (lf 100067638165556) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1549291054145536024) (lf 792718756500865044) (lf 1549291054145536024) (lf 1549291054145536024)) (node (lf 9445872513900345131228) (lf 8707529812508821061644) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 84626873552489231146975240) (lf 900825489529700416) (lf 1153049061109858372) (lf 84626873552489231146975240)) (node (lf 2056347) (lf 1008900880974053420) (lf 2056347) (lf 2056347)) (node (lf 942181) (lf 137999715598372) (lf 942181) (lf 942181)) (node (lf 3326231) (lf 936856484162600974) (lf 3326231) (lf 3326231)))) (node (node (node (lf 9463472261) (lf 3318163) (lf 1153030366324899862) (lf 9463472261)) (node (lf 15637717129) (lf 6715398552731947221016) (lf 15637717129) (lf 15637717129)) (node (lf 127008023044231) (lf 9298167925027583557696) (lf 127008023044231) (lf 127008023044231)) (node (lf 1941613) (lf 140750642700356) (lf 1941613) (lf 1941613))) (node (node (lf 774704907278172292) (lf 963853888912908312) (lf 134154378182688) (lf 774704907278172292)) (node (lf 131404458762415) (lf 7084369465202851627036) (lf 131404458762415) (lf 131404458762415)) (node (lf 8929188018558074372242) (lf 792710508485935116) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 139104664330421) (lf 675614713043927048) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 7822122132367603810436) (lf 878297596391964716) (lf 9002893910262034235440) (lf 7822122132367603810436)) (node (lf 31339772698647) (lf 139650191573046) (lf 31339772698647) (lf 31339772698647)) (node (lf 1827019) (lf 140754333892628) (lf 1827019) (lf 1827019)) (node (lf 140204310388959) (lf 140746883858444) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 85837127663781805736280084) (lf 954873085252239432) (lf 1071986467645800556) (lf 85837127663781805736280084)) (node (lf 16980123837) (lf 8265006131814288850990) (lf 16980123837) (lf 16980123837)) (node (lf 1925315) (lf 792724804284579878) (lf 1925315) (lf 1925315)) (node (lf 3260711) (lf 1153003977911222292) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1543626759) (lf 3285391) (lf 140748494503968) (lf 1543626759)) (node (lf 8633859947400709554314) (lf 9371765728147973521432) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 7047028745) (lf 96767426125872) (lf 7047028745) (lf 7047028745)) (node (lf 138554371768492) (lf 138004280246376) (lf 138554371768492) (lf 138554371768492))) (node (node (lf 2214715405) (lf 864776894858919964) (lf 792723698129174564) (lf 2214715405)) (node (lf 4362477615) (lf 1008892084881031196) (lf 4362477615) (lf 4362477615)) (node (lf 1761367) (lf 1098963530625744908) (lf 1761367) (lf 1761367)) (node (lf 16577650871) (lf 936838891573641224) (lf 16577650871) (lf 16577650871))) (node (node (lf 118207768879251) (lf 819750800632234030) (lf 1153051258790969392) (lf 118207768879251)) (node (lf 35737953558581) (lf 15033172044) (lf 35737953558581) (lf 35737953558581)) (node (lf 6241820701) (lf 90170355646496) (lf 6241820701) (lf 6241820701)) (node (lf 1157564759124213952) (lf 1062963870664851468) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 4362346521) (lf 139651063988300) (lf 4362346521) (lf 4362346521)) (node (lf 17114341567) (lf 7379562419573154644020) (lf 17114341567) (lf 17114341567)) (node (lf 16443580645) (lf 140754334040102) (lf 16443580645) (lf 16443580645)) (node (lf 3178809) (lf 8707655917696434176020) (lf 3178809) (lf 3178809))))) (node (node (node (node (lf 548871) (lf 3293509) (lf 1071939182068498454) (lf 548871)) (node (lf 15369412773) (lf 6715317487938654404632) (lf 15369412773) (lf 15369412773)) (node (lf 140750441906352) (lf 7379562420672666271798) (lf 140750441906352) (lf 140750441906352)) (node (lf 16040927463) (lf 1130538758212337712) (lf 16040927463) (lf 16040927463))) (node (node (lf 9740205143286557491204) (lf 3416479) (lf 1107982273275625504) (lf 9740205143286557491204)) (node (lf 97318390243469) (lf 95667980976156) (lf 97318390243469) (lf 97318390243469)) (node (lf 42336231399437) (lf 137997836550152) (lf 42336231399437) (lf 42336231399437)) (node (lf 202317522370664) (lf 1108015261108060268) (lf 202317522370664) (lf 202317522370664))) (node (node (lf 14161207443) (lf 12080930868) (lf 1062963872275464228) (lf 14161207443)) (node (lf 8929043885775664726162) (lf 138550008840236) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 5839167561) (lf 891797947900542990) (lf 5839167561) (lf 5839167561)) (node (lf 2089211) (lf 9076861008551869251592) (lf 2089211) (lf 2089211))) (node (node (lf 31337759301641) (lf 1135006073083625524) (lf 140753863868472) (lf 31337759301641)) (node (lf 1548459) (lf 810742496027377708) (lf 1548459) (lf 1548459)) (node (lf 17114587351) (lf 138004682096672) (lf 17114587351) (lf 17114587351)) (node (lf 3244301) (lf 1107963581577822222) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1597587) (lf 3539279) (lf 891795194289520662) (lf 1597587)) (node (lf 15503515783) (lf 117657945423896) (lf 15503515783) (lf 15503515783)) (node (lf 125908377215173) (lf 9371846814931498893376) (lf 125908377215173) (lf 125908377215173)) (node (lf 15638241481) (lf 891820488761327684) (lf 15638241481) (lf 15638241481))) (node (node (lf 13624270987) (lf 13087473688) (lf 1107993268392067104) (lf 13624270987)) (node (lf 26941189316623) (lf 7822203199355556839452) (lf 26941189316623) (lf 26941189316623)) (node (lf 1712328) (lf 1130538755527983112) (lf 1712328) (lf 1712328)) (node (lf 13724936101522781798484) (lf 936825697433911304) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 117108525670547) (lf 14362001475) (lf 1044949473900167206) (lf 117108525670547)) (node (lf 103915996881045) (lf 116560312827956) (lf 103915996881045) (lf 103915996881045)) (node (lf 1007709) (lf 891797948303196180) (lf 1007709) (lf 1007709)) (node (lf 9335178535360133824700) (lf 738667307118886924) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 10268885128) (lf 954868685058244672) (lf 1044949476047650886) (lf 10268885128)) (node (lf 4362575917) (lf 9298167914032467279916) (lf 4362575917) (lf 4362575917)) (node (lf 942147) (lf 1130512369127571492) (lf 942147) (lf 942147)) (node (lf 3440925) (lf 1062963870799069198) (lf 3440925) (lf 3440925)))) (node (node (node (lf 10000375941) (lf 3490145) (lf 9076861016248450646038) (lf 10000375941)) (node (lf 1044931881714614408) (lf 9371729699350954491928) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 8486466154191170060422) (lf 9298122893429356281928) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7315693645) (lf 1130531063107223622) (lf 7315693645) (lf 7315693645))) (node (node (lf 774704907278172292) (lf 1144003925751349272) (lf 1108013059601661984) (lf 774704907278172292)) (node (lf 131404458745999) (lf 9371765730346996776988) (lf 131404458745999) (lf 131404458745999)) (node (lf 7852433477) (lf 1130511268005314572) (lf 7852433477) (lf 7852433477)) (node (lf 13798732086116386390070) (lf 936831194992132104) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 7822230220957885309060) (lf 878307491996762156) (lf 8707755012281399296048) (lf 7822230220957885309060)) (node (lf 65424633258023) (lf 117660629778496) (lf 65424633258023) (lf 65424633258023)) (node (lf 2056403) (lf 1130500273559961622) (lf 2056403) (lf 2056403)) (node (lf 9445881521099197104318) (lf 936845488911941644) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 121506572181645) (lf 1135017070347386952) (lf 140753864622196) (lf 121506572181645)) (node (lf 12684992669) (lf 9371846805035894243374) (lf 12684992669) (lf 12684992669)) (node (lf 8929278100447367282850) (lf 891803996086911014) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3391789) (lf 882786895388737556) (lf 3391789) (lf 3391789)))) (node (node (node (lf 4764917767) (lf 3482023) (lf 891803990382395424) (lf 4764917767)) (node (lf 59926403964965) (lf 7896071238244798824472) (lf 59926403964965) (lf 59926403964965)) (node (lf 128107132035271) (lf 1130480481410842632) (lf 128107132035271) (lf 128107132035271)) (node (lf 909359) (lf 130855843618926) (lf 909359) (lf 909359))) (node (node (lf 3288604687) (lf 107212853313564) (lf 8560081973902582349860) (lf 3288604687)) (node (lf 401453) (lf 8265096193911231774748) (lf 401453) (lf 401453)) (node (lf 7986667543) (lf 140754333827084) (lf 7986667543) (lf 7986667543)) (node (lf 9372058511608756486326) (lf 936845488643506184) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 118209782145171) (lf 107214061273134) (lf 891820483057057848) (lf 118209782145171)) (node (lf 1405158271937331252) (lf 123159530176596) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 15101305045) (lf 96767425511456) (lf 15101305045) (lf 15101305045)) (node (lf 3219847) (lf 9076861010750892507148) (lf 3219847) (lf 3219847))) (node (node (lf 303139) (lf 1008922877850550356) (lf 303139) (lf 303139)) (node (lf 1144019871287656622) (lf 8265006135112823734324) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 15906676933) (lf 1130511270421233712) (lf 15906676933) (lf 15906676933)) (node (lf 3359035) (lf 936856484565254164) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1138821) (lf 3260743) (lf 936838892513165334) (lf 1138821)) (node (lf 125906229436549) (lf 7895909108658213191704) (lf 125906229436549) (lf 125906229436549)) (node (lf 680003) (lf 7896107283534492270646) (lf 680003) (lf 680003)) (node (lf 16577847527) (lf 138001863180344) (lf 16577847527) (lf 16577847527))) (node (node (lf 10268778629) (lf 3539325) (lf 13959102496) (lf 10268778629)) (node (lf 130304007577741) (lf 109961632350236) (lf 130304007577741) (lf 130304007577741)) (node (lf 12249052438445024641036) (lf 1130512367248523272) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 7986913395) (lf 1130537662861443182) (lf 7986913395) (lf 7986913395))) (node (node (lf 29139004497941) (lf 12886237248) (lf 140751448342564) (lf 29139004497941)) (node (lf 29140480991253) (lf 105564793733166) (lf 29140480991253) (lf 29140480991253)) (node (lf 5839069209) (lf 1130534357884059662) (lf 5839069209) (lf 5839069209)) (node (lf 14020088513050675347548) (lf 639588115048153100) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 2214797333) (lf 900827140072210486) (lf 1153030369411907652) (lf 2214797333)) (node (lf 1564843) (lf 7084369473998944649260) (lf 1564843) (lf 1564843)) (node (lf 141302345474257) (lf 135248185573408) (lf 141302345474257) (lf 141302345474257)) (node (lf 3522833) (lf 936839991487938574) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1409359877) (lf 3293529) (lf 1098960780235571222) (lf 1409359877)) (node (lf 11879637157) (lf 6420241640352802766872) (lf 11879637157) (lf 11879637157)) (node (lf 8412670170696942895236) (lf 1135012667535753280) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1925227) (lf 1130531062973005892) (lf 1925227) (lf 1925227))) (node (node (lf 3020005381) (lf 819744752580083736) (lf 1062958370958917664) (lf 3020005381)) (node (lf 61026049777679) (lf 9371729701549977747484) (lf 61026049777679) (lf 61026049777679)) (node (lf 5839167571) (lf 698139315498287116) (lf 5839167571) (lf 5839167571)) (node (lf 16443662549) (lf 936826796945555464) (lf 16443662549) (lf 16443662549))) (node (node (lf 99516071190661) (lf 15033983072) (lf 891809487940681776) (lf 99516071190661)) (node (lf 1098981675319574692) (lf 139650057355316) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 614427) (lf 1130531059751780372) (lf 614427) (lf 614427)) (node (lf 14093884496544902398014) (lf 882782497342226444) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 221203) (lf 963877535526600768) (lf 140751448621126) (lf 221203)) (node (lf 4094074909) (lf 7084369475098456277038) (lf 4094074909) (lf 4094074909)) (node (lf 1990885) (lf 1062939682415673380) (lf 1990885) (lf 1990885)) (node (lf 3178789) (lf 140751448162318) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13221666949) (lf 3195235) (lf 792723697592205344) (lf 13221666949)) (node (lf 1400875) (lf 810731500911099928) (lf 1400875) (lf 1400875)) (node (lf 57729259987013) (lf 1144031961552699468) (lf 57729259987013) (lf 57729259987013)) (node (lf 68726792233005) (lf 1130534361642156102) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 3154239499) (lf 10469531676) (lf 140753326932000) (lf 3154239499)) (node (lf 8781505959783715651726) (lf 7896071240443822080028) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 121510330671253) (lf 114358605537292) (lf 121510330671253) (lf 121510330671253)) (node (lf 17114783987) (lf 882780298318970888) (lf 17114783987) (lf 17114783987))) (node (node (lf 47832446984211) (lf 954857689941966892) (lf 1071971072335527984) (lf 47832446984211)) (node (lf 93696104730988573316399126) (lf 13422395464) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 9224371956932425629850) (lf 138002669158422) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 141304359002305) (lf 140746884055052) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 990895282651873420) (lf 116553870311491) (lf 9076870070726705397868) (lf 990895282651873420)) (node (lf 4362592311) (lf 9371909855430677545006) (lf 4362592311) (lf 4362592311)) (node (lf 7047258181) (lf 1062940781927301158) (lf 7047258181) (lf 7047258181)) (node (lf 3522861) (lf 1098959680723746836) (lf 3522861) (lf 3522861)))) (node (node (node (lf 11208302727) (lf 3277173) (lf 1071947978161569824) (lf 11208302727)) (node (lf 59926672416781) (lf 7822320290746845429784) (lf 59926672416781) (lf 59926672416781)) (node (lf 114912455598217) (lf 1130484879457419272) (lf 114912455598217) (lf 114912455598217)) (node (lf 140203773485231) (lf 17181925584) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 3288604681) (lf 1008895937198424092) (lf 9076590807967389319204) (lf 3288604681)) (node (lf 12953460911) (lf 9298167905236374257692) (lf 12953460911) (lf 12953460911)) (node (lf 65426780905495) (lf 1130485979371716622) (lf 65426780905495) (lf 65426780905495)) (node (lf 17248985321) (lf 114358336552968) (lf 17248985321) (lf 17248985321))) (node (node (lf 963870386017198226) (lf 1144009973803499566) (lf 114362497417272) (lf 963870386017198226)) (node (lf 516157) (lf 138552827412566) (lf 516157) (lf 516157)) (node (lf 14832803997) (lf 107762541953056) (lf 14832803997) (lf 14832803997)) (node (lf 3350935) (lf 1153003977508569102) (lf 3350935) (lf 3350935))) (node (node (lf 1400995) (lf 1144030862041055299) (lf 1400995) (lf 1400995)) (node (lf 11806208975238779568176) (lf 7896107282434980642868) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15369543845) (lf 138002669371440) (lf 15369543845) (lf 15369543845)) (node (lf 3522875) (lf 9076861015148939018260) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1138823) (lf 3391821) (lf 7231871356900223533078) (lf 1138823)) (node (lf 10847144912193109418018) (lf 94568200896536) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 1728707) (lf 1008906378532192310) (lf 1728707) (lf 1728707)) (node (lf 16577781927) (lf 138004279394360) (lf 16577781927) (lf 16577781927))) (node (node (lf 900803497552822404) (lf 3441023) (lf 134148203675680) (lf 900803497552822404)) (node (lf 6936768500368374268044) (lf 123155772080156) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 7449698375) (lf 1130531058946473992) (lf 7449698375) (lf 7449698375)) (node (lf 16443662547) (lf 140754334629998) (lf 16443662547) (lf 16443662547))) (node (node (lf 83418980732527781374738436) (lf 13422362691) (lf 9076590809066900946982) (lf 83418980732527781374738436)) (node (lf 31339638464533) (lf 117659421818926) (lf 31339638464533) (lf 31339638464533)) (node (lf 6510157849) (lf 137998641659924) (lf 6510157849) (lf 6510157849)) (node (lf 114852565098911132447113276) (lf 8559928838321111941132) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 31338296188937) (lf 1008913531129298998) (lf 1098992671441977412) (lf 31338296188937)) (node (lf 1466523) (lf 8265006130714777223212) (lf 1466523) (lf 1466523)) (node (lf 1153045214564942032) (lf 17181925408) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3293461) (lf 114358739206158) (lf 3293461) (lf 3293461)))) (node (node (node (lf 4630618117) (lf 3440987) (lf 8560172038198548529174) (lf 4630618117)) (node (lf 15637815463) (lf 7822194189957278826520) (lf 15637815463) (lf 15637815463)) (node (lf 98531217821732469624815622) (lf 9298113881832055013440) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15906726059) (lf 1130534361507938372) (lf 15906726059) (lf 15906726059))) (node (node (lf 42334217805837) (lf 900827138058944536) (lf 140750776483872) (lf 42334217805837)) (node (lf 131403519221931) (lf 7896017197248293535772) (lf 131403519221931) (lf 131403519221931)) (node (lf 16309199059) (lf 738675560435449868) (lf 16309199059) (lf 16309199059)) (node (lf 16980549813) (lf 5534689829625983565832) (lf 16980549813) (lf 16980549813))) (node (node (lf 117108525670533) (lf 17046986878) (lf 1107982273275691056) (lf 117108525670533)) (node (lf 1098981675319459988) (lf 116560447045686) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 1810635) (lf 1130534358286712852) (lf 1810635) (lf 1810635)) (node (lf 141304358953183) (lf 1062926485121400844) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 1286173) (lf 1135014321366990912) (lf 1062977069367787624) (lf 1286173)) (node (lf 8389107741) (lf 8264961095818015064110) (lf 8389107741) (lf 8389107741)) (node (lf 1990887) (lf 1130537657895387172) (lf 1990887) (lf 1990887)) (node (lf 3309861) (lf 9076870019049658892302) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1006706695) (lf 3211625) (lf 1062939679260966944) (lf 1006706695)) (node (lf 15772000427) (lf 7084369463003828371480) (lf 15772000427) (lf 15772000427)) (node (lf 57729259986953) (lf 9371954912317672259668) (lf 57729259986953) (lf 57729259986953)) (node (lf 1135037413930598572) (lf 1130538759688732742) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 11678113930) (lf 783715955829489692) (lf 140753998102560) (lf 11678113930)) (node (lf 35737416622125) (lf 9298059818845317169180) (lf 35737416622125) (lf 35737416622125)) (node (lf 1098999269653364884) (lf 1062934733606715404) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 17114783959) (lf 1071931485487104008) (lf 17114783959) (lf 17114783959))) (node (node (lf 10256777044238889312274) (lf 1135001675037114412) (lf 1153049059767681072) (lf 10256777044238889312274)) (node (lf 1107989974220161174) (lf 138551887888456) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 8389402717) (lf 1130534358420930582) (lf 8389402717) (lf 8389402717)) (node (lf 17249050849) (lf 8781532961585907662860) (lf 17249050849) (lf 17249050849))) (node (node (lf 53328528777241) (lf 123151745384515) (lf 53328528777241) (lf 53328528777241)) (node (lf 8523341879) (lf 7379517383576880857140) (lf 8523341879) (lf 8523341879)) (node (lf 7852564549) (lf 1130537658029604902) (lf 7852564549) (lf 7852564549)) (node (lf 3522863) (lf 936838892378947604) (lf 3522863) (lf 3522863)))) (node (node (node (lf 13355835527) (lf 3277175) (lf 96760781733920) (lf 13355835527)) (node (lf 90673421184014633310388236) (lf 1008889885857775640) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 936859236700815496) (lf 137997836353544) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 131407344877742) (lf 1130537662458789992) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1225005489071423496) (lf 1144003926019784732) (lf 7305793448880598712356) (lf 1225005489071423496)) (node (lf 3691421747) (lf 98967589650476) (lf 3691421747) (lf 3691421747)) (node (lf 135804116066455) (lf 747682759824424974) (lf 135804116066455) (lf 135804116066455)) (node (lf 16510779624) (lf 936856483759947784) (lf 16510779624) (lf 16510779624))) (node (node (lf 1253401) (lf 878307492533633076) (lf 127557308317752) (lf 1253401)) (node (lf 516147) (lf 139654889193596) (lf 516147) (lf 516147)) (node (lf 6510338135) (lf 13959913504) (lf 6510338135) (lf 6510338135)) (node (lf 3547567) (lf 78069083930638) (lf 3547567) (lf 3547567))) (node (node (lf 10773348927599370608674) (lf 1144031966183538774) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 11806208974138999439392) (lf 1008905279020564532) (lf 11806208974138999439392) (lf 11806208974138999439392)) (node (lf 7986815079) (lf 1062946279485440048) (lf 7986815079) (lf 7986815079)) (node (lf 3440961) (lf 1153056754470141972) (lf 3440961) (lf 3440961)))))) (node (node (node (node (node (lf 548869) (lf 3178821) (lf 114359275880470) (lf 548869)) (node (lf 11611185285) (lf 85772107743256) (lf 11611185285) (lf 11611185285)) (node (lf 140750441922748) (lf 8265105214304626065460) (lf 140750441922748) (lf 140750441922748)) (node (lf 7986798663) (lf 1098975076504469552) (lf 7986798663) (lf 7986798663))) (node (node (lf 1677795335) (lf 3219847) (lf 1062946276330831904) (lf 1677795335)) (node (lf 130303739125925) (lf 9371909843336049639448) (lf 130303739125925) (lf 130303739125925)) (node (lf 614411) (lf 792718755695558664) (lf 614411) (lf 614411)) (node (lf 7449976881) (lf 1099008061853302892) (lf 7449976881) (lf 7449976881))) (node (node (lf 12013707411) (lf 11678277678) (lf 9076689887159191650340) (lf 12013707411)) (node (lf 12282388627) (lf 116559775957036) (lf 12282388627) (lf 12282388627)) (node (lf 1108007568553853078) (lf 137998239203342) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1040507) (lf 1153030365385375752) (lf 1040507) (lf 1040507))) (node (node (lf 18143619768329) (lf 954870335466537012) (lf 1108015258624950328) (lf 18143619768329)) (node (lf 94905178124558540946620442) (lf 9371729710346070769708) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1040479) (lf 129752774836256) (lf 1040479) (lf 1040479)) (node (lf 3293449) (lf 1062927584633028622) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1335435) (lf 3408207) (lf 9076590800270807924758) (lf 1335435)) (node (lf 15503581351) (lf 109961363914776) (lf 15503581351) (lf 15503581351)) (node (lf 97926681079912863791333380) (lf 9371954895824997842998) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638257865) (lf 138005084799032) (lf 15638257865) (lf 15638257865))) (node (node (lf 11476770955) (lf 878287699444989976) (lf 1044942872669356064) (lf 11476770955)) (node (lf 8707709976289488437388) (lf 7895981168451274506268) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1504262754990112782) (lf 1098963530357309448) (lf 1504262754990112782) (lf 1504262754990112782)) (node (lf 9224480056519836713138) (lf 140753998405750) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 99516071190675) (lf 14228414548) (lf 1153029267886997542) (lf 99516071190675)) (node (lf 93091568025196665124454420) (lf 105565196386356) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1549291054011318296) (lf 1130500273425743892) (lf 1549291054011318296) (lf 1549291054011318296)) (node (lf 9445872513900345131196) (lf 8781316788803793485836) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 84122774184073) (lf 105564055633984) (lf 9076861041537218084932) (lf 84122774184073)) (node (lf 9224227824150015983770) (lf 1135001672419475500) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 827459) (lf 882795697320525860) (lf 827459) (lf 827459)) (node (lf 3424537) (lf 8560172033800502018062) (lf 3424537) (lf 3424537)))) (node (node (node (lf 10000343173) (lf 3375457) (lf 1107999867609726998) (lf 10000343173)) (node (lf 15637815433) (lf 7084333434206809341976) (lf 15637815433) (lf 15637815433)) (node (lf 1035945575462789314) (lf 9371954901322555981888) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7315742797) (lf 140754334285892) (lf 7315742797) (lf 7315742797))) (node (node (lf 85771370446980) (lf 1008913529116033048) (lf 135253889826848) (lf 85771370446980)) (node (lf 131403519221903) (lf 819740899189112860) (lf 131403519221903) (lf 131403519221903)) (node (lf 1744981) (lf 1130500272888872972) (lf 1744981) (lf 1744981)) (node (lf 9298262528114529304756) (lf 6124994647185017716744) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 7822230220957885309074) (lf 810742501865848876) (lf 9076680886557006659632) (lf 7822230220957885309074)) (node (lf 65424767508519) (lf 109964048269376) (lf 65424767508519) (lf 65424767508519)) (node (lf 2056415) (lf 137998775877654) (lf 2056415) (lf 2056415)) (node (lf 9445881521099734106334) (lf 936838891842076684) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 85837127663781805736280076) (lf 963880282359513160) (lf 1099008065410072684) (lf 85837127663781805736280076)) (node (lf 12685058221) (lf 7822320302841473335342) (lf 12685058221) (lf 12685058221)) (node (lf 1925283) (lf 1130500274633703462) (lf 1925283) (lf 1925283)) (node (lf 3309863) (lf 747678904554356756) (lf 3309863) (lf 3309863)))) (node (node (node (lf 2617368583) (lf 3375473) (lf 792724797103849504) (lf 2617368583)) (node (lf 1417261) (lf 7379562404179991855128) (lf 1417261) (lf 1417261)) (node (lf 114912455614661) (lf 129752774959212) (lf 114912455614661) (lf 114912455614661)) (node (lf 1957999) (lf 129756331606043) (lf 1957999) (lf 1957999))) (node (node (lf 3288457229) (lf 878307490923020316) (lf 7231916400593078714404) (lf 3288457229)) (node (lf 401455) (lf 1134992876326453276) (lf 401455) (lf 401455)) (node (lf 6376054807) (lf 1130537656284774412) (lf 6376054807) (lf 6376054807)) (node (lf 140204310421687) (lf 1153011673687425032) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 100615582834823) (lf 864786796906020910) (lf 1153052358302613552) (lf 100615582834823)) (node (lf 31339772813337) (lf 16912449612) (lf 31339772813337) (lf 31339772813337)) (node (lf 8389369933) (lf 137999715434528) (lf 8389369933) (lf 8389369933)) (node (lf 3162371) (lf 1071971069919608844) (lf 3162371) (lf 3162371))) (node (node (lf 6509830169) (lf 963886874261880899) (lf 6509830169) (lf 6509830169)) (node (lf 12819292335) (lf 864790089602433076) (lf 12819292335) (lf 12819292335)) (node (lf 15638241477) (lf 96767425577008) (lf 15638241477) (lf 15638241477)) (node (lf 3211577) (lf 114359141859348) (lf 3211577) (lf 3211577))))) (node (node (node (node (lf 548883) (lf 3342661) (lf 1107967979624333334) (lf 548883)) (node (lf 15369281669) (lf 7084252369413516525592) (lf 15369281669) (lf 15369281669)) (node (lf 565315) (lf 7822284278442500816950) (lf 565315) (lf 565315)) (node (lf 16577798375) (lf 140749299908635) (lf 16577798375) (lf 16577798375))) (node (node (lf 10268778631) (lf 3441021) (lf 140749299908640) (lf 10268778631)) (node (lf 130304007577765) (lf 98966515908636) (lf 130304007577765) (lf 130304007577765)) (node (lf 51132458639373) (lf 882790748243132424) (lf 51132458639373) (lf 51132458639373)) (node (lf 202317522370608) (lf 1108015258960576620) (lf 202317522370608) (lf 202317522370608))) (node (node (lf 14161436819) (lf 12080144436) (lf 1071971071530221604) (lf 14161436819)) (node (lf 1482805) (lf 139649520484396) (lf 1482805) (lf 1482805)) (node (lf 5839167513) (lf 1130531059349127182) (lf 5839167513) (lf 5839167513)) (node (lf 2056435) (lf 1153055654153191432) (lf 2056435) (lf 2056435))) (node (node (lf 1677910025) (lf 1135014320561684532) (lf 936857587298123844) (lf 1677910025)) (node (lf 1548443) (lf 7822230229749414133804) (lf 1548443) (lf 1548443)) (node (lf 1843297) (lf 134150821412896) (lf 1843297) (lf 1843297)) (node (lf 3375377) (lf 140747018076174) (lf 3375377) (lf 3375377)))) (node (node (node (lf 7158066364012550996100) (lf 3178841) (lf 114359276077078) (lf 7158066364012550996100)) (node (lf 100617059360903) (lf 123155503644696) (lf 100617059360903) (lf 100617059360903)) (node (lf 1026937276696404162) (lf 954868679756578880) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1908965) (lf 1130512371275055172) (lf 1908965) (lf 1908965))) (node (node (lf 7453250302387237781643) (lf 774708756306296856) (lf 140750642249760) (lf 7453250302387237781643)) (node (lf 61026184060967) (lf 7895990175650529263644) (lf 61026184060967) (lf 61026184060967)) (node (lf 1835217) (lf 140747891343368) (lf 1835217) (lf 1835217)) (node (lf 13724904574675183108148) (lf 8707493781512778776584) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 86321931657349) (lf 14362894422) (lf 140751448358950) (lf 86321931657349)) (node (lf 134702859460757) (lf 117659824472116) (lf 134702859460757) (lf 134702859460757)) (node (lf 761883) (lf 1130512368053829652) (lf 761883) (lf 761883)) (node (lf 2089087) (lf 747674506507845644) (lf 2089087) (lf 2089087))) (node (node (lf 10268868744) (lf 954868679756505152) (lf 1062963874557165638) (lf 10268868744)) (node (lf 4362575901) (lf 9371954890327439704108) (lf 4362575901) (lf 4362575901)) (node (lf 106994141370981130044981282) (lf 114360216412196) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3473693) (lf 1071971070053826574) (lf 3473693) (lf 3473693)))) (node (node (node (lf 11074117765) (lf 3514795) (lf 1153055655092715542) (lf 11074117765)) (node (lf 127554490237064) (lf 6715425574329711493144) (lf 127554490237064) (lf 127554490237064)) (node (lf 1035945575395639430) (lf 9371909869724328706120) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 8389501005) (lf 1062958374113345606) (lf 8389501005) (lf 8389501005))) (node (node (lf 94568470126724) (lf 1143997876692082712) (lf 140753058463776) (lf 94568470126724)) (node (lf 7010555477762724118670) (lf 7379562406379015110684) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 5704818709) (lf 891797947766325260) (lf 5704818709) (lf 5704818709)) (node (lf 13798732086116386258998) (lf 8781325793804024987656) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 1237015) (lf 900814494413422636) (lf 1153030368069730352) (lf 1237015)) (node (lf 34638307581975) (lf 123158187999296) (lf 34638307581975) (lf 34638307581975)) (node (lf 1728667) (lf 137998776074262) (lf 1728667) (lf 1728667)) (node (lf 9408965512754617893054) (lf 8707655913298387664908) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 846763051944411276) (lf 1144024267454660680) (lf 9076861061328427384936) (lf 846763051944411276)) (node (lf 16980091053) (lf 1008901980485681198) (lf 16980091053) (lf 16980091053)) (node (lf 1876069) (lf 1130512369261789222) (lf 1876069) (lf 1876069)) (node (lf 3440941) (lf 114359141662740) (lf 3440941) (lf 3440941)))) (node (node (node (lf 4765048839) (lf 3424627) (lf 114360349671456) (lf 4765048839)) (node (lf 33538393350181) (lf 8265006119719660945432) (lf 33538393350181) (lf 33538393350181)) (node (lf 114912455614601) (lf 698136016694919176) (lf 114912455614601) (lf 114912455614601)) (node (lf 7449960495) (lf 138004682899566) (lf 7449960495) (lf 7449960495))) (node (node (lf 2214699017) (lf 954852741669879836) (lf 8707655926492527198244) (lf 2214699017)) (node (lf 532529) (lf 9298113862040845713436) (lf 532529) (lf 532529)) (node (lf 65426781003847) (lf 698139315632504846) (lf 65426781003847) (lf 65426781003847)) (node (lf 17249001717) (lf 8707655911099364409352) (lf 17249001717) (lf 17249001717))) (node (node (lf 118209782145159) (lf 954870335063883822) (lf 114362363183160) (lf 118209782145159)) (node (lf 1405154423445291032) (lf 138552693194836) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 16980386013) (lf 138000520839200) (lf 16980386013) (lf 16980386013)) (node (lf 3285391) (lf 1153051256375050252) (lf 3285391) (lf 3285391))) (node (node (lf 319523) (lf 1135023665269669972) (lf 319523) (lf 319523)) (node (lf 1581121) (lf 9298023803242437673012) (lf 1581121) (lf 1581121)) (node (lf 15906676901) (lf 891809493645049904) (lf 15906676901) (lf 15906676901)) (node (lf 3391803) (lf 8560172037099036901396) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1204357) (lf 3293511) (lf 9076536757075279380502) (lf 1204357)) (node (lf 8412526040113556504708) (lf 8264843990133075312664) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1614019) (lf 9298059833138968330294) (lf 1614019) (lf 1614019)) (node (lf 16040911047) (lf 138001997414456) (lf 16040911047) (lf 16040911047))) (node (node (lf 110511187370117) (lf 3359103) (lf 127550328602656) (lf 110511187370117)) (node (lf 103915460010125) (lf 10469605404) (lf 103915460010125) (lf 103915460010125)) (node (lf 12249124496039062568972) (lf 114359612276744) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 7986896979) (lf 1108016360619688046) (lf 7986896979) (lf 7986896979))) (node (node (lf 46731190542357) (lf 12885450816) (lf 9076861023945032040484) (lf 46731190542357)) (node (lf 64324987412517) (lf 109962840309806) (lf 64324987412517) (lf 64324987412517)) (node (lf 6510256201) (lf 1130538755930636302) (lf 6510256201) (lf 6510256201)) (node (lf 14020088513050675347516) (lf 7231763265011608305676) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 31337759285257) (lf 100066497495094) (lf 1044949475913433156) (lf 31337759285257)) (node (lf 1564827) (lf 819749695282135084) (lf 1564827) (lf 1564827)) (node (lf 1153045214564942032) (lf 138005219033120) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3522835) (lf 936845489046159374) (lf 3522835) (lf 3522835)))) (node (node (node (lf 2483101701) (lf 3342681) (lf 1107967979624529942) (lf 2483101701)) (node (lf 11208532105) (lf 6641602569237720039448) (lf 11208532105) (lf 11208532105)) (node (lf 1026937276495052932) (lf 1144019866924712000) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7449976939) (lf 1062957274601717828) (lf 7449976939) (lf 7449976939))) (node (node (lf 3020136461) (lf 864780748853870616) (lf 1071965570347876384) (lf 3020136461)) (node (lf 91277957943850287122169894) (lf 7084360458003596869660) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 5704933395) (lf 1130484879725854732) (lf 5704933395) (lf 5704933395)) (node (lf 16443662517) (lf 8707502788712033533960) (lf 16443662517) (lf 16443662517))) (node (node (lf 117108257235077) (lf 16912769148) (lf 114361020907568) (lf 117108257235077)) (node (lf 1098981675319574676) (lf 105565330604086) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 104576584825608356753915930) (lf 1062934734143586324) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 14093884496544365527102) (lf 891789696731185164) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1286299) (lf 1008911880586788928) (lf 1153049061244076102) (lf 1286299)) (node (lf 8389107765) (lf 7379517380278345973806) (lf 8389107765) (lf 8389107765)) (node (lf 1876163) (lf 1130533259848810532) (lf 1876163) (lf 1876163)) (node (lf 3195173) (lf 1153049057485979662) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13221798021) (lf 3260771) (lf 90163711868960) (lf 13221798021)) (node (lf 3154485291) (lf 7822230218754297856024) (lf 3154485291) (lf 3154485291)) (node (lf 40136939708425) (lf 1135030259721961548) (lf 40136939708425) (lf 40136939708425)) (node (lf 139104127639725) (lf 1098987171132375110) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 95667109314694) (lf 13087506460) (lf 1108016358136594464) (lf 95667109314694)) (node (lf 8781505959783715618958) (lf 8265006121918684200988) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 134704470204565) (lf 1044920335097200652) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577880279) (lf 891787497707929608) (lf 16577880279) (lf 16577880279))) (node (node (lf 47832446984199) (lf 963877534184423468) (lf 1098992670099800112) (lf 47832446984199)) (node (lf 135801968320663) (lf 116561655005256) (lf 135801968320663) (lf 135801968320663)) (node (lf 1810525) (lf 1130531059885998102) (lf 1810525) (lf 1810525)) (node (lf 17249067233) (lf 7305793435686459179020) (lf 17249067233) (lf 17249067233))) (node (node (lf 8117414155484147122316) (lf 116561319460940) (lf 1153052362329145452) (lf 8117414155484147122316)) (node (lf 4362592303) (lf 9298167915131978907694) (lf 4362592303) (lf 4362592303)) (node (lf 7047258149) (lf 1130533259983028262) (lf 7047258149) (lf 7047258149)) (node (lf 3359023) (lf 1107966880112705556) (lf 3359023) (lf 3359023)))) (node (node (node (lf 13355786375) (lf 3309941) (lf 1098969576328445984) (lf 13355786375)) (node (lf 59926403915789) (lf 9371846792941266337816) (lf 59926403915789) (lf 59926403915789)) (node (lf 128106595131529) (lf 698140414741495816) (lf 128106595131529) (lf 128106595131529)) (node (lf 140203773452463) (lf 1062977065811017832) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1225005487863463944) (lf 1008913529384468508) (lf 1153018272636338212) (lf 1225005487863463944)) (node (lf 12953460909) (lf 9371954881531346681884) (lf 12953460909) (lf 12953460909)) (node (lf 118211661586583) (lf 85221680873486) (lf 118211661586583) (lf 118211661586583)) (node (lf 140753999134952) (lf 1071931485487300616) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 7896026202252887867526) (lf 1144021519413788718) (lf 1044943972181000248) (lf 7896026202252887867526)) (node (lf 499755) (lf 139652339056726) (lf 499755) (lf 499755)) (node (lf 16980353181) (lf 138001863180320) (lf 16980353181) (lf 16980353181)) (node (lf 3416479) (lf 738668406630514702) (lf 3416479) (lf 3416479))) (node (node (lf 1466531) (lf 1144030866671910996) (lf 1466531) (lf 1466531)) (node (lf 11806208975238779568160) (lf 9298059832039456702516) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 9003074085041038983332) (lf 1044931880975925296) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3350935) (lf 1153051256911921172) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1204359) (lf 3457357) (lf 7305658333195195957270) (lf 1204359)) (node (lf 10847144907794593103878) (lf 95667712540696) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1613893) (lf 1135007169977614390) (lf 1613893) (lf 1613893)) (node (lf 15503777959) (lf 129752774836280) (lf 15503777959) (lf 15503777959))) (node (node (lf 1138699) (lf 3473791) (lf 135247849521184) (lf 1138699)) (node (lf 8707709976289488486564) (lf 138548935098396) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 7449862215) (lf 1062934733338279944) (lf 7449862215) (lf 7449862215)) (node (lf 16443662515) (lf 1108019659154571380) (lf 16443662515) (lf 16443662515))) (node (node (lf 83418980840616371656237074) (lf 13423370312) (lf 1153018272770555942) (lf 83418980840616371656237074)) (node (lf 64325255864357) (lf 123156980039726) (lf 64325255864357) (lf 64325255864357)) (node (lf 1549291054145634376) (lf 1130493676355878932) (lf 1549291054145634376) (lf 1549291054145634376)) (node (lf 141304224719085) (lf 8707502790911056789516) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 2214797321) (lf 1135007172595253302) (lf 1107999870696734788) (lf 2214797321)) (node (lf 2056371) (lf 900814488574951468) (lf 2056371) (lf 2056371)) (node (lf 140752589668560) (lf 1130494776941264932) (lf 140752589668560) (lf 140752589668560)) (node (lf 3162391) (lf 1071934784022183950) (lf 3162391) (lf 3162391)))) (node (node (node (lf 2483200005) (lf 3473755) (lf 1153029266813255702) (lf 2483200005)) (node (lf 15637733513) (lf 8264916047727113371672) (lf 15637733513) (lf 15637733513)) (node (lf 127008023060679) (lf 9371900858127027437632) (lf 127008023060679) (lf 127008023060679)) (node (lf 16040943819) (lf 1130537660042870852) (lf 16040943819) (lf 16040943819))) (node (node (lf 81000834017453136196747268) (lf 89620398833688) (lf 127557308317728) (lf 81000834017453136196747268)) (node (lf 97318524477583) (lf 8264952078723155656732) (lf 97318524477583) (lf 97318524477583)) (node (lf 14295916691) (lf 1130493675819008012) (lf 14295916691) (lf 14295916691)) (node (lf 16443547861) (lf 666607513789169672) (lf 16443547861) (lf 16443547861))) (node (node (lf 117110136348821) (lf 17046683715) (lf 140749299974192) (lf 117110136348821)) (node (lf 1499191) (lf 117659958689846) (lf 1499191) (lf 1499191)) (node (lf 2056413) (lf 1098963531162615828) (lf 2056413) (lf 2056413)) (node (lf 141304358953151) (lf 1071933684510359564) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 18143888187405) (lf 1144019869408149568) (lf 1071984268622545000) (lf 18143888187405)) (node (lf 12953559221) (lf 7379562416274619760686) (lf 12953559221) (lf 12953559221)) (node (lf 1892547) (lf 1130538757407031332) (lf 1892547) (lf 1892547)) (node (lf 3326245) (lf 1153052356020912142) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1543577607) (lf 3260777) (lf 1071946878649925664) (lf 1543577607)) (node (lf 11745452171) (lf 7379517368183718068248) (lf 11745452171) (lf 11745452171)) (node (lf 7047028805) (lf 9372081019704308629600) (lf 7047028805) (lf 7047028805)) (node (lf 130307833233580) (lf 140750777180230) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 11678113926) (lf 878297595318222876) (lf 6494001601647080685604) (lf 11678113926)) (node (lf 3288719405) (lf 9371846795140289593372) (lf 3288719405) (lf 3288719405)) (node (lf 1098995421161226388) (lf 1130533258238197772) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 17114783927) (lf 1107960283042938888) (lf 17114783927) (lf 17114783927))) (node (node (lf 84023517546404981246148614) (lf 1135014320024813612) (lf 8781713125362212110384) (lf 84023517546404981246148614)) (node (lf 1107986125593821334) (lf 139651399532616) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 6510321693) (lf 1130537656955863062) (lf 6510321693) (lf 6510321693)) (node (lf 17249050817) (lf 936857583540027404) (lf 17249050817) (lf 17249050817))) (node (node (lf 4362346525) (lf 123158389325900) (lf 4362346525) (lf 4362346525)) (node (lf 8523341871) (lf 7896026217641687826484) (lf 8523341871) (lf 8523341871)) (node (lf 7852564517) (lf 1130538757541249062) (lf 7852564517) (lf 7852564517)) (node (lf 3391797) (lf 792714902036152340) (lf 3391797) (lf 3391797)))) (node (node (node (lf 11208417415) (lf 3309943) (lf 882802288551657504) (lf 11208417415)) (node (lf 90673421238059478307651596) (lf 1134990677303197720) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1044945627757707400) (lf 738675560167014408) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 139654017663150) (lf 1130538761970434152) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 1204243) (lf 1144021518205829148) (lf 936856485638996004) (lf 1204243)) (node (lf 7717969971) (lf 100067101294636) (lf 7717969971) (lf 7717969971)) (node (lf 1108007568553951430) (lf 1130494775464869902) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 17181884648) (lf 8560172030501967134728) (lf 17181884648) (lf 17181884648))) (node (node (lf 18143619768341) (lf 900818886352863267) (lf 129756331606072) (lf 18143619768341)) (node (lf 516139) (lf 7822203208151649861676) (lf 516139) (lf 516139)) (node (lf 794719) (lf 16846028832) (lf 794719) (lf 794719)) (node (lf 3383707) (lf 882783596853854222) (lf 3383707) (lf 3383707))) (node (node (lf 10773348923200854310916) (lf 1144037461594194016) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 141300197744817) (lf 1135006070465986612) (lf 141300197744817) (lf 141300197744817)) (node (lf 7047274567) (lf 1130533260654116912) (lf 7047274567) (lf 7047274567)) (node (lf 3473729) (lf 747680004065984534) (lf 3473729) (lf 3473729)))))) (node (node (node (node (node (lf 155655) (lf 3195205) (lf 1044917583901622294) (lf 155655)) (node (lf 15369347237) (lf 6346382606463792283672) (lf 15369347237) (lf 15369347237)) (node (lf 1153027620231151792) (lf 9371909858729212428340) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 7986798631) (lf 1130537658700693552) (lf 7986798631) (lf 7986798631))) (node (node (lf 4899020807) (lf 3375485) (lf 1071953475719790624) (lf 4899020807)) (node (lf 130303739125901) (lf 9371954879332323426328) (lf 130303739125901) (lf 130303739125901)) (node (lf 15772246155) (lf 1130500272620437512) (lf 15772246155) (lf 15772246155)) (node (lf 7449944113) (lf 1130537662727225452) (lf 7449944113) (lf 7449944113))) (node (node (lf 14161191059) (lf 11677491246) (lf 1153030367264423972) (lf 14161191059)) (node (lf 16308953267) (lf 117659287601196) (lf 16308953267) (lf 16308953267)) (node (lf 9076798001593970114710) (lf 882790748645785614) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1007731) (lf 1044949471886901256) (lf 1007731) (lf 1007731))) (node (node (lf 31338296188951) (lf 1008905283517022260) (lf 140753326932024) (lf 31338296188951)) (node (lf 1564861) (lf 7084360466799689891884) (lf 1564861) (lf 1564861)) (node (lf 15101321431) (lf 138004547862560) (lf 15101321431) (lf 15101321431)) (node (lf 3326217) (lf 1071934784021987342) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1597579) (lf 3457359) (lf 1153018271696814102) (lf 1597579)) (node (lf 12282290311) (lf 10201169944) (lf 12282290311) (lf 12282290311)) (node (lf 97926681115941660810297348) (lf 7822320312737077985344) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1908967) (lf 138005219033144) (lf 1908967) (lf 1908967))) (node (node (lf 13624254603) (lf 10939990040) (lf 1071964470836232224) (lf 13624254603)) (node (lf 1433647) (lf 8264916049926136627228) (lf 1433647) (lf 1433647)) (node (lf 1504262754990080014) (lf 1130537656016338952) (lf 1504262754990080014) (lf 1504262754990080014)) (node (lf 2007157) (lf 140754334695542) (lf 2007157) (lf 2007157))) (node (node (lf 117108257235091) (lf 14227767363) (lf 936857585284857894) (lf 117108257235091)) (node (lf 99517816152213) (lf 109963242962996) (lf 99517816152213) (lf 99517816152213)) (node (lf 778333) (lf 137998641856532) (lf 778333) (lf 778333)) (node (lf 9445872513900345000124) (lf 936831195260567564) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 84122707067016) (lf 105558217089088) (lf 1153052359644790852) (lf 84122707067016)) (node (lf 1548349) (lf 8265096202707324796972) (lf 1548349) (lf 1548349)) (node (lf 827427) (lf 1130511269615927332) (lf 827427) (lf 827427)) (node (lf 3375389) (lf 1153029266276384782) (lf 3375389) (lf 3375389)))) (node (node (node (lf 11074084997) (lf 3408225) (lf 140751448227862) (lf 11074084997)) (node (lf 96768164659336) (lf 783709903146827800) (lf 96768164659336) (lf 96768164659336)) (node (lf 963880284776317062) (lf 9372081002112122585152) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 68726792478765) (lf 138002669551686) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 94567463469188) (lf 1134996726496591896) (lf 17181573152) (lf 94567463469188)) (node (lf 131404458746023) (lf 7896026204447548293148) (lf 131404458746023) (lf 131404458746023)) (node (lf 64327135158341) (lf 85221546852364) (lf 64327135158341) (lf 64327135158341)) (node (lf 2023543) (lf 675614714654539784) (lf 2023543) (lf 2023543))) (node (node (lf 7822230218758660702340) (lf 819749701120606252) (lf 1153029268558086192) (lf 7822230218758660702340)) (node (lf 65424767508503) (lf 12885524544) (lf 65424767508503) (lf 65424767508503)) (node (lf 1826971) (lf 1130493676490096662) (lf 1826971) (lf 1826971)) (node (lf 9445881521099734106302) (lf 936839991353720844) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 85837127663780156267462668) (lf 963880284506996808) (lf 1108015264664830060) (lf 85837127663780156267462668)) (node (lf 12685058205) (lf 7896107279136445759534) (lf 12685058205) (lf 12685058205)) (node (lf 1990851) (lf 137999849816102) (lf 1990851) (lf 1990851)) (node (lf 3326247) (lf 792714901499150356) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4764852231) (lf 3408241) (lf 91263223513120) (lf 4764852231)) (node (lf 26941055131685) (lf 864774696439644184) (lf 26941055131685) (lf 26941055131685)) (node (lf 128106595147973) (lf 138004682096667) (lf 128106595147973) (lf 128106595147973)) (node (lf 1040495) (lf 129756331991148) (lf 1040495) (lf 1040495))) (node (node (lf 2214715401) (lf 900809546141335580) (lf 7305703376888051138596) (lf 2214715401)) (node (lf 4362477613) (lf 1144000075715411996) (lf 4362477613) (lf 4362477613)) (node (lf 7986667591) (lf 1130538755796418572) (lf 7986667591) (lf 7986667591)) (node (lf 140204310323383) (lf 7305658325498614562824) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 118207768879239) (lf 878307492130979886) (lf 1153055656837546032) (lf 118207768879239)) (node (lf 35737953558553) (lf 17046683724) (lf 35737953558553) (lf 35737953558553)) (node (lf 6241755165) (lf 137999849668640) (lf 6241755165) (lf 6241755165)) (node (lf 3187075) (lf 140751448145932) (lf 3187075) (lf 3187075))) (node (node (lf 53330676293657) (lf 963886881576763476) (lf 53330676293657) (lf 53330676293657)) (node (lf 17114325175) (lf 7822284277342989189172) (lf 17114325175) (lf 17114325175)) (node (lf 15638241445) (lf 138000520904752) (lf 15638241445) (lf 15638241445)) (node (lf 3277113) (lf 140747420925972) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162439) (lf 140747554947094) (lf 77978150488493595035746308)) (node (lf 99517413499013) (lf 7379400274593406222360) (lf 99517413499013) (lf 99517413499013)) (node (lf 581699) (lf 7896071254737473241142) (lf 581699) (lf 581699)) (node (lf 15638257863) (lf 140749300785200) (lf 15638257863) (lf 15638257863))) (node (node (lf 110511187370119) (lf 3473789) (lf 107756703383584) (lf 110511187370119)) (node (lf 103915728511117) (lf 100066027552796) (lf 103915728511117) (lf 103915728511117)) (node (lf 59928551661581) (lf 1130511267736879112) (lf 59928551661581) (lf 59928551661581)) (node (lf 202317522337840) (lf 140754334613612) (lf 202317522337840) (lf 202317522337840))) (node (node (lf 7748434236364146507923) (lf 12215148598) (lf 1098992669294493732) (lf 7748434236364146507923)) (node (lf 31339638579237) (lf 98967723868206) (lf 31339638579237) (lf 31339638579237)) (node (lf 6510272585) (lf 1062934733740933134) (lf 6510272585) (lf 6510272585)) (node (lf 2056427) (lf 5460875833932270125068) (lf 2056427) (lf 2056427))) (node (node (lf 3825410071) (lf 864791194952532022) (lf 8560181070686570725444) (lf 3825410071)) (node (lf 2056381) (lf 7896017206044386557996) (lf 2056381) (lf 2056381)) (node (lf 1585320401457348640) (lf 138005084799008) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3408145) (lf 936838891976294414) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1089541) (lf 3211609) (lf 1062931982679736342) (lf 1089541)) (node (lf 127005875364007) (lf 138548666662936) (lf 127005875364007) (lf 127005875364007)) (node (lf 954873085387358340) (lf 963875879145537600) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 15638241481) (lf 114362363895876) (lf 15638241481) (lf 15638241481))) (node (node (lf 1155085) (lf 783715955561054232) (lf 114362497417248) (lf 1155085)) (node (lf 61026184060943) (lf 8264925057125391384604) (lf 61026184060943) (lf 61026184060943)) (node (lf 15034097864) (lf 140754333794312) (lf 15034097864) (lf 15034097864)) (node (lf 112434676543674628493180980) (lf 8781280757807751200776) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 99516339658901) (lf 15033720928) (lf 9076861025044543668262) (lf 99516339658901)) (node (lf 134702322458773) (lf 123157382692916) (lf 134702322458773) (lf 134702322458773)) (node (lf 778315) (lf 114359612375060) (lf 778315) (lf 778315)) (node (lf 14093884496544902529118) (lf 792710503452639244) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1269787) (lf 954870336271843392) (lf 1098992671576195142) (lf 1269787)) (node (lf 8389140541) (lf 7822230230848925761582) (lf 8389140541) (lf 8389140541)) (node (lf 1892581) (lf 138002669273124) (lf 1892581) (lf 1892581)) (node (lf 3490077) (lf 1098992667818098702) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13221601413) (lf 3539297) (lf 1153056754604359702) (lf 13221601413)) (node (lf 127555161342088) (lf 7084360455804573614104) (lf 127555161342088) (lf 127555161342088)) (node (lf 1646665) (lf 1008922871206674508) (lf 1646665) (lf 1646665)) (node (lf 8389500973) (lf 1130533262130511942) (lf 8389500973) (lf 8389500973))) (node (node (lf 1171471) (lf 1144021517937393688) (lf 1099008059235991584) (lf 1171471)) (node (lf 8781505959783715651750) (lf 864776895462899740) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 7852433429) (lf 1130512367516958732) (lf 7852433429) (lf 7852433429)) (node (lf 13798700558169410289718) (lf 1153003977105915912) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 47830433718291) (lf 94568939356204) (lf 1044949474571255856) (lf 47830433718291)) (node (lf 65424633159703) (lf 138551351017536) (lf 65424633159703) (lf 65424633159703)) (node (lf 2056395) (lf 1130511268676403222) (lf 2056395) (lf 2056395)) (node (lf 17249067261) (lf 114358604988428) (lf 17249067261) (lf 17249067261))) (node (node (lf 990878240020267148) (lf 1144024269602144328) (lf 1153051262549065832) (lf 990878240020267148)) (node (lf 16980091037) (lf 1144009971320061998) (lf 16980091037) (lf 16980091037)) (node (lf 7315726437) (lf 138002669289510) (lf 7315726437) (lf 7315726437)) (node (lf 3457325) (lf 1062930883167911956) (lf 3457325) (lf 3457325)))) (node (node (node (lf 9597689991) (lf 3539315) (lf 1044926379994693664) (lf 9597689991)) (node (lf 26941055082509) (lf 9298023787849274884120) (lf 26941055082509) (lf 26941055082509)) (node (lf 128106595147913) (lf 1130481580922486792) (lf 128106595147913) (lf 128106595147913)) (node (lf 8523735143) (lf 134154378182683) (lf 8523735143) (lf 8523735143))) (node (node (lf 3288440841) (lf 954870333855924252) (lf 8781442902787499622436) (lf 3288440841)) (node (lf 11879702701) (lf 9371900838335818137628) (lf 11879702701) (lf 11879702701)) (node (lf 47834326425623) (lf 1130484879860072462) (lf 47834326425623) (lf 47834326425623)) (node (lf 16577896681) (lf 8781442887394336833544) (lf 16577896681) (lf 16577896681))) (node (node (lf 819738705199775878) (lf 1008913530592428078) (lf 1044942872669356088) (lf 819738705199775878)) (node (lf 1405158271937331224) (lf 139652204838996) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 15101304989) (lf 10402332704) (lf 15101304989) (lf 15101304989)) (node (lf 3293443) (lf 8781316789903305113614) (lf 3293443) (lf 3293443))) (node (node (lf 1351843) (lf 1135023667417153620) (lf 1351843) (lf 1351843)) (node (lf 35737953509409) (lf 9371810779537410097204) (lf 35737953509409) (lf 35737953509409)) (node (lf 16443547845) (lf 1130512369932877872) (lf 16443547845) (lf 16443547845)) (node (lf 3473723) (lf 1153029266679037972) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 1335429) (lf 3342663) (lf 1153011674626949142) (lf 1335429)) (node (lf 1368103) (lf 9297861658262689251352) (lf 1368103) (lf 1368103)) (node (lf 1630403) (lf 9371846809433940754486) (lf 1630403) (lf 1630403)) (node (lf 16040911015) (lf 13959913528) (lf 16040911015) (lf 16040911015))) (node (node (lf 13490004101) (lf 3383707) (lf 129749620293664) (lf 13490004101)) (node (lf 130303739076749) (lf 116558702215196) (lf 130303739076749) (lf 130303739076749)) (node (lf 12249124504285601153036) (lf 138002669043720) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 111830139851395719213236274) (lf 1130538762373087342) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 46732801155093) (lf 13087801408) (lf 792724797640802342) (lf 46732801155093)) (node (lf 33538930286629) (lf 11677564974) (lf 33538930286629) (lf 33538930286629)) (node (lf 6510256153) (lf 140754333843470) (lf 6510256153) (lf 6510256153)) (node (lf 14020088513050675216444) (lf 7305550241306580729868) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 1677893641) (lf 954863187500105782) (lf 1062963874422947908) (lf 1677893641)) (node (lf 2056383) (lf 8264961094718503436332) (lf 2056383) (lf 2056383)) (node (lf 123709958095056) (lf 17181138976) (lf 123709958095056) (lf 123709958095056)) (node (lf 3195157) (lf 8781442890692871716878) (lf 3195157) (lf 3195157)))) (node (node (node (lf 4630585349) (lf 3359067) (lf 140747555143702) (lf 4630585349)) (node (lf 15637733541) (lf 7084324427007554584600) (lf 15637733541) (lf 15637733541)) (node (lf 1630279) (lf 7896161332227578953792) (lf 1630279) (lf 1630279)) (node (lf 16040960235) (lf 1130533261996294212) (lf 16040960235) (lf 16040960235))) (node (node (lf 5167620109) (lf 864774695835664408) (lf 1098987168514752544) (lf 5167620109)) (node (lf 91277957943850287122169870) (lf 7379508363183486566428) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 7718232147) (lf 85221546655756) (lf 7718232147) (lf 7718232147)) (node (lf 16980549861) (lf 8781289765007005958152) (lf 16980549861) (lf 16980549861))) (node (node (lf 117110136316053) (lf 16912449603) (lf 1062946276330897456) (lf 117110136316053)) (node (lf 1098977826827436180) (lf 109963377180726) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1827037) (lf 1130533258775068692) (lf 1827037) (lf 1827037)) (node (lf 115457101795695841518534718) (lf 114358604791820) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1269907) (lf 1008913531800387648) (lf 9076861042636729712710) (lf 1269907)) (node (lf 4094009373) (lf 819750794793762862) (lf 4094009373) (lf 4094009373)) (node (lf 1876131) (lf 1071946881670430756) (lf 1876131) (lf 1876131)) (node (lf 3227941) (lf 9076861011850404134926) (lf 3227941) (lf 3227941)))) (node (node (node (lf 7231862348606289805445) (lf 3342691) (lf 891802890870751264) (lf 7231862348606289805445)) (node (lf 11745468587) (lf 8264952076524132401176) (lf 11745468587) (lf 11745468587)) (node (lf 7047028807) (lf 1144037459110920268) (lf 7047028807) (lf 7047028807)) (node (lf 139104127590573) (lf 1130537660177088582) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 9597698182) (lf 774708756574732316) (lf 140753461166112) (lf 9597698182)) (node (lf 8781505959233624260750) (lf 9371810766343270563868) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1098999269653364932) (lf 1130531059214909452) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16577880247) (lf 114358336356360) (lf 16577880247) (lf 16577880247))) (node (node (lf 10256632912558071889926) (lf 1008900885470511148) (lf 1107999869354557488) (lf 10256632912558071889926)) (node (lf 855784546461073558) (lf 117661166649416) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 6510321749) (lf 1062934734277804054) (lf 6510321749) (lf 6510321749)) (node (lf 17249067201) (lf 936856484028383244) (lf 17249067201) (lf 17249067201))) (node (node (lf 2214830105) (lf 117660831105100) (lf 9076897092324469669996) (lf 2214830105)) (node (lf 8523358271) (lf 9371954891426951331886) (lf 8523358271) (lf 8523358271)) (node (lf 7315693637) (lf 1071947981182058534) (lf 7315693637) (lf 7315693637)) (node (lf 3408175) (lf 140747420729364) (lf 3408175) (lf 3408175)))) (node (node (node (lf 10134610055) (lf 3162487) (lf 1107976775717404704) (lf 10134610055)) (node (lf 90671650296583557193433100) (lf 954846689524023320) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 128107132035209) (lf 1130485978969063432) (lf 128107132035209) (lf 128107132035209)) (node (lf 139654017663206) (lf 1130533264412213352) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 1225005489071439884) (lf 1134996726765027356) (lf 114360215601188) (lf 1225005489071439884)) (node (lf 105564995961004) (lf 9372080982320913285148) (lf 105564995961004) (lf 105564995961004)) (node (lf 135804116164759) (lf 738675560569667598) (lf 135804116164759) (lf 135804116164759)) (node (lf 140753999134952) (lf 140746615619592) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 963870386017198214) (lf 819754099167117364) (lf 1107994367903711288) (lf 963870386017198214)) (node (lf 499739) (lf 138553498501216) (lf 499739) (lf 499739)) (node (lf 1135030266232471708) (lf 108862053597216) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 3482023) (lf 747675606019473422) (lf 3482023) (lf 3482023))) (node (node (lf 1351717) (lf 1008923977362178134) (lf 1351717) (lf 1351717)) (node (lf 11806208975238779502624) (lf 9371846808334429126708) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 1892455) (lf 1130531061630828592) (lf 1892455) (lf 1892455)) (node (lf 3375425) (lf 1153052356423565332) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1335431) (lf 3490125) (lf 1153012774138593302) (lf 1335431)) (node (lf 10847144912192639614982) (lf 98966247473176) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 46734412161093) (lf 1144014369366573110) (lf 46734412161093) (lf 46734412161093)) (node (lf 9076870068535266164902) (lf 138004547862584) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1006739467) (lf 3506559) (lf 17180327968) (lf 1006739467)) (node (lf 8707655931444491223180) (lf 139648446742556) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 7449665551) (lf 1130533257969762312) (lf 7449665551) (lf 7449665551)) (node (lf 16577880275) (lf 1130538762775740532) (lf 16577880275) (lf 16577880275))) (node (node (lf 83418980840614172431630340) (lf 1335372) (lf 140748628885542) (lf 83418980840614172431630340)) (node (lf 64325255864341) (lf 138550143057966) (lf 64325255864341) (lf 64325255864341)) (node (lf 1549291054145634328) (lf 1130494775867523092) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 141304224653533) (lf 8781289767206029213708) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 3825475609) (lf 1144014371850010678) (lf 140751448604740) (lf 3825475609)) (node (lf 1400987) (lf 954857684640301100) (lf 1400987) (lf 1400987)) (node (lf 140752589652176) (lf 792723704772952100) (lf 140752589652176) (lf 140752589652176)) (node (lf 3277079) (lf 140747018272782) (lf 3277079) (lf 3277079)))) (node (node (node (lf 4630683653) (lf 3490139) (lf 936857584211116054) (lf 4630683653)) (node (lf 11879620745) (lf 9297933715856727310360) (lf 11879620745) (lf 11879620745)) (node (lf 118210990497927) (lf 8265105220901695832128) (lf 118210990497927) (lf 118210990497927)) (node (lf 16040943787) (lf 1130538759554515012) (lf 16040943787) (lf 16040943787))) (node (node (lf 95118293049483) (lf 954852741401444376) (lf 129756331606048) (lf 95118293049483)) (node (lf 131403519221927) (lf 9297969746852769595420) (lf 131403519221927) (lf 131403519221927)) (node (lf 16309215443) (lf 1130494775330652172) (lf 16309215443) (lf 16309215443)) (node (lf 16443547829) (lf 666607515399782408) (lf 16443547829) (lf 16443547829))) (node (node (lf 117110136283269) (lf 17047249022) (lf 7305793455477668479024) (lf 117110136283269)) (node (lf 31339772796967) (lf 123157516910646) (lf 31339772796967) (lf 31339772796967)) (node (lf 1810587) (lf 1130537656821645332) (lf 1810587) (lf 1810587)) (node (lf 141304358887647) (lf 1098955282677235724) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 85835946946058649289785356) (lf 1144019866924638272) (lf 1099005866386817128) (lf 85835946946058649289785356)) (node (lf 12953559213) (lf 7822284274044454305838) (lf 12953559213) (lf 12953559213)) (node (lf 1892515) (lf 140748494503963) (lf 1892515) (lf 1892515)) (node (lf 3162407) (lf 675621310113693716) (lf 3162407) (lf 3162407)))) (node (node (node (lf 2617319431) (lf 3309929) (lf 1098968476816801824) (lf 2617319431)) (node (lf 15772016811) (lf 7896026202248525037592) (lf 15772016811) (lf 15772016811)) (node (lf 4899512329) (lf 137997836312584) (lf 4899512329) (lf 4899512329)) (node (lf 138554371817644) (lf 140750776918086) (lf 138554371817644) (lf 138554371817644))) (node (node (lf 95667109314694) (lf 819744752848519196) (lf 936839992964333604) (lf 95667109314694)) (node (lf 3288719405) (lf 954848888547278876) (lf 3288719405) (lf 3288719405)) (node (lf 9003002017000365523092) (lf 1071941932861472780) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16577781975) (lf 140746615422984) (lf 16577781975) (lf 16577781975))) (node (node (lf 10256777044238889312262) (lf 1144008874291871788) (lf 9003074054247129382960) (lf 10256777044238889312262)) (node (lf 1107989974220062870) (lf 14227767372) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 6241820749) (lf 1130538756467507222) (lf 6241820749) (lf 6241820749)) (node (lf 141304224555201) (lf 1153030365653811212) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 6509830173) (lf 138551552344140) (lf 6509830173) (lf 6509830173)) (node (lf 12953575607) (lf 8264961099116549947444) (lf 12953575607) (lf 12953575607)) (node (lf 6778560549) (lf 140748628738075) (lf 6778560549) (lf 6778560549)) (node (lf 3424565) (lf 7305703368091958116372) (lf 3424565) (lf 3424565)))) (node (node (node (lf 13355901063) (lf 3342711) (lf 891809487940616224) (lf 13355901063)) (node (lf 90673421238059478307602444) (lf 1143997876692156440) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1044949476249747592) (lf 1130493675550572552) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 139654017630382) (lf 140754334580840) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 1543675923) (lf 11544059948) (lf 8560172045895129923620) (lf 1543675923)) (node (lf 12282405043) (lf 105564659515436) (lf 12282405043) (lf 12282405043)) (node (lf 999917328870719638) (lf 792718756098211854) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 17181868264) (lf 1153029265873731592) (lf 17181868264) (lf 17181868264))) (node (node (lf 13745439023113) (lf 900818892459933748) (lf 130855843250232) (lf 13745439023113)) (node (lf 516123) (lf 7895990184446622285868) (lf 516123) (lf 516123)) (node (lf 8523620447) (lf 127553751547936) (lf 8523620447) (lf 8523620447)) (node (lf 3178761) (lf 891790796242812942) (lf 3178761) (lf 3178761))) (node (node (lf 10773348927598900822020) (lf 1144037463741677664) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 141300197728433) (lf 1144013269854945332) (lf 141300197728433) (lf 141300197728433)) (node (lf 7047274535) (lf 1071953478740197424) (lf 7047274535) (lf 7047274535)) (node (lf 3506497) (lf 792716001010778134) (lf 3506497) (lf 3506497)))))))
set_option maxRecDepth 524288 in
private def p40033 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3bc076805d00be016c02c80091ee23ff47ff8085857a0372004c0ef01da017c02d8059001202148408f810eda0372042c00901de03b4042808700be016c02c84230eda3ddc839861520e24a4423290689eef016430e823b24e203741aa8f831f0e3e2c2fd92910cf6119431b8f7d252e3e123b6c76d1eee0b14839476d857e0af47c344239ef2419484382c901b9002694580ef01da0214043805f00b60024000842321023e0483682bd047642f411985f9212641642ea862310b621743b5876d0f6a1f9c0fe836f04ca0fb417b442381da017c02d8059084649b4837927b047603747c1506fa54a41ba93dc2bd04763e0a936c42301da021c02f805b00b249ec93680dd1eed49b602c861d01ba49b293dc42301de03b4042808700be016c94482bd0c3a0164936d29108ca3df493682331ee9108e20b80ef01da0214043805f00c20164832861d254a1134948908309c611942fc907d24da1e5c2119053098a132c7e39089020601441978147258205a493d479b87ce1d1a3b8c7710f354b7626284328ecf1f8c3f387670eda21dc42e92db8d9e168c3114797801600043cb52d9860e0e9296bc6c10df54b5617f8358a5a7014c0a352d1875e0fda967d2ad0fc94b360118170a597220c42c52c98eda20c429052c7820605d2961c3ab23d91d36385874ca553218c3f3528ba5160cf407780ed010e017c030805b00b200240008f7f20fe41ac15e81f1046216bc2dc85f70c2208cc85890570baa188c42d876b0f6a07f413282750cba42ca945c0ed00be016c02c92c31eee4a2c06e507180b24a94837841720e241cc30a844d09f64aa42fd9076a5174b0c02f80ed20da016c7bb80ef20ca021404382c520e64a26838928908ca12aa838c059254a41bc2fc8417255211342d785b90c3241dc945848f24da41c4828828d0cb94aa602c92a520de174c27192a8a5870cf407780ed00b6016493892c321020af47c052c380b20cf4938861d01de03b402f805b25864a24962c46525214b0e19e805924e203b4043805b25820afc15e823b04663e1c7c1926d1ee94b0630e841701de03b4042808700b601647bc82c9254a1134843908309c6174c2fc92a9a552188a95fc58d09594af620a81ef00aa00b295dc4c50a414ae623392a2a56f17ac21a52b5a566188a688cd131a22154a959d2ad10b54ac62f980550861202e421880a88471334003800108454abe41792ad910a1ed2955c4e30a414aa642e92a78eda12b4418858d0a454a9623592a38c1e4a42950c4cd14e54a7e08283a4a53b040c94dc051065e051a936c5f90ba60024000926d0c4602e43dec86103fa1dce3b987bc815b06e405647978ba6188c92a842688471484211882f110a02dc3cb811aa533148492e8426a52f123c92b529590c620c2055c0ab01ad4a4e20b8446a523105c224528f8c3a0b3a943c417250d482e102802c904f482c413528d8c6e19da945c5fb24ad4a267be907d057a41a2943c61d08914a160f88230a507040c0b751e78ade479a940c25705de0b4a93fc3cb03a149f609d8135825600b2093c127026a00b293dd07f24e241920e8c57303a149e630c9277882e1132931d2630b1d49d61df82f5080149ce20b861d089949c60f8861d046149be1df840490f31d543ab874f18851e2e43c878aa4db17e492b5261836a4982411c89710451e664318798a4d71c243945269910a201a933c7a9108d1dde3bb8826a4cb222c3e55263a3f2211a92dc1b524b549861e081d2a4bf202c42187ba8847002c00084230a4249764038885105d1eae3ef88810f55496e2ba9250a4b318c437e47478e161d1a92bc00b0002174c212862324ab201c442885aa4a706e406b5251879e074a927c6370cb549361798400912b2254346524b8fbe220444652498c2619da923c257059d49162dd85c10ced490e2d785b10ced49063bc8890a47f02bc321922ea47b1a3c44ac895112e219291dc88f0d1a21a63bb8868a43f0edc90f5239a3ee221a91bc7050b0a199c3975235877e1002919c39905ad48c60f981f5074948be12b82a0a3db1c1433391eca4271c0c909521587a64852916c77d07e948ae3fc87a991161ea2914c77d07e5489e10183c505351f7644587dca44b106420d8552a3f747ec348522385da0fda910c64f04f9487e2b4864f0e31487617f91f295b70ebc1d68adaa3e7095c1e283a4911306c42b481c28efb47e43fc47758e060ee4327868d10ca219c3be87751046222438c852723e5486e5498a25164e48661e3812f07f5485e0e981cf078e051a90ac2fb06a1484e2b48716a42304dc0d6520f8bde10ca906c7b30cff220c3df467d8cfa16e433f40db81b6006c06e480191420fcc3bdc77b10011f6e3bd87da90a31d9c42885aca40b481439a520b90d62272904c08d240f05940d55205913a1f6643587d8a4070adc43287d5912e1f52900c103005947fe25c84daa3fb1a3438c91fb90ce47e644588888f1b1e348fbc897112947d61c48358a3e714a425251f1877a10028f7c3c5053947b61eb85850e6a47ae1fb91e9912a225c3fb51e78796074a8f2c3d5075a06c416d83f7016a1ffc0e287798ef21eba8f1c1b1016a071407b87a911161e3a8f0c57d0b1d07460da813103a10fee0da81d087f30fec1b983f8a3bf06c42ae83ad03c2070a8eec0990359476e1b383d307f1) (ReplayFast.packedGroup 6 0x188c0f5827500721ef278cc0f125e21a247b142c7858e3c640788f94a04704d423a8091012e02648a9839125ce0f7c1f0859f265e031a7d5cfab01d644d48a49023033e13a45154fab9f2a3eac3448fa8a65f105401293050df64cbc2f98215086a4ce609e8334a65f4ccc1245251814603528a9c09908024b9a838c0a3018d134e8a891530d06453a148c88b11310a160958290826b4cbc14283bf05ea025c04c859f026a06d420a81cd03a6134c95b84350be60a9209ac097050a0efc04c932f0b3e4c1409a84750122494405f907101223dc406a5071877e0bd483886fb080209241ef933583e24cce30d8230a65f0a1423993298ec216727b8c3e11ee141c61f09070850b026414283cb05310a16239932f082a024404b8099267214dc2a285470b120a640e983fb260a02fc142923126664ca401685eb074a04a43958257266a2c945a38b4f16262d441da933d8e0619c4172906aa66b078c99a82e514390a1604b8091013211cc99793390a6e0a642a381d324a24c142c4854508ea0e441c98285053a17ac999933b83e20922142c2d905de0a4c3958333266a2c945a38b4f16260a145a8533583c628bc50e8a31144e1c0c1d79334a673165c99bc56f05314cd6334906aa65f026497342858e0619c41da906a826b11cc20a8091012e026414285c50b624cbc99982cb036a0f2c21a857303a60fec05f8134a667105498d85970532151c1e591e7017e0fec09a8434a637105498d532f850a18dc31f8091012e026417a83bf053a0a84200840907c24944997859ea63715ac21a5251817e4942142c47301320a1498d933185ea102298dc59d25cd167e394931a8b3b167c29b859ca65f1d6433e532391421fce1c288030fe50d461a8889b91361f8644087e0a60b10542f784350ae613541fd4285850a0bd4982531b945a075c54d5305877e10041f09304a4a317cc20a843526260a462b983fa850b0a1420a8091012e02641488299036a0f2c1fd81d3017e4944989829d05de4c8c994802d025610d42d7931b0cf21c2c1d253238b7e4c6c33c870b24614c4e20a85f3257a04ac21a525185320f2c0da81d3017e0fec20a83a1264a095c0958107086a16bc92852e7a5ce4c4c0f48a22a62728b4973c1e503c62d32928d2510e7e1a02928c4890aa50a461428475082a025c04c8291086a16bc2f7925125ce4c4c1655321853a0a9412c80c4a6271d5433b52e7812e105404c8291086a17cc2db85ef0b5e14fc29c847501220f2c14e82a507324c9412b81cb25ce043a52ac4cf14a94b9e124823106aa1bea928c2ef0cf21ce437d42918ae615ac1654285813217ac14282f505260a44390871f0cb11c8614c86ab836a074a142c5eb050a12ee38e8658850b025c2f58415050a10d2205c74106130f8433c42998532078c0ee8a048533288c0eb8a90850b113c04c8097012211cc23a8469053217ac20a8659050a184c23a86fa858f03ac0718f4a850b1c8438f870926420b1c0f78203050a172c25d932309b649440a08105074a1d0433c83e105971ca420542c7a6260a6c1cc839303e64c942e584bd25ce1a9214cc5eb082a0a5c14c8287086a196438887090e3a1c7c18487410d5619e416582c68d5713142df86ab01460314016812b07f50c268aa84c5061248c41d286ab26524cb605180c4a2ab06e40da80c4858f105421a84c50d561d0433c82c704913ebe25d86a4861348c41d285cb06120c0c35193290282136a355c5f70c261aac0758f8f1f523ec49968fae8d573e548ab90e922aa4524033869309ce1774207843b0d5621c4408532d8bba1a4c31186ab10b621c64428870a657028c06b5329817e0fec082802ca5cf1ce435092e70cf14c9e39c8676a64b07cc12c802ca64715341cd92450e721a92990c7510ced4c7e1a2821ea63b007c2e5531b85861d0433c5319881e01b421d46af8bba080435793178f7221ce4318872a62b0bfc1d25313871a0e7c14d531183e2185c2e5530f8cfe1dfa054c06f01514c363da930b910a1e02984c67f10b14c1e40788830efd4c163a0867ca607008c06b53019c4a0c6c69f52ff8e0647f297ec04908654bee2e5870d0d3e154a97cc05308654bde1ea83f2884b103421252f59106203a979c1eb03f91c563818714a5e303c47b052ef80e2026a976c24904a2088c04d52eb81da03cc7a552e9859a19ea389c7030e251a6e386869aa5cf095c1d2469b8d36154a972c31b0baa00f40ff52e38ba6117431152e186da4b7e3df88830fc502a612b80a901a94b4679b80e51f014b063618726a533040c0a140cd8906156424940c98192004c06652978e16162c3748748a5170f5496852898772194c38c527b875e156c2bd81e924db163c1fb9235909621343ff4ffd8b123ff2838c25705e20b4a24ac4950a521262837c7090ae21ae4395506b8aca19348fe4ffd8e161d647c3c3e30e951ca60f281df1409102e2058a1503ba29b2205c1d703c62b520a5c7090e4e1ca434c85e90b9505160a2801502951026205838708113e0e029842e8ed7008c00e80d68ed3003c3b587689eff029c063476d80fe1db27bec58f0e6a3dde8fb88449ee30bc491a47a591021e92005c00b00024a623b6c41709f61864226442387d21d32042c5e50859002602f806100b603b407780091efe41fc83580590109021e2ea81fc8013)) (q (ReplayFast.packedGroup 6 0x22c3bf88830f1e3e3c9da80a327714aae95590f6a75f017c9c6c23b21bd4c7e0f6931ea5574ebc31686310c4e08ec86f81ed00be4ef48818417271a112c9cb930b01161e043c38785110a1fd44218807106a1f1410f860722221bbc955910ea72f0d141a1939722214ef69d793b1277208ec86f860900be028c9da938322224ecc82c90130582066c04553bb900e1334442882f0a494ee67a280ed20b14c2e3078417006e4c2a9dbc5bd0b7e00b29dac1ed0f0a210c3e2938904394b3696680d6a767103c1a7935d271e4dee9bd8814a7633e3c0739058a75f43a49d6c0f320b14eae0b481aaa75319dc9d3c6d30b954e960309384a747138c22652fd8fea21fa429c88510a616b297cc84310f921de4418876a557183c955846721fa103401b92fca557105c22592f925554e8688786f322254be626292f8a73f07b402f931f8c0e4c7a9cec6370cb94e6e2068037084d4e6631b867aa72f13ec80952f98996133c87e92f91fb54e5612f83a4a61743f423384488da34c2c40346cd8da216a43665393806e4dc29c8d10d093e3e3a9c7c1ed0c12087a9c6c19b20b14e2e155821ca7130a9c06f5387a70644429c2c40f0c0a139c21d53838de2444a9c0c2c501b51e3e0f6878ea6ff217c311537da5c24d42147c5ff06864d44984937685070a3c14183a482af07b40c3834302ae4d1410f537b90861f129bcc293018d4dde2e78622a6eb184c37585c10d0136be97a88589b5b067482c42c180663f6c081803721fa10549b0802f1b5e36b407980e721d23e3c051802d03ea07cc9ba83a5058249429bac28f03921ed29b9c2ad04394dc620685db25fb132c2134505882e11a497e45038a061504282536f81024a1a9b6c4b90a014dae34c85ef0b954da62668426a6cf061c82c520f882a483a9b2c05d02ba000c0455363869e4d429b0c03500623d129afc40f087605649a18812a6bb1814279843aa6b745fc030935990be4d5e045935590861e121afc61900ea112a1aec35d07220d7a9a9c04320e14b960f592e4a6a307b49a4534f854e19f29a6c015002205ba9a5c01102e14c3e0f6821d261e022a9a4c5ff00d2087a222c41708894d1e0f680ff03020d0c10f815d268b1f0c9a1c8630f3d4d0603d844886771b6c36e8172827f082409f833786760e2419b533f8ad64cde2c38596a65f04c42b984da97db4bc45f683b9170d4bc61d783a907562e42963c53d0a6e0f9c3a441778342065c7e4417382ee00740b9479b8dba1e6a8fec859110621dc36551bfa37e3f240c78fbea37f06640c190008f9f040c0a046638ad6165a32fc6630b62197a3dec7030aca02e4944865304fa1c8644781d390d61f3a09ac1cf0206485a07ac091012e02642398475026a03d41c48387074e0e2c1c681d304721ef42ce83ff05320f3c1e382990ade165c2c3858905b20bdc8df82d72656035c0e780231e9e485c1ab842b0cc61c828dfc66523fa078c5a88b4f237e2d1a3e9c8030fa545fe2fe8622a2a7444c376910ea24f1bb488941d381ea02640e987bd8f7a4b9a7f2c5f304293eae1aa82488f7b0f042cf47758cce0bac3ba47b58146030a0e9c4730b3a1d8407a838d026a11a423a84730122025c04c8299240a0f3c1e381d30f7a08543da47bd853215bc3de82c7039e035c26a8023242d1ef614c856f0b2e161c99580c7004605c43de8faa8f6b0e340e982990ade165c2a083c7082a1ed40e484db08691ed612481d3053215bc2cb85870b120b1c0e780db0df63d3c164822504421bac2e0865d0e4345fc7f287b483a70a642b785eb0856074c1639303242d074e14c856f0b2e161c99580c7004605c47d540f5826a11a423a84730122026407a81d30b3a1d8499b859d0b2e1c8414c858726560fec7a78fab0eb61ef20e9c47301ea167409a84750122025c04c82d9047e08e49948299036a15bc0e983fb0b2e16242c382f70eb61ef498286fb22a6491436b86a10666449a902c8a703c6244a8a9d32b1e9e454c8bd85af24861bac06383e5014a0b5a8a9c7bd027a031c052915307ca0b5c33291fd22ff067c8bf51fd943e28c450d8a2f144e0ec48dfc70520d545fe0c4902ca0471c14811517b882a10d28a9c6eb0c26449e3da819f1fc9408e33391fc9fcb288c50f836314413d761f283569e9f040c0b847bd8bd6198a3dad17b22fe1a0c8be40f5826a11a423a84730122025c04c80830f7a08fc11c80f50f691e3e3df80d10439126640d888b104903d616c92e705e610747a380af0f1e289c5168a1b0ab2194407a84988f1f07945b18b090ca2125407ac81b11161e3c06880f49e8f28740f28b1c9e4f03443358fac947f0adc38292048f6b113c2cf81b50f6928f60cf81931fc91f2e05c8ae285230a443e547b5882a07340e985730aea4adc98284350b9a1ed48df8f61221245ec8dd81fd259e28f23daca3f0c46216444187bf101e1ed47a28f5d1e9e3d1c0f5840f00da087c21d833d0686138c9638f268f6b217443187e70f6a471451e917c947f17f42ff91268f6b216c42e888510c61ed43f381fd21ee28f488741fd83d600e413a81fc947b067c51e80b914f629f48118a76947b28f451d8a3f204707a435483708f7b11a423a8473012e026422790230f793c6608181468f7b10542cf81b503a615cc95b84350b9a17cc78c8f4b22a2453c8a490e90bfa) (q (ReplayFast.packedGroup 6 0x69480984e909c2115c2fe840f0876444c40a884310be43dc6d682c121d136b611c80fe8583138422b83ef27e20b0488786ed222120b629c84fc901f20b4270910308ae17f420790f7101e404c2748dad2771203e88184e108ae20b407f80f5008a17f403881030f7e220c42c92e327e24ddc87e910f2216105426a92b68f7f07b420787bf101e087c21d8f45867a3b8e2718174905b437c88180f521ee20b480984e10bfa103c22b84e908762054421885f22fe4be49af9110905b03fc8818103105a2054421885f1dc608e48744ee389c2115c2fe92e322fe4fc49bb868721fa1734887910b221a105426a863725a61ad4988482d81fe01cc27084570bfa103c21d938509c644441aa81748f3b162c21140f5a20603d43ce90de8fcf0fb41b8479da0b2138487b8457276a44447ed9127221e4fc418f84cf10ba218c3f3883106e207a429240f581ea440a3c2c6370b9503d67ed80f52222186c07f823927de43a2365c03f25c6495411840f589c2115c07f84e7270a203c441882d0a42131426784cd221e43f42f78415009210cc82c80f501fd168e2bf8f7c89f34c7c21ad3090c450b062fe834709e61d9c1b740ff9dc6138423180fe846310342e9936881ff4eb48748ee301fe016402f805b21be3e3c15e800924a23d1207fd0f726c2105c77181a109c24b7407f823109f644442fd935921fa10d442f88430f0a0b0221ac05309c2188c2e685d1221e135421a4231a1ee4d842708621046202041264231a5ba138487b93611dc6404c9ff911109f218649d690e90b464d7c2fc85ff221a437c15f82310dd219f22d1c4e11dc6404c0d0885910be220c42187bf0f0a4ee404593f721bd13e6270862102b307c412640ffa1ee4d8477181a109c24b7427193ad21d23f6c9fd87870f0a1fd4421883510c221fc3e293d50a46443c2c680ff09f613e403f91110bf64c7ca00862326ee437c19e85a3221607c430e82310d960bcc21191130e3a1d8a07fd2dd09c63b8c87b81a11fb64fec3bf88830f3a404c07f8158a6c33b8c0d084e125ba138c310910308fe103c2fe806108764d6440a880f21fa210c441885f0efe188c04585cd271a4d822d0c40f0b414d6601b935925c51b2e0f882bf0c6e08c433c833d0e5a1b2a34dc69b0aa6042c26152dd89c2188496e824ca7ff13ac9ff53f7a6c24eb48748ee320b2039c7c79391857a494296ed2dd24e70204939535f89c24fdc31152dd9dc643dc0d084e10c42440c23f806126be404c96e91112722437ca0282c18116416416080e700ee3e3a96ec06109c217f40d0938509ce205440789c71086220c42f877f105a188c971808b0a42173487e802f25b94e4688193ad272243a29afcee322060684274935ea7ff0d1c0c594010fea4ffaa00c5fb280150260f682b30439109e2068426a80f07b410f53b983da17fc9dc535f89c217f42078ee300c210ec40788830efe022c001935ea80b07b427085fd0f0e1e143fa884310c21f1410e82a726ee442c335910d2807184c9cc5391a7224cce03e81f106aa4cca9c8c2bd057e4e42a00c86110fe4b6a9ffc7870f464d929fec61d27dd4fee01993f9832e022a9d6d3ad1dc54fde2e89152a6e707b49b953f58d0e44329f9c5ff27154fc62e8917ea7df138434486872216444c88693278c6e4c9a9f6c6390aa54fae92a917e897718dc25d53e98da2022a9f3c0ff0306057242bc7c70b5a1fd442b53e58c1e4f8e2279290a7c301ec99553df882e01fc27d844aa68f01a49a353dda5be0dba9c1c60f2213105c9ef44e1a706442430784e1089e105c9ee93df80ea11229eed3dd00223b8c8849383082e1384227845f21fa179421852fd80be181c97e53dda706138422792a322114f6e42187e8a7b3065418f93c2a7074e0c88153a187de0dba9c1c4e12212116477190f7047a437c0368609270644442738345263e1f1c3fa887f27414e0e9c19108a7870d14970931ea763008c06f47eb912e1fac1c244e189c24f0c03a8ee300f64ec29ebc62d0b954f0e9e184e0a7ab065c2678520a71707b49c553d1878e0e929e1d103081e016487b93d100e201cc9e19012a7a343dc88180591dc64f4486f93cb202601dc9d853d3867a05ca9e5c4e927954f46771807927614f3e2f0939ca79b170433d53cb881e18246d693c986864e3a9e3c04501354f16318809aa787437c3048343271e1f1c3fa88170b4313a421d44e18b423b8c88484e12783105c307846f08914bf698f86930d9e4bf43e353878dc60d72270c5a11dc64e1c88444dd89ba14e42705387a70e440a9dac06d27694e1e87b823d21be4e1c304806d09ce0d149c28815108621f49d0c6cf0d264e829d7c3bf05354e5e3718502a617105421952ab833e41626d6d37b08751e3e2b981ce8b4f16c433d45a1a21236b487b90590f1e4c2c30784172556169c2d080f321d24ebc11d90df01161e1442187c5263e087c88893970dde112c88784670bb643f29dfc5a70b424ee61a1821e8f1f36b4881878f1e8a4d849dc478fa1ee440c03092ab277e404c82c80f305821e3a9dfc5cd0b4a168427492f90876444440786ef1106443c41685db0a4243f426293bd882a013c21a53b981de1e3e3c790e8a71b10540278430a5f316942d185a109e64d741a3881525f21b3a3c7d2ab0b421e3c9c653b5a70a4dec98f478f80c2) (ReplayFast.packedGroup 6 0x4ee29a2c7ed0f4d4d069dd8802a627185493b4833869e13ac419530f8ad6136252fc18f068e13ac52f53038ba6188a97ec33d043d4be697a92db90b245fa960d26910b64b8a95dc33d02e94ade2e88622a563176c213529782a210ea944c049250f1794218527190264a54291510589d213ac8825221886210bc2f784daa43f0ba48f6520f89aa483a90bc0752525485603a906a9b5336a46d58552a02b0d0c1a29014a42701c40b851f580ca4fca8f3c5ff043947969bd8f82a3c747d420151538bd610c2889c5fd0d9544463b08408a21f1d542ce51038ade073a87ec54109b543de40b82c1043943a63798408a1bf1874225506b8c1e112a0aec06d02b90a9603182a48d37489434d41578bfe055a82cc05f261d404e22d935a826b06d409a46af83d61aba7f2c70320d53f6e0da92169f5f0edc8f144f98bfe13e27c7c05f27853e1e03693ca8f7b0ee43de489780aa4c4a445c3b92441220e0ee91e49103115c9f8487b868a4bf2437c05f27b121b602f938a90d701a49df4863882a4daa42ac06d27652136207935c909701b49e4408783d6021a421c7032511210638492c0838706c40e1471b8e061c6a0fdc1eb03f508060f5820083f307ac0fc41ff83d607fa0e2c1b10389071e0d881c6837f06c40df41c183620702214c40d085120fe1b19214843307b410c443b881e10ea10ec1ed0439086e0f6821a8e631c1439847378e0a1cda399c7050e651cbe382872e907b1c0c90f47178e061c5a38cc7030e311cd638287349007117497c4101900604023d8c8030f611e4e40187928f2b21343ca4829909a212a40fc84d10511fd6426881e8f0f1fd43c3476f90861dba40ac8431029028643580a0903b21ac40e479190d61e4241cc88110711f7e44087de8f13222c3c4476591161d9240dc88b10351fb644b87ec9077218c43d400f9106003a34bc86f0d2d20e643686968b5b21542d64535908214d241bc83b0a691fbe41e85348fdb20dc29a4795907e14d23c4c8390a690e163f783848ecb1fb41c241018f2a0402050c7890141003e3b2800e8edf1dbc007478f836a1e3a7c1c06d271d221622c93a490fb105c9a0483583de3f92418c70d1f5d07f62ec81fc905f10547c148078e163e1a3e3c415256d021620a80848f4706d48f3410f836e043a352c70d0d49098e0f982628e8b1c2c3a247498e161d223a5c70b0e95122620c8488839b06d40e641cf836a073a0eac1b503a908560f78214885f105421746418e1e1902393c7090e4d1c9638487248e471c24391444b882e112a185c1f50615130e20d84c28e571c2439547a18776484a218c415086110b620a842c8ecf18649ef44e187ce4a5a224c08124e110ce20a92b082bb105422b938f043e1f1c2e687f5086620d4262852482ab0e641c9835881ff088406d40f5897213f206ec15d220603d403690df02aa03fc27080671f1e01c443e80dc86bf0c343e7415da0b2057407f815500e24a1c0aa815d01fe01c427090df0bfe1d9c86f84e106be055407f815d082e01c422485af009210c23b3c09b0092011487e8fdb0d971174365435fa1fa11741af444d8d721d8a0aec0ff02aa057486f90f70f46069408180450c3a1e84270846921fa174c227841700e21db4226911109c617ec311876710ba0db4431830d10624aec0a347a381fe057486f861d09c211a487e844f082e05540388fdb099a4be44038885105e4d620aec4e10bfe1e8407f846921fa174c227815506be1db4888815d008a040c80987a309c6002c2628147061a43dc3b3836ca02713846d6c5d3043d1e8e07f815500e23d3a0aec4e10bfe03fc23490fd089e057210fc5ff03da10d410f47a189c203fc23490fd089e0554038833d01321db488885fb0d964a0c7ed435f89c217fc0aa80ff034a05763658fda82ab404c87b936701fe0d7c039901302ba01ac881861d2522138487b80ff06be404c0ae80631f1e01ac881861d082e01cc227846921fa174c0aa9113089a138c00584c5099a132c7ed910f008a1e8c37691110bf61d9c1b6830d2606051a0aac4e120260574035910301fe11a487e85d321ee113c1a381552222002c265915282bb03fc1af807301ea057430e93e2854b0fbc0af836f27b61e8214fc29f07160a9243ec2bd05924fd4874486180ea49da3f8c535070a1fc441f483380d207b49f39345269108c622e82308f3f18649484447882e138c223435fa026437c03480f509c243dc0ae8343089e4d443e188630f3e063c0af841706be03fa0aed01301ea105c07f84e121ee063c0ae90df03da17fc1a193490f8e1fd441a886125c6188c87e85cd08d21414262852106bf138c275835f222105766d6815d01fe495407a415d82ba1e8e04c80fe82bb138487b9013031e03fc9af85fb09d60d1c3b3940106da1fd418687a327ce05747ed80fd008a051c2628521106220cc431884310ba21f496d535fa22203d49fe90e8a6b34e8c29052f9807e08c296ec1410046030a965c07525571854948525580ea4a1a90ec6370cb1449e26a917a8f7f17f43df92cb22fd44362f5938ca2170f9490e47af8f5e0e143f8c84d0fe103d607a9059a55643da7bec6170ced203e186814685831fd43e340f581ea138488185fd081e03fc22b880f034a43dc80984e90876205442187c505824ee486f42c181fe03d440790592206)))) (q (q (ReplayFast.packedGroup 6 0x469488a88971fe5474e0bf808a912f003c7858061112e4d549fc4897a81647342e987bb27b6461215ed1d327de474ca0591cd0bf2003c78580a321a250b415e8035006e00cc88a91a51fe64cb444b8077050e412a15ed0d1285a028c15e53c38ba6508a15ec00f1e1601848e9940b239a17e40ce82870116412c3bf807701b24dec89782bd278550b60078f0b00c2205c40a878710be50b40ce808aa85b502c8e6800f1e1600d401b8033222a46947f985f322f650ae26a888123ad50a6a029184a817003c785940b22c2509e07990d0a84b1794238938ca41f014c9075423884e10942af84b32843125c40e87eea7eb17949fa541f89c649da9b9c60326e5507604092b8a82b0c74a0a541b80fe4a8aa05c00f1e16502ca0cd4011ed5505e2ef8424a7ff183c9ff54158bba07fa9fed3fd011547668ec86f323ad504e17f835aa82307fc967d2cf06d9503e26693bea81b180c10e540ba30a50148e9823b225e180c0078f0b00be090488a9185281a08749ec82a70566412ca058fb6a81b003c78580350f8a4d54045844f21ee50348db50f7801e3c2c87b8455009e4692a06c00f1e16183c43e93f31f6d502e03b9250a80b003c0d08f0aa80303b486853ff88d621f29fec1a123094fde00784591e154fd62338430a7e7039c8684185830a43429f7c49f1f6d4f9e03780a326f54f7e01c826f25e54f6e01f831b03fd4f660348343280d4f5602084530ee607fa9e5d2a710b54f2617f83e506b54f0629b8500a7470f1491752f9826e47fa087c163021d3d161f091f08f7f4e2c98492e28ee74ab442d917e854b15042cb40638082177c9d6831b101a1dcc0ff400f801e458415291b70f7e4454031802f0092011402191a51fe63dac22884cd04de4efa031c063054a46dc3df92f9239a3d1487bc44f27a93d1603182a5236e1efc97c91cd222a3d142e685df234a11d42184f45a5f2473488a90f727963d148d2810300823fcc9d6880d0ee607fc18d9184a1ef4be48e69115001e458418693a302f606947f9918521a200f41f790f703fd4eb62668426a74701c49e4809a9e8b01c49d687c110224f2c8d28041278220343b981ff274608f4897806d0c123e0c7a2843aa79711d494353ad80e249a495693c1234a11d49d6809b03fe069401e8ff2a783010421384c5099a3fcc0d28146a75b01c423a809b274706948c2831b1fe54be688a80710bfa115c2ea92f9230a188c42d9269255a4b947f981a50206026c40793a323494be60079161005e01240228043234a3fcc7b584cd04de4be23dfc2a5236e018c12191cd0f7e08d489747bf808e115c038806d275a3fcc0d2810301361efc9d185d323494eb602385fd0d9646942f98431274711cc8e352f988ba4efa152c063275a01c40079161054a20248e6525586364b9487bd2cf06e10a9603892a280c7018c8db82a509c64eb490b42a580c646dc03a904b27823edc9d18f6b008643dc89793ad013605ec0079161230a43441a182a4a1ef018c8db93ad00c649548db4063a0964f047db806327463dac27493cb21ee44bc11e91cd046a17f422b91150876175497c50f789d2018c021800f22c20aac30490f7239a4f6440b82c127154f66274843b27ab114494391a4a1ef182422b90f708754f2e227904b09d23edc03193c9239a17f421d881510be471c23992e323494f2623b91c6a7871a1c8b053c1a7464e947b548098d0e20229dfc5df25e6497c21353a3801e458407890d0a593062486840fd877e10041c982a0801f003c07e52b3850e13a40abd2c91025003e00781571fe6091411f91cd230a44542ff92e525664e8a9ddc5ff27734b942ea92b4801f113c0078fb700ca055c7f98245239a115c2ff91b700ea08fc8c2911525ca1ecc33f821d0566202695591d282af01140078fb702ae412c03881a5020620248db80670136113c1228239047e473489791150baa1efa404c07110114a9e95681fe90134eb404d4157a1a220240ab91b709d2471c0c484570bfa0a1c953881282af471c0078fb700c601142368245047208fc8e6912f230a44549dc834302ae17543e08003043e4ab422e81ff234a0c7490791d6823701d49e0400fa776046c8d2844f012e003a08dc23f222a09148e685d50236461411c912f00de4eec227809908d246dc9d1806d043e21641a1937b2096008c3df53bb8956471a007c00f101309148e6411b8bfe03f611c912e801f003c9d28f6b00764efc0bd80fd27763fcc40184cd10121e6408d81bd21a14eee9df918504724eec89753bf80de026c1228239239a44bc00785ff00464e8c42c937b236e4eb623691c6801f471c9d28f6b047208fc88a80390baa44bc8c2806f277e11b404c91b700da4eb400787bf20954efe2ea85ff01364eec7f992b525c94eee0d2904b00d24ece1a18daca75b174c96d53a580de4caa9d1c23f222a1754311538f858a4942407c041084e07fc262880ea57719fc9bd8f8300464aea007c60900da07b4207867f25ea4dec7c1843b013a054c007537b8c1201b433f938904391686164861725090a1e03585a0814b0a1c31d80a4a6d70f7c201536985fe0cc2418c3071061097e12f85caa6cf13ac36742638b721962052c0a504c54d8636084d6a6bf182c9cc535d8a8213629adc4d7028d4d661f383a4a4e34e142739270a6a34914375534980d2) (q (ReplayFast.packedGroup 6 0xe4c14e520187c61d6420351d9827a0fea8ebc6bb0e4d473635c87268e6f4c8c39b51c787c2101a8dbc3e105a546963648732a30b1d8486851618b0e1662825d04b092544be1d8855f0176445608c81c6a1a315ac2cc47db8fb620aa825c81d0f59407630c91089fe71fd44484fb78912154a7b5c88f103a125a785c29b04b61962773c4db1d93135c762c05322a53a361ef91f09d13088416645a18ade4982270c56f0d55121603f9292869b0f7c202434986920d34036806b1d890d361a48ee700d23b221a4c05d00be018480e42bd80be1164304808b260e10ea136c5df27bd099e0d28f4e839711bc90a4153a82a0c74967414f8082505492f937081ff012c0a481b50396154a007c2bd1f6e03fc2d09441236e003c304912f0476509a007c14f001d02860f5840f0f021dfc956867f25ea4bcc7c1843b04da099c1a6834902a60e143b484850141003e7db800f1e16445482584e122c203bc7b580a303ee0af412387e980f2512a270c2bd1f6e1684a2091b701fe08ec270912f230a1dfc33f884a829f3fcc88a90d1057a3edc2d09441236e053c07f80cf0cca3a24746807709c21e043bf92ad0cfe4bcc0ff87e90762458411d938f225e46147b58f83043a0c3c134834128851fa615e8fb70b4251048db84e10efe19fc3f48077001e3c2c07794009fe747347f991150b42177c2ee91a5241e475a270d1c721a213848c251cda30a471c88a90d1029e03fc0078f0b032a476404551c7857a3edc2d0944127ee46da88ad115057a3edc2d09441236e03fc11b912f0c124614868814f001e3c2c22c81a128923e1c82c877f20960a9c33f92f51f0610ec19e90f789c64ec2868c2bd1f6e1684a2091b701fe003c785802f006a00dc0198031222a46947f98f6b230a07bc11b8415014643dc8978f872096202603b92008fd3053c7db82bd054e0b2489787838c1208722d0c63101fd13860a7800f1e165014045414f857a03fc7db800f1e1601848db944108d6471a07fcfb7057a003c785814f00be018489791b7059203fc224414f8b4246dc8e682bd0c2a3edc03d93e3001e3c2c0a78ff309c2458440482312349138696491150b4246dc8e682bd0c2a3edc03d93e3001e3c2c0a78ff3006651249aa885f288208cc89785ff0c46174ca0c91a4829f16848db82bd0c2a3edc03d93e3001e3c2c0a78f6b006213849aa93fc89c3473486891a50ba6003c78585a1236e053c7b58031057a18547db807b27c64b2488a885f0fd2188c2ff912f059208cc2249161230a0cf4a15940506da1e0c186929509c21bea868c5a121a246da0a7d1cd057a3edc03d938f22c2053c40491a4829f4b2488a805103de105c7db807b014600b4081904b057a473430a93e3001e3c2c01b85d3029e1e043c1935524d24a5442f93a12726475aa15c00f1e1651340778f6aa853041418553a1a592445419791cd057a18547db807b27c6188c2ff912f059211242709184a1a30af47db9419288116869649115239a003c78590d1006e00cc8d28ff30b4250ac9f745a1a39a17f40078f0b08b643440188f6b0b420a9c7db80a310be036403b943b209516867db800f1e1643440188f6b014600dc8d2841500663fcc01791cd08b617f4964911503de0af49d0843b1026205c9a182c10f0e479c89780790b4200b48c2833d0206412c0c59364a7433edc0078f0b21a200c47b580a32592445401b91a5082a00cc7f9802f03de50a40168103274150a67db8077274313a482545a180f21682868d2c9222a003c78591cd08b65124a14878325523edc15e90d1288a44bc03c85a104660cf49d09160a88b47340078f0b08b651243bf94450cfe212c8c254459f6e47342fe800f1e16116ca24877f25ea10ec271904b0cfe51148978f83067a479ca27c2a7276301dc9d88178a88b4b2488a8233284f458400794271e1550069288f6aa59347347db80cf057a19940078f0b1d123a340fb803528a246dc030845b280201e4897824b05b25114964808aa88b175401a87810efe4ab433f808703fe479c1d8825528894b267db80772592412aa00d44f28023daaa27c00f03ee3edca2782bca8a307dc7db82bd001e01eca008f6b289f028c9c7944b049551367db80a300f60af40078f0b2892017c897944b8592037aa24c00f27fa3c2a0a7c00f1e1601740a7544783420026004808aa803003ca008f0aa88b17fc02f91e7280e0bec1ec9443856e1f641c2544180f64aaa9f4c03703421b469f49370846300cc9fd86d104614ac626892b0a87f00dc809543d8eee1fbaa1dc815050d50e62ff8622a69f4d3c10e54378bfe4b8aa1ac4e3088950ce3f587c904f94f362dd93cca86300cc22f93aca85f118498141f9863607e29f9c5f327e550b698681fe901f177c407469d8d3a0c2a8ecc781255a50548ec53a1a7424612a11c04f085d2026404941988ca471aa05c5d527bd4fbe2f9805522f53ede9f78fb6a7f300dc04544e1857a003c78592770cf619f427185c10b6213840d08521098a1d3c36242bd801e3c2c15e9418a7e7015498553e18efe061697a8286829f061404540b1881e07ac02e803110b6216442f92ad25ea4d54043843b0116053c0588768857b502c8e6800f1e16118c15e537fa6aa4dfa15ec2bd236e4fbc9f08fb6a7df003c9f98f0a912f11949c642bd857a00bc027804d0096) (ReplayFast.packedGroup 6 0x3904a98853f04e22544720838d0c9a54cc6744e4184e210541c6853f091e1a24718864d1c8254ce4ae86f30e55369620a953304e625442478da5046e54d63448e30aa6732ec11b95318d123352a97c1b70372250c4a0802caa5b09c465d552b837203a406b8cb0908315c41e4884082af139c0ab9384aa1307a4a84552981760712a93c221049d549620d841709fd548e2f585e909ad1f863f087faaa4307cc0f882ccaa3f15749d0551da4b6012ca6c551b8afe1c140d8855d0f11546625c84d8aa2f0cbca7c55158ab2527251fc25501a228faa89c57b0afe310251fc2dd07ba19c451f55118afa543e2ae81df2a1a1e4e933858e8a931e4c427427f8a92150c280427b84fe0dd413d550d876e02d40e2550b8afe2d42a84c1df1521541e0ef88e0aa0b15cc3ad86b92a01540e113835ca9031c0ca405501879e1c9aa50c575294153662ba94d8a9ff04bc19b54f187560b6ca7854fd8bd2196ca7dc5c10d8953e62f88214a9bb15d4a6e54f78446091aa7ac3e905ab1b6c2c5874885a30b541c982d0a9e704c43c754bd878e52f2a78c25504f953be25987eca9db08841ae5481a9021c62a5fc6e9297d53ae09884d882ab08840aa82cea9d3193c1749492a9cf059c0d554e585d2538e3289492a9c30fa43a554df8ade4862a6ec12f29b1536e3ad926aa9b30f3c1fd54d78ce20adaa6ad1e90e65534e0578496a9a30f8c3ac94c0a96715b4a5954cf84aa0b743de54cd8eba1012926c3e12499532e3ac83c328d553261f083c1298f1d8420254c5878649aaa61c2d9222153061de8404a97f05a41ad54bd825e0732a5cc6eb0df91f6e15b87db09495176088945ca96b0edc89786a90f62224ca5254b38ebe49aaa53c5650e31528e12a9432a91f0b7ca2853fd8fd61f2413c4b378dba1d22593c56b22c11a2e3458b0129462d14a5a8b27296610041f083e3291d2c9ea5c8b5d29462d143458b01164e2d6c1e08a93107a221c3ea91f7070e0e24a5e8b3727fa0d643639236a7fb085c1108b1527fa095416f94a6a97b52e45ae94a3168a1a2c5808b2716b60f04549883d110e47dca5dc3db28d952e6a518b45296a1d5c20454b787821012a5ac2d929462d141798b15296a523ea478b5ca96b528c5a283e30d162c045938b5b0c9e0ee4a5a840507822a4c41e80b5111e074ca5454b5a9461d5c5a2548f8d162c0458a8b2716b6193c1dc866927fa514429392fea4371f5415b4b278d162c04a4783b715260ec4593857529462d14a5a921b16b152d61e1875f23ad486e3458b01291e0edc54983b10aea079490d54b385b20b7c20083e1162952c62f885ed0e5552be1e194ad87c20bcc203548fa9462d145a9948f16b2526e3af944ca91f526c2ba948ea94f19a415a549b8d162c04a518b4507861d742ac94ad16ba1c141a68b3707b610141f08b1504aa529c93587270c861aeca4d8b270f921f4417d87eb0feb1fd42998496a95b528c5a294ab87860f8c3a98404a953095416f827ca94f02bc05d925b1525526e204840505b20f84a4d827ca9471a2c58081dd03d22a4ca518b58a94b194c2b2871aa94715bc4218b5d05ce524c2b786430c9e2d6c3ad94a1879e49aa421c5890eaa16623eec56510851f361e781d087070eac1c187f907e60df41bd827d06461f7c3e64383a4ca1f741c1549f8be21beaa4ec483092d526e12a8b14a93316242cc438384fa0e0c19154978eb6475aa4ac5e92739524e1eb94918cce509e2c28894944b1c64a0288868d1728943459426a80b47dca364b55845a3d7256dc3d70e651a2e512868b03d22d62345cb5516ba28942c487550b3215bc2b68b5315b62d6ca029491111e21a4a498fe50d160fbc310918723121bfc31b85e90cb1524e332866b0e960fa458a4b5582f62894a498a9324fe2d4c5aa855f05da07a45ac856f243651341d4875b16b65014811549383ba2892a48c5550ada2d4c5ad864d0e3151b62c2946c944b2894549949103be2d62a48cb45222252445ae8b4505e22c54334876101b619f40688fbca9232d141df83e329222d643ac8404a9232894a47c1df152528965128b44a67b0ed43548716944b4cf451281e516b21d84a26543b912a1a34297943b10cd4cf699e8b5b0eba4cf45ad948b877e519c204533d9ee22c545a98919123a522c59383bf05ea0ed420083e3267a2d72a46c6691fc9522e1df812f035a07340d48043017e01c4016948984060c0419854878eba1022a42c43709f9520e1018330a9031e544485229a4521c5aa3fc3f328fb1df438c547b8cce2252a3cc71928ef3fcc248489b91361ccaa3ac13709b551c62b79470a8e716243a88598a8e31e8c1fd804b017e048c016524b876a492c38b546f8ade0feaa36c6670e6951ae1f18404a8d302340d54713a3f61c4aa33d25b0aea0a4c9355465825e0cd2a31c71d053951861018332a38f0efc17891c6a8bf12e427f545d8d4e0cd2a2dc56d22c1516624184a4a8af044419b5455826e0cd2a29c079005951463348894a89b12ac2ce544987c61d5c203544580fe4a0a44ac8950e6950ee40d8496a6a3184c9a8542b87be1002a13c1e3144950665498b4503b22892a02c64d16a5500639082788e6f1c1436482fb0e6d4ff61ee8b14a7ef190c15053e38ce21cd29d0c1130385492e9258322a60f1cd441384a4a59312e426b52158802))) (q (ReplayFast.packedGroup 6 0x337e3438ca0998f1d2433b44bb80ae06dc0dc84bb19be31a464692bd18fa502c34392ad1942216c0dc81b7257a31f42ea917f1922331c64a4cdfa5d2015a663c465255512ee02b84bb11b11a66030843a89771a643c0935524d2217c25d92e28d33337c34c8037198e00240ce8d6e9bc306dc0da80510285337e64486998ba606dc0da86990c461b2c42d885f24d24ab49aa8cdf18d231c401d826d084e4dc463e84c5194a01443c2c32f02911a662fb85f90bf637843c0878519be1a626f0d2690975337e01b81a1001254aa3c2cca119be00dca2344bb8bfe17f42fd85f90bee1e1425d8ca10d3332a49938cac89774e4c25d8e911d3a4c9c75044bb8bd21a6474a84bb1d491a662f486990dda3a646f088dd8c6e4c423c2c4171922396472e93930dda395202bc8d91982015c6fa8de511ba32140188463034200243c0935524d24ab442f8785082a105c6f48ded16fb17f4971478596fa37a42e99371286e4b8c65d8e051b8617dc2fc8e090bd21a640f887851bfd2df60db81b9257a2df46cf802d0baa07c431185ff1b85237602b88dd267707bc99d48dd91ba3794a9d8d6a91bb015c6fa88d911ba1174a969534aa77067c0db81b9013222ac04b802caa73105420b847caa6f22b405a88a2aa6b113c22e91531bd154b60248de8a89716e432e4e418ba617546f480551b3d32ee2fd862296fb01540298d9f25ca348a02bccc1037206dc02b8e41005a170c46c85e1073e0e3465d8b7ca76f01849c44cbb882e37b420a8de90076114411b82431b863794642806d19764e260d0808a9c8323640f7838d073e0a6c2e285e10cb9383e18e834512ed34f60bc833d1f0533a60db81b9276d32ee22f87810efe49a497a9393110a38143778e08955716e4330405791b217841cf838d00ae18dc5558c85008e2df614d865c9557015c30588d90bc2005c00c86370b9632ec6f4802f1982117c6f892a51bda2df4030845f0f021dfc93492f527264e1470286991c11015e65d8de91556321422f802f11b233041cf838d00ae014414d8b7d0f0249a49c98e050cbe1c747074b7d801206746b5405799762aac6428cc1073e0e5402b8237059e33a2555ccbb1bd233041cf838d0a7e153402380450536348c26c84cd047a37fc1cf81b5072a370c167953119fe0acc5be80b5155533a60dc80e1271132ee46c839f071a015414d8ce9197534ae27382bc99d311c46f84cbb80a614fc2a680851207197c35c84da91bb1a2c6b548d991b223746fd8cc1120637a40248c8519d2113c22c8463197533a60248c8500a6348c0cb80551b3e00bc671cd3d03f9240e46e8cc11bf6236401785d7120609d46cf804700a23214691845f032e50c44068787001132ee65d8df4920723746608dfb071a0e7c150890299774a8c6f648dd91ba336c0728cb3a4a6343a5cfc68b1b092e7602d8230928706e4304886d1c81237646c838d073e0a8429f854d11ba4ba44a18cb30092011426c8b9d173e38bc23b9534973f09cc2478b9f099a03949298cec973b153429f8049008a13644a182731976123c5cf84cd173a4aac6954cbb809212ac7174cb3a5d223641c6839f0542250c0dc80e501ae31b25cec4511739250e6348049008e0114a96868919aa250c3798ce8928732cc65d8cc9071a14fc1cd854d19c60ce426f8942a5d303bca954da5891e11842124d3d8f764d540044c659a16512c6e5496b8d52046469e494f8372512a4a1c4d106422e3246ec39f072a237492982d291bb23641c6839f05422374342952d1286012465085510a8e14fc2a681b901d2037c688494399be38e4481c48f1605237646c838d073e0a840db81b503724af402886851c72337c69c848f04e62a8c0de8d8891b306dc0dc894311b207bc6d2802d18ca2374139953891bb0e7c0da839519b63a0448182cf1ba60ab44b580bb11b9240e11b86871ce923664a1838d073e0a840db839503724ba4a96894f12060b3c0f8802d11b254dca9cc68519bd54de247953691b354b40da88d9016e336a481d52d2a5e06e406f81b7037254cc0f88902aa6f10543428e38aa5b54dca968cdaaa6f09bc1398db2aa6754cc15782ab1bad54ce2a885470a7e153467d82ad1a2154c60dc80dea5d30e341cf82a11bf64ba4660538981be33fa4a1c38d073e0a844a18dfb19823694974cd9f04ea06dc0dc894f091e37c46f48415005a07c42db9389086136966608dfb071a0e7c15081b7036a06e40f792bd005a37a42478951016a23aa4a1c943071a0e7c1508da5036e06e4632827104e632ec0f7802d24a6170c2de839f072a4ba2632c38d073e0a84632494f836e06e44a789510059240e481802c98cb06dc0dc890311fe00b24a1c1b70372336c4a1802d03de36cc1378cdb071a0e7c1508c64a71311c4239824a98cb06d446b80b7129d250e1c6839f054236946e98cdb0cca06e420a84171c6a393401d860900da250c6d9826f0bbe4bcc63287b29287250c73a82432a61319633f938b1c81250e6e984171c9a01b430484151c6a00ec632839f035e06d41ca84530ba64e244058815084e109421d855f091612cc2c08789104a129406782ab059a237405d8942a71301b430481b90f8a47d4720c21d2712343a6d2c1b7037207c40168da519b639046d982352a6303bc64e4e41836a09bc4a880b711b136966d2827112a2) (q (ReplayFast.packedGroup 6 0x399c473846b1cea020c0588e350bbe010422781b50f024d5493492ad10be109c0ff8cbb098a0c3474581450eda06aa4f3ce6711ce11ac73a80b11c6a113c118894380b2016c65947858f0a011c64e804d1caa336a3c2c0b11c6a239c2278e670f0a39d423b846b193a393401b80611c3a090411b81a1011637ec6e9877f19aa19fc4a1478583de02c471a88e71cce06dc2a3853f0a9a06e43c28c9d08da39345cf8e8509ae132c6748de1011e06940168d572a4a279a674ce6711ce1e1464e80b11c6a11b472685fd19d12e7e4738e670f0a32742368e4d0bfa02c471a8b9f19d31b2c69a4b9f836e06d4197809902811e160588e350ba607bc473844f036e06d40dc8037173e393420b802d00b201fc1188d571a6a0634045878124d2109c9c984c50f0a3a125cfc0b101061884473843708f902c60588e5d19b502c673388e708e632745cf8d35032e02c46d981b9036e4af401884651c9a01842388e750bfa113c045877f0cfe4bd434c828709c6355c03e8dd31f060cf40d68172973f02c46d980551cce239c2398c9d00621194726806108e239d422781b7036a2e7c045935510be220474284d50f092e7e73388e708e632741afc1a11c3902c673388e708e632740188b9f1a6a014c73388e708e632740188b9f1a6a11c473a85d508ca39342fe844f036a33a4742888110b602c480992ad1aae05ec1af81fe99d32e7c69a8e6711ce11cc64e84711cea17542328e4d036e06d426a814302f6404a5cfce6711ce11cc64e84711cea17542328e4d129b065c80948e791ce2e7c4a68d0f00f601bc674494d929a38d472e8cdb01c63612674ce4d08b2327266ac8d91aae01dc0748d0e929b2e7c4a6845f19392536473807508a23932473ce491cea239c71a845d173d239e66a8cdb1c9239d41cf81b7071a06d40dc8415257a0a8c674802d24a639649558e4d08ae239c05a894c9cb3343c0f88dd3073e06d41ca8e8105ae0acc46d80b5128133a60248c9d19aa336c92980e11a1d33567248e751cba38d466a8043193a11845cf4cd59c9239d472c8e4d25563a042fc84171cba38d42e981b7036a06e467480c319ea00b443e82651ba607bc6878db300ca0acc0208cd49d3348349794e599c9239d472c8b9e9cbb013c8aa4e5988b6327402191549c93399c9528e4d1b0a1a2c22c8e49193939560768d849c930e7c1c681b50372090c1228057053a010c0614e099d0a1bbc7454cf5836e06e40f880810059335675292f2999b15a41dd8718999307644534cc183a61ff2658d327029532b630a939898d31b6c27e496b88b23e1a46cc18d09d20af206fc0df00ae236466080ed01c632140378cfe91b303cc07880eb18d201bc65840df80ae35ac65b80e501de33d40378c7880af037c46c809900ae0e340da839508020a644b58cb691b3015c46c80f100ae23644b5c0e512d509b602085df195a09b24b5d25319e9236665b80570d162364a9880eb1961236646c80df12d633441cf8395199a0b4c1678e991991333646c80df12d633441cf839524a64aac1668cc9847a332466a8453199936de704845d1b6d382671584571c6136de2288e4899f736dc24f8cf699a317ac02484730861279e27489e6880f1d742034cada4be1092644c6e306b52ebe234944093031d3c3934601873e0e54300496b99a2015c0788d7a92cf494c1664633a4a6344225dc6b10e4d07ae35886a481bf07ac06f8c9483d7015c72c80df8976015c72e896b073e0e341ca81eb0536037c6508633192208dc167849f2a6231b2481c49f19f5037e06f8e0900ad1abe91a91e08c6707bc0db81b913011806167953081bf0e341cf81eb053625ac0dc839f072a037c11b82ce83d7236402b86011caa07aa300c5e10a7e15342388ec5120610b226fc49f254a32420f5c05712d62364634865f191a32841cf839503d608dc167823719020ab4656871d191207bc646838d0a7e153465287270c0201441048c7109be134418f8bae8c0306dc0dc802d2a5e0ba43ae896683d732842f08c7d1d42197431985df04de07ac388803b081a0e341cd826d0f663224656871d251e32941998851063a18043578c91083e11ac5c4528f8e3a329434986f119513a96906821c9d43177c9ef85df00761eec40580e5084a31b49ff8451192125ae46c863712d63a842f0865b0c160e342a383950a7e19dc3a787270dde1d22750c4bb00ae397666a80ef1931331e028951692d712ec02b8ea112d603bc66a4981882e482a4b5c60b11b218dc1c6839f053639742a383951302331c2a6860b037206dc1c6839f05364af446c85ed03de18dc29f839b0de6135c35285cb0cee0064379839f0e9e489c4b549818c16236431b838d073e0a6c2f68e5d037206dc95e81ef0a7e0e6c2a686f10dde135c3938ea5005a25ac19a8de10cee06ac36d86dd02f125ae0db81b5029218c44e189cb130225ac4744ea58c1607bc00c93a89d4312ec1c6839f0536397464c86311add39760dc81b7257a113c9558e05192211446464e0588be116471544bb91b20e7c0db838d037212ec7028e9d257a0a6c72e4e9d889e4aac2318c9108a63232702c4bb08c6381274cc39f072a06e406f928f10f93a5624f8d069d234d5442f93029cbb17ac9ce4e5981de334272ac0f301de32da704c0e901de32c2702cca10d0e015a6b7c68b18f1) (ReplayFast.packedGroup 6 0x1bb437985df101e422c841885b197533d62b1950c98f3159c63c4cf1827a1b0426d4ced879651c266fc301190932a636e835a869747dc39a87310a620d2c3f54ca59eee1cca650c3e51d1132761eb866905c6225229ac4830abe14d264cc6c128e9325635d8724990b0b3c16980a328a532062b481c498fb01e499a4c79816e071263ac6d9274d31c63388bc698db013414b821493cf17a446e47ef806e174c80985fd0ba645fc01b885b10b249a497a84270a1a1a621bbc37906ee1fba34ec0350baa404a082c1050d39259e02f91e6901f49a4956880e8c67014c89344df88ea4e0a24ec0410bbe109a1cac071020606940ba435f8c2a19da118c32103fd05fe15982d7162103fe008929081bf0d0c10f405782fe015c64a849d02fe015c06f80b1073e06d41ca835f04620b3416980ff1932137c648841719ea259c017804b009a323474e8c7118fa03242668265277d137e0bf805701fe326424e8395046254841af80df086e115c26f804f08fa35ba26fc1b7037200b4a9c8d6e81ff02c424e839f072a08c41698637059a0d7c0bf805701be0e8c2a881b70a8e15342f08237284a4a949e7865918fa32346488265008211449df84c5099613346528c710d7603fa118c35f093a05fc02b80b1046218cc308939918da137c650463382fe015c6428c9919be08c464e80b084630d7c0bf8057093a31b464280b119020aac032823119221e0c3e288150c66326422b849f270a3284a018ca88c6705fc02b80b106be127463682311922127c9af8ca08463105c0db81b9046200b40f7824686bf05fc02b80df01621274642839f036a0e540dc8021002201640658265052e31f41af844f221a3234228845d18c6324464c87b319ea19fc64082cd26e6279c650435f80ae05fc06f80b1002231e40dc81b501960a5c010868b06be324467a846b04950d7e24e839f072a34d4058817f00ae321424e8c6d0c66016463a807d1902127c3c18ca10f8a18dc40a835f270a32a263ac4370a8e153463a84ff09d22c6a319c2a7055e0aac6508c9d1901127606f849d0c6533a66b984511aed015e06f805722a932c60bc81a880af0044021805698cb4ad4631c0410bbe4bca4f3c60f2731240e03c932a8c03008498e417f82fe455406f41af88e2454a0bfc01100ae013c0bf8de908be004402b804b02fe348c0268d9f009e37a40318de482ff004402b804d009e00bc0d7817f0c02240c631806113ce32c46748c6519f533a674a8e389963004402b804b1a72127c6764c65973a06549ab87ba98c703a46854903802218ce99580568c03004402b804f1c0905fe0bf86010c22006405885e10c6e318c98846018c6606bc00b8019016205fc2f08c650022372c6eb8601120518ce0d7801100ae013c0bf80b1042e017c7028cb10c0254cc319877f0cfe4dcc10e86091ca118ce0088057009600bc04581970c6532c600b80190bc2319631b860b0b96318e32c8637002e00641c6853f0cee32c46c241af82fe004495281ae929f065c95041af835e004402b804d0096013c4a74b9d8bbe4f6a4a7ce2f1a5e03740318e168463004402b804d048d06be00893e502ff05fc231817f01be02c4227910d19d105fe0bf8df501e635fa0bfc08302fe105c0d7802f19ea093a0d7c17f01be06bc24e8b9d0462127420b8cf5129e013c6314b9d81be05fc0d7849d01622e744b38e6b0d0e37c25cecde9173a318e6f480e91a0d259e2f58896835f037c0d7849d802245520d7c49d02fe06bc118c0b1073e0e544b38cac835f127406f81af1b86017c8aa804b0462348a0d7c0e9035d2e7606781af8d0e06ba24ec17f01be1274040925319fe039c6b5449d973a0204074849c973b105c67a804d009602044a78633036a03241328b9d281e33da319cd2301d233b224ed253035e1a1c67f41af8aa2151c29f854d0c6505fe06f849d035e05fc017915482ff06d40dc80c518c60134025801104ca05fc956808701e6358a0bfcc65036e1e04408808b01d203cc0bd8d770bfa10ec271925302e233b40bf8cf098cb06e4030805f00b63192631c1b5019106be6f68061016206d40dc8dd322aa17f463180af035e06d4027804d1c8237a46cf80c904ca021c3d987bb25ea202c21d8425090616049e1449d81be36cc6f68dff00c2455401785fd18c602bc0d781b5009e01346f48d9f0192099404387b30f764bd4405843b093a126c9e14db38aa2151c29f854d01d21a1c6888db322a9374e01780351b3e0a5c0654db38022494a6c2c547072a0e6c2a686a50e3a1d226abc5d3084921b6304886c9a6b088c1664d0f88ca454a681c465086533a622f8e3099b7498c38c4cd5852603224f3c9e71c4132ce30b82bf2731327630b9398973f05a40d449e7893e340a4a1c1b5122e239e0ee88d48f0b06dc0dc85c30b8a00b21afc6130cf502c64738e6706be32742368e4d08ee39d40588e350f0a36cc2ef844f27d6239c733835f193a11b472684771cea02c471a87851b66177c020844f036e06d421393ad098a34d40228149061a4f521afc35f1c9a01840588e350f0a36cc02088e7089e250c6ab818d0116239c041835f016211f47268e35089e1e043bf926925ea4e4c4428e089287250c687807724a5250e0738d8486bf02c471a87851b660104473844f1286279c1af808a93cf279c69a87851b66))))) (q (q (q (ReplayFast.packedGroup 6 0x1b1c37c545da8ba0bb41d793bf07ee1fe48fc8b090fba2d8aa9ed45d2a772c247458a9aaa733a2c56451e784ba0e9266fd1e7114104860b3843f0a0504761c8839919bd000e0908003023954d60fb8336aa6307d4a0b545d85da54b4a2e4d6b9ada35aaa2ed5010e220c3415c945d0ec60bb425882ef22b14e8e17793a2a8bb0bb4a98870b2a0206d4a2e553185da54c2a99d241190154c63858711061a0ae4a809531277e442c2578d7aaa630ebc1fb87f923f25404a9893a31d422b8a9d1d1f90f5215a46408719015e190c9d1553185de5402a39c6750ce651ca6b5cd6b2215529e8fc87a911121e8408894a6aa035404a97c2ed2a5b0ebc8f65501aa022de2a95c3c504221afc199552986960ad2a8fc88b1611545e327825504f15406388830d0e5a0ae4a8054a78d4e529aa80c0db271612bc7c054f184221afc19b4e9596123a5454d547b89724cbaa23c5690e314f562b091f90e314f460db830123e548d62b483bb246a070a9e1c20f02660cda99cd12d208e0d0c8c04ff38fba3fcc4f352e9849201cc1285235a4821e82916c1d30f59207e40f87fea3fb04a409c802ca10702dc9ed4fbba4560fda67bc3c72671279e2b28653246925be01380d68b630f5458e42b9a45a2cbc5bc85b1075e0bb415c86dd2732511a15cc2ed075e25bc9cc83f70fee1f549cc938b01b62c7459f866b1f3a0ae41a28fba92df0bfc1f38359042e4e2c58e83d5251619ac3fb87d505711ce63358b1c8b6348b42d885a78b5e169a31fc21725a916c65bc8b2f245a16c43a087390e16279c176924f0c7e18c41d7939907ee1fe48fc947b0df518fe17b82ed089e0cf417f835903e2185c318863f19ed1ef61d7896f11261dec9458b810f7a2f3267bd0892116420c34985fb23fa38e24b7cea117464ba49e1463f875e1ad4a3d88930ef64a2c5c0896f0c9e3a2c2e580b1155e18fc9e849e78e821ce438582ed13ce18c41d7866505da4e641fb87f710461fe48fc86fb0d4e1b0438b85290a4e15845e880d10949279e1e282ff06b60d6403e82031bfe18c419886c10d6a1e14a9c8239034a33da3c2c61703e2279c2e5825b074a0a8c025878499ef040c318844f04a2025c0a181b5074a4c9420a8cf68b6316c49ea4c1b875e29ec1b38c1aa7ab18c437f93d50df9529e1018336a7ab1b6c30986c127a9514e86b90cd0d06434a916cb79165e48b4a2994a6a97f0e641c5839f04bd514e17683af0dba514aa59c39907160ccaa53c2ed07d20ebca3893bf07ee1fe48fc947528f71a9c360947aa94b18c437f548f86061a92a3dc7150e2e193c2b08ba6a80718aca0154758c621beaa39c9330b9525664ab89590b9551c617f946784420d62a32c64f174551861e283e90e164f9463a839b03de0cca916c4ad1af651823cec6db0f3916c62d885b70b6a1afc91654618e160bb4a2ec3af2216514e9df944787ee1fe48fc9446a7ab12b443093d522f5511e7508b62a82f0c04016540f8bd2178437d54038d7e1bea9f2c3c523e648c418185ca989f158462753db903a52729eac8610022012493b847ea787313c3ee8ba68dcf0f1c0da82ff0dcb0fa438586e70dca097a9d6c3fb275a1aaa12fd23104be0e929dfc3d3167d4ede17082e717014e661ea9398a75b012c06353a98d560fec0259070a74f48ac1fc53a185ce1ef2968d2d121014e661e98bba9d0318042e5802701b12bae5758c79189d0ce67408338a7270e94918825b0b954e4606d8f792717034458e5389804605d29c1d20d03fd4d5e32690d290c312044308478a68319943a6533d895a4562993c2f721194c7625690c6a5d315843278718a56304f40ea52a1a3f24a3e1d78ea094f73a8453d52898cea172a929c2e1251548d605c949c9ccf194c733522d8dfe1be43158c74a3f70f4c91651e78ef60fd28ecc7a102221a9c26e51a58cd61a323dec3af0fba1ef4449837d224f1dec1fb50df83a653c283ec25b0c81375e1e38dd69d4b19348fd8ea18c9a529a74ec13709b93a562b4950c9d1720f42b492412a1908be2e58e6b045e0d62744c64f21a53a1617f8dfe9d030e641514e7583ee09ea735c6d70dc2172a733c0b904f939761e383fa9cb30f74a4747bf8bfe1efa2d1c7050b451fbe22987ee929f117c4a74e5580be4e22728c459276d338e01c8ce29c9b177c9ea4e4988ba4d026d6c45d1b5934be3608d2e9c830f749f14cf18ae633c271cc5d1197508c62ee82309c6b0f9ca5f4e3187865332717c4b929d538860ed951e947f161451f4e1d878e519270bc3cd28cd38261d993a0801300c40044dff878a51820fcc03d03f120e602093be807f00fc9d641b380ca4e2a080c1b302011c1e38388388d2f1c1c34b4dfb876e35da67fc3db19fd32561e48c9499030eec6404df580f24e426f8c041282d1e0e03687829bdb158499e4de988be4e4a6f2c03f2561099e03882669bc30ee4a524dd78ae647626e9c56d28e52136035884c9b970f040e84c6d8bda31b2082c329020918ce2f786329b870f0ca594db38aea54026cfc4752511361604090de906b015441a4d7f8ab2163a6bbc5672a5135be2bf947a9ac710cc886829a9a731aaca8e80c69a6b04ec0ea4d2f85fe4ce2691c3bb0ad21ea48fc81c328ba1e82685c3c9026e1b0c19a4d0784423d7267fc583234933ee2c483e70e9133de846905320fa) (q (ReplayFast.packedGroup 6 0xf1409f955d04062f24a7f8dff05fe15d439586431b661d3c622939905da190c54383f90fee1ff48fb8869234a51b45eb4a8785da2a1a974c0bf05264ba40164a87950e0d9ca498c24950f524c5435281aac20d9c83d4c459786304462282e507b219a4a134a159c2e423209fc13f2aba556c5e48ad51bfe0bfc50a9544827f0224a5986572aba515cab383c504ae080c177829b1bfe04fc1c88303265a0314aab9280aacf515c17783c504ae080c14d955d2ab6080c6ff8337060255d2a2bd45705da0eb4aae8dff05fe4e641fb87f90f52559aa2bd4b30c8655745e482031862159c05b8e7528ae0702a59c0892aba556c1e2872b0ae2080c1e28dff066e52cc18082a32aeb012c0a15573a4560fd2ab8c4b1218d55be3d687912adb034407b556b84ae0bbc14e543b85ca0f74334943aaad3190ca4e5567875a31e45b15565a186132c8515563a4a2004499653078b0a4c1aab0c57524b60a4c395555f895a4202aaec6bb01112d560b28b54aab72f24aacc6e71699555e166802711b955568bd93ef009e0a6aaa9c3c5041e529aaa7c5bd0b8619da60dc6170cf12f26044875d179202241e2840507220f1435d8c95051a0cca5e4d4870111070605b81c08113306c04483e1179129261dd8c788113022460d8a4907c62d32524c0892a9e2924622555187762222aa7cc1b07be0e4c1c883c505ea553c1018dff053a17a420486f304a201cc1319284a91f12fc36a86b5291d553e17a8c1b0722080c6ff90e90491550e83c8345213d54be17f8356aa5b224c38d552b878a04e406081cc9ef341947bc82b3210d4bb6038816e9837022460d83c508022d327ddc043013523d647a8f529c3b1d5c2024c4f8986154a193c3270749306e17a8bc981122d3253dc2ff0dba0d62524cbc30cd21d8c7dd47b78c6209323c5c07102e91e1617a91f08ee7113c311451984a20924039933481130fb40448b7685730fa470e4089aa5e022205ec4cb22e10226373830d0572022412b8785036a0f1410182ef053a489c06092ed0bc2196438785c30b8a18dc08e91f307d22de204fc6430d2102261d7851905da0f5c1fb87f923f21fdc8fb8785078a080c04482ff1bfe0cc4353813d0e2e149c2b087350cd22f42044c6e70f0a0ebc28c82ed07ae0fdc3fc91f90e5a1d8c53d8c1b04060ebc17683d707ee1ff43c887f923f21fdc8fb81bb04ca0c3487c8773013e02249f18bc8813f44f477b8245230617540fd87b70f163a8407d80f90072027c05e4773a1f2113c3188a49049a460c22485d522f21dcc0fd4a49889e44f412282392306447c2ea85ff256a07ea28cc785078a1b9c18682b9040654ac17f8dff066204f41d78c4f11261dec9298a49179214645e84c4f8d4e1c5c2b28c4eaa571b9c17683af273254ac1fb87f923f2306e7508c1aaa570c3415c84b12125529e060829aa56315cc95853a387ee1fdc789d1f727c51e1617687849ad70bfca95910b0e1a3c4a62ec3d306ce0fd23c2c7852a5a2bcc57ac3ad23d92b2698b86ac8f0b2de43c2870b07d22b2417f910b1ad6151c36e8423057e0d62564c7850dce4efc56487f915ea2854177907a95eb2ddc1d793a28f0b0f143738af50e16080c62e82ff0dba0f9ca958dff06620d6c1ac86c10d6a040c03e814302e200642c587850e9931762d886e715921fe45bb83af294e2a6a57acc5d15ea2f5c1d794a70ff24a2aa9ec30102060cc2564c3f907ee0eb450aca1506ce2b22a30c3af0e2d4c9e374874c8dcf4c9c17686e723da0eb454d52c78b0639027ddc67d21ad3c4e17f910b07ca1c3c1174cd3895a460262dc6c118af04dc19b4bad85da47b25d3c6130dd523d60708ef68dcf316caa786e729ba23d45d682e707560f2435d8af5016a315c3fc8cd3184a0bfc19a8333174e07dc3d681d304ee0df49114cd38d7623d45d68af518ae1fe41d58cd29ceb4f6c3d64c57816a0b9c1d583c90f524994a9e8ba71ce91b9eaa783c90d761b9c097857529fe075414b872a8dcf316caa788f50d76315c9e186e72a862bd405b8f13184a442c8aa8cb69e27315c1d68c790f521fe4669c3d3244523d61e486bb0e9e3254393853729c223d44fbd3cf0dfd23d635d83c90e9e1c9c29b94e1095a0fa43a486db0ce619d42aa8539192a36cc42093c30cae5544a3088f513d627dc4ee81b1075a12cc05b8c790906160466993449c3b19d433993e498b71b9c78982ff16ee1aec1e48d0b1c3a0cd408892c715ea2f5c62d83ad05c20f542b18fbb03854b1e3a786dd258e1c9a789cf13264f04bca6c954e9e274e647898bd705c22bd41d6954d18ad3c4eaa7874f1e264edc9934f13aa9e1aec1e4874f0e4e14dc29c8c952786195c32a95511e2623d647a88f318ea1d1437b948f0c16172aaa8c297018a0ccc0128027072231d43a4554f8dce2ddaaa6cfbb18f1552e912814aaa9302d4797554784120cc25d3c111026e070c0df8563016a2e9aaa2c4ad212554f62b8953c9ceb1cac19b86431ce9550e385870918b93c4e06d938b16c602dc789554182660cc2a9ec3ad15d631e467a8ba2aa0314e427f53e38b0a4f8aa2ecd9b24611b9e1d7950105da54f4a2e82ff07ca387435386e707ae0fdc3fb87f9044247dc8fc83590e2e1b1c29387328dcf54f4a2e82ff1c3a0f1c09783310be254041f2893304420d643738b78aa7f) (ReplayFast.packedGroup 6 0x10c062558b8b5e19e21a8c15106a15626182835aaabb2c24aae8a9aab0f11643049058ab0b02245975583889e12baaaec0c9016a5572961c2492586093aac0c6b90df155fe8f68beaa64f0f9c993557b96f255ec5a6557d8c1e172aabdc3d507ee1fdc3fc91f70f52390429381c4aaf319ac2524d778d721bfa612c6b90e452eeea54922d1aed0c4e6128bbb07b62f5a13bc31304ed55de318824eaab30f9c36e87570e914b7602592dc907f0eec41f5545860a341a9fbc3d90cd2160c39b52c3808e53e21a8c3db0d920d4467f523f85e610228f3c7f311261c52841c22d05992e06841888e950f19a48c4425384a64fdc38c483f8f5247e4444831f0f410fc61f8883e8fc31af4359928887e31f841f849ff86421e824cdc3b30ac604640e1495987a60fd23d5c3bb0ad21ea48fc87aa910701140a047d59492490475047ab990248fc38c43238f560c8a39dc6bd0b951b9e2b483bb13363202372c46d09fd0ad601280170189022604487d507921b9c2ba82b52a8a0f9417f8709036a33d49188221150e0d6444186bb0666548410586e50dae1b847358959136e4b0c4ff46e7856a55141f282ff0faa0f24384808917021b9c683822106b21aec19a833303de082c10492990ae21cec3de8cb68e770f9467a91e68dcb1cec91286e4a3cf39ac8ebc41b082a135a5cbc3c923ad1b9e04482b50faa1c241e4954505fe0f945c0924d1a0e2e5c373816502c226dc4da9559005a32dc8f34b81954e2e02aaec4ad1e6d55665cd80b515a95516aae9559169a2cfcaa28367145955d61f094ccaacf199444a54cd87925332aacd5592abb1f5415a955b87c238c2aa0c3d728d94f561d58278a51319cc9444e95875609f2481c01102850b4e1698903059d311600d8011018d3086013801901852e065c080c303720e925cbc2092a8128961e486c30ae21caa462c64329211f565bb82b5118a0f943ea822114f51f565bc88c5056a0f945cb8089169a0ebc3b18d9b1b2e548417f8a2529ae2c241e387f90c9e33d493290d304261f52512cb09169a3a541dc8a24972f231415a8a8785e63a32512d22b29ad23160448a252a4223145cb8c1107724efc3278a8707ee375c3fc93d5184123160448a252a42556c62283b9118a375c5a68a2d16d64efc1b3864f0ac251faaadd559144b0ad451283e9077a3872aabd28307f5289604488c51bae2cfc5848b7916d60f6c1dc864f0ac22892aa3c3d307e154ee06381d4aa6b179c2f18336aa430bb41758b9aaa3f05445b842138bd2196a09cc13904260cdaa13c07d05a14f9666f8734a76f07cc0f882cea72b0ee4175864f11164e463908714a503035ca90523b8bda196a73ac22505a11ad617f86bf0d6a08ba67ac70f27292f2613382469747012c026833697030e6412e80c3154f012caa3498187921aec4c047bd8f7a2a9c05b8ba28f971aec3a78db28f7b02d43e542b581120ad45e4463f87560fda15ac2b50eba18fa1c2c0b90ca2157ca1d42b581120ad417b838505ca4e421c2c38501122f545c082eb1bae0ad43de8bc2856b0ad43ab863e93bb193c3348e8293b327644ee802c827b1b042b9813c856b18fc1c283c701121d8c5848b1d16ee33d41ef8d2f16f20ee412a82dd16d6193c3348561056a221c38c4cf5967e2de41dc870304aa0b7433495292a692bae3ee872115d518fe044863f17932f2417b9390966f0f9c59b4cc3866217c419a4bd1877209f4390871a97934edc67a8bc28c7f0e1431f88838d7636ca31fc385078e51ac31f47d586660e940fb825304f118fe5bb8089070a0f1c584888307722c7416e825516f2193c3348bd1056a1f24443951f17921c6215ac7af0e0647dc3ea95290e620ad459f86c70c7d2f46334825507721c0c1c883df06662cfc0fb95290f92545a09ec13d23fd220e1c283c728d6220a5e4c0af0ac24ac45b5488381122c2458e8b7716f20b741dc864f0cd248ec4414aeb8172194c13d48838d4e1c6c2b086c116d51fd6124825100e64a123e8c04502850e161c28a9a8a5709f4a1987f50fa10e1646283c9250202240d88aeb17a233d417b8c45076e02d412a942717920be4441872b0c8609f43e881d30ef2543429593e507aa0e12441c255016a0edc67a81b10aaa220c0648cc327c933d617082dd17352f46575808917862e049db80b505ee03247974aeb918a1d745754bcd8ace02dca1d4aeb81122f3446283c925022104392864315d62c225e6c8c50eba02245c080b5118a0f2494088410e4a1c9c5e886430aaa33d473a8bcc95d70edc05a82dd04aa2baca9cd22d04f9399e7338718aa6b193ca96c8650d1954a61ee87d52a51535e1eb83f6a96701dc0b75427876e1e9c3e481bf284e09da5e4c3b706660cd40fb81111791515e12a827697932f240df5427822254d29f2c2f905fe1fac1ec8c10a7331df41fb52e987ba535a733c5270e6937861dc8de10e42399a940c6bb118930961ec83dd18492bae1db8cf515d5469644391f7258d31160448b08918b02244624bc9a45a09da543d539172d266e3d8952c918b54ec5bb47af87ba2de209fc1b10f5d04762a5853d09b102261e28a8704060224384813f036a442c2ba955d0e56195432b8bc929fe37fc08e89b7133623141769280823b0c041c881f504ae0bbcaa983c504060a6c0da92e9023a182c9f24a878112))) (q (ReplayFast.packedGroup 6 0x1c2c318862d095e4a24a5f82d3059e08f466c4bab85764232462c2bb01b64e2c7cc46a18c4e1bf21f8c3c128910aee18992eb18fa0fa415d83f10e8e0afc1628b3f0dfa18c412284af118a039c78443f192660c4c177825307e22eac256865f23910fc636c86d307d21c2c3e586a085770c4c63e83e905de4bac88a825301120fc43a3866505763acc5848b4d25e24efc1fb87fd10d22ddc327868c9d670fa40da870b079e36cc35b86b124620e949259288918b12bc75943f198fa0c4c1f4911525d60bbc363870b04a6022436986d912661a8459f8b4d25e24efcac2836307e223140a684ad26713ec601a95868d4306d41e785751b661adc12f86a1020a008c00a953a9f3715d41e795c300464eb263ed2eb222a56cc63e92e705ee094c93f86fd0c620914042868b09623e4e8cf845f1e113ace7d88f931f3531f69c583130db64b9c17b825324fe3acca3984b1167e3ecc63e93b126713ace3188245010a1a2c25881ab27623acc22f8fa2a8e7529404c91dd0356048c319817900fe11f2a35c343201d3e4e1a28f92a86756b4a5952eb86260f9c36e879b25d60afc1ac81f5060e1bf43169472a5d70c4c3cd9381271612b47d9511584a60c4c1e0946a9dd7547c5164eab840a529a47ac0c1025a073239cc8f51f3d094e12987392ba133669758eab01e23baa5e8c8f303ba26d239cc73906260f8c9374af380864cb2543c0130022035a1b0c1f50052007c0b883608e4b195c35b87248e732a1c39c94ab06251ce639c8a87aba2094a3decaf303ba310a350c6a106151ce618983e329822cbc5bb8b0904a62a6c20482f3163a0954aea864f05b21c0c1898569016a1ce45e887bd0d4e2cfc36e86f88f7b0f64a19431396f22a1c66c83130f7a385c176933c9f5b161406895c48f7b2a1c18994a10c8633641eb87bd2a4252422b1c3b30ac533663de8b4c86271ef4ae883128ac7158c88a47bda6622a1caad8a870f7a36cca50925b2a3a17a4838865d0c6e199c9c584ad1f591ef61898a872ab657541e18b092bb20d3459f83db0e0a2c7433482e504aa50cc59794c107222c24aec8cd90d760ccca52820b09621ef4064865d0c6e3d92a19c25505f60ec4a2180e3286557560d88a9a99b32c2464a87bd01922cbc66c95d4abb319445b155d78ae2135aaeac3b105f650ca543cb77150e0ebc176952d16c52a1e5438b4caba717a4362554582c25512ae8cb4d03ba2a6a400c80119fd56fe1d783631bda1df497b552d8cce3f92543d331150d545e3609454950f2ddc5848a870772102416c82f32a592a1e1ef94c1165e193c20482d905e62c741ee8a870a5a219ca8b552d967e2c7433487050c9e0954a94952c950f2a1cadf91869a6b15cc1e580c11a6955fe1df834ca3cf0ec4134831d061e479a8c1c6e302e130261e191cc86270c4c5bc48c585de0afc11d918923061a0c32f918686270c4c1298c0907ae0bb446294a098130c4c1f6808905da574460483af2afd574618995cf85da566a42bc1ed10ae086aae6c29305ed57268fb9540ab8f0ebc38c52fb8c324bea3b2c25507621d92ae2c67128b11c6e1da871a98ab16bc2f687f4862731545a6825326620f3ca5695c708120b645bc83132b0a572458e95850e0a0f3c8e694a10c8657145b155cb8026008c0a355c985f62cfaae3c3cf069957165848b6b076209542af80b90a55570ea6c951d028d315662a8b4cab8347e47504c55a662315218ad2650eca0c5413c55178cd21a32296c64f077247e4a8b852d0e3156fe92786372b15545e12a83b90e0649943b2830f2a2d56a637186f8a8cb490c90e4c558cbe434c5d5d46518aa19445d554658c9a5192aaec369274e3822129d55d04a656a4ad995bf05de2d341768b3f2b0a0d8c83d44bb879a12ea940c025003e4a02adfc2ef07d2095c1108ca12b1e1b741ac835d03ea01dc4b782ef07d2095c1108ca106b20d741c4830700ee4a2499595bd840e0a6aaddc3cd074927fe2579158911327fc44443f186c60fc2adcc207049156de17683f8ab6b0a6c31b85ed0cb10c8e1d98323133556ce9c580db2b6312b47c055af804a007c06a55ad8046007406c55ab8db64db23a6c6dd0e9956a6129955d2b4f0efc17a94488a630adc3ed87d70a621d92ad2c643053d568e374936c8fab0eec3ea55a180960502129c25316f1567e35184c10615094e129808915362cbc1d98b4d2b2a47b2acec30706b156561768b4cab1f0bbc11083e5248d4f961eb93e4aaf711b404d554d89b2136c35e8430a78b4f1412353a38b7e171433b524b8b8e00ac1854f13804600540624bd5804603125d8c6a90ac2045c925425384a63dc4aae425395360224597955d04a62c745578b4d05c20eccabd80b716c52abe17a948684a72de41298f13155e0eb41f68bd501122ec43b195952b1e427a789c089165e094c2d883a905c24e8a129cb7901122cbcaae8b1d2a9a2d3454d82f5077e0ecc0d887af0e0a2ddc59f856905f63c4c64080af2b3a22648fc82530ec956763d793e2aa9b2d340afc3bf05ea50aa0adc3ad2a99001e0af800702b5566e1d491ecab330ed47505597933649046f6556f85c20eb4ab7559587ae488aac9c631254555be05b956f18f155ce1b495731c113c4e78987a6ab231b8c37e558f907e1fe28e6c57123992f5e333866b17ad0c8e08c8322ab1b) (q (ReplayFast.packedGroup 6 0x50748bc40ff80061bc407f8d9f22f1137e0c781bc81ff1bc43778003239603fc227843301b906f61a1836d0fc606f433f886a81ff02f43788003089e1d9c82383430c5a0c742ee84df01fe4c2c26281bd031e0db20dec7e50fc621c433f964281ff00bc029911f02a5000e22792870006113c30680fe8007367c00186f1284a06f4378845901da42ea0dec4591ebd021622784aa8007461c37886ef230218b405e9425089e3ac48c58241220e0c742ee803903fe1ee43cc8085086213140298ec1000606f476f51b3a5c23e0a8c5ceb11de203c476f51878de202f40d0819f1dbd46067868459237145e678484592365447e0d081991d81441e7728459220d3fe618d831d1ff143e68a68451228d3d4e22f91928e73114422c8efe817b462c05e86f10c5a3d4c77b8459230245e444b87389ea7137c1218245047a45e487c913d223e01b4304918119a250948c38f5303fa1ecc33f821d03660a9c06d8f9ea3171bc405e944f1dee137c8bc862d0dde462c23a964d009208f488f806d0c12593c81b82872566205c0bd82c101360914037821d227a0aac7cf564f8c5a02f4378944f1dee012423a930b0dde462c038809b048609140d290f918b644f47f3840906420bb45f1473981061ce49ff9180ac9b1314267930b00a63f9ab1dc6e302dd513e37880bd213e03b47a99425230145c619e944e817b1bc405e8ef722e244f4079909ea2e31bc48b886ef231602f477b8de9101a1e1c01b963b0476447c02f808b033a427a05ec6f1017a091489e53198c124c6205ed63b0de21bbc05e9171048643e441c826504e209bc8c38f530cbe36cc064563b8de245c4306844f2c75592e8bc845122e159268b9845122d9591e8cf8451236559160cf90acac871ab42d493d8a62f4c5c0ff4429808210a2763c1891d8d08060208200ac8301d4952563f8f5258f642391e0a9ab0f5c2c194d529ad02f605e918aac77114422f963aa893512456d563b9dee44248bc56398ad6135a894d12908a24492b1bc405069a0f8c37556358b0e517ab19c5410b2947168e284cb232d32962bf8ca4ac63067c85f4903803a240a92fd25f0342117c8b8525f9dfe3bdc228818f1e0a1d9c7674429a4be10a2b17c3bd2be21012b16c56b09ae15042cc562ba20e114488056298eb636caa91c75f0e4d049e0098011012a049a9f6d5230cb21c3c9f6435185f60d42b13c2e90c7d58962bf83af0b1e211442391f723f22b6c38b86c70d4e1beaa2ac2ff28a9588e1d782e90c9e51f431f56218eba5312af9c6bb2be5587e33391e10d1a21a4424556186c60fca604c75d18111d1e1f48746a9d7183c22253238e0a09549918e40a7c71dec1fc52d1879a55820e0c56703810b1e16392d0a76f15cca754e51806a3942392c3cd0e4938861ee93e29a5f0f1c6974231807a08c21cfc3b31c410e361cf80570c860e3415040a180da028295dc077257532169db8c8486970f6c1a55481875e520239bc3db0e6d336e2ad8cdaac3b14245af561bac36309c28b8a64ac37146c28a8a68ac330f6c5d956178dc613f2b0ac3970aa5584e9078330ac230ee438b560f8ab6157447c560d870e0d6ab05c6eb0df5582659a8cff16a1043e092810eac0f15fc2bd8b74ac0b17bc8bd5603a4821f72b00c8470b1d57fe30e85caabfb2dccafdc50916d957e62848b48abef15d4a6c832f2be55696ad28f8084c309843204339867210baafac5eb090157ce1e4872aa893512444f4ca5994a163a61ecc2b0a2a30f2af8c391070e0ccaaf7c57f07ae49b2af6c023002a031a79bc48f1e6d041e0838142abcb07bcaf255eb8aea1caaaf4c3d70b454ac61e392b0852f0a5ca7f51fda3fa0feaaf3c3ad038957960f9829cabc71d9c37d55e18ab6155c4f754d7875e535a5d1cba320e1577e3218056821f130408755dd84e209bc7b155db8aea496c0518d38abb3178c2f383329137156c2ab8c3a86a7226c1a94c3595ae02dc61a54b387ae4e2a56fc55d0ab2155c56f433980aa0ce266cccd929664202627c301073a0c0c6275531878e54c419a833303de47f20acc1ef02b1575609b91dcab0b07bcac255c5816e2a22ad9c2e705c22502087c301021d2aae2d78aaaab4b42040748ed6ab2b156c2ae855915c94e4e1e2939295db156c2ae855715d956160f88246aa771ea46fd552f8bd610b29dec5eb277954867c08f3701c23b5aa8fc0b9016a2a529acc70b05fe4d62a7dc06901bd0ce61e2804f00a60ce29d8d389276152ce79b80ef1dad529e03b80792a5d52562ad855916c951ce2ad85591865505e1e381b52462505c1d254499052163aa23c77d07f14ec657f82dd16254e66353938b875e4e64a30538985ce0b8457c5339969e533c5a34c518ab615642ab8c50a5d71634973528180364e22295c2550a551cee00e801102911ace359873aa49737ec915863e852352a41488e40984b15c4612511587ae2de25ddc0bb0ca22eea775cdb3292a5282759c5e90cb9049e09381ac9d030eec3d491f91902511c05795a49c5f390491c8ea098fb17a45d5d4fb0cb127fe0b2822d06b91bde2f085e90ded094e12991152b29231609881d48da73bac59f43f18ae638ba189c5730d550aeead78e8084a70aec129925913fd094e18988c507d20b5412982bb07e21b7436986d917564b9c4998c7d28e627fa63ec3e92502) (ReplayFast.packedGroup 6 0x34141ce839706b20e3c2a2870b0a9610046e283ef1d2637747318f0d0d16026453886c909fa29aa786c07102f606449418d1e9d2701b472d83451cc7067c1b74dc59af201b46b34d059c2a01b46e342af846a08fc1578d011a09344e3438dd89a0b0e5c1d082cf01b5340620b82430e1e1c340f78615293e172a157c2af046a08fc40288570cfe34048fa8d15068a3412680cdcf08da1dde3458d66855f0e741cb823506b208fc40288570cfe1c3c1d0870b0eee0b3468082af23ea0ab45d78d12855f1c3c3858cfd055e2ebc6ec4d01843634023bbc39d072e08d41ac823f100a19fc1d0877704363404167896d288134064b68bb48eef08d411f880510ae1c3c38582a70eee37741568e97175f18543404777873a0e5c11a83590e161ddc4b69441182e19c46ec496d88da373a3bbc235047e201442b82ad054e0e741cb835900e221dc3bb8099082e1c3c386870b03de036494084e3087a1b3c2e586810d2617c47494777846a08fc4028857055a0e741cb8359019e10dc3858c170b0a388444e8777094d215e33f8397073a37146f385ff2692352c42b885b24d225b41ac8e0b068a4c7c7c1821b00ca37bc680870b1cc637ac2348baf182e19c47004e638002011c365879726e234942628e07065e069478c496d8cfe379c42b885b24d24d246a592f512da37bc3b3846d1be525b66f393491a960e3c1cb853d0e161e0c7c19319054e0cf42719375072a38046928671100637cc6f5847308020fec6b68c2b03ba2b72402c23f046a090c42c88051bee371442bc5ff0c464ddc2e98dfd1bd633446f9480590b2201411a82431a1e386c6e888571c964ed41218235047e21646878dd1100a215c725860900da011c0f78e7d1cc608743e288152632138c80f8613148638cc786896ca03f0e841cb82cf1cf2127c686806f01b2028c7f7ccd701e236024b6c8050e1e1c341cb870b073a1bac2e583571cfe1bb473d8de51a66069401583a1072e14f41ce86a71bca132c9b891d71a6600ec4b6814719ae0b346ff8ba29e1b090c11a88591a1e38cc6e8880510ae392c304806d1cc608743e288152632138c73e80470e1a0e5c29e870b073a152c2d785f104161bac73d83571bca34cc77fc1a502064d6a731c2431cfa08d46e8870f0e160a9c1568e79178b184c3404a438e1e1c340f784150be6172a42bc243046a374411f870f0742153c1d18545072e14f42a581ef082e3bfc71988571cfa4bec2f8820709ae39ec26593710076335c731935308da0b3468682ab1789215e1218235047e3bfc719840d082e374470d870f0e1a0e5c385839d03de1b1c303834506b2290c2e585cd0bda17c473b8e7b0d26215c73c8f0d1f270a9c3404f0d9ba20d14303807504361f0c41d941f0d9d215e156863510ad290e6e8834507420e5c30a82cf1cf20ab45da843d01322ee452184eb033235541ca8d329dff105c6e88e1b0e1e0e842a7870d074615141cb853d073a07bc2f9846925f6172c73e83590c2a0d141678e79055a2ed2687c0470e1e1c340f78eff082e3c342f985cb0c2a1a243438e831a1e39b2786c4170e1e1c340f78f0d0b9617dc30a93031ea71a1c71d4f0d8bda17c478685ff0d123752786c689256e3a1a77fceff1e1a3e4c7a98fef286e38b27f7cb7d0e1e1c2c33b8613276a38fa7c9ce1516fa384a7afc5fd0bfe37327a9cdcd16fa3722786c70f0e1a07bc20a85f30b96184c78686891baa33446e74f0d9e1a1a247a993b51c9e33447234f53801e33447384f0d9c4e32ec2e78e189dff3bfc782c6871ca53bfe34386891d062df471d8cd11cd9386670f8cd11c313bc633f91f51bb2127c6e64ee99c9638cc22a8c9a9dcb48346314ec18786548a75cc27125e53ac63268cda94ab0f040e645db8996176c356487189ce1814367486b83ba31e215bc3d505c60fdc1ba82b68f3319a42d147398772193c66d42b98e160ae226fc3bf0f55054e1e4856d292d03fe01b85d7084d000e05e86ef0de2113c00180ff02a6090c122823d224a44c4870911d2252010418e94150ece1ee480f92a9031e0dc41f7907882a7000c22786f124be1bc40018f930e7203fc0a984df0476117c77445a98e723d4c78244df8de21bbc05e800301fe1ce47c9815308be21ac7868ef11dca010418e94150f724aa42d4837082a7449477f919304764ffc8a380e91f4d03fe37886ef017a000c22780ff2352137c12282410e72497c77f9101232600d43b38a5502a5137e8cf914709be3e9c155879901d23bfa3ccd6452352090c880831d0f3259048c947998f061f0c954837107de42b226fd1a9089e4ffc8c98739048601bcb15831d09be1e6404d8871236629561a1903c90e3451c8d48409215a06941f784dd066e3fbc2678be68f3346a4022809309ba0cdc52a8fee89bf05ec0cc809b008a3fba07fc6f10006113c07f87670956591a07fc6f1017a000c228845f089e137c07f824304823e4c92f8ecf1e0a3bc49ff834300d23ae415582190f864aa41b78ef10b530fbc76f44df8de21bbc228845f2372472cb208f0c81ff1bc405e800308a2132c07f962b20860c7426f40ff8de202f426585db08be03fc020831d282a137c3d987b9208e3b3c33f887327fe09143568f73204e16a40d940ff8de2113c30691091dc9000e378800301fe1e62435c243046e3ba23ccd12d047a)))) (q (q (ReplayFast.packedGroup 6 0x17dc023834900ce090460b86131cfa32ac6af8e5b08b64d240c587c50cfe4d5442c8c2b8012022c95b8ce700663a7c1458cc71a81305e2fb80470692019c120839d072e0d5c30f8c17068635446ad8c2b10b219fc3358782982f15142a584ff0bee501c33f88590f864aa42d78241008e1c3c3848d011856305c15382ef0cb6319c6798c9b19461a0c64f4c678bee011c6338c9b26ee327a633c5af0bee062c82c8c6706d934062fb80471c96340495b8e610dda395a680c4631925305e2fb94070cfe21643e293550f864aa49a1824105b2011c60b8c2a99e7011c0c5845b06da3ba4186883498cf0c340178214985731dc6aa845b256e35843768d5c982f305c2278f86982f1c2c3848c2b18ce328c73c818b08b64d941b7868b182a535460b4c678e1619a42748c22985713a45dc4067808e093c31380669727391422a8cae80cf07bc1ce839706ae011c12785e700ce1c3c3868a431726172a5d9cdc71a9a385442a8e269727105c52286310a8a152c20b8507073a0e5c1ab870b1326271c4e786c91c4e37741a18d5e948b0abc64784591c590abe228845f1925019e387870d0a8a1c2c30686eb2a4a172a023c235047e019c22782af008e291480e8b928f7f01943df4b93873a0e5c1ab870d0a8a1c2c2a584ff0dd6184c22b8f051bdd297e22b8e14948b011c1578067046a090c5228f5f089e200c22b93f31c2a37346a88e5b09d64d1c69684d50df529160238067089e15142a58501242d1cdea8495d0808f011c033844f0e6e1d9c20b82af047e090c387870d03de1bec2f885cb0c2a11747a98dea8a0b0fbc6ba4047874208fc39b8a430c2a019c22780470be614143b382af04860e3c52f8cd1271a0a845224a5f9be61a1c7364a45a5ae085239bc23f046a019c15787371006290c2a2854b10af1b7c27e480588ae35e239bc737073a0e5c1ac844f07420e3c40185f308ae38546f78dcd1cb60d147238cd1271a10046bc8e4f0542333c1f7827317251cde40187371485200e22b845d1c591cde227804707420e3c29e854b0b5e115c22e86e11c5a391c1ca93f319a24e3426d82a10d820852290c3ef1af10abe033823f04860abc72585210b5e37dc22784511c664e347f7452194861144719431987de398a157c23f048637dc11a8dd100ce113c1578319055a0aac73c94411a190c666e88e1b1aaa0d0c1ce839706ae113c1d0852128820b3c18c45219ba2386c6aa8343073a0e5c1ab83a1059a0c666fb8e1b071e0e5c29042af855e090c11a8dd11c36019c22787671cfa0d141ce839706b208fc6fb83a1071e0c641678521880236041f78bb2855f08fc1218df7046a374415683191cf1019e1218067055e148472542af80ce090c402867f1c3608d46e8823f1bee0abc6aa92f50e1601b430487831f064c649b981b3054e0cf468984e326ea39e2290c243046a08fc0338df7082e201433f8e1b1ba20abc6aa870f0a9e0e8c2a2853d03de0c6473c8603055a086c290834525f639f2290ce791bee17b43428e7686331db468042af8e1e1c2c03493d906864dcc2fb821903233e4c73c4067900a19fc11f82350e1e0e5c385839d10ae019c1ab81910bfe47d4157870d0a8a1c2c2a58d4d19e601bc18c8d5f0a42354427f806d0dd64dcc3098d5a8a4318646a9846d10f90c662a2854b0d8e0d149da85010436354415693131ab50abe03493d926c608749b98e231c4e0a9c5e24191846a0e741cb806706ae08fc402885725ea0e84386870b1a9206447af8dcd00d6213421d8ddd09c61bac30982cf1de23c320c8c067046a35246e3839d072e0d5c11f880510ae343c42e929510ee15142a581910c32377428084eb068e297c04c8c1283230abc20b870f0e1a07bc52185cb1b9217c46ed81911bba0d1c349936683231c3438581910dd50abe20b870f0e1a1c2c0f785f70bf6290c2e58ddd1b9217c43758ddb0323138c265818f0a41019e11a823f100a215c687885b24d2019c2fb85ff10063d7a033c235047e201442b8d0f10ba4aa433f870d0e16019c15791f5043a501c153833d1a260644154c61909f61baa0c8d2f50cfe4dcca03833d1b8a087415482a723ea153c386838f0a8a0e5c29e870b0a9634141ca86eb0c26394c6338d111a764c642c084011b160fbc0c88a4506e2026418c873718553416387870b09c610ec6824dc58e1a1c2c71186130dd6138c27d843b1c29344e19e88050cfe4dcc97a8d131c4e388c68093851c29344e402867f26e64bd498f8d151d2e340472d90f72631291697a931909c64aea157c067046a08fc402885725ea0abc6e68d13148a1c3c3859248948b4e146ee42af846a371c11f880510ae343c42e929510b649a41cb839d055e0d6440185af148a347c3658dc908d21414262848509c606642904a4580e225b60d29282900708d420b80470e1e1c3429e854b03de290c2e58dc90be2082c6ed8de51dfe347a157c96d0ecd019e157876d055e000411a823f100a215c687885b24d21c3c385806700da200c52282ad1a0b2f147294a459a0a0e3c1cb84011b8a0fbc0cf8a4490070e841cb82cf0c26290c71685d3084e131440193711a5a395c0d2929c80cf08d4157823f0e1e0e841cb870b00ce492416740679b9a019c786c0db19f93a4e04c868a948b2ef404c8a44855f08d411f880510ae343c42e92a9055e) (q (ReplayFast.packedGroup 6 0x376a104c4610ba600dc387870d0e1217c455585fb0c46216c42c885f24d219fc9aa939b273e1314362820904060cbc3308d1f1baa0654223808b197e016c8388cfc955717c423085d30e1e153c38683a30a8a14f438481ef1746105c2e592fb0bee188c42d885f24d24d549cd8aab1767131419786c4974711842e980371b9a50e442f93550c152aae6ee8d4100be0654633484d8e1e153c1d185450a7a38fc716841725f51f9e3458d748c6b019c0238621049e18d44268aab0fce2e8c2e785d118563a1a5d1c0310342404a555cbb309aa4fba3f3c067008e1884127884d155606843f34aab94861c242e785d119ca3a1c1458aaa8fcf019c0238621049e18d44268bb31746116c0308437148617dc01784f92872216433f821d054e03445e586130fce0a341458cdd0d0633823f3d43910ba4aa441a830d0fcd2f2e30f8ce71a2a01dc9c74ba394862f2c0188cbf051620d46638ddb1102216497a88851bba184c6ec849f174633f25e5c1a11796404c14685d1198e376a5d9cbb31a3e00cc6158bca9767068422d8a430bee015465a803317660a2c9da90711a8233bc309849f1a7532d622d870b202641642e7866b054e19f46158e828fcf1f9c17b4bcb9baa06842e79012976700c40198cb4909b18d40238621049e019c64180471486115c9da8cab0c26213231aca43008e18841278635192625d630a884d9a02328a31ac067008e18841278a43185618d46e68e4f00be173c3418e530c26213472d4635948617cc20a870f0a9e0e8c2a2853d03de4bec30a8635112f3a5c341800e8c6b290c30a86351d0637642e7805f109b118c27c46358be61074341884d1cd24e7c44b87c519ba4d54018860b88c63952033c04700ce384c521860b1c2a183c30a824f0c6a386a314c19d1ae1182e0338e131486182c3138e1a8c17019c7098a43008e322c6e3805f0c42116c12785f70e1630ac70f86831c464ddc42c867f269d019e0338e150c16386c02387ef1915182e0238c8b00ce385422a8dc707420e5c38581ef0482179c6f389750c52182c1678e23055a199c5e549759bce371c38783a10e1a0e5c38585cb10f60b3c71182ad0cce25d243dc70b2a9d06161d083970cca0ab4167863112d1019e387870d03de105c0338e1b0bce55f2033cdc703de00bc0238c8b00be019c71384170c42093c0c286150c6b388c3418c2b1c3d06162e98607008e322c206805f03da1c3c386870b03de172c2f685f11c3e3894a17869310b62164429867f0c6a08747c98e2280cf105c387854f0e1a0e8c2a2853d0e161d9c27d861925f6113c37585cd0c5a0cf410f8e1a805f011c0338241005e322c6e38e1b1a9a017c2ff887b1c4e2ecc0c28e132606217c9aa818d18cd06160238c8b0482386c5d985ff0e1e153c1d185450a7a07bc20a85f325f638540c2854503de105429e870f0a9e0e8c2f992fb1c2a011c64582411c362ecc2ff88811c4a341414693771c3d34162a281ef082a14f4387854f074617cc97d8e15198e349c679c03311b12ece230845b1c26385430c8a4290f7011c0178c8b1b8e017c6a680670482386c9b187c50cfe4d5442c887b08c638e47128cc71a4e00cc8e9487b80ce09040178e1b008e322c1468e1f10f6116c42a8e1490f71b1c5d9885586be1a0c71144478062173c6d24349891e1092017c0670482011c1a48855005e37446aa805f0c0e4e7c0c587c526aa341471980370116113c7748f8f061a111c67994f9042a39ec2d7943510f5111e00880511a66111c9a34d05848237440c58cf3106a0c347c74cf3848231de14582ef19ae038406d8d0c805f019c1a4802f185631dc3418dd498ef30ac42a805f273e1f149aa86831ab2062c7c7830d18ee319c71b4c77985620d41458cdd01da361a426cdcf1b92340c6e6402f8692019c42a85fb185600bc6ea8d491bb2173c679862310b24bd44268c7699e7116c63bc35f1b9900be61585fb00be4c7c33f8859005e356c6ac937708b60d7c6a84c2b8e1e1c24679402f80be4c7c33f88590f8a4d542fd818b1f1e0c3423184f9011600249bb85cd005e0854146828b19b90d7e387870b06bd215612080471936320c63b8c2b1a02328c30a8c9308ae2152680c70f0e121a0c64f8cf3851a48ea615d3630cfe2164023870f0e1a1c2c0f78a43191e2df464984170b9617b464f86830da319dc651434980ce090402383490da2326c6418c77195617fc9a486190cfe290c42c92e3191d1b4620b870f0a9e0e8c2a2853d03de1b446e88d491bba01740c5861925f6290c2f88dc91bb6340463346d180be1b442fb86191cfa357c9a4818b0f8a19fc9aa885908c630aa633c46127f11b4602f84170e1e1c340f78a430b9617342f88c670da217fc02f80df0c46353c6ae8cf310b51b466338d551c6639ec0c580370da134063c08cf3a4d237a2633c463182f117c719434980ce09041ce839706ae011c60b8a43148a0d246808c671936320c9d98c8e98cf34046798c669a031c343858d551abe35446a78f5f0dd6138c21d8daf16f933ce1a1818b19e6212c9a48e4a99e71c3438587c30f8a4d0c9aa93650116138c01b86eb1c7d319e6e88d491b9a37240c585d3287d305e023834900ce09042fb8c171ba2320c6a48dcd08b64f840c5845b0012022c65f80330516347c6638ddb256e06160c28858982f) (ReplayFast.packedGroup 6 0x48d2615c415083658e260fc70b0b12489260dd53319992f2e26584cd24692ede20a90ac9767105c20a845923192ebe2d7944a97470d14156821a96fb177402093170bb5290e02e8a42955719fc97a9297280d290e01a818b0115273e3619454938f0ee4327855b0e31137e17884de932706641b643498bae0d224bac975200613ac85c497589d2139c806496992d23f2c2658fd292d3133c26690a88bb3176475c48dda17a115c85747438e8619da43dc6372b161962437c041084d214e2b68ec0909b186c37d48378d063a3a3b7c469242d1c1e6f784e71c151b463418e5283230a9c0c8466d8d1635e2330c2a712cd18d69609370869300ec1a4461f9a6e1a2469241579a6e1a0c69d400b89ce002c0ab460b831e4aca2f8c33d09c60e522f6c0610066065404545e78d16366a27cc68b1a890abe3458d7084131c3c38582bf1835061633389fa80cf1c3c384865880ab391c22c8c96808f019c64d402f805e08dc0c280471c9608cc6f782091e09011e023802f046608dc0f7861d041a17b402a84f90e1e1c2c15744f99bfa1c3c38586830cee3802263c68b1b010abe34486870cee3a0a106c70f0e1a105caff4047830a00bc1198237008e1c3c38681ef1936321c64984170c3a08342e54185808e06140178237193608cc643870f0e161a1c7be8ca2841b17b43448c9e830b06140178233046e0152104c70f0e163df20c2c02f04661c3c38685fd08b6082420a85f326220614387870926ee083434386591d05083638787090cb237f20c2c02f0412290c30d823310b24bd40c2885925ea22140798d9484131fbc1048e3d0be200bc1198deb0e1a1c2c3448e370d0e38ecaa788dc84171c34385861b06aa1baa104c02f046608246f580f31ae90826017820b08b617f40308233006e08246ab84c727e2216442f92f526aa1a64633820d1bce03cc6b8420d805e08cc0cd8d6d033603bc63084830b02157c38087ed10321a2424b420b8ba2116c9f542098ba611849cd41918e1e1c2c5d74185910a382a033c4591c9501566fb80f31b0100be0238397073a00bc0338209030a0abc1278dd103220d6473e820b1c96179c02a8c7709f2083469945e7882e064473e83450e1e1c3438581ef1c66179c103828d05160bbc2e58e7719ae18542478bb71cf219a460f45e7806e39f49cf87c526aa017c27c8d33032a117c04544f9998e1bea106c19510de3e3c73d830d29f1082e0338209055e37440c2802f008e093c0c88e7d273e1f149aa805f086e082c7198ee9006e0832105c2af041206140178067008e093c6e88191086e1c2c521861f04160bbc33e420b9cfa20d4186820b1f1d06462a2819103de14f4387854f074613e4719841525f6392c22c84f91c66290c3098e790a8a06440f7853d0e1e153c1d1841525f6392c36f8e6b008e179c24f8d0d00ee040c95e8175014605ec66b80310cd6561a2f3c49f1a1a017c69993fb0efe06b495d44f98322011c20e80370c1613e472a878124d218d473b85d70bce50c46638d328c6b1c3c384828d0cc113e6023841d09f2182e22787671dd113e673d80371bd2017c27c45e7806e017c1458cd7091e109427cc80d0f0e0836045820b833636020c8c05f008e1c3438585af0bda17c410685f3041639dc73d8e33006e06447258ee90c1213e4a03833d0dd6138c0d082bc832338cc73d805f0e1e1c34385876709f6113c375833d09f2501c10c8603032113e601b87c10f8a49a49aa8de501fe022c69984c502f63c62157c62703de179c1548241030a019c023870f0e1a290c2e582af1c5a00dc52284f90de2398227ccdcd1cb612de9cf849b8f8a4d5472a42af8a8a0e5c385839d0a960abc22a849b06b212dc31889cf13261b2427e89c6896f377470583a1072e18c443d82cf1d2e0ab44b4449b855e115429e854b0de21bbc31884d71386132c7514447a3ca4c62157c2af1c7e1bc472242af9b924e7c3e2881511090616104804703de326c12085e70c4e290c64782a90e1e1c342e58c8719061c3c38582af030a1b42154c70f0e1a105cabe420980ce00bc0238621049e18d41048c83191e174c2238c93055200040328c6f0eda32ac1a2849b2872113c68094411945126e0238cab0ba617fc386870910b6216493488770936138c367869308ba1b2c653842718e617c45d9449b80fe011c4ba92768553011c2238c930bfe1c34385943710b219fc98f940719560cf41544447808e2df42e9845300da13e4655840d0bfe07b462f814d0e021c2c42d885910be49a433f92f5043a501c21d82a7067a0cfc271858126ea328c24f849b0cda31bc429807724a24dec25b8c6b013a00ec3b78427084a157c29a88370202379438342098c6a011c310824f00ce00bc10487ef08b617f46e484471c7e182c22d80610bfa1c2c42c885f0cfe4bd49aa821d280e10ec153833d09c64dd471d849f1a1201dc9288ccb1aea066c0044447a73e4c2442642098c6a011c310824f00ce00bc0f782091b92017c223939f0cfe2164231884d8bfe182e9bb8c2b1c6d111e716870d0e1638fc42684fb0c321d9c2e686eb089e4bf2104c067005e174c23082091556111c934885b0c4650e47af876d1bb9111e033820908c2174c305935510be50e4223460b806e019c104860b088d2aae23085d30bf6188c42d885924d219fc9cf84479bd2))) (q (ReplayFast.packedGroup 6 0x16d432c80270ec2166401080d70b0e16f400c85c7030a1bf4b1b83bf018e1f8c3f2cf6d01c63ee21f8c3f113bd1f8e326864f12a10fc6326893886d702dc7b6421980ce247206ac58709fd019e0108019089e276404d821919c2276403382452221019e10c8415082e36dc1b5806708a2115c7198c2b19c242940108027266226dc17983f10b0e489406a856f1f4a30840718f5887e3019c228841508ae27641b5821919c238cc20b8db7136e08fc87f8c2b19ca4cc42de85c707e2142c27384e9234240ec0d28ce71fda0c6cb1b83bd13090fc610c8415082e36dc1b5806708a2115c7198c2b19c216f42e389550dfa58dc1e08c2111e202d47ac4219ab060daa0fcc5c30b6a23aa033c44f06d607e43218cb500cd07e60fc83f1089e27641b58245222212ba0fcc9d907e209140fc8bcb048621c420b894b05d6452c87382751e9107e61f889d9048a08640fc83bf242907e600c89d907e2113c1228219053e008404d8ccb03f10dc60688f9684330fc412189d883f30dac1f88417082a45ac4ec8245227e38ac438844f0042006404d823d048605ec87d8219207206947f4831b06e21f9495681f904e2019c8c84219882e1054890834300d20dbc3f1867f04320aac4b78fa087e321c44ec844f082e008400c84151922463c04d817b07e208fc11c8ce521f6448492a8fe9034a40e49a4834327b90fc620a8417192244fc5db90a101e20fc47aa4bb79922105c20a844f06d636dc7168c96936f30ac20443f190e20dac20a84171b6e324471683f1176e26da1f8c8710032113c01089d901361054013850f0a2a26cc4d783f12b1933864388916999721c400c84150836009c4d480c5083e4edc4d74ca382be4a12648c41708ba392c20a8db706d6113c6514bcb8032009c063436b882e0dac665845108ba46aa1b5c9d906d6114412180dd082a105c5e5964886d70dac20a841723190dae6708415082e2764b2488710de6090c11e86f123360374891919d063a01b41b5487199fa32446658415082e2764b24824522820fbc4384c9199de105420b8c911b6e33f468084571c6630acac14c918032113c01089d9013605ec6808cfd19de0fb420a8245048608f437986f110e2250c6828e13192134161f7911921ca450c8a28345063a46ca680c44f19de33f420a84171c5638b4648841519fa105c4ec8ccb048a44fc8b583ef214133f667e845d08a233bc4ec844f082e10541228db71c9632448d54cfd88a2117468083ed082e250c67e917308a233bc22784171c2a324267ec3ed19de114422e8d011286113c20b8cfd07de37bc6484d01882e21c48584cfda15e0fbc8a44cef93b2105c20a8cef19fa0fbc87c82451a02114422b91a29a03105c20a919308ba46d267ec4172176105422890ac99df105c20a964a99d315bc2cc4ce7882a106c9874ce5882a3394228845722dd339620b841522ea11748b54ce1882e1054b234ccb882e10548c6845723290dae98f834525be0daa65fc27118c5019e2da8067194532d64ec8417082a36dc1228056994712c4615944c992f1024648cc2b095d31a60158019082a106c6348146991f1164231845f231d323622884571df9321e35c8b7c98d3135c2b9814096fb105420d95d693b32df422784af13b1275e2c589d696fb105420b8a4513b231a42288459191a2df2637c45d1e0531a64ec8415082e29146348c9116f931a64ec8415082e2914702845f176f30ac8c94b7d985616a2475c56d0cb1114e20b841b2c2d061626887110b8616d45db81850ade1964475864d217d06165db871109a216745be8453183e170c2de8417082a42bc2cb84790cee161c86086f1218a139c0c2496f804225ba229c45312392ede38884d116fa170c2de8bb711d615bc60f8c6913c619dc3338d8a976f1c442688b7d0b8616d432c864d176d31a62e185bd183e19dc20b8021004e30ac85d90d7093e035c7c64bb7a1a6361c6154b7d8b8616d400c8415004e06d46b980c511d6196465b848f0161114e20b8415176e114c6748b7c88a7105c6bc845310e236025becb7d1856105c43888dc9857106420d85910b26154a5becbb7082e114485d4871882e21c461590bb0de6000c85b90b921221a4c22f8ed50486415c18e8b7c98571144438c417082a42b485086f3000642a4855908f0d26181422c8ed3047a41a4036834510e2501a5e5c417082a463422e91ab2c8e1bcc00191af23620c745d9c69316f921c63e1883b10e127664ec8417082a3bec2288f0093b3117c5d949d585fe0f14a414989ac0637ea268c989179613443ea89d489a330ac26889d893af105c20d8c6889a3275c2684c6185da1a3a4ebc98913ae211c3d491f91902123c66649d78ad24782268c56909a2163c2bc89d689a3262420a884709a231844ea49d7882e106c2c7857b0afe275c63489e293b300ac0108019004e1f544ec4989976e0eec2b4802b0042006420a80271312318442391e113b2120c63c89eb816e412a4c4c989176e31bc4f54c77882e1054318809908f926265db85692b2e26242be858f108e1ea48fc9551099e1e82637c9d5077615a47588ea10c9a14bca3b4bb798de2edc20a85910b2635d46b9922498df10548514c6b8c6211e24c4c089131131863d491f923b25542268c7a923f2554426887a09857105420d856b1856136462fc6a70222) (q (ReplayFast.packedGroup 6 0xbc2a2854b0a0241ac1244191842e38a42da8e11071e0e5c201839d03221f0c41d821b0ece3a9c1ac8607068a1bf4005870f0e1a41ac30784e30d9e1a4c75185e30b9622e44c7421b9c5216d470881910f8a20543e192a90f824ab410b838f072e100c1d08e610632086c74d82cf055a22ac5de88b987de366a455c02f1b82115c2288e731cfe3914a128cd119d607f47474837805e2ed400185188633085c714802f1b8215141cb839d0a963a9c1ac84fd068a0e546a1831b1325086e03686091c22086c19e83191b35086e309870d0e161bac271843b08ae000c73f41918e1e1c2c0c88e6100da1e0c9b9931f054e3a6c5e28ea683231d9c7538607068a2e8c10d81911d3516d673985b5048a39fc455845708ba398472292ab19a220dc74d48ab848a39fc2da807508ae39822dac5b51156091473f48ab9c5200bc6e085d50bfe188c42d8859255a19fc97293491a863584452c04510e301c43f1c1a5013516d611c8de289a3002c150829d0146482a1c6c00b07ca095c17f910b27a206e41c68aa7005a529c841439987320e2c198441b802a4d2a033ca8903b6286a015c12f2905006635d94fe801723ac48e84d11156019c45c800b114a23a428b88ef125a106c47e960f005623e2005c8b90016006465a8c6929b216d4af0892d10e20f5c2bf88ab0b8f0bb493645b5875e0ea44c6400b803232d4496887111720f1c00585750e56190c229c2ed2925101e31086fa801722e449688710fc622ac00588e72bc200ae31896248033006435388b91156002c35d86c111ce5784a3088911052478200cc6a70b6a00ac00c85c7080e051ca6c86c4880f22e4455892d190e101c46788c90ab60bb4a594407927224b445c88ab0ab65184448889310521dec4b788e50af215fc203845313412396455858e917322ac268800b117223942888517125a26cc4d789c1027a321c65a857f12f626ec35383b50ab6498c38b4909a3ee388220dc02b0032106c5be86c30281134600584d1121222e428b89ae9213134449681df075a2eb4438c8cf0a2e27d2268c92d03be13442ae81bb12120eb464389d712aa0f5cab988711319242600581df09a2321c4dd48d587520da41fa41858b121d12010c2e507ba5142005c00b030a24cc65480211a1e1d7463b40219212002c0c28933195224b40c2893311aa24fc2ae85bc80170614499892d001632440108d15030a24cc672893f1246242417283dd0cd22254321864d127215d4b104ca38afe39022dec3dd0f31008600583bf249a002c2de8021194534561f082f1248d344e83b90d505663e2a687d1c7001527ee2bf858e930b1d4c40349518afa1ce245dc37328d91f8e03388ba8b871d7464a447b85e6325a20bc2f31e89002e0c284ad00150ede0d883b7082b0f7499144078afe15ec4fd42198786101a013c3c12855002e10c8415082e11e42e185b50cba113c20b841508f6090c06e80270fc6343c8d691970de61bc42ef917d238a003cb18800a804f105420b847b048603742e185b50cba1d7401340cb84ea09bc8a840278032105401394a12392032c4c289511ecd343e2e185b50cba343a688c6511cb1343e3f191c89a1315fc39c4cef87ba19c4068930692a309d44a849c3874233ba45dc9c30a2e22ea4efc3bd26d525761ed85a28fc71f8c4ae865113bd341632c956a9a030f541fb4cfd877e4802678d0a31e6e42fa677c02f053931de63b88d499cf0dcc7504bbb822a0702501c3b7177525564aa8a0299cb15fc49f4c918b8616f4648867699c31d741a64ccba15e13a48024cb58ae6475a654c1df11a9325e1e0840099230614496893293af232426888a4925b23ac4eb892c915707944554c5d87c6317263bc4d1127131763ab94b6925b22ac288892c985720744244c21aa76211a60fc55d03be3eba5e5c6bb0eba36ca5dbc6c11d3929ee110824893f30764aae49ef879e07524f1cea10c9a223c40e849493b30f2419a49cb85fe0f9c65449b7875e48a220dc415083615c426c49a9a456070a4c2d19f091e3d9a4b7c3af18b925861ef835692ab134447e494ba15a13347eb4943a3f237b248ec1851265245e1f38a7a91e31d8c37c48eb80ce31dc48e48e780ce272c4dd887113de145c63b88c890e3105c20a841b0d824d8467884dd0a6e23e4088813723be23243d3851123ee27e44eb84fd14061b1c3f2c57f15b510662a3859887e30fc475780e71e3d0fc607680e31d6d03ce1f880ed01e63d321f8ceed01e23ab21b5c0e301ce3ab20fcceb501da3c720c2c2190c62019c48e81f90b8616d420b8019082a009c23c84190cb206144d489bb0c9a02c41f8870b183e30ac2b780c506d623921f8c0b10b8616f433b89c10cce47547418c2a830b170c2da865905da1f940c2887107e2524a438c3af05da199c7f28922830b280c4f183af030a159432684831d423fcc0ee888f12c223f440e94d30f451f9649c870b030a250c60f8c2b0ade1f9220ccdd3127e199c2e18415082e11e42de8dd30cee15b438481f90042106420d802710e2250c2a98c2b0af2035c7de891707ae239c39a94a1113a190c43480eb0d1921c686b8d8918551016326949283f31d84202856d0ade07e43f2c021004e035c49c8019004e03140c287e50c9a248a202c7610b3216242c385bd0b8e21c41e1840507be52e2438c9390b86) (ReplayFast.packedGroup 6 0x4a8c2908e148a0f00bc6d08e071c162ecc6f541958a9614f426b8397071e10045f38397071e10045f185450a964a8c27e850b17d10646384805d0de616d41cb838f0802151429e870b0a961bc428087630b2e064426b8507032a2f8c5f4850b17cd06560e586010329141e2a585450a020e741cb835b1bce352c2838e0a832b00bc1d0838f05d2065414e8b8e8c03152c379853d09ae00bc1d0838f0e0e065414e82e91712142c5c641958e1e1c242f086588323072ca12819519a206445c78b8705da1c1a2dac6f3098e011437888710de615142a58501039608f42a585450a020e741cb835b0b6a0e3c200802f0c2218046b28d471b3a44141f79015181d18462a585450a020e741cb835b1a9a371c713834f09d60bb460746018a961514280831d1b1e35746ed8e9f07de0d0c2758c0e8b6b00bc6f38da1063a381a283c34709d62f72263c02f098e368c6dd831f1a39131e980831d0642349a22dc5e10cb5064601781911b42331413a8dfc86330d1c6ee42138c4e4f5a039c02f1b7a0c6c6a04047808e0c64039802f073a0e3c1988df71c360e5c6c0840107de2c92039c319042600bc1248db11c3637dc1c783970e1201146c0840100e61a2c22d826504e2197c73b445b9b0237dc1f784c70a0e065422d8e328a0f360429e8b8701d648643da8d0c898f37dc0788cd680e737dc70d8d8107de0e5c1c7840100e600bc6d883a11f76335c14d826f15fd0c660178e1b04920c6471984c708b711449b78e4a863300bc6d8831d063639ec9078d32842700bc12840478426131c64d8047182e0c646c042138426116c11c802f1b62386c6e892ef002a01140248d331c660c6c5ce87b30f7219fc97a92a90a0e1e2c2da8e7d068a264a2dac4e30ece392c22893188a0f37441cb839d067a0d647c187671c95116e0178db11c3601741c7839d1aaa116c18683330662483c71982390bbe01046e8806903fe1ecc33f931f0dda39f222dcd55042600bc6d88e1b08b60c7418d8e7b1a66483c0228e330472374404d80751c9611447c3445b842608e46aa8e1b072e0e741ab8dd1068629340c38d80842700bc6d88e1b071e0e7422d835f1cf2084c28383330662483c0d282391c6635546e885df0082180c9c193d884270d7c73c802f1b62386c38783970e120e7418e831b1cf634cc90781a51c6608e46aa83571ba20d0c30193d90f824ab46318265042639dc3278b408a0f14f4385854b0b6a069469985071c66136426685e78cce300a2dace1b072e0e746aa823906ae37441a18b2288b7392c0178db11c360e3c29e839d0a96116c0d283311a660c6c2838e3309b211442668bf08a0f01240cd445b9c9636040178db11c360e3c2a28397073a152c6aa84ff03521a2c2748451047238cc1ab8dd1241e0d0c1998e7b063a2f7218cc0e701da343466b831910f9100e030845924e10c662d7938c845717ec365421b805e17542e88dba833714f42a59220832300bc0cd81911b69066e138826f19b9065601783a1071e0a6c88689c2832309cc65e418b8cd6199c5e9417f8c024a4202ec02f1b8238a40c88caf02fe086c1158e7f0baa062c0ca8e610ece3584231805d1486037c9aa8de310be4cd431182510bf20afc74d4195805e066c6e0418b805e37041158e7f0baa086c0bf8e29032232bc75385fb06324dbc730845b0d3a45fc0bd818b032a21646b08d4325ea040c7718698863308ac0178191049908ae11586f9001608ac7538191195e38a40d0802f1b8200d4387870d0bc60c642e582a90c2239846958de2863308ac7538191195e38a40d0821b005e37040f88de3068a3e3c4c8831b08be350c9078e448457002c714802f1b821c3c386838f073a183431686ef0006172c7518333044f0c744bf421b8456086c1138e611b0a0e5c1ce8c890ece1bf2115c21b03e2089c730820d1c5200bc6e08191195e00d42f185e51d463914a0a87bb101637a2113c00b043607c40c88e29005e370438783a10e1a0e3c1ce82271cfe18442e585e30bca1784aec823b1d462e4c7478e11053a0c741388b88844f00bc6e08191195e38a40cdc69d0336366a10dc33d1c5200bc6e08191195e0e5c1ce8de306b20d5c3b3821a82ff38a40178dc1032232bc1cb839d02fe0cf41138de306ae01fc10dce611f06086c3e24227844e05fe7148191195e1c3c38685450a9605fc040807d1cc235840c583191d4e141c1a384f3182608ac5c9845b0c02179473f431981023984657802f1b821c3c386861b0c0218b434e8e7e82ff002c02c801f1c521c3c2a783a30a8a14f46f1817f1d4e0c64730807f25f6358431686ff0bde0d0c73f8dad1c890c660bf8ea71bc638a4387870b0c120c643e2878327b20a9c6b080771a2e0acc5e28e9a863338a40178dc1032232bc10dd3551ca105fe71481911bc6016498f87c5102a0d1410d817f1cc1086e4428cae82ff378c1d0839700f6345c1af817f1d35064671483a10a8a0e5c1ce854b0b6a38440c8806f00e601d40388d17059a378c7308d6106ae0aac1a188371d4e141c2798bb8832306446f1936f1cc2179c00581f10e1e1c3422b84511cfe391430885e50b95064671485b50322358410d8e6110963e1c3e092ad1155086e0058d611c520d0c1cb839d042e0d5c387870d0436186418c80030c5a26442e54319842e00bc124421b842e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xbc387870d071e1514385839d0a96175407685ef241e172c19885f70c36188c27e885b255a01cc5fb8bf303fe08a401e8bdb0d923502039c00b008e175400381570e1a1c3c0f8805d01da17bc2e585f70c46217494a885925ea216c9568709005e0e741c7920f06621b14262854b0a8a186c27e86a70e1601cc0ae938509ce00046268c4b0a3a021c112855b2c222f1c484888682bb385418d8d2c80e701cc71340ed8016011c003805d03e21884387870d01da17ac42685ca81db011c2ea800702ae18840768e1f1c9e3a1c2fe917f063a216c42c92ad25ea1bec0ff82870002356421d84e3041503b602385d5000e01740ab815d01da131c2fe917f00a6216442f92f526aa0a1c157831d1ca23574653807d0fc50576017839d071e0ccc02385d5000e055c0ae81fb17124ab44e1885b041245fc368415d82ae1c243278bf480bb055c003804700ba05740bf87e7055e17540a78195037a1fbc72b819b00821754386870924d24ab44378df118c607fc262830d0d8a17a43288e4e837b175438685450e12152c6498ca71c9a45fc186885b24d24ab44378df118c6131436285e90dda327c27e8cab0ca6139c6254195832a19b20cdc85b19761bb472d419580c6053c2ea870d0e1217f4726917f061a216c42c926925ea21bc14384c5032a34fc36282390bd2187a0cac4f90323040c0d28045101d05fe017868b1ac905769b7800682af001c0238157008e001c231845726de324c7238cd11c9e1b4410486891bdd055e9b78802800f011c310802f000e093206fc57f24c501561b189588073407427f4007808e0174384870b007201542ea8007114a1bb406f8ddd1b8e347c2fd92e503321b2c3dc92ad24aa372494a885b07da01242f786230ec64c2c22b858d098a37340bf851e81bf001c45285ff01be05746b8868b14be215470c40df873a0e5c00388a5005e0e3c19886ed06b2015406f8191032a066c22b8d311a5a33441af815683371a2c68d41958bfe1c3429e87090a9634a426c845d1b5a495c3628c150bd2193469b4191868a1bb46a040df8bfe1754972819906361b2c3dc92ad2552216c1b69439068a115c3768e5b1ce238fc668835f112d001e02a80071b8e35240c780df1a3e483c6e4845d0eed037e972831b0f724aa41b686ed0631001e02a80071a9a037c69386ed1066389a0aecd270d96384a06fd20f1c2611741574007800e037c68c920f1a9e117427c40dfa5ca066418d87b925520db437683451abd001e2ea85450a96063c1a18069269236b406f87c10f86115c956934325ca1bb42808007241e485c69640079c7e13ac0034055805e36742ff8da30a9e151429e87090e16152c02a8d47114a34740cc86cb1b4e01242f7930b098a1bb46de834502ba1f0c7c194071b52019467c94411b721a0c6da8cd101b90576954929506de0fb43b1858d02ba147c6d4817f89c6121202ac5ff005e0d0c0348dad1b4e483c68e93470dda13ac6de4039808e00bc2a785450a7a152c10d80391b46367402a84c7114a351c1a180691b5a037c6d3845701ba36a41af8cd11b721a0c6da4055805e368c6ce80551a8e063c1a1937c80ab00bc6dd839d071e0ccc310854f0a8a14f42a588a509b634742678bf108ae1bec3b38da88073011c3108055114a131c0bf86fb0ece00e46ed84cf1a3d05fe29e854b073a229426d84c7005e0e3c199862117e2578c0bf4039808e17fc02a821b005e0e741c783330e021c24385817f28722fdc5fa885b10b24ab433f81ff03f600e41dc864f0002087410f94a904aa19a41a587c882ff200c02492ef034a066a02ac04700aa01d4310879f0df5015602380550d1635e46b88d671f0e351202ac5450a9613fc1cb839d06ae00bc1c7833314be201402a8457033e395c6e68d51037a0d0c2858bdc80ab115c0764047808e0644122805481db395c18e8e1480c30184327864d171501865fe865117210156023805d0322015411d80610de6329a030cc83005e31fc645870f0e1a0e3c1cb839d0d4e0c7419980610de232aa030c00b0d8e0d141ac897704250156023819100ba08ec017805502fe03b40308dba82ff00bc6ce8da307420e5c1ce845f08b203746d38dab27fe0d7c2f286f1055233e416b8db906b236f4159834512c501860178d9d00be368c2a785450a7a152c9f48da70bca01846d493b50de236f2030c02f1b3a368c1cb839d0de20aa41ac8dbd068a264202ac0470322017411d803500aa03b437884b700c2389c0bf8ddc80c300d403086f1096e183c017839d071e0ccc0ca81a107de0c747c744b79c4a376c25b8e9e87df376c18e814f12fe37242f282a8832b00d47128dc700be06543c086290115065600585dd0e1e1c343849269255a4dc49798e1304ca179422d85cb1c3e193c4e44061806a018470a8dc71ae2067415e84e70de2389a030c03500c2395c6e6817fa82a4c3472a4061806a018472887810efe4ab497a9415270a1bc474f40ed808e1bcc02e4055808e05fc5228055284a11646bc80ed199d05fe023862d0e1a183c387817e8323011c0c8870d0e1e002cac282128323011c02e802f071e0e740c886f30665064602e8047032201c4379853d0a9606542f2804926161f8c26d41958de201c437985b50a9614f426b81950a0e14142908e2507de363a282c5051c2514862658bf108a2) (q (ReplayFast.packedGroup 6 0x58b23c6c8d1002e00a449281490f1920de485875b03e2005c01488d110aa215c1c391cd124a052408c883712260d8c48783e5106624a4482893b0b8a16fc00f91dd1232112c34084390ce23fc241bc75b0ada0f7c8b0883690af215c1e194c690af244c1b1890f03ba07d43ad856d0e1207cc2cc80730a8e56ea42ac75b06da532c4878363122520de2df8017003e00a42e481790dd606a4ac08148906705a49c3480f8abe120ca1048098eb615b400b80290d7254140a0835290071d6ca2d47e38d7247fa155c2731216234445381d7114e044c014801704e605041558fc88f3f162cad5478d82323f9a3c5c78b06ca0d8c45a478b91620d9c4bc42ab84e6242c1b288a684e7005c01481f503de0ccc19886c10285087e0f8801f005207d43f140fb8baa087ca1c407383e2005c00f81f503de0aac35380730f160d641ab80fb06660cdc1de81a504e6026a10fc21f10b6000495340fb81f6242a3c5c0fb05561a9c0f795f112151cc60da8709079e48c207dc01f004a035c0fa81f105561e2c1f283590dba07cc0f883e505ae199416682f300e60b640fa83590d8e020c401891312760f5c398878d01f51e2e0f795af0f160344482478b9ef60c747ba40738556200c0f781f1048e0b6412686a7002e07d401286310f160bdc15383e51a0e0d643b386c70dc61bc436e8809018636cc3cf85b7271a01ca404c1f103de3cac7968f311d523cd40d08fb08f1707c400b81f503de009419e83df06b20d5c3788767069a0f040618f2b1e5a3cc47548f35063a06848d942ab83e207bc3c583df07ca203c155878b07be0f940f8880906ba1bbc4194809906e005c00f809b02f60cf4401878b070e16fc0fa81ef034a05a4198844b101221347988f211e6a3cac18d91b2909b005c01280c6901307c40f7906720a220247e248378f160f7c1f2863110670bdc99d480f85ee091a404c31b12151e2e155880303e2005c0f981f5004a0cf41ac83570f16030c65c8cb7074a3cc40f78f2b002e1bbc0ac8f390f2e3c8419681a50f9d1e5e18d92e503324b3a3c5c1f103ea0d5c1ac88030b6e005c0f9801f0b92009419e81b50dde05643c582b3074a0f3c36285730f2e031c0e7479f939227344d194d513891e5e26281f1002e007c0e481a509aa3cb479c809b1e6617fc22787971b591e2e012853d071e4eb2155c803002e07cc00f81f503de009479f8d8d2136363c82f80c30f160bf43cf908905560e940e48fd3063625141738978855707c483a83e52b5e0aac7c4479f802e00944018f3f0186363c3c58d8d10120f3c3cf92309013009400b801f10063cfc06182fd1b1e1e2c84d82f703de417c6c78d8d0b8a16dc0f981f507ca0e9432d81c9219e3f4c18d8805928a193c4c542abab660aac4b2478b836a1e2a401c8ff0172247a3f3c7e711fd1fbe0708ede8fcf241451f893a8fc70d5c3f0d18306b11ede04c87b68f6b063c7614273803e00a40fa86310dc64cec17b81711a0d09be139905b04de4212139c27504e6414a3cfc3e505ed1e2e1ef83c124611dde06b83e505ad152636192f881f303e42a4858e8e03323477c46d18036004406246cb976e10cc62d433585fe0cd235ad1850d891ace1ea82db2495129e2c08439094d19b608183fa8c8f0b6c97b46298eaa172a311c5870eb6166230fc3af28fa0fda30dc1110f525542309c58f18561242308c3d703b20ea42b495728c0315d4a508db306de3aca2fdc6432c4117362c4856d0e92052c3a545cb8ade52622dac03500be3a64a034521a82a1a4c3d988770d9d141e2c4867c868f0d1c1a1911a8a0b40941a2901889f3247c7528934812b0254047802c896f028c025800a891316e417f85bb0b5e066a1f7c2e7274e54321b7c3cd09761c94935865502ad052e309926b0c6e052a1b6c6dd19f506fe0898369274e06fa1afc6dd0df903d62c380f486ab161c25c885686a743f4868434b809e4ef48bd85ef0e55029e31c80a70911002e0058808824f002c0934319801647f217ec00b2a610ae600593928567002ca0b42af80161aca154c00b0d69097e0059288845f002c3f0422980160ae210dc00b04bd085e00594be8427002c6b54209801632120fdc00b18e906f60058cec8337002c1174195801639aa0bfc00b24f9057600593248297002c0a541578016172a016c00b005905362ff805f0baa00d40a6940702ae022c1b293cb2871055e2ea937e829b17fc2ea843481db162c36d874480e701cc76a84511da501ce22f845921410176024842e808f0bcc3b14007800e4dbc0234059805e3592023c00b00ba055c00381f1008e1884017870f0a9e1c342a2853d0a9601cc6d485fd01da05340ae861b0b96218c2e684c722fe216497a82870d3210ec6a38c7f00b20d544b6415d8016152c2a7802f0a8a14f46d480ed03e21c3c386870b09fa313437d85ef2622172c6dc822518e1053600380730a96153c01785450a7a36a4076804700ba055c310838f073a053436384fd17e6584c37d414d8016001c039854b0a9e00bc2a2853d1b5203b402385fd081e01740ab81f1042e1c3c386838f0e121c2c1ce8dbd0c36172c43185cd0bd60ccc8bf8db512fa2fd45fb8bf310b2161427f86e3029a4ccc5ed956b07b62e241a9864705fa2142076c02f09c6139c2748dbd0416351a039c00b008e001c02e815703e2) (ReplayFast.packedGroup 6 0x196c47f893b120a0b7c3bb4681855624ba09fc6a70eba36cc0798c0907c20f7c1f183d111fe24ec48587050762247c492890f120a234489782fb04aa04fa079c0f3071e1002079c1f303ea03cc1e183a50a7e17ec02b40f388020e9c1de83c101e6256c4a2840911ae07bc3b0875712ae257c0ef857f0ad22224b0040f381e6193c49a445b8c9e2672079c057246203cc99d83c1002e009406183bd0b8a116c0f78f3b212e102482d826f0de6251418e90ce81e7015c91883c1002e009406183bd05561a043c680f322a24cec23b84b08f1b17142db865a8d03015c91883bd07820aac00b8025018617142db865b01e212b47b1436b83e607d41df95e52bbe0e92155c36b01ea16dc2e4878d05561b143f086811162231c45f86a92b0a0b6417982f5115e22b412a8de111791f863b08017003e529404d46818f1a0dac07a81750b6e172415586c5002e00a40a3876108121bfc1228611832606740cf8ebe855703d43b0836b0b7e17242b58b2710860aac92c87e10dd50aae1b58029003e03d43b08b2702e205d400b809b0556050445385a9832606740c48eba85570dac00b801f013605d407a868b0ec22c9c2df92770b6e16849c685a882eb03d41b587e102ea005c01280f505560f04061802906d6050400f81ef02de46fc45895371e563c8418d8f30855703d43b0836b002e007c014834d0c2205040b791bf055518460ba80250ade4eb20bac0f50ec20dac00f8029077e0d34308856f22c223b40ba8589003e16fc93b85c5238e1a042e486eb03e2513422787e720e6402c85a8f8721311f9e4ba818a8c2303d41df878d07e717142db81f303de0ad432c82a286c3223c44981d30ef63a541be83f2843f0dac45340f5851e1d541b585b7002e48143f3821f2636244c1b0933710de03d48bd421f92260dac1478755240a1f9c30883610b0e0dac2e28017003e00a401280c5018e45542b783cb07f6051c96484b90dda1404941821f072e3eda1b0c36112151f9e45888b52b9e232a373c9a503c622f2308c28f0eaa4e8c00f802501ae07c40f987e70c221e8c27082f7070e0b5a308c7e7003e009406b828f0eaa0dac3c685bf0b6e005c01485c902820a6441c86e72a420914430933f0d8a20244b486108dcf0dac14c8029002e050414787550f1a007c2c988e92a3205c48df88b1118e228c37388bc90730dac14c8029002e050400f828f0eaa026c47484dd0de605623f3c78d0b8a16dc0f787e70cb20a7a3f3c1f1003e009406b828f0eaa4e8c16887e6851f07c40f9801f004a215c476858901ae4e8c14787a309c20e1c16b87e6851f167442b8017004a031c1e5828f284a4c1437f428f8f1a23bc42b88ed0b1215140da8017004a0dac2b79161018e07d4455828304ca1674255844f0b8a16dc32c84c52746007c2df927701ae00a40b888390c62113c17783eb067a0a3c47b8065234e36b48e8428f9ee63ee47da828f1f3d20e60f881ef21c220e489248f7893e01948c98dad236923be42b856f004a0dac00b8029028e3f6c1fd83cb018d23b62b79161036a0dac00b80290b9243440a38fdb09860fec1c783cb1efe154a42bc36b0f1a0a6442b88ed1162231c45a88cb076a2eb2476c85706d60a64474801f0052005c0a08b2702e246fa475c65928a523a6014836b002e05043c685b70b921b14404861122f625a2308c9ab0c22260a42bc8570b3922e606b952090130dac40488be8e8b17142df874490af162486885b70b921e3436294a509551d163a488570e89225e473891290ab3a8448f46b5a0c6427c18d885486d71ad40f788b9075e0dac0ee890b11121fe4adb8363112e218c91148898f5247e441f888920a90dae35a88b906d61e341d788d10ade22ac42182d905de241448f948d127522ae2e285b7079613e632c95e486d71ad43c692f106d64cec31084f88eef19a4327915c89f30bb427c474383e207bc039908d20f6419482986f30de24224707908a86d70dac17b87430eaa1e3435a893511fe53a449d474383e207cc00f8029004a1d0c12281ab035a22ac421916102f24e8c3bb47438f1a17142df85b703e207cc00f85c9004a1bfc37e86c50ad62c9c86888430e861ddc37548e783ba234235ac91306d71e342db85c90ec2444499882f306d6091437f86b50b121f9a472c9350c9e23fa467c8f70c9e235a1b5c761266207c400f802903ea05640d581ad0c6222ac8b0817900e60f7c345800306b107e61b581f89193193c33491d49157005c01488aa91731e3449a48ab8ad615bc0a448978b6e005c01487550b12210c2e5836d21a24c6c4cb8149129521c62b588428fc307c400f802903ea0f7c3f0887085570aac45946e78b8a16dc00b80250c9a02dc06286591ea23c8c18f86e690ef07c400b801f03de4f1499d487183e207d44b0461193da23b430889f081eb161c00f802928be58ec07a486f8b7e007c96243619252218c1d4836907ea1fdc8fb817b03e224ec1a88583258e243c56d89050d8e0f941b0486387ae24ea42bc3e90cf51df66f6877d11a9215618e9234906f15ac2ca48098f1a22c4463959711451e363ad856d03e2007c012878d079e528432188430b3215e406b8d392746385c16884091276241464e89128f1b1e343ad856d22c2202445389250a1a24a23c6c75b121620dc2ce80170f1a309435c8d77035e))) (q (ReplayFast.packedGroup 6 0x7c483c86030b7e17241f9833d0dd61cf4226946a87e70fcc3a186e312c51d0e07d81f120f2180c15383e907ca08c486d844d201e1cf41a1890e8e7b03ec33285c50b6e02f4475444d89c613ec85d806d0f061f1440a843b0006115c866423183e21b1c11883e501f6199c4cf43f383e20dac83c85bf003e00a42e4890507ca05e4375900f21b60d3c48742718afe3ac207dc27121ae03141c380fb07fa03cc45583f281f709c40f89073018a0e1c07d83e907ce1cf486a844d068a4262226c0c507a2263c4b1899d05c60ebc1fb87f923f23a844ca40fb8ec60aac07d80f511c21d0c4dc40fb855615bc1fd830d03de41740f8907303ea426419986f30dda432486a834501f6113c22e920f214d09c6138874127450c262e285bf07c60c22138c44d018a0e1c2e285b709f207bc831908d018a17142db865b01e6434c1388731829e2522226c5c50b7e0b0c33d436b87d2241215ac36b01e50316451844d0e26116c17680c524b602bc39888af075603143988713056a23fc0ac955e915f0f441fb87f70ffa47dc3c8956d120a55041f4893a8eef15743bb83d30afa49b2062c8d111460314226871310ee15741d688af2c7e0712457c0b7123d228e2268912818b1c4c226887704a623cc4da80c515ea1d3c4fe487797a207a4a8342b5a4b617142db82b5142a1972226c713089a1cc449783e107c60f442ba893b120a15fc33482e50bf62252431c863125d1136226870910de0bcc079486f87c20bc41b5444d8e2624bc4318e3107a20f8c226486383be234242ac57f00410ad6a5082b4900b0bb417289648ef30b740688c1e8eef237c05a89468e8b0ecc63c468187ae0f544b940c5802e00940628680837f0eb40df471382a60aaa340c1f303de0b643408713079a0a6a340c1f303de0f0c14d80f287d752444de415987fa0f4422d83eb07ca0f9c0ac892f089b241449d88d10aba1e620acc76303e2005c01492d129b21aec22686ed0de6051c1ae81a502b10fae16c83fd08b60bbc1f5874f1226241449a83af2516186e3fc91f910a9116e48981e9125d09ce1d683f70ff21ea40e2855d125d09be46d866911f5089e07a8912827f0b6493640f58c36089c46883ed01ea09cc1c3868103b204fc1d682ed04de1d543a2426f85aa1d1209fc8d10d0207641f680f50c3609cc1e28387044e07bc09f82d504de257c176845a84df234434081d91d1504fe1f680f50eaa04fc431826e8d03229c30dc1f1044e20cc47388d107da03d42c3861b0fc20eb41f68681070e0f1409f826f0e8b47b450046818e8624d2137c1ef08b609ba30dc7550db61d1220cc75505a90cb61e28742844f234411387550b122cdc49a832d19921f842b483ed01ea09cc1e28017005207bc38990d102864e6419b432d844e1d542c488d1126a186c1f680f50052007c59b81790e1610641e281dd0e260fb407a83c503e206ac0d4832d0dfe091483d8fff20ca0d0c3404419a46214fc20c461b87da03d41c381dd0e8504fe0f881f305b204fc9d182ce88b715a4a5994d70d4e1fe430d8336844f089c49d426f8ad2588c22d8742844f234449a81dd07ae0fb407a81f103ea07bc3a18387078a09bc3538337022255443d387b123ee224c666877706b2089c67f89288eef1b1c3998583125109be1f680f50e860f142b494b30f4222443bc8c8105b217142db81ef0cb609bc47f474383ea07bc1998c5f0661116e1e2895e86af1abc1fc43478ab64782118d54321b5089e22d8946829f03cc2db81f1002e007c0fa81ef004a21dc0bd933b2b0a18c43898227061a316c985823105fa57c419b81a506ae1a041a386f1017a000c87a9167029e451a340c017004a030c46f886f2a92251a118c1f103de1bcc377911d21ea44f48b49147068a177c0209410844f03cc99d871301ea1a0411386f304611a063788231a11a07a4129422781e603d443b933b0e2656140f88227034a0d741a3899903d21d0a113c22701e603d499d87130c6207bca6c86810ec61fac118880511460d8c3bb48a383d2261a402c5c50b6e196c0f791391fba438c89b83211009089e07980f526761c4c31881ef10ae089c08886810de21cdc118486f83ba237a340c6810df1215e37987372119089e079933b0e2618c40f788570de202f400190f5044e459a42bc0f301ea21dc99d87132b0a07c442b81a506ba0d1c46f81dd0e85215e39b8fc690731bcc99d4231a0a642248458fc70bba1a4c2678321159208c23bec1ef1fba44e483d90e303260c84458437b8efa0dec5d8480985f62ec23f5c1f103ea0f9c1ac47e78ab651823f0c3d3121d1e3638282550cd254a23c5c57513dd1dde4a385c50b6e07bc32d845b22be43b418e91368e270bb417589488d0303cc0f780bd000625fc4d18ff905da43d2338c78b12ee263c1b488b28a0b0ee4758413f827e25041748964827f0b7c171894881e707d40f780f3070e04fc19990e926750d1e33883470a0a40821a3c34f068e445a338d13b068e409209fc671027e03cc1f088ff120a0b7c155892f2676156c310864f0e2519c6a438934827f04fc49a87770d02156c38180f307c20f7c1f183d103e207bc47f890b1276243c48283b90afe0bec12a878d110e1c64338873511321d946df82711c191e368fb87eb0e6a38341568dde8eef04fc07983e107c617142df85b70816) (q (ReplayFast.packedGroup 6 0x3a4521848c806b00c4855823720c208ec845823d1dba022c85c80ef1e8200dc2ec8c63001e09949e788df0069022e11e8edd04760284845406d806242ac11e8edd213a08ec845823720c22e743dd935501d23e2c06c84550bd900d60d78f8a806300c476e8035219601b411e907680db00d486580311dba00f612282432116018c830403580623b7424f803c806745fc85c403180da432c0a6900d006242e403f92b8806300cc03690cb006a418484e814d201a08dc83b8103034207bc22c808b1f1601dc25b8f410062002415e877f09c619fc69e408b806a418403690cb01d2022a0a6c06d219600d4830909d029a42e44b5823720ed0536019806d2196014c9fa403580da432c01a90b908ce507483b814d03fa4a8a0a6c06d0686432a01ac03300da432c84e803521b2483c23890c4806b177401a8e51063a50b2036c06d21720534830869d0367068484e414d829a06cc83b414d807a113c84e8465029a422c83084f109de3d04145883527de375c06444f18bfe00f4227803326aa217c95b863321b113be018844f1ca9119623282d90c42020c127448da01a12dc7c5446583660b64310826d810609420d9c26d211601b40f8909d036642e42fe803d089e1194806860b098a4fba232c033096e0872136c06d217242740d0869d04664182036c26d007b1884019920f0df500ce84e8465217200f4865806d1dba118c019908b1faa1234830814d27721e5c83b85f9067a435415f8448891b119485c8d03218911967ea806d1dba00f486584630066422c21b85fd213a06b42f693b90efe418433f92f50d32138c4ba823320ee4f4c7c1406d80da41842328033211600f48658fd5047241dc9dd909c88cb00f486584572172431466888a311b6003a036c033047e422a019c033093e13bc2199060806712347c5803d006642e486590c500da1192019cedd09e23f54019803d129a432a278c03d219613bc830868721aa17cc2e885cf21b2003c31b86590e3a436a232c46510f913be2468f8b007a13bc76e806320ee432c07786871e82435405187e889df432c2458cd12189123624680e91dba127e23990c4891b00f486580e51e824434245c689001d01b630a806c807b122c845803d1f164314a1280e51e81122e24582451db9122e01e8343a18a3e2ca1280e11e8106be24f90d4807b3f5401e807700de01ec03c900d1dba42e46799076807b4ae401e90b881170904845403d807a41841218edd046e41dc7ea81970066017c46c82bd08b24034271808b0efe19fc3c191711f0500f67ea803d20ee08ec84590c5284a3d04077823d1db900f606c80632116091476e803d218a50947a0819708b2017c0458ce30efe003c9bd8013035d07f6031908b048a3b7401a807700f6403446c90b880db1a1c86a406380c642e40368edd00ea431445190d5254a1a1c865406d80da07f486540a181d202847c5406d80c642e4344806d0d0e003c1538cad21a909b623290c483fb07f410ec0e91f1507f603180d9a17202869ff90c480db259c33f84f080c7018c03684591db901b6031806d08a242aa036d0c50142182403681fc80c70284304806d01b23b748628063215607f66689425001e3d040fe87b30cfe0b9410e406381b23b7421b834300c6427206cd0c501b206ce0778f4081b300d405094252156177c06c87b301d217649798f8b001e099446f40d98c1201b433f821d03660a9c06d8f8a8143432c27780d91dba03bc05040d9a19613bc3438d911b26431406c940b0f661eec344867f25ea202c00791f5263233442c090ab04da1274246848b28b212cca1e44ef88ae432a06cd0cb08ae02867a085d50c1201b46c88d9309de3b7401a84f10cfe21b44b38f8b054e028c06c8077201a2aac050808a89e300d42ea87b305d64bca277c5d525b6111e33f93e723ea3e2a031c44700c63f52223c60900da06443e08811280e17c498c4343a17240342ef8d911b26427442583430f82111c93492ad09de13c424e8df1197e4f7c40748dfa0e2197ca8e80c891b71a0c86a48d78ba608fc11c909d20c241dca7d8063286e40347ea819110b5232e0cb818d1faa12dc80648c78df2000c37f48bf879e57aa45ec3b905d2511c38c48b58b161b6c3a783e90e9122c62c588b08197032c7a5447b87c211ea459c45919190d461b28350916305a4ad147eb8dba1faa3f1c5710fc522be1ef92d491570f244e742018bbe0802435c3ad10d5085e1c9821686db1d541b6420d83e20832451c46d25950c561d8831484eb09d48f3482b8e12552a296c2df0a592016382952883370f940cd42a987ca0aa219cd52f06710c661e3831887370e6c62747db8bc2315210bc3a1042d1d0e35c947a8b9b1d3c8e644f987c61d5c16a44a587aa149c29484a50fb620ac1ba9126889b1d442e64175818a0b940ba844d05b222ac11387431209089e113845a82eb11340ba80c50b8a16dc16c83bf09f11f160f981f50e160f8c1d2467b8e1256ea0bac805089a0bb43e281f303de0b6406289b90cf657948f783cb11c23a042b4884702ea47844da47c5889a1d0e0f88d1510de1c2c9d1473d87d20e92398c3cb2bca19ee2e285b7018a1962226c2d901e61cc21f9c2a70b8a16fc1b5c67b0cd6435a118d09f07e6436c0f89079068a08c41f2890484630fcc86d836b0462258a1f9c0fb06d6) (ReplayFast.packedGroup 6 0x5d2043c01f03e607bc9d780f280e70f3c2e6406d8e2603d2031c7130556537c07a405f84aa4ba202dd19f23821184784404787721f743299400807f0ebc01ec55b006f193c97f403381ea23844a48e8b137100961ee855b0f31007e00f80c51269007e062803d006e007c0198025007e1d8c15580f5065a238201fc025006600dc01f87eb018a23442b480f5075e0b640f981ef0fc2187c1fb82730c861fe405782a3078a2224485403f807a244a012c03d1226031401e8037003e00fc1e581b500660b640fa81ef075e0094023868105560fdc6eb87f9066647e43538ea1271615844e84047875e1c2c91883d10c360fda01fc3cb036a1d8c3858159246100ce01e803303ba078c468845b240a537c10f4033803e00dc01e80c50b8a16dc0128965007e19644d280330c9a1594057943b137a1d5422d403f807a225a012c2ef006d007e01b803d018a007c01280f5112e17142df82ef06d62592012c87703de366c6cb85bf0b6e17240fa88d107e608c415c86b51215007e062803d006e17142db81b50796196400f8253004a07a41f9823128b900964d2864d00b5007e2db85c50cb2005c0f9801f004a0aaca6f803f0c9a1b9c1f9806c807f48148694037807a031417b803f008e017c03189490c9e16dc2e2865b21a60a3c01b920480c70a9c00b81f3003e0094031864f051e00dc45681e300db08c46cd82b280c716dc2e2865b21a6078c1478037114d017e023803d018a16dc2e2865b04a6018c1d781e900e6434c327805e80c72524327805b88b6434a023c03f007a0bdc06285b70b8a196c02d804712261c2c0da83e924620e9c3f5805f0c9e018c1e9899903d215f466d40638c9e1c2c0da83e9246207cc012801f002e0acc16c845b074e1c0c0f7905b1b060fdc30f87f90ab647e44c38715062a0c841348fcf03923cea02fc957128e156c0f483d30afa171a02dc03f05b2005c00f802500b6017c155875505fa00dc6eb895f0d4e22b44a983d703c615849c5405f80b600fc01e864f075e005c00f802505560f1c17e803709c21a9c0578715272a224c1be877b240a589a02dc03f007a0b6400b801f004a2524327875505560f1c17e84e10d4e02bc9ca837d07d500fe01e82f7018a0b6400b8025018600fc02d80f51292238432780b5107a223c0e9888b06fa1d541f5405b808e21dc3f5805b12923a2c470405b875e23442b48e8b12ae251c1e9857d027d00fe16c805b075e03d401f405b8b6e171432d894911c2193c05a8f6c807f16dc2e2865b04a621dc03990d31e86193c4678777129100f6062803d077e0f041ff82f30b6e171432d8017004a030c2df85c9057623947dc8f6d01c6434a01ec0c50b8a16fc2db803d05e600fc3e292310cf20bd432d89051276277447f403f818a17142db803f01620bd432d403f8c9e0bd447f403d8b6e17141f083e306120ff406282f50cb624ec48288c911fd00ee3348fbc806f2134a5e403383e607bc1e582a28063081cab5400f9f1a1fbc7a1400b98b231e457b40098016432c01890ab08ba00cc0048031001611f404340098076422c01890ab00663b7401b800b219600242ff85f920ee435484e8cb3034208cc007906127023e2c02d8c67007a1e02004c0312156002c86585d3086a00cc76e803f1f1601ec02f80631e8206cc00440638076422c0198edd0016432c6fa92510cc241da02fc0312156002c74890ca807f002c86580312156174c9bf80331dba002c86580312156016c0d98c668077002c865868721aa122c00580310066021c23e803b20ee3b7465682c9043900ee01890ab0016432c2e9943900663b7401890ab0016432c031906103de017c42c885f0cfe4d548fa8c6701de3e2c4658f408067002c8658031215600cc83b9437010e431423690b90016432c01990770bfe01b484580312156216401f844700763d02019c0870016432c01985fd217211b4862403380da422c01890ab0016432c2e9808b0d0e435486288a3006600fe01890ab0016432c2e9885b24d2109c262885925ea021c23690b90c6a00fc14390d91faa40340d2819102064a6c830408b806242ac020823520c1021e25590c480db00c4855800b11ae432a01ed2ad010e49a43288d56806b170432e400b80163b7401a803d20ed002e84e803520ee00c4855803700da126c01a9077006242ac01b800b013a2032005c00b2172022c83090c504824ffc10e908a801700d483b8031215600dc0058817013b1e1c72a400b806a41dc7c1833f0f060a9c425808b20c24c64005800f26be19ac86a400b80be00c4855803703da175c07f842500161e0472a400b8b0240340f78031215610346c88d93084200fc7ea80d900a21da404e80d300163e2a045c03520ee017c01890ab006e36446c985df00da022c3c0877f24d24ab433f92f51be2127463181ff282a157c1878317218a02849ff90b90f063e0c98c8255068212cc2c084830fe1028686c85e304ca00c48558df1093a4bd433f803520ee177c0f6840d1b22364c7c580a1273a003c1a4826b0c923d0462292a5217218243c1931910a20ac425987f30d2d036625a81010a69028683b90d51a265032045c03520ee00c4855806d006e3952036c03108be42aa01ac031215608f476e845f00da3f5411b9061047a3b7484e823b211607c40778f4101161e0495680348117)))) (q (q (ReplayFast.packedGroup 6 0x201c33292fe868f0bc41a3884723f20ffc1da8f4516590ffe7508b6087fb1ce458340ff879a03fa1f9d24b0ca202ec6fd837d245a3a521d3c3d705c647ac720436f8ec2471a1b5c2572b1e328433280cf28b10d2e1d5921e868721148fb833f91763ac2184c2e307aa49b2183c6672bd10aae220847c846f1d7c8e3415982b2535a0f7cc211afd047e1788f44801b1d841a64005867e08dc184855d0362104c208893d03de24ac2bd80050fee1fb4381834b126d001618481ef1256143c48d836b074e08dc0028915075a0cfc49e8307001a24444ac8363121a316c3608203294a24043a78921131224da006c30903de24ac287891b067e24f436e811f001907be19f893d0b161b6c19f893d060e08dc184855d068619943358423120d047e19f893d081a103c38189370e9e397c72184670df90016002893707fa0c2427c8c0906d500161fe84f9000900361838237061215740d8857d03dd001649582370e060ff41f9817b060e0c242ae81b10b56003400284130b4a10442bd850905561e5444887a10d4e1d5c37f86f9017a0c7c1b7811e87fb0cfc49e43f387e624dc11b83090aba06c4381857d060e07ba1f9cc09067e0fcc184434b860e1d3c6cc433f861208dc2ae830708261044a8d963c860f08dc0ef830883d70c1c0f542bb8dbe1b5401642ab846e06c4209841105750aa6050855304e718e4935425f8cae1caa11bc2371262234c12f833f0552097c1558937081a0d2c189827303d2467c3ae891484e715fc139858e869708dc25641ef83de5802155c93d0552097c49b82ab06d604063a780ed294218543a780ed0c6e0402155c74f29421034207925b277a464a12fc2a904be24dc1e785cd181241bc4df86430f9a23340f389e10afa0ff212fc4c5055224dc604834b0556097a1fec40d08221564309434b98120d2c60482ab134e199c2ac834287e70fcc28b851113e613e44f243f3919a230427c850911850fae32788bc874f22a4288892a871b211c42491f910d2518434786a7080d0d0e1a191e086df1dc443a86ac85530dbc154838c809f013c982438d927a317448a42a9855224821bbc57b0e710dbe490855b0afe0dba138c3b504e10dbe326840d08261044248881d111e0ddc38c436b9256142449341ed86c607b21a5c1e712290d26332834886872114411834286930b841094343881e10442be84a0868320a41a3433f846e0cfc4f4855f13b50cfe2ab855913a50cb63ae825286331d3c1294273908a208c139431780da1e3a18ac76304a50c4e1e7857506961e2c029863322f617ac45f4309846e24c217ec58923090b563ac85ca857b1d8467442bbaaa215a49a24007800e154a15cc445252616bc0088430856b01d404d415b85da056a159c3e901fd0ac675095c9110d09ae17183af04d50abe33393e484d719ac7f24237846e2484135893705530ebc2b282a884d708dc155893d04d6234c206840f08221d441e794a101fe190c1f4890701a219ac2518825103612442af91cd124d0aae1eb946d104e09ca154c40d08221934a3c428f85fe38d2143c2e125ed09ce2c2840f0822199c250423784e60a3c2b689151b86190c490893d0e0a161414381b1046d0a1e4698585081a103c2089261015e199c1438494851f2484206840f082224dc49e85650c9a199c2c28491050f12642504273922a24847fe866507c61d64206840f082209cc2b380b70926206441184a10b020b5449542738eb2172c469426f879e03fa135c40d082221ac2b389ea84d3199c983425f916e26b43e688e2846f104c2088567016e5082119c2ed04631594117c64d0c3d089e3268ccc843f0ef498a421d869e16d2109c0d107aa07a42be84a524da47841ba921b1089081e17f89d883fb16f42948cee83f706bc0fad2670e8907ce2b289fa83e31dec8ed41ef8822104c3c4415587ca05520f6c3af23f65182065d5dd019507260258bd5028506f61778ca0836715fc5b741af8ab227ea0cdc3cf2bb50656328961e83230eacaf7418589d6139c8154141805205040a380bf062505fe1e586aa82eb0e4491941598ffe20a42bf855b0b1d055e3aa8184829f219443391f723f2399a04fc09f117d053681584e72069052e0a5814d141e0464539414d8226045c56c414b956e294408a8bf0802f005c25b4095802e025209fc0170295049e00b836e8203005c30040ff802e113207dc017091103d600b838c81e7005c26840ef802e049a074c0170631036600b82ae81a7005c15440c5802e097a061c017045d02c600b82128143005c415409d802e07ea045c0170335021e00b819480db005c0bf4063802e06f2016c01702ad00a600b802c803f0ea4af74017803e005c3988029029e244a019c56f266d00a600f873101e5005e00f85c50b7e16dc0f885c9013a005c0798087077e099406280af2bca190c02b87c502ea35b484682b510de102c07d82bb04de3de460d8970802f0314019809d003e005c045801f03ea20e46ff814e802f00cc04e806300da007c00b80290282028441c8763029e1fac132867102ea1df2050c01f0117022c846406d80da03144dc88e10faa2692031c0a100c600ce050871313722384050809d05560cb401940a19226007c0f881ef049202740fa814f05da414c83d8857211237fc18e890a813b0314113801f08121d84431408b85d2) (q (ReplayFast.packedGroup 6 0x16ac5b28b1716ce2ca41fe8b5e8b57040427c85aa8b6f00a404a94e68b57163406d867d095a16ac7938b1e8b5719f47938b0f16420ed4333846701e23f92080d2eb0b4a0404264c12f021e52f4261c0bf0052059c0d4410183d24bac2618b510b4a13245a794d924b6048c05f802902ce1b6c0808502899307a459292eb168e0f2c0e88b49162637b444388230915130e0f48b47084e2c4a25ac0bf015a14ec0bf44a386ca202224fc0bf01d100ae1e5802a851316342568105000a471c14480db1f010e661cc9463066d10860128005020a36cc35894871c2e31742ba94c507860d345d786eb08424ca424dd2590955108601280050aea0414a628e3107c23174321842104a50416012875d000900d60829429117e16cc01a44998eba522a24bc01d0022051a222c575092d1086b038b1b00422dd2155c66715090016002844508422d2a14bc6250555039e0738eee800b00940028b4b088a12640a98297175a2dd224cc0051ba60092222cb4b004a00143ad83cf088a0acca50864305da524c5ba4445804a00143ad828901b6541418994a116960bb42b68fa71f323ecc17b84ab04ca049c146844f0c4a17dc7c88fb50bbe31921bcc725013909de04e874683fb032425a8f42800b00145b840f7a4ca0ea41ea825504ee1d92066c0c10051001600281e9169500160fe8005019a0bb407b4297875a0ea455d40cd985e001456980cd004900160028b4b09462c1c13e8b60800b07f40028b4b0932581c01281c10889027e31086f3013d07062ba812f0d7657cc14b878a819b15748f08845108e1ea440d857d0aba06c405b8c790e8a0704a8a80cd09060de45f486430fda28942648c36892f11341f483cf036a1c243e5874f1b66528435886b7175e031410d879b020a0c2caf6878a889b1d3c39281270976031436c8746800b16fc0028b4b0b561264251849b160d09f61d58559017219442268d7f0a5e125c410877b0fa609f2226c3ab108e213c932877b04fb09f41be962684fb02e4328827c87ff1a7c08584c2800b0ffc5b880050b7e2d2c0fe80f781ee1264b03926d075a2a620fec493004903de2ae855915c100162df802503fa095c0028a83187e0224602836907f21ff43c8925b015e03dc06782ef037a05cc3698ffe800b00940fe85b7000911165b085590b8e0ea459641f18d764b44aaf40058b7e00140f88a79150a10d62ac830683e315d40da81f1086a4784427877b07f20da422244358ab2314cacd8bf883e302c4af9849f0c8607c42ac8d6f18a507c68f0843503e2213a002c5bf185e3104a8985590b1e211441191f70e0a26c4a5d946d090648dcb0f844d06fe1fb432586450d2a00122dbc0250b7e1d3c70b955e892b195c32a802c83fb07f42df955e83fb16fc01285ab25a21aec5b881fd1636581c2db83a9092916fe2df8a8303c630fa2dfc1e903ca29aa2dbcc070b5a2fe22dac6bb1d0916b62ac85bc83fb2f040fe8c408b57009497384938e9e4c72245c57d01a219aca2c40258916009416c91110925122e24580250b560bac5d4448b892600942d585ad05b20f8464b848b2a222c1a2d6c2e505d62dfa2d5c4931ee200941728b1a8947128c1758b98892700941ffc2ed169507ce0ef8a4924ce07ca0e2c3b30389062e933886a804b2dcc1ff818b09260092268c07102f1124e1799110892319a412a8805110d062e1ff80250316124c1dd849089270f8c2c494d1298e46141df8b6116d22cb4a5a8b06831700941ff818b07c21d84a5b8a98831700941ff849301b60a2433e876103163ef2249c3e305aa2ab457094c7077e124a1ffc02507fe2d2c1d78b752a5a2d82209c3bb0ad219345c08ea087ff0db43148b4b08262a640ee83fe8843077454c414f829e1a32012cb7108420fb4268802503be16ac2d68af11ee22a94333803c8b5b10841f6847b09a116ae21083ed004a077c62e8a9888432dc45a581e9084116961e588f489a300945a584d116e114ce41e84f18e42222a268c4d109df077c54c44d196362d8462e8b75081f193442a43fd99460d1e91c8dec804b00945a58b71068e103cb0383fc896f1eacb0044078a66510a012cb4b004a0f8c3ab825324de101a144c0d116350a061408289074912d625a80b9016e2a9225acba1016a2b82252c12f035100960128b70845f15941ea82e1045d126e24d863e89470b9c583449b8fee47dc24d449f87ae0f4c611449d8e1a4b6224dd54116e912661eb8b74800b1b3c41d800487ff0ebc1ff83f6892b0e9c5ba4005800a16b2249d4cf154912460c58fe516c10ffe3fc91f907fd12361de94ac822b044c08a8c0089170bac5524489a8b209a441283732b810dd6334864d05ca3f94346837506e6480a233c64d0aca527440c881d23ee223c673946c88cb0bd4013446188f21864430445ba84620bc88143eb8ad20bb44fc40b38ad2382201fc1e505ce156cb1183eb007e271c327837d06d2223c0e988691d2a4f5434880b30baa07fc2fc851b256911561768158889b19bc39786050941084e176866b0425111e423884f107e4f8a222c307180d10d61838c22884f3eb44138e20807b0ee401e4425876a3ac2210c57d075e3ac45b0441387a62cf20c8c2e7032110463ab91c6881f1d5c203440d87c63872205c2ff1a4500965b98b1b004a2dd2203c55b07fa2c1c2bc83b90c9e) (ReplayFast.packedGroup 6 0x97e12f855b1539097e2be858f153a211c42791f90ef6518402a86a7151e1b8ca3a41d5802e0404546855d23c2211c3d4886b165101a603481d5045712e42b883cd0d721f8c764906e83ab01a42c68101029712e425790c70ec6162c36d879f09fa506c03f90bd25564a4486085af0b721a0c32c90be80d301a400b81010b1a12bc863874f0296542c0ea855d0aae2b420eac58f1692211c28a87a9087d052e0a58adf060d052e5b7851516b901a62c68017020212bc86387630db600242c5806907d2108c332814b02c612fc06281d50a064aac39d85d683ab07549c082c90c5a56e20eac25705de5694163822b0599058e28084fd02ce4aaa0a5c58d095e2bb40a2961b1f9a052c8f0851b0a2a2a04176838c80d3163425790c70ec61b6c004858b0e5a075406d846f097e01a40b4816304be5694163906d04570694a11823d045501a62c684af00d218d428141638b1a431c3b186db001205a40b3825f20da4a1411d816288df163400484af0a0213f40b4936f04be41b2234c57f289110fe6138acd13362f8a1a7c5bd177d0ca654f8b672ade2c82141c04922a5097e8498345166a2c4459c956f151d08761e686b704bd01a680284e30012140c224906d00d2181c1a786cd10fe0b04a0341f1879a189437984950e5507560a2858d09623f340a585150a3628a20e6c70b04ae1cf20b1c5af02831b1437d412b8c9a571a00bc1f10796005c2b98d350f3e04ac09883fd017e0752095c79f0db6162c25c84fd00fe15cc09e8d3507960424095814082130f2c1fd404f8b562d2200bc1f10db60f2c2c68017009e059c084404f83e21b6c00b8503009e01ec03a801102c64dbc30d81010b1a0994258800902fe5694217828b200a41b476b90a301ba181c2ef821c82c707c436d83cb0b1a0484027810982c603340e68163019a162c09681a507fa057425a80db084612b41628cd8809f1b6c2c5861b0a02130430f401783e21b6c2c583cb0202163402784a90212005c0e683fb1f9a0304a118539214613f44a7807f01363b5a00bc58b114a20bc851801700fe4aac9939282802f3b5c004826509fa42bc29c85cf110a05fc1868811002e4ab4ad282010c91042636d80090b16186c2808503200a05fc26085cf26de508c06689cb20da428c03a834f1dae063422f8a5c809f07c436d858b0e160f2c0da8101093e4afc19481cd07f6030429c84fd00fe03349958109087e013c9de846927ea1bd4ad282830e8242fc85e8683218110fe36d80090c6208ae8518fcd045642f2194c58b0db6127c081832925a6014c322917b250618ac21f807108fd0ca62c586db093e040c38583cb036a31ac03f816f019a0f9c3228329028e11bc00988b8893f140424f85ce86531204022815d028e0e9419486fa8c73059c0b186388c930a2c06e462f849a4fbc23e4031806218bc04c95f48c8b0f9c37483cb036a54ac9ac941304b205b40b580288c73033492d46058aea1b7c30281268c6b4dbc419449f8a06186c21f849f02fd187e066817e8c3714e49e0461987ae2352309c25705de0a6a193c02f064d182e1ee96188bff17fc531836314b11826312862b0059181636a86ed0be1180681b818d1ded17fe1b3836917c1177612b82ef0bb917b645f86570caa0aec2f6802c8bf301143c545f3828e00a405f878a8be3125445f45ed897e1a922eec3cb1d55174e12b82ef244e1774aa985d28bc705a49e445dd85de080c04694f680ab0ea402a43fd82ce0ff2066c0bf019917660b384ff0baf01d40d34305860a19ea2e9c0bf0051173e1e58539098205fc1fd80c1028d0d6e03a957a86af30cc6168ded17c907c61ad81010b9e0bb40f88a3116ce156428b8b6f1bae2ccc1b4835683e3173c176835b020207c46eb8bad0752174621a8b2883e304040ac857f0b1a17142de95ef2bd2163c1d48665109e1dec2e891db0ba607c4587958f1645174e28b8b6c8ba328bc0f88a1e8b9f0f2c080950b16a22d1c2ac89fb108e206c2e785731bae05fc59280af084a2d3cab4906e8b9f0d6c2dfca230a2e2d221adc5a50202163426485bf16a22d9c59982ed07521744a6c925b06b6048c05f85ce8ba32d441768b7b0ec608cc75283d30c4256445a145bf879607442e28101060e16fa2e7d0810b6e12c22e2c5570ab22d7a2dfc4c90b4a0f2c0e8810116922c942e285be8b970bb484045c98d522d7a2e2c55b1692037c6f64325a99a1aec2e19487051a57c2080c58d02021cdc0ef8325155e2a72192c1df09f22a7c7b88a8b081e2a52080c325020211ec975432582023dc40f483cb03a22d242d283250b7f2d3ca6c925b024602fc2db85ab8a2a2d121adc5a524b602fca6c81230052059c70b92d10dda06ac03a8502864b07a42648b25168e0f2c0e88b49020237b41da888710460c945a8879d0cca3f942be80eb28b10c961e581d103d22d242648b25076a2d1c3268557064a0b6481143258afe169408082570d5237b41da8515110e223434591f70fbe16ac59a86e302d20f945cf835b02420be419245ab8b4a0f2c1ed82fb0e661b1c090832507f6073429c8537017e14041fec16300510c961e5811102460c9401481f7017e0a6a080c10103ca0ff42648a1d03ca289c27c8bcb1462103c51744c9aa5613221fec1e5020213e41fe8a1d1462109c51343fd820212640808dcb09f2))) (q (ReplayFast.packedGroup 6 0x9c458b82b50b7a1714604949484e309c42ac82b50b5a0d0c05c852f05d6194427c961f17b114be2ac852e868716b400b8271056a2e0c27c8b850afe0d0c0d745ad84e20ad42d684f90c8e533c5bd464789f2005c58646459fe62c3231fc0b92b8917e65bd87dd16190dee3268651161509c61bd82b50bf2302431f85590b7a09c231fcc090bf2145c5b74635816e02e4550462b8cce19ac52545f98bf2211430cc57d1afd182e3338b208bf347dc50e8e2114610dee27c82b486570eac1d78ba4815b0574056415b83ba056a0fdc1df03f507661b4837a837f07640df41018c220402142c3cb05090c9e195832686f31d3c1bc45ef878a522202fc2df00bd087e1ef821e8bb7077c3ea45cb83ce1862144c017051107ae36b81ea881b0ef420641bd84ae06f22e3c3e528e103ee1f280fa8b7f0eec44445b583d2171a13ac70304e90d861d5836086a715ac1a943ef83ba0fba07ac3c501e916ae1ea83d716410ad600b82b48b471d3c076452f8a0a1f74329852f1ed5146e1ea851a8a9328cc6fd8a088a370b6c31f44d38756191a243cb972bda051a01ec2df00790d3ea4786bf005909862438260856b4bac2c684ad05ee172c1a74051897e0ad2026c21500a201343c544bf808617e225ac66712b912a6024917a893f10cc6b1829c850b0a14066443f8972127c21f809a893f012402284d8887f01c403a945e8733080c1cc422fa69a1b4421f40a981a22c8200bc0a9002e08bc204447fa29e11748a0443f97aa05ba1c9c1ad058f18cc23e42ad88f211fc150c0492c0905dea0d84fc80f301e4037824e8153005c7b880a8820305dc75e81991da102a600b84f90cfa02a42c6810105ea18c425690c121021a1c85e42638b5e098a115c54d0455096e84981a11dad084610884d28153005c7b880a8842308448dd86872385084634286892379080625782c6829706dc94f40a9802e0bd43ae8211077e02a431682010486052c5798f0b053d052e0548201048618b400b858d09621d74108959505ea13e41df81010542024c990887b0cb2096c0a5829a854312c424f42018b1a005c25882f5042208042c6801709620bd408095a48403558c66c40a9802e1634258875d04220bd427c83bf02020e4cab1843f0152489c14d82a1046a21ec840906d21820ab4100443f85ea33621c9c01705ea163408084b10eba0efc2548401210242f4a158f81072612d421f829c896b10cc11a90a30f7e41b2254c2f52b49127ead282c70da23eea21fc7f50fb6098a108c01704221d742ba81270c0a1a82164c55b0ab229f2108c58d095a084409e8c51002e047c27c867d045e040406d82c702973c9c057814a84e3145c58c42598de211f2117c2f5002d08b629c861b288a13f2108c0171ee208420b6c22d02da4e1a115c54b2b3e0e92108c01709f204042c684ad01b63e040688200815b00a406680ac84032c8458f8b0f04e22c5a0f8c2590969052e5908b1f08ce12fa034c46308ba3bea027c0db00630a3c7c6401782020ca400b81f100d216340a5822a802f08040f8822f00d20f14080858d0ec61aec256804f002e4f0c8618b490996428c018917a802f005c56f822f0202542c2c788470f5210fa027c22f009d08060f88069291e1e7436d80c5280601a40f8879d291e031435f82110202163425780dd0db60c3413282c90012430c851869304021ee443985da88df15c42a4434f81b60d3a21fcb491522288c5dd8b46869f3e04147c0d1162507c6034948f045e005c080858d08de1d8c11586bb15be127c14793c3069e10fc12c8b512a16182c2d1858f0cca21148fb87330d8e1bec0f886090a761c7c320434f8b1a12c416490c3214630f4265834e893f1634034846f045608bc2df446f845e005c080874f15222d3c3ea8b46887f043c2db442d892a57ca147c28f0b6a1d8a19cc3af1d6108ae11587628653163498e42c9885a17bc19c4273897213f403f936c845f163400b846f00d20404115822f2b2a052c3b18d97016209cc1d6851b0bae056a139d595087d052e2c680690456523c36084b90202162c3cf86db0f3a13f425680c500fe052c6bd8211085602c462d928309b908be2378069002e0404117822b0652565413983ad093d08aea478841144a08ac2b8849503e21b7c96b42738d8216343b195a904e508be2c6801708de01a41e281010b9a08bc06d84ad1f02034458f8413162d08be5458a9d045e2a52139d59505da09cc2bf95ef0b1e0ebc164427395ce09cc57b446f895211bc2d580688baf0f5c1e98b428b5704042d545cfac7e579a2d5c55d075a16342568d7b016215f48f088470f5221ac59c83d30b8d146e24f8b668953040423783ad00d20bb4254825f07ee2c641eb83d316422c441478517143912fe58b85bd16cd12a623781010aba1aba24fc2ed2bdd11be00b8adf00d210fe0808a950b1a12b46bd90c7060e084c54f8a8b0e9e02c41398a9c859321148fb8af719462ac2139c3af05da08cc7f283d307aa1994565879d155101a600b810100d209cc548855d23c2211c3d48745168d09ce0348b2484bf0b8468040a184e602820eac559158901a603480170202075412f855d23c2211c42787a90ef621ac8ef839f00aa04445138b9f1671097e12f82c9071b156454a42c98afa163c427877b00aa2a3c1648307153d0b262c5874f166d) (q (ReplayFast.packedGroup 6 0x52c4026437987ae20021b7c66905c6459208cc74f02310bf61f3874c82670fa43a782fc824b0494099802885fb113429b94e10e9219cc1bc4119966e1b743cd85410a6e19d433981eb005a1adc37b8722801f28b408c800e856719347b64119944e0acc08c8487145e104c50242b38232085e2c382bc8233289c159821705fa0dbc517864d0ec204621b7c217056613cc17ec2fd14610ace10b82b30ec21524517864d02330dbc8e381188a93085c15984f38b4202bc2338a2e8567085c1598a31145228bc206864d140a157c50f80b70d521c6c920856286df197c064836f1ed9085e513875f26620f0c670821710a61ac4a658dc30ebe2ebc064836f0dd6126c7b342178ebe522c10b44db8ada1d7c2cd44878ada1d7c8b0420f841e00a21bac6530fba437c447400f945a003c243837484d3120c13444d38b0253ba243ca23144e0a643d180af079615bc176884314620f5c2339491145e190ca6d43f3890e52a21bac375144e0fcc51b87110b950fce38885650256223c40e83f314350dd65138a2d14460dd450d82e91446538c50d44879982134a1baca311ba628ba071c5650c9a0dd4071943a87e7279c51742b385aa28c2158c3e50442021cace42378ad6136a0a5c38b04ba4eb205dccdf15b5003e51682b10176003a08cca05179a287205dc0bb046e1d7ca65862a8177370c42985e90cba18dca6581531812052c15981450176291c53f8a1114a629dc33481191fa102ee0a98c09028a532c064836f017628cc5208a07146a28ec33481191e490ace3af848682971d7ca57400f8562003c0a540218042149ca1d40bb8176280c50240bb8ca2282405d854882971d6c0a58dd30c55052e511814b144d0aae1b18a0a82970bb40a583f31435052e502875b2c52528435b8baf0cba18dc0a542178eb6121a0a5d6290d6e1ac410b83cf056654143ad81530ada1c24a6c951d22c2570c78c8497029649dc1f286eb0012435c80782ab217502ee3d6856701764f6a007ca2705621d6c00742ab89e60aaa19fd19508be3c1a007c2b10ada0cfc00784bb079a49ac32a86970c120f348e681530ada5364a8e8a1522c2433478c84210d0e403c86b84eb027e00222f9c76b0be51a5e70b83cd239a0c4c2b6926b0c8612ac34b9159233e107c1768a688d2f299453a869729250c1612b83e506091a5e1768a64801f0cfc31582b1079a47340a981450ada12ec93586550e4e17a412b944d0b3a182434c8293028a1a5c239917b150e003a34cd5550d2f3f5c8568e49219918ae33e862b21ad1a566478700867f374c158ca2d056228bc19f865f0d2a1d847448a388d2b0ac419f865f145e1d849ab436f817202dc503433f944e28bc326856506de0cfc2d082d5015e2874a1d8a30867f28bc1b7864d0d2a0cfc34b86690ec2434c43d90d68d2f1f54504469585ea33f219fc7d514310ac65178a2d0562288c19f8a268d2306d41e581cc867f0db419f8a208d031d54a7a41578db6055a158ca31145e288c51383af056119ee572864f154516b60a88b388a5357b4622817089db199c34644a1877a0d321fac15116690dae36086fe82ab19940aa432b85d22be208bc0c31695045608a8abb022e2ba2193c25d0c9509c6177836a82db211442391f7104605b2103c6bb040d07f6288828882d705ac06185110841079e1e18ce082d714440b5416d8ab204ea07cc0cf01f105ae06181e5020a0a240fe413b8e0a120c333923728da1284276837f0f1104e6a8e8f1929b1030e10c80c3144d03d605883a301e9030e10c82710b5a079c00b81390b1622d43ce86db06561994061816b06ce0f4c4ac87ff105247842948c51027612e4a42416b972a00fc60e413b86560fd43fb87ff104620a48f085270941030e13881390b5a19ec10c80c28273005c2d6821903ce05ac5b340c3916a079c09c80c316ca2d7c0ec8b2881871b6c3ce858b097215cc06184db09fa135c09d93f50df505ae1a58b0282731b8c1f281b5078e03ec17f948f279205b467a802d02d6034c661813900520ccc12e83268cf7086454a8219002e544458146718aba0c1a2d6c5ad04322d1a2d6c5ad08f609c22d6c671043216b233cc75d172d19c633884f904322d9a338c01704e208642bf8b030e72556c5b2465b9472543c50845cb9fe629ba1a1c65105d20d0a19fc3d30465086610c833f1446005c9758a1b0b8f0b9c13e43438756492c1be8342867f13e413883e1043228c42bf80171436543c50285c7067e28ba2e3c219002e3fcc50d4487879e15d492d951d29b2473424342198432171c27c92ea8b8f086400b82710b1a22d4256865f0a5f0dec85f421984e20864975846988f61ca219fcc09299a3e6a10cc01704e2086458680b905d614bc13e8b7b2ab62d4210cc0170ab209c42bf858f108e206c10c865b0afe163c427877b15fe172c23482ed0d8e476c2e38afc843315642bf858f108e206c32d8271002e15642bf858f07c221148fb82f304320cfc585466f8eba52b2330c2210499196e05c86512939172e2e58afe8c970f9498a45cb8b962bea324c64d15390ad61d783ad153909c615a84f904e100f6335803c8b5b289c0ed8a9484e316b4138864783ca289a2d6c5ad04e2079450e45ad8b5a28c42bf85ad002e344450d45ad83ca09c21a1cdfb017654e2138c34304e20ad427c8b668687) (ReplayFast.packedGroup 6 0xc0c5824047861a056409e828108de0d2c06f850905f20c340ac813d01be0d2c140846f04aa15ec0588c5b03ee1a9402383d5075649b2023cb4f008e2d1a17ccb6d16920f54b1140df81be0d2c237830d02b204f414083c90b9a1f2c284850f069e2a5a06fc30d02b204f4140834b05f2143c2c686a50ec6037c36086f9294a1b1c5a284150db10be61868159027a142405894dd069611bc2bd82810d4a12d462d8a251a1607dc32182f9089a2d441db8a90896b13cc5a44415a9aa2d7206fc50916de2db406f869e869710341de830d02b20a04237813d0af602c41a584b51b96545c36c82e905f20ee437381b1082912d61868159027a142414085bd16dd0d2e1868159027a138c1a5446f861a056409e857b050212d457f83d508de2c34268872f161513463a78696896b11bc2068b0c88df05642de8280869f1aec38f874f0dfe18c461386b318910d2e33c853f0a6e1d742e186bb0e121be437f862d279e26145d7865d0b8218ec10f86ea866b146c660869882b302c4361815885d31ce454e413788de22ac2b88137193212f426841ef87a62d020acc2e9016207bca6e8c51043204bc0ac8335084215ec2c78847109e47e43bd962707a6194c5a04335816207bc097821929ba0ba40ac8c51018a1c8c3fc87ff23f220a42c7857f0bf105665858afd07a60bb40ac927b161a031458342e9816207bca6e84170d6a2bfa10cc12f078e06d417f83e50e260cd2103d4dd016107be0f782070a8e2c32103c1ef15be08640588207096907be56f821903de18ac54883ab05d20d3caf78a9e83df08641a781ef06860d2c5b341ef84320d3c315950b03de2d1a315d55b0431081e1e48709024a081a2f1c6090df5151e10c834f87d21d3c35d89810e3614dc4fb874a818b523c36d879d0cea19cc062834f2a6a1bea277c0990355086657680b1043213bc5828509160e13e42a38b0d096b12d457e4219aa222a7410c8d090dcd15362eb83f68a8f1b8c2f14219952e142428a802504322a4a277cb0515121b4c57f8509004a0864586842d8afe0c9e1eb85ca8433523c36d879d280603120f5c63f2a3e2c0a092c2ff16aa03ec09241b980ee509a07dc1b9064d03d6a5e95ed188a05e2058c6cd061a08642c6811f09de02c407a80fb0a9a14fc2a38d970c561d8c0f5842c8c57245c15f82fc8257289c0958a2e89df1cc418682190d9a047c14484ef0af6288c510862b14091cc628882890d991c960b58a2e8d9b1c94366857b02d6289c517850514351cbe1d785b48e57254454e4725861a0864aba87250f9605ac5138a23143628c42ac81908e4b0c3410c957502d6289c5118a050686286a391c5d72c4d1b3606186cc8daf1b5c50d472185fe192c01783328e3f0f242e646958d2a323c4598c6e8e371d3c64a471399ea034a37bc13d0432079427787288a5f16cc2d786ea84331a8c09e852f0dee103410c84ef0e2616f4518421998120862389c55b0aba285a37bc51102791a7e4e38b048ca7271c57e452f8d4604f40b584ef1446194c50244ef9bae08662848a28827b04f43518421153213bc1448b0714062d8209ec13d0d461bdc2978017043213e434f46ad83be2a7a34fc1df0d3d086600b82190ab25374a5e80af09f21c045bd837b287514be09e86f70d4614bc00b87130d5a1c6c50187d516151c6e54494cf15391c4e389869f95122a7c1ee869e8e27156450185bd161914be37b821929ba0a242974701a99e103c586452f8cbe1634256852e8def04f4351801709f22c0c51f8b668dd3077c54e46e7953e3a2c58646d98b7a2dea0edca2f03b62a7236bc951145d1b56a888a9c89e3095416f84f1138d1b4e5828515160104f609e80048d9b05ac515413d8d46084c09e45f98bf22d9a09ec13d0d451b2eaec86fa827b005c57f813d25d65424a6e9338827b04f43bc8a90827b04f45a485570b7a2d443e586b592a22d3a279ca9716de06cc27946a585c60b7c57f46a3961e0c963518281064a1a943578dcb16321ad458b8ff315f11a9658f832517961aba192c1e916250a0635186a50d962c8419286cd0afe156c1de82890b1e211442391f719fe2c44140840b15150c963668325163d1b363668af91a122c82366cb1f15f22c845e5857f151607bc58b46cb881a1a9235ac0170a122c6a352c6a30d6a0f1400b86a5026e1b04a8b8335060213460d484d124211a9635a86a505111b0eaea86ca86071b0467b8303256204f469783c7176e1734512910d175e18c4b0546b596264ec457c827d162d0a0690c853d025e06d41de83df05fe009c14093688d5f077c54546ad87c61d4ca6046a58a122c62351c16b14391a860ed8a8a8aef1a8c1854399879e41ba146c841026e0f141468398873715dc1cd469f85be1a7a146c6c3144a0a3462b469f8afe19a432888948d330eac16d94568ca70eb40f0855d0ca51a5e17b93b12119194e2be83088c6f1b24652462b87a6172e2ae83ad0b690e9e1d583a6867f3f8c18d831f21da53e48af43118dee493a187c1ad198e1bfa13cc3e70dba05860b0958884eb0954327870304f20c3c13a848684f31c0c9fe8311272209e2034c069067d169e76c81971f9d166e7df818d1d79159e03f81708a934f342d386c489e70eb41d3448785be528a13bc5b90cea09da226c2550a3633049ea43f387560fca026c3cf0aea))))) (q (q (q (ReplayFast.packedGroup 6 0xf422280db0e9e00c20b2c38109a505860b080cd02ca540a164c0c3002e007a033c01f0032287a01ec067007a1d5c8e3801f08d1076e00f8a1a80cf03bc0ed8067088a00f20edc03d08220c2a033c58d00ce1d4c98e4067807a10440338a2f140a3a2c50d4067807a104400f403da95600f427c8511004900f6ad3875707c60c2ca5b801f00ce076c01e82c88617007c36b42dd87620b7429543058af615fc54242db86c60b6a181c57311890ba60688b1885cf034412a82dd080e14c216dc3a92a8d0b263508a1c85630e24b0641c7875653ca07ed1f90f520eec66681c70c8602bc07e409d8c820272140cb1f251e2c5a13ecd7f165109de7588b16845b3ac45af40ed8db6058c076421b8c9a0d8ca3f41ed83820c0a0e1c5a90b35011e2a1804683670ea417341958b660ac20b5c1b706090556164800e827b05ec398410d861a04f207bc10d0aed03be0bd816a81430b6c07b405b8a6e08b2023c53b014100de3358ab2803f011c00f80371b96016c5448b0b0bb62c0a065c0cb01b9011e00f80371b96016c02380ef1d161b52077c05b008e007c01b8dcb0e55037eaca8a9d2c7e070a023c01f006e0064604804709f21d5c012840905e6143c34580ef23ba18c4a52835f29f213541d34047803e00dc6e5804718121ba4aca82eb2a1e086a04ac095240e00a202dc01f181200de01b8b05006e007c02d83c100322bec62e8b0d0afe037c5858ded110e223c8fb88691c822be41f08b0308020dec16c84ec81bf00dc00f8019009a1b4a02dc03700322bec2ab801f1512037c4cd87a9108e14242c78b070afe13e45864037806e007c0aa8c5d16de06545b68c5100b5065600f815518ba00dc3ae8e3107c252843218b6f10aa2c620aac01f006e2a5ca87857b036613e45b4403782aa065400f8c5d0aae0bac01b841708f6007a0cac01f032a055462e8b7b03da28fc58f41ed803e11ec0aa405b85d6016a0aac19502aa007c27c81598a1200920aac019003e06540f6827702aa565c0ac8b7a84ef155c37481df05d6086e02d8a9e83c31944ab34195832a007c00c81e083db2a34a87857f0af62ccc27c8b2c83c301343ae83c31c6233841f0809924b218c48ee830f049a1cec99a404d8eba0f0c026925b296e528467083e1277a0e9a0cac5150d1606540f0801f18ba1a2c5ad8d0916b9078600f858d0eba55c20cac01f0a2a14245ab84f915262d740acc57f2a1d0556174857f0dce2bda02ac30b043500d62378a98803f007c57f801f006a01547f98b4e813f15ec5a54055803e078404f8055006a15645a882eb0329027e2c684450e9e0bdc9d8933c80ab01540f087cd062600640268035003e2d2428a868b05d6055459a809f16a211141d3415581324eaa04fc651067a056202ac00503c2007c3e695f8806b2d1c00fc57d013e2c0c0f4801915f60ea42ac81e10b1e213c3bd805504be2bf457c801f161a00d40f6401f87ae007c65295e905b205520f6ceb11615027e04f819183d2171a04fc27703c2006404f949516522d94140827d28f6064435388b103da2ce213ec4f10682224213bc1e1013e0a0413b81910e86171213bc8b50b460d2458b419183222d9a08cc3d5163d027e00281190b8e027a08cc1e104fa04c4247409f8502078404f827d00e60ddc5b240358aea1d3c1e787270d6e1ac438581b502320fa413b821b006a536213ec09f03d20cac002827d0af61414afd432bac3a2d82173c3d32ac109f60f094d924b602bc3a794a10c8615d41e787270d6e1a9c088870b036a0064775865d0f3618ec01a83a507d20cac2848b2b16760d8c1c1409f83c2134417381e90b1a09f41eb96270fee1ff43ff91f710d220a43f281af0d8e027ca4a8b65273223c204fc3cf0d72473404f86fa84fb0b9c0f4827d16cd13c63ee87e70b922ca2268c4d116be53945b744d18a122d84a728b74896b0fa436e9466891f143c8ee868a88932c646f686a2868f0d1caa044178cd6182a0f0c1e1082e1122226d1bb232a123c7b044499522078622681e1089112c65998ca30d451136a84844c82ab1b1c0aa42fd8cca0bf2237c509152d113654a85c7151111262ae81eb0b9d105ea888afe882b1b741db438d8aba0e32195c6a506550f261fe81aa876f27fc1f2816100510eae0988573265e136435e938c83eb07d42c743a7813218c4126844908f909663b6825886f3411427491b0826f0ea409b434f87a616d21a5cad719fe2b0a17cccff23d2015209bc36306f1016e33380368033006402d813725d505666b7949307b62cd209bc05b00320c3409b94dd1bae0a040ac8335064a0be409e4335a97a3114af6812f0432031465842f98a122c14a678b6c850307a45a34159826e0064a6e805b0b1a1d8c32f84ad239207a45a7864f15fd04de02d95090031016e186805b082e1bda02dc05b026e04bc52a80af081a0564192870109e22c0a0acc47b026d00de1dc8036826f0064206804701be016c4e3888723ee105c1928e412a1e2a7a06fc1df1511016e02d94dd16ca10345bd837b10aa11ec192405b803216343749487026e1aec3ae962f047e529412093ef0d1612c402d40478afe1ab200cc0470aaa00644c094948033011c2ab855d0aaa0c340ac813d0af60a0405894950cf2037c17c812f0f16006418180af03ee0cd45a442f995220e9c54f40df9512) (q (ReplayFast.packedGroup 6 0x7ec53e408781de15fc09e8a17084a2842039c0870017002c061855d032215ec00f803f009e01cc086803f0186002c03980310b1a1d8c2ae81910af616342c78847107e334a039c1fb16c9002e06183b30aba06442bd801f007e04f4027800b00e60494086c2f1077e12da039c0730321002e09e80310f26002a061c01f007e013c0618f71042600c42c68763076a156c0c8857b0b1e211442391f723f21c5c353953f246d030e0c8850f009e007c09e803115ba3dc4018813d15ee0ed42ad81910af616343b1858f108e47e438b86a7294900fe0f6803e810f04f40778164807f0434061842d01860434043803f075215fc09e8207055d00fe0c8867105f20f5c2bf813d03aa00fa061c087021a030c2ae8133022e14440958a5a8267043404381db032104ae1ed8636818704f40958a0d0a22030a095c13d006206441a5889f105206bc5674087821a04ac2168087025604342bf820f022e1444099420f821a04ac04382890a2207ec5334133aa1e28da043c12b021a19c400f83cd010e57e40c840c381862b4a095c12b0322030c002412b821a04f4288812b2b9e2832095c50f0a12043409e801f2b9e04aa043c5710d7241bc10e8655010e20c4107412b879a2b441168acc821b09c4099855d025609c4099855d006204340c8828914e217fc1f78a40821b15ec138810d026704f40188acb15ae0f4c13b813d032215ec099803e84e303bc0188271032228c2138c57b04e204362ae813d0062163c933810c84e304f4018827104ef03bc50c4271827a00c400f8191079a14242878aef15ba08b635c906f0cae195404388310bc5084e09e8a9c841f1bec3138494840f0da415541f5827a00c454f41edaab6013a086c10d16cd07060188b32827b03bc09e416d80622d4209ec13d0162287c0e0813d02da15fc5178425144d070609e81c102da02c418385592b9e294a0e0c3cf009e19bc09e8a2282db071409ec1f502da06440e0813d292a0f5c2bd8ca50b1e1b244238b4125422ce209ec20f02da0644027801f038215ec12b83cb027a06d410341c18426083c0b683d7038215642e281ed1651070600f8191194a1b240e08b228427083c384816d009e007c0da910b0ba1083eae7816c840f04bc9b4802f0c95076e0188b472c123ddc0d7416d840e05b40ed42078ab217146e58b4683b706442bd804f003e00c42c7884523ee3dc4b04416d832215ec027801f03b62d1c0b6861883eb00c45b381910af6013c01885590b1e211c8fc81ef16a207d49478b7a83eb00c4027801f032215642bd858f03de2d44427877b108a208c176820716660ea4138854c83df3dc400f41db85e2009a0e2c03114610646144801e82cb04cc01882c9143229fc18281f4826700c42ae855915cd04960188ad7186a15743c981c480af18dc547404f809e00c4164960701de015c5b38b21146204942ac8d7f109e1dec09986d90faa494c54f8dcb16a104ce146801e80af015c2de81332929015e07786a3143a2c5c2ac81fb00ae2a2c6e58b12826716f442a838d0c860e62092c0ef00622ccc5b38a310ab235fc02b884716a21ea46e5810d8e8a2a7a027c0310592581c2e2858f108a211c42791f710461ea48fc877b009e0c942de848b16cd013e01884b1009e04347208449163d04360188b67084a2dea027c5c500ae03bc0278e41143a2c5c589801f03f612645454057806216ac01f404f81de00c45b38b2114621d1400f8a9f09322d441d4825e807f0ea42da403d879603349174031807e00c401e81e90b1a1cdc00c8017000a0f1411695f8806300c401e81e9164900fe19e804f007e02c400c801704ae0f1438583e927a2163410185d305de489cab5832918b60b4c32180a70e7e015c1cd91f280cf0f1407d812505fe4da45aa820e807f04cc086803102ca019c57d803f16610596099810d00620a242bd813d96520ce45984133821a013c018813301de007c51a819114a50436018803d1649013e018804f04261a8a027c031007a013c09e8b24809f04342bd803d009e00c4a39858f108a208c351848b168d013e3a7803d009d0436018803d021a0a2400f8a4e806303bc018412bac7e0e7a039c57b025500c6018803d0b1a1cdc03940df81a22c7a039c0df0e2201cc144830a80e7037c039857b025615ec0188425152904ae2ad82ed088e163a07cc34f151d037e0188073067a28bc00f80df0af60a2206fc01f07520594aca812b01be0bb40f78111035a020c07c81bc82cb0464095c5cb153901ce01e80730512007c511407380e600f42bd832a80e700f419e8b4e806300f4018816500e604ac00f92eb01de1c940ed93a1144d04ae0b2807300620ea4186803d002e0f2c69a800501de15ec11683090ab6163c423884f23f21dec38b86a70256097c1818277017e4cbc348841501ed0c2601e8165079608b400b80050af603bc69a807300620ea4a4a8a2f061216d41818b1f03de02fc20a422d83a24baa0b2c2c9007a001401881e90af600c41d4833d02ca142411641658af631442c7884507522d945b685b509060dfc0b2433d8b1a124a018c03d00620cf400b801f25d50cf601e800500624bac00f809fa4fe57e2018c2c9007a027c018807306790d060778a67084a29ba19ecb4f065710945a34031806200f4186889b0592027c2c7884723f20d5c2128b4e8063) (ReplayFast.packedGroup 6 0x71c2a08662821b0f9411087b70132341c1ac883504b1027e01d809f01f31d6c314805f16f503be1f28221013218c416b93130c5d027e904806280bf19145b3403b80162cbc00b847b013e00fc02f800b076a4efc59f8b6305da00ea04fc00b002e00fc02f8711062a09e436e89ff095a027c061c00b16123fcc5b1409f80160f9438881b50796095c066849d06062d8c5b585650c9a160424184b329023994ae986a91cdd017e005805f0e5a0c54005809f007e017c59f80b185da04da04fc00b00be00fc1eb8583002e0f940588b0905da5514110951d24b64824014825d0146027c5b140b18016005c02f803f07ae2d8c13480cf0379027e0f082d680bf002c5bb800b002e11145bc4017802e017ca6f8b0f013e017ca6f8017084e2ca2018d4df006102863ad8126813f017c31494df002e2cca02fc00b163a005c02f800b18ba015c5e5804d0112021c0718b62810f002c5bc405f8016005c02b94bd015e0f1c09781d100be00fc5b58b6300160ebc4f1841f23ba2d62039cb63084e2de202fc00b29ba2dda02bc00b165d00ee2b2821a803f2d7c2858b52802f007c1f680170e220c3401d813100ae18a4881927f0b5602bc9c482f700be2be432781ad0502197c021833f06c1017e0989103015e18a493f805f0c5249fc1da8073258e22843bd8087050d017e38192531ad23f1c3fb87f923ee02849638b0c80af002c09883ed076a16c458e82e124fe53cc58482f7015e0954327939507e60c7c69082748077007c00b803b0c52015c59083471631015e00f82e1002e00ec31483ed00ae494c0d9805f05ee036c335867d06e1021e03992c701c622642968b0280e72c34a678b6680bf018c9048b3901c62d0a02bc7f70ff247dc8fc8ded258e2dba01dc00b07da0ed4388830d0b622dac58e86a90ac20b8418a89b72b7e2cfc01d8b0905ee09d43278e0329fa37e201dc00b0dba0f9c0b08b6302fe3f9429b82fc803f005c00f803b16260f046e582d516322c846f694c7110e0f44a02403b803e015c02f82d50782005c1da8703057a1d84a638507069a0f4406d866b00e6034401d4073961a2d0c17d82e680bf0bd48884057803e005c1da862916a2160c7178b46803f002c00b8b4d163a372c62e8b6b16f246946f64017803e2c7c00b801f02320b8c02680570b0619a439a8137113a2d043ec920900c62c2c06f805e80af007c026862916f501360058b76803f005c1f683cf003e00d4270862905da1d6c67494a10a0e573420b9164806b002c58e401f802e007c02683cf09c20fb401a404d802e007c1e784e107da0b843ad94a10c525734674850701b602a420b8f96806b1d6ca5095cd19d2141c1b7401f8016005c00f82e1026e2cfc3e6925b29b22dac0919209019a2c241c28b62803f002c18c8b78802f00d400f804d163e005c01a801f009a16840578dcb07821c141ee8b6516da157c3b0834d16820bec9988b0b06f60b72026c30d00631d7c6e58030803f002c01a801f16ed00d600b803f169e496c3ad94a12b9a2c4c33482e519d2141c06d828f1f2d005e00b804d006a005a018c499006100d624c8034809f002c129404d98ba2dea00bc00b002e00fc6e98b50807f002c5a640359b960c3400f875f00630134a26401f80160cb200bcc430c52311a005c00b03d2005a00cc6e328cd005e00b81df0015005e00b80190e52002a00cc01908f6007a00cc0170032002c0f2800b143a191c07181c4803f005c975800a802f006401a8017003e3dc400586af152a00c42078a9e802f00d40f78019003e49fc3888017004a587400f927f006200fc5b7840f163100fe00f8711002e056201ac0190016163439b8711003e005c04f80248033006401a86e9001500d600581e5145e007c93f80172bf90066005804f00321ca400f8017181200d200cc04f007e006423d85750016079450e85fb10a9013e005858d0e6e002c975801f24fe005cafc8420807f00c45bd8031153e05b400581e5006228c400cc499003d002e0398087085a002c00c80b1009e047c01f80570ab601cc0c8812b1669021e00580190162013c08f813d007e015c2ad81910af62a441d780f880af015c00580b1007e01cc0c8857b064e01cc00580b103220064027811f03b500fe027800b0032095c058811f078a00c42c6803f0ec6365c6cd864a80af01cc00580b103220064027811f027a2a74548803f07ae0e3402b407383ea157400580b1032215ec00c804f023e00c45b38b510316163a01fc70902d6019a005c0c3010e01cc01f81f300163a2c5c540c3810e01cc01f81f30186002c0fe8a528187030c01f800b009e007c0c883bf05e215ec03987ab108e09f2061c0870186002c2168b24818700fc005813d08aa2ad2043c00b038100fe0058b31007e3024043800b0186045c01880ef14b1030e04380c3032215ec2ae858f108a043442340c3832215ec043855d00161e4c061411781de10b4527410d904647dc0c8857b0aba002c216813b17c9030e0188bef10d62ffa043c03f001604f455f8c09027a002c55a8031158210d455c403f807e15fc00580731656002c28b850903220a24a878a3480e7002c09e8a8c807f00c40058c03007e145c52c403f801600c460185090321002e039800b007e021c0fd80c301de05542bf813d009e196c2c7842d108e137c1a040c381de))) (q (ReplayFast.packedGroup 6 0x2c201416d80164452044c00b011105a600587ae82cf002c9df4165801639220b1c00b10f105860058a2c82bf002c28f415d8016148a0acc00b0a39055600585248297002c5ef413d8016304209dc00b16d504de0058c388267002c5b8412d801630fa095c00b167d049e0058a6c824b002c6214123801630c2090c00b17f5047e0058a568233002c5f5410d8016298207ac00b173503ce0058ad481e3002c57140bd80162af203cc00b178500f63ad90d08007563c1778003007a04641c482ef037a08843188079049e026407a403d85de000c255958f007a043414f824319b100f6001958f05de04641c4803d04c612d4946403d8006563c177803d095606f4a20829f08662374095408580162d8a01ec0032b1e0bbc08c838904420f9401e83590dde18c437888c70d1500f601e81bd2b1e000c1778119010a03cc08f868a807b000cac782ef02320f2c1df81bd017a0484227843308fe03c401e412181e6506408fc3890442093c04880f584423d741f28019259903ce7499526817b0bbc53d40a3953e07745a840038016028c07a800f05de06f4110932b00ee01bc03c94ed2aee1bc400180bd0d16063c80740a3837a0bbc11080a3052a2bcc12340a385de563c0de822104ae028c3688f13265a56340798205243a1784125411984ae56d491741178ade4864031410d8bc2487207ec56d0eb61652016c70d0e1e00b2050c56d014103e603a844a81cf002c3de402ba4ea0f8c7b8802b05ea19f40058b1d00160b94843866916f100ae7b8927507c6057c17a803505ca021c33480f901b600ac08680e71f2d00ae005802b1ee200d493a83e3010e19a4998875d05ca0bd41278621035a04443478a9b16ee219c2b480fc821b185c942807d28d103e67b882f5013203e406d820081f302347b8803505ca0bd492880f901a23e5207cc099095d00ae00d8017005604bc2108301297a169426140f5803600ac18085d281df002c76890010356063400740c3849a424c31884aa816315bc72e40ad80162c2204ec00b16e22de49638b1c812b002c54d407b801651b45bc407384861bea031c01b00c6017c08c406380be005c21085750c4600fa02fc01b002e108403185870ade16643ad862905da017c5858b03080a2c3202fc07329d2017a039cb6529ca2dea031c0730036018a039c01b002e108403985a30e9e3baa039c00b00362de40058b0929ca2d8a031c00b01862dda02ac00b1736310c61894cf1785007e0058b588037005c210801b042e006c7b88017084213e400f403d9eae11747b0401d87960574066829a8037005c21085a50036002c00b8421003a1b6c3028314803b002c00b8421003a00f418a80630c72536492d850304fe048c066807b00a900f600b8421003a018c12b85a5079611142c583e90f3a08ac0b1850102420ff401e81f080c716941e586e302d20edc30d80bf0d55007600b842100e6181436d85a5011e006e2b7933700c6006c00e85b70955023e005831480e7036c00b84210b4a0f2c0f883fd0a0609fc30d83fb00e601d42d28017084207c41e4403d84ae0f2c00b84210f3a1dac9958673270200f4ade865880f7059c03d850280e704b409180ac80ab15d410e801d0886020403a812700aa05d403985ec80ab15d4093821d0e120f2c0da92450be2015437982c3049d01ce358871d20fa00b200fc00b00e62c7200bc017003e00ec08f821909c603d4252403b8016023c00f94df0076005c19a8314811f002c01d801f002e537c09781b529e252f490c952b0a6e14ec29e831504ae0fa411493d10412108c149809c8077537400fc01f011e025401d87a3015e18a400f8b291666119c598408f807615bc00b87cd0eb6023c0a580f901de5132047c75b0f9a018ca26808f016102565988afb1fe62ca200fc03b002e532401d801f289a043401d8095003e5134271813a81f3513427187cd027502c62b780a106260a5a00fc03b0eb6025431484e3022e04f40ac80f9024a0ea409980b105da04dc3458afd003e055459d413381622d02092c1250266221c8fb8cff1816142c6064159826253cc622815881f300ec08b80f882b3440c0d495ed02f1055620f80b913c504f604a84e3021a04ee8ee80990c62048c0d5817900fa01fc31741178076018c0468116826f175c1d4854d04661fe44a18c18826756641ab41178076018c0d5807d00ee49fc08b801704ae1d6c31482ef049e0b340dc862107a2199409981370b061cd444e886918c104de5bd83a905da3f9400f4133807649fc3ad862916a2160c39a889923f20d5cacc81259852142c61d41178076018c04781ab002e01f404fc2ef2aed025601d809f002e513404a822101321edc318830e81df005c271925b03363114077409f8076027c08b810d8262477204fc03b021a116c04f875b002e0f94314856f09c6088490480632526197c0a5812505b204cc09b93a901ae0b141c4826106b2065404586ed0de217d209bc58305ae199408c83d7112a0dec00f4133a412088425583e5047e09040d68695025a1a2c10a924305ae4cac095ccf116a504962b7814b04420f9465082cf150e4ea499592430712440c10a8bc91a0d043601d8017012a049427083890219049601d856f002e02540a584e3188a4cac0774119969e2d1c7f98afe812b018c3d185a5017e007404a41178956) (q (ReplayFast.packedGroup 6 0x87e0ee8b4684330124100842e842746bc0ab919a840315acaa640398b0e079401c81da83eb07745a4415d889e05720acc44f02b10556227815483e7113c21d401f88be007a0ecc45d003d06ee289801e8373142c00f41b388b2007a0cdc457003d055e228801e82a7118c00f414b845607ca00cc3e50031049e0938736808f1544023406580ca0802090c4f707fd04361c781ba81eb17940cd40f382a6071a076c56f220601147ed40c5a42e53ac034405f88361f3a02dc0051812009201dc05b0d02055c3aa803b0db62c9c8b0910f01ea186c03f92a50dea200c2a4405b89f2017c97381f5043a00ec07684ad0f3a424c332805a80bf07d406282ed043a00ec27c805f116203cc39b816707ee1fe48fc81b2818b07d410e803b09f203149738057009a05840ec813a80b7003c176805b06d2000c0268bed1fca0482076c0db01e256c2062c1f5043a00ec27c805f009a02540dc813a80b7052c086403b80b6071c27c80ed03a6022472e803b03c6031400741f589f200fa087c6bf0d9503b6076805b09f2043a0bbc21f03e904be9b684b902ed03b627c805b025e074a02dc58b0db61d541b682130dfa18c41258595043203b402d424b8db61d5424d42138db61d5420c8391070e1bf41988243042508ee0ee8649152908c61f1878483fb040c0b786e31e9d077e08187610c6207f40d281df11060dac3e841fd83fa0b1c3b0876d0df907f63b086fe83bf085c006817281eb161c0fe40378cce00da073c4a7003d02e605c80a5018a02e604481df01ea071c04481df01ce3fcc05c41df838e02b404281df299e0132040c61d0102161c93b41ed8cfa07b48df422da52612140d58902842706b4080800e834f069c109422b833a0624766421f8342087a114c60904a101a60348481003d089e85f90bd0d12420210fc18f1d95086e0cc81a11fae099c76f42058872007a0fdc1d7023f022402b410d821a0d8c08f41f78d2a007a0e3c1c701124b9c5e5859e838f0224a6e8737024e077ca55821a8267107c00f40c5838e52f40978017026653740268085015e00fc1ba8035018a023a0e3c0ad005607dc09780170266081406081c683ef02b401581d3807e02241f6873683a302b41dc847b006a095416f8079009e074c445875702561f243c68086814b029401a81c507c2325a052c0ad014a04ac0e88bcb0099074616f8dd702760ee42b081fb081a021a052c0ad05be0a9c0da822703ee00bc0e8821f24b60294afb41d38782074c12a81c52855074e027864f05d60ee403c83c11116074c44787190a4e50ac3ab81c50522021a113c3c105fe0ccc2508e8d08ca1a9c0e280ad04aa01e49ca804d0ea6086e51f808683bf07147a2803480cf4f4403341378dc6277c37e823b115d03fe78995a0803f007ca26876101fd03ee07d95ca81ff2d1409b8b5d0436077c07f421b9ba6007a07fcb15026e2d7407f801f0d16086c5ad8e8b0c522a4a10dc0ff003e0fa4345826f15260d0c5a940ff9602086c07f8a930c52007a07fc21b003e0fa407f8b5b0d161f545a9421b96ba04de10d82ed07ae1a2c09b421b8436007a10ec74f009d086e3ad944c843314e4b19421596760b6c59542138306003a09ecf1709d23c4207ec4ab01f904de5ad823116a504b63ad86b9184a0d4c762962c824f02b4015859e824b1d5c0434119806a388404340f381e604641d680bc81e70ea41d980f281eb03d40ee8a8881e3034401a40b98246077407840798172021202ac113016a3f1c96e8f2e807714dc01d82150ae60154093810f0246023c0928119027a0ed41f3821305ca0bac03c800301e9043e973808880ab023c01d82150a6e14e40318205021e04bc2ec80cd018a015201dc12d026e0464044821500764b9a09bc125061a04dc03182158e6e03cc10a8124826f049c28681370ae603cc16582158faa048a109c125011e1b6c9a08fe4841f15ac9ae90d08413194433d4207828a0402102d4bd00c50806301940882fb05f47f3418b8c0e062a0fec82d0b31052e1b38369029504f608c8125026e128c09e41fb8c9e124438c41f9875a07744d4825e81fb161c07e41f5a05a063477941f39db6063480541f183da105c0f7d00b031e42620f6c41703d3067c0c4903083cb14e41524185830a45da0e1c5ad16c1060e2d4818281df03bc0c781a11d85060e0e1819703063b0a0f0c6670cd62f3a0efcb5b04d62d4a0edc61b266d02ee1eb80ba801b0f040064147897213040a341d585f60d9419140f781ee154a0e8c0ad009a2bac04241c7817e0ff40d441c585e600d40ea81c705e607140e885a1151602d4a658dc301b619f420b8f3d03ae0fc450e8245013233447b48b1508ba3d6a0eac1c705e607140e885a1151602d4a6584db0a0e105c7b241d1838a370c17a81d119a907160e282f3163d0746af6803190a6054c35c80312b85071e17a82f315f1071617982f515f21d84327871105ea0bcc16c80db038a0b540e3865f1f71071e054866707723f9458b41c58c9e1c4432f80c91eda18d458b40e183f23b6479d80e11f0907061bd8b030c9e2d920ddc39d005e0cc20dcc1bb0e6e0224acb80568367013404a8227010906be23b84aa833711d4024930a832b06640b24191a55e057a0c5c3450d261484367800110fe0b0498f400b801616c20bfc00b17ad003e005800e82eb) (ReplayFast.packedGroup 6 0x15c04a800b005600fc02680870eea049a02ac0550015015e0c6800b009e04ec3ab8c9700ab0f8406d80f10cfa05fc7cb403f815a3a2c026400b801600fa01ac11f01c6009c0078057005602e2005c04f07da01540e382ed07da038c02b83a9001647b40434027804e013c01a805580161d8a01ac027006a536404a800b00c500d60138055011200d402b8369007d00d60138055006a1e943fd95b7007d00d6088802700aa02240278035020a02140d184eb09ca015c01f83a9001602ec04340858106009c005803502f6009c04280550112023c1e7925b2a3a09ac78c8f4f20de01f463680c2810b009c005802700c60252013c04f0eba00d402a8089004e021405e8095009a02cc74587a723ee02747b880ac810b1d5c0274027806a009c02a8089009e041402b812b06a2049202ac1d7012a038c01381d7012a038c0278035020a04ac092850d06a200c46eb8056806b05ec01a80950b3e07ec0448085015a0bac02a80b500f206fc01f408582f600d42cf809503f600ec02780850eba013405987a723ee3dc408c4085806a025401d8063807e05b404240358076021c02780350eba071c071803f2b9e015a01ac03b009e1d8c01a80a502d2018a01ac04f00761d8c0438f7104ea00d2013c027001b09dc006821683d319f420b81e90206484c76d819f1de9085e10b82770276003c16a817305e607c633e81f0842f085c13b41759d86063c135416798f6067c645413b84ee1d8409d414b882e052a0b1c1a11ae1048e0ce8083034209aa031c05700f20082005c0e3009e018c04a800b0246059c042c15b0109018e0ba80e30112018c0b0821d007e013402b836907f21fe48fc95990109048e09187d502c509e62f584a884a30bbc73a40d38e1e0e841d1838f01a61c8210fc21f152909063b083bd0d820bfc4ef86ff04820cca118c63104a1038e39b80e300c64b9a0f7d14103b2453a00dd4df003507a60f481ee838b5504333923c81c7038c0c284c90171038e04481c7010a01340e281c7009a4b9c052823123e2021c1f080e31e8d071697381c5009e038c092427785ea01e20b8c6d11e2605c20a1cf29031e3d4207dc023002612e40a38143078e03ea12ad0b303124102129d14702ae453210dc429197d001e2c98006841301fc7a7810083f3070432f902e83a71d6c6124141a48649145d3814083a346ec0cd91ac815f0824544407384a6164c12c90bc801700fc10e804d05da074c0e886dd015e02542b481dd075a002c01a805707ee4e2c0fc87f90d4e04440d680730b7d074610e80950e6e01347458003015902be04a8161043a00fc0fd83eb009901ee10d909e80f3013c056807b03a201e203dc04f038a025412a80798eba0132010c0ad05d6013c04280790ca23d3403d8021299e021c3a9804c80f702b417580af009e1d7413b807b009a193c13d926510ce1a3203dc1c5015a0ec417580af009e1d743ab804d0c9e44dc18e8715272a221c1be91f700f509de02787570cce021a0b4c04f0eba1d5c321865f010e3dc401a82e502d2524213ac3dd05ca5244026864d010902f60fd80bc84ab02d412a82df0a6509c6102907e84a30264a5286fd03561db41c942478b0e585a0fac37909d6139c81f41b3a98606360ba802b05d602b20c2c017084105d6176803e82bb07d454b401f82ba09440ae8ee1003e40440c6818521e605d4873827502ba3b8400f9011031a0614879817521ce4dbc12341858de243d200fc15d1dc2007c0d090e2803f0574770801f21ce0614007401f82ba3b840d990e5003e09c4875827588d603720d9c27121d6057477081b304e243ac23880dc836706cca0d90e684e30574310825082bb0374138847708da11cc87590e721ca438c0ca8fd902ba139c274827721e63eac808415d84e211dc875847321ca11b487385fd25c609c4871885d252a09d40ae427789c613a41ca901084e3438c13890e7033643ac87a86f121e608f486e83451f0609c4873819b21d6055c87290f50de243cc27380f5098a1f0c94a815f04eb067c8294271a212037445190ef0c1e43ac0ec90e519a21a0c876426d8b5e44220c2c1b301ba0614872847104d906160bd8185086e020c20e847d02f61bbc878826f899637a492e8154830b05d4879414d829a13a40c2426b9da20634800414f82a20344588413b8ade005c8b08420806309bc5a4803116de569c582813b05aa2a5c05a81b129962db438185892ab22cec1358761081210340e28b2b07b20bec3278486806309bc5a4813b0ec2102416c81c505ea0f743348b0500622db41dc864f029d00c61378b4902761d8420481c505ea2c1412a80f30062200c0f38b2b152e2da459d83b103624fda018c7610b4200c420482f52bd909be09d8b5f04ea09c42b68a9704de210c5b7427181e62cac1d4813b05da09c45d6848316de0db401d844516762da458c82e905b6160440f957884eb2d7c1388b6d04664e841e983d5160a2cec0018b18842b0fb409d8117152e2d7c43587a90ff209c41378b6f04ea2db4176836d01e6085213ac3ed0276045c54b8b5f10d61ec4449928e84e30fb409d81dd03c62a5c08b8a2884df0eb45d683ed03e9019e1f2806684d70eec1dc8a8884d32a4405b8b4684bb2a445a38413169d09660ec90a284a742b40ec90cc849713ac803422b8b0e16742cc846d2a01)))) (q (q (ReplayFast.packedGroup 6 0x2a086d111001503fe0ed800a81fb20dc00540f790e2002a078c1e5001502c6058800a807b00f400540a18142002a074c1170015038e674800a81b7443c00540d38a0e002a066d1850015030e429800a81834cdc00540bfaa0a002a05ecb27001502ee868800a8173513400540b3a206002a057d33f001502b6994800a814f3ff400540a58b0e002a04fc56b001502762c4800a81371d6c005408f8eaa002a045c59d001502262cc800a810f165c00540618b22002a02cc56f0015015e2b6800a805f1d84005402d961a3a2c5bd40219086002a00dc1930b4d001e02b8397000e00360068c96800f002c386870f0a8a14f42cc854f0746152c00380570c120fec355804b005e00b402c801b05de02fc00780870122008403080e91e31018600580830a7a15141d1854f0a961664003870b00c2003a043c24d004e040c03e80cc80b3002c01685450a7a16641d1854f0a96001c386870f00ae18241fd86ab005e4eb49d482f7188a57b404380590cc2045c007816f004d016600583970a8a0e8c2a7854b0a7a1664003870f07421c34385839d013211b42398239001e572c16b84d7248619dc376808b06aa05bc02c40878016151429e85990746153c2a5800700ae00bc1ce94df0666034c00786ed02de009c372846d00b3041402c819f12e900b600585450a7a16641d1854f0a96001c386870f00ae18241fd802f073a08a4124809908da11cc0488087275a023cae583330d7e1bb4044802c811f1c3c2a2853d0a96135c37680d9011313f4112810527621c1a043c00b0a9e0e8c2a585450a7a1664007808300ae0fec355804b000e00bc1d083970e121c2c14e80bf050a51940748f1905a6018637281e880b338542738e2680af002c02b85450746153c2a5853d0b32001c02c870d0e1e1824017853d0a9602643db81ab00c2135c37d842b0576082a030c3930c3a036202cc00b00ae15141d1854f0a9614f42cc8007005e1c3c3868397073a182402c81ab035a040c030807f0eda1bec043810f005a083421e835902f1021e386802f07421c240a495d300960a8c543870900db07040704061835a06ac081803f0726014c199814880b3002c2a283a30a9e152c29e8599000e026402bc00b0a8a0e8c2a7854b0a7a1664003802f073a015c02c846d021a0ccc0228061253213fc08287610dda01b2030c02f073a1b041994059801e059c007819d0111015e1d1854b0a8a14f4007802f07421c2402c8061010e03fc0a293ed0546015c044c16318f5015e0eb819d00ad01860c9819718f50166005854f0746152c2a2853d0b32003c003870d0e121c2c2398089023a018404794652ba6026c02c8d1b1b1e25a46c583210bcd026e00585450a7a16640f181d7098e1d8455a40958a1a00c2047c00b0a8a0e8c2a7854b0a7a1664003846d001e00bc1d0870b05460a7478982ef03da4bb4123817080c31c2432f808f00c202bc0eb81131a35023e6c381931a6d02262a2853d005e0e841d187090a9603fc0a293ed054607ac0e08cdc810f346c0ce8c7280db0a644ba40578e1202bc32f8c9e803b033401a40038016000c1128221003a015c03680890dd6170429780a10796021c11a8d048113002c1e5856f036a1c2c2c480f70399021e005801b001e08840b9802680db002c0018221003600740b983cb006a003c053956b046a009a00ec00b0006088c01d801d0442006c1e5856f2aae002c00d8027001d00760058587044a088c17785dd0796095c2b781b5046a184cab5801d09824a34053961505a5015e02b80350016161c00182230442006c1e5856f019a1304aab850080af002c0018221003605cc11182ef1ee20f2c12b8089001e060c043806d0c62015a044c00b000608940508223079608f411a86fb0c2655ac2f480bf0cb2170401095d280af41ac02b4087893e18cca3a406da4e600fa028c6010342063c767404fa8de002a001c08900da013c013800b079615bc35580c1010e006c2c38599009e01b4308800300a10226005806d010e161c027800300360f2c2b786ab07f6166406080ef00a34a0c78c82730de20142043c00b00363dc4002804f001e027c0dd407983c60fd2036c00b0036003a027c2ef009d018e80084e92121013e00583cb04ae15bc35593a5059a0fa40058079079615bc35593a505a2021400583cb0ade1aac06080bf00360fec03c800300c6013c7b88087013601b43188140810f02440029351095607d2042c075262501e6005800300c6006c2b7858700de01140a384ff06b64cda037c00b079651ba031c00b00360f2c2b7866d25d90146177824e809f002c00d804f00de0144031406f8016028430a9505003611042ee85f304a1018e005804f01425414189860f095601a2027c00b014216e4a8283130ade1d6c25d801b001e000c7b8804f007e1834304805701fa05ca02bc50300ab06ec002404f80160154050804f04a1015600584bf2a0a006c03785f2809f002c2b783cb0142189c3ad813f0df90136275901a8007002c00d800302d65414ae1403f88fa07da013c123004e067c0ba40358f46002a015c19d201d009e13581231d8d004e0cf90048023004c0088043062d008618b8043050a031a005c02702c2002c01580790016013c3ae800b009e1d5c005818d00aa10041c5802b006a00fc06780f1236e490c9278020807f) (q (ReplayFast.packedGroup 6 0x2d603d80a50836006c0079299014e006c02ac06100aa003a053d09303323f3204fc0a50a5101ee053801b001e096c0308055814a01ea00dc00f0532015404f8061017202d405e801b0c620b1c37f401b8a6e042409381c100363fd205ec0f3017e04e205ac09f00c202d205cc299013e018405380b5801e062401540a7814a14dc20d82672426008e01180c6813f003c0cf80a5033a011451e82671de5015600780a500a9026605e808300d60092019c0250066070c0a885d704662d02048c097012200a2049c10701a9004e009902c810702e4236808a808700ac0218181030e3f5a021c17d213d00e602e800e805700ac0079037033e403a015d047013e00ac7678473207a0264824817b0072024a015c083034e026482480830086410c053901700561a72053c0992092020c021803f0c6641348218881013241240418043007e4fbc262809f10ba4a540158154813f12ac8234099a08e06bc82384ab1d9e00ac823846b2086003c02e8099209a1bbc827850309ce001204cd04708e209bc81e404381163b3c0a981ab0086403a049c1651f85010e236800f033a3b3a00ac015008603b2039c6650532029c0398667011b075c54f40738cce28c2029c15115fa02d45474049800a030c012403387ea2d2a00fc65f019207040f58f28802f026400b803900a612ac8a780730336012421891490b5e03e200bc03900ba005c0028d9f018206bc02e803322823f8407f9080802f023427181cb04e200e400b84e30396023404980f50d86090c00f862100ba081407b91331fbe028c18d81c51649024e04684e30396024c89f84e7228a1bc41294093811a06e427181cb002e00e402e815720fe057408786f309b9023627181cb08ee4524273808b0de2455a039d141229e44d40ca8fe08073069404c803900a6485a01cc4ab012605ec01c86f100e6023201cc05d007207d40024093813202e2035d0bb09d2403a02ec05d0159019637080ca80bb019402e4063895602b202ec1ab035a02b408b84aa808b048c0b0805d02f6027c8df8045019a01ac271806306b601d2035d001212611dc2369095212201ac2fe8092819b027c800812302c20174286909308ee11cc2369095211e424403585fd03e6205442f92e2813f00f40bd819303123f0404f80cd0a1a009421080f181e60512066c03d0061027e0c4812302c200f402e902d08da04b42818473205200c426586ed0249024e0f98813252a056203ad00100c613ac08d876f00e900f60498189205a048c0b0805d08da04ac08c8105029a01840498473013e033401e86ed09ae12f40c4809f02f603c4048861f03f104660498189206d024e091816100ba424c23680630256016a03ac461001101760918161037605ec02e8093000a0464012405d8246058402e84ab024605840bd813f00ea4f1c51e91be82c33b1c135413187be478a003c38f000d013698f804c824b062481940f185324002068cf6f03323e72057c0d1162d00ce019818480e701cc024805d086202b42d780af01f200140788125114a332a039c049011603c4017809b001e01740928283250e04c403980eb03a1031e08480c70165052615f8f5c828f075c54c4133942604cc56341078972041a0a0c147028205220afc19f21ad05268ea868722c5051e8e7814182821a0c344916482834744342915a8267054454c4127a9b2042432f40c588364bba049c0a5013e10fa039c0af05720312029c0530132024c218842f04da049a029c05300cb0264255405389c6022c0298065048608f437886f3233a45b406e91230316466a032c0ad014a021c04c8073015e00cc032821e80a704cc04c80a5010e014c04580af006601940a08245048603742ef80ad043e42fc840821b0de655920a0c05700e646ec10f81b303de0bd40e04133813202bc019825900ca02b410f40eb84760972065c02f0df902360a081612329019604c805d00a600cc0bd8065048a090c06e808d0266032c1328c630f724a54271815e81970264019805300ba01941228243011a04cc06e84e302f60324065819118c502360468f57053e18fa046d14115e603ac7d14065813201740468065028e4aac0a040eb81d6428a0a3c09900ba0194046919502ae4aac8d5406581320174029803300ca2bcc22681d923321a0c8cb4065813201740a380dd029201949b7814102c3055c8d5406583b211348de912b1f52032403282651dc905268cc91970d0646520a3c23f042105060cd81d9231903fe266815c818312e408f405381820504057805301fe01a40d2805704c603c405284ff00d213bc88440ff81161bc407f80f1014a13f403f80f1014a022c378959309f9050604581410dda06b4060805704c6029407884fd013244220a0c1410182015c19b82030cbd05060d680a5011603c40a086f1023613f20a0c0af0182015c63e80ad035a06a413c8033028201cc0ae86fb0ece084c26784cb1fd505060d681a9018202bc13c805708f213ec37d940f1755014e02987c6827f45b40ab9172824f04ac25c81a5024d002e120800a80e701cc005413b83a6002a096c22b001504aeb1a800a81ab035400541278402002a092c2190015047e987800a823b091c0054119a936002a040c0810015045e0ef800a81db03b400540398072002a089c237001500ce019800a822304b4005410f841e) (ReplayFast.packedGroup 6 0x1fc3b68059010e12ac235800d001e00840da800702021bec0818f4f087a13d42a980ab004a007c025806c803f00340148f7f04c2036400f400b8cce1614241800b0911004e009802b002e009c016401781b6023c00b402b804e0024009800f005a03dc01d802b006100b65bd8a9f08262d9a009c027001209740098bac8057143400240278002015c04d80888007442c00140258c7a19da00fc0590269006e2a580fa80270eb4009401580b2049a008c0110029001e0038d7c801b0174074400b8cce193423380e529220dcc7f24009800200bc05d802f247e000400d80cb001a002c031876d024200bc071805d2666009431792ed02e608bc0db86df015e002400f80270e12015c1e182a8804f037c32f82b2803f006c065800d00ba002c03181730dbe0cec33e9333005e1db431792ed003e1bfc17a80a10bde31f40a0400980020034012802f01c602bc00d80cb00ba0cec33e801f007202dc01b8008804b000400d80cb001a4ccc00f802f0dfe018c01c800b01c601743b6862f05421db419d822f286619f4068803703c202dc78b8f0f1e36444c78a400d8072003400fc001005e006c06586ff00c600e400580e300ba051448181c9065e123499a8519049a0bd404b87d12b5a000408b8027005e038c02e802d004a49e400f813d00a600aa00fc001005e038c0a7801e805b020c049401b8c62018a005c05d001e0004017800b0dc6032c92c812f003600bc00586e30196091411e81308037000402e802f01c6002c09b82068017002c000802f01c655fc064400b805e55fc000800b007200bc071801b004e197c0f581c10285009e000802f01c6017460480f08037002c01c800d805e010a005c03900160404000801b005e009c02e800b242611cc23b9259294a06dc0858065023e003438480570786011c34d400d80720034012401b800200bc01380fd003601c492c8631294a49e4156402780ba031400dc0390202002e000805d083600bc071805f00164a62006c02f012a000405d40099fee06648c44001800200e4006802f0012057c8c4400d8036000402e809d082e0f84039800d0001002600080d307c20034069800100ba029404e802d001200bc0139351069a1284086838900be0522013c001005e029401c801b03ae009c02e803302e62a3c0a8802a80670004017805d014a0d34250805f056100b600080390326006a004c0010036029401c809d03ae034c0048061238e2a2401993510dc2079c946802c8067002400d80010072075c0698061238e2a2404e808d004e3fec3648a8f03ce0c44016ca9d0c9e3fd2013c01b014a000401c8421028d006e05280010036009408283c3069a009c000805d014a006c210802501e6016c0a28039022a05cc0998fbe804f029400d802501e6016c02486a7000200e45b48b2d03aa2cf200dc001007206ec0048061000200e400d8c09004e048c01e80990f69009e000803900ba045c053401b8002025401c4009815a000600080090136022c00bc23109550026000809d014a06140048a9f15220bb40098bad0476524a009c3a9056a03cc5464009814a00040c2800904ba00240528001030a03cc5928269002e00c40098562802f000404d82310221004e0528005096602740048b510e0a06c42bc87b10a6a2d1a004c2ed03ba0eb48f6800903ba000404e854500262ccc0798b7b005a0f14033840b082e2c8405487d70ff20ada009c09d000200241d681dd05da029400280130ff2209412f83f716420e04110801b005a06f4ac782ef019e199400b957701cd006e04e81b100020294002857900360854259899b0f6214d45b3401b813614dc2a086b9027652947734013875a077404e87a918f22d9a004c3ad03ba0bb404e85d70a9a056c3fb91f72a822d9a000c0130002006c040800f014a14dc2a08027242e1dbc236846109ae136435c826706ba0294002809d0011009e00980010036003c0528209004e1bfc0308176804f060c26a806900c20142009c01b001e0294307811b24ee01fc0134001803600040098055000200cc00d800f014a0404116890324ee49e403d40338036003c05280b10252159c0138013814a01aa000c05501e6006c040800f014a001404e8001016204a42b38027242e046c3b7846d08c20d74004c01300f200ca000c05501e6006c040800f014a001414c8001083605cc03f85670eda121494c92d524ee04041c385b90c4a11b4a9e89d5047e48ec113400181de0c3404080a5242e046c3b7846d08c2218400485f7049646fc03a832f01ba17543b9885b10b24ab433f81ff000201040264055801e021414c8145237e015400d80a500fe1db424292770b7616bc31286c501361bf2042c00f0a6e02d408481cf010a027c0c14085816a013c1c583870a6e073c084805500360204052811b010a4e9416b82f7258502d602a801b0102003c052809d092e572c7a7927726264a4c06b85bb0b5e1b1404d94a12a3a496c045937908da0b440a540558036029402a849724ee49e4949807b8c4a1bea02ac01b001e029402a818300d7485c08d876f08da118437d4055803602943b694750909006e02a801b014a0014665805500360294002806100d5015600d805500f5029e0528541023e040423980c480f702d403d80a50836006c00780b90d821f3c05340b9814a1504089826704b5))) (q (ReplayFast.packedGroup 3 0xe5a78b5100162d1a000c001002200340078059010e12ac0108007000a000c0f84005800a11b40774005804e197c0049397000a070412a84e9201100460008059010e12ac00680270012007c2368071002200540818267003a024408e81c10cbe006c0114015803e00440068027001201bc02780b3002a0e2429480190382008e17b93b121090046038800d0022016497692830045007e000800d00b2021c255801f004a009c32f800f0c6200fc080863328ea07f40e08c4500ee0382012c00100b2021c255803500de040c00e807d0c6209341459576800706d4001401f80fe007c03781030039007e00080270cbe) (q (ReplayFast.packedGroup 1 0x9c004800f0532078c02c80210005001607580a308a6000a000c01300020044006800f00b200840138009000600141b38044800b2d0c59c800b1681) (ReplayFast.packedGroup 0 0x8003001a00240028017014500160048003001a009c39680048007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40033 : (runProg 6 (evenMask 217) (s40033,get4 s40033 0) p40033).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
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
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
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
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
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
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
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
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [12, 60] 0 1 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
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
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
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
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 53] [12] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 23] [12] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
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
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [60] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6397 := (m.poolC false [17, 63] [12] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6445 := (m.poolC false [18, 63] [12] 0 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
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
  have Z6473 := (m.poolC false [23, 53] [12] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6481 := (m.poolC false [23, 57] [12] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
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
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 53] [12] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 57] [12] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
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
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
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
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h8 h15 h39 h44 h56 h64 h72 h79 h80 h84 h92 h102 h103 h108 h120 h124
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u40 := (R u56 (R u39 (R u8 Z2040 8) 39) 56)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s40033 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3619,(R (R Z7296 u80 80) u92 92),(R u1 Z3 1)⟩,⟨Z908,Z4730,Z908,Z908⟩,⟨(R (R Z1653 u80 80) u92 92),Z5632,(R (R Z1653 u80 80) u92 92),(R (R Z1653 u80 80) u92 92)⟩,⟨(R u49 Z2587 49),Z6480,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u65 Z130 65),Z3861,(R (R Z7426 u40 40) u80 80),(R u65 Z130 65)⟩,⟨Z1122,Z5040,Z1122,Z1122⟩,⟨(R Z1870 u108 108),Z5978,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R Z2839 u103 103),Z6674,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z429,(R (R Z4195 u15 15) u79 79),(R Z7530 u64 64),Z429⟩,⟨(R u93 Z1286 93),(R (R Z5212 u15 15) u79 79),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2238 u108 108),Z6124,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3105,(R Z6848 u40 40),Z3105,Z3105⟩⟩,⟨⟨Z568,Z4432,(R (R (R Z7711 u40 40) u64 64) u92 92),Z568⟩,⟨(R u29 Z1476 29),Z5426,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 (R u39 Z2393 39) 45),(R Z6328 u80 80),(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,⟨Z3352,(R (R Z7074 u40 40) u80 80),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3679,(R Z7332 u92 92),(R u65 Z27 65)⟩,⟨(R u84 Z967 84),(R (R Z4925 u15 15) u79 79),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1729,Z5688,Z1729,Z1729⟩,⟨Z2628,(R Z6518 u92 92),Z2628,Z2628⟩⟩,⟨⟨Z218,Z3886,(R Z7444 u80 80),Z218⟩,⟨Z1145,Z5088,Z1145,Z1145⟩,⟨(R (R u39 Z1998 39) u40 40),Z6014,(R (R u39 Z1998 39) u40 40),(R (R u39 Z1998 39) u40 40)⟩,⟨(R u113 Z2934 113),(R Z6706 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z485,(R (R (R Z4219 u15 15) u79 79) u102 102),Z7588,Z485⟩,⟨Z1327,(R (R Z5234 u15 15) u79 79),Z1327,Z1327⟩,⟨(R (R u44 Z2266 44) u60 60),Z6185,(R (R u44 Z2266 44) u60 60),(R (R u44 Z2266 44) u60 60)⟩,⟨Z3199,(R Z6902 u80 80),Z3199,Z3199⟩⟩,⟨⟨(R u44 Z585 44),Z4512,Z7757,(R u44 Z585 44)⟩,⟨(R u93 Z1497 93),(R Z5475 u102 102),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2490 49),Z6356,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3428,Z7128,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3741,Z7365,(R u1 Z45 1)⟩,⟨(R u84 Z1028 84),Z4965,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1801,Z5742,Z1801,Z1801⟩,⟨Z2731,(R Z6566 u64 64),Z2731,Z2731⟩⟩,⟨⟨Z290,Z4095,(R (R Z7464 u40 40) u80 80),Z290⟩,⟨Z1182,Z5126,Z1182,Z1182⟩,⟨(R u109 Z2122 109),Z6054,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u124 Z2988 124),(R Z6763 u64 64),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z506,Z4314,(R Z7644 u40 40),Z506⟩,⟨Z1365,(R (R Z5256 u15 15) u79 79),Z1365,Z1365⟩,⟨(R u109 Z2318 109),Z6228,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3246,(R Z6944 u80 80),Z3246,Z3246⟩⟩,⟨⟨Z693,Z4552,(R (R Z7807 u40 40) u64 64),Z693⟩,⟨(R u93 Z1529 93),Z5536,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2515 113),(R Z6400 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3500,(R Z7177 u92 92),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3800,(R Z7409 u80 80),(R u1 Z92 1)⟩,⟨(R u93 Z1088 93),Z4997,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1834,(R Z5894 u80 80),Z1834,Z1834⟩,⟨(R Z2785 u102 102),(R Z6600 u64 64),(R Z2785 u102 102),(R Z2785 u102 102)⟩⟩,⟨⟨(R u8 Z354 8),Z4146,(R Z7500 u64 64),(R u8 Z354 8)⟩,⟨(R u8 Z1209 8),(R Z5159 u102 102),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R Z2188 u108 108),Z6088,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u124 Z3034 124),Z6794,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z541,Z4368,Z7680,Z541⟩,⟨Z1412,(R (R (R Z5279 u15 15) u79 79) u102 102),Z1412,Z1412⟩,⟨(R u45 Z2335 45),(R Z6292 u64 64),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u124 Z3309 124),(R Z7010 u40 40),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩,⟨⟨Z793,(R Z4619 u102 102),Z793,Z793⟩,⟨(R u93 Z1581 93),Z5597,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2549 113),(R Z6446 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3575,(R Z7230 u40 40),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3637,(R Z7302 u80 80),(R u1 Z10 1)⟩,⟨(R u84 Z923 84),Z4907,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R (R Z1657 u80 80) u92 92),Z5645,(R (R Z1657 u80 80) u92 92),(R (R Z1657 u80 80) u92 92)⟩,⟨(R u49 Z2591 49),Z6486,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u8 Z159 8),Z3874,(R Z7431 u80 80),(R u8 Z159 8)⟩,⟨Z1132,(R (R Z5058 u15 15) u79 79),Z1132,Z1132⟩,⟨(R (R Z1920 u102 102) u103 103),(R Z5986 u92 92),(R (R Z1920 u102 102) u103 103),(R (R Z1920 u102 102) u103 103)⟩,⟨(R u56 Z2853 56),Z6681,(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4200 u15 15) u79 79),(R Z7540 u40 40),(R u65 Z446 65)⟩,⟨(R u93 Z1299 93),(R (R Z5217 u15 15) u79 79),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u44 Z2243 44),Z6132,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z6862 u40 40) u64 64),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u44 Z572 44),Z4452,(R (R Z7729 u64 64) u92 92),(R u44 Z572 44)⟩,⟨(R u93 Z1485 93),Z5433,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2411 109),(R Z6334 u80 80),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3366,(R Z7079 u80 80),Z3366,Z3366⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3686,(R Z7343 u92 92),(R u65 Z31 65)⟩,⟨(R u84 Z971 84),(R (R Z4930 u15 15) u79 79),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1737,Z5715,Z1737,Z1737⟩,⟨(R u84 Z2664 84),(R (R Z6532 u64 64) u92 92),(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4055 u15 15) u79 79),(R Z7450 u80 80),(R u65 Z232 65)⟩,⟨Z1149,Z5103,Z1149,Z1149⟩,⟨(R (R (R Z2078 u72 72) u102 102) u103 103),Z6022,(R (R (R Z2078 u72 72) u102 102) u103 103),(R (R (R Z2078 u72 72) u102 102) u103 103)⟩,⟨Z2965,(R Z6716 u80 80),Z2965,Z2965⟩⟩,⟨⟨Z491,(R (R Z4230 u15 15) u79 79),(R Z7604 u64 64),Z491⟩,⟨Z1343,(R (R (R Z5238 u15 15) u79 79) u102 102),Z1343,Z1343⟩,⟨(R u45 Z2299 45),Z6196,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3208,Z6927,Z3208,Z3208⟩⟩,⟨⟨(R (R (R Z614 u80 80) u92 92) u108 108),(R Z4520 u102 102),(R Z7767 u64 64),(R (R (R Z614 u80 80) u92 92) u108 108)⟩,⟨(R u29 Z1501 29),Z5494,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2496 49),Z6366,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3452,(R Z7146 u40 40),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3761,(R Z7387 u64 64),(R u65 Z65 65)⟩,⟨(R (R u84 Z1037 84) u92 92),Z4974,(R (R u84 Z1037 84) u92 92),(R (R u84 Z1037 84) u92 92)⟩,⟨(R Z1814 u103 103),(R Z5754 u102 102),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2744,Z6578,Z2744,Z2744⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),Z4116,(R Z7475 u80 80),(R (R Z297 u72 72) u102 102)⟩,⟨Z1193,Z5133,Z1193,Z1193⟩,⟨Z2145,Z6062,Z2145,Z2145⟩,⟨Z3018,Z6770,Z3018,Z3018⟩⟩,⟨⟨Z510,Z4326,(R Z7652 u40 40),Z510⟩,⟨Z1374,(R (R Z5261 u15 15) u79 79),Z1374,Z1374⟩,⟨(R u109 Z2322 109),Z6244,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3260,Z6973,Z3260,Z3260⟩⟩,⟨⟨Z714,Z4582,(R (R Z7811 u40 40) u64 64),Z714⟩,⟨(R u93 Z1533 93),Z5546,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2519 113),Z6412,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3527,(R (R Z7191 u80 80) u92 92),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3829,(R Z7413 u80 80),(R u1 Z102 1)⟩,⟨Z1101,Z5005,Z1101,Z1101⟩,⟨Z1848,Z5954,Z1848,Z1848⟩,⟨(R u56 Z2796 56),(R Z6612 u40 40),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R u8 Z359 8),Z4152,(R Z7504 u40 40),(R u8 Z359 8)⟩,⟨(R u56 Z1216 56),Z5172,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u44 Z2198 44),(R Z6098 u64 64),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3044,(R Z6817 u64 64),Z3044,Z3044⟩⟩,⟨⟨Z548,Z4384,(R Z7687 u64 64),Z548⟩,⟨Z1425,(R (R Z5292 u15 15) u79 79),Z1425,Z1425⟩,⟨(R u45 Z2339 45),(R Z6301 u80 80),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3319,Z7023,Z3319,Z3319⟩⟩,⟨⟨(R u8 Z797 8),Z4655,(R u8 Z797 8),(R u8 Z797 8)⟩,⟨(R u93 Z1594 93),Z5602,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2553 113),Z6454,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3586,Z7248,Z3586,Z3586⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3644,Z7308,(R u65 Z19 65)⟩,⟨Z927,(R Z4912 u102 102),Z927,Z927⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5658,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2605 113),(R Z6492 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u84 Z177 84),Z3878,(R (R Z7435 u80 80) u92 92),(R u84 Z177 84)⟩,⟨Z1136,(R (R Z5062 u15 15) u79 79),Z1136,Z1136⟩,⟨(R Z1945 u40 40),Z5994,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R (R u56 (R Z2866 u40 40) 56) u64 64),Z6690,(R (R u56 (R Z2866 u40 40) 56) u64 64),(R (R u56 (R Z2866 u40 40) 56) u64 64)⟩⟩,⟨⟨Z459,(R (R Z4207 u15 15) u79 79),(R Z7544 u40 40),Z459⟩,⟨Z1311,(R (R Z5223 u15 15) u79 79),Z1311,Z1311⟩,⟨(R u44 Z2249 44),Z6154,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3158,Z6885,Z3158,Z3158⟩⟩,⟨⟨Z577,Z4474,Z7736,Z577⟩,⟨(R u93 Z1489 93),Z5441,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2469,(R Z6341 u80 80),Z2469,Z2469⟩,⟨Z3395,(R Z7094 u64 64),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3729,(R Z7349 u92 92),(R u1 Z36 1)⟩,⟨Z988,(R (R Z4936 u15 15) u79 79),Z988,Z988⟩,⟨(R Z1761 u102 102),(R Z5720 u102 102),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u124 (R u84 Z2674 84) 124),Z6546,(R u124 (R u84 Z2674 84) 124),(R u124 (R u84 Z2674 84) 124)⟩⟩,⟨⟨(R u8 Z250 8),Z4070,(R Z7455 u80 80),(R u8 Z250 8)⟩,⟨Z1165,Z5113,Z1165,Z1165⟩,⟨(R (R (R Z2082 u72 72) u102 102) u120 120),Z6030,(R (R (R Z2082 u72 72) u102 102) u120 120),(R (R (R Z2082 u72 72) u102 102) u120 120)⟩,⟨(R u124 Z2973 124),(R Z6730 u64 64),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨Z498,(R (R Z4235 u15 15) u79 79),(R Z7631 u64 64),Z498⟩,⟨(R Z1354 u92 92),(R (R Z5245 u15 15) u79 79),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u45 Z2305 45),(R Z6204 u40 40),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R Z3233 u64 64),(R (R Z6935 u80 80) u92 92),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4529,(R Z7774 u40 40),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1505 29),Z5516,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2507 113),Z6380,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3458,(R Z7150 u40 40),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3765,(R Z7398 u80 80),(R u65 Z69 65)⟩,⟨(R (R u84 Z1041 84) u92 92),Z4981,(R (R u84 Z1041 84) u92 92),(R (R u84 Z1041 84) u92 92)⟩,⟨(R u44 Z1820 44),(R Z5800 u102 102),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u56 Z2750 56),Z6586,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R u39 (R u8 Z310 8) 39),(R (R Z4122 u15 15) u79 79),(R Z7481 u80 80),(R u39 (R u8 Z310 8) 39)⟩,⟨Z1197,Z5141,Z1197,Z1197⟩,⟨Z2156,(R Z6070 u40 40),Z2156,Z2156⟩,⟨(R Z3024 u60 60),(R (R Z6782 u80 80) u92 92),(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨Z522,(R Z4336 u102 102),(R Z7662 u40 40),Z522⟩,⟨Z1383,(R (R Z5267 u15 15) u79 79),Z1383,Z1383⟩,⟨(R u109 Z2326 109),Z6260,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3293,(R Z6987 u92 92),Z3293,Z3293⟩⟩,⟨⟨(R Z720 u80 80),(R Z4594 u102 102),(R Z7839 u64 64),(R Z720 u80 80)⟩,⟨Z1553,Z5567,Z1553,Z1553⟩,⟨(R u49 Z2524 49),Z6428,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3533,(R Z7198 u80 80),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3843,(R Z7418 u80 80),(R u65 Z116 65)⟩,⟨Z1108,Z5011,Z1108,Z1108⟩,⟨Z1856,Z5962,Z1856,Z1856⟩,⟨(R u39 Z2807 39),(R Z6624 u40 40),(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨(R u8 Z367 8),Z4168,Z7509,(R u8 Z367 8)⟩,⟨Z1229,Z5182,Z1229,Z1229⟩,⟨Z2207,Z6106,Z2207,Z2207⟩,⟨(R u124 Z3083 124),(R Z6828 u64 64),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R Z560 u79 79),Z4414,(R (R Z7696 u64 64) u92 92),(R Z560 u79 79)⟩,⟨(R (R Z1439 u20 20) u60 60),(R (R Z5298 u15 15) u79 79),(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨(R u109 Z2361 109),(R (R Z6308 u80 80) u92 92),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3326,(R Z7053 u80 80),Z3326,Z3326⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4670,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1627,Z5610,Z1627,Z1627⟩,⟨(R u113 Z2557 113),(R Z6462 u40 40),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3595,Z7261,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3671,Z7320,(R u65 Z23 65)⟩,⟨(R Z957 u20 20),Z4920,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5673 u102 102),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2615 113),(R (R Z6504 u40 40) u92 92),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u84 Z187 84),Z3882,(R (R Z7440 u80 80) u92 92),(R u84 Z187 84)⟩,⟨Z1141,(R (R Z5067 u15 15) u79 79),Z1141,Z1141⟩,⟨(R Z1950 u40 40),Z6006,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u113 Z2921 113),(R Z6698 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z478,(R (R Z4214 u15 15) u79 79),Z7568,Z478⟩,⟨Z1319,(R (R Z5228 u15 15) u79 79),Z1319,Z1319⟩,⟨(R u44 Z2257 44),Z6172,(R u44 Z2257 44),(R u44 Z2257 44)⟩,⟨(R Z3182 u64 64),(R Z6893 u40 40),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u44 Z581 44),Z4494,(R Z7744 u40 40),(R u44 Z581 44)⟩,⟨(R u93 Z1493 93),Z5458,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R (R Z2484 u80 80) u108 108),(R (R Z6347 u64 64) u80 80),(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,⟨Z3417,(R Z7117 u64 64),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3735,Z7353,(R u1 Z41 1)⟩,⟨(R u84 Z1021 84),(R Z4957 u102 102),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u39 Z1770 39),Z5733,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2713 113),Z6554,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u8 Z263 8),Z4080,(R Z7459 u80 80),(R u8 Z263 8)⟩,⟨Z1173,(R Z5118 u102 102),Z1173,Z1173⟩,⟨(R u109 Z2110 109),(R Z6044 u80 80),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u124 Z2984 124),(R Z6747 u64 64),(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨Z502,(R (R Z4248 u15 15) u79 79),(R Z7640 u92 92),Z502⟩,⟨Z1358,(R (R (R Z5249 u15 15) u79 79) u102 102),Z1358,Z1358⟩,⟨(R u109 Z2314 109),Z6218,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3242,(R Z6940 u80 80),Z3242,Z3242⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4546,(R Z7795 u64 64),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1509 29),Z5526,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2511 113),Z6388,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3493,(R Z7166 u64 64),Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z88,Z3793,(R (R Z7403 u40 40) u80 80),Z88⟩,⟨(R u93 Z1076 93),Z4990,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u44 Z1827 44),(R Z5816 u102 102),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R (R Z2781 u102 102) u120 120),Z6594,(R (R Z2781 u102 102) u120 120),(R (R Z2781 u102 102) u120 120)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4132,(R Z7486 u80 80),(R (R Z349 u72 72) u103 103)⟩,⟨Z1201,Z5150,Z1201,Z1201⟩,⟨(R Z2184 u108 108),Z6081,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u124 Z3030 124),(R Z6788 u80 80),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R Z534 u15 15),Z4352,(R (R Z7666 u40 40) u64 64),(R Z534 u15 15)⟩,⟨(R Z1408 u92 92),(R (R Z5272 u15 15) u79 79),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u45 Z2331 45),Z6276,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3300,Z6995,Z3300,Z3300⟩⟩,⟨⟨Z789,(R Z4602 u102 102),(R Z7848 u64 64),Z789⟩,⟨(R u29 Z1564 29),Z5586,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2529 49),Z6436,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3540,Z7203,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3854,(R (R Z7422 u64 64) u80 80),(R u65 Z126 65)⟩,⟨Z1117,(R Z5023 u102 102),Z1117,Z1117⟩,⟨(R Z1865 u108 108),(R Z5970 u80 80),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R Z2835 u120 120),Z6660,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R (R u8 Z378 8) u40 40),Z4184,(R (R Z7521 u64 64) u92 92),(R (R u8 Z378 8) u40 40)⟩,⟨Z1254,(R (R Z5208 u15 15) u79 79),Z1254,Z1254⟩,⟨Z2233,Z6116,Z2233,Z2233⟩,⟨(R u124 (R (R Z3101 u92 92) u108 108) 124),Z6839,(R u124 (R (R Z3101 u92 92) u108 108) 124),(R u124 (R (R Z3101 u92 92) u108 108) 124)⟩⟩,⟨⟨(R Z564 u79 79),Z4426,(R (R Z7704 u64 64) u92 92),(R Z564 u79 79)⟩,⟨(R u29 Z1472 29),(R (R Z5306 u15 15) u79 79),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2382,(R Z6316 u80 80),Z2382,Z2382⟩,⟨Z3337,(R Z7070 u80 80),Z3337,Z3337⟩⟩,⟨⟨(R Z904 u20 20),Z4688,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R Z1631 u64 64),(R Z5619 u102 102),(R Z1631 u64 64),(R Z1631 u64 64)⟩,⟨(R u49 Z2576 49),Z6473,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3615,(R Z7291 u64 64),Z3615,Z3615⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3620,(R Z7298 u80 80),(R u1 Z5 1)⟩,⟨(R u84 Z920 84),Z4732,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R Z1654 u92 92),Z5637,(R Z1654 u92 92),(R Z1654 u92 92)⟩,⟨(R u49 Z2588 49),Z6481,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z141,Z3866,(R Z7428 u80 80),Z141⟩,⟨Z1124,Z5042,Z1124,Z1124⟩,⟨(R u45 (R u39 Z1873 39) 45),Z5980,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u56 Z2841 56),Z6676,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4196 u15 15) u79 79),(R Z7531 u40 40),(R u65 Z434 65)⟩,⟨(R u93 Z1287 93),(R (R (R Z5213 u15 15) u79 79) u102 102),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2239 u108 108),(R Z6126 u92 92),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6850,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u44 Z569 44),Z4442,(R (R Z7722 u64 64) u92 92),(R u44 Z569 44)⟩,⟨(R u29 Z1477 29),Z5429,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2394 45),(R Z6329 u80 80),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3355,(R Z7076 u80 80),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3680,(R Z7335 u40 40),(R u65 Z28 65)⟩,⟨(R u84 Z968 84),(R (R Z4926 u15 15) u79 79),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1734,Z5697,Z1734,Z1734⟩,⟨(R (R Z2652 u20 20) u60 60),(R Z6520 u92 92),(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨(R u65 Z221 65),Z4050,(R (R Z7445 u40 40) u80 80),(R u65 Z221 65)⟩,⟨Z1146,(R Z5093 u102 102),Z1146,Z1146⟩,⟨(R (R u39 Z2000 39) u40 40),Z6016,(R (R u39 Z2000 39) u40 40),(R (R u39 Z2000 39) u40 40)⟩,⟨(R u113 Z2939 113),(R Z6708 u64 64),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z486,(R (R (R Z4220 u15 15) u79 79) u102 102),(R Z7589 u40 40),Z486⟩,⟨Z1330,(R (R Z5235 u15 15) u79 79),Z1330,Z1330⟩,⟨(R (R u44 Z2267 44) u60 60),Z6186,(R (R u44 Z2267 44) u60 60),(R (R u44 Z2267 44) u60 60)⟩,⟨Z3205,Z6912,Z3205,Z3205⟩⟩,⟨⟨Z586,Z4514,(R Z7758 u64 64),Z586⟩,⟨(R u93 Z1498 93),(R Z5476 u102 102),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2492 49),(R Z6360 u92 92),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3430,(R Z7129 u40 40),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3756,(R Z7369 u64 64),(R u65 Z62 65)⟩,⟨(R u84 Z1031 84),Z4967,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1811,Z5745,Z1811,Z1811⟩,⟨Z2734,(R Z6567 u64 64),Z2734,Z2734⟩⟩,⟨⟨(R Z294 u72 72),Z4099,(R (R Z7465 u40 40) u80 80),(R Z294 u72 72)⟩,⟨Z1183,Z5127,Z1183,Z1183⟩,⟨Z2133,Z6055,Z2133,Z2133⟩,⟨Z2991,(R Z6764 u80 80),Z2991,Z2991⟩⟩,⟨⟨Z507,Z4316,Z7649,Z507⟩,⟨Z1368,(R (R Z5257 u15 15) u79 79),Z1368,Z1368⟩,⟨(R u109 Z2319 109),(R Z6232 u64 64),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3254,(R (R Z6945 u64 64) u80 80),Z3254,Z3254⟩⟩,⟨⟨Z694,Z4564,(R Z7808 u40 40),Z694⟩,⟨(R u93 Z1530 93),Z5537,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2516 113),Z6402,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3503,(R Z7187 u64 64),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3823,(R (R Z7410 u64 64) u80 80),(R u1 Z99 1)⟩,⟨Z1091,Z5001,Z1091,Z1091⟩,⟨(R u44 Z1838 44),Z5907,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R (R Z2786 u102 102) u120 120),(R Z6608 u40 40),(R (R Z2786 u102 102) u120 120),(R (R Z2786 u102 102) u120 120)⟩⟩,⟨⟨(R u8 Z355 8),Z4147,(R Z7501 u92 92),(R u8 Z355 8)⟩,⟨(R u56 Z1210 56),(R Z5160 u102 102),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z2189,Z6090,Z2189,Z2189⟩,⟨(R u124 Z3035 124),(R Z6798 u40 40),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z542,Z4374,(R Z7681 u64 64),Z542⟩,⟨Z1414,(R (R (R Z5280 u15 15) u79 79) u102 102),Z1414,Z1414⟩,⟨(R u45 Z2336 45),(R Z6294 u80 80),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R Z3314 u120 120),(R Z7011 u40 40),(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩,⟨⟨(R u8 Z794 8),(R Z4620 u102 102),(R u8 Z794 8),(R u8 Z794 8)⟩,⟨(R u93 Z1583 93),Z5598,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2550 113),(R Z6448 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3581,Z7233,Z3581,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3639,(R Z7303 u80 80),(R u1 Z11 1)⟩,⟨(R u84 Z924 84),Z4909,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R (R Z1658 u80 80) u92 92),Z5653,(R (R Z1658 u80 80) u92 92),(R (R Z1658 u80 80) u92 92)⟩,⟨(R u113 Z2602 113),Z6488,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z165 u20 20),Z3875,(R Z7432 u80 80),(R Z165 u20 20)⟩,⟨Z1133,(R (R Z5059 u15 15) u79 79),Z1133,Z1133⟩,⟨Z1931,(R Z5988 u92 92),Z1931,Z1931⟩,⟨(R (R u56 (R Z2861 u40 40) 56) u64 64),Z6682,(R (R u56 (R Z2861 u40 40) 56) u64 64),(R (R u56 (R Z2861 u40 40) 56) u64 64)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4202 u15 15) u79 79),(R Z7541 u40 40),(R u65 Z447 65)⟩,⟨Z1304,(R (R Z5220 u15 15) u79 79),Z1304,Z1304⟩,⟨(R u44 Z2244 44),Z6134,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6876,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z573,Z4462,(R (R Z7731 u64 64) u92 92),Z573⟩,⟨(R u93 Z1486 93),(R Z5434 u102 102),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2420 109),(R Z6336 u80 80),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3375,(R Z7080 u80 80),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3688,(R Z7344 u92 92),(R u65 Z32 65)⟩,⟨(R u84 Z972 84),(R (R Z4931 u15 15) u79 79),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1752,Z5716,Z1752,Z1752⟩,⟨(R u124 Z2668 124),Z6534,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4056 u15 15) u79 79),(R Z7451 u80 80),(R u65 Z233 65)⟩,⟨Z1154,Z5108,Z1154,Z1154⟩,⟨(R (R (R (R Z2079 u72 72) u102 102) u103 103) u120 120),Z6024,(R (R (R (R Z2079 u72 72) u102 102) u103 103) u120 120),(R (R (R (R Z2079 u72 72) u102 102) u103 103) u120 120)⟩,⟨(R Z2967 u60 60),(R Z6723 u40 40),(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨Z492,(R (R Z4231 u15 15) u79 79),(R Z7606 u40 40),Z492⟩,⟨Z1350,(R (R Z5240 u15 15) u79 79),Z1350,Z1350⟩,⟨(R u45 Z2300 45),Z6198,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3209,(R Z6932 u80 80),Z3209,Z3209⟩⟩,⟨⟨(R (R (R Z616 u80 80) u92 92) u108 108),Z4526,(R Z7770 u40 40),(R (R (R Z616 u80 80) u92 92) u108 108)⟩,⟨(R u29 Z1502 29),Z5501,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2502 49),Z6368,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3454,(R Z7147 u40 40),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3762,Z7390,(R u65 Z66 65)⟩,⟨(R u84 Z1038 84),Z4978,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1815,Z5777,Z1815,Z1815⟩,⟨(R u56 Z2746 56),Z6580,(R u56 Z2746 56),(R u56 Z2746 56)⟩⟩,⟨⟨(R Z298 u102 102),Z4118,(R Z7477 u80 80),(R Z298 u102 102)⟩,⟨Z1194,Z5137,Z1194,Z1194⟩,⟨(R u44 Z2150 44),Z6064,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R Z3021 u60 60),(R Z6771 u40 40),(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨Z511,Z4328,Z7655,Z511⟩,⟨Z1375,(R (R Z5262 u15 15) u79 79),Z1375,Z1375⟩,⟨(R u109 Z2323 109),Z6248,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3261,(R Z6974 u40 40),Z3261,Z3261⟩⟩,⟨⟨Z715,Z4584,(R (R Z7816 u40 40) u64 64),Z715⟩,⟨(R u93 Z1534 93),Z5550,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2521 113),Z6414,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3528,(R Z7192 u80 80),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3830,(R Z7414 u80 80),(R u1 Z103 1)⟩,⟨Z1102,Z5006,Z1102,Z1102⟩,⟨Z1850,Z5956,Z1850,Z1850⟩,⟨(R u56 (R u39 Z2797 39) 56),(R Z6614 u40 40),(R u56 (R u39 Z2797 39) 56),(R u56 (R u39 Z2797 39) 56)⟩⟩,⟨⟨(R u8 Z361 8),(R Z4156 u102 102),Z7506,(R u8 Z361 8)⟩,⟨(R u56 (R u8 Z1217 8) 56),Z5173,(R u56 (R u8 Z1217 8) 56),(R u56 (R u8 Z1217 8) 56)⟩,⟨(R u44 Z2199 44),(R Z6100 u64 64),(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨Z3051,(R Z6821 u40 40),Z3051,Z3051⟩⟩,⟨⟨Z554,(R Z4388 u102 102),(R Z7688 u92 92),Z554⟩,⟨(R (R Z1435 u20 20) u60 60),(R (R Z5293 u15 15) u79 79),(R (R Z1435 u20 20) u60 60),(R (R Z1435 u20 20) u60 60)⟩,⟨(R u109 Z2356 109),(R Z6302 u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3320,Z7029,Z3320,Z3320⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4656,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1604 u79 79),Z5603,(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R u113 Z2554 113),Z6456,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3589,(R Z7249 u40 40),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3647,(R Z7312 u40 40),(R u65 Z20 65)⟩,⟨Z929,Z4915,Z929,Z929⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5666,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2612 113),(R Z6496 u92 92),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u84 Z181 84),Z3879,(R (R (R Z7436 u40 40) u80 80) u92 92),(R u84 Z181 84)⟩,⟨Z1137,(R (R Z5063 u15 15) u79 79),Z1137,Z1137⟩,⟨(R Z1946 u40 40),Z5996,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u49 Z2895 49),Z6692,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z471,(R (R Z4210 u15 15) u79 79),(R (R Z7545 u40 40) u64 64),Z471⟩,⟨Z1315,(R (R Z5224 u15 15) u79 79),Z1315,Z1315⟩,⟨(R u44 Z2251 44),Z6156,(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨(R Z3179 u64 64),(R Z6886 u80 80),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u44 Z578 44),Z4476,(R Z7740 u64 64),(R u44 Z578 44)⟩,⟨(R u93 Z1490 93),Z5443,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2475,(R Z6343 u80 80),Z2475,Z2475⟩,⟨Z3399,(R Z7099 u40 40),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3730,(R Z7350 u92 92),(R u1 Z37 1)⟩,⟨(R u84 Z1016 84),Z4952,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1762,(R Z5723 u102 102),Z1762,Z1762⟩,⟨Z2681,Z6548,Z2681,Z2681⟩⟩,⟨⟨(R u8 Z259 8),Z4074,(R Z7456 u80 80),(R u8 Z259 8)⟩,⟨Z1167,Z5114,Z1167,Z1167⟩,⟨(R u45 Z2084 45),Z6034,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u124 Z2975 124),(R Z6740 u40 40),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z499,(R (R Z4236 u15 15) u79 79),(R Z7634 u92 92),Z499⟩,⟨(R Z1355 u92 92),(R (R Z5246 u15 15) u79 79),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u45 Z2310 45),Z6212,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R Z3234 u64 64),(R Z6936 u80 80),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4532,(R (R Z7775 u40 40) u64 64),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1506 29),Z5521,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2508 113),Z6382,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3488,(R (R Z7151 u40 40) u64 64),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3767,(R Z7399 u80 80),(R u65 Z70 65)⟩,⟨Z1042,(R Z4982 u102 102),Z1042,Z1042⟩,⟨Z1821,(R Z5806 u102 102),Z1821,Z1821⟩,⟨Z2754,Z6588,Z2754,Z2754⟩⟩,⟨⟨(R u39 Z316 39),(R (R Z4123 u15 15) u79 79),(R (R Z7482 u64 64) u80 80),(R u39 Z316 39)⟩,⟨Z1198,Z5142,Z1198,Z1198⟩,⟨Z2180,(R Z6071 u40 40),Z2180,Z2180⟩,⟨(R u124 Z3026 124),(R Z6783 u80 80),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z528,Z4342,(R Z7663 u40 40),Z528⟩,⟨Z1386,(R (R (R Z5268 u15 15) u79 79) u102 102),Z1386,Z1386⟩,⟨(R u109 Z2328 109),(R Z6264 u40 40),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3294,(R (R Z6991 u64 64) u92 92),Z3294,Z3294⟩⟩,⟨⟨(R Z721 u80 80),(R Z4595 u102 102),Z7844,(R Z721 u80 80)⟩,⟨(R u29 Z1554 29),Z5576,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2525 49),Z6430,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3534,(R Z7199 u80 80),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3847,(R Z7419 u80 80),(R u65 Z117 65)⟩,⟨Z1111,Z5014,Z1111,Z1111⟩,⟨Z1857,Z5964,Z1857,Z1857⟩,⟨Z2828,(R (R Z6628 u40 40) u64 64),Z2828,Z2828⟩⟩,⟨⟨(R u8 Z370 8),Z4170,Z7510,(R u8 Z370 8)⟩,⟨(R u84 Z1232 84),Z5185,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨Z2209,Z6108,Z2209,Z2209⟩,⟨(R u124 Z3089 124),(R (R Z6831 u40 40) u92 92),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R Z561 u79 79),Z4418,(R (R Z7697 u40 40) u92 92),(R Z561 u79 79)⟩,⟨(R u29 Z1468 29),(R (R Z5301 u15 15) u79 79),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2362 109),(R Z6310 u80 80),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3328,(R Z7067 u64 64),Z3328,Z3328⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4671,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1628 u64 64),Z5611,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2558 113),(R Z6464 u40 40),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3596,Z7285,Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3672,Z7322,(R u65 Z24 65)⟩,⟨(R Z958 u20 20),(R (R Z4922 u15 15) u79 79),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5675 u102 102),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2616 113),(R Z6512 u92 92),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z189 u72 72),Z3883,(R (R Z7441 u80 80) u92 92),(R Z189 u72 72)⟩,⟨Z1142,(R (R Z5068 u15 15) u79 79),Z1142,Z1142⟩,⟨(R u39 Z1989 39),Z6008,(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R u113 Z2927 113),(R Z6700 u64 64),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z481,(R (R Z4215 u15 15) u79 79),Z7576,Z481⟩,⟨Z1321,(R (R Z5229 u15 15) u79 79),Z1321,Z1321⟩,⟨(R u44 Z2260 44),(R Z6176 u80 80),(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨Z3183,Z6895,Z3183,Z3183⟩⟩,⟨⟨Z582,Z4496,(R Z7745 u40 40),Z582⟩,⟨(R u93 Z1494 93),Z5459,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R Z2485 u80 80),(R (R Z6348 u64 64) u80 80),(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3418,(R (R Z7120 u40 40) u92 92),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3737,Z7356,(R u1 Z42 1)⟩,⟨(R u84 Z1022 84),Z4959,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1789,Z5736,Z1789,Z1789⟩,⟨(R u113 Z2714 113),Z6556,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z267,Z4084,(R (R Z7460 u64 64) u80 80),Z267⟩,⟨Z1178,Z5121,Z1178,Z1178⟩,⟨(R u109 Z2115 109),Z6046,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u124 Z2985 124),Z6748,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨Z503,(R (R Z4250 u15 15) u79 79),(R Z7641 u92 92),Z503⟩,⟨(R Z1359 u92 92),(R (R Z5251 u15 15) u79 79),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u109 Z2315 109),Z6220,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3243,(R Z6941 u80 80),Z3243,Z3243⟩⟩,⟨⟨Z671,Z4548,(R Z7803 u40 40),Z671⟩,⟨(R u29 Z1510 29),Z5527,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2512 113),Z6392,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3495,Z7168,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3794,(R Z7406 u80 80),(R u1 Z89 1)⟩,⟨(R u93 Z1077 93),Z4991,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1828,Z5846,Z1828,Z1828⟩,⟨(R Z2782 u120 120),Z6596,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u103 103),Z4134,(R (R Z7488 u64 64) u80 80),(R (R (R Z350 u72 72) u79 79) u103 103)⟩,⟨Z1203,Z5155,Z1203,Z1203⟩,⟨(R Z2185 u108 108),Z6082,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u124 Z3031 124),(R Z6789 u80 80),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R Z535 u15 15),Z4362,(R Z7677 u64 64),(R Z535 u15 15)⟩,⟨(R Z1409 u92 92),(R (R Z5275 u15 15) u79 79),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u45 Z2332 45),Z6280,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u124 Z3302 124),Z6997,(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩,⟨⟨Z790,(R Z4603 u102 102),Z790,Z790⟩,⟨(R u29 Z1566 29),Z5588,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2530 49),Z6440,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3543,(R Z7207 u40 40),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3855,(R (R Z7423 u80 80) u92 92),(R u65 Z127 65)⟩,⟨Z1118,(R Z5024 u102 102),Z1118,Z1118⟩,⟨(R Z1866 u108 108),(R Z5972 u80 80),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R (R Z2836 u103 103) u120 120),Z6664,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R (R u8 Z379 8) u40 40),Z4186,Z7522,(R (R u8 Z379 8) u40 40)⟩,⟨(R u29 Z1255 29),(R (R Z5209 u15 15) u79 79),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2235,Z6118,Z2235,Z2235⟩,⟨(R u124 (R (R Z3102 u92 92) u108 108) 124),(R Z6840 u40 40),(R u124 (R (R Z3102 u92 92) u108 108) 124),(R u124 (R (R Z3102 u92 92) u108 108) 124)⟩⟩,⟨⟨Z565,Z4428,(R (R Z7706 u40 40) u92 92),Z565⟩,⟨(R u29 Z1473 29),(R (R Z5312 u15 15) u79 79),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2383 45),(R (R Z6318 u40 40) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3339,(R (R Z7071 u80 80) u92 92),Z3339,Z3339⟩⟩,⟨⟨(R Z905 u20 20),Z4692,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R Z1632 u64 64),(R Z5620 u102 102),(R Z1632 u64 64),(R Z1632 u64 64)⟩,⟨(R u49 Z2577 49),Z6474,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3616,(R Z7292 u64 64),Z3616,Z3616⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3632,(R (R Z7299 u40 40) u80 80),(R u1 Z7 1)⟩,⟨(R u84 Z921 84),(R (R Z4904 u15 15) u79 79),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R (R Z1655 u80 80) u92 92),Z5638,(R (R Z1655 u80 80) u92 92),(R (R Z1655 u80 80) u92 92)⟩,⟨(R u49 Z2589 49),Z6482,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u8 Z146 8),Z3868,(R Z7429 u80 80),(R u8 Z146 8)⟩,⟨Z1128,Z5046,Z1128,Z1128⟩,⟨(R u45 (R u39 Z1886 39) 45),Z5982,(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨(R u56 Z2844 56),Z6678,(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4198 u15 15) u79 79),Z7537,(R u65 Z440 65)⟩,⟨(R u93 Z1292 93),(R (R Z5215 u15 15) u79 79),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2240 u108 108),(R Z6128 u92 92),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z6855 u64 64),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z570,Z4444,(R Z7725 u92 92),Z570⟩,⟨(R u29 Z1483 29),Z5430,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 (R u39 Z2396 39) 45),(R Z6330 u80 80),(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,⟨Z3357,(R Z7077 u80 80),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3682,Z7341,(R u65 Z29 65)⟩,⟨(R u84 Z969 84),(R (R Z4927 u15 15) u79 79),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1735,Z5701,Z1735,Z1735⟩,⟨(R u124 Z2662 124),(R Z6524 u92 92),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R u65 Z226 65),Z4052,(R Z7447 u80 80),(R u65 Z226 65)⟩,⟨Z1147,Z5096,Z1147,Z1147⟩,⟨(R (R u39 Z2001 39) u40 40),Z6018,(R (R u39 Z2001 39) u40 40),(R (R u39 Z2001 39) u40 40)⟩,⟨Z2942,(R Z6710 u64 64),Z2942,Z2942⟩⟩,⟨⟨Z488,(R (R Z4226 u15 15) u79 79),(R Z7596 u64 64),Z488⟩,⟨Z1332,(R (R Z5236 u15 15) u79 79),Z1332,Z1332⟩,⟨(R (R u44 Z2268 44) u60 60),Z6188,(R (R u44 Z2268 44) u60 60),(R (R u44 Z2268 44) u60 60)⟩,⟨Z3206,Z6913,Z3206,Z3206⟩⟩,⟨⟨Z593,(R Z4518 u102 102),Z7761,Z593⟩,⟨(R u93 Z1499 93),(R Z5479 u102 102),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2493 49),Z6362,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3434,Z7131,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3758,(R Z7375 u40 40),(R u65 Z63 65)⟩,⟨(R u84 Z1034 84),Z4968,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨(R Z1812 u103 103),Z5746,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u56 Z2737 56),(R Z6568 u64 64),(R u56 Z2737 56),(R u56 Z2737 56)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z4104,(R (R Z7466 u40 40) u80 80),(R (R Z295 u72 72) u102 102)⟩,⟨Z1184,(R Z5129 u102 102),Z1184,Z1184⟩,⟨Z2136,Z6056,Z2136,Z2136⟩,⟨Z2997,Z6766,Z2997,Z2997⟩⟩,⟨⟨Z508,Z4318,Z7650,Z508⟩,⟨Z1369,(R (R Z5258 u15 15) u79 79),Z1369,Z1369⟩,⟨(R u109 Z2320 109),(R Z6236 u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3258,(R Z6951 u40 40),Z3258,Z3258⟩⟩,⟨⟨Z695,Z4566,(R Z7809 u40 40),Z695⟩,⟨(R u93 Z1531 93),Z5544,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2517 113),Z6404,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3505,(R Z7189 u80 80),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3826,(R Z7411 u80 80),(R u1 Z100 1)⟩,⟨Z1095,Z5002,Z1095,Z1095⟩,⟨Z1845,Z5935,Z1845,Z1845⟩,⟨Z2787,(R Z6609 u40 40),Z2787,Z2787⟩⟩,⟨⟨(R u8 Z356 8),Z4148,Z7502,(R u8 Z356 8)⟩,⟨(R u56 (R u8 Z1211 8) 56),(R Z5163 u102 102),(R u56 (R u8 Z1211 8) 56),(R u56 (R u8 Z1211 8) 56)⟩,⟨(R u44 Z2196 44),Z6092,(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨Z3038,(R Z6805 u64 64),Z3038,Z3038⟩⟩,⟨⟨Z546,Z4378,(R Z7684 u64 64),Z546⟩,⟨Z1416,(R (R (R Z5283 u15 15) u79 79) u102 102),Z1416,Z1416⟩,⟨(R u45 Z2337 45),(R Z6296 u80 80),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3317,(R Z7012 u40 40),Z3317,Z3317⟩⟩,⟨⟨(R u8 Z795 8),Z4651,(R u8 Z795 8),(R u8 Z795 8)⟩,⟨(R u93 Z1590 93),(R Z5599 u102 102),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2551 113),(R Z6450 u92 92),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3582,(R (R Z7240 u40 40) u92 92),Z3582,Z3582⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3641,(R Z7305 u80 80),(R u1 Z16 1)⟩,⟨(R u84 Z925 84),Z4910,(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5656,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2603 113),(R Z6489 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u84 Z175 84),Z3876,(R (R Z7433 u64 64) u80 80),(R u84 Z175 84)⟩,⟨Z1134,(R (R Z5060 u15 15) u79 79),Z1134,Z1134⟩,⟨Z1942,Z5990,Z1942,Z1942⟩,⟨(R (R u56 (R Z2864 u40 40) 56) u64 64),Z6683,(R (R u56 (R Z2864 u40 40) 56) u64 64),(R (R u56 (R Z2864 u40 40) 56) u64 64)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4203 u15 15) u79 79),(R Z7542 u40 40),(R u65 Z452 65)⟩,⟨Z1307,(R (R Z5221 u15 15) u79 79),Z1307,Z1307⟩,⟨(R u44 Z2246 44),Z6148,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6882 u64 64),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u44 Z574 44),Z4464,(R Z7733 u40 40),(R u44 Z574 44)⟩,⟨(R u93 Z1487 93),Z5436,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2435,(R Z6338 u80 80),Z2435,Z2435⟩,⟨Z3392,(R (R Z7081 u64 64) u80 80),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3725,(R (R Z7345 u40 40) u92 92),(R u65 Z34 65)⟩,⟨Z979,(R (R Z4932 u15 15) u79 79),Z979,Z979⟩,⟨(R Z1759 u102 102),(R Z5718 u102 102),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u124 (R u84 Z2669 84) 124),Z6536,(R u124 (R u84 Z2669 84) 124),(R u124 (R u84 Z2669 84) 124)⟩⟩,⟨⟨Z244,Z4062,(R (R Z7452 u64 64) u80 80),Z244⟩,⟨Z1155,Z5109,Z1155,Z1155⟩,⟨(R (R (R (R Z2080 u72 72) u102 102) u103 103) u120 120),(R Z6026 u64 64),(R (R (R (R Z2080 u72 72) u102 102) u103 103) u120 120),(R (R (R (R Z2080 u72 72) u102 102) u103 103) u120 120)⟩,⟨(R Z2970 u60 60),Z6726,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z496,(R (R Z4232 u15 15) u79 79),(R (R Z7611 u40 40) u64 64),Z496⟩,⟨Z1352,(R (R Z5241 u15 15) u79 79),Z1352,Z1352⟩,⟨(R u45 Z2301 45),Z6200,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3211,(R Z6933 u80 80),Z3211,Z3211⟩⟩,⟨⟨(R (R (R Z617 u80 80) u92 92) u108 108),Z4527,(R Z7771 u40 40),(R (R (R Z617 u80 80) u92 92) u108 108)⟩,⟨(R u29 Z1503 29),Z5502,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2505 49),(R Z6370 u40 40),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3455,(R Z7148 u40 40),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3763,(R Z7396 u64 64),(R u65 Z67 65)⟩,⟨(R (R u84 Z1039 84) u92 92),Z4979,(R (R u84 Z1039 84) u92 92),(R (R u84 Z1039 84) u92 92)⟩,⟨(R Z1817 u103 103),Z5778,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u56 Z2748 56),Z6582,(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨(R (R Z299 u72 72) u102 102),Z4119,(R (R Z7478 u64 64) u80 80),(R (R Z299 u72 72) u102 102)⟩,⟨Z1195,Z5138,Z1195,Z1195⟩,⟨(R u44 Z2151 44),Z6066,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R Z3022 u60 60),Z6775,(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨Z512,Z4330,(R Z7659 u64 64),Z512⟩,⟨Z1377,(R (R Z5263 u15 15) u79 79),Z1377,Z1377⟩,⟨(R u109 Z2324 109),(R Z6252 u92 92),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3263,Z6977,Z3263,Z3263⟩⟩,⟨⟨(R Z718 u80 80),Z4586,Z7835,(R Z718 u80 80)⟩,⟨(R u93 Z1535 93),(R Z5554 u102 102),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨Z2522,Z6416,Z2522,Z2522⟩,⟨Z3530,(R (R Z7194 u40 40) u80 80),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3837,(R (R Z7415 u40 40) u80 80),(R u1 Z104 1)⟩,⟨Z1106,Z5007,Z1106,Z1106⟩,⟨Z1851,Z5958,Z1851,Z1851⟩,⟨(R u39 Z2803 39),(R Z6616 u40 40),(R u39 Z2803 39),(R u39 Z2803 39)⟩⟩,⟨⟨(R u8 Z364 8),Z4162,Z7507,(R u8 Z364 8)⟩,⟨(R u56 (R u8 Z1221 8) 56),Z5176,(R u56 (R u8 Z1221 8) 56),(R u56 (R u8 Z1221 8) 56)⟩,⟨Z2203,Z6102,Z2203,Z2203⟩,⟨(R u124 Z3079 124),Z6824,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z558,Z4396,(R (R Z7689 u40 40) u92 92),Z558⟩,⟨(R (R Z1437 u20 20) u60 60),(R (R Z5296 u15 15) u79 79),(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R u109 Z2358 109),(R Z6304 u80 80),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3324,(R Z7030 u64 64),Z3324,Z3324⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4666,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1606,Z5606,Z1606,Z1606⟩,⟨(R u113 Z2555 113),Z6458,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3591,Z7251,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3649,Z7318,(R u65 Z21 65)⟩,⟨Z934,Z4916,Z934,Z934⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5670,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2613 113),(R Z6500 u92 92),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z182,Z3880,(R (R Z7438 u80 80) u92 92),Z182⟩,⟨Z1138,(R (R (R Z5064 u15 15) u79 79) u102 102),Z1138,Z1138⟩,⟨(R Z1947 u40 40),(R Z5998 u40 40),(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R u49 Z2907 49),Z6694,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z472,(R (R Z4211 u15 15) u79 79),Z7559,Z472⟩,⟨Z1316,(R (R Z5225 u15 15) u79 79),Z1316,Z1316⟩,⟨(R u44 Z2253 44),Z6164,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨(R Z3180 u64 64),Z6891,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z579,(R Z4478 u102 102),(R Z7742 u40 40),Z579⟩,⟨(R u93 Z1491 93),(R Z5445 u102 102),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R Z2482 u108 108),(R Z6344 u80 80),(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3410,(R Z7110 u40 40),Z3410,Z3410⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3732,(R Z7351 u92 92),(R u1 Z38 1)⟩,⟨(R u84 Z1018 84),Z4953,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R Z1763 u102 102),(R Z5724 u102 102),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u49 Z2682 49),Z6550,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u8 Z261 8),Z4078,(R Z7457 u80 80),(R u8 Z261 8)⟩,⟨Z1170,Z5116,Z1170,Z1170⟩,⟨(R u45 Z2090 45),Z6036,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u124 Z2976 124),Z6743,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z500,(R (R Z4246 u15 15) u79 79),(R (R Z7635 u40 40) u92 92),Z500⟩,⟨(R Z1356 u92 92),(R (R Z5247 u15 15) u79 79),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u45 Z2312 45),Z6214,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z3235 u64 64),(R Z6937 u80 80),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4534,(R Z7786 u64 64),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1507 29),Z5522,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2509 113),Z6384,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3489,(R Z7162 u64 64),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3771,(R (R Z7400 u80 80) u92 92),(R u65 Z71 65)⟩,⟨(R u29 Z1044 29),Z4984,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1822,(R Z5809 u102 102),Z1822,Z1822⟩,⟨Z2769,Z6590,Z2769,Z2769⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),(R (R Z4124 u15 15) u79 79),(R Z7484 u80 80),(R (R Z347 u72 72) u79 79)⟩,⟨Z1199,Z5143,Z1199,Z1199⟩,⟨Z2182,Z6078,Z2182,Z2182⟩,⟨(R u124 Z3028 124),(R Z6784 u80 80),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z532,Z4348,(R Z7664 u40 40),Z532⟩,⟨Z1406,(R (R Z5270 u15 15) u79 79),Z1406,Z1406⟩,⟨Z2329,Z6272,Z2329,Z2329⟩,⟨(R u124 Z3296 124),Z6992,(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨Z722,(R Z4596 u102 102),(R Z7845 u64 64),Z722⟩,⟨(R u29 Z1555 29),Z5579,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2526 49),Z6432,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3536,(R Z7200 u80 80),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3848,(R Z7420 u80 80),(R u65 Z118 65)⟩,⟨Z1114,Z5020,Z1114,Z1114⟩,⟨Z1860,Z5966,Z1860,Z1860⟩,⟨Z2831,Z6654,Z2831,Z2831⟩⟩,⟨⟨(R (R u8 Z376 8) u40 40),Z4172,(R Z7511 u64 64),(R (R u8 Z376 8) u40 40)⟩,⟨(R u84 Z1238 84),Z5186,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z2230,(R Z6110 u80 80),Z2230,Z2230⟩,⟨(R u124 (R Z3099 u108 108) 124),(R Z6835 u92 92),(R u124 (R Z3099 u108 108) 124),(R u124 (R Z3099 u108 108) 124)⟩⟩,⟨⟨Z562,Z4420,(R Z7699 u92 92),Z562⟩,⟨(R u29 Z1470 29),(R (R Z5302 u15 15) u79 79),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2365 109),(R Z6312 u80 80),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3331,(R Z7068 u80 80),Z3331,Z3331⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4672,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1629 u64 64),Z5615,(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨Z2574,Z6470,Z2574,Z2574⟩,⟨Z3613,(R Z7286 u64 64),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3675,Z7323,(R u65 Z25 65)⟩,⟨(R Z959 u20 20),(R (R Z4923 u15 15) u79 79),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1712,(R Z5678 u102 102),Z1712,Z1712⟩,⟨(R u113 Z2617 113),(R Z6514 u92 92),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z194,Z3884,(R (R Z7442 u80 80) u92 92),Z194⟩,⟨Z1143,(R (R Z5071 u15 15) u79 79),Z1143,Z1143⟩,⟨(R u39 Z1994 39),Z6010,(R u39 Z1994 39),(R u39 Z1994 39)⟩,⟨(R u113 Z2928 113),Z6702,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z482,(R (R Z4216 u15 15) u79 79),(R Z7577 u64 64),Z482⟩,⟨Z1322,(R (R Z5230 u15 15) u79 79),Z1322,Z1322⟩,⟨(R (R u44 Z2263 44) u60 60),Z6180,(R (R u44 Z2263 44) u60 60),(R (R u44 Z2263 44) u60 60)⟩,⟨Z3195,Z6896,Z3195,Z3195⟩⟩,⟨⟨(R u44 Z583 44),Z4506,(R Z7746 u40 40),(R u44 Z583 44)⟩,⟨(R u93 Z1495 93),(R Z5464 u102 102),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R (R Z2486 u80 80) u108 108),Z6352,(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,⟨Z3422,(R Z7124 u92 92),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3738,(R Z7361 u64 64),(R u1 Z43 1)⟩,⟨(R u84 Z1025 84),Z4961,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1799,Z5737,Z1799,Z1799⟩,⟨(R u113 Z2719 113),Z6560,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z272,(R Z4086 u102 102),(R (R Z7462 u40 40) u80 80),Z272⟩,⟨Z1180,Z5122,Z1180,Z1180⟩,⟨(R u109 Z2116 109),Z6048,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u124 Z2986 124),(R Z6749 u80 80),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z504,(R (R Z4251 u15 15) u79 79),(R (R Z7642 u64 64) u92 92),Z504⟩,⟨Z1360,(R (R Z5252 u15 15) u79 79),Z1360,Z1360⟩,⟨(R u109 Z2316 109),Z6222,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3244,(R Z6942 u80 80),Z3244,Z3244⟩⟩,⟨⟨Z682,Z4550,(R Z7804 u40 40),Z682⟩,⟨(R u93 Z1527 93),Z5532,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2513 113),Z6396,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3496,(R Z7169 u64 64),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3797,(R Z7407 u80 80),(R u1 Z90 1)⟩,⟨(R u93 Z1082 93),Z4992,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u44 Z1832 44),Z5868,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R (R Z2783 u102 102) u120 120),(R Z6598 u64 64),(R (R Z2783 u102 102) u120 120),(R (R Z2783 u102 102) u120 120)⟩⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u103 103),Z4136,Z7489,(R (R (R Z351 u72 72) u79 79) u103 103)⟩,⟨(R u8 Z1204 8),Z5156,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R Z2186 u108 108),Z6084,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u124 Z3032 124),(R Z6791 u80 80),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z536,Z4364,Z7678,Z536⟩,⟨(R Z1410 u92 92),(R (R Z5276 u15 15) u79 79),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u45 Z2333 45),Z6284,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u124 Z3303 124),(R Z7001 u40 40),(R u124 Z3303 124),(R u124 Z3303 124)⟩⟩,⟨⟨(R u8 Z791 8),(R Z4604 u102 102),(R u8 Z791 8),(R u8 Z791 8)⟩,⟨(R u29 Z1568 29),Z5592,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2531 49),Z6444,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3564,(R Z7227 u92 92),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3856,(R Z7424 u80 80),(R u65 Z128 65)⟩,⟨Z1119,(R Z5027 u102 102),Z1119,Z1119⟩,⟨(R Z1868 u108 108),Z5974,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R (R Z2837 u103 103) u120 120),Z6668,(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨Z406,Z4188,(R Z7523 u40 40),Z406⟩,⟨(R u29 Z1267 29),(R (R Z5210 u15 15) u79 79),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R Z2236 u108 108),Z6120,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u124 (R (R Z3103 u92 92) u108 108) 124),Z6842,(R u124 (R (R Z3103 u92 92) u108 108) 124),(R u124 (R (R Z3103 u92 92) u108 108) 124)⟩⟩,⟨⟨Z566,Z4429,(R (R Z7707 u40 40) u92 92),Z566⟩,⟨(R u29 Z1474 29),Z5424,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 (R u39 Z2384 39) 45),(R (R Z6320 u40 40) u80 80),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨Z3341,(R Z7072 u80 80),Z3341,Z3341⟩⟩,⟨⟨(R Z906 u20 20),Z4706,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1641,(R Z5623 u102 102),Z1641,Z1641⟩,⟨(R u49 Z2578 49),Z6476,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3617,(R Z7294 u80 80),Z3617,Z3617⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3633,(R Z7301 u80 80),(R u1 Z9 1)⟩,⟨(R u84 Z922 84),Z4906,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R Z1656 u80 80),Z5642,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u49 Z2590 49),Z6484,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u8 Z148 8),Z3873,(R Z7430 u80 80),(R u8 Z148 8)⟩,⟨Z1131,Z5050,Z1131,Z1131⟩,⟨(R u109 Z1917 109),Z5984,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u56 Z2847 56),Z6680,(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4199 u15 15) u79 79),(R Z7538 u64 64),(R u65 Z441 65)⟩,⟨(R u93 Z1293 93),(R (R Z5216 u15 15) u79 79),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2241,Z6130,Z2241,Z2241⟩,⟨(R u45 (R u29 Z3124 29) 45),(R Z6857 u40 40),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨Z571,Z4450,(R (R Z7726 u64 64) u92 92),Z571⟩,⟨(R u93 Z1484 93),Z5432,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2409 109),(R Z6332 u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3359,(R Z7078 u80 80),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3684,(R Z7342 u64 64),(R u65 Z30 65)⟩,⟨(R u84 Z970 84),(R (R (R Z4928 u15 15) u79 79) u102 102),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1736,Z5710,Z1736,Z1736⟩,⟨(R u124 (R u84 Z2663 84) 124),(R Z6528 u92 92),(R u124 (R u84 Z2663 84) 124),(R u124 (R u84 Z2663 84) 124)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4054 u15 15) u79 79),(R Z7449 u80 80),(R u65 Z227 65)⟩,⟨Z1148,Z5097,Z1148,Z1148⟩,⟨(R (R u39 Z2002 39) u40 40),Z6020,(R (R u39 Z2002 39) u40 40),(R (R u39 Z2002 39) u40 40)⟩,⟨Z2946,(R Z6712 u64 64),Z2946,Z2946⟩⟩,⟨⟨Z489,(R (R Z4227 u15 15) u79 79),(R Z7597 u40 40),Z489⟩,⟨Z1341,(R (R Z5237 u15 15) u79 79),Z1341,Z1341⟩,⟨(R u45 Z2297 45),(R Z6192 u92 92),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3207,(R Z6924 u40 40),Z3207,Z3207⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R Z4519 u102 102),(R Z7765 u64 64),(R (R Z613 u80 80) u108 108)⟩,⟨Z1500,Z5489,Z1500,Z1500⟩,⟨(R u49 Z2494 49),Z6364,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3451,(R Z7136 u64 64),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3759,(R (R Z7376 u40 40) u64 64),(R u65 Z64 65)⟩,⟨(R (R u84 Z1036 84) u92 92),(R Z4970 u102 102),(R (R u84 Z1036 84) u92 92),(R (R u84 Z1036 84) u92 92)⟩,⟨(R Z1813 u103 103),Z5752,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2743,(R Z6572 u40 40),Z2743,Z2743⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z4114,(R (R (R Z7467 u40 40) u64 64) u80 80),(R (R Z296 u72 72) u102 102)⟩,⟨Z1192,Z5132,Z1192,Z1192⟩,⟨Z2144,(R Z6058 u92 92),Z2144,Z2144⟩,⟨Z2999,(R Z6768 u92 92),Z2999,Z2999⟩⟩,⟨⟨Z509,Z4322,(R Z7651 u64 64),Z509⟩,⟨Z1370,(R (R (R Z5259 u15 15) u79 79) u102 102),Z1370,Z1370⟩,⟨(R u109 Z2321 109),Z6240,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3259,(R Z6963 u40 40),Z3259,Z3259⟩⟩,⟨⟨Z696,Z4568,(R Z7810 u40 40),Z696⟩,⟨(R u93 Z1532 93),Z5545,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2518 113),(R Z6408 u92 92),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3506,(R Z7190 u80 80),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3827,(R (R Z7412 u80 80) u92 92),(R u1 Z101 1)⟩,⟨Z1096,(R Z5003 u102 102),Z1096,Z1096⟩,⟨Z1847,Z5938,Z1847,Z1847⟩,⟨(R u56 (R u39 Z2795 39) 56),(R Z6610 u40 40),(R u56 (R u39 Z2795 39) 56),(R u56 (R u39 Z2795 39) 56)⟩⟩,⟨⟨(R u8 Z358 8),Z4150,Z7503,(R u8 Z358 8)⟩,⟨(R u8 Z1215 8),(R Z5164 u102 102),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u44 Z2197 44),Z6096,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z3043,Z6809,Z3043,Z3043⟩⟩,⟨⟨Z547,Z4380,(R Z7686 u64 64),Z547⟩,⟨Z1419,(R (R (R Z5284 u15 15) u79 79) u102 102),Z1419,Z1419⟩,⟨(R u45 Z2338 45),(R Z6300 u80 80),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3318,(R (R Z7015 u40 40) u64 64),Z3318,Z3318⟩⟩,⟨⟨Z796,Z4652,Z796,Z796⟩,⟨(R u93 Z1592 93),Z5601,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2552 113),(R Z6452 u92 92),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3585,(R (R Z7247 u64 64) u92 92),Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3642,(R (R Z7306 u64 64) u80 80),(R u1 Z18 1)⟩,⟨Z926,Z4911,Z926,Z926⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5657,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2604 113),(R Z6490 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z176,Z3877,(R (R Z7434 u80 80) u92 92),Z176⟩,⟨Z1135,(R (R Z5061 u15 15) u79 79),Z1135,Z1135⟩,⟨Z1943,Z5992,Z1943,Z1943⟩,⟨(R (R u56 (R Z2865 u40 40) 56) u64 64),(R Z6688 u64 64),(R (R u56 (R Z2865 u40 40) 56) u64 64),(R (R u56 (R Z2865 u40 40) 56) u64 64)⟩⟩,⟨⟨Z455,(R (R Z4206 u15 15) u79 79),(R Z7543 u40 40),Z455⟩,⟨Z1309,(R (R Z5222 u15 15) u79 79),Z1309,Z1309⟩,⟨(R u44 Z2247 44),Z6150,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6884,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u44 Z575 44),Z4470,Z7735,(R u44 Z575 44)⟩,⟨(R u93 Z1488 93),Z5437,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R (R Z2459 u40 40) u64 64),(R Z6340 u80 80),(R (R Z2459 u40 40) u64 64),(R (R Z2459 u40 40) u64 64)⟩,⟨Z3393,(R Z7087 u40 40),Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z35,Z3726,(R Z7348 u92 92),Z35⟩,⟨Z980,(R (R Z4935 u15 15) u79 79),Z980,Z980⟩,⟨(R Z1760 u102 102),(R Z5719 u102 102),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u84 Z2670 84),(R Z6538 u40 40),(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨Z247,Z4066,(R (R Z7453 u40 40) u80 80),Z247⟩,⟨Z1158,Z5110,Z1158,Z1158⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),(R Z6028 u64 64),(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,⟨Z2971,Z6727,Z2971,Z2971⟩⟩,⟨⟨Z497,(R (R Z4234 u15 15) u79 79),Z7625,Z497⟩,⟨Z1353,(R (R Z5242 u15 15) u79 79),Z1353,Z1353⟩,⟨(R u45 Z2303 45),(R Z6202 u40 40),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R Z3232 u64 64),(R Z6934 u80 80),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z618,Z4528,(R Z7773 u40 40),Z618⟩,⟨(R u29 Z1504 29),Z5514,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2506 113),(R Z6372 u40 40),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3456,(R Z7149 u40 40),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3764,(R Z7397 u64 64),(R u65 Z68 65)⟩,⟨(R (R u84 Z1040 84) u92 92),Z4980,(R (R u84 Z1040 84) u92 92),(R (R u84 Z1040 84) u92 92)⟩,⟨Z1818,(R Z5797 u102 102),Z1818,Z1818⟩,⟨(R u56 Z2749 56),Z6584,(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨Z300,Z4120,(R Z7480 u80 80),Z300⟩,⟨Z1196,(R Z5139 u102 102),Z1196,Z1196⟩,⟨(R u44 Z2152 44),Z6068,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R Z3023 u60 60),(R Z6778 u64 64),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z516,(R Z4334 u102 102),(R Z7661 u40 40),Z516⟩,⟨Z1380,(R (R Z5266 u15 15) u79 79),Z1380,Z1380⟩,⟨(R u109 Z2325 109),Z6256,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u124 Z3291 124),(R (R Z6984 u40 40) u92 92),(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨(R Z719 u80 80),Z4588,(R Z7836 u64 64),(R Z719 u80 80)⟩,⟨(R u93 Z1536 93),(R Z5558 u102 102),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2523 49),(R Z6420 u40 40),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3531,(R Z7197 u80 80),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3841,(R Z7417 u80 80),(R u65 Z115 65)⟩,⟨Z1107,Z5010,Z1107,Z1107⟩,⟨Z1854,Z5960,Z1854,Z1854⟩,⟨(R u39 Z2804 39),(R Z6617 u40 40),(R u39 Z2804 39),(R u39 Z2804 39)⟩⟩,⟨⟨(R u8 Z365 8),Z4164,Z7508,(R u8 Z365 8)⟩,⟨(R u84 Z1228 84),Z5177,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z2204,Z6104,Z2204,Z2204⟩,⟨(R u124 Z3080 124),Z6825,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R Z559 u79 79),Z4404,(R Z7691 u92 92),(R Z559 u79 79)⟩,⟨(R (R Z1438 u20 20) u60 60),(R (R Z5297 u15 15) u79 79),(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨(R u109 Z2359 109),(R (R Z6306 u80 80) u92 92),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3325,Z7049,Z3325,Z3325⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4668,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1623,Z5607,Z1623,Z1623⟩,⟨(R u113 Z2556 113),Z6460,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3594,(R Z7256 u64 64),Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3651,(R Z7319 u64 64),(R u65 Z22 65)⟩,⟨Z936,Z4919,Z936,Z936⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5671,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2614 113),(R (R Z6502 u40 40) u92 92),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u84 Z183 84),Z3881,(R (R Z7439 u80 80) u92 92),(R u84 Z183 84)⟩,⟨Z1140,(R (R Z5066 u15 15) u79 79),Z1140,Z1140⟩,⟨(R Z1948 u40 40),(R Z6000 u40 40),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2916,Z6696,Z2916,Z2916⟩⟩,⟨⟨Z475,(R (R Z4212 u15 15) u79 79),(R Z7567 u92 92),Z475⟩,⟨Z1318,(R (R (R Z5226 u15 15) u79 79) u102 102),Z1318,Z1318⟩,⟨(R u44 Z2255 44),(R Z6168 u64 64),(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨(R Z3181 u64 64),Z6892,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u44 Z580 44),Z4486,(R Z7743 u40 40),(R u44 Z580 44)⟩,⟨(R u93 Z1492 93),Z5449,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R (R Z2483 u80 80) u108 108),(R (R Z6346 u64 64) u80 80),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,⟨Z3413,Z7114,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3733,(R (R Z7352 u64 64) u92 92),(R u1 Z39 1)⟩,⟨(R u84 Z1019 84),Z4955,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1765,Z5732,Z1765,Z1765⟩,⟨(R u113 Z2708 113),Z6552,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u8 Z262 8),Z4079,(R Z7458 u80 80),(R u8 Z262 8)⟩,⟨Z1172,Z5117,Z1172,Z1172⟩,⟨(R u45 Z2095 45),(R Z6042 u80 80),(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R u124 Z2983 124),Z6744,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨Z501,(R (R Z4247 u15 15) u79 79),(R Z7638 u92 92),Z501⟩,⟨(R Z1357 u92 92),(R (R Z5248 u15 15) u79 79),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u109 Z2313 109),Z6216,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3237,(R (R Z6938 u40 40) u80 80),Z3237,Z3237⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4536,Z7789,(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1508 29),(R Z5523 u102 102),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2510 113),Z6386,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3491,Z7165,Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z87,Z3774,(R Z7402 u80 80),Z87⟩,⟨(R u93 Z1070 93),Z4986,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u44 Z1826 44),(R Z5810 u102 102),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z2778,Z6592,Z2778,Z2778⟩⟩,⟨⟨(R (R (R Z348 u72 72) u79 79) u103 103),Z4130,(R (R Z7485 u64 64) u80 80),(R (R (R Z348 u72 72) u79 79) u103 103)⟩,⟨Z1200,Z5147,Z1200,Z1200⟩,⟨(R Z2183 u108 108),Z6080,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u124 Z3029 124),(R (R Z6785 u40 40) u80 80),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R Z533 u15 15),Z4350,(R Z7665 u40 40),(R Z533 u15 15)⟩,⟨(R Z1407 u92 92),(R (R Z5271 u15 15) u79 79),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u45 Z2330 45),Z6274,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u124 Z3297 124),(R Z6993 u40 40),(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩,⟨⟨(R u8 Z788 8),(R Z4600 u102 102),Z7846,(R u8 Z788 8)⟩,⟨(R u29 Z1557 29),Z5580,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2528 49),Z6434,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3538,(R (R Z7201 u64 64) u80 80),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3850,(R Z7421 u80 80),(R u65 Z125 65)⟩,⟨Z1116,(R Z5022 u102 102),Z1116,Z1116⟩,⟨Z1863,Z5968,Z1863,Z1863⟩,⟨(R (R Z2834 u103 103) u120 120),Z6656,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨(R (R u8 Z377 8) u40 40),Z4182,(R (R Z7514 u40 40) u92 92),(R (R u8 Z377 8) u40 40)⟩,⟨(R (R Z1251 u72 72) u120 120),Z5192,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨Z2231,Z6114,Z2231,Z2231⟩,⟨(R u124 (R Z3100 u92 92) 124),(R (R Z6838 u64 64) u92 92),(R u124 (R Z3100 u92 92) 124),(R u124 (R Z3100 u92 92) 124)⟩⟩,⟨⟨(R Z563 u79 79),Z4422,(R Z7703 u92 92),(R Z563 u79 79)⟩,⟨(R u29 Z1471 29),(R (R Z5305 u15 15) u79 79),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R Z2381 u102 102),(R Z6314 u80 80),(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨Z3335,(R Z7069 u80 80),Z3335,Z3335⟩⟩,⟨⟨Z883,Z4676,Z883,Z883⟩,⟨(R Z1630 u64 64),Z5616,(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨Z2575,Z6472,Z2575,Z2575⟩,⟨Z3614,(R Z7289 u64 64),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3677,(R Z7331 u64 64),(R u65 Z26 65)⟩,⟨(R Z960 u20 20),(R (R Z4924 u15 15) u79 79),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1723,(R Z5679 u102 102),Z1723,Z1723⟩,⟨Z2626,(R Z6516 u92 92),Z2626,Z2626⟩⟩,⟨⟨(R u1 Z195 1),Z3885,(R (R (R Z7443 u64 64) u80 80) u92 92),(R u1 Z195 1)⟩,⟨Z1144,(R (R Z5072 u15 15) u79 79),Z1144,Z1144⟩,⟨(R u39 Z1996 39),Z6012,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u113 Z2933 113),Z6704,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z483,(R (R (R Z4218 u15 15) u79 79) u102 102),(R (R Z7587 u64 64) u92 92),Z483⟩,⟨Z1323,(R (R Z5233 u15 15) u79 79),Z1323,Z1323⟩,⟨(R (R u44 Z2265 44) u60 60),Z6184,(R (R u44 Z2265 44) u60 60),(R (R u44 Z2265 44) u60 60)⟩,⟨Z3198,Z6897,Z3198,Z3198⟩⟩,⟨⟨(R u44 Z584 44),Z4510,(R (R Z7747 u40 40) u64 64),(R u44 Z584 44)⟩,⟨(R u93 Z1496 93),(R Z5474 u102 102),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R (R Z2487 u80 80) u108 108),Z6354,(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,⟨Z3427,(R (R Z7127 u64 64) u92 92),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3739,(R Z7362 u40 40),(R u1 Z44 1)⟩,⟨(R u84 Z1027 84),Z4964,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1800,Z5738,Z1800,Z1800⟩,⟨(R u113 Z2720 113),Z6564,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z281,Z4094,(R (R Z7463 u40 40) u80 80),Z281⟩,⟨Z1181,Z5125,Z1181,Z1181⟩,⟨(R u109 Z2121 109),Z6052,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u124 Z2987 124),(R Z6753 u92 92),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z505,(R (R Z4252 u15 15) u79 79),Z7643,Z505⟩,⟨Z1362,(R (R Z5253 u15 15) u79 79),Z1362,Z1362⟩,⟨(R u109 Z2317 109),Z6224,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3245,(R Z6943 u80 80),Z3245,Z3245⟩⟩,⟨⟨Z692,Z4551,(R Z7805 u40 40),Z692⟩,⟨(R u93 Z1528 93),Z5535,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2514 113),(R Z6397 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3498,(R Z7173 u80 80),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3799,(R Z7408 u80 80),(R u1 Z91 1)⟩,⟨(R u93 Z1083 93),Z4996,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u44 Z1833 44),Z5874,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R (R Z2784 u102 102) u120 120),(R Z6599 u64 64),(R (R Z2784 u102 102) u120 120),(R (R Z2784 u102 102) u120 120)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z4142,(R Z7493 u40 40),(R (R Z352 u79 79) u103 103)⟩,⟨(R u56 Z1205 56),(R Z5158 u102 102),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z2187,Z6086,Z2187,Z2187⟩,⟨(R u124 Z3033 124),(R (R Z6792 u64 64) u80 80),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R Z537 u15 15),Z4366,Z7679,(R Z537 u15 15)⟩,⟨(R Z1411 u92 92),(R (R (R Z5278 u15 15) u79 79) u102 102),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u45 Z2334 45),Z6288,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3306,(R Z7008 u64 64),Z3306,Z3306⟩⟩,⟨⟨(R u8 Z792 8),(R Z4616 u102 102),(R u8 Z792 8),(R u8 Z792 8)⟩,⟨(R u93 Z1580 93),Z5593,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2532 49),(R Z6445 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3566,Z7229,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3857,(R Z7425 u80 80),(R u65 Z129 65)⟩,⟨Z1121,(R Z5028 u102 102),Z1121,Z1121⟩,⟨(R Z1869 u108 108),Z5976,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R (R Z2838 u103 103) u120 120),(R Z6672 u64 64),(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4194 u15 15) u79 79),Z7525,(R u1 Z408 1)⟩,⟨(R u93 Z1281 93),(R (R Z5211 u15 15) u79 79),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2237 u108 108),Z6122,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u124 (R (R Z3104 u92 92) u108 108) 124),(R Z6847 u64 64),(R u124 (R (R Z3104 u92 92) u108 108) 124),(R u124 (R (R Z3104 u92 92) u108 108) 124)⟩⟩,⟨⟨Z567,Z4430,(R (R Z7708 u40 40) u92 92),Z567⟩,⟨(R u29 Z1475 29),Z5425,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2385 45),(R Z6326 u80 80),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3351,(R Z7073 u80 80),Z3351,Z3351⟩⟩,⟨⟨(R Z907 u20 20),Z4708,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1647,(R Z5624 u102 102),Z1647,Z1647⟩,⟨(R u49 Z2579 49),Z6478,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3618,(R Z7295 u80 80),Z3618,Z3618⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40033 ok40033)
