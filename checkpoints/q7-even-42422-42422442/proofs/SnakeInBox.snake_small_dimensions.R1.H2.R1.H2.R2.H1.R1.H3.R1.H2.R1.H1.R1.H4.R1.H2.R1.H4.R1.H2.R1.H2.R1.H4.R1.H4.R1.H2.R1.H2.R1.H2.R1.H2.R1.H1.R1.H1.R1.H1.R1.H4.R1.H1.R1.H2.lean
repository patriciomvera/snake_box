import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s23877 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 10469531676) (lf 57349) (lf 57349)) (node (lf 1302559) (lf 109962706092076) (lf 1302559) (lf 1302559)) (node (lf 1630403) (lf 7969741127546529169444) (lf 1630403) (lf 1630403)) (lf 1080992018976014504)) (node (node (lf 22541666230281) (lf 1335380) (lf 22541666230281) (lf 22541666230281)) (node (lf 15637749925) (lf 123159664394326) (lf 15637749925) (lf 15637749925)) (lf 1605772) (lf 16443662517)) (node (node (lf 87420906365063) (lf 8264898033328603856920) (lf 87420906365063) (lf 87420906365063)) (node (lf 16174669969) (lf 7969732104954111623176) (lf 16174669969) (lf 16174669969)) (lf 5973401625) (lf 3391773)) (node (node (lf 47832447000599) (lf 1008892084881096732) (lf 47832447000599) (lf 47832447000599)) (node (lf 9076653868811560468630) (lf 108862657576996) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1892547) (lf 3490133))) (node (node (node (lf 1597579) (lf 92369916002344) (lf 1597579) (lf 1597579)) (node (lf 1368227) (lf 963865983540953134) (lf 1368227) (lf 1368227)) (node (lf 98531217821732469624815622) (lf 1044942878038360132) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 132507057823917)) (node (node (lf 110511187435657) (lf 7895891089861657165840) (lf 110511187435657) (lf 110511187435657)) (node (lf 15772016811) (lf 1044920335634071572) (lf 15772016811) (lf 15772016811)) (lf 1513262256791027728) (lf 206716105818216)) (node (node (lf 44531361898505) (lf 7896107267041817853976) (lf 44531361898505) (lf 44531361898505)) (node (lf 16308936883) (lf 1153049057083326472) (lf 16308936883) (lf 16308936883)) (lf 123159866687640) (lf 3227943)) (node (node (lf 118209782145171) (lf 783713202218582046) (lf 118209782145171) (lf 118209782145171)) (node (lf 516147) (lf 135251071254566) (lf 516147) (lf 516147)) (lf 7852564517) (lf 3162467))) (node (node (node (lf 11074084997) (lf 95668451049518) (lf 11074084997) (lf 11074084997)) (node (lf 30239724216359) (lf 131953475846196) (lf 30239724216359) (lf 30239724216359)) (lf 44535120453641) (lf 16040943791)) (node (node (lf 1155085) (lf 774698305040252944) (lf 1155085) (lf 1155085)) (node (lf 11611185293) (lf 15972810779) (lf 11611185293) (lf 11611185293)) (lf 102762974726246480931749908) (lf 3219847)) (node (node (lf 7748434236364146507923) (lf 8264852999531353325596) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 103916265447589) (lf 82472901722126) (lf 103916265447589) (lf 103916265447589)) (lf 6510321693) (lf 3522871)) (node (node (lf 84122774184073) (lf 123155906297886) (lf 84122774184073) (lf 84122774184073)) (node (lf 4362575901) (lf 134153572876356) (lf 4362575901) (lf 4362575901)) (lf 7047274535) (lf 3482023))) (node (node (node (lf 2617434119) (lf 123156241842240) (lf 2617434119) (lf 2617434119)) (node (lf 57727112241189) (lf 131948912214080) (lf 57727112241189) (lf 57727112241189)) (lf 110514274869385) (lf 17248952559)) (node (node (lf 11611021453) (lf 8265042144118633463824) (lf 11611021453) (lf 11611021453)) (node (lf 16040452267) (lf 76974940848136) (lf 16040452267) (lf 16040452267)) (lf 118211661586583) (lf 3162383)) (node (node (lf 99516339658901) (lf 7379508363183486566428) (lf 99516339658901) (lf 99516339658901)) (node (lf 11437512784544503578662) (lf 118757188632596) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 1585320401323098192) (lf 3260741)) (node (node (lf 253979) (lf 1080956277062533160) (lf 253979) (lf 253979)) (node (lf 4228243487) (lf 130856380121176) (lf 4228243487) (lf 4228243487)) (lf 9076870068535266164902) (lf 9664225296)))) (node (node (node (node (lf 77978150488493595035746308) (lf 89620801388574) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10551960982613777399822) (lf 11543412780) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 11953868501719538221060) (lf 1107986674409717796) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 130857723322538)) (node (node (lf 79791760605864921497911300) (lf 14362632278) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 12416524425) (lf 10402988040) (lf 12416524425) (lf 12416524425)) (lf 14966907023) (lf 7986667575)) (node (node (lf 11745239183) (lf 7379481339386699038744) (lf 11745239183) (lf 11745239183)) (node (lf 16174620817) (lf 140749837500424) (lf 16174620817) (lf 16174620817)) (lf 5973385289) (lf 3522845)) (node (node (lf 84023517546404981246148614) (lf 123155772080156) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 101716973658265) (lf 130852890460196) (lf 101716973658265) (lf 101716973658265)) (lf 1925283) (lf 3539287))) (node (node (node (lf 872488965) (lf 783720904101576748) (lf 872488965) (lf 872488965)) (node (lf 29140078370853) (lf 117659421818926) (lf 29140078370853) (lf 29140078370853)) (node (lf 127008023060679) (lf 891820483728162884) (lf 127008023060679) (lf 127008023060679)) (lf 1941733)) (node (node (lf 7379382255801213173892) (lf 6715317483540607893520) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 59926403964965) (lf 11141341222) (lf 59926403964965) (lf 59926403964965)) (lf 7718215763) (lf 17248985325)) (node (node (lf 1225023080250851336) (lf 1008889885857841176) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 1482805) (lf 91268860657676) (lf 1482805) (lf 1482805)) (lf 778333) (lf 3457321)) (node (node (lf 6715326495144419672198) (lf 98966650126366) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 94905178124558540946620442) (lf 1507408) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (lf 15638241477) (lf 3211625))) (node (node (node (lf 13221601413) (lf 11678277678) (lf 13221601413) (lf 13221601413)) (node (lf 88859811120685952352403462) (lf 12214337590) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 48933703852101) (lf 62129856946281)) (node (node (lf 24740957921293) (lf 95667175669776) (lf 24740957921293) (lf 24740957921293)) (node (lf 130303739076749) (lf 16509747227) (lf 130303739076749) (lf 130303739076749)) (lf 48934106488855) (lf 3350935)) (node (node (lf 29139004497941) (lf 8264898035527627112476) (lf 29139004497941) (lf 29139004497941)) (node (lf 134702591025301) (lf 107761669537806) (lf 134702591025301) (lf 134702591025301)) (lf 6376054815) (lf 3473723)) (node (node (lf 101715094446217) (lf 810740296198815784) (lf 101715094446217) (lf 101715094446217)) (node (lf 12685058221) (lf 118760544075846) (lf 12685058221) (lf 12685058221)) (lf 7986798631) (lf 3408249))) (node (node (node (lf 10134560903) (lf 548928) (lf 10134560903) (lf 10134560903)) (node (lf 1333122667058069512) (lf 16107044928) (lf 1333122667058069512) (lf 1333122667058069512)) (lf 128107668906181) (lf 17248952553)) (node (node (lf 11611119757) (lf 9664364560) (lf 11611119757) (lf 11611119757)) (node (lf 12819226767) (lf 91268592222216) (lf 12819226767) (lf 12819226767)) (lf 9076798002144061571222) (lf 3457297)) (node (node (lf 702645114753925252) (lf 98966515908636) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 105015777091751) (lf 135249863294996) (lf 105015777091751) (lf 105015777091751)) (lf 17181712600) (lf 3211591)) (node (node (lf 1269899) (lf 8264925065921484406828) (lf 1269899) (lf 1269899)) (node (lf 105015575691422) (lf 130857453863016) (lf 105015575691422) (lf 105015575691422)) (lf 7584161865) (lf 900803493190197272)))) (node (node (node (node (lf 1335429) (lf 89620801552414) (lf 1335429) (lf 1335429)) (node (lf 999886538786652302) (lf 8264952088618760306734) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 15369576645) (lf 7969885242734605287460) (lf 15369576645) (lf 15369576645)) (lf 1639371844329750572)) (node (node (lf 84122371432583) (lf 15033172035) (lf 84122371432583) (lf 84122371432583)) (node (lf 8560118005452542083208) (lf 891797947497889800) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 15973531790) (lf 135805928259766)) (node (node (lf 96217938911367) (lf 95667712540696) (lf 96217938911367) (lf 96217938911367)) (node (lf 131953073684624) (lf 8560172030501967134728) (lf 131953073684624) (lf 131953073684624)) (lf 53332287234073) (lf 3178789)) (node (node (lf 87421443301511) (lf 8855193846986918133790) (lf 87421443301511) (lf 87421443301511)) (node (lf 833265998702641304) (lf 12349390886) (lf 833265998702641304) (lf 833265998702641304)) (lf 1876069) (lf 3318163))) (node (node (node (lf 1409392645) (lf 94568939421740) (lf 1409392645) (lf 1409392645)) (node (lf 99517413531813) (lf 1008905279020466228) (lf 99517413531813) (lf 99517413531813)) (node (lf 8486466154191170060422) (lf 1044942872669454404) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 62129856897071)) (node (node (lf 7379454317793767399556) (lf 6641539514444890226704) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 11068316684945203691532) (lf 13154607172) (lf 11068316684945203691532) (lf 11068316684945203691532)) (lf 1089988771729391762) (lf 17181868220)) (node (node (lf 9731956873) (lf 117657945423896) (lf 9731956873) (lf 9731956873)) (node (lf 11363464594523139899412) (lf 9395896332) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 1007711) (lf 3359023)) (node (node (lf 1253401) (lf 1008893184392560670) (lf 1253401) (lf 1253401)) (node (lf 1564851) (lf 15973417070) (lf 1564851) (lf 1564851)) (lf 15906676901) (lf 3195245))) (node (node (node (lf 1105927) (lf 12080021539) (lf 1105927) (lf 1105927)) (node (lf 127005875364007) (lf 117659958689846) (lf 127005875364007) (lf 127005875364007)) (lf 48933166948361) (lf 1657386792662171752)) (node (node (lf 86321394720907) (lf 819734301314039824) (lf 86321394720907) (lf 86321394720907)) (node (lf 61026049810471) (lf 2097307) (lf 61026049810471) (lf 61026049810471)) (lf 103366625961301253300994070) (lf 3547567)) (node (node (lf 46731190509573) (lf 774704903452196892) (lf 46731190509573) (lf 46731190509573)) (node (lf 9002857885867424759956) (lf 127552879132686) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 1827031) (lf 3440961)) (node (node (lf 828746454143238280) (lf 92364614402088) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1548461) (lf 17181491270) (lf 1548461) (lf 1548461)) (lf 15638257863) (lf 3187075))) (node (node (node (lf 11208351879) (lf 13423108168) (lf 11208351879) (lf 11208351879)) (node (lf 12416524455) (lf 8265105225299742343240) (lf 12416524455) (lf 12416524455)) (lf 1044953874296258756) (lf 16443662547)) (node (node (lf 25839664226311) (lf 6420169582758764707864) (lf 25839664226311) (lf 25839664226311)) (node (lf 131404458746023) (lf 9127460872) (lf 131404458746023) (lf 131404458746023)) (lf 1777753) (lf 3277077)) (node (node (lf 810733705035423876) (lf 100066027552796) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 135802102669479) (lf 10066984982) (lf 135802102669479) (lf 135802102669479)) (lf 106994141370981130044981282) (lf 3342663)) (node (node (lf 10478164998020038606868) (lf 8855247897879028072492) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 175926223028284) (lf 135255768875116) (lf 175926223028284) (lf 175926223028284)) (lf 108807456308923179341512744) (lf 734173611149213724)))) (node (node (node (node (lf 1335431) (lf 10940039198) (lf 1335431) (lf 1335431)) (node (lf 1335331) (lf 95663149285422) (lf 1335331) (lf 1335331)) (node (lf 1630279) (lf 8560262117887677497380) (lf 1630279) (lf 1630279)) (lf 132507057873069)) (node (node (lf 92919001325701) (lf 5756068777307456864272) (lf 92919001325701) (lf 92919001325701)) (node (lf 11745468587) (lf 882790748511567884) (lf 11745468587) (lf 11745468587)) (lf 53331750363153) (lf 7986913369)) (node (node (lf 6420178585566483398790) (lf 100065759117336) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 3691421747) (lf 972852292208951304) (lf 3691421747) (lf 3691421747)) (lf 123709622509721) (lf 3309861)) (node (node (lf 118207768879239) (lf 774706002963824670) (lf 118207768879239) (lf 118207768879239)) (node (lf 499763) (lf 118758396592166) (lf 499763) (lf 499763)) (lf 7047258149) (lf 3473761))) (node (node (node (lf 4630683653) (lf 11543273516) (lf 4630683653) (lf 4630683653)) (node (lf 8412490009117514285188) (lf 1008905279020630068) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 57729259987013) (lf 972886377069412422) (lf 57729259987013) (lf 57729259987013)) (lf 132507192090799)) (node (node (lf 9597722763) (lf 7379454313390888255504) (lf 9597722763) (lf 9597722763)) (node (lf 11068532865973856010252) (lf 14496784472) (lf 11068532865973856010252) (lf 11068532865973856010252)) (lf 102762974726248130400632900) (lf 17248944352)) (node (node (lf 3422724115) (lf 6420178592157042720796) (lf 3422724115) (lf 3422724115)) (node (lf 101716973740197) (lf 134149814779916) (lf 101716973740197) (lf 101716973740197)) (lf 1826971) (lf 3522869)) (node (node (lf 48929945329673) (lf 109961766567966) (lf 48929945329673) (lf 48929945329673)) (node (lf 1466523) (lf 108864805060676) (lf 1466523) (lf 1466523)) (lf 1892455) (lf 3211631))) (node (node (node (lf 4764803079) (lf 12215148598) (lf 4764803079) (lf 4764803079)) (node (lf 8486322021408760414342) (lf 963880277192015936) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 57729796874249) (lf 132507192107241)) (node (node (lf 11610988683) (lf 1008885487811166224) (lf 11610988683) (lf 11610988683)) (node (lf 11142328850567594852390) (lf 1044925283906158628) (lf 11142328850567594852390) (lf 11142328850567594852390)) (lf 122610110881991) (lf 3293449)) (node (node (lf 86321931657363) (lf 783712102706954268) (lf 86321931657363) (lf 86321931657363)) (node (lf 1499191) (lf 17181032462) (lf 1499191) (lf 1499191)) (lf 12986944728738600517712) (lf 3547567)) (node (node (lf 972878684850667656) (lf 11274813480) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 4362592303) (lf 16509747280) (lf 4362592303) (lf 4362592303)) (lf 16040911015) (lf 98966985793588))) (node (node (node (lf 13356032135) (lf 117658683621460) (lf 13356032135) (lf 13356032135)) (node (lf 128105521160359) (lf 131954818023496) (lf 128105521160359) (lf 128105521160359)) (lf 1044953874296242312) (lf 7852679253)) (node (node (lf 9961376916589078724614) (lf 711652308303462424) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 11745468561) (lf 134149546344456) (lf 11745468561) (lf 11745468561)) (lf 48934106603545) (lf 3408153)) (node (node (lf 47830433718291) (lf 10469507100) (lf 47830433718291) (lf 47830433718291)) (node (lf 9076653869361651925158) (lf 17181098006) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1876163) (lf 3244369)) (node (node (lf 86321998758028) (lf 94563637657644) (lf 86321998758028) (lf 86321998758028)) (node (lf 581699) (lf 17181818990) (lf 581699) (lf 581699)) (lf 1080992019110461608) (lf 89620667334684))))) (node (node (node (node (node (lf 90117) (lf 13087506460) (lf 90117) (lf 90117)) (node (lf 10551816850382935736334) (lf 963864884029325356) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1728707) (lf 891813892295540772) (lf 1728707) (lf 1728707)) (lf 7449976939)) (node (node (lf 40133852274697) (lf 688195) (lf 40133852274697) (lf 40133852274697)) (node (lf 101716168319113) (lf 131955757547606) (lf 101716168319113) (lf 101716168319113)) (lf 15839297676) (lf 16443547829)) (node (node (lf 9731956871) (lf 8264916047727113371672) (lf 9731956871) (lf 9731956871)) (node (lf 11611218065) (lf 828753600028393480) (lf 11611218065) (lf 11611218065)) (lf 53332287332425) (lf 3440925)) (node (node (lf 47830836371475) (lf 1080949679992766492) (lf 47830836371475) (lf 47830836371475)) (node (lf 101717107974313) (lf 11006509092) (lf 101717107974313) (lf 101717107974313)) (lf 1892515) (lf 3539285))) (node (node (node (lf 1335443) (lf 900812289283219496) (lf 1335443) (lf 1335443)) (node (lf 1400995) (lf 1008901980485746734) (lf 1400995) (lf 1400995)) (node (lf 14430052551) (lf 1108004267937939544) (lf 14430052551) (lf 14430052551)) (lf 1974509)) (node (node (lf 110512261177481) (lf 83572547584016) (lf 110512261177481) (lf 110512261177481)) (node (lf 8633859947400709554314) (lf 85222218137622) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 1513271052884049936) (lf 206716105818200)) (node (node (lf 44531361882121) (lf 8265042148516679974936) (lf 44531361882121) (lf 44531361882121)) (node (lf 12282388627) (lf 78074720927756) (lf 12282388627) (lf 12282388627)) (lf 119311374549144) (lf 3309863)) (node (node (lf 100615985488007) (lf 8855220868584682405918) (lf 100615985488007) (lf 100615985488007)) (node (lf 516123) (lf 17181229094) (lf 516123) (lf 516123)) (lf 6778560549) (lf 3195235))) (node (node (node (lf 13221568645) (lf 963865988708352046) (lf 13221568645) (lf 13221568645)) (node (lf 88859811120685952419553314) (lf 100061195796534) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (lf 57730333745223) (lf 16040911023)) (node (node (lf 15944059559947) (lf 774698306382430224) (lf 15944059559947) (lf 15944059559947)) (node (lf 15906218149) (lf 15973179502) (lf 15906218149) (lf 15906218149)) (lf 102762974726248130400518164) (lf 3227907)) (node (node (lf 1220629) (lf 86871887822876) (lf 1220629) (lf 1220629)) (node (lf 134702859493557) (lf 90169483231246) (lf 134702859493557) (lf 134702859493557)) (lf 6241820701) (lf 3359035)) (node (node (lf 101715094462613) (lf 131951999451166) (lf 101715094462613) (lf 101715094462613)) (node (lf 4094074925) (lf 135253084520516) (lf 4094074925) (lf 4094074925)) (lf 7449927751) (lf 3277173))) (node (node (node (lf 4764917767) (lf 131952334995520) (lf 4764917767) (lf 4764917767)) (node (lf 57727112241161) (lf 688192) (lf 57727112241161) (lf 57727112241161)) (lf 128107668906183) (lf 141303419347177)) (node (node (lf 95118293049477) (lf 109960827043856) (lf 95118293049477) (lf 95118293049477)) (node (lf 12819226791) (lf 78074452492296) (lf 12819226791) (lf 12819226791)) (lf 135804116066455) (lf 3211535)) (node (node (lf 99516071190661) (lf 810733700471226396) (lf 99516071190661) (lf 99516071190661)) (node (lf 11437512784544503578646) (lf 127553281785876) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 141302345490649) (lf 3293509)) (node (node (lf 1286299) (lf 11274977320) (lf 1286299) (lf 1286299)) (node (lf 12819292335) (lf 135254426697816) (lf 12819292335) (lf 12819292335)) (lf 1908841) (lf 13087408144)))) (node (node (node (node (lf 1106053) (lf 900806791724818462) (lf 1106053) (lf 1106053)) (node (lf 86441664369572064459407374) (lf 117659287601196) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 11953940559313576148996) (lf 7305793448880598712356) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 1941613)) (node (node (lf 79791760605869319544422404) (lf 14362001475) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 15637881001) (lf 738675560167014408) (lf 15637881001) (lf 15637881001)) (lf 16040648847) (lf 13798700558169410289718)) (node (node (lf 96217938911371) (lf 783709903683698712) (lf 96217938911371) (lf 96217938911371)) (node (lf 95669055717520) (lf 7305793433487435923464) (lf 95669055717520) (lf 95669055717520)) (lf 48933972287513) (lf 3359007)) (node (node (lf 87421443301523) (lf 131951865233436) (lf 87421443301523) (lf 87421443301523)) (node (lf 833265998702641304) (lf 134151425392676) (lf 833265998702641304) (lf 833265998702641304)) (lf 1990851) (lf 3359067))) (node (node (node (lf 1409359877) (lf 810742501865848876) (lf 1409359877) (lf 1409359877)) (node (lf 88255274378863047984037892) (lf 123156980039726) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15503909063) (lf 7969885260326791331908) (lf 15503909063) (lf 15503909063)) (lf 1941677)) (node (node (lf 7379454313395251101828) (lf 702640711002193936) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 33538124849165) (lf 1507355) (lf 33538124849165) (lf 33538124849165)) (lf 16309215443) (lf 17248985277)) (node (node (lf 1225023080250834952) (lf 10201235480) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 29140480991253) (lf 12349177868) (lf 29140480991253) (lf 29140480991253)) (lf 761939) (lf 3375405)) (node (node (lf 7895918115861830975622) (lf 8264961087021922041886) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1564861) (lf 14497022040) (lf 1564861) (lf 1564861)) (lf 15638241445) (lf 3309929))) (node (node (node (lf 11074183301) (lf 11677491246) (lf 11074183301) (lf 11074183301)) (node (lf 100617059377319) (lf 109963377180726) (lf 100617059377319) (lf 100617059377319)) (lf 57729796874309) (lf 62129856946257)) (node (node (lf 24740957888517) (lf 810727103401459728) (lf 24740957888517) (lf 24740957888517)) (node (lf 8707709974640019669132) (lf 16510050422) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 65426915254295) (lf 3449251)) (node (node (lf 46731190542357) (lf 8855193845887406506012) (lf 46731190542357) (lf 46731190542357)) (node (lf 134702322458773) (lf 108861181181966) (lf 134702322458773) (lf 134702322458773)) (lf 15101321431) (lf 3350935)) (node (node (lf 119307280490633) (lf 7379508369780556333096) (lf 119307280490633) (lf 119307280490633)) (node (lf 12685058205) (lf 127556637229126) (lf 12685058205) (lf 12685058205)) (lf 6912794663) (lf 3424633))) (node (node (node (lf 11208302727) (lf 1597504) (lf 11208302727) (lf 11208302727)) (node (lf 11342766245) (lf 963880277192114248) (lf 11342766245) (lf 11342766245)) (lf 119310502109321) (lf 1990771)) (node (node (lf 6346382602072256233604) (lf 117657408552976) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 16040583343) (lf 12349145096) (lf 16040583343) (lf 16040583343)) (lf 9076770979996205891734) (lf 3522833)) (node (node (lf 810733705035423890) (lf 819740898383806492) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 105015777091735) (lf 17181081620) (lf 105015777091735) (lf 105015777091735)) (lf 843877) (lf 3227975)) (node (node (lf 1286173) (lf 95669054717996) (lf 1286173) (lf 1286173)) (node (lf 175926223028284) (lf 135255500439656) (lf 175926223028284) (lf 175926223028284)) (lf 7584161833) (lf 10200834072)))) (node (node (node (node (lf 1597573) (lf 963859941058854942) (lf 1597573) (lf 1597573)) (node (lf 999903581552459926) (lf 98967723868206) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 13490495621) (lf 8560181053094384680996) (lf 13490495621) (lf 13490495621)) (lf 1639370194860933164)) (node (node (lf 92919001325703) (lf 15033983072) (lf 92919001325703) (lf 92919001325703)) (node (lf 1400875) (lf 1044920334828765192) (lf 1400875) (lf 1400875)) (lf 15973728398) (lf 135805928128694)) (node (node (lf 10671480967) (lf 8264952076524132401176) (lf 10671480967) (lf 10671480967)) (node (lf 131953073651856) (lf 1153029265873731592) (lf 131953073651856) (lf 131953073651856)) (lf 6510288921) (lf 3195173)) (node (node (lf 100615985504407) (lf 92369580261406) (lf 100615985504407) (lf 100615985504407)) (node (lf 101717040758936) (lf 107763280150566) (lf 101717040758936) (lf 101717040758936)) (lf 7315726437) (lf 3375457))) (node (node (node (lf 2483134469) (lf 1080958479508570156) (lf 2483134469) (lf 2483134469)) (node (lf 99517145063557) (lf 12080119860) (lf 99517145063557) (lf 99517145063557)) (node (lf 1646665) (lf 140750642348100) (lf 1646665) (lf 1646665)) (lf 1648379043718709350)) (node (node (lf 1138699) (lf 711647910256951312) (lf 1138699) (lf 1138699)) (node (lf 11068532865973856059428) (lf 13154345028) (lf 11068532865973856059428) (lf 11068532865973856059428)) (lf 64327403610181) (lf 17181802684)) (node (node (lf 9731940489) (lf 8855446045267516456984) (lf 9731940489) (lf 9731940489)) (node (lf 11363716799950764785700) (lf 118756651761676) (lf 11363716799950764785700) (lf 11363716799950764785700)) (lf 778267) (lf 3457327)) (node (node (lf 13745439023113) (lf 1080950779504230430) (lf 13745439023113) (lf 13745439023113)) (node (lf 1564843) (lf 16376070260) (lf 1564843) (lf 1564843)) (lf 16443547845) (lf 3244397))) (node (node (node (lf 1006706695) (lf 12080930868) (lf 1006706695) (lf 1006706695)) (node (lf 6715398561535624495238) (lf 123157516910646) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 57729259970569) (lf 1657386792662171728)) (node (node (lf 9731940491) (lf 819734302656217104) (lf 9731940491) (lf 9731940491)) (node (lf 61027123585063) (lf 2097275) (lf 61027123585063) (lf 61027123585063)) (lf 103367511432038939215151126) (lf 3178761)) (node (node (lf 46732801187861) (lf 8264916049926136627228) (lf 46732801187861) (lf 46732801187861)) (node (lf 9002839869819446395028) (lf 129751902421006) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 14967038111) (lf 3473729)) (node (node (lf 972861642219094152) (lf 963862685005905960) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1548445) (lf 14496235600) (lf 1548445) (lf 1548445)) (lf 15638257831) (lf 3219847))) (node (node (node (lf 13355835527) (lf 13422362691) (lf 13355835527) (lf 13355835527)) (node (lf 11342766217) (lf 8855401035659521736776) (lf 11342766217) (lf 11342766217)) (lf 972888033719779464) (lf 16443662515)) (node (node (lf 25840603766799) (lf 8264843990133075312664) (lf 25840603766799) (lf 25840603766799)) (node (lf 131403384938639) (lf 118756383326216) (lf 131403384938639) (lf 131403384938639)) (lf 53332287348821) (lf 3162391)) (node (node (lf 1237015) (lf 85767544635420) (lf 1237015) (lf 1237015)) (node (lf 100617327796375) (lf 127553416003606) (lf 100617327796375) (lf 100617327796375)) (lf 1892581) (lf 3293515)) (node (node (lf 10478164998020038606860) (lf 98967589650476) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 21475369022) (lf 17181802604) (lf 21475369022) (lf 21475369022)) (lf 132506789404873) (lf 756694358065217564)))) (node (node (node (node (lf 1597575) (lf 10603749406) (lf 1597575) (lf 1597575)) (node (lf 303139) (lf 11677466670) (lf 303139) (lf 303139)) (node (lf 12027736550504451858498) (lf 1044936279760633894) (lf 12027736550504451858498) (lf 12027736550504451858498)) (lf 1941739)) (node (node (lf 110511187370117) (lf 6420151563962208682000) (lf 110511187370117) (lf 110511187370117)) (node (lf 11611234443) (lf 10403037198) (lf 11611234443) (lf 11611234443)) (lf 62127843385361) (lf 7986815065)) (node (node (lf 1187857) (lf 83568521379864) (lf 1187857) (lf 1187857)) (node (lf 7717953587) (lf 1044909887320621064) (lf 7717953587) (lf 7717953587)) (lf 119311441666201) (lf 3326245)) (node (node (lf 118209782161559) (lf 8264916051025648255006) (lf 118209782161559) (lf 118209782161559)) (node (lf 499755) (lf 127554489745446) (lf 499755) (lf 499755)) (lf 7315693637) (lf 3490145))) (node (node (node (lf 4630814725) (lf 13087637548) (lf 4630814725) (lf 4630814725)) (node (lf 8412526037914533249156) (lf 12080283700) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 40136939708425) (lf 1044953867785797712) (lf 40136939708425) (lf 40136939708425)) (lf 16175194343)) (node (node (lf 11476770955) (lf 7895963147455695224848) (lf 11476770955) (lf 11476770955)) (node (lf 11611234469) (lf 15570526312) (lf 11611234469) (lf 11611234469)) (lf 102762089264516544363790356) (lf 3162371)) (node (node (lf 10134659219) (lf 6641539521041959993372) (lf 10134659219) (lf 10134659219)) (node (lf 134702591025331) (lf 135249326424076) (lf 134702591025331) (lf 134702591025331)) (lf 1728667) (lf 3359031)) (node (node (lf 1261056275853262868) (lf 963857187447930910) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 855787295240175770) (lf 13153992772) (lf 855787295240175770) (lf 855787295240175770)) (lf 7449944167) (lf 3285391))) (node (node (node (lf 1543626759) (lf 12214362166) (lf 1543626759) (lf 1543626759)) (node (lf 8486322024707295297670) (lf 13422362688) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 57730333745161) (lf 16175194349)) (node (node (lf 86321394720901) (lf 9664200720) (lf 86321394720901) (lf 86321394720901)) (node (lf 11142328850567594852366) (lf 1044926383417786406) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 122610110881943) (lf 3326217)) (node (node (lf 99516071190675) (lf 8264925057125391384604) (lf 99516071190675) (lf 99516071190675)) (node (lf 30239992635415) (lf 90169885884436) (lf 30239992635415) (lf 30239992635415)) (lf 1585320401457348696) (lf 3178821)) (node (node (lf 972878684850651272) (lf 900812290088566824) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 4362592287) (lf 2097232) (lf 4362592287) (lf 4362592287)) (lf 16577781959) (lf 774698303698001936))) (node (node (node (lf 7305658333200028598407) (lf 117653516222531) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 128104447402121) (lf 14362001492) (lf 128104447402121) (lf 128104447402121)) (lf 1486246156182241290) (lf 64329148440629)) (node (node (lf 9961448974183116652550) (lf 711652309645639704) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 16174669997) (lf 135249057988616) (lf 16174669997) (lf 16174669997)) (lf 6510288983) (lf 3424537)) (node (node (lf 17044108140551) (lf 900805693018800156) (lf 17044108140551) (lf 17044108140551)) (node (lf 9076653869361651925142) (lf 91270471270436) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1876131) (lf 3375445)) (node (node (lf 103364630364308) (lf 1008900880973955116) (lf 103364630364308) (lf 103364630364308)) (node (lf 614467) (lf 135256305746036) (lf 614467) (lf 614467)) (lf 8855486620552901755048) (lf 1008895937198424092))))) (node (node (node (node (node (lf 286727) (lf 774708756708950046) (lf 286727) (lf 286727)) (node (lf 10551960965571011592206) (lf 1008900880974118956) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1613893) (lf 972878685588357156) (lf 1613893) (lf 1613893)) (lf 16040960235)) (node (node (lf 40134926082057) (lf 1597524) (lf 40134926082057) (lf 40134926082057)) (node (lf 128105521160357) (lf 131956428636256) (lf 128105521160357) (lf 128105521160357)) (lf 1933452) (lf 134706416615604)) (node (node (lf 96217938927759) (lf 94568200896536) (lf 96217938927759) (lf 96217938927759)) (node (lf 16174653609) (lf 7969741112153366380552) (lf 16174653609) (lf 16174653609)) (lf 6510288981) (lf 3473693)) (node (node (lf 47832447049751) (lf 10469670940) (lf 47832447049751) (lf 47832447049751)) (node (lf 101717107974297) (lf 118758262374436) (lf 101717107974297) (lf 101717107974297)) (lf 1990891) (lf 3359063))) (node (node (node (lf 7158066364012550996100) (lf 1008898686447255592) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1466531) (lf 1080959575597416494) (lf 1466531) (lf 1466531)) (node (lf 15503794375) (lf 140753059119208) (lf 15503794375) (lf 15503794375)) (lf 16175177901)) (node (node (lf 110512261243017) (lf 6346382602065745772560) (lf 110512261243017) (lf 110512261243017)) (node (lf 1417261) (lf 1044920335768289302) (lf 1417261) (lf 1417261)) (lf 1728595) (lf 206716105719896)) (node (node (lf 1224988445433233416) (lf 109961363914776) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 16308953267) (lf 81373255860236) (lf 16308953267) (lf 16308953267)) (lf 1008925627905540248) (lf 3326247)) (node (node (lf 118208171532423) (lf 95668115193886) (lf 118208171532423) (lf 118208171532423)) (node (lf 1007679) (lf 13154844740) (lf 1007679) (lf 1007679)) (lf 15906709733) (lf 3309923))) (node (node (node (lf 10000375941) (lf 1008901984982138926) (lf 10000375941) (lf 10000375941)) (node (lf 88859811084653856798556166) (lf 1008906378532094006) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 48933166964745) (lf 1080995317913796782)) (node (node (lf 24740152582155) (lf 94567664025616) (lf 24740152582155) (lf 24740152582155)) (node (lf 12684992653) (lf 15972917358) (lf 12684992653) (lf 12684992653)) (lf 1761367) (lf 3260675)) (node (node (lf 29139004465171) (lf 756690503600504860) (lf 29139004465171) (lf 29139004465171)) (node (lf 101716973625493) (lf 91268994875406) (lf 101716973625493) (lf 101716973625493)) (lf 6510338135) (lf 3391803)) (node (node (lf 101715094462601) (lf 8264916056523206393896) (lf 101715094462601) (lf 101715094462601)) (node (lf 4094074909) (lf 17181474884) (lf 4094074909) (lf 4094074909)) (lf 7449927719) (lf 3252619))) (node (node (node (lf 4765048839) (lf 524323) (lf 4765048839) (lf 4765048839)) (node (lf 57727112224777) (lf 14362001472) (lf 57727112224777) (lf 57727112224777)) (lf 119310502125705) (lf 16175177961)) (node (node (lf 10537246853) (lf 963849490866536464) (lf 10537246853) (lf 10537246853)) (node (lf 11745419407) (lf 81372987424776) (lf 11745419407) (lf 11745419407)) (lf 9076798002144061571270) (lf 3244303)) (node (node (lf 99516339626117) (lf 7896017197248293535772) (lf 99516339626117) (lf 99516339626117)) (node (lf 101717107957927) (lf 129752305074196) (lf 101717107957927) (lf 101717107957927)) (lf 15101313240) (lf 3342661)) (node (node (lf 1302683) (lf 123156577386536) (lf 1302683) (lf 1302683)) (node (lf 12819292319) (lf 17181638744) (lf 12819292319) (lf 12819292319)) (lf 7584161895) (lf 774708756306296856)))) (node (node (node (node (lf 1138821) (lf 900809546275553310) (lf 1138821) (lf 1138821)) (node (lf 105014031999119) (lf 123156845821996) (lf 105014031999119) (lf 105014031999119)) (node (lf 97926681115941660810297348) (lf 7969876235535350530084) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 1639371844329750628)) (node (node (lf 79791760605869320014209030) (lf 14362894422) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 15637749897) (lf 747682759421771784) (lf 15637749897) (lf 15637749897)) (lf 15973728454) (lf 135805189939383)) (node (node (lf 10671480971) (lf 7895990173451506008088) (lf 10671480971) (lf 10671480971)) (node (lf 131953073684648) (lf 882780299124572168) (lf 131953073684648) (lf 131953073684648)) (lf 5973385241) (lf 3440927)) (node (node (lf 100615582834835) (lf 7379454321087469649950) (lf 100615582834835) (lf 100615582834835)) (node (lf 101717040857256) (lf 135250937036836) (lf 101717040857256) (lf 101717040857256)) (lf 1990819) (lf 3391835))) (node (node (node (lf 2483101701) (lf 819749701120606252) (lf 2483101701) (lf 2483101701)) (node (lf 88255274414891845003001860) (lf 131953073193006) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 14430036103) (lf 8560181070686570725444) (lf 14430036103) (lf 14430036103)) (lf 1957999)) (node (node (lf 7379454317793297612932) (lf 702640712344371216) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 59927477723173) (lf 1507483) (lf 59927477723173) (lf 59927477723173)) (lf 14430134419) (lf 17248919741)) (node (node (lf 79724190736521) (lf 8265105198911463276568) (lf 79724190736521) (lf 79724190736521)) (node (lf 64324987412517) (lf 107761535320076) (lf 64324987412517) (lf 64324987412517)) (lf 1007709) (lf 3391789)) (node (node (lf 7896026202252887867526) (lf 100066161770526) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1548467) (lf 15570763880) (lf 1548467) (lf 1548467)) (lf 16443613413) (lf 3342697))) (node (node (node (lf 13221666949) (lf 98966985769012) (lf 13221666949) (lf 13221666949)) (node (lf 100616656707719) (lf 1008906378532257846) (lf 100616656707719) (lf 100616656707719)) (lf 44535120437257) (lf 62129856913489)) (node (node (lf 9887580933094851559428) (lf 8264952072126085890064) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1433647) (lf 16509788278) (lf 1433647) (lf 1433647)) (lf 65426780905495) (lf 3482023)) (node (node (lf 46732801155093) (lf 92369446043676) (lf 46732801155093) (lf 46732801155093)) (node (lf 6936804533563976614036) (lf 9530114062) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 1843423) (lf 3375425)) (node (node (lf 119309428007061) (lf 98967321215016) (lf 119309428007061) (lf 119309428007061)) (node (lf 1548469) (lf 130855172161606) (lf 1548469) (lf 1548469)) (lf 16040927463) (lf 3449251))) (node (node (node (lf 13355786375) (lf 109962102210632) (lf 13355786375) (lf 13355786375)) (node (lf 101716168335525) (lf 1008916274136907848) (lf 101716168335525) (lf 101716168335525)) (lf 128106595131529) (lf 7852679219)) (node (node (lf 1171471) (lf 123154966773776) (lf 1171471) (lf 1171471)) (node (lf 16040452239) (lf 107761266884616) (lf 16040452239) (lf 16040452239)) (lf 9076798002144061472918) (lf 3178773)) (node (node (lf 810731505810817156) (lf 819740899725983772) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 135802505339063) (lf 90170020102166) (lf 135802505339063) (lf 135802505339063)) (lf 876645) (lf 3260743)) (node (node (lf 10478020865789331144716) (lf 810742496564248620) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 175926223028284) (lf 17181769832) (lf 175926223028284) (lf 175926223028284)) (lf 62129453998121) (lf 10939990040)))) (node (node (node (node (lf 1138823) (lf 1080953531370700830) (lf 1138823) (lf 1138823)) (node (lf 999903581552459918) (lf 8264961095818015064110) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 125907571875973) (lf 9002902910864219226148) (lf 125907571875973) (lf 125907571875973)) (lf 1639371844329701420)) (node (node (lf 110511187370119) (lf 16107044931) (lf 110511187370119) (lf 110511187370119)) (node (lf 3154485291) (lf 10403020812) (lf 3154485291) (lf 3154485291)) (lf 130856783495310) (lf 135805122822326)) (node (node (lf 11745222791) (lf 98966247473176) (lf 11745222791) (lf 11745222791)) (node (lf 131952939434128) (lf 891787498379329544) (lf 131952939434128) (lf 131952939434128)) (lf 5973286937) (lf 3227941)) (node (node (lf 118208171548823) (lf 774706001621647390) (lf 118208171548823) (lf 118208171548823)) (node (lf 101716906541208) (lf 108862791794726) (lf 101716906541208) (lf 101716906541208)) (lf 7852597349) (lf 3408225))) (node (node (node (lf 4630618117) (lf 11543085091) (lf 4630618117) (lf 4630618117)) (node (lf 6641602578041397330052) (lf 8265042163909842763828) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 44535120453701) (lf 8560262135479863541828) (lf 44535120453701) (lf 44535120453701)) (lf 13503521126143666995246)) (node (node (lf 1006739467) (lf 711647911599128592) (lf 1006739467) (lf 1006739467)) (node (lf 11068532857727317475340) (lf 13288562758) (lf 11068532857727317475340) (lf 11068532857727317475340)) (lf 48933972254741) (lf 16376496316)) (node (node (lf 79724123619464) (lf 123155503644696) (lf 79724123619464) (lf 79724123619464)) (node (lf 11363716799950764785684) (lf 127552744914956) (lf 11363716799950764785684) (lf 11363716799950764785684)) (lf 104576584825608356753915930) (lf 3391797)) (node (node (lf 48929945346069) (lf 10603724830) (lf 48929945346069) (lf 48929945346069)) (node (lf 1564827) (lf 16510287990) (lf 1564827) (lf 1564827)) (lf 16443547813) (lf 3309933))) (node (node (node (lf 1543577607) (lf 1008906383028650038) (lf 1543577607) (lf 1543577607)) (node (lf 8486322024707362447522) (lf 131953610063926) (lf 8486322024707362447522) (lf 8486322024707362447522)) (lf 57730333810761) (lf 1657386792662138960)) (node (node (lf 95118293049483) (lf 8264961079325340647440) (lf 95118293049483) (lf 95118293049483)) (node (lf 61026049777679) (lf 747687708499165220) (lf 61026049777679) (lf 61026049777679)) (lf 119311441748167) (lf 3211529)) (node (node (lf 83417800140907063963435012) (lf 94568469331996) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 9002857884217955877012) (lf 130851414065166) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 1826975) (lf 3506497)) (node (node (lf 972878684850667668) (lf 1008898681950699560) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1564735) (lf 15570108496) (lf 1564735) (lf 1564735)) (lf 16577847527) (lf 3416479))) (node (node (node (lf 11208417415) (lf 13423370312) (lf 11208417415) (lf 11208417415)) (node (lf 15637749927) (lf 117661166649416) (lf 15637749927) (lf 15637749927)) (lf 1044945627757707400) (lf 16577880275)) (node (node (lf 25840603750411) (lf 85772107743256) (lf 25840603750411) (lf 25840603750411)) (node (lf 8781505959233624260750) (lf 127552476479496) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 48934106603593) (lf 3277079)) (node (node (lf 17044108140563) (lf 1008892084880932892) (lf 17044108140563) (lf 17044108140563)) (node (lf 135801968320663) (lf 134150485868566) (lf 135801968320663) (lf 135801968320663)) (lf 1925349) (lf 3178833)) (node (node (lf 85837127663780156267462668) (lf 819749694476828716) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 21475369020) (lf 134156391448686) (lf 21475369020) (lf 21475369020)) (lf 132506789159081) (lf 774708756574732316)))) (node (node (node (node (lf 1204363) (lf 13087522846) (lf 1204363) (lf 1204363)) (node (lf 319523) (lf 7896107279136445759534) (lf 319523) (lf 319523)) (node (lf 12027664485213765386246) (lf 140749837746214) (lf 12027664485213765386246) (lf 12027664485213765386246)) (lf 16175177957)) (node (node (lf 110512261111941) (lf 6641512492847125954576) (lf 110512261111941) (lf 110512261111941)) (node (lf 15772000427) (lf 10403086356) (lf 15772000427) (lf 15772000427)) (lf 62128917192721) (lf 7852597337)) (node (node (lf 9346855575561) (lf 1008889885857677336) (lf 9346855575561) (lf 9346855575561)) (node (lf 12282405043) (lf 140746615816200) (lf 12282405043) (lf 12282405043)) (lf 123709622395033) (lf 3162407)) (node (node (lf 100615985488019) (lf 94568603549726) (lf 100615985488019) (lf 100615985488019)) (node (lf 499739) (lf 130853024677926) (lf 499739) (lf 499739)) (lf 7315693605) (lf 3514795))) (node (node (node (lf 9463472261) (lf 95668450885678) (lf 9463472261) (lf 9463472261)) (node (lf 8412526040113556504708) (lf 117659824472116) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 48933703852103) (lf 140753058463824) (lf 48933703852103) (lf 48933703852103)) (lf 132507192058031)) (node (node (lf 11476787339) (lf 8264898028930557345808) (lf 11476787339) (lf 11476787339)) (node (lf 11611234445) (lf 15570264168) (lf 11611234445) (lf 11611234445)) (lf 102762974726248130400632852) (lf 3187075)) (node (node (lf 14161191059) (lf 711654507326717980) (lf 14161191059) (lf 14161191059)) (node (lf 99517816152213) (lf 17181016076) (lf 99517816152213) (lf 99517816152213)) (lf 14899888282) (lf 3408183)) (node (node (lf 1261056275853262856) (lf 10603888670) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 4362575925) (lf 127556503011396) (lf 4362575925) (lf 4362575925)) (lf 7986815079) (lf 3375473))) (node (node (node (lf 2617368583) (lf 10939433024) (lf 2617368583) (lf 2617368583)) (node (lf 1384489) (lf 117653516222528) (lf 1384489) (lf 1384489)) (lf 119310502125765) (lf 141303419363561)) (node (node (lf 9731940485) (lf 900799095949033488) (lf 9731940485) (lf 9731940485)) (node (lf 11745452199) (lf 891820488761327684) (lf 11745452199) (lf 11745452199)) (lf 135804250415303) (lf 3244301)) (node (node (lf 99516339626131) (lf 8855220867485170778140) (lf 99516339626131) (lf 99516339626131)) (node (lf 65424633258007) (lf 12349243412) (lf 65424633258007) (lf 65424633258007)) (lf 1585320401457348688) (lf 3195205)) (node (node (lf 1269787) (lf 7896107275837910876200) (lf 1269787) (lf 1269787)) (node (lf 4228309039) (lf 127557845188696) (lf 4228309039) (lf 4228309039)) (lf 16577781927) (lf 819734300642795536))) (node (node (node (lf 1122313) (lf 123156241842260) (lf 1122313) (lf 1122313)) (node (lf 12416524453) (lf 15033172052) (lf 12416524453) (lf 12416524453)) (lf 15906414733) (lf 7852433461)) (node (node (lf 87420906365067) (lf 86871619387416) (lf 87420906365067) (lf 87420906365067)) (node (lf 11745435793) (lf 17180983304) (lf 11745435793) (lf 11745435793)) (lf 53332287348761) (lf 3490073)) (node (node (lf 30238650343447) (lf 109961632350236) (lf 30238650343447) (lf 30238650343447)) (node (lf 9076626847213796245654) (lf 12349374500) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 1925351) (lf 3391829)) (node (node (lf 103364630364300) (lf 1080958476085624876) (lf 103364630364300) (lf 103364630364300)) (node (lf 680003) (lf 17181884534) (lf 680003) (lf 680003)) (lf 1049465172316979368) (lf 1080953531236483100))))) (node (node (node (node (node (lf 548871) (lf 783715955963707422) (lf 548871) (lf 548871)) (node (lf 10551960982613777399830) (lf 1080958476085788716) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 11953940565910847266882) (lf 1044936279626416164) (lf 11953940565910847266882) (lf 11953940565910847266882)) (lf 15906726059)) (node (node (lf 79791760533807327459983364) (lf 1080981569252753494) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 128104447385737) (lf 1269883) (lf 128104447385737) (lf 128104447385737)) (lf 15839297676) (lf 2023543)) (node (node (lf 10671497359) (lf 783709902341521432) (lf 10671497359) (lf 10671497359)) (node (lf 16174653585) (lf 1044936277747367944) (lf 16174653585) (lf 16174653585)) (lf 53332287332377) (lf 3490077)) (node (node (lf 84023517438318590189256710) (lf 117658213859356) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 101717107875993) (lf 127554355527716) (lf 101717107875993) (lf 101717107875993)) (lf 1925315) (lf 3424599))) (node (node (node (lf 1089541) (lf 11275624488) (lf 1089541) (lf 1089541)) (node (lf 1351717) (lf 11677630510) (lf 1351717) (lf 1351717)) (node (lf 13490512007) (lf 140753998643318) (lf 13490512007) (lf 13490512007)) (lf 16175177901)) (node (node (lf 6198790635083801870468) (lf 6641530507245635469328) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 24741897609229) (lf 11007123492) (lf 24741897609229) (lf 24741897609229)) (lf 5839167571) (lf 206715971502168)) (node (node (lf 1225023080250851340) (lf 963853888913047576) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 8929043885775664726162) (lf 90169349013516) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 123159866572952) (lf 3424553)) (node (node (lf 118209782210711) (lf 8264952079822667284510) (lf 118209782210711) (lf 118209782210711)) (node (lf 417835) (lf 13289062470) (lf 417835) (lf 417835)) (lf 16443580645) (lf 3178857))) (node (node (node (lf 11074117765) (lf 1080959579020197934) (lf 11074117765) (lf 11074117765)) (node (lf 88859811120682653817520134) (lf 1080963973643763766) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 57729259986953) (lf 1974385)) (node (node (lf 24740957888523) (lf 8264925050528321617936) (lf 24740957888523) (lf 24740957888523)) (node (lf 15906218125) (lf 16375832692) (lf 15906218125) (lf 15906218125)) (lf 65426915254343) (lf 3293443)) (node (node (lf 46731190509587) (lf 756690504942682140) (lf 46731190509587) (lf 46731190509587)) (node (lf 134702591025317) (lf 12349194254) (lf 134702591025317) (lf 134702591025317)) (lf 6510338079) (lf 3440955)) (node (node (lf 119307280507017) (lf 8264925063722461151272) (lf 119307280507017) (lf 119307280507017)) (node (lf 4094009373) (lf 13288210502) (lf 4094009373) (lf 4094009373)) (lf 7986798663) (lf 3277175))) (node (node (node (lf 9597689991) (lf 1335360) (lf 9597689991) (lf 9597689991)) (node (lf 1333122667058085896) (lf 15033172032) (lf 1333122667058085896) (lf 1333122667058085896)) (lf 128106595147913) (lf 17248952557)) (node (node (lf 11610988677) (lf 1008885487811330064) (lf 11610988677) (lf 11610988677)) (node (lf 16040452263) (lf 90169080578056) (lf 16040452263) (lf 16040452263)) (lf 8191327264458147414166) (lf 3408145)) (node (node (lf 6641530511650192507012) (lf 8264952078723155656732) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 135802102669491) (lf 130851816718356) (lf 135802102669491) (lf 135802102669491)) (lf 17181712606) (lf 3162439)) (node (node (lf 1269907) (lf 783720897457799212) (lf 1269907) (lf 1269907)) (node (lf 12819226783) (lf 129757942218856) (lf 12819226783) (lf 12819226783)) (lf 7047274537) (lf 89620398735384)))) (node (node (node (node (lf 1204357) (lf 900806791725080606) (lf 1204357) (lf 1204357)) (node (lf 855771350710796430) (lf 131952938975276) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 11953940565910645915652) (lf 8560172045895129923620) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 13429734148749317144620)) (node (node (lf 79791760605869320014209028) (lf 15033720928) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 128105521160329) (lf 882790748243132424) (lf 128105521160329) (lf 128105521160329)) (lf 14899789966) (lf 135805928259798)) (node (node (lf 11745222795) (lf 8264925054926368129048) (lf 11745222795) (lf 11745222795)) (node (lf 1080959579624636560) (lf 7969876220142187741192) (lf 1080959579624636560) (lf 1080959579624636560)) (lf 6510288969) (lf 3522847)) (node (node (lf 118207768879251) (lf 8264898036627138740254) (lf 118207768879251) (lf 118207768879251)) (node (lf 101717040857240) (lf 17181212708) (lf 101717040857240) (lf 101717040857240)) (lf 8929278100447367282850) (lf 3490139))) (node (node (node (lf 4630585349) (lf 94568939257900) (lf 4630585349) (lf 4630585349)) (node (lf 88255274414894044026257412) (lf 100067638165556) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 15503777927) (lf 972885277557784644) (lf 15503777927) (lf 15503777927)) (lf 62129856929839)) (node (node (lf 7379454317793767399558) (lf 85771570872336) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 59926403915789) (lf 1507451) (lf 59926403915789) (lf 59926403915789)) (lf 16309182611) (lf 17181868268)) (node (node (lf 9731956877) (lf 8855401009271242670104) (lf 9731956877) (lf 9731956877)) (node (lf 64324987297813) (lf 108861046964236) (lf 64324987297813) (lf 64324987297813)) (lf 778323) (lf 3457325)) (node (node (lf 7896026205551422750854) (lf 86867056263198) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1548459) (lf 15839199340) (lf 1548459) (lf 1548459)) (lf 15906676933) (lf 3178861))) (node (node (node (lf 13221798021) (lf 1008905283517022260) (lf 13221798021) (lf 13221798021)) (node (lf 100617059360903) (lf 12214501430) (lf 100617059360903) (lf 100617059360903)) (lf 57730333745221) (lf 62129722695761)) (node (node (lf 9887652990688889487364) (lf 98965710602256) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 25841409253391) (lf 2097179) (lf 25841409253391) (lf 25841409253391)) (lf 103367511432038939215151174) (lf 3514795)) (node (node (lf 29139004465157) (lf 6641602571436743295004) (lf 29139004465157) (lf 29139004465157)) (node (lf 9002857885867424759972) (lf 118756785979406) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 15101321375) (lf 3408193)) (node (node (lf 119309428007049) (lf 7379517376979811090472) (lf 119309428007049) (lf 119309428007049)) (node (lf 12684992669) (lf 135253218738246) (lf 12684992669) (lf 12684992669)) (lf 16577798375) (lf 3539321))) (node (node (node (lf 10134610055) (lf 963880277192015939) (lf 10134610055) (lf 10134610055)) (node (lf 128104447402149) (lf 13422461000) (lf 128104447402149) (lf 128104447402149)) (lf 128107668906121) (lf 16577896691)) (node (node (lf 17043571204107) (lf 131951059927056) (lf 17043571204107) (lf 17043571204107)) (node (lf 131403384971431) (lf 108860778528776) (lf 131403384971431) (lf 131403384971431)) (lf 9076798001593970114710) (lf 3195157)) (node (node (lf 810733704834072708) (lf 8264961085922410414108) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 101717107859607) (lf 108861718052886) (lf 101717107859607) (lf 101717107859607)) (lf 876647) (lf 3293511)) (node (node (lf 10478164980977407000588) (lf 8264952087519248678956) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 175926223028284) (lf 130857722298476) (lf 175926223028284) (lf 175926223028284)) (lf 7047028777) (lf 10201096216)))) (node (node (node (node (lf 1204359) (lf 10603487262) (lf 1204359) (lf 1204359)) (node (lf 8191210140077751713934) (lf 100067235512366) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1026930679425286276) (lf 9076689887159191650340) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 16175177963)) (node (node (lf 84122371432581) (lf 16107724912) (lf 84122371432581) (lf 84122371432581)) (node (lf 3020251147) (lf 738675560435449868) (lf 3020251147) (lf 3020251147)) (lf 62128917192777) (lf 7986913385)) (node (node (lf 11745353871) (lf 8264961083723387158552) (lf 11745353871) (lf 11745353871)) (node (lf 1466419) (lf 7969885227341442498568) (lf 1466419) (lf 1466419)) (lf 123709622509769) (lf 3260709)) (node (node (lf 100615582834823) (lf 7379472335485979164702) (lf 100615582834823) (lf 100615582834823)) (node (lf 516157) (lf 11140726822) (lf 516157) (lf 516157)) (lf 7047258181) (lf 3440993))) (node (node (node (lf 2483200005) (lf 11544059948) (lf 2483200005) (lf 2483200005)) (node (lf 8412526040113757855906) (lf 109963242962996) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 48933166964805) (lf 1153049061109858372) (lf 48933166964805) (lf 48933166964805)) (lf 16175194347)) (node (node (lf 2885787659) (lf 86871082516496) (lf 2885787659) (lf 2885787659)) (node (lf 11068532865973856059404) (lf 1269840) (lf 11068532865973856059404) (lf 11068532865973856059404)) (lf 64327135043605) (lf 17248952545)) (node (node (lf 1543675923) (lf 131951596797976) (lf 1543675923) (lf 1543675923)) (node (lf 11363716799950764670996) (lf 130851279847436) (lf 11363716799950764670996) (lf 11363716799950764670996)) (lf 1827027) (lf 3424565)) (node (node (lf 48929945346057) (lf 7896107270340352737310) (lf 48929945346057) (lf 48929945346057)) (node (lf 1466539) (lf 2097336) (lf 1466539) (lf 1466539)) (lf 15369543845) (lf 3162479))) (node (node (node (lf 2617319431) (lf 1080963977066709046) (lf 2617319431) (lf 2617319431)) (node (lf 8486285992611741450374) (lf 109956800512064) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 48933703852041) (lf 1657386792527921232)) (node (node (lf 10537246859) (lf 963849490866372624) (lf 10537246859) (lf 10537246859)) (node (lf 11142112669538808283150) (lf 891802896575283236) (lf 11142112669538808283150) (lf 11142112669538808283150)) (lf 119311441748119) (lf 3227913)) (node (node (lf 83418980840614172431630340) (lf 783712101364776988) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 9002857885867424645268) (lf 135249460641806) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 1843297) (lf 3522881)) (node (node (lf 7969822186296669536392) (lf 1080956277062369320) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 4362592311) (lf 15972810832) (lf 4362592311) (lf 4362592311)) (lf 16040911047) (lf 3383707))) (node (node (node (lf 13355901063) (lf 117653516222499) (lf 13355901063) (lf 13355901063)) (node (lf 101716168335497) (lf 123158724870216) (lf 101716168335497) (lf 101716168335497)) (lf 1044953874296258696) (lf 2007157)) (node (node (lf 25840603750407) (lf 6346391613663047041048) (lf 25840603750407) (lf 25840603750407)) (node (lf 11745468585) (lf 130851011411976) (lf 11745468585) (lf 11745468585)) (lf 5973401685) (lf 3375385)) (node (node (lf 30238247673875) (lf 1080949679992602652) (lf 30238247673875) (lf 30238247673875)) (node (lf 7010591510958326464662) (lf 135249997512726) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 1990885) (lf 3211601)) (node (node (lf 103914386137229) (lf 8264961094718503436332) (lf 103914386137229) (lf 103914386137229)) (node (lf 565315) (lf 135255903092846) (lf 565315) (lf 565315)) (lf 1080992019110461640) (lf 89620667170844)))) (node (node (node (node (lf 1335435) (lf 774711505823563816) (lf 1335435) (lf 1335435)) (node (lf 1351843) (lf 109962840309806) (lf 1351843) (lf 1351843)) (node (lf 12027736542807803314182) (lf 8560262118987189125158) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 16175177957)) (node (node (lf 92919001391241) (lf 684626313834856464) (lf 92919001391241) (lf 92919001391241)) (node (lf 11745452171) (lf 85222083919892) (lf 11745452171) (lf 11745452171)) (lf 1513271053890756680) (lf 1693418338862825560)) (node (node (lf 44531361898509) (lf 10201071640) (lf 44531361898509) (lf 44531361898509)) (node (lf 12148170899) (lf 8560262102494514708488) (lf 12148170899) (lf 12148170899)) (lf 123159866687688) (lf 3211559)) (node (node (lf 118208171532435) (lf 783713200876404766) (lf 118208171532435) (lf 118208171532435)) (node (lf 1007677) (lf 134151559610406) (lf 1007677) (lf 1007677)) (lf 7852564549) (lf 3539297))) (node (node (node (lf 10000343173) (lf 900815593925050414) (lf 10000343173) (lf 10000343173)) (node (lf 1368103) (lf 123157382692916) (lf 1368103) (lf 1368103)) (lf 57729796874311) (lf 16175194287)) (node (node (lf 765696608578928779) (lf 6641602564839673528336) (lf 765696608578928779) (lf 765696608578928779)) (node (lf 12684992677) (lf 15838961772) (lf 12684992677) (lf 12684992677)) (lf 102762974708232082422267924) (lf 3195139)) (node (node (lf 14161207443) (lf 711654508668895260) (lf 14161207443) (lf 14161207443)) (node (lf 134702322573461) (lf 81373390077966) (lf 134702322573461) (lf 134702322573461)) (lf 6510321749) (lf 3424567)) (node (node (lf 1261056275853246472) (lf 117658348077086) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 4362575917) (lf 130855037943876) (lf 4362575917) (lf 4362575917)) (lf 7047274567) (lf 3457393))) (node (node (node (lf 4764852231) (lf 117653516058659) (lf 4764852231) (lf 4764852231)) (node (lf 22542605918217) (lf 123151745450048) (lf 22542605918217) (lf 22542605918217)) (lf 128106595147973) (lf 16175194345)) (node (node (lf 10537279629) (lf 7896107262643771342864) (lf 10537279629) (lf 10537279629)) (node (lf 11745452175) (lf 140753058881640) (lf 11745452175) (lf 11745452175)) (lf 119311441649815) (lf 3293453)) (node (node (lf 86321931657349) (lf 95667980976156) (lf 86321931657349) (lf 86321931657349)) (node (lf 65424633159703) (lf 9932767252) (lf 65424633159703) (lf 65424633159703)) (lf 1585320401457315920) (lf 3227973)) (node (node (lf 237595) (lf 8855337967672552390696) (lf 237595) (lf 237595)) (node (lf 4228309023) (lf 129756868477016) (lf 4228309023) (lf 4228309023)) (lf 15503777959) (lf 10939924496))) (node (node (node (lf 13745036271623) (lf 688163) (lf 13745036271623) (lf 13745036271623)) (node (lf 11342749833) (lf 16107044948) (lf 11342749833) (lf 11342749833)) (lf 1933508) (lf 13724904574675183108148)) (node (node (lf 9731956875) (lf 7379454317788934766616) (lf 9731956875) (lf 9731956875)) (node (lf 16174669993) (lf 828752500516749320) (lf 16174669993) (lf 16174669993)) (lf 5973401673) (lf 3375389)) (node (node (lf 47830836387863) (lf 963856087936303132) (lf 47830836387863) (lf 47830836387863)) (node (lf 9076653869361651826838) (lf 107763145932836) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1990887) (lf 3424597)) (node (node (lf 846763051944411276) (lf 11543248940) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1614019) (lf 828753601907441700) (lf 1614019) (lf 1614019)) (lf 1080992019110232232) (lf 10940022812))))))
set_option maxRecDepth 524288 in
private def p23877 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xfdc2cb8cfc9acb09c46a94d6398e20faa6aac3f91aa931f6338853d027e12c2355c22100f2177c1388c7d04ae0d9435582dc881b0fdc2064247843a091a6b0c3cd0775357e138836f0725357608e80889ab716fc20f4d538442354a6acc02b0372022a6abc10f0049355626484209aa70dbc63e43718bba0dc23d6c6db0f5a17c26a8c7ad0db5353e65e808a9a9b04dc0da81889a8f07246a344e3880201dc27184308fa70a343e94d1d851a34723e9c65f0bf51ec63e987b09a97197c24846e18fa21b826a4c1cb1a8f00fc0564d138b52344a20bc3ff0092105a3a1c7d70e860ea2691c5d11a453516162813486cf08741ac836704920b341854d438cde1a3a698cd311a5d350669f80868ad715ac20f4d3f8db61d2c3b8841d87f2107269ec1cb1a7700fc0544d0f80ca343c68a4d39844231f269bc1c10159343e68787249a6b0ffc20b4d33883e34c607d86e50ed534462d385cf0bf11d763ae87d300ca3442379c039096a04dc20681890eb60db63e886f286cf0d9c1b682c48427084c66b4d05826e0622644c2e519111dbe682876e9a4716a46914d2f8b86107a696c2750cca17e2695c45f0bf51e8e3e987a30ae134a611082589a4f174422f85a90bf934961a486849a231da4668408f9a22021a046c08d0002023a691c45f0bed0dc61b882589a430fdc017840c9a270ffc6894d1f8b961d9a68ec65f0bfd346e15083ba997b32f43ae4d19805e32c2689c04d1a25345e2e982750cd217e268ac21d0b96091a647c5d3191d344e23484169a231b6c687c74b0ee23342686c2e71911342e0e78289015d0b1616282bd0775342663f87689a0f002c00b834902d934163c8872289b7161432244d789b6135c29e4d03994e1e9a680c2c503ee3392658c3f70b3e12cc20644ed8802118465844eb89d614dc2764cff8cde16cc2c74cfd896a103267dc5270846148267cc5b3196531661ff8c58830f0fe4210818706ae1db236cc7910db133de0e3806901590dfe2ed806d08610df61be83b106fd33d62d385fc8deb1c84372c7c50dc90d5e3dd86f486a70d5c1d6835289cb154421184e498fb01e463e4cf38a9a159a678caeb175a09945be4cef843e011c11a4ced87b6151c64a4ceb803a035c6304ce98d6e159a397c7c10e5d339e14a82da99cb02e40754ce3821a009212dc3e507ce096a670c3e306ed337e2c6802499bb04ec0d54cdb8ae615d432247ad8e961eb235ec6bd0f4d08ae10d8033055e08aa66cc13b02d9335e05c81188d2b154429e46938d2615fc34a4c6f83ca31bc29e42138aaa084a39fc7cd0e7d33563448918842b0f9c10a41fd83c607f265bc54f0ac90a6e111829b00491d9e02c8cb68d7b1af43b3841e99a700642c74cd18b96107e1fc841e999f0bac3224ccd87f201942104ccb8a9a1ae23e1c7bb0f85332618e83ba998f01340b44cc5844217642c74cc38e3a1b4a660c13f09ae12c265fc2770bb201ac12b4cbd8fa61b5265dc71d0f4d32e66538774996f0fe420f8089196b1d9c3e886d28eff1f343bf4cb387fe11ac658c043082d32be2e685f8995b002438887d10d7532ae1ec83ec99530f041f747cb8d461b2e36587ca88170fdc205441b87f2106a653c7d10ecd329610d822a994701a40544ca187ee165c225840a993f1b7438a4c9d8a9a1592338c6710a79326e09d816898b70f9462d4c95992a156a64cc1e107be05f41034c978aba32561f88c938f361e743aa4c9183ca084a3c3c4d305071e1c38641718d621acc33785ad0b1d05ae0b5800f02e102c610f80410b6a0d1c141823a815f02c400580ae8d8301a405746bf80121b0435f46fb8f9a1bea647c22106de09e412c4c8b80aa015c02c805300a2322c5a58b6f172a0b941108ba704e20dbc1294c8d8b3208aa645c12300aa2dc4091805700a22e5c2ef8ba9044209c41b78258991308842e9827504ad320e19283ba8f6f0c741bc471b87fe087c02780248ddf1f4c37747138fa21eda364c7d30e250b8e364871a817f07a405f42dd85c60b741dd470b99061c2a643c5dd04b1321609d81a899071f5c3c94c8189162f1a10ac55503ca045c10a47b38442177c12d46dd8f8a1b72378c7bb0de11ce63e287b28da31b4439c4c7f8fa61d7263ec5df04b11e163eb878498f31c043ca472d8faa1cb23c3c6cb0f0d001e0f18c78800b001c00280010b46102c11687638ec61e4438c47378e6e1f343814c7b8eba1f4c3d44c7987a607f2300c5730d2117fe2ff85730c011efe1148b7c8d9b1b343df4c7781ca07f263ac223044a0eea639c3d10c561ad2638c74f0e031f543804c6f827e084a636c33518d71d3c39ac7d50e6931a6201853c98cf13dc25384bc98cb0c7414c83c90775318e1e5816103f531860fe81f9079605b262fc31906c531761c381d898b707940c9821298b316cc20b4c578e221c763e8871c98ab1d341f647578da21d5a3d0c6bd0f4215c2399c7c10e651cc63eb873098a704ec0124c5183ca0852627c233052131360f083db07e20824625c74d18931f5c3854c4783c603a4622c3cf03f91c1e1ec86cf8782077c1f880c90eaa07cc36787069887077c06481f3024e1b9e38087d50dcd0fd62c2857507a607ec35a81610d0907ee0f181fa87e70fd41cb83f29883077c2a083c103e115860f0854707b6081a2afc5610a52157a61fc3d707e5) (q (ReplayFast.packedGroup 6 0x203e5bf802708c2304c34d869d101e305a250ccd1197212824c6c65f195d235e25a8408917701a44c6436786ce0e4a393c661062509a645d88d704d21c9c4dbc75107e50dfe5c6837f1715263662180a691bf00f46c2486f88d6302a407cc1506fe1242405c5db1a851fa620f864d1a051b8e3d386bb994e3342013c02700d61aec3e98cfe8d7709cc0134525806a32821bfc66f19ed05d62cf840c804f009c6d088de804f2d0c5bd852506fe28740138d91015e046c0ba86bb170228745c18cd10ed61dcc5c385eb094505d62928b6c804f28741bf8525170601b46cb8d91015e02b408d8027008600f401f81748d77273c6ce898c82eb30145b6805b0dc605d44db880f02f2202c05a8b2682eb016c5c38b7b02ea05fc5938b7f043a21bc05a86ba8dc7016c3f48b7b164e2e246d680b505aa1b8c07d498d91fe27740bf898c939f23fc4ee8181139d1b0e36180fa943b0dfc2918b831afa01b43e88d8c86ff303c1bf48df9a3a12423eac06b04e602aa1bfcb4306fe1f54535852502662e0c2488c9d180a237c6c780f31b562874538863f093a29ca6cec3e5041d363e6d589b686ff303c1bf4c09863e05021bfc06d0fa20dfc6c747d597061f546044d958cba17da65fc5cf1a851f563ea8cbf091e153428f47d5997e29ac01e8b831b3a1f5265fca6b007a3652535ca6b181f073c5be46bb8d763282405c0f910161b0a604cc09170210d45bf4c0980da1f445bf844b170d1b0e37286c294d72d0c5c18c091b42369c60785251b62169c5c28b8116fe2e2c6d484b314d531f6139806b19f9302660481c916f930262928da718120754292849118fa0b9c65f4db38ee61d7a604cda70a4a01b41bf87d318fa07246044c7d96da2e1402d8b8716b62dfc5938b7b0eb204dc01883f7016a087435d4c0f98fa01b43e88c0f181a112c60c4db19b42364a6d7c54f042136b602e821d16b62c9c5b68137006202d435f48df91be36ae5c08da9970a13245b64da7808634d42d784849b4b010c6cac06d1b29368e33485fe9b4301b43e84d9f8b9a12426cec5a91a69364e3ce8490980b1554108456b8ad6102a292cd9f0a4a364c01e8d9d170514960348c050fa2364c021800f170631f40e381ab035a0f942928c508d771aec3ad4c05980a367e0348d931887003c6214c059706364c0078043007a30146cec1c7012e36745a1811f164d367646f8c9d11c223742798b84980b01a46078c43038a071c6024d9b98f63662607c4550892303a490c4fb0a2624826ccc5970be1365e2eb84309b2b10c42b98d349b2701a46c880ad038a2df26c8c28916f9363e5c38b850d362e326c6cb8708aa2e12604cc0518121a6c603476f8ede3302680cd0119a1361e29b848e9afb2e1421e8b809ad719841864d2f81a20092696c54f18a11bd607d86f504891f563ea8c11087e3062680c7710e4a091267fc49119fb0b9c646c5d904ad31f663e8c11086a303263ec449087a302a630c54d091d310e0d581ad07ca1f5e2aa8c508fab115421e8c128fa7177c21847d18ba210c2379c1b50de51f366348c7c8f8f09c46b5418780c6061a3e2c1e318c11f061e38c428f7700f46c347a580ce35f23cec5cd0fa51e6e2d28d2c8f2304bc680478f87fe33fa3c6c661199d1e2e10d8c8c83e3077c0f8420383c2080a104c1e1041108be10d822e845b086c11641f383be07ca0fac1df03e907b60ef81ec83df077c0f7440787ee101a204c3f70811103e1fb840e84170784105420783c2081a102c1e10409092610e824888430fe42104245843a0912121c21d04851d662278cfc8e831d643a0470f8eb21c3a384c7590e111bae3ac86ea8e931e743a447818f3a1e6a3a5c79d0f011bf63ce86fc8db71d2c36d447b8f2211ea363c7910d8d1b7e3c886de8e531f0439446e98f821ba2393c7cd0e4d1d1e3ea87468d8b1f5436245358fae14d239dc7d70e751de63dd87c68ee71f143bc46bb8fa21aea2b8c7a50ae114d63c585348e931e3c29a47478f1a14d223dc77308f50ea63a383a88e8b1d241d446c58e8a0ea2004c6c500111b0e36180088d771aec00446c78d8e002268ac05f1a5d341e0e68d069983019468a437f88020dfa12dc22104b532fe1108cbe84571674115440388063302668c06519a131160f18c448283079c0a042a384460a8a12bc22104ad0956110825483f3078c0fc41ff83c607fa11ec21f047908ee10f823a846f087c11b4239843e08e2129c22104a510c62008430864f089419344b1880612c211ac21f046908460f28210842f079410b420f83ca083a1bac07506e9138e2ed84e2991f01d46474c8980e232223d9c0790f65362e1db83b306f11b0613981310d8136260c580249b0f0a246c2c133014d360e07e80249aa709dc6a94d8180d6088413982e504ad35fe2d984ec9afb0a2409880a69af704c46854cfd807233f2632c167003a03aa292c54f0a490bc61f18c6484b309dc0358221197e176417782f104b135e6194816c86e301ac13b83708e4b1d2c3924d7781be121212cc2591aeb0d941dd4d7382320c2c66b8313017a199c1654cf78baa1a3a65dccbb0be1321e021846b19ed1af62df86bc86eb08841ba8c869a07340c2f84d718d7e1da26b7c55109d135b62aa848c9ad7088412c825706ca0b721b8c22106e135a625c8d678f2a1df63ea877c99fb) (ReplayFast.packedGroup 6 0x150461b8c790ab91bae375879e9c6b16cc6c78d351c6703940ff4e3184120ae6385855a856b0ae41cd82b49c5f154424a4c37878e03240f94c338a8e26d2590c44d08962c82589cc331626116461b4e2d820610b4248424d849a0df2715c4d9091d38a61e986b09c4f129c27c84bc9c4b0efc6ff4e238b6a08f2710c62308fd387e33884b09c3b06640ec4e1b81be001a70cc3d303f5385e06f81f89c2b177412a4e13895a0502708c42d091d383e03882529c1b0f0c11483369c1716c411c44db8afe136a33ac675096138262d882369c0f090416b4e0584520acc199c3a70665380e2da85b10d69380628284bc9bff0a5415b4dfd87a61aca6fbc72d0e6a37da6fdc63f0212124a6fcc405028612ea217c42f092137de15b83a7066937d635b8cf29be7093c67046218d8e15c230cc6210c32163a118c231063e0d326eac3d11ba937c6118834c9bdf03fc05f4ded863a0d426f5c4b91bd310142404de78b5e34d2368c6d10f0531160b9837c81ab31140fd804501aa05640124de58e7e1c326f1c5d904a91c2638487829bc31d5c3e74dd58d6e37524bdc50512f5377e2f586569bbb001c16386b29bb719f43514dd984820d826ebc5191939375631286b29ba7153c62d4dc787ce371a6e8c4fb0abd373e33886849b9b05240f84dcb83020d8a6e4c3190e8507d60a981f49b8f04146964dc58e021be26e1c04b04690bd61f18d7505e9370602b84450b96022c65a84209b7f070466e4dbd808208e26ddcda108ce066c0564da188ce3682695c5a91a55314e0378c529ac31a1418e8d609917166401686d50da61b2438e878b045a1d841e182950e8902360458c8b01191d162e080570ec2091c18c83dd0e670b6c39987449a9f353c6584db988d234d20bac4b702e936de08d876685e701c41794db5805611445ad4db3808e08e26c6c75d081519ce0258d8c864f19cc1934a718b6e013c5384db1809616d41a5823a9b5b1d3c1f74dab8a7a04f42584da98b0a15d43424d5d8052014c6ae4da784fa0d1c11d4d9b805216ec0918d958c9a1eb63d680889b2316dc0278d3489b3136426a853c8fd316ec3f4426f809e09ba6c7c04d18b129ce22f8d3484df09bc5394d8d850a16ac6c2c3450475360e2d385f69afb168c20545c38b8600a409187669ae317442fd4d55827632426a5c5c50489347635d86d29a2f16a423485fc9a0f01e43e34d038b8a015c09082d50112330e661824499ff174467bc4630bf932e665187c70ae608ec11c833905760b741dd836904a5328e15f8341046932862ef8256991b0aec1dd4c7b80a6345465a8086988701ac0564c17838e328a60ac40b18f617c2609c5b5047521be43787a898230c741f1837a981f16ac23385d10bf930360c78140981701a40e280ac850f0a1c020806b14e5300e2d5823896ff16a42764b6d8eca0b8c1164b5b896a1032371c6e30be12b5e2e68d948ec7168c6528763081929ce2e985ab14e334a412b823b05e208e2535c5b70471287663e8490939f0b0411c492f80d2071405348e587f235c425048d7808208d245dc551092521be364822c901701b423380aa8ef315546484777808611b40554775879607ea3b0c5c104c609123a3c6d50da61b2438e822d194a091412383c306560a541ee86c50e7a0d8a34dc5570d711a6602b82631ab11a5e01c88d68b8f04ec6c18cdc85e70bcc64645919b3614922b5c3e506f512860318d5488131de43b04027804e2d0a203c60708110dc601a837086ff156c3a3879486e3128c3bb877518fe329c2b54259863a0d32077c2a10b1d009e0778027170609645be8371171a0dfc2378b850d322e2c5c785a71a2d0dfe02f843306e22e342e3841f0ed231fc13b806b170e0dfc5c2846b039e2dfc29288df164d0d9e29c848e8687342468a425981de009c203880b094210142f1836715ae11c460181cf04ee0dc460b8697182a124412c83430729102605d82a2880f101c2048b8089431284609846f18211286232846718310d9e1b3802686ff0dfc5c34409804e119c5c3440781de0dfe5be869b06e22e321b3c465170909a62e685a50cb217e2077cb4301de2dea0c3c4fb0a0a2392077c02706ce11bc5c2802708662e0c1bf8cd10ed231fc1b3846d01de04cc0c3850516fe2c9c01a8408830f046c25040ef830e009c219837f19a21da463f836708da119c2378d9111762df41348b7f16da36ac0778b5b125e2e342e78d4b170621bc28685f90b22101a497c699171624b61a4839490df24bc64e849d125903be2e583f900ba087409b81b501dd09a601385e3086601f41344187804e0d9c2378b85004e02840d8843306fe33443b485cb07f2017410e836708da119c23785e31b2201f45be81c503922dfc1348b5b16da36ac09b80ef80721afc077818684d321bc27d826890df12845c1437f804e0d9c2338b8086cf36441bf886f139e2dec5c28b87004e11ac2198b8319a21da463f8b7f0a4a0d9c0998b2686cf009c2198b8319a21da463f805f0ee21c942358b7f0a4a172c5be8a1d007e029c6838aa7164e2e2c34b8367171928765c18c7f16b600e465049cf981e2e12437c02710de11945c0486f86fe2e12407cdb30945202e405846510dd202e608846118190dfe1bf880f004e13c42028471170e1a7434d8b8d10162e2a1bfc419170e1a6c34e837f0921))) (q (ReplayFast.packedGroup 6 0x163a7a0c31d06ed06f6041851503793cfe01e80a69e7b338c1074f3b88463cda79cc03d01513cde2a8848c9e6b019c08c800d0f4917762ee807104ad3cce00681189e6312c429e4f2f8e12389a5a0c07100ea2d02796c64517f134a60358d289e57142c0df4f2982e63242793c0830a2a06fa792c0e909093c8e6c384e692930f5c1f74933926617a4045461182861842479c8f312923c860408aea9e3f1d341f94f1d87820efc4a9461599c63142308c0c103d915b630a856d0c213c6e35c8bb69e3315443e94f178c160ada217c643004a04442174f158d6a3934789c2a10c113c462f486a6942b318c50a4e259cce3892787c42308e53bf61ad853104113af65578aab0d89285677e831d1e1e0f8c1e68a151d7a26245068a7d078203247518ad10e0a0eec3978293056e182c3594a15942a1ae2787ca151e1e046c1884efd9dfa3c3e50a8f0d879a1ae47484f0184660d3277fc227069d285650a83851e01285650a82fb1dfb294c4c48a0d07ae3a946388efc942b28547868eff1e093c364c483f307821d3c380862514fa150c0f98f0b81821212784ca7d0a861c1a783c16306993c161f58ea50782254a781c6230d653c0677d83f31dff1d3c38089891dfb28347518a7c9df72edc15286470cce19843348baf17622eb430186110b763be631987ae9def150c0f94ef5853e0eea779c5550c7e045c2494ef1844a3b42777c195042d0d6e0f08c490e620d6c3a14d8983223622776c06701553bae07481fe99c7044c6714361874e0b441b04d5787c20822088c1151aad042e088810a9c6705947194ee9968e383c5c84ee784822e42772c72f0e093b8e0ae816500493b8662582029dbf064c10b4edd87b639ac74e4edb9896082276cc0c11c493b5e0c081ba8217042c0124ed5869e0d4402582389da71b343a946fd8dfa1d52768c31f00490d6e16b835b04053b3e0ae80249d9b39e424240ef98ea03bc1dd4ecb87b60f5c4d54c03808e300a50ac3d914293b2663883f2942b0f5c50a4ec786420eea762c3ff080211c2761c18504053a2674483549d831ce438a4c999cd63262319c7130c6532361e4833919193afe035825285b30e9c16c40bd817a0a8a75ecad105e1315e1168c57048d3aee2a482089d730f6c1044eb787ca0eea4e7c047139d3ad60c28eb38a92081a758c75707e53a261db82ca85330b2c14c83128c7b18dc31d858e8ad70c742b546398c7218f42c74d8d8936363235ec4350d79366e22c8d9a86e310d41b84cb984da32e2680c43f1a0139c602e8e709cdf17047374e018a7e3802683c5df1a0d34c602f8d308fd310fc3f4459188961642675c00d19d539fe2d08e8895bb016473f42058a920812547cadd151d37761e88ddc9b9b0f146e6408d8052023234cc45b0d3135f60198d7c8ec700ec3b14b5b80722d6a490c50f124111ee1fd847a9d5f15342494ead807635f22fdc2750bf539562da8e549a5717446954d1988a234620bac03902e936fe0348dbe994709f46514791808a1e4263bc1e318ed085e2aa8216859316c41644a6b809e29aa3e9c0790fa53aae0f183d30d6a18a430d853d0956163a199c33305613aa62a083c50a26156c63c8e529d4f092c6704ea5877e0faa751c543186d085e1f38117042d03561e780d49d4315142a0855a9d3f069c6ce47878f0e081a74ec54902fe081a74dc10702693a6631584849d2f15540838c509d2b064c1f283769d1f3a3c2494e93809a379a748c62b0d65295e2828a569d1f335c039848c9d1b010413f8e0a8593011c164823c8ec3015c3b04add888e114c56e4e89865e08b2680c0650fd1337e13e8350997732ec1224b6d8b4600ec5b6489d80ca22725b6c175065e2db2669c03b0b463292453c01b19a522762e58d008cb319643224899913222740a588a69133054c0a6889895b711f455f4ad98b2e102a56ac0471d112a662d28a9895270c340848134951b013466f4a8b951a2a2c5494a8d951a2b6c12f8ad8951b098c1328ad495172a341308a8a8bf719942e985fa9d1707040534e898b620b2411c479b8ba61e6a6b8c6650b4a35c2743caa904c22aea705c2c31c153a1665e8d589b4f16d46d34e838eb60b3438e82449d03315c6524e7f8876107a73ec04501d539ee29c81e903ca0464176848c9cf3078c0f48e7781d6012423f4e7584be02220b7c04d02dd39ce1b782529ce30b542e286f49cdf164c13185f09cdb048c54a4e6b98960fba650c079194139a622c859904ca366a733c72f0ea5399629c84928b8711042e145fb8b4a17ea731c1b709923702711c40109192a6633185f8952f079c0f48a970e3600a40178a9884f3174c13c85f8993f327c0674a97805a00a454b4a918096388a547ca9108722a3a699c05f1a65108602c8420998b18146624cdf83ce078c0b4458b83ce07a42c58cde9cc310cc69a4e5f881632f40444e5d8a8e38c2682c4c506b201540d98d049cb7174c12b4e5987b60fba72bc5bf0ecd08160bf820494e3177c03c8a709cab0d1c11b46178c2e187c2c74e538a823732728c007008a3862727c19f034a0092711c34b1c45393634086830b1d392e040812a9c930f942a981a71921391e2bf85730d0939161f28193041d390e2a98195042139062a98195192138fe1f281a3041d38f62a08c369c7738d423f4e398a8230dc63c855a9c6f) (q (ReplayFast.packedGroup 6 0x3da63a787011bca29f27a6c5f50a363d2e2118476930305344c04f219ac637323c3c1530f0d184e3098a0c92a7188c35746138c262792391c3d714a5184e4a982ff0d7227944c487230192294c53383d70c25319617384928e4706ac51f811b12a60bfc12580c9059a06ac59e8ba30e462eda499c54915011c8e144827d05160e1c57e8b8f17da319401680570ec22dac39181490db224ca784c60b0ca139f633b8f2093f7054c4f4c67d0669254e78489e913f60f640d589ef12a63c143a787011cf93cd63118f6e9e1326247848a2a9e43182c3574eff8756314275ac3d914cd0cae19582b09cfb37945024e799ed21c0a632c04518c939de1918ea69c4b0bb41884de5878a150c0a981f0982700fc0b349c587be3ad248ec70103e10d8e0c2854906c6379410347cb8182120a3c3c73706690d760078017014d090e0238c1283570f340d58e1904860d247bb87ca84870d741218bb705fe1ae2121c11b04860f340d5835d0f0e0f8c18e81e31c323b545488b7d062a3c0c33482dd138a10a67a68bac83571e1c121811b035610a41c18314885306ac35c83cd06ba1e1c18e811b04860f8c2148b3d04863d3a214c42901d63bfc0f48e7c8853011c022834c835738cc121835d0f0e0f8c18e83cd0236188c0d581e507760a7c73b41ab879a046c1218f771d7a0d747a587871e420e0c7128349123a0fcc3a886cb0d061a0433b862300260f8c18e86690cc239e41dd80ef05ba0a7c16f80eb001e002c0248f35070217840d5842909be248c5e98af302422d3a79ac6870bb61a8c23a8922923b3cd448e8ae49e430d743c38243023638cc1f1831d079a0bfc5568e7c8f0f0d7410a87869deb294c479c68915011e1e3c38007048623cc35c8f4f167923ce71987878f0e23cc3e549c5879a0b3419f8a910d520b741dd8b7d175e2e4416f82e10b3a2d1c5d8805d0c061714122871f0f623bd430647cb8d721f2c5db48f39f1623ca3c3c0c114ce3b2c3c348f39e960f341ae8243023623cc0f18e1907260c547818669175a279433386b5067e2a4416e8f4d16f923ce7a58243023638941c98f2115d63b2c4798f6b13893bd63258ba89cfb3bd473e4f91877e0aca66fccdf06a93e3e1df82b69f1b002c0b44ed5879a3b5435a4f7f86a2012c1a74e7d9cfa3e0a613c693184d004e010801301d53bfe77f80eb03d20eea783c2331e0d1f5601e87d494db3dfc020834c9247248c28a850d14d9248e494850912453e2e17f835c9f1318fc2494ec79d8e163a791c29f01ae02fa3e7c4230aa23c8a3a0c7410f9d3e1e14f80be9eff0d342da82389ec31904321858e9e03068c0ce80249dff0edc14f80eb008a3c021aec24302360d7477f838306153d6e57a8ae904c22b9a77fc24302360c4477f8ebd0cce121277fc11b04860c441e6835d1d7a199c7ab80c1145626247b0861314cd3af61e68f029c67188c24249d594a627941208a2a8f971f2c714491d923a02044ea4e259e7e00f400a80ea938b240c04089c49b9738947524a15879638ca203c6891b950d767bf8a150796078c1218e19000e39440ae835d063a0f947248c750776101c05d86b505461a042c3857d004a1a3c0d1837a86bb3d6c50a8007018238640a18c63079628ac7b0829514ce0efc752874f0ea22aac5578ebd0df61b2c77f8677126a294c53e850d03760d743514f81895a14f230ac55518d218527bfcf7f0d7228540038f7f1e96046c49a8a7d0a1a2eac3308f810a411c367b4870c9f0b39242904ecf8796078c6318c7719d63b3c3ba4f838b6a36cc1a64f818aa23a3a2dac34d0b6a0d427bfc243142a0f2c08d8f0306213df603b81ac9df7124c31b8efa9d6f0c7475b4eff8e5a3bfc3624f7b828638627bcc34f0776089c14982b29dab0d3c2d88ed49eef188c35a4ee59dca0ada7bac1a71e813dce04081be9ee30a541584eff862e3bfc1584f6f890a11fc7b6c04919c928564c48a2b142a3c267848a669ed703243094f698df606ea50ac243145627ec5028a1507820f644818f6787e231c459f4f65893604aa7b1c55509253d861ee8a529ebf155462d4f5d8d12129c27b818509a53d6e1218a0c9eb3064c18e8f410bba0dea7aac3e113813d3e4c480c914193bee249863b0b1e185c743c5b308fd2a765758b9104c62eb23e5c3491c311e1e30989888df31f2c3a8461387820fbc3a7870103e6150c53e42438792090c74883050d7115be34484a70a921e1a178c6091c99090e77d82f10c56090a178c3c91c320d2478d42439df60f2415283290df20b3417d8f4b07260d641788abf0d6a0d243418347153a2a9c2ce8037045e1c4438a871d0e72184c2b7860315860b9c6578aa91d0e090a79ac91d1eaa25d277bc6b90d651be637c8c729b8b37140df4b3f8a863d3a37ccefb02360c4c7a583490df20f2474883f30e9e1c04330834707260c7459f8485058a079429c8e8e967f0ecc16580c1131229f41e08ef68df30e4c08d89d5123a25d452f80810a1a150c0a581bf15ca2d8437c85210e0239245af81ef1e6a047c59f4f579c320d2435a4f558296297a7a9c19118093c6e00382c70d693bee77d82fb1e353d462a183c11e9f052c0f84f4d84c22e4277dc11b1df60c4a790c9d51e4224726f9c1971be53d2e50a8a669e93052c7134f4799c630127a2c4250921186630c8f438c12) (ReplayFast.packedGroup 6 0x19a418282fb09221004650833b03b607640b1815b00ee0a6c54e82c50c120bc62008d9d069621e443682f108562afa43cc401084a108c43c8abe867702ec17d83050cc20af42488ca10cd2199c0c3864706522a741628fbb0846249a162cac305822c020c3c0bb1c2a0af432386610cce19a418282fb092232844ee838507d2367478a833b030e2c8c73282c49e2b0ca455c8c8d1601277605d8661057a124417d8305194219a4333864709cf0ca46ce83471e2a2c021dbc55109cd02ee33080ba835f11dc2118427035d0bc63e989dc81770af417883b703b602ec3338d9d1b1e11fa05dc4910802076c0b081631e8a199c6ce80bb1c653c9600a800b01d51c2e385855c8643089419049dd852227721dbc6611e4a0eda798c5130a1e2492792c2bd1e2b22ec4934619917610c21dbc2f117550c861db83211e850bc633082bd0cce19a46ce868305e211fc20b848485e336741e6849108023d1423c8f570826121405dc0eb003e02ec178429d8b1e0a7430c4f13878e07c270ac2bd0aaa1984249492192422eaa6cec3cd0d690dd61ba8d9d1c293bc62af8eb799260fca15ec661057936ae2298c2e970b079475b4b0196022e121a9cee303f50af61a983c9057a18947bb847f090a1a0c20b4d73818233c61e081f2981b38e449e4b8597a62bcc5ee84590e950d4e15e8352966712b460649bb83363d024a3cfbb16650d4e1e68f351eee188c71d433d879a3d5a15ec2bd060a0cf2119c233009a0d4a19ec2bd0bea0cf423a894708263c4a4a3cc630aae0af419e85f51da211da244c507144d0cf63338489067921be4bc85e19c7227fa19ec2bd08460bfc33385f504ba10cc437838903b6178419e831d0f660a42437c647124e2f745f08bdf0b76180c2c985f10f521ec63d8860c8e972f745798bdf17322e142c98e6f005a21ba2f0c389079a3c1c7198c6319c9105625c874b0ea90b7e27d850513750af66d583c905be03b42ab86250d6a1a0c340866908ee38cc74484f105f60af47928609091a3cec2aa85211ae6229c03780710bc21a4c18e838506ee33c41ea84150a8214fc4a34dab9b563bc4789cce51c653bc616f85570cd211dc6318ed19e76148243cc4fb0a0a21e2763c4fb0a0a29ea6d5c2df0cd2307e2098474957f0f3472686b485bf199c16f848988ba11fa20ace5d13250b7e20080730cce19a460f8423079a1054244810f05d20bec16f82e519ca2afc7684489879a199c0398489080232841858e891ae607940868ef11d8e0d341a786711b553b1e0f283cd0cd2199c7638f3103a60d247bb4ec7924e0e4c56183e51f5d3a261608484882b1094200847f00220f340248415009e3a2418582e905be0b947898abf1d8d3a261e680491d120b2c14e8e4c983f0f2c3338423084a12242008c1f0d6a008c7268f150c120a741854f31821a36241068c749c3f150429f88ac863f0c7c1908f309b370f2c7788351069e087c7714c1f83c6307c70f86b4983f078c29e4c1b81ba0092606c31f181910a62148b7c983300340058118835f076c0ec815b035d301e38081f290db143c282886c92f7143c4bd4ac397ba2bcc599826317312afe55f8ac3156e2aec5548a89152a164c02b82631b352c8e5918c0718322cc2493c513124d306608e8af0980f047c0908ae0980301b402080aa8e171c2c1034b23969a2c8c0918ae28573151c15c820697ff3edc1f98547160f0f6c76d492789f6249a581cb0717fe09841328b0297ff2bfc1318bfe960f301c60d825f160d2c160b1815b19c52c0660c8b0104c209945824b019602098c6004c1998322c7c12f8c1e9f77144c28788fe9d130f24024804d1d112cce5998bdd17a62f845cc8bdf15e6164c02b8d9a9f5f07941e48c7501ce3ebc1624a5d89f6141452e4f1f98923c7a7dcc4310afe12c237cc6f907e53b4663a8ed10775061e0c3842311bb141428788dc9f6f144c28288fa9f6b037c0fe4fb38a0a22d248dc5131235265e1f08e5c8a13265c284899894af143c52b4fb18a0a230a48dc505123538c62a383db1c61249e28289269f5f0c7c67149dd89f6143c4ee4fad820e390a7d3c1071c893d3e1f28e969e670f6c4e04f2994d6382467784829e0b19f43c34e7d832e093c1be48a79f16229c2c7415f80ce3ccc05440e381c6057c0ff4dd9803a005c08c48a7914e008408c436387be0d8a0fac3c50a8607d216cc24105b2376273bc15f1f4d38160c68e76856b15547944297852e279473e89c114ce0f6c74881ab147e0ef41f5874f0e6a1cb45068229056a38a46fe86770c163812775c3cf1dd539f614b811b042a0c4a15acf4f035628fc50683c31e0a1d3c3968735056a39f41994981829226027d5c0c1000d184e5958cef16f90a5e12e86131bba09743098a67035628fc1de83f30e9e283471486771bfa182c14b4fa9877a0cd214bc0071c3203040a18df6818b0a5c06282b69f4f03940fc4fa5834e085a7d1c2c706213e86255853c9ea7338c7a980249f3f05347134f9d852a0f0c3624f9b9c3239440b64f998e5a1b1419682b29f2f09d41be4f958aaa078c63a8c7718de1852748c3d11d213e4e2d986848f0f0f143c38de49f17007c00c81188cab18c42f286549daf1a2427b86a29b930f746e44eb58a023b5a309ceb50c260bdc4f24eb5945606ac75a8a67131228fc1e08f6b87d6)))) (q (q (ReplayFast.packedGroup 6 0x154045427b80d609ec6a44cbd9afa32f40144d3180ae3992697c2e51ce532ee16a805d197531be0998d0a98373e743a74c1184ee3eea603c5cf0d1d2f4e09e8c6f075607ea44bc3db078215044cb4893829607ba446c4851d261202442c49d192d21ae05a8d3081a7004c0698c1a903b004c06d8d2e8c4311f47c986b48b0f282428389048a3f0e1460844018436168c01d86208027147c4358897103a161c44980130802221429f8bd3111a13cc71880ed09212f4e0098f3a8a3f161c28f4b7187822522590c49d1de12b7e35c8e90951f12742af44378aa610da44bc013080235b243acba117ee0b545ab483b878e2cfa401cb3717120abc5f744b7896e12423f1c12d0921147e0098401091a154428f88748b0f004c7114581951e2b7a2bcc1051d3d008675b855a802700840094437820a3f4a1ffc3db1d49004e44b85810b0e191420080130a9a3d72009c437002613c431683ff1126127423f85698c1610f66c5855e886f16042c38645002613c420083ff0fc6042424784810aa2153406080df01c2224c446883b10063a841e38541180e1e5200dcb211625004e2c385810c8a0854009843d08020ffc239848101be15a470c85511b7e1f8c00d88930802225c446849d178e2f4c2648b70802710dc43a85810af210041ff847308e23f341ff80130c5611fa009c3ff00261202762c54107823b0a6e2cb3f0296371228fc51f086d31a62908be498cf38a433386b49873150c33e8c66985f0f4c7814c2d9bca30ae38484bc9853037c0ff4b179bc21a9a587c3cd06a12c2e21d8af4914f1ae414b436386321a241b1465d8b9209222b4c1e318d1110e63c855e82330d540e6834e80430ffc710401b8036110c32e85688037229c2a68401003600842478e2316160bb408c4b0b8b0e388c2c082150c89229e22185810af210041ff85f70bf2028c2394443886e3b1443a443d90ea10de21b8b0f087a229c5858442961f0ffc45384011771110e20083ff088630b422a8c288887110c21e8c30886f10dc1ff8b1718560a345874c2b88022f2258bc401179210cc2c085790bfa0ffc587cb0f185e10e461d4b0f887e10d461a4437886e10041ff8c2b161e2c5c21a8b18985710041ff8c39088211346154c3988020ffc617843b18711c2e2a383df0e153f4e1f38c508cbb1974711c54d1c452c562a6853c914f10044538fc116172f6c21985810af219a42fb48a7889210d45e44437914e10041ff8437161610f45864437889210dc58a48a788a2229a7e8c31d079237c24ddc38513753f3e381877f09753f3605185f8914f10041ff8457088a30a225bcd6d114d103e25b840e9aeb0da46ba4fcb80d6351a7e4c0530242116404449df8c9e277a7e3c5990be13f160218c589e8b166c7a24fc19f822f745e9843f17913f0e7e18b6f09962f3a7e1c4c9098e2dda656c13719593f067e08bd508862f1a7e0c455087a2f2a7dfc4350ebb1d74756479d88da16a43ce440d807610327dec4691b213eee0e780ac9d1701a47454faf84c6015c65d4f8d80be047c1b84f5d85da123a7abc05f1ab53d1601a840a9b0b012c6c24f438eb6329c56e4d3f9a7e022a690c59708a634820bbc1770d7d356668e8d588edf1dbc66640298052048c044441f88663642000c4350b36107c000840a9e3716ac14082c3046d183e3258603055e183a65dc5c119753c567ad826504c62dea768c14b1cf22cfa761c3db0a8e325a121c347048534de034803f1a6d39fe06f84829ceb019c0544c038502300a732c02d1ce9300e1608c02999b172c6664d639ac63102729c0171f1938ae289855e9c2b14fc2a28e271ace1562702c17d07be0ae26fbc5eb0d4d362e32986cd0f31324e1f78c930abd182630d86089aaf3adc6e84cfb877a0fba30cc54509f6156a2eec61909210dd62ee837499d70f4478d4ca98a923d72645c1e319d52ffe1ef8ec296670e1c70247d582661f52580c0371cfd09e62d3827895870f14729410f821e3e1a3a3c0370e8d1d1613187449243098c645433387860cca472c5511c551bce1e18df68b8f018c47244e780de171a06ec3f70de502ee05d83071242037405d86470aae1984333866906120c04580831d079a139c0768107020604bc5998ac317fe246a561cac315720da43e383bb0afa02f2599ced10a4d139e2ab849119f632842734b0181760c2449080dd0725251e1e08996924302ec18386610cce02ec18083090cd203743238921128e124454ec12f0909251e1948557194233ec2118479124e29ac580492186020c2432383290aae149c4908491026a32846ce8a9d0d063eec6d98b009243155c2938301061204bc4908a9d128d24862ab852719423cdc4904b1f87b20f5c50b4b03961e112c58f474b869e363c1a64321803a05a2178c3c703e5037633080dc835f038474c40dd8176191c19483cd0cce19a41848301060e11fc7bb848501ba0ffc53586830d0204bc69a8491092622ec2198f45194211742aa868f064206bc1c28d8b1f062c0c30482f10e9506be2488ca1065206bc1a481d302e62c0452e82df1e3e15824eec505127d265e6b181f290f3056c59942bd8a8e15144df40bb8cc20af424886670176155c23f88bb08ba147a436c0f3132d0cee2a388b6858b0f6c74e41d987b632a20c3c0f31aad02ee0c380bb057a191c19486610cce) (q (ReplayFast.packedGroup 6 0x2be45ba835f0de63a025a7c57b0b1a318c34247ff879a2e120b3c7ff170233cc5a78223043e2e540b3880b87a22cba0b3c0230022059c002838f16562d74064880a972b0f340088023044a087c24286a902d20d5225ac3c109692e065a78c9d0af6004428e8d350901204e2f48812969f046c008801f01d618ac2bd80110032008c2c6854d193a11fc69a851708ba12c473d853c96970b3408d83d31662311c1884b318d6e3c0a597c62b0595221e24e84930aa2221a181c3ab0446087c1818b31059604cc5974b3997de2f5c3278be8966b088410f8b9d171209845f44b31858e2cc418185890b061e342c18491026a006459a80a10862375c35c4b35826a12440088019015a119464e86b896630c0c0988b2f8b0615ec110821f0bf213d441344d5804616342a68c9d0a7a123426a84b0965b089410f83c906992ca61f28f74964f3c1438083a11b591ede1c187b6964b153c64848438442087c27a48418a021a24351456f830a15ba3fcc53f0ff120fe28084e2906f03240f6482b8a0e3d72409c3ef1bc21a92408c25d101b160c2bd85f88fe7112c60a44f59e2a3d6c5cd825f170d138e2a4817f1fa912de0418f2a86ef129425d432f8022007c74880ea82c30f1479040058236004400c801f1f560cbc002867702c2366c593416190a60ddc19787f31f56046c0088023003e0ca425b80a5165603ac57083ab02da058225bc11b00320cbc110822506ee00440548e95096e305c0cd84e307c63fea271cbab02363e2c5a384e301e6203440984f51021138e41f884309ea210225bc3770236004400c80a9065e001411082251d2a046c6708f8b168e19f442080f310210dde19787f30236088411284b706ee33841f28f8b165912de1978fab1656046c3f9832f043e08841488011003e03ac25b85f503c60f4c7fc8c74896f087c11082910236160c2bd8019044a17dc17f865f096e0de41f28f8b0bb912de08d85890b0615ec2c684e3096d001619787f31f560d6441b8b2507ca0f8c00241618022007c0fd80ea800b046c7c58b29000a15ec00880190b1a007c342882b165a02a40b08b26965b046c1108011043e007c14883110cca19a45918dfd01d520ae08d8221043e20ac14885f5062120ae146811b014a3e2c1d5825d0b12160c11083110c8e3c0c3c686b7035620ac5978b2d17212cbe5978b4e965b10cc5968bdd165f3fd44934b2d8b3232ec5d8482b843e2df2002c3ab04ba046c2c485830af6088400880190b1a087c00f868506522cb40758c63105632cc69e843308de119418886471e061e3435b8521098a00145bd876f17010016002876f165e2d2a002cb9b17262e545cb8b9d0b3200143f44b2f8ede2ee45e68bcb0b4632ea415c11b0442087c148882b062219a43594b2d8022008c003816903962c8a594c11b0022007c70c8b2781d62caa592c8371f56046c2bd80110446163400f8ae101d62a546b04ae183c6088c11283d3077520de08d8011003e3eac59c80eb158e0f4c63a8f771ff10cbe08d8011003e0d647d587f307060e1c19780eb00463e6a415c11b0c460c42197c007043e2c9c2bd8011004616340b38b25006e20ac1978685167120ae1108b29043e2c9c12e828b05122cd457085990b82015c62b480b90561f940a487f48fe720dc7d5811b0442004400c821f1ffa2c9c59487f304c2097c59a8ae110161ddc5978b2d1f7e2cc23f9cfab1ffa046c4108315000e1fcc59e8fbb0d6e15044124ffd8236004400f80eb07a6046c008801f01d6078c2c1857b0b1a089418583e301dd2c1e58383f29ff70de42c1858d0d1d3eae7d588369ff30f8c1884fab9f5603243ff47b784961eda7fbc1ab11c122f60d588bc9feb1544211848e9fe7061434483df18bd15be27b856e9fe339ac1034fef863a0e141a84fed87b639ac0c3460987ce34b2150c2a10c113fae0bf84fd05713fa60838c049c5712647154fe78a0a3d72094c6eb02513f9627e855a9fc715147ae4fe18cfa12f27efc4ad033e13a27eec4fd1d413f6e2a381869dcb03247728e3c876f108c1db4fd99ace12f27ebc50d1da11bf60df86fd07dd3f561ed870d8e1a081a615cc2b03e13d9e1e08f66985b150c0a98c2c9d7f0dbc75f4e81805a097c02b8e81048d39ee73d8366812b026c04a80249fa7361c2724e5f805e113402b8e5e9f9b02e4022801298a331441d581fc9f773b2461b4f618a9e0f4c0fd81fd1ca234b464880b9002517562ea86b30c0a05c225ac1491d9207b2206c5a3096a10326c5c1b31b15175e30285d70b1d1b9e5ec8b5702422bea092c1250dce07ca7aec53f0ab53d4e20980e509013d1e060860b0909314e2ec82e71aea0952009c01318a50d4e00983529b37004c6cd429d80260a7255fc013157d2c160098b049dc7004c7714f0180263c0279ec0131ea536260098d889df7004c7a34ef180263d82767c0131df53aae0098ece8c7b004c31e4e9380263cf2088c0130221338e0098ce2885f004c217410b8026042a077c01301dd33160098cc481ab004c06a4e8580263aaa31cc0130c71393e0098e4e8c2f004c30b4e4d80263932273c01309cd0a6e009829a82e3004c0b8458f8026163a012c013004939ce2268eac9ccb015c4908d309c6304843b34a7184d629c26c6ce851b691af62e580651b1a1af47e34e2380d609cc6a44d8b805a) (ReplayFast.packedGroup 6 0x2f8c565869d17fa2ed45fd80b1171a09845d086ab0bc611c23ecc28917691f0e03780731f851ef60dc81b716d23f345bb472b8a86054c25e471787a61ad238ac02f08a2353a385c59d04563b0430746c7958631e47ee467f9e02085a328c3c1192918561e0874d0e9e31243808561036a07c2308c6231cfd15be1ef856e8b930ef476e453b8a86224a217c1531871103e01c840e853314dc14c422387a2088a1dcc03f1d150e9e2a98fde87372b847b0427b88de09ea13bc2771f950e6621f8f5686c30f0c7cc435b87ba0d6a1a9c05712410b661ee82d8863f079430a430387b2372a174c3cb06a50a7631e829c85b70ee418f42cf85ca319215bc583085d0aae1ee8360853314ec3e6422587123c1a074c3d318e618ac0748eeb1b620a6210cc5511f1104e6191818d19c103361108ba3043e2e3c16a8b59060e0c24098812f15fa2cf45ed825f00ae39a440f8bed055e19945f940058b12160c667800504ba203459a400582ce2fe418182db15ee04cc59b813116aa02d410f8b890066172402e870b056e2b14560800507aa0eac10c8225059e0ba43548bf507320aac1cd83f10e861d3c395866d065a1c0438a87170e321b743e180cd0cfe150c0f8814302720d543ec86c6873300cc1d342e9843e200c419881f051a2ce216dcbf9043e2e240b385c9000a0eac2c182db0c22059c5fc83030182001c174882f07360f1c3fb42e98182001c0b385c9043e2e245fc830305b6097c16782b7158a2b041ea839885b7087c5c4802d0b92097c5fc870b02ce00145aa812f166e02dc0b38b55025e001c17482b70e622fe41818ac515820f5416d883d07330e642ae8742816f0a9c05b83a7993e32921ccc21f171200b42e4825f17f21c2c15b873102ce0c0c1ea83ab074e0e641f887530d9a1ef45aa82db05d204bc4238829166e0abc39586510e221c743b047bd843e2e245fc8167000a160c3de8611966e2f5c016825f0e16184472f86b517de2efc3ef8be9167211647e48d511cdd1f7e6c18d230866347c5e647bd81da01f40b380c102691c2e2ce85a10e162fba167c2a7059e207c17e88288e5708ac1168bef065a1c2e3548bf487370adc398816717f20c0c5628ac1043e2e241ea882f07361aa45fa85a117621cac41082fd051220f457b8295005a1d0c196870b17ad1cae2c1825d15322cd2385c21f1712208411682fd05160a2438c883d17d22bdc36c8fc905b51846099847d15ee2efc12f8e5e8737059c5fc8303105e218c10f8b890b92200c0998b3915ee097c410828b17610ade0b38bf90606087c5c485c907aa0eac37f872b0e9a1ef41cd861107e2218c41782b7055e3ed43fb82f10a86217215bcac51582087c5c480050ca20adc3298261018200cc4108bb105122bdc09a805708b203b449080888c23059c1f9882f078e3ed43fb439b8f7a1d341cd83f110c620bc14a82a9107a194417e8261104117262c4858304422e8c3c68b9c8abb0efc1e087f487d3147465b432f8c22074a165c5a31cbd059e00287de803f1ae46fe400590ce001400f412b86323ea200fc167111d001600f8ae1000e0b2c100812b07a6311c781800507d2198417485c8859704ac00f83d315c20b2c6238f03000a0fa4330862303c615ec00880230b1a155423f8d6d0a7a34d421184b08597007c57083e7103104ae00f812b0aba3772095c2cb003e2b841ea8005025620144168833093a20c429f87ed0e16318c0be87e482570014165801f15c20f5408d8ea50e9a31242ae8bdb02560ba4175849d110e0cbc40a455d82ce1ae2197c9c510ad0b2e00f8ae102ce046c1f386b902573774188401f865e085409582cb003e15743fe87f1093a1fe43f342238446087c59747f982560efc3fa8167003e2b7a3f3c7f91d85157609582cb0aba225c40c455d82560b2c111821f018203243fd81ef87820f6c2a38ec507e2047c76d412b8596007c111821f0fee20244318547093a38dc41783d102560304597412b8596151c00f8863093a1fdc71b882f07a215042ae87970d961e6437487950e021e4c6248225043e07cc0f7812b072e0f140a18207109a0d540d98b2d0cee1f9c42e83890a0a37dc41047fb90162012197c11b003e0cbc7488310865f059c00f86b88597059c3fd886107e61d3c38081ab109e379443e401f85960bec08d8011003e03ac71942cb82ce046c11080110446089400f82cb03ca38cc075832f10b20f443128c73077619841f28871108a06ac42a8825071a3b9a438c57b0b1a11fc6b684ed01761a12165c11b059638cc42cc011003e0c1407542cb82363e2c008801f059603ac19783d10cc21722165c11b0616088c10f83d10c4a0b2a429c3c11ac51fb62a38c97077a214a348c3bd11091726311847f1e06059c2bd858d092213b431080bb0355070e1e98c66837b1504383416782ce0f4c598886702ce2b840e185c907ce0f8c1ea83f30e9a1d4462486fb0fda16342c1869110b220640be89c50406222407681bd10e2145c2118fd28de7145c64e45c982ce2d2c42441c382ce2b8408d8b4f03860f9c67583108387059c5a781c315c20fa467580048387059c57083e302ce318c429888110ce059c631858d07a62d3c35a860b1c32001c060862115c20f5433e83bd0b1a160c34881430442087c5d98bc117f62e2c5cf83ef0392070c2d185c90e9e))) (q (ReplayFast.packedGroup 6 0x208c7e387a90d921e8c580822d0cd62fec1948f92845701dc5f5826516d200dc038807916ae2f3c1d48bd88167010c23581cf188502360148ba104e2022c5b4808d17f633e457d83070456362c6ae8b7716ae2d04697408d80522e84138808b00ee2fac5b48b010e220db404680b315f6010c11d40b3886609c42238bcf1aca34e43e98d0516ed02365b48b010e321b6410d802917420dbc57d8d8b011a2ddc0d88d5e805301dc5f58b69043a02cc5c6826106d60dbc57d80570052012459d841f0b8e2fea20fc02900922cec10e80b3171a01dc5f5826106d60dbc57d8057099208ae36a86c904562fc41a9c6a917f900a610e80b3171a01dc5f5826106d60dbc57d805716d200dc0458ac9159a107c59d869917f616cc69a845d179e2f642e183a906a600a234cc05700ee2fac1308b690b8f2c0438c86d9099300a45ec441f843a02cc5c6807717d609841b5836f15f6015c2cc8b69083e2fec58087110e321b2438e86d90f52091469885f1059a046c3238fa3084305545f8441f80ee2fac1308b69006e022c2d98d3508ba2f645e7806507522d5a1b7cb69006e022c021846b19f20a246bd81cf190e02b4637882317f62d5c5bb805116762c0405a8cac86d7022c03b8beb060e2bec021828904750c1e03b846d17d502ce20f80b2847710cc0e780ad00da2f6421f8bce816716dc045807717d602cc1318cb315f502ce02785b704fa08e4565823b191a382c5f889cf1676369c5fd808b00ee2fac5b480b315f611ac685830713be2f62059c5950166023436c87ab0be205563278bd8816706c40d9839306d62dda045c07717d62f8c5da815500ee2fac0458bcf176a08bc5f180b315f62da40158ac9159a1664132836f1742015c34c87470daa1b4c0b986c90e3a074c116824706520d641c7436f80ee2fac0598afb04ca16640458bcf176a08bc5b48be308b600ac6b2807904e22ddc67e8ca100aa2fdc1728bd90dce3652117c5c10b762e845fb8079036b09c467e408b976a01dc5f58b6917c602cc57d808b02ab2e340278da70d75022e02c85bf083206e422d802b15922b342cc826501161b5436986c9194e08b421084a106523f0c3a38ba104e20dbc1c640b397c601dc5f58b6900861c2c5c685990e8a1b145e785bf176a0a243c887690eda1dc437786c906ae1c943de80b316ee07146af839317420d641308cc0816700dc10d813700c606d42648d4d0b8e0d640598393071a0284194822f02aa0a9406381eb01d62cea3decbe300ee2fac34e8fc517f51e4603b8beb0b7e010c2508b77125e04c43bbcbd907322d5a362cbe300ee1b145f5474580ee2fac22a8bd88e1701dc5f58be3176a02c435d46c59afe1aee34e8bfa88db11645ec41698d762cea03bc16900ee08342368d9f1a2d13ae63d8bf688db16a467f43a9888238c203bc16900ee2bec047cb7f0b5211b46c9407797c605a45b4802b037201dc1068b5700fa2f64373845700f62f3c695866917f901ee02980870da6329c6688c7b174234345fb407796d22f8c0dc802b02d22d5c029807d00f62ddc03b8075179e2e8422286e7011d01ee5b48be3037200ac0b4807d02e6074c106807d17c60ea45c68469174201ec12f845f0fbe23fa234cb5700a601f403c8bcf1f861b9c2228d40875301f45f18b5718062cec08e870b09d63f0c09a88a082d32da40b4806f00ce01cc0388b7715f62f3c5d081b300560ea45c6846917c61f0c2228745196a3332234c28108d209be6d18bfc82d305a45c6826f1f7a2f8a137cacb02d22e343858bcf04de2e845b486c515f600ac0dc84451a3a1d166018b3b00ae1cfe043812317b11c2e22f8d908d8b11b46c8416996d205a46448ba08d7711f45f8416985522bec12f86bb179e117c2458bf717b205a40978b3b0e162fc41068d708d7700dc5ec84178b960aa457d825f02d211046db43a985522bec12f802d0b52002c037807316ee2f3c7318db917c505a60328beb02d208361458bb4835b1aec5e7416980ca2fac1548afb04be00b402b83a9082e117c2348bcf17c6398c5bb86c516d2013409d81ad098a1dbc6668dc106b21dc40d88c850db608340148b3b0f223e540b441ad80ca2fac1548afb04be00b420b845f179e11a45f18e6316ee0ea43628b690276015c565873f0da600a40458b3b03621ef43c88cdd035a0f9463a473f80ca2fac1548afb082e117c5e783a90d751b160328beb05522bec12f8be300ae356220bc06517d60aa457d825f075216a445c8123082e2cea1d4c5a90882115c5e78cff17c50aa60338131051a1dda032c06516760124097847d17e2193c1548afb00ce0ea421987e48753019c097804904c217042cc85f10f4e1aec3f38bce8553019459d847d17e2193c13085c10b3203b45648acb159a015c01684591cde3ebc3d487a70f561b2438e86d90f1608b4123808b055a0aa418c83dd07521b143a2873f0e9e340462f83eb179e06dc0c08be308ba136452c406581da2b24566806515f6015c22c81230fdb39a4732406584c21664033813100861fb45e780650fd22fdc17687f10fea1e945da47f584c22f3c03285990fd22fdc052872717f91fc602187e48fdb010c09880670fcf11843f2c7d901551f7e22b8bd88c6711345ec40018c0619342dd85970c6600043d887688c67180c319875a8d5701ac0208cb888e3) (q (ReplayFast.packedGroup 6 0x15c0148bc300b22e343398b691b1a167c5fd83471e3501665fb8bd900662e8402b8029178619945da828b0b8a00bc65e8d0316762d5c163812f00b23a0c187407b976a00cc5d0802917862f8c03d8b8d05162f640458bf7011e33fc7df8bce811f00a45e185a30b4a2fc4739864b0c0602363af87390c19022e5f18bb500662e8403d8b8d17b20a2c0148bc30cbe17fc7398463035a1d6a03dcbb517c616ac1428cff179e2ed43398b69050a16ac0198ba100ae00a45e18c0316762f64091898d17ee33441b887690c9631fc5f88bfd02ea01de3548bfa80d333445e7405f97422fdc43a8d4a80b300a47568bc2806709d402c8bd900be00cc5da405f99121b9a019c05915f6323c5bb805500522f0c226805f00662da401c80870daa31fc0ba8bfb04f201a459d82431ce62e32034c029178635f47a28b8d17e2189472a405f80b22bec0198b6903662ed46478b7680b300a45e1803316d200e4565828700d62e3472d82cd00b22cec6448b57016a2f6408f8c7d17ee017c06782af17e217ec219846710d62f3a02fc5a30dbe1b743da875f0c1e35f45f884330bf501666448b57007a2f6402c805f179e119c3ea405f96ee016c0148bc315960a1c5c685a30ba634a41ac806b00662da420c843500d22f8c2378c1100be02b2034cfc301b9017e0198b690ba6075402f846f19ea2fea02cc03d00522f0c5658287171a168c2e98d2900d600cc5b48dbb179e10d446f81c717c601645ad405f80522f0c21a817500b31d6c6538d1500a331f45fb40338ba608845658051098a00cc57d827b00d634a401f8da117c6396c1f18fc3027607041dc8373004a139c14f83bb017e07dc64d403380ee00a45e18bd9089a01f42e98acb176a32245ab86e7006609541b483650f362fc402f8bf717fa35ac6a2872680a300a45e18bb50ce62e345ec80591cb63284028806b179e2bec21d841d0ed2019663f8e7280b300a45e18bb50ce62e3401d8c8f16ee016457d827b04ee07245f1843308ce2f3c031841d0ed231fc658892d17f501665da8673171a01645ec8033824200a45e1844d05ce2fdc019805f9d5a192c407405999122d5a019c79b17e100a60148beb00b22bec154808e805301945e7805915f600a4019843300f62e34045808d0ed61b940538b5700be02cc03481c10772237c08d8b3b016a03e41008dbf190a13141ac8169174209843b7416980ca2f3c2df80330866029c5ab805915f6022c01480b30772046c03481c111be2cec05a8d33059a3afc5da40b380b22bec03280a7016628745d040b380ca016457d803308d62f8c7e1808b00f62e342198bcf005209843b7869d176a0d645fd81c906920e42053c05915f6022c014804d00ce04c405381c917690236045805915f600cc5ec846b17c610cc0328bcf0b7e00a4250839916ee2d5c09883b8811701643ec8afa80f700cc02c8afb005201ec5fd8a91069636c462380a502d501ee019805915f611ac08e406580b22bec5bf846100662faa02cc02900ca2fac02c8077971a01d63398bb480b300a40328beb0b52013402c8a73179d0166016802900ca2fac6898be300fa111402c825f17422ed46448c8f16ae2ddc37381b708d201ea02cc02900ca2fac6898be3088a016420c802d00ea2ddc7e181b71a7d01d603a8ba100ca2fac6478bb480eb2f64016802900ca2fac6898be31cc6172c5bb83a916ae01bc20b406580ca2e84019802908222f6403a8b8d01162ed203ac065174201d45e785bf04ca00b41d48b5700e201da032c03308222ed40148065011a2e32032cbd901661b4c38e8761059a1b643d586d50d92098c2e08033086601f4016878b1f8e019415286470c9e2fc423e8135062102ce019843300fa02cc5c68d3117b2019437340b3976a00a42db808d84fa361203ac07900e9022e1368d8480ef00a40268acb00ee09945da8cb9171901de03a8bcf0b7e0884019843300522b2c03b8bf70bb20b9c67e826b171a00b45ec83a916ae022c08d812316763f34109825b19ad022e0168e5680ef01d45e7805917b21fa42e1859302d101d6019843315962f6403a8bf70b7619345388b8d04ca00b47e387ab0db23f245ab82e5194209c45da4075836a2ed2019c075176a00cc03b8271174101de5da8033051201dc014804d1bce022c5f8407780660a24046403380662bec23680b31742088403b80291b1e2fec0268d351bce276c2b985750cfa2afc4e5411d8d3a2f8a059c03315f611b4014804d1bce2fc4019808b95f6015c2e0802d00ee00a46c78bfb0b2a2f64032864f0dce1eb2019c21b00ee00a402682771816351c0e48ba116ee0144033806d015e2d5c5e783f902662f6459d843f073202d401988ff0ed205dc6874077805209745da8077171a09941308afb04ee2e8203bc5b71b0900a60148bb480eb36445c6403797b219345fb402980ee2fac014802b8b7e08bc5e74029811601dc5f58b69159600a45d0827101662bec01b802b171a013c2db8ca314e232e44e78239179e01c403a8b3b0576111c5ab8b7718a604740d984ea806f022c0148ba104e202cc57d807717d61664132822b19fa2fdc11d803708ba2f3c5ec80590fd108ee03b8beb011609c4059808d88da2bea01bc029174209c404580b315f608ac67e8bf700ee2fac132808d167611f45f886030c9216645b480370436) (ReplayFast.packedGroup 6 0x22424586e6801b00040148bc300662fac2cb800d17e22f6432780370fe6164401c803b16762da45c682c104fe235c1a28bb4806f00cc5f585c10b7601445d0400d9d1a2e340068bf718fa2e8403a803317d600d41a98bfb0d3a2f8c2328068801b00a45e18e8d171a00ec000803317d6165c2dd8c150066029c5f5400180662fac0008bf1006e2fdc0068afb014e018a006c071174209740198beb159609945da800d1719018e0008bf100e22e8401a825d00662fac0148bc300d601e45c68bb508e211940e78bcf17b21eec59d8d7d1f1a1d6c5ab8ca705ca356c75f806316ed01e60008e8d17e101c6019807117d500de0198beb006e2e84038c26304c2021c57d403784ba00cc5f58acb176a003463e8b8d04ca2bea000c25d006a00a45e1803317d6165c0008ba104c6098457d8b8d176a11c402080b1039e11943d28bfb179e2f645ab864f07323e343b48b3b18fe0b04677840f068a2da2000c03500522f0c0198beb006e2e341328afb08e231f42328bf7179e00045ec4037976a09740148bc300662fac2cb8acb006e33f45fb86490c0632e40238b3b011a3d1201bc25d00522f0c5658015001601c403c8b57179e2ed4651803705820aec59d8c5301163d1201bcca3046a08e419c85730aea0b7412a82a31ae900362d882c31c1608dc006800b06820ce43e382dd0afa0a8c6ba8252806b00d457d8029178600cc5f5802f00be00da03bc6c900522f0c0198beb0b2e08b433e807680f700cc5f5802917860a941618b8d04ca334a01bc03515f600cc5f5802917861da43dc803704ba098c13285eb0bce2ed45d08b8d00f62b2c6508d07059a0b9c15f834117ee382431a860317e1015602b8055174235945bb407b95ba2f3a02cc03317d60b341738761174100ae019802b17d500de3d486d500522f0c0198beb0b2e00dc2f885bf0b762f3c03d8bf6806f1b540198beb0bca01645e7807b006d029e3268bd880f700a45e1803515f600bc0198beb09162d5c7e48bd880b31da40148bc3006a2b7457d4035806a2f3c02c8ba100662fac0148bc3176a31f43ea8bf71676029c5f18d7b00f5029e02c8ba100662fac5da827716d231f45fb8035179e16fc0148bc30eb21d6c65384a11a2a2ddc5ab81c50d8101ee5ab8bd90c9a3e3201ac05917421f4c26285df1e3201ac1108029178600cc5f5859704e61f546c08d3919422d5c1ac810f006a2f8c03d8b69176a354c5bb805b01b9023e1918e1280f700fc69b8025027a13a201ac27319420b342ef8d8116ae1f4c71184df16d22ddc09b805b176a1f5459d80b500522f0c01a83f715961aac6858b8d0236086c361405980662fac02c8b8d008201ec12e8bb501622fec0478bcf00da02b40e7811c811f00a45e18059171a00cc5f5807b1d1a2fc40478b3b1e8a1d6c653825d00822ed46058b770b8212845f18d7b0eed023e02c8b8d00662fac5da80b117f631bc08e407b80f62fc402c80879d1a2e3203dc059171a00cc5f585c100522f0c2cb807b0be21ea463f8f451676021c5e7827f02663002043c029178600cc5f585c10b2e1b8c03dc03302aa2faa02cc03317d617040148bc304c201ec3d48d99084200cc5f5826100b22f3c036808706a62fea043c029178600cc5f5869d16da2f8c5b48bb50512352203dc059179e01b40148bc300662fac63f8bd90a4a2cec01e81330fc901d60148bc3007600cc5f5876900bf31fc56c40598fb22f640148bc3007600cc5f582610b2e1af445c813302622cec5ab85251a120e62019c029178600cc5d0805915f6083403d8075171a017c5b48bb50392021c6a380af00da04cc5e78b3b19a234246be408780662e8403a8b8d00b22bec03d80291786119c3ae8bce80bf2ed40198ba100ea2e3403d805915f600a45e1805f17c610343ad8ca7010e119c0344087841a09ba02fc20d00b22bec014846f00bd01d603d820d00b22bec0148bc30b5601046078bcf010e2f8c237807516d22ed40e780b1015a17f45fd80670b9a05d45ab808b86862fda043c08700ea2da2043c05915f608346078bcf00f600cc5d08029178633443b48c7f0d2d01ee0148bc300f62f8c2248bd880f72ed4219805915f600a4147805f8bfe31bc332848280b300a45e18633176a00cc5d08029178601ec02c805f16d2021c5c685ab050a2632043c0570b46097c6c6405f80b201ec5da8033174219cc5c6828b010e017c1348bf0810f0a2c2d3898c80bf097c0148bc30b46015c0178bfb0966346438a87630eca06c40db82af05c62ddc59d822d027601146bc405980f62ed40198ba100ae00a45e1805917e2021c04586730af6169c5c68bfb04be12cc68c87150ec61d6c0db82af0e3a2ddc59d8fcd00bd022e5fb805917e2180c0148bc30b3600cc5d085c500f62ed402b802f043a0fdc5648acd010e19cc5c6825f01162fec2598d190e2a1d8c3ad8765036e1c743d082e3048a091c336822d05a63e7439e8c5e811700cc5d08bb5010e19cc5c68bf700b22fc430180291786166c2e2821d07ee349433587a10eb639cc5ec408780662e8403d8029178601645f8859b16d236d402b8d8d04be2e346018b3b005e06e43b286db0e7d016603d8bb500662e8402b8029178600bc02c825d04be2e3433986651e360b0c5b4834703722fec0ba87650db6021c08d831480b301ec5da80331742))))) (q (q (q (ReplayFast.packedGroup 6 0x772132c1e30aa23fd47a9853d01fe040c256802484a7154c0f18ff50a7a3d4c2568062825731ac095420d87a6094c71a820d03f1098606b80e50049097e2d385a50e2d06e644185050371096e282888284ab13ec282887a84a701346c78de70e2d083623e8716837306e4448820d0a7e220a106c86910020fdc1fe820d0a8e206c1298895038619dc44184b91d621e0a129cb21000a1f82123c3fd07f607842a3837e848b03b47fa419f895a067c0ae8c088203040407e802484870f9c02f820e847338640038e51047108ee44185450a7e083211cc0d7011908de0808e3e84570f9415a420d87fa0fec2ad820d0f260e7c1ce853484370f943bc420d87fa0fec64a83a3074a0dfa0eec1b9112107560a68236836f1df40db41b990d232740ea8895037207742b18623045612120eec1d519d222520eac21b0bd2191c11c81b907fa0fec1068c9d1106200429181df0782150c44581d51ba6206c2a481dd0e921d5472c41dd87ee0fe40ee41d583aa222a106c2391002327427888830a32083211cc1b90472086c2f4864703c60fdc623854d193a14f470d80071c32394409e80d7004a08ec29184b1039a15dc2bf8d350bee308211dc64711ca04541884239846a225211bc67d036d08d635b8c2e845f0534110422b88fe1abc0248c5884471a4c000422181061bf210fc67708290876021806d0151086e0dc8872811b0564046420d83ee1fba0eecab3156a348c55e41b98372206c65b84f10a3a077410687ee842719f4616420d90d2220c0fbc3f707fa150c0a58fcf1ea1077628b81b910362004445839b07ca075642d86930045073e3848b3e838b028409a41b9993a14743f7851709e2222c2a481b90f121c3c162886883730ff41fc817f09a106de25f852b098506d62af86eb1c9506b618e8ded06aa0e0c6d94177863a2c3a0bac3dd1c0d05c620c8c6082d3186c01b416780e61f420aac54f014e324209dc0df1c6504ce28289bc82631554031811d83c62f4c29e411183c6155429e83d31de6045c10b86b90d6638a4314861b0ce201ec01b849508560a62085cff7146903e62a6848c81c304b479f4003800619fa04ac0030129037600185d681ab000c2ea40d380062072067c00301a5004e0018012819b000c17440b780060a7205ac003157d02ce0018b048163000c77140a780063c02046c0031e79022e0018d88810f000c77d407b80063bc203cc0031d9d01de0018eaa80eb000c31e407180063a4a035c003063d01a6001811080c7000c671405f8006042a02ec0031d090166001863880af000c72740558006185a029c0031c99014600180d48077000c3c74039800605c201bc0030b1d00960018024806b08a419940238d12000200dc54f19d100661e58fb480232c4c00d8c3d08a62c72001c037104e000c01a8167006e16242c18221043e0bf45d18b8f17b6008c5ac8019007200445f940198046059c01a82fd0b12160c00c80a30c8a177201ccbdb023604d457e847d05962f12011c00302ce2f6c5678ad3043e2e3c1108ba3023603b4098812f15fa2cf402b8bb705162fb422c87ec80233cb432582d5108d001606f8555020e3142001c167007600dc01a811b0b12160c1108019043e00e409780110f1a12442ee8433000a008c0018ae715d22b8c2e2805d05aa091438f872118fe1dcc75684a300a22bb2001c4330442087c0018b7b168a00b402980890daa1b5c63f87731d5a128c5c980518c96193423e845f17cd000e21980511686340c0018e7080a310cc0168d310596340c36b8b490ee611f422f84a316a6193c5a840238442087c5c18af1169a2e5c698805d0b8a0b54661401182ce00e4097803b006e00d408d857b0022014463a86ad08fe34d4011858d1fea12c4665853c80a315ec1108011043e0d9c5548aa7156e2a2402882cb1a6a2ac2028c4330442087c5548aa7156e2a2469886d50dae31fc3b98ead09462ac456d845f0c9e2aea01cc8670b06162401c878d076a00d426a86b88073059c02a82fd090a1aa4356848100a200ec01b8ae118ea15740f28a890072006454b81dd02ce046c2bd82210022087c1f88a95158e2aa45538a870e9a168405b8743065a08b438c86d91cc234c202ac16700a200ec01a8a9280a30384111403b82ce04cc0988037006a046c2c48583044200ec29c848109262aa454d8a950f3a017405a8abb0b82191416686f4807700ec0b3813302620154028848080ab16242c184910f1a1ab463a40518af613b201dc03b02cd00de01a825d006e160c2bd85f90442087c2144037806e059c028813104ba00d42c485830022006435c8c9d039e02b41ca8465079a0d9c248878d18e9014601a8221043e204427a403784ba00d4110821f101a2e3c5f68261174500d60b38301109200dc01a81670442087c5d18b8f019a09845fc865f17d900de0b38667006e00ee099848480730f641ed8806806f19a4421803582ce0c244134033987e05f4770402b8a8e3fb2014c51d1939003602d80b50d8500060148bc300662fac000844b17b100065da8033005200345e18afb005e2fac000805f0f5100060068afb006600d4014847500aa00ac5ec8bc3005e00045f58d990c8e19343278bf717e22ff401b86d50da631fc364871d1a4201ec02c8077061a09f45c64037806600d4014800d08ea2f0c57d802f0002) (q (ReplayFast.packedGroup 6 0x113e2898547004111161ec83db134910a61ec83db134510861ec88c8883f182c76c441d8a8e194220bcc79105510562898c9488231504328440f879a014c35840098de20022206c51319250dae6e6836a83ff030429d419f80ae32420b2c3bf1955036e2a9819f02ca036c068810100ae08420b2c553033e05940808c5082cb0f2c0b281fe847b00ec188404b816207e2023c23d0096011c0fc44098aa2373a06eccdb01b910062f5869e87fb097c2fb43a5813a307a0c7c18f07490fee30285cd0cb10fe628d83f8834309440d043f988ee11cc2d48cae857718ac15d43f78aee18021e7c62b1d110df666c8e1883431a341be408f8342023a131cc251612098c60e43b98f66383c6f18e2e876f242c2818908876b376460c816c874b146c1db429b94660aa4524415f88b6113c586403b9d220d1401d40b78a0a298a01dc03b0d3602ec05b88790c4a38cc639847f01ce036404a8c58816f1a6c05b803b12360a6c0af434585f61a6a05bc345016e00ec748829b8c4e02ec6398cf908fd02de14d803b18e61a043418551016e0e8e03a842b09190a6e2ab829b0d720ccc5f2415f957231cc34186810aa2077405d8075037a3cec0af439d87b63fc21ccc38516510e462ed85cf08ed0dde1eb89ac85370a6c1f943738a5e3f9a14dc345053615041b8c74f0e0209ac678436f9e760bb47fa429b9d6e00ec2ab829b18e63a4479d86830d021ae431d80b68537311c4be898509320a6a1b6c50513090dae51d8b3f12290cae2a0853f12e501be5318a331bca25e201dc3450aa2189c1b4836b08463cec7fa863f0c6e18ec1e88e3318e611fc66b8621007601bc195436b868a189c15dc2bb18e6316423f436983ba0d121b3c3d919f50d961b2836708722c2a1b3cbcb08a62bba1b2cbb9177a111c576435783ce3e021a9c043009a074a1a5c69b17b50d1e51b897d02a629ba1a2c55715bd02fe05f80d900490d0e44c88ad113e0524465434187b633ea19cc51b0bea02947a543338a0a23a2196c31d070102fe05f8024865712ac27741298252157a18fc5110a0e29ba14dc5030abd02fe14d80be861f066c28f40e985f603a2183c4ab09c90ba61de894883331e7c3ab8cfa831f06640c742b58a0a144c49542718a0e3252043c0870762384a137c505135d096e28288ac831f063c012421f8a36009404a8e1c82230c94603406b8aaa35540354033822237d401941cd964e3a8a019c033150506e67648f50806700cc53288eb043e07340dc89870192282a0e6c62b090a03040dcc1b90399087e4758a650066044410f8a0b130e03240e6821504b5087e2a681e518e63a6406087cd042e096c0e6c98714f60f042a18996806704444758033126200a470c8c9d14ea073424d8ba8806704445328c47026226fc50583ff0ea21b2c37d87530dd21d3c3be87350e5a1d3439883bf037215341e981e311d629ec28682b5147a285416d821f04e209bc06080330776346c1498f8f0c160ba2019c9bf07c6294401980ed05d63aba137ca150a9a07e4087815d016201a4137427194ea09fc0608270843f311c50589bf03c604442a6853d094a23ac514821f01e614a4673862d1d1e07e46fc84808263153411c8cb71c32394408e813102d90ba605a84250c8603e2173c0c11e2d0b8e0b9824b07010b561f3839a851f0a3c3d342bf802e10c2088c111150106f6338807882230afc5328111037a188c16a8484837b04441718a65057e06f447542e5924e31a20decef31452261c0de8a0a8223299417182e51416044415e81b91d4a1d543c08fe714f50b964758a6505c60b9415f42558c461c5c61783d303c612142aa847f0ce216cc03a862104aa35b2172c25b1452282c752874d0e9e31243be8fdb137e188c38b867703c6155411c847f0a7a1014252892714f614fc25c42e3857e29944758c47130e07bc0ee89be85bb0efc64a42d58182261c44b89be85a71cb41de83d9052a0cac7ce42bf857e2a0c47586b9093a2f6a165c50514050b1e3c08fe6831306241ab8008856b143415a867d029a376c0ea831b06320cdc3538f270b7a0b0e75684090d1507de28681f6827f04fc7be42c18cfa053470042bf914e23aa15dc0e71d310ad633e814d1f510aa618c8f0481c705640fd408d878a07ca028c51d0ac9005607183cf00a207ec00a808c81c70f3c071403387b600ca151c41108fd06e61ed89be801b06e4006429d83721002004c1b900110a660dc8570851f06e43d0428783721afa142c5e90d4909fe242827b9bce120213cc50d0e5509de23f853d080a0dda138c0831ec904c62a78a1500ee148c098826f884e123a12dc3d91451095627680ba80bf017c791416187b20582123c8f3000107be0f788968477141c510421f94523fb4532415583fa07ec02283e502aa02e469641f7829a3f820eec6250aaa07946398e3308fe19c42d980e700ea02dc69a84251ad903a617b80e88373091c0dc81dd0a820fdc1fe886907820954441823b03ee1fbc7d68eef0fc2212c38383d910720fc410f8c72848f206c0dc81dd0a8209bc12d839f048d09be0dc81dd0a820e94123c255048d096e12a81dd0a8e21a40dc81dd0a82325212ac25b03b908ee0ee825510d208ec44541f783ba06e428381f6814f0a7c053426d8aaa041c249426b818238ca134c3c1030a15247f841b98372) (ReplayFast.packedGroup 6 0x3fa40c58191091e033c24981c51b2d0dc61b88a13098e0dc446444c786e217042638c631222131c2898255164228b2263c55503ca169a1b8c3710b6e233a1b8c5b706e2311c2db84c706e30f641b884730a8a13ec208896886e325a42a083c10e0e0dc465587550f022a3c28289ec8b8b387c2088c95077e22922e1c4fb006516de2db8c47098d16de2ab85970b6e0c422cbc55503ca07742cb45c18aae16da2dfc6b9053d16de31581dd0a59169e2cb83108a1f143c2828a6e8b2f0f347818e331eee02ec0de84cd807a3392263c2550621119e2a084578a7e261222ac4fb192911263c0848286e315041e0870719560dc44f843bb852a119a1d8cff30e823b5a1d6cdef0b2e04d2157c23f188908960af822482830eb40a0415f855e057c22842af8892115422b8b10846f0a2c1ca422596062c62027c1af009d063618c85988203131c26681ba81fb063409f404f809e2832066c40508fd013e07e8a7d14ce013c3918f671c362622027c04f055e0f3453e80fd1eee19dc0668e1b1c922624540883b0296150c79740cd809e0abc1e68a6701fa29f47bb86810d063ccc7b38989019a0eea07ec0fd1419025e04b808a816b0f347bb86810d06188c02c81a1054202d207ec2af079a299c49a8c63131208dc07e872314a6091c5b888791c82390c21b874d076203b40808a2b0e62089414a89d505ad08de157804f14fa318c4c4854314ce3ccc135894681fb0c747228193046e0e1407e815b03a3074404f8a6c8777013c1808a2a819b0abc02789c102ca1d3462482c5150201d471680cc855f283451f82af1c3626242d38a52855f28fc1dd8e1b055e262453e8a2b0cfa16242d587871502279418b819b070e3a9a1ddc2af009e0eec722862315390eee70d83ba8b6315441ab80ce87773d541e18a671ed626221c0c3c707010abe2d882af072a28344f28935147e0eec4c445b1855e011c1ca89e5141a1efc51f42af8612013a09fc09f18b904161f3810503ca155410b82af027d0d3e2a1831d04b20d3c0a18677185516ae33e81531bca1cdc70645a7855229f2027c04f14cd16561328c28870305f47eb42a787ae0efc1f582a70e9d06762a88356809f283470d8f1d009e16540f285a7033a04141c0852d0c5216c42a985aa8b6306c41f3813e8b5722ec29e84ab00f50e0639189891d4a1d3c3808f51149a28e4153c1df054d06762d38595009e386c78e819d034714b4087c1070aaa043a0cec3810e9e1c044c481a30182041c0ce41a383da052451f419d8aaa1214087c49301ba123a001c1051d3e155410b84930346067424780cf1b2e043c24084130005169e7a78594854f052418c82a68777052411483bb16b916560278e1b1e662624752874f0e023d4453e452d879a3bda270c42f0da21652142c4ff05090abe29e84e1091d04fe2aa813e809f013c4e082af126a3eb4123c693048e294a1c0c7231d490abe7d38934841f13fc409413f83ca041c107853d027e361a027c04f055e0e0408488bb0c82190c35c840e8a3f04dc0a8800c870328fc70d89890b1e29f2157c04f07b624cc1578ea50e9a31241038173126a2a044e28a5307c60e1418e851f05fa3d0476a82511a850d6e07683318aa20d5c1b0404f86620f6c70d8f1d131215441ab836101da03fc0818025019e12040268381009e28fc1e68ea50e9a31241048935145614c414a835b14a60e1412c438187b63daa1b0c5511176123c06e842d07010cc670d8a8113120abc1e686b90d621acc33b860b14560f6c752874f0efa0c0c53e80c10a86129c27b8dea85a71c0417881ed0a5a0b4a157ce1b07b63a944c48f69147d06260a38188854f1cd438081f103da0cc419a852d055e0a9c1b043bb9b862df21c0c0cf0909099606f826511190bbe1dd82ef0701168631480b48b370a540b28e671f2116666368cfa808f0f4c7018046850732a41418bfe8b2f040c0124595878a27ea0fac1f50e1210ba2bdc7350af5058e3ab8ea482b7056c0b180248b23312477e458f9bca31c40ec458d8a361f3a2c4c4a709ee084a265c6a709961a82004c00902ad160e76d83fe8aff136c258457b8e9e05920cfc553033d059e0b384928ae33d3c47e455d87b20c6460d816488a330c461d8451163514d629a8dcc8ab30f9452a45398e9a1cc46734535829239e2172c5451fc90a7e2ab82e481630a7c0584525888a33ea068c3bf077a27ca066c00701a20332288c99d02ca2692277c545004113ae7b38a7a814f029c5c2406b87ca01aa274c6b918d101ae728806b1c31139e32d86611bf90df6728837c80471a4c0118a4889ab286c4da84c987c23faa261c4970abd12fe1ed8c98897303b4583445f878215042a383db08be325220ec3db0a821072259c3bf077a22fa251c553022e10ac24a449187860c640a689e8849f0d5c7cd41ad84960a42058c3e31991012e0f183d307c60c741dd829f1a36094412780b500a6012c058861d0359117e1e084911cb1069e63c845e811f144c4884071834e023c03843b78a260eda250c9370a0e29fa13cc67d04f109a61ef82688923150430a40dd89b60372118c3c90461120e2798fe283ab14340ea437787b60dda239c03b006511c62308da4843b118410e40e180ce0382236c3e30f6d11a627e8e1488cf0f1c772445f8a82156222dc3d10c4a1ad216ec53f05b9))) (q (ReplayFast.packedGroup 6 0x144c0ae8547053e0ca403a804b06d60f2c3ba814309c63f540b9817d089e14fc7bb8a4f14f60d2405a436b809605741ed845f0a8e0adc19fc45719290ade1df89548097057414f832900ea0adc3ba836b0a8e38142ad87950efa050c1e581e31eee0dbc5248a630cee1a0419f834907c6012c71380ef06f21a3453242b7865605742a3855b0f2a1c044ff89791076298a0aec41b0eea057450a83cb053e0ca403a8f7706de1a0402c82a100a6322c15b441b867a105e4da82ab1285103e4a188b7186e26721fdc50719d90f261ef8918877701a4215855100f612521dbcc4b07fd0ece1bb8ea4873f04247fa436f8ae615d42d0429f865201d42ab86b9053e0e7c5f2836f1e610e7e2ab86b9053e0ca403a836f0a4d0dfe340807a86eb24743ca43619f0e00921afc4c50d26335400041058006041219ec329042a01d216ec483125501d6004807505ba131449384ef0a7e24aa16ec91f00eb0d7c004824f00460f347bb867706ea01d462383610992117c22b407586ea0f6416e84c91d3a14fc03a42dd85ba13142ab85210c4613f419e8baa86eb26d41b8c4c906d714fc531436180620b943ca879f0efa1d5c1f9893d1e9226ba1afc009098a155c2df42dd8a8a1314493803105ba156c3ca879f0e021d5c1f98995135e20ec49e42dd91f223dc47d83d905b90d6e1f084671cb90b9e2a8848d1d1e10ac16cc055090903d62828cec80eb31243a681651411002607a800900660f3475e86231eee1a0c3408e33017611fc03a84710fc509ee6bb80df04f503de7fa850e81eb002403cc551079a3af43118e3308fe3ddc05d835700921a0403c8067017302e401240a18a0a2662018c5410a7e24fa004c24f047a006416c80a114ca0f842a382e70b6e150422f83c110a60fc43a6874f18921c04104856119e203d407b81370062141443b800885cf29942a383e10822261a050c2d9047a0b9c050430b8a8214fc4c142e78a8e12e419840a1849e0b6411e80190aae25e417384f10a5a246c52b8f3b084602841fd847685cf15041f0835b1cb90b6601189bf0046093c11e801905ce06bc4e183d905b221e42ab86b90a5a0d84305861b01da040c07f840f019e009421584811e6e104c316830b0a1214e40b2430b887a125c4dc42e7804626d216cc9b5128623f4155c1b913790a662a88e1084e73f9c530423d847a00ca0dbc547036e3f9a127c08f142506de2a083db0a8e1e4c3ca8c490e0215841048c410a3e33c2047c1b70046269450d808f18c6151c1ed841112bd06261e382f1018e07c401881888493155c78641b78a0a289a0c9c55b0f3e1d5c1f98a1a8323154412740d587a61652047ca130046064404780d51222111409d819308be257a0c9c9a11ece24e206ac08f120e144c4cf8547079a06bc7bb86771432064c7ae8c290c221e540a18405036d023e1e685570d7214b4358808f0c52186c34080530b722b4414f8be5098a10ac2938bd11e6e10cc26b841b01aa33145bc877100022e8c030872506be092211dc3bf03ff14fc6764193933e241c50c81930a8e105a0c9c90713ce286441d89568323064c0ff862508e606442ab803b0a422f7c63482a50c8e15b43d787130cd219845ee8be10c0616ec31a41ff879a3c0c33081ff076e3cec11d41ff861609741e68f030cd23ddc3418623017611fc13984ed19f22e645e48fc11139064e188855708e6064401d84e88323131411d40979ebe173a011c023012e286a0bac54102e9008e0118097146505d624e87c08187060434484d28047030c26380c3012e05d4188803b079211cc01183e5063a39141c281930ad63d040598df106e905d646d8299032211cc2a086190f260c144ec817503fe29220bac6890e761cc416c81750c5a03b47b141758e761cc416c82ab02e90a660c889ff1c7a1c043ca85410c3200cc1858299016e157a14cc4990672296a0ffc3e51c8a0e147ac41a393ea141471c419198c625e2061c0970186064400c89788323030c04b855712f2095478683108187068c04b819105ce00cc17389270a823a843ca870101860f1c71e81f11146052c47440c385ce249c75087950e020a64061893714fe07fc5074299918a228c47481ff83fe3a62061c91f0aaa079429e84a50aae3c3424e8ea10f2a1df438085450a82077c5048835029614ec59f84690976030c1cf867706fe36742b4859f0c6218bc23d867905310b9e2aa81e50076150429e84a505ce283c50488c5120a161c24e814b0abe1e54380877d0a7612ec0608de885cf0ad41738937114612742218e3c85cf0a541e3854106d623a441d814b0e0a1c0c397877f097612f420286771b3a0b9c240436b807607ac1dd8e3d0c161c043ca855f1c56127453c848508fe3db47fa419183d6165a069c4fd09e624aa04bc0970b8e284a04bc5c706e2034c04b85410765034e2e3837106d6175204bcfe90316064404b80d312d10ece1e083d9012e03044cb40979d2e0ecc7f48e9b1bde025a2eac00512d10dae2ea83c10a82171c48a8a3d05ca31e41b545d586e2174e2a98107091e0d5c2168361019e38ca2e7c6930002285c3448a288477173c27e823a8b9f242c279890c8b8f068c1b845b789f614144bf41a383460f342db44c38a06130a2e0c3bf1ee1068e2ab81a28b6f3ddc0f281070aaa06f22d3c1bd1eed131e7d681070aaa) (q (ReplayFast.packedGroup 6 0x214a09bc021147610741ed802109e6140c42983471fea28f2092c985027204940a083bd07b613cc28183f10e9a31242b08173026d0506010896309e6140c4b28ff512c104960508141024904e6050813901c505d6050894282af30cc037c55b0f2a1c04037414188ae0ef467641398142250c099c0b5137904960108963129e08ec49d40fb804225a2071c0211351032e779802281171a24142405f9cee032c0c5805f0115032e1f382431922056407185370281028611c80a0816f15047dd40b59bca1c043ca850506e6084a058c67d1dad028605080b10a82085405a8a6314121c1c51340b58142131c47440b1930a028626380a1016a14fc01080b10e0a1c04374872f0f2a120c51983c5042a02dc0198e9f1436236c4ff80ed052a03240ba8127024a0ac4534849900fa08a452d8f4d13b102de010829a816b0284263821500463794380874f02a60f0405a8cab039a27aa05ac42110a502c66f288cf1d4627ca050c9790aaa316c10a8023014214c4299895512e215744af40a1842a008c04d83bd07e20b1c3aa409b87b2257a047c68912e101e635c86b10d6616b4204404186321382010c0410096318c22b83290042002426280410096318c2db808f0a8a156c3cf875700f205944bc40798082012c631895480b3059473385c080830ca40108009098a008c02082df1d421e7c3ab808f00b205944da405986520084011899c80830ca4010800909f60ca40258059070a01042a0802100123a843ca87011e26050c0bb8677011e0bc4060879f0eae059419e8a6280b30ca4010800909f601041948021011e0f842a080091d420ae43cf81850eae059452440418652008400484c500b2023c2a283e1082227fa018c31d1d4d00860258c63042a00844ce8021006201040d1405989f60b2a020c021059a01040f78a09106a06da020c021016a00c60108955083a27fc010c0b70196010410a80b7006226d402c8215136a0b7c01083770d9e0c047d9402180960f8c04d83010041016610a83c7079a012c311836f1eee1a0402c82a100a601e415e855b01421e5418e83851be607a4058825904a21c0409c82f10e361f2a050c55b0f3e1d5c0504041816e0104065c2151285010610a80b70266032c10a80b7079a012c2ab86b901f626b418e838507c607a47f780b104b216d434081570082094456880ee8083012c18e83851be60f8c1bc8139197e00940208c4f04c6264a0abc04b079a0e140f48fef0d020c742da8259016237cc1f1821510f2026c0cd830f004a1c6c6de8d110342075c14f80ef09ba16044dc40fb80620d641eb89c3137a0ecc367875508221e0445b82bd09860e7c4dc40cb816e08544da40b7816e0db405b8985016e08ec4bc40b7819602dc07d814783de0c0447440fb84de02de06580b70a8e38e418088da8197051c06580fa826f261c2c6897c81f70c2c4c240cb828e0b34194804b03620dac0f7854107b6151c75288530e9a1d3c62487010ac20824178805b026e032c063815701f61b84376436b828e09be282854104dd096e1ed85470a0a10420a3c97914c6141453485410a8e156c3ca87011e26050c17880c1079a012c0a3825b14923fbc33b8a65067b37a40ae425b8a8e15042ad8793189238e41ef89c504b5051e02585410a8e156c3ca87011e26050c3cb86cb059a06c42628147067a0f54524809b061e3fbc4ec86870cee100219ec5470a82156c3ca87011cba0ae402d88650311051e2a085470ab61e543808f13028e0bc40658e3907be397415c886500190c2e29f850504df0efc676425b8f2631242a38207041215043ca87011e26051c17880cb059a217c00640bb8aa2123c2118a5a81430ddc1f8409b849626ea010c04b00420284631809b11ba13ec13788ea8137008470f804b01420f3412d82cd0136151c2ad879f0eae02ec18583ff11550c2e2a3855b0f3e1d5c166830b16e2236a185c8d111a61f740db40bb9182229446187db036d026e05d80218096318c02580210b8621e4050830b0136295a185c04b0142008418585c310f207bc04d897a834714144a840218096318c1858547067a38e40d1802112f10cf618589550a8e07bc2f0430b842a00c44ce89b51f76250a0d1c04b01420f3412d8215034600ca12dc31d070a096a137c8790137026c0348ff484b707a453640bb842a22da050c04b0176096c0508a57084601e41fc8f3a8143096c46d804b18c6096c050854710dd096e0508547009602ec63183db004213c41378fb1077e0fbc1ce874f02e61c040e981431882096a137c0a103de012c05d8c6306da00861ed85470b8a151c590802100f20c2a050c04b18c6085401880a106d609bc1f98c3284df08540258c6300620cf2050c9dd04de02847dd8fb2867b1d3c380840e817702ec10a803309f6012c6318033070a068e2a2836b067a0cac2ad87931892271452181a311a10cf62a283db067a0fcc2088755089225b21b5c0310ab61e7c3ab83f3132a3034459434987e61d543c0848313790cf678f89c483d30c746f980b102b502ee18a80bb176d02c60f480b0853f146c04d81d68347068c4b5415d8a7e120c2538d68816b14144fc404b80960ca403a82fb053d012e15a804b053e0cf42ab83cd1eee057415e8521123e02d43ba8349175502d605a83db082223d20aec079053d02d619e88fc8097) (ReplayFast.packedGroup 6 0x3ddc4da8fb70cee311c70c8007088a1444068840d133a050c060874d0ea216642bd83370dfa088437c83031c1a1cc4365831b0b3a04843538ce70b7a3f1c301828e832f00ac4de803508e6120c3cf875700560fcc4da4193805622da066cf35117501e60cb8387049900ee2a88fa105cd00ae01580cd007600d42338547056a21b40c9403b88ce038c239803b1d8e21b4127895f00f2286a066c02b115e033446d845f114500ae0d3800904b6188c38b8677188e00d470c81431f3637640f1802b048a06f4019402b944e298c0158a3a834f00240f186230e2e096c33b8c47006a3e6c6ec8e190286069c47581bd8aa206f2124c035114623a446d853f096610520d3c24511d1033601a847311d2120c3cf875707e6236a004c2491386033423980350012098c12489a5137a26a44ce88fd093a141c2af87970d961bec3cc86cd0f2a1df439a814d078619f416081d509221954793833709520b0c35140cd8492069c4de80210c5631cc33b80cd02b9069e13182490a8a12744de89a9090613cc2538795034e1df44a18219058223f2131c8b70493098c124802084c709b41318a2d144e14fc135426d84c609b4137853f14fd09be4368a7f094200d4279847284db098c7ed8c490f2612742af8dd108e600d415a42639192233c13188eb08e6154401a88a311d2151c283882b02561e54457877d03c614f425282c084c70f8413188a31fd614fc4744263806a311c131426b849e151c07186911435098e457825111d1096e623802084a313cc09542458a7e120c25384f31fb1090e2838b2084770c9419184b08463005401a4219988e00d20b6cb5d16c23e141c74129827a05b2078c473006901fe03f80f10251069e0d38de48427151449842098aaa07ce79a81bc811f023c4c341e99e4a3ce20f0cc371bca2822015c3bd005506b66778dc303f1068671981030b61066625384fb0425026e0d08023077a1b1c27e854501360cfa0b2c329019613140a38198819705940d68157146605940d680cb02ae26a476e81af01a1032e0d680ca83af13f42a2855b0f3e1d5c29284d4839b1b1c0e641ad860206b20e6c9790b92250a0dbc545105614fc33e8d671f3d06b670d81650d8e05942a28979077a026c22b841482cb0c040a3891f028e24440a381af120a05943aa878105b9068e330826c8343051c7a7835e8333155c7a786b9071e3354613401d803a066203cc3c50a8201e20cdc0b5144d06661c4815b0461063e256818e83170e140f4415d89e60572082c4c70209030e28080c2830f150c7a4415f89e2057a0c2c643094501c61f2807082ef3cc449140e387b6038a081c103053105d61278a1082af06c40254075865201d2004c3290011051e0d7803482570f140954141947608a44f14139845217b45c3412b8a7e054c092c54706ea156a07dc0b5128503de33e83b0816f04ac4a440798a8a115201ac021016e03ec01a807901ee0f4c7bb862303c610241518e3a81ef00cc27d83d31eee19dc3118a63019a057203cc5570d7201e40508035186603ec05b80211bfa38a407b82730c52078c24e855f024a131452e40f7806a29a403c80f7014200d461980b70aae1ae46fe860b0042011c07d849d0f321b3432b85e30f2631240c38a1b1bbe17a44ec8a5b014a04dc52483df138a08241228032826f0e1c0d640f7814200d44da4079806a03ec46d4035806a01e405080fb133a0f6c2a380b703c60f4c09b81390e9a312410480ed0b4e154407b80328273151c1a08140826f078c2ab86b91bfa38a4314802101ee0496204803281ef120c5044079806a02843cf8757133a00d41ed802119f627ca01ac021016e03ec03c8125006a151c1ed83ff0e9a312410480ed0eaa1e041df8fed01ee2a3c7ae8a7f0432289a01ac03307fe1d543c0874d1892151c1ed82090e9e1cd439683bf1fda120c7638a3b144e37441e98a8f023e29fc7bb82ff0cee00d44f1412580f203ec010812511d2151c1998f5c824b1e7c3ab83db19f6233a03cc0fb016e028401088b700f212741e981e31386188c7bb847f0b6610241a4803280f30f4c0f180790c463ddc23f85b30812049203cc3d303c6155c03c81259aae00ca07dc0b701773ed41d78e1702b239dc06f8def075a025413d40b7817602dc0108a33016a298a071c3e1143502ee4bc80b781c603ec05b8547017603b41ed820918921d340f78125004233ec45f40e3816e151c05d80ed07b6160a05bc0a1133a028409280fb01c602dc09b4125817604e42a380ed07b60824624874d0212049467d8c490f26151c0a0c0211fce27b2092c3db02ca33ec12740fb817603b401081750a8e0f6c1048c490e9a0ffc67d894e817704944ff80a1024a30cc0a080fb028e38e471b84990176170a0a3c0fb024a236a0a0c979024b04940a081ef014202dc4ce41418282049407d8021119e0f6c429815311d1050609280fb014200844588137816a22d207dc0fb14c6141407d832b004202840ab40fb827204dc07d814102ee00844f9414181f6050405a83c103c2051c51381650e9e09ac169414181f6008412d8a3a81f726142a38fe701f60f6c0cc41378272049409b814102ef02d450441418272049420e813702820f042a083db0a8e046c1ff874d0e9e214c6248701029e05142b0820903e621fc00682cd06623b1a0a0c3db02a6)))) (q (q (ReplayFast.packedGroup 6 0x8d40018a67000b153429e857f1d1d000e0018021000a155c17d8f0c800700340028105000626a4001800d028e00240118003000a003417c89f3078e051c48a8541024a052c51d40238006008c4b4400d8046000c00288cf12d228cc0f782151351002628989148007002415a80028013000c27d8008800700340018025000a012c2a0806f15861c043a780750a6a0ba40b98217136901d608289ac80df00940068147000a23f40b284371261012e011806f0009003600180250a8e051c08d8005059a012c2a083c5024a156c0a4814f028a1e543f583c90e02397415c800d0119012e00282f90a8e051c01188f512e225540be83c3073a25e201ac52116c1000e01a8025000a0f142a08147009601d456181490e0204943ca855b000615e4099400380060af203ac147125624c4095857911f900d60118025006a25e2037c105128500d6011898508ce001417c8955078603d40018942804b008c233806f077a00d4012807f1d9201d203fc023000a085403f4025877a008c2338545004a0f5c64a403580de0ef40118467006a11cc0198e4900fe01d438087950ab6151c19d8fbb133901fe6768942806b008c2ab803502d6012c4c288f5029a05b40e6404b8d8e012a01ac0351d220d14002406f80de11cc011897911b627fc71c8005042a30ca03ac4730012008c2338ac303c2228a037c02308ce1514037404b833224aa012c02312e20664527402380960094011815700ea311c4d48a3b01a214fc1fd4075804a008c0ab8a32804b001403a802507a6008c03a8f770cee001404d807f060200ca03fc00500fe3bcc4de40759c3602840118075013603140028157012d03164de89c3048622da04bcfa5012d028603a8023036200cc49381b714fe2c84474409b814204ec04d40a180ea008c002809b0b920094019409b80ea155c35c80230a8e0ef472c87550f0220ac1ed85c902ae06c453f8a7b056a3a4454780d5049100960f1863f0049025e2a983e707a6078c1298217030a0d5c29e820d034a017419382610956121c2d680ee80eb025c03a811b000a0f4c3118f770cee026c24c8a5b0c7e11fc79d840514c60574019409b8046025c0d8891b000a0bec4ff855f0f2a1cd404d8a490922298a04dc0230362025c48d83d31eee19dc2af87970d961a8c343800505f627fc03a800507c6157c3cb86fb0f2a1cd41e18023000e38640608143036a0cd40dd89d9062e0b8a04bc07514d212741a540759c36236a011c219004623f4025c2150009008e10c804b0046046c00280e9120a247c1ff87550f0201d40c8803280eb086416e40239c36008a012c5511176045403a40238432228a004c035028e11ca002c023019600140128009145206840154023812e032c0114097812e0094004809b023611cc050891081370094062809a812f025c065c00904aa0012011c0250012008c36381b712b1025e0128009098a025c0128009004623c40cc890a818b051c488409b804a03c444d4005801200940118a2d000a066c4af4005800a08c44648911143612245904075891a0d5c215853d04c212ac16c402b8aaa07940ee8f351dfe169a012c02b004a06c40048023065201d40b580b516d6026c32386610cd2199c5b38b6316ca164c2dd86031df2183204dc11b004a0024011809b047902d60a681491309026e36384fd12f22c844c5407580ea0954004407f829a091203ac02b004a046c004802303ca1554623853d094a01d40198253063e01fc5348a7f14f20f641de822e80ff009418f8009004612742af87970f3e1bec3ab836714c6296c0a684b680eb13f403a853f14c62c8453f407589fa0b943ca87990f2e1e7c396877d0d9a1bec3ab836714c629a44ff814d048a12ec24e8295078619dc33d807f0e2e182c06282b30ca618bc31881bb02f20a72015c0250012008c0f2802b00ea119c04d80b51586052438187010efe1d3c1b38a6314ca141c2a981a1021e09da05ac0090ba6261a04dc8af02c2236a03ac009000a00ac004802311b623a447583d919f6094c3aa825511c61e0426188ee8057009400480230a8a1b1c0158e1b013625e2015c8db11d20f6429f80d2804b009401588f50012008c05a892a805700d41b48008804b0024011800504720094451892b07b20ef412a853f195624dc3aa849d0d221e042af821304a63cc2012c231123d002601289bd001200940a38075135214fc07d80250012051c03a89a911fa03540eb89be804b002401281471222093c0d789eb078600ac4af854102921224092402b828e244412780d514361724514402581be00ac00480250012032c2a3814700ea068451e8ea9126100960a380750326065c0a381030aa20cc41ab80ed01fe033c012835b0902104c7984197947a29ec493812a832715040a384c9122a094449540df805600240a3807512d223d41f0854708ce26144bc80d3877a09c2015c009028e01d401580df0326065c0d380d31479069e00480df0a8e14943aa87811056034c53d419781be051c06989308327037c53280d384ca07e2015c1470326034c51d802b1229034e06985c9077a07fc495419386e2247a015c53f09910026004802b13490026004802b116e250c0c98541133a1c1c4da419388e61514004802b128615044da84fb088a1942004c02b032e23f403a89a9102e064c004864707a6) (q (ReplayFast.packedGroup 6 0xf641e080631f5a05041f7874f0e0201f408f8de5012d01f6710806e80c7018c0ca8e430166074a031ce4300fa21e47d68eef021a018c04a80990652026c0858163028e05441f985ef0ea61ca4133823f04820e640ab4141832a0d4c0b7408d822a03a40a082a9011905be721810d00c6063c724816f074d07360ee820882d318a40b441cb877a0ba45558b9117621d341688dc883930e0c7e841c58bd62c5c1f941c196e606cc5b141b799e603420dac4d91f7106ae64e80d0834f36443a541a581c6082a0cdcde718b21ad202cc11b033629fc02c83c1034a3b7449b4059834a162452084f7094e15bc0d383cd078229541c2834f00b20f3c5074059844e01647a3859a834f06942c48a410ade15241e683c114aa28b41c2831d05f2062c0e88173073906964e184c700ea270c53f811b126e066c0c981730302156459241a1948205344c1419b91de386c4c54199924a065e0dc8a6e83270f047eb414f87b639ac75d4031870600c2078c18b04b10206063815101e2053c040809b02ea05245ae8aeb06ba304a06ec54d18c2037424941919e4a365c6304185953e06cc5514183813604aa0bec589011905e604d802082df0fdc69a416d8f9a36720b2c3cd170a0f942a781e5063a16142be86070d1e367429e87cd09620dec19680170706095a001c0031301042e001810a82c7000c45e416180063cca0afc0030e4505760018eca82b3000c4814157800623520a8c003118d053e001890e828f000c46c4145800625ba0a0c003148904fe0018a528277000c49441398006288a09bc003128104ce00189aa8257000c4d34125800626c2091c00313dd047e00188cc823b000c4894115800628c2088c003122d0416001893481ff000c4fb40fd8006266a07dc003140903d6001890081e3000c4e340ef8006263a074c00312e9037e0018966818f000c4ad408b8006270203ac0031509016e1e38836809b013413f404f8a9205fc27c870c8097047447283ab18ee018a023c3c11db901065758b7d005a09745c885cb00822e940238b4707522ea2023cb7d15d62ea400180ed0b9600b45578aab088233443b3889d1a1e1da43b5812307ba1b243b98b2b08fa2ebc2ce8ca5045a0a5415683190e66192c24f40418b9610ec7a18eac804f000c0278027008e374c6e3801b07d2010451e4047804e022c51e402781a2131c023807500b6012c01389bd085e13843c183a102c5009e32383bf054a0f6c2a4826903b21624583839d0e9e03b40b98701149e009c28e8a6f0bd2083c34380c713c63ca42ff8138818f0e1c7cb8bac804f0a9409f80c702823ca401340c7865e04d2025c94307b63a943a687510e761b2c7f98971130a13dc33e86a71bee012c2f1894d12fa027c1c3851d03b611e407e816e80b701d402389691352191c1df82a507b615241348ea50e9a1d3c3a98c490e021ca475c820701da016c0c188511476150c78982f102a203040638287038a04d438f8a3700fa027c2f489cd061a099c166865d041d01d606f8df500e9037e6fa8a4081af000c4c440d18006013a023c1af008d022e53d89870b1e26fa03aca8314fe16244c54041877a03440208a7b130e29440a98074808301044b880d3130901060458367142e0104513408b8e9e1d443be86cb085e293c0458a6e81a32a0c52a8a7f0082262a023c9f3008e282a05bc0031bea013a023ca090b12255201cc54b0ac900de00280331bae00460088037007238a47238c2f07f900e600880390e2e198c35c4039802200dc723866907f900de008825f07a60014019851b006e38a47238da9007100de00280330a36004412f86b90cc617cc1fa8717006e12ac33784e480233864002803301a238a46fe85ad0022072c0e080468023034405b8c2f0006083414b801081a302dc35c83d30cce38ec0e1403980720c1c34240b7800a00cc28d8e19016e001c70c81591ca2001401980d7043d02de0e48f4a802300444704093800629da02fc22502be017c228844d1869017e22c8daa808f1a14255866f1add00a60028dd7006500561de80b6800b318c002805f005226a400a8c47046a001c0238029147615bc0498a2e805300546fa80df01a2005400282d5005226b406989bc80530d8c2a483bd14aa0e7472c8a4f0ea219f401486cb149617a426540df81a2005400282d5136a292407b8a6281a702c46f082e881a3001c623804701270c5400284c516660e1c13080931be639f40888136802b005405040cb8006091a062c00314f90056002805f0006001426281e30042005453389c1114e28341de8f3307a6011c2a483631d4a294c3a6874f18921cb475c80ed0c7e0bfc4f282291706009c08f812105622bfc14982f4802b000c010800505f6229a002c00518c6284c0658015018a006c1884015802a032e00280cb01a2001463189a90a9203cc58340d198c628ca065cc63000a233a062c00518c602860018a3e8137000c0d540978006239a046c00314bd01fe0018a3880eb19f405b400584720012037c003114d012e27f8f10804b000c77a40098006299a002c0050012008e0018a2a80130024002cdf50009008600188ec801b15247f64005801a001400188a7118d003600480059c3205641e981fd03c613140024009800600244e08003077a15247f688ec8013000c26281e307a6299c0fe8e1902b2) (ReplayFast.packedGroup 6 0x15340068911077e0f6c08d8ea50e9a1d3c3a98c490f0a1c0437486cd00ae00cc0a785491d66271407681731232124c247841901ba23d40f183d3162a24ac25284f7099e1a1c11d80de80af04142a680570c86190402e88f501bb3a8c495405d83c601740298671081205a474340578a9a124c79d80ed025604e47a38126801b247c1df83db040204141668057114603cc2a68ea51fda00343a6852900661cc43838ce711ea18b47478f3b041a120202bc1051bea247c0828e1b11ea0b341ed8ea50e9e1c0402b80ed01ba051e24280c101cb33c4030c5431255015e48f83db1c3623d41df8ea50e9e1c043a6873118920a543f5814f00ae080c16b806101ca24aa0a2ccf3020903a60be80e8800b0014019401197aa00445dd41419ede11fc22e8c60827f29ac05ac47f15aa1202001c647000501ae05a806b1b8904e609581388277042475784850c5a3c22078c0f1131604ec49b40f1879a0c741c2818b01e23e0c5358480827706e453f413981fa195a07fc0ff175904de2a4817f18921e1410284d101da05c2013c519004d02262198088826710cc205401188a60042098c515002104ae24d8010824b113400841238896004208fc447002104762208010822b10fc008411188760042087c4390021043621a80108217116400840ff8bde004207ec5e9002103d60b2803681e30e1407840ef842a043a040c235010101562a8805481cf04b4266401d802e0072072c5430311037e1f182ee807f07e401f87c4819b037423f40cb861a06bc18940b58a160042041c0830021026e26c843080bf017c23c8010812f02d44b440938b5e32ca042c54d1bf501ae0428010807711d41b280108053191c03580028023296c01d80930022375c49283f30e9e1c0406a81af12fa280441d8a6e8023032c4718097143e00ec0498029002225f44dc83c103b23fb43a785290e021cb4678809b1e15032e49283f30e9e1cb404d847f041a065c4be409b8c16238c04b8a1f0c5628041df8dff01820324240820d12f9025e53780cb11c6024c01d854b01360f6c04b8ea50e9e1c041ab8ea312fa078c106853d08fe1204255862901ca0eec0b440cb812600ec04d83db012e375c4928ea50e9e1c04537883b1c3625f204dc09313720b544be803b07ce39040cc40979402025c623897c812f024c01d854b033214642b240819baa188c76686b712a615340f9407f9ede12140c88eae809732dc2a681e30736012c098403b8076249403f897d032e296a01dc08111c629d4049807f12fa00ec6e989b90a92296c1e08c4d03b203b43a787011d5e31846cb806d14de2c8c2a18d728103296c0498a7500fe25f401d8dd31372009c18e8385079a29bc2a181af07b60f0450083ff0e9a1d3c62487011d6607c40b9814303a101fe01d8a5b012629d41e98155137201d44928e1b000901d67bd883e80af0f6c2c88c548077088c53a8689149500de0688178802b035c09f80210136028415480c48007000c00a8104805700ac08a83c101bd00ae1de83c501d1009608d8036802b025408d806300ae01d404a802b0136046c00a8e91071a032c55682fb0cc200ea00ac075012a046c065802502360052015c11b00fe00dc015407f83ca188c08d8c63039a367202bc075012a38cc311847f0092046c04d8037002a032c19c8c5908b6009633080cc802b188c74889531e6a3b340de80ca8007025407380030012009403a813f07a63ddc33b8015029a0312012c09b01e9000e00180d101ce01d404d802500ae00ac09540578012015c0a280ff019212d202bc07501a2015c015813680af00241eb82a71ece03ea012c009013601fc0d8809b01a20c1417d838b1dd22abc040823f1d22198406581cb00ae04ca001c0e700ea000c04b80250216060a012c625012e1c5c07683290cee38640128143024a005409940978362026c1c780d1060a0bec04080cb00ae04cc04b80ee8007039c0d880fd01360e3c0b58b5d0006043207ac0f50255043608a807f81be01fc0af8f6681fb01d40e1867701fa042e076809b004b03440d8838f021600cc01286930a421404611410b8aa60df410840fd81fa0494099815d077e386404d8143031a04aa07ac0570195039e068813f0012008404d80a1077a0f7c25f83ef004214a4297874f01361df405080db83ee0312063c057006502ce0ef83bd01920b4a046ca4102920682020c041174d021e07c805680e300241ec802280af015c1298057012a01bc311820d08fd015630f83a300a9015e06b8071011a02cc00880e701b2067c02b816b010d02ce74c8071812a023400881e500e2032409181590d2a03ec25280b31bc901c6046801103ca01c40918159078a052434a81ed018e03ea038c07103ca1a54252808d01420f1c0a481ed0e061dfc13c80c480e3079434a84a5011a004404a816b023a04ec2a18ea302a61c0c3bf82a90cfa3f842d58111098213c40bb80f500e2101404e8f0e818f1294059c7030efe09e204bc3b91dcd02560688020811b05e406d8009020e3a7c008815f01ae04147b380c480fb05d40638de50271018e631803680233eb403185191c820eac03e80111eed01f603780208023018c28c8fad00fa318c008407d9f5a07940e6406380c6154c2b240639f5a018c008807d1c92023203eceef012a01f401140959f5a018c00880d680fb))) (q (q (ReplayFast.packedGroup 6 0x33cc00140619d5e000a02ec5630005016628c800280af145c00140538a9a000a026c51d000500e62a78002806b1594001402f800612040968c60805718a415140298006153424782ed01f10096094853c804332740014019803217da001c095000601ba00ac671084e162a004c0430335001e1ed83b7040d000e08d81790142002408280c5000600240bc8007029a00540b58e49006613e401a40158052001a004c1790042009400a81790042009400380a1001203a40634009800e05e4010802500560024050807101ae0fac3a7870100fa379405981dd01f5002676f800782f2001c01580d7001205841f5874f0e0202846f280c4800f002401080251c32188c00382cd076a02840b083bd07de1d3c3be808b1fda14a429780db00b900b600c8ad6804f2eec5788111178d006e576811d177100662d485a508fd005e013803914ca005c01c8027003626fa00bc053003200e40138a3d00ae01341ed801700a606ac2788039036206bc08d814d19f61d3c3a8877d0df606ec0df817b005e06b4291839517522df4016822901121b5403281d4805f097400b804d029a06ac27883db19f61d4437d81bb02f606fc3a7877d0e6a015c1df80390362046c291867d03aa0cdc01785a301121b5463f813280af00e401381af1415014e02b8053002e006c155805307b6015c00b8027007213aa02bc0270072261a029c03900a5013601c802714f501064aa81b9141100e601c80b70082034428b8017036206bc02b801900b20134065806b01e20e4a026c05901a2015c00c8517016e01042a580170362006c0d782fd07060a2c14480a3085201841f6874d0e62040c1ab80cf0352120409a804d01da027c26c80f90c5a029c7b3809d19ce2892053c95519ce2572051c9b313fa29844bb8381148d027e544818502162a840d98aa480b302dc02080d100ae006428b8059002e006c0d785ff00d603fc051405781aa02dc02080d10a2e005c0d8816b011a015c5ae82370512027a02bc01703620e545ae401180ae0044576812315e900460858010813f2d7c5b1810b15c9010606885170c8e029c06580b105160a0413a828d01fa0104691809f15d604945d240b181aa034428b80b101fa152c00b81b1002202ec6638a8d1f0102ee5ea81c1023a137c5e540b181a2145c07e8bad0c8e029c065828901a2145c07e8af4814f034428b80fd0c8e034428b82fd0bfe2aec08488e4814727844a58091132101ae4fe89d714c225dc1e3806a813f2ea41458bd481230f6c7b3405981a2152c08181ab0a2e33cc1ab80cf0902121413f86a90465014e0138a64807300e40684011977a049400840279c36005c00d81af004e25e44da89ff14c605fc1e38fd6804f386c00b801b035e018476e8943002e06bc70d80611dba006c155401f9e3e0b1200bc01f002e009c05b8058804f005c068800d1bae02dc541401f802e02dc534401781a206ac006801b002e386c00f80271369007e0d580d1001a15343238dd7035e028c1b783cd0161005e00680bb036e03440068dd7014e005c0298a650a920bf4071800d013e03440d5851d09e206bc07e8a1b13fe298c4bc8a33052a10bc07b867d03ea1dec3be8a490182312439887c9070e04d434f80ed0d0e007a029c0d10c8e06ac2b180a2802f029c068800d035606dc2b1851d1b46191c06580d10356003428e8dd7035e0424167813f0926123c32182e10c82365c00b800b01220eb4060805309ea27444e9894503ea2722029c3cd05b6014c08c40a781a2191c00681ab036e158c6eb81af004e0dbc1e680a70163032c08482db027e124c1bf8118814f06ac068800d004e06dc2b18647014700341c482fd01a20f340d5851d1bae0b6c0d38481025e033204ecf67140d006e04e83090036034204ec0d10a9e159c10a81a30195021608f8af080c30f0415b405780222bc201bc057006e2ef40868bca806f048c08a8bb88047050c0e4401f834a0abc16b400780c2008c00f8021000e030401b8dfd004a191c33484e705fe0e543098baf175a2ec42ce85bb0c0618d43d887b880c3007c17d802280af2f1c5dd810f17a9006e2a681e5042a041c02b8c04801b247c00688fd00c20f94082839b11ea0f0402e811700362444655874f0e020392030c919020a247c1eb800d11fa012c47a801b00c2251a00dc01b1146030406484850c562412040c31d08da092c0538f7f013a32fc627405d828a041402e86b7126d017600688fd020a153c3048daf03ca191c02bc493162a327426d84028037003447e82150036032c48f81af120a0efc00688fd020a08544888cab0102015c48c87510d961d3c396801b126e017407e80a30de624ac49880b11dae245433b8d9d083e04d2040c00d020e23f202ec00d11fa041400d891f035e24141df8215122232ac3a886cb196e13c43538677125619f448a80ef1b39015e00685708037003447e801b020900360068905123e18ac02b88f503b21d3c380814680af00346238904801b0034488810500ae24dc042808080af247c082854d001a24441ed8057114601740818357073e033c07e813b1da63a9202ec00d122204142a680571146042424986410c86017448f87010e9e0ffa02ec1051c3623d449585430a9a247c1df82a51bca33c40f889150182050c02983cd05b60d54240835104fa29aa02bc91f020a) (ReplayFast.packedGroup 6 0xcc007800d0a0207ac00980410132002405b8035147614a42958143079a030c527831d0ffe0a4c7c782b10c16089c6ce834d0cee0e0c0e289e280270fcc3a886cb0e9e1c040dc850118e619dc42081c5149e278c74c80c1096a07b40118a3a8023003c0038033002231cc33b803714c50046007800d03ca001c019850114c6052c2c48b3f006e1c1438186770e5e1bec05c8eb513fe28cc4ec8a49079a36741c183e5063a182c7bc400f8782003c3158e99018211fc0038033080a01fc531400f878e0f044ff400d800226f400081b91369001e005806f000e01bc00680bb00a6021a006c001001601bc04180fd03d606c44de814b001a00440578b62801b0324578400b80ba06e402c4009813212d2002c081042d000600280090016003470c806319163d4c0bf8501098a078c1008143001e022c01284a5027a19d403b809d0002109c37b810116dd003e66e8013084e01c2006c06f0065002e002806300190016002800b001e00cc00f8978801f01bc004c00f0012001a007c005001e0034031804e801f0014027800f00de00cc03a805c801f06c400a800f015203340368070802b083400d400781fa03245ea4005802a07ac00380550042067400280170036021421684d9003a2a2455b80490165005e065848501261202003c01503d6001c01080a308d611bc232848100e201341d280aa800f00fc003802108c600a2003c1eb00ca00f435486ad0056005c03e80611e76109401981690a92010c034841300be0014006804502fe298c0038a08802f01ec0218047000a015c02d848108ea005c245804b005a0b84175809105920a441c78c8315122a6c0288ab680b7104c23e80690169011e23b805f084e122c209847d06c100f60f5805b0041005600a82ba803b01c4010801b016a11f401e80a6802b0054006806f006601140238a62802b18ac24280d918e6009c00a80ed013e0014019854900ce029400e80b100e500762a4801c80e7298c1418589149228cc03c815b0391019e4ec801d8782313200ac62b090a11fc209802b18e60f440388061002a109c05680bf0c420074039403d9512020c006402f805e031401e402f80e2044c01780cc807b019c2404017802e00f2008c017002101ae00b806b0119014e035809a804b014c012405b802e025201ac05b0069033600b8e748197005c0f440c9825600d2041c0830069031e029816c818b005c10e40b99ee600d205bcfbb006902d65918034816739b401a40ad80d6136a055c01719c902a600b80a88133032401a405d80d629a202cc06b14fd01460908034809f01ac4c5403f80d6005c188401980de078c00c8020806b00d4010401580a6124c247801500f500d602c801700d600fc01a804f03ca1364472807d05763892027c03f006a013c0f180198d2a136447284ab002e00d4002820d1ca239d400c404f80a20174050403f800a003400b805711d60264027854900a2129c278803f013a231437f8f51188e22ba04cc099014300140064099802e0854001805711d6014404c81730302086c58f8f671151026600b800300a2064c457409180a60b6c66f40818706020200dc06b003501fe27c80b68087079c021404b80d6012a039c06b0195018e00b806280cf005c0368f3880bb005c45b88af012223a202ac035004100ee01080570109006602b807d0076173423f803b00aa006202cc01711d1014600b88da809f005c45b4049809202e2020c04113fd01160bf85010296013c1cb8ed0808712bc045403f82fe001a005c00b001900f6022832101d5003e007803d007d00e626f8072806f073c0c3402f808600ba01ac0050a45009e12e805300a200dc693802708ba00d2013c00b00a200dc0138053006a097401c85231b222a2c26c403980da00e201bc05100a60974240805900da00f401b84650069016602c802704ba02d427a405984ba11fc02880530ba2169467b803480a301f4032825d002e00a4393404d80e21204070803a804f0974013403988c2010c01bc00b0159009e0138ca1005b014c167402780e20bcc03e40119ca634ea005c021000b0134002800980d6026c050807c800b0024026800500b2009c008805300162adc0858a888013013400280591576009c0628010800b071c00b806300ca013402c8005005a00240218471012601c413f807f1dda019c17b8cd6805b013402c802d016500260268037009a016400b806500da365c004809900c601740308481018e3392004c06d009a005c055803d090100167f48c05007232441d5809f00a2001406680e700121202066c039018f014415d401b8036028400840c580a6002a05dc5d100d60062058c3911a85028e02680208067005c01940858162009e038807d01462f540428c808037006c01340b180ca00b403e40a3816204740858bca8017028c29e8de7001e002c0da40b7894e052c29d85431f9d02ce029816700f900be0178f39090102be00b828d015d0236046812b068502c657a811515dd006e00d810d024a2bba053c47f09b2028e242808b009234d42bb8573057e12c2050c5d10031026e2e6801880e7301421580730135027e02c80208097005c18a40038096000a04ec137000502560a0800280ff01fc001408b962a000a028c051000502260aa800280fb03e4001407198c2000a037c6f3000501ae6fa800280cb)) (q (ReplayFast.packedGroup 3 0x2c278821b02e6002400389788013002404b81ba800300040018416800b00140068e4900a9003600281b1005e000c005808302620794579803900750016001800700de002c00280271299002e003808f0445001603781e5079a0f9410d87ff000a1f5c06380f50c5602f2004c6fb136d000e000800907a6000c04483f30ea21bec4de850d03c606c462381fb1ca2050c05c81bb132605cc0128031007d000e0008009000626f400c800100060ddc1e98033004e0fcc3a68751135a264c39d86fb0d96034c2038eb5108226a418b81430cee337a004c003000226d2003c00b00220fcc3a7872d0e021d343c281b9000e) (ReplayFast.packedGroup 1 0x84050800700060004002800d12f204c40d8816b001200cc724838f16ba01ac5d44009800e1314004822b00150036003806f0042))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23877 : (runProg 6 (evenMask 217) (s23877,get4 s23877 0) p23877).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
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
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4669 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [15] [12, 60] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [12] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6327 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6333 := (m.poolC false [15, 54] [12] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 54] [60] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [60] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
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
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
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
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  intro h16 h28 h60 h63 h64 h80 h88 h96 h102 h103 h104 h106 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u102 Z2363 102) 109) 126)
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have u101 := (R u109 (R u103 (R u102 Z1899 102) 103) 109)
  have good : Claims4 f s23877 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4187 u63 63) u127 127),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z724,(R (R Z5472 u63 63) u127 127),Z724,Z724⟩,⟨(R u113 (R u65 Z1701 65) 113),Z7494,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R Z2680 u124 124)⟩,⟨⟨Z158,(R (R (R Z4670 u63 63) u106 106) u127 127),Z158,Z158⟩,⟨(R u88 Z1028 88),(R (R Z5856 u63 63) u127 127),(R u88 Z1028 88),(R u88 Z1028 88)⟩,(R (R (R u102 (R Z1972 u101 101) 102) u104 104) u110 110),(R u126 Z2979 126)⟩,⟨⟨Z331,Z4947,Z331,Z331⟩,⟨(R u88 Z1237 88),Z6799,(R u88 Z1237 88),(R u88 Z1237 88)⟩,(R u60 Z2252 60),Z3452⟩,⟨⟨Z522,(R Z5173 u106 106),Z522,Z522⟩,⟨Z1412,(R (R Z7402 u16 16) u80 80),Z1412,Z1412⟩,(R u113 Z2513 113),Z3713⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4270 u96 96),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z5566 u106 106),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1789,(R Z7691 u28 28),Z1789,Z1789⟩,Z2773⟩,⟨⟨Z185,Z4745,Z185,Z185⟩,⟨(R u93 Z1083 93),Z6210,(R u93 Z1083 93),(R u93 Z1083 93)⟩,(R (R Z2052 u38 38) u39 39),(R (R u60 (R Z3074 u28 28) 60) u64 64)⟩,⟨⟨Z360,Z5015,Z360,Z360⟩,⟨(R u93 Z1287 93),(R Z6873 u64 64),(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R (R Z2291 u106 106) u124 124),Z3501⟩,⟨⟨Z554,(R Z5228 u106 106),Z554,Z554⟩,⟨(R u29 Z1473 29),(R (R Z7421 u16 16) u80 80),(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u49 Z2531 49),Z3765⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4394 u106 106),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z941,(R (R Z5649 u63 63) u127 127),Z941,Z941⟩,Z1825,(R u103 Z2829 103)⟩,⟨⟨Z247,(R Z4802 u96 96),Z247,Z247⟩,⟨(R u88 Z1133 88),(R (R Z6333 u16 16) u80 80),(R u88 Z1133 88),(R u88 Z1133 88)⟩,Z2161,Z3320⟩,⟨⟨Z455,Z5068,Z455,Z455⟩,⟨Z1344,(R (R Z7053 u16 16) u80 80),Z1344,Z1344⟩,(R u45 Z2333 45),Z3579⟩,⟨⟨Z593,(R (R Z5306 u63 63) u127 127),Z593,Z593⟩,⟨(R u29 Z1503 29),(R (R Z7450 u16 16) u80 80),(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u49 Z2579 49),Z3830⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4534 u96 96),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z993,(R (R Z5734 u96 96) u106 106),Z993,Z993⟩,Z1848,(R u88 Z2875 88)⟩,⟨⟨(R u102 Z289 102),Z4863,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u88 Z1178 88),(R (R Z6716 u16 16) u80 80),(R u88 Z1178 88),(R u88 Z1178 88)⟩,Z2230,Z3382⟩,⟨⟨Z497,Z5117,Z497,Z497⟩,⟨(R Z1382 u28 28),(R (R Z7195 u16 16) u80 80),(R Z1382 u28 28),(R Z1382 u28 28)⟩,(R (R Z2461 u16 16) u64 64),Z3637⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z5399 u106 106),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1567 29),(R (R Z7470 u16 16) u80 80),(R u29 Z1567 29),(R u29 Z1567 29)⟩,Z2626,(R (R Z4047 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4210 u96 96),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z748 u16 16),(R (R (R Z5493 u63 63) u106 106) u127 127),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1734 u38 38),(R Z7520 u28 28),(R Z1734 u38 38),(R Z1734 u38 38)⟩,(R (R Z2731 u101 101) u125 125)⟩,⟨⟨Z164,(R (R Z4690 u63 63) u127 127),Z164,Z164⟩,⟨(R u88 Z1032 88),(R (R Z5970 u16 16) u80 80),(R u88 Z1032 88),(R u88 Z1032 88)⟩,(R u103 Z2021 103),(R u60 Z3009 60)⟩,⟨⟨(R u103 Z336 103),Z4969,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R u88 Z1246 88),(R (R Z6838 u28 28) u64 64),(R u88 Z1246 88),(R u88 Z1246 88)⟩,(R u60 Z2256 60),Z3458⟩,⟨⟨Z536,(R (R Z5186 u63 63) u127 127),Z536,Z536⟩,⟨Z1453,(R (R Z7407 u16 16) u80 80),Z1453,Z1453⟩,(R u113 Z2517 113),Z3724⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4314,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z894,(R (R Z5576 u63 63) u127 127),Z894,Z894⟩,⟨Z1799,(R Z7733 u104 104),Z1799,Z1799⟩,(R u126 (R u102 Z2777 102) 126)⟩,⟨⟨Z189,Z4756,Z189,Z189⟩,⟨Z1102,(R (R Z6298 u16 16) u80 80),Z1102,Z1102⟩,(R u45 Z2089 45),(R u126 Z3195 126)⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R Z5037 u106 106),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1307,(R (R Z6933 u16 16) u80 80),Z1307,Z1307⟩,(R u45 Z2297 45),Z3512⟩,⟨⟨Z559,(R (R Z5246 u63 63) u127 127),Z559,Z559⟩,⟨(R u29 Z1483 29),(R (R (R (R Z7436 u16 16) u28 28) u80 80) u104 104),(R u29 Z1483 29),(R u29 Z1483 29)⟩,(R u113 Z2551 113),Z3794⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4418 u63 63) u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z962,(R (R (R Z5662 u63 63) u96 96) u127 127),Z962,Z962⟩,Z1829,Z2841⟩,⟨⟨Z261,(R (R Z4825 u63 63) u127 127),Z261,Z261⟩,⟨Z1140,(R (R Z6341 u16 16) u80 80),Z1140,Z1140⟩,Z2198,Z3328⟩,⟨⟨Z471,Z5083,Z471,Z471⟩,⟨Z1349,(R (R Z7072 u16 16) u80 80),Z1349,Z1349⟩,(R u45 Z2395 45),Z3594⟩,⟨⟨Z605,(R Z5341 u96 96),Z605,Z605⟩,⟨(R u93 Z1531 93),(R (R Z7454 u16 16) u80 80),(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u49 Z2590 49),Z3859⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R (R Z4551 u63 63) u96 96) u127 127),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z1015 u24 24) u28 28),(R (R (R Z5749 u63 63) u96 96) u127 127),(R (R Z1015 u24 24) u28 28),(R (R Z1015 u24 24) u28 28)⟩,Z1858,(R u88 Z2884 88)⟩,⟨⟨(R u102 Z293 102),(R (R (R Z4888 u63 63) u106 106) u127 127),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R u88 Z1182 88),(R (R Z6780 u16 16) u80 80),(R u88 Z1182 88),(R u88 Z1182 88)⟩,Z2238,Z3395⟩,⟨⟨(R Z507 u106 106),(R (R Z5126 u63 63) u127 127),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1391,(R (R Z7200 u16 16) u80 80),Z1391,Z1391⟩,(R (R (R Z2487 u80 80) u104 104) u110 110),Z3644⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5426,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R Z1604 u96 96) u127 127),(R (R Z7475 u16 16) u80 80),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,(R u60 Z2645 60),Z4083⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4226 u106 106),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z772 u80 80),Z5516,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u102 Z1750 102),Z7532,(R u102 Z1750 102),(R u102 Z1750 102)⟩,(R (R Z2758 u38 38) u62 62)⟩,⟨⟨Z172,(R (R Z4707 u63 63) u127 127),Z172,Z172⟩,⟨Z1039,Z5994,Z1039,Z1039⟩,(R (R u103 (R Z2026 u101 101) 103) u104 104),(R (R Z3047 u124 124) u127 127)⟩,⟨⟨Z343,(R (R Z4978 u63 63) u127 127),Z343,Z343⟩,⟨(R (R u88 Z1251 88) u96 96),Z6842,(R (R u88 Z1251 88) u96 96),(R (R u88 Z1251 88) u96 96)⟩,Z2260,Z3488⟩,⟨⟨Z543,Z5204,Z543,Z543⟩,⟨(R Z1463 u124 124),(R (R (R Z7412 u16 16) u28 28) u80 80),(R Z1463 u124 124),(R Z1463 u124 124)⟩,Z2522,Z3756⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4342 u106 106),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z920,(R Z5603 u96 96),Z920,Z920⟩,⟨Z1815,(R Z7742 u104 104),Z1815,Z1815⟩,Z2794⟩,⟨⟨Z193,Z4771,Z193,Z193⟩,⟨(R Z1116 u24 24),(R (R Z6310 u16 16) u80 80),(R Z1116 u24 24),(R Z1116 u24 24)⟩,(R Z2133 u106 106),(R u126 (R (R Z3207 u110 110) u125 125) 126)⟩,⟨⟨(R u88 Z385 88),(R (R Z5046 u63 63) u127 127),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R Z1328 u28 28),(R (R (R Z6938 u16 16) u80 80) u104 104),(R Z1328 u28 28),(R Z1328 u28 28)⟩,(R u45 Z2304 45),Z3536⟩,⟨⟨Z565,(R Z5263 u96 96),Z565,Z565⟩,⟨(R u93 Z1489 93),(R (R (R Z7440 u16 16) u28 28) u80 80),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u113 Z2555 113),Z3811⟩⟩,⟨⟨⟨Z88,(R (R Z4465 u63 63) u127 127),Z88,Z88⟩,⟨Z980,(R (R Z5697 u63 63) u127 127),Z980,Z980⟩,Z1833,(R (R Z2862 u24 24) u64 64)⟩,⟨⟨Z275,(R Z4838 u96 96),Z275,Z275⟩,⟨Z1161,(R (R (R Z6346 u16 16) u64 64) u80 80),Z1161,Z1161⟩,Z2211,Z3339⟩,⟨⟨Z477,(R Z5095 u106 106),Z477,Z477⟩,⟨Z1356,(R (R Z7076 u16 16) u80 80),Z1356,Z1356⟩,(R u109 (R u103 Z2419 103) 109),Z3616⟩,⟨⟨(R Z612 u80 80),(R (R Z5366 u96 96) u106 106),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u126 (R u93 Z1535 93) 126),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,(R u113 Z2604 113),Z3866⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4586 u63 63) u127 127),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u88 Z1020 88),Z5774,(R u88 Z1020 88),(R u88 Z1020 88)⟩,(R Z1865 u104 104),(R u113 Z2927 113)⟩,⟨⟨Z306,Z4907,Z306,Z306⟩,⟨Z1192,(R (R (R Z6785 u16 16) u80 80) u104 104),Z1192,Z1192⟩,Z2242,Z3417⟩,⟨⟨(R Z511 u106 106),(R (R Z5137 u63 63) u127 127),(R Z511 u106 106),(R Z511 u106 106)⟩,⟨Z1395,(R (R (R Z7299 u16 16) u80 80) u104 104),Z1395,Z1395⟩,(R u49 Z2505 49),Z3651⟩,⟨⟨(R Z694 u16 16),Z5439,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R Z7481 u16 16) u80 80),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,Z2651,Z4122⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4250 u63 63) u127 127),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z830,(R (R Z5535 u96 96) u106 106),Z830,Z830⟩,⟨Z1765,Z7546,Z1765,Z1765⟩,Z2764⟩,⟨⟨Z181,Z4733,Z181,Z181⟩,⟨(R u93 Z1070 93),Z6062,(R u93 Z1070 93),(R u93 Z1070 93)⟩,Z2048,(R u60 Z3055 60)⟩,⟨⟨Z347,(R (R Z5001 u63 63) u127 127),Z347,Z347⟩,⟨(R u29 Z1255 29),(R Z6856 u104 104),(R u29 Z1255 29),(R u29 Z1255 29)⟩,Z2275,Z3495⟩,⟨⟨Z547,(R Z5215 u106 106),Z547,Z547⟩,⟨(R u29 Z1469 29),(R (R Z7416 u16 16) u80 80),(R u29 Z1469 29),(R u29 Z1469 29)⟩,(R u49 Z2526 49),Z3761⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4367 u63 63) u127 127),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z932,(R Z5633 u106 106),Z932,Z932⟩,⟨Z1821,(R Z7769 u104 104),Z1821,Z1821⟩,Z2817⟩,⟨⟨(R u65 Z221 65),Z4789,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1121 u24 24),(R (R Z6322 u16 16) u80 80),(R Z1121 u24 24),(R Z1121 u24 24)⟩,Z2157,(R (R (R Z3315 u96 96) u124 124) u127 127)⟩,⟨⟨(R u1 Z414 1),Z5059,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1335,(R (R Z6943 u16 16) u80 80),Z1335,Z1335⟩,(R u109 Z2321 109),Z3570⟩,⟨⟨Z580,(R (R Z5276 u63 63) u127 127),Z580,Z580⟩,⟨(R u93 Z1494 93),(R (R Z7444 u16 16) u80 80),(R u93 Z1494 93),(R u93 Z1494 93)⟩,Z2575,Z3820⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4510 u63 63) u127 127),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z986,(R Z5711 u96 96),Z986,Z986⟩,Z1837,Z2867⟩,⟨⟨(R u102 Z283 102),(R Z4854 u96 96),(R u102 Z283 102),(R u102 Z283 102)⟩,⟨(R Z1170 u24 24),Z6378,(R Z1170 u24 24),(R Z1170 u24 24)⟩,Z2220,Z3357⟩,⟨⟨Z486,(R Z5108 u106 106),Z486,Z486⟩,⟨Z1360,(R (R (R Z7081 u16 16) u64 64) u80 80),Z1360,Z1360⟩,(R Z2457 u16 16),Z3620⟩,⟨⟨(R Z616 u80 80),(R (R (R Z5372 u63 63) u96 96) u127 127),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u29 Z1555 29),(R (R (R Z7466 u16 16) u80 80) u104 104),(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u113 Z2614 113),Z3923⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4650 u106 106),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1024,(R (R Z5785 u63 63) u127 127),Z1024,Z1024⟩,(R Z1870 u104 104),(R u60 Z2949 60)⟩,⟨⟨(R Z322 u39 39),(R Z4926 u96 96),(R Z322 u39 39),(R Z322 u39 39)⟩,⟨(R u88 Z1230 88),(R (R Z6790 u16 16) u80 80),(R u88 Z1230 88),(R u88 Z1230 88)⟩,Z2246,Z3433⟩,⟨⟨Z516,(R (R (R Z5147 u63 63) u96 96) u127 127),Z516,Z516⟩,⟨Z1408,(R (R (R Z7306 u16 16) u64 64) u80 80),Z1408,Z1408⟩,(R u113 Z2509 113),Z3691⟩,⟨⟨(R (R Z719 u80 80) u110 110),(R (R Z5457 u96 96) u106 106),(R (R Z719 u80 80) u110 110),(R (R Z719 u80 80) u110 110)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z7485 u16 16) u64 64) u80 80),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R Z2676 u124 124),(R Z4162 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4188 u63 63) u127 127),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z745 u16 16),(R Z5488 u106 106),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z7513 u28 28),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u49 Z2682 49)⟩,⟨⟨Z159,(R (R (R Z4671 u63 63) u106 106) u127 127),Z159,Z159⟩,⟨Z1029,(R (R Z5859 u63 63) u127 127),Z1029,Z1029⟩,(R (R u102 (R Z1973 u101 101) 102) u104 104),(R u126 Z2990 126)⟩,⟨⟨(R u103 Z333 103),Z4961,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨(R u88 Z1239 88),(R Z6807 u28 28),(R u88 Z1239 88),(R u88 Z1239 88)⟩,Z2253,Z3454⟩,⟨⟨Z525,(R Z5174 u106 106),Z525,Z525⟩,⟨Z1441,(R (R (R Z7403 u16 16) u80 80) u104 104),Z1441,Z1441⟩,(R u113 Z2514 113),Z3715⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4275,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z5567 u106 106),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u103 Z1796 103),(R Z7716 u28 28),(R u103 Z1796 103),(R u103 Z1796 103)⟩,(R u126 (R u102 Z2774 102) 126)⟩,⟨⟨Z186,(R (R Z4750 u63 63) u127 127),Z186,Z186⟩,⟨Z1091,(R Z6262 u104 104),Z1091,Z1091⟩,(R (R Z2053 u38 38) u39 39),(R (R u60 (R Z3075 u28 28) 60) u64 64)⟩,⟨⟨Z366,Z5016,Z366,Z366⟩,⟨(R u93 Z1292 93),(R (R Z6886 u16 16) u80 80),(R u93 Z1292 93),(R u93 Z1292 93)⟩,(R (R Z2292 u106 106) u124 124),Z3505⟩,⟨⟨Z555,Z5231,Z555,Z555⟩,⟨(R u29 Z1475 29),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u29 Z1475 29),(R u29 Z1475 29)⟩,(R u49 Z2532 49),Z3767⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4398,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z958,(R (R Z5656 u96 96) u106 106),Z958,Z958⟩,Z1826,(R u103 Z2832 103)⟩,⟨⟨Z249,(R Z4806 u106 106),Z249,Z249⟩,⟨(R u88 Z1134 88),(R (R Z6334 u16 16) u80 80),(R u88 Z1134 88),(R u88 Z1134 88)⟩,Z2162,Z3321⟩,⟨⟨Z459,(R (R Z5072 u63 63) u127 127),Z459,Z459⟩,⟨Z1346,(R (R Z7068 u16 16) u80 80),Z1346,Z1346⟩,(R u45 Z2336 45),Z3589⟩,⟨⟨Z594,(R (R Z5309 u63 63) u127 127),Z594,Z594⟩,⟨(R u29 Z1505 29),(R (R Z7451 u16 16) u80 80),(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u49 Z2587 49),Z3847⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4538 u96 96),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z999,(R (R (R (R Z5737 u63 63) u96 96) u106 106) u127 127),Z999,Z999⟩,Z1852,Z2877⟩,⟨⟨Z290,(R (R Z4867 u63 63) u127 127),Z290,Z290⟩,⟨(R u88 Z1179 88),(R (R Z6733 u16 16) u80 80),(R u88 Z1179 88),(R u88 Z1179 88)⟩,Z2235,Z3384⟩,⟨⟨Z499,(R Z5120 u106 106),Z499,Z499⟩,⟨(R Z1383 u28 28),(R (R Z7196 u16 16) u80 80),(R Z1383 u28 28),(R Z1383 u28 28)⟩,Z2467,Z3639⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R (R Z5402 u63 63) u106 106) u127 127),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1590 93),(R (R Z7472 u16 16) u80 80),(R u93 Z1590 93),(R u93 Z1590 93)⟩,Z2628,(R (R Z4048 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4213,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z750,(R (R Z5498 u63 63) u127 127),Z750,Z750⟩,⟨(R Z1735 u38 38),Z7522,(R Z1735 u38 38),(R Z1735 u38 38)⟩,Z2734⟩,⟨⟨Z165,(R (R Z4691 u63 63) u127 127),Z165,Z165⟩,⟨(R u88 Z1033 88),Z5974,(R u88 Z1033 88),(R u88 Z1033 88)⟩,(R u103 Z2022 103),(R Z3025 u63 63)⟩,⟨⟨Z340,(R Z4972 u106 106),Z340,Z340⟩,⟨(R (R u88 Z1248 88) u96 96),Z6839,(R (R u88 Z1248 88) u96 96),(R (R u88 Z1248 88) u96 96)⟩,Z2257,Z3460⟩,⟨⟨Z539,(R (R Z5189 u63 63) u127 127),Z539,Z539⟩,⟨(R Z1460 u96 96),(R (R Z7408 u16 16) u80 80),(R Z1460 u96 96),(R Z1460 u96 96)⟩,(R u113 Z2518 113),Z3733⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4318,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z906,(R (R Z5580 u63 63) u127 127),Z906,Z906⟩,⟨(R u103 Z1808 103),Z7734,(R u103 Z1808 103),(R u103 Z1808 103)⟩,(R u126 (R u102 Z2780 102) 126)⟩,⟨⟨Z190,(R Z4757 u96 96),Z190,Z190⟩,⟨Z1112,(R (R (R Z6305 u16 16) u28 28) u80 80),Z1112,Z1112⟩,(R u109 Z2121 109),(R u126 Z3197 126)⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R (R (R Z5041 u63 63) u106 106) u127 127),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1315,(R (R (R Z6935 u16 16) u28 28) u80 80),Z1315,Z1315⟩,(R u45 Z2298 45),Z3527⟩,⟨⟨Z560,Z5253,Z560,Z560⟩,⟨(R u93 Z1484 93),(R (R (R Z7437 u16 16) u28 28) u80 80),(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u113 Z2552 113),Z3799⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4419 u63 63) u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z967,(R (R Z5671 u63 63) u127 127),Z967,Z967⟩,Z1830,Z2843⟩,⟨⟨Z264,(R Z4831 u106 106),Z264,Z264⟩,⟨Z1146,(R (R Z6342 u16 16) u80 80),Z1146,Z1146⟩,Z2199,Z3333⟩,⟨⟨Z472,Z5084,Z472,Z472⟩,⟨Z1353,(R (R Z7073 u16 16) u80 80),Z1353,Z1353⟩,(R u109 Z2409 109),Z3613⟩,⟨⟨Z606,Z5342,Z606,Z606⟩,⟨(R u93 Z1532 93),(R (R Z7455 u16 16) u80 80),(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u49 Z2591 49),Z3860⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R Z4552 u63 63) u96 96) u127 127),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u88 Z1016 88),(R Z5768 u106 106),(R u88 Z1016 88),(R u88 Z1016 88)⟩,Z1859,Z2893⟩,⟨⟨Z294,(R (R Z4893 u63 63) u127 127),Z294,Z294⟩,⟨(R u88 Z1183 88),(R (R (R Z6782 u16 16) u28 28) u80 80),(R u88 Z1183 88),(R u88 Z1183 88)⟩,Z2239,Z3399⟩,⟨⟨(R Z508 u106 106),(R Z5127 u96 96),(R Z508 u106 106),(R Z508 u106 106)⟩,⟨Z1392,(R (R (R Z7201 u16 16) u64 64) u80 80),Z1392,Z1392⟩,(R u49 Z2490 49),Z3645⟩,⟨⟨Z671,(R (R Z5430 u63 63) u127 127),Z671,Z671⟩,⟨(R (R (R Z1627 u16 16) u24 24) u28 28),(R (R Z7477 u16 16) u80 80),(R (R (R Z1627 u16 16) u24 24) u28 28),(R (R (R Z1627 u16 16) u24 24) u28 28)⟩,(R u60 Z2646 60),(R (R Z4117 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4230,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z773 u80 80),(R (R Z5520 u63 63) u127 127),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u102 Z1751 102),Z7533,(R u102 Z1751 102),(R u102 Z1751 102)⟩,(R (R Z2759 u38 38) u62 62)⟩,⟨⟨Z175,(R (R Z4708 u63 63) u127 127),Z175,Z175⟩,⟨Z1042,Z6006,Z1042,Z1042⟩,(R (R u103 (R Z2027 u101 101) 103) u104 104),(R (R Z3048 u124 124) u127 127)⟩,⟨⟨(R u103 Z344 103),Z4986,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R (R u88 Z1252 88) u96 96),(R Z6847 u64 64),(R (R u88 Z1252 88) u96 96),(R (R u88 Z1252 88) u96 96)⟩,(R u60 Z2261 60),Z3489⟩,⟨⟨Z544,(R (R Z5207 u63 63) u127 127),Z544,Z544⟩,⟨(R (R Z1464 u96 96) u124 124),(R (R Z7413 u16 16) u80 80),(R (R Z1464 u96 96) u124 124),(R (R Z1464 u96 96) u124 124)⟩,(R u49 Z2523 49),Z3758⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4354,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z923,(R (R (R Z5607 u63 63) u96 96) u127 127),Z923,Z923⟩,⟨Z1818,(R (R Z7747 u64 64) u104 104),Z1818,Z1818⟩,(R (R Z2808 u39 39) u63 63)⟩,⟨⟨Z194,(R Z4773 u96 96),Z194,Z194⟩,⟨(R Z1117 u24 24),(R (R Z6311 u16 16) u80 80),(R Z1117 u24 24),(R Z1117 u24 24)⟩,Z2150,(R u126 (R (R Z3208 u110 110) u125 125) 126)⟩,⟨⟨(R u88 Z391 88),Z5047,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R Z1329 u28 28),(R (R Z6939 u16 16) u80 80),(R Z1329 u28 28),(R Z1329 u28 28)⟩,(R u45 Z2305 45),Z3540⟩,⟨⟨Z567,(R Z5264 u96 96),Z567,Z567⟩,⟨(R u93 Z1490 93),(R (R (R Z7441 u16 16) u28 28) u80 80),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u113 Z2556 113),Z3813⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4466 u63 63) u127 127),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z983,(R (R Z5701 u63 63) u127 127),Z983,Z983⟩,Z1834,(R (R Z2864 u24 24) u64 64)⟩,⟨⟨(R u102 Z277 102),(R Z4842 u106 106),(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1166,(R (R (R Z6347 u16 16) u64 64) u80 80),Z1166,Z1166⟩,Z2212,Z3351⟩,⟨⟨Z478,Z5097,Z478,Z478⟩,⟨Z1357,(R (R Z7077 u16 16) u80 80),Z1357,Z1357⟩,(R u109 Z2421 109),Z3617⟩,⟨⟨(R Z613 u80 80),(R Z5367 u96 96),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u126 (R u93 Z1536 93) 126),(R (R (R Z7461 u16 16) u80 80) u104 104),(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,(R u113 Z2605 113),Z3868⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4587 u63 63) u127 127),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u88 Z1021 88),Z5775,(R u88 Z1021 88),(R u88 Z1021 88)⟩,(R Z1866 u104 104),(R u113 Z2928 113)⟩,⟨⟨Z308,Z4916,Z308,Z308⟩,⟨Z1193,(R (R Z6786 u16 16) u80 80),Z1193,Z1193⟩,Z2243,Z3422⟩,⟨⟨Z512,(R (R Z5141 u96 96) u106 106),Z512,Z512⟩,⟨Z1400,(R (R Z7301 u16 16) u80 80),Z1400,Z1400⟩,(R u113 Z2506 113),Z3668⟩,⟨⟨(R Z695 u16 16),(R (R Z5442 u63 63) u127 127),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),(R (R (R Z7482 u16 16) u64 64) u80 80),(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64)⟩,Z2660,Z4126⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4251 u63 63) u127 127),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z5541 u63 63) u96 96) u127 127),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1786 u39 39),(R Z7582 u28 28),(R Z1786 u39 39),(R Z1786 u39 39)⟩,(R u126 (R u102 Z2768 102) 126)⟩,⟨⟨Z182,Z4737,Z182,Z182⟩,⟨(R u93 Z1076 93),(R (R Z6110 u16 16) u80 80),(R u93 Z1076 93),(R u93 Z1076 93)⟩,Z2049,(R u60 Z3060 60)⟩,⟨⟨Z353,(R (R Z5005 u96 96) u106 106),Z353,Z353⟩,⟨(R u29 Z1261 29),(R Z6857 u104 104),(R u29 Z1261 29),(R u29 Z1261 29)⟩,Z2277,Z3496⟩,⟨⟨Z548,Z5217,Z548,Z548⟩,⟨(R u29 Z1470 29),(R (R Z7417 u16 16) u80 80),(R u29 Z1470 29),(R u29 Z1470 29)⟩,(R u49 Z2528 49),Z3762⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4368 u63 63) u127 127),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z933,(R (R (R Z5637 u63 63) u106 106) u127 127),Z933,Z933⟩,⟨Z1822,(R Z7797 u104 104),Z1822,Z1822⟩,(R u103 Z2819 103)⟩,⟨⟨(R u65 Z226 65),Z4793,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u88 Z1122 88),(R (R Z6326 u16 16) u80 80),(R u88 Z1122 88),(R u88 Z1122 88)⟩,Z2158,Z3317⟩,⟨⟨(R u65 Z434 65),Z5060,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1337,(R (R Z6944 u16 16) u80 80),Z1337,Z1337⟩,(R u109 Z2324 109),Z3572⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R Z5292 u106 106),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨(R (R u93 Z1499 93) u125 125),(R (R (R Z7445 u16 16) u80 80) u104 104),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,(R u49 Z2576 49),Z3823⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4511 u63 63) u127 127),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z988,(R (R (R Z5716 u63 63) u96 96) u127 127),Z988,Z988⟩,Z1838,(R u88 Z2870 88)⟩,⟨⟨Z284,(R (R (R Z4858 u63 63) u96 96) u127 127),Z284,Z284⟩,⟨(R Z1172 u24 24),Z6426,(R Z1172 u24 24),(R Z1172 u24 24)⟩,Z2222,Z3359⟩,⟨⟨Z488,Z5110,Z488,Z488⟩,⟨Z1374,(R (R Z7188 u16 16) u80 80),Z1374,Z1374⟩,(R (R Z2458 u16 16) u64 64),Z3632⟩,⟨⟨(R Z617 u80 80),(R Z5375 u106 106),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u29 Z1556 29),(R (R (R (R Z7467 u16 16) u64 64) u80 80) u104 104),(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u113 Z2615 113),Z3989⟩⟩,⟨⟨⟨Z139,(R Z4651 u106 106),Z139,Z139⟩,⟨Z1025,(R (R (R Z5842 u63 63) u106 106) u127 127),Z1025,Z1025⟩,(R (R Z1894 u38 38) u39 39),Z2956⟩,⟨⟨(R Z323 u39 39),(R Z4930 u106 106),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u88 Z1231 88),(R (R Z6791 u16 16) u80 80),(R u88 Z1231 88),(R u88 Z1231 88)⟩,(R u60 Z2248 60),Z3434⟩,⟨⟨Z517,(R Z5150 u106 106),Z517,Z517⟩,⟨Z1409,(R (R Z7398 u16 16) u80 80),Z1409,Z1409⟩,(R u113 Z2510 113),Z3707⟩,⟨⟨(R (R Z720 u80 80) u110 110),(R Z5459 u96 96),(R (R Z720 u80 80) u110 110),(R (R Z720 u80 80) u110 110)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z7486 u16 16) u80 80),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,Z2677,Z4170⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4194,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z746 u16 16),(R Z5489 u106 106),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1712,(R Z7515 u28 28),Z1712,Z1712⟩,(R u113 Z2708 113)⟩,⟨⟨Z161,(R (R (R Z4672 u63 63) u106 106) u127 127),Z161,Z161⟩,⟨Z1030,(R (R Z5865 u63 63) u127 127),Z1030,Z1030⟩,(R (R (R u102 (R Z1974 u101 101) 102) u104 104) u110 110),(R (R Z2996 u106 106) u124 124)⟩,⟨⟨Z334,(R (R Z4965 u63 63) u127 127),Z334,Z334⟩,⟨(R u88 Z1240 88),Z6811,(R u88 Z1240 88),(R u88 Z1240 88)⟩,(R u60 Z2254 60),Z3455⟩,⟨⟨Z531,(R (R (R Z5177 u63 63) u106 106) u127 127),Z531,Z531⟩,⟨Z1442,(R (R Z7404 u16 16) u80 80),Z1442,Z1442⟩,(R u113 Z2515 113),Z3716⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4294,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z5568 u106 106),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u103 Z1797 103),(R (R Z7722 u28 28) u64 64),(R u103 Z1797 103),(R u103 Z1797 103)⟩,(R u126 Z2775 126)⟩,⟨⟨Z187,Z4753,Z187,Z187⟩,⟨Z1095,Z6270,Z1095,Z1095⟩,Z2083,(R (R u60 (R Z3077 u28 28) 60) u64 64)⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R (R Z5020 u63 63) u127 127),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R u93 Z1293 93),(R (R Z6902 u16 16) u80 80),(R u93 Z1293 93),(R u93 Z1293 93)⟩,(R Z2293 u124 124),Z3506⟩,⟨⟨Z556,(R (R Z5234 u63 63) u127 127),Z556,Z556⟩,⟨(R u29 Z1476 29),(R (R (R Z7434 u16 16) u28 28) u80 80),(R u29 Z1476 29),(R u29 Z1476 29)⟩,(R u113 Z2549 113),Z3773⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4402,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z959,(R Z5658 u96 96),Z959,Z959⟩,Z1827,(R Z2835 u127 127)⟩,⟨⟨Z250,(R (R Z4812 u63 63) u127 127),Z250,Z250⟩,⟨(R u88 Z1135 88),(R (R Z6335 u16 16) u80 80),(R u88 Z1135 88),(R u88 Z1135 88)⟩,Z2189,Z3323⟩,⟨⟨Z465,(R Z5077 u96 96),Z465,Z465⟩,⟨Z1347,(R (R Z7069 u16 16) u80 80),Z1347,Z1347⟩,(R u45 Z2383 45),Z3591⟩,⟨⟨Z599,Z5322,Z599,Z599⟩,⟨(R u29 Z1506 29),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u49 Z2588 49),Z3854⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R (R Z4549 u63 63) u96 96) u127 127),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1005,(R (R (R Z5742 u63 63) u96 96) u127 127),Z1005,Z1005⟩,Z1853,(R u88 Z2879 88)⟩,⟨⟨(R u102 Z291 102),(R Z4883 u106 106),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u88 Z1180 88),(R (R Z6749 u16 16) u80 80),(R u88 Z1180 88),(R u88 Z1180 88)⟩,Z2236,Z3385⟩,⟨⟨Z502,Z5121,Z502,Z502⟩,⟨Z1388,(R (R Z7197 u16 16) u80 80),Z1388,Z1388⟩,(R (R (R Z2483 u80 80) u104 104) u110 110),Z3641⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z5411 u63 63) u127 127),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1591 93),(R (R (R Z7473 u16 16) u64 64) u80 80),(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u60 Z2633 60),Z4062⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4214,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z767,(R (R Z5502 u63 63) u127 127),Z767,Z767⟩,⟨Z1736,Z7524,Z1736,Z1736⟩,(R (R Z2755 u38 38) u62 62)⟩,⟨⟨Z166,(R (R Z4692 u63 63) u127 127),Z166,Z166⟩,⟨(R u88 Z1034 88),Z5978,(R u88 Z1034 88),(R u88 Z1034 88)⟩,(R (R u103 (R Z2024 u101 101) 103) u104 104),Z3045⟩,⟨⟨(R u103 Z341 103),Z4973,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R (R u88 Z1249 88) u96 96),(R Z6840 u104 104),(R (R u88 Z1249 88) u96 96),(R (R u88 Z1249 88) u96 96)⟩,(R u60 Z2258 60),Z3463⟩,⟨⟨Z541,Z5198,Z541,Z541⟩,⟨(R (R Z1461 u96 96) u124 124),(R (R Z7409 u16 16) u80 80),(R (R Z1461 u96 96) u124 124),(R (R Z1461 u96 96) u124 124)⟩,(R u113 Z2519 113),Z3735⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4322,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z907,(R (R Z5583 u63 63) u127 127),Z907,Z907⟩,⟨(R u103 Z1809 103),Z7735,(R u103 Z1809 103),(R u103 Z1809 103)⟩,Z2787⟩,⟨⟨Z191,(R Z4761 u106 106),Z191,Z191⟩,⟨Z1113,(R (R (R Z6306 u16 16) u28 28) u80 80),Z1113,Z1113⟩,(R u109 Z2122 109),(R u126 Z3199 126)⟩,⟨⟨Z380,Z5042,Z380,Z380⟩,⟨Z1316,(R (R Z6936 u16 16) u80 80),Z1316,Z1316⟩,(R u45 Z2300 45),Z3528⟩,⟨⟨Z562,(R (R Z5257 u63 63) u127 127),Z562,Z562⟩,⟨(R u93 Z1485 93),(R (R (R Z7438 u16 16) u28 28) u80 80),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u113 Z2553 113),Z3800⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4426 u96 96),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z970,(R Z5688 u106 106),Z970,Z970⟩,Z1831,Z2846⟩,⟨⟨(R Z269 u38 38),Z4833,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1148,(R (R Z6343 u16 16) u80 80),Z1148,Z1148⟩,Z2209,Z3335⟩,⟨⟨Z475,(R (R Z5087 u63 63) u127 127),Z475,Z475⟩,⟨Z1354,(R (R (R Z7074 u16 16) u80 80) u104 104),Z1354,Z1354⟩,(R u109 (R u103 Z2410 103) 109),Z3614⟩,⟨⟨Z607,(R (R Z5351 u63 63) u127 127),Z607,Z607⟩,⟨(R u126 (R u93 Z1533 93) 126),(R (R Z7457 u16 16) u80 80),(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,(R u113 Z2602 113),Z3861⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4562 u106 106),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1017,(R Z5769 u106 106),Z1017,Z1017⟩,Z1860,(R u49 Z2902 49)⟩,⟨⟨Z300,(R (R Z4897 u63 63) u127 127),Z300,Z300⟩,⟨(R u88 Z1184 88),(R (R Z6783 u16 16) u80 80),(R u88 Z1184 88),(R u88 Z1184 88)⟩,Z2240,Z3412⟩,⟨⟨(R Z509 u106 106),(R Z5131 u106 106),(R Z509 u106 106),(R Z509 u106 106)⟩,⟨Z1393,(R (R Z7293 u16 16) u80 80),Z1393,Z1393⟩,(R u49 Z2491 49),Z3647⟩,⟨⟨(R Z692 u16 16),(R Z5436 u106 106),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R (R (R Z1628 u24 24) u28 28) u64 64),(R (R (R Z7478 u16 16) u64 64) u80 80),(R (R (R Z1628 u24 24) u28 28) u64 64),(R (R (R Z1628 u24 24) u28 28) u64 64)⟩,Z2647,(R (R Z4118 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4238,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z774 u80 80),Z5527,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1754,Z7536,Z1754,Z1754⟩,(R (R Z2760 u38 38) u62 62)⟩,⟨⟨Z176,(R (R Z4719 u63 63) u127 127),Z176,Z176⟩,⟨(R u29 Z1044 29),(R (R Z6042 u16 16) u80 80),(R u29 Z1044 29),(R u29 Z1044 29)⟩,(R u103 (R Z2029 u101 101) 103),(R (R Z3050 u124 124) u127 127)⟩,⟨⟨(R u103 Z345 103),(R (R Z4990 u63 63) u127 127),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R (R u88 Z1253 88) u96 96),(R Z6848 u104 104),(R (R u88 Z1253 88) u96 96),(R (R u88 Z1253 88) u96 96)⟩,(R u60 Z2262 60),Z3491⟩,⟨⟨Z545,(R Z5211 u96 96),Z545,Z545⟩,⟨(R (R Z1465 u96 96) u124 124),(R (R Z7414 u16 16) u80 80),(R (R Z1465 u96 96) u124 124),(R (R Z1465 u96 96) u124 124)⟩,(R u49 Z2524 49),Z3759⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4365 u63 63) u127 127),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z930,Z5612,Z930,Z930⟩,⟨Z1819,Z7748,Z1819,Z1819⟩,(R Z2810 u39 39)⟩,⟨⟨(R u1 Z195 1),(R Z4777 u106 106),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1118 u24 24),(R (R Z6315 u16 16) u80 80),(R Z1118 u24 24),(R Z1118 u24 24)⟩,Z2151,(R u126 (R (R Z3209 u110 110) u125 125) 126)⟩,⟨⟨(R (R Z401 u80 80) u104 104),(R (R Z5050 u63 63) u127 127),(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨(R Z1330 u28 28),(R (R Z6940 u16 16) u80 80),(R Z1330 u28 28),(R Z1330 u28 28)⟩,(R u45 Z2312 45),Z3564⟩,⟨⟨Z569,(R (R (R Z5267 u63 63) u96 96) u127 127),Z569,Z569⟩,⟨(R u93 Z1491 93),(R (R (R Z7442 u16 16) u28 28) u80 80),(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u113 Z2557 113),Z3816⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4494,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z984,(R (R Z5704 u63 63) u127 127),Z984,Z984⟩,Z1835,(R (R Z2865 u24 24) u64 64)⟩,⟨⟨Z281,Z4844,Z281,Z281⟩,⟨Z1167,Z6350,Z1167,Z1167⟩,Z2217,Z3352⟩,⟨⟨Z480,(R (R Z5101 u63 63) u127 127),Z480,Z480⟩,⟨Z1358,(R (R Z7078 u16 16) u80 80),Z1358,Z1358⟩,(R u109 (R u103 Z2423 103) 109),Z3618⟩,⟨⟨(R Z614 u80 80),(R Z5368 u96 96),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1553,(R (R (R Z7462 u16 16) u80 80) u104 104),Z1553,Z1553⟩,(R u113 Z2612 113),Z3875⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4588 u63 63) u127 127),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u88 Z1022 88),(R (R Z5778 u63 63) u127 127),(R u88 Z1022 88),(R u88 Z1022 88)⟩,(R Z1867 u104 104),(R u113 Z2933 113)⟩,⟨⟨Z314,(R (R Z4920 u63 63) u127 127),Z314,Z314⟩,⟨Z1200,(R (R Z6787 u16 16) u80 80),Z1200,Z1200⟩,Z2244,Z3427⟩,⟨⟨Z513,(R Z5143 u96 96),Z513,Z513⟩,⟨Z1406,(R (R Z7304 u16 16) u80 80),Z1406,Z1406⟩,(R u113 Z2507 113),Z3689⟩,⟨⟨Z696,(R Z5443 u96 96),Z696,Z696⟩,⟨(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64),(R (R Z7483 u16 16) u80 80),(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64)⟩,Z2673,Z4130⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4252 u63 63) u127 127),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z5545,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1787 u39 39),(R (R Z7587 u28 28) u64 64),(R Z1787 u39 39),(R Z1787 u39 39)⟩,(R u126 Z2771 126)⟩,⟨⟨Z183,Z4738,Z183,Z183⟩,⟨(R u93 Z1077 93),(R (R Z6174 u16 16) u80 80),(R u93 Z1077 93),(R u93 Z1077 93)⟩,Z2050,(R u60 Z3066 60)⟩,⟨⟨Z354,(R Z5007 u96 96),Z354,Z354⟩,⟨(R u93 Z1281 93),(R (R Z6862 u64 64) u104 104),(R u93 Z1281 93),(R u93 Z1281 93)⟩,Z2286,Z3498⟩,⟨⟨Z550,(R (R Z5221 u63 63) u127 127),Z550,Z550⟩,⟨(R u29 Z1471 29),(R (R Z7419 u16 16) u80 80),(R u29 Z1471 29),(R u29 Z1471 29)⟩,(R u49 Z2529 49),Z3763⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4378 u96 96),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z934,(R (R Z5642 u63 63) u127 127),Z934,Z934⟩,⟨Z1823,(R (R Z7807 u64 64) u104 104),Z1823,Z1823⟩,Z2820⟩,⟨⟨(R u65 Z232 65),Z4794,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u88 Z1124 88),(R (R Z6327 u16 16) u80 80),(R u88 Z1124 88),(R u88 Z1124 88)⟩,Z2159,Z3318⟩,⟨⟨(R u65 Z441 65),(R Z5062 u96 96),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1341,(R (R (R Z6945 u16 16) u64 64) u80 80),Z1341,Z1341⟩,(R (R (R u109 (R Z2328 u101 101) 109) u110 110) u125 125),Z3574⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R (R (R Z5297 u63 63) u106 106) u127 127),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨(R u29 Z1501 29),(R (R Z7447 u16 16) u80 80),(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u49 Z2577 49),Z3826⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4526 u96 96) u106 106),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z989,(R (R Z5732 u96 96) u106 106),Z989,Z989⟩,Z1846,Z2871⟩,⟨⟨(R u102 Z286 102),(R Z4861 u106 106),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R u88 Z1175 88),Z6534,(R u88 Z1175 88),(R u88 Z1175 88)⟩,Z2223,Z3375⟩,⟨⟨Z491,Z5111,Z491,Z491⟩,⟨Z1376,(R (R (R Z7191 u16 16) u28 28) u80 80),Z1376,Z1376⟩,(R (R Z2459 u16 16) u64 64),Z3633⟩,⟨⟨Z618,Z5376,Z618,Z618⟩,⟨(R u29 Z1564 29),(R (R Z7468 u16 16) u80 80),(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u113 Z2616 113),Z4001⟩⟩,⟨⟨⟨Z141,(R Z4654 u106 106),Z141,Z141⟩,⟨(R u88 Z1026 88),(R (R (R Z5846 u63 63) u106 106) u127 127),(R u88 Z1026 88),(R u88 Z1026 88)⟩,(R u102 Z1969 102),(R u60 Z2962 60)⟩,⟨⟨Z328,(R (R Z4936 u63 63) u127 127),Z328,Z328⟩,⟨(R u88 Z1233 88),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u88 Z1233 88),(R u88 Z1233 88)⟩,Z2249,Z3437⟩,⟨⟨Z518,(R (R Z5156 u63 63) u127 127),Z518,Z518⟩,⟨Z1410,(R (R (R Z7400 u16 16) u28 28) u80 80),Z1410,Z1410⟩,(R u113 Z2511 113),Z3708⟩,⟨⟨(R (R Z721 u80 80) u110 110),(R Z5460 u96 96),(R (R Z721 u80 80) u110 110),(R (R Z721 u80 80) u110 110)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z7488 u16 16) u64 64) u80 80),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R Z2678 u124 124),Z4174⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4198,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z747 u16 16),(R Z5490 u106 106),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1733 u38 38),(R Z7516 u28 28),(R Z1733 u38 38),(R Z1733 u38 38)⟩,(R u113 Z2714 113)⟩,⟨⟨Z163,Z4678,Z163,Z163⟩,⟨Z1031,(R (R Z5895 u16 16) u80 80),Z1031,Z1031⟩,(R (R u102 (R Z1975 u101 101) 102) u110 110),Z2999⟩,⟨⟨(R u103 Z335 103),(R Z4968 u96 96),(R u103 Z335 103),(R u103 Z335 103)⟩,⟨(R u88 Z1243 88),(R Z6833 u28 28),(R u88 Z1243 88),(R u88 Z1243 88)⟩,Z2255,Z3456⟩,⟨⟨Z534,(R (R Z5182 u63 63) u127 127),Z534,Z534⟩,⟨Z1447,(R (R Z7405 u16 16) u80 80),Z1447,Z1447⟩,(R u113 Z2516 113),Z3719⟩⟩,⟨⟨⟨Z35,(R (R Z4310 u63 63) u127 127),Z35,Z35⟩,⟨Z883,(R (R (R Z5571 u63 63) u106 106) u127 127),Z883,Z883⟩,⟨(R u103 Z1798 103),(R (R Z7732 u28 28) u64 64),(R u103 Z1798 103),(R u103 Z1798 103)⟩,(R u102 Z2776 102)⟩,⟨⟨Z188,Z4755,Z188,Z188⟩,⟨Z1101,(R (R Z6294 u16 16) u80 80),Z1101,Z1101⟩,(R u45 Z2084 45),(R (R u60 (R Z3078 u28 28) 60) u64 64)⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R Z5036 u106 106),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1304,(R (R Z6932 u16 16) u80 80),Z1304,Z1304⟩,(R (R Z2294 u106 106) u124 124),Z3510⟩,⟨⟨Z557,Z5242,Z557,Z557⟩,⟨(R u29 Z1477 29),(R (R (R Z7435 u16 16) u28 28) u80 80),(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u113 Z2550 113),Z3793⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4406,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z960,(R Z5659 u96 96),Z960,Z960⟩,Z1828,Z2840⟩,⟨⟨Z255,Z4821,Z255,Z255⟩,⟨(R u88 Z1137 88),(R (R Z6338 u16 16) u80 80),(R u88 Z1137 88),(R u88 Z1137 88)⟩,Z2197,Z3325⟩,⟨⟨Z466,(R Z5081 u106 106),Z466,Z466⟩,⟨Z1348,(R (R (R Z7071 u16 16) u28 28) u80 80),Z1348,Z1348⟩,(R u45 Z2386 45),Z3593⟩,⟨⟨Z600,Z5335,Z600,Z600⟩,⟨(R u29 Z1508 29),(R (R (R Z7453 u16 16) u80 80) u104 104),(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u49 Z2589 49),Z3855⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R Z4550 u63 63) u96 96) u127 127),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z1014 u24 24) u28 28),(R (R (R Z5746 u63 63) u96 96) u127 127),(R (R Z1014 u24 24) u28 28),(R (R Z1014 u24 24) u28 28)⟩,Z1854,(R u88 Z2881 88)⟩,⟨⟨(R u102 Z292 102),(R Z4884 u106 106),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u88 Z1181 88),(R (R Z6779 u16 16) u80 80),(R u88 Z1181 88),(R u88 Z1181 88)⟩,Z2237,Z3393⟩,⟨⟨Z506,Z5122,Z506,Z506⟩,⟨Z1390,(R (R Z7198 u16 16) u80 80),Z1390,Z1390⟩,(R (R (R Z2485 u80 80) u104 104) u110 110),Z3642⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z5420 u96 96),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1593 93),(R (R Z7474 u16 16) u80 80),(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u60 Z2637 60),(R Z4078 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4215,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z771 u80 80),(R (R Z5505 u63 63) u127 127),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R Z1737 u38 38),Z7525,(R Z1737 u38 38),(R Z1737 u38 38)⟩,(R Z2757 u38 38)⟩,⟨⟨Z167,(R (R Z4706 u63 63) u127 127),Z167,Z167⟩,⟨Z1035,Z5990,Z1035,Z1035⟩,(R (R u103 (R Z2025 u101 101) 103) u104 104),(R (R Z3046 u124 124) u127 127)⟩,⟨⟨(R u103 Z342 103),Z4974,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u88 Z1250 88),Z6841,(R u88 Z1250 88),(R u88 Z1250 88)⟩,(R u60 Z2259 60),Z3467⟩,⟨⟨Z542,Z5203,Z542,Z542⟩,⟨(R (R Z1462 u96 96) u124 124),(R (R (R Z7410 u16 16) u64 64) u80 80),(R (R Z1462 u96 96) u124 124),(R (R Z1462 u96 96) u124 124)⟩,(R u113 Z2521 113),Z3739⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4326 u96 96),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z908,(R (R Z5597 u63 63) u127 127),Z908,Z908⟩,⟨(R u103 Z1810 103),(R Z7741 u104 104),(R u103 Z1810 103),(R u103 Z1810 103)⟩,Z2791⟩,⟨⟨Z192,(R (R Z4767 u63 63) u127 127),Z192,Z192⟩,⟨Z1114,(R (R (R Z6307 u16 16) u28 28) u80 80),Z1114,Z1114⟩,(R u109 Z2128 109),(R u126 (R (R Z3205 u110 110) u125 125) 126)⟩,⟨⟨(R u88 Z382 88),Z5043,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1327,(R (R Z6937 u16 16) u80 80),Z1327,Z1327⟩,(R u45 Z2302 45),Z3531⟩,⟨⟨Z564,(R (R Z5261 u96 96) u106 106),Z564,Z564⟩,⟨(R u93 Z1486 93),(R (R (R Z7439 u16 16) u28 28) u80 80),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u113 Z2554 113),Z3810⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4450,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z979,(R (R (R Z5692 u63 63) u106 106) u127 127),Z979,Z979⟩,Z1832,Z2852⟩,⟨⟨(R Z270 u38 38),(R (R Z4837 u63 63) u127 127),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1160,(R (R (R Z6345 u16 16) u64 64) u80 80),Z1160,Z1160⟩,Z2210,Z3337⟩,⟨⟨Z476,Z5089,Z476,Z476⟩,⟨Z1355,(R (R Z7075 u16 16) u80 80),Z1355,Z1355⟩,(R u109 Z2412 109),Z3615⟩,⟨⟨Z611,Z5353,Z611,Z611⟩,⟨(R u93 Z1534 93),(R (R Z7459 u16 16) u80 80),(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R u113 Z2603 113),Z3864⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4567,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1019,(R (R (R Z5773 u63 63) u106 106) u127 127),Z1019,Z1019⟩,Z1864,(R u113 Z2921 113)⟩,⟨⟨Z302,(R (R Z4900 u63 63) u127 127),Z302,Z302⟩,⟨Z1187,(R (R Z6784 u16 16) u80 80),Z1187,Z1187⟩,Z2241,Z3413⟩,⟨⟨(R Z510 u106 106),Z5133,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1394,(R (R Z7298 u16 16) u80 80),Z1394,Z1394⟩,(R u49 Z2495 49),Z3649⟩,⟨⟨(R Z693 u16 16),Z5438,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R Z7479 u16 16) u80 80),(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,(R u60 Z2648 60),(R (R Z4119 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4249 u63 63) u127 127),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z776,(R (R Z5531 u63 63) u127 127),Z776,Z776⟩,⟨(R Z1762 u106 106),Z7537,(R Z1762 u106 106),(R Z1762 u106 106)⟩,(R u102 Z2763 102)⟩,⟨⟨Z178,(R (R Z4720 u63 63) u127 127),Z178,Z178⟩,⟨(R u29 Z1050 29),Z6046,(R u29 Z1050 29),(R u29 Z1050 29)⟩,Z2047,(R u60 Z3054 60)⟩,⟨⟨(R u103 Z346 103),Z4997,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1254,Z6849,Z1254,Z1254⟩,Z2273,Z3493⟩,⟨⟨Z546,Z5212,Z546,Z546⟩,⟨(R u29 Z1468 29),(R (R (R Z7415 u16 16) u80 80) u104 104),(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u49 Z2525 49),Z3760⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4366 u63 63) u127 127),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z931,(R (R Z5616 u63 63) u127 127),Z931,Z931⟩,⟨Z1820,(R Z7758 u64 64),Z1820,Z1820⟩,(R u103 Z2816 103)⟩,⟨⟨(R u1 Z200 1),(R (R Z4783 u63 63) u127 127),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1119 u24 24),(R (R (R Z6318 u16 16) u80 80) u104 104),(R Z1119 u24 24),(R Z1119 u24 24)⟩,Z2156,(R u126 Z3304 126)⟩,⟨⟨(R u1 Z408 1),(R (R Z5053 u63 63) u127 127),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1333 u28 28),(R (R Z6942 u16 16) u80 80),(R Z1333 u28 28),(R Z1333 u28 28)⟩,(R u109 Z2318 109),Z3566⟩,⟨⟨Z574,Z5271,Z574,Z574⟩,⟨(R u93 Z1493 93),(R (R (R (R Z7443 u16 16) u28 28) u64 64) u80 80),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u113 Z2558 113),Z3818⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4498,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z985,(R (R Z5710 u96 96) u106 106),Z985,Z985⟩,Z1836,(R (R Z2866 u24 24) u64 64)⟩,⟨⟨(R u102 Z282 102),(R Z4853 u96 96),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R Z1169 u24 24),Z6366,(R Z1169 u24 24),(R Z1169 u24 24)⟩,Z2219,Z3353⟩,⟨⟨Z483,(R Z5104 u96 96),Z483,Z483⟩,⟨Z1359,(R (R Z7080 u16 16) u80 80),Z1359,Z1359⟩,Z2435,Z3619⟩,⟨⟨Z615,(R Z5369 u96 96),Z615,Z615⟩,⟨(R u29 Z1554 29),(R (R (R Z7464 u16 16) u80 80) u104 104),(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u113 Z2613 113),Z3881⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4649 u106 106),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1023,(R (R Z5782 u63 63) u127 127),Z1023,Z1023⟩,(R Z1869 u104 104),Z2946⟩,⟨⟨Z317,Z4922,Z317,Z317⟩,⟨(R u88 Z1228 88),(R (R Z6789 u16 16) u80 80),(R u88 Z1228 88),(R u88 Z1228 88)⟩,(R u60 Z2245 60),Z3432⟩,⟨⟨Z515,(R Z5144 u96 96),Z515,Z515⟩,⟨Z1407,(R (R Z7305 u16 16) u80 80),Z1407,Z1407⟩,(R u113 Z2508 113),Z3690⟩,⟨⟨Z714,Z5449,Z714,Z714⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z7484 u16 16) u80 80),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R Z2675 u124 124),(R Z4146 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4254,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z5550 u63 63) u127 127),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1788 u39 39),Z7612,(R Z1788 u39 39),(R Z1788 u39 39)⟩,(R u102 Z2772 102)⟩,⟨⟨Z184,(R Z4744 u106 106),Z184,Z184⟩,⟨(R u93 Z1082 93),(R Z6202 u104 104),(R u93 Z1082 93),(R u93 Z1082 93)⟩,(R (R Z2051 u38 38) u39 39),(R (R u60 Z3073 60) u64 64)⟩,⟨⟨Z357,(R (R (R Z5011 u63 63) u96 96) u127 127),Z357,Z357⟩,⟨(R u93 Z1286 93),Z6863,(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R (R Z2289 u106 106) u124 124),Z3500⟩,⟨⟨Z551,(R Z5224 u96 96),Z551,Z551⟩,⟨(R u29 Z1472 29),(R (R Z7420 u16 16) u80 80),(R u29 Z1472 29),(R u29 Z1472 29)⟩,(R u49 Z2530 49),Z3764⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4382,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z936,(R (R Z5646 u63 63) u127 127),Z936,Z936⟩,Z1824,(R u103 Z2823 103)⟩,⟨⟨(R Z244 u101 101),Z4800,(R Z244 u101 101),(R Z244 u101 101)⟩,⟨(R u88 Z1132 88),(R (R Z6330 u16 16) u80 80),(R u88 Z1132 88),(R u88 Z1132 88)⟩,Z2160,Z3319⟩,⟨⟨(R u65 Z447 65),(R Z5066 u106 106),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1343,(R (R Z7038 u16 16) u80 80),Z1343,Z1343⟩,(R u45 Z2330 45),Z3575⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R (R Z5302 u63 63) u127 127),(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨(R u29 Z1502 29),(R (R Z7449 u16 16) u80 80),(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u49 Z2578 49),Z3829⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4529 u96 96),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z992,(R (R Z5733 u96 96) u106 106),Z992,Z992⟩,Z1847,(R u88 Z2873 88)⟩,⟨⟨(R u102 Z288 102),Z4862,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u88 Z1177 88),(R Z6670 u64 64),(R u88 Z1177 88),(R u88 Z1177 88)⟩,Z2224,Z3378⟩,⟨⟨Z496,(R (R Z5114 u63 63) u127 127),Z496,Z496⟩,⟨Z1380,(R (R (R Z7194 u16 16) u80 80) u104 104),Z1380,Z1380⟩,(R (R Z2460 u16 16) u64 64),Z3635⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5378,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1565 29),(R (R Z7469 u16 16) u80 80),(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u113 Z2617 113),(R (R Z4046 u63 63) u127 127)⟩⟩,⟨⟨⟨Z146,(R (R (R Z4669 u63 63) u106 106) u127 127),Z146,Z146⟩,⟨(R u88 Z1027 88),(R (R (R Z5849 u63 63) u106 106) u127 127),(R u88 Z1027 88),(R u88 Z1027 88)⟩,(R (R (R u102 (R Z1971 u101 101) 102) u104 104) u110 110),(R Z2971 u62 62)⟩,⟨⟨(R u103 Z330 103),Z4942,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨(R u88 Z1234 88),(R Z6795 u28 28),(R u88 Z1234 88),(R u88 Z1234 88)⟩,(R u60 Z2250 60),Z3451⟩,⟨⟨Z519,(R Z5172 u106 106),Z519,Z519⟩,⟨Z1411,(R (R Z7401 u16 16) u80 80),Z1411,Z1411⟩,(R u113 Z2512 113),Z3710⟩,⟨⟨(R Z722 u110 110),(R (R (R Z5463 u63 63) u96 96) u127 127),(R Z722 u110 110),(R Z722 u110 110)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z7490 u28 28),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R Z2679 u124 124),(R (R Z4186 u63 63) u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23877 ok23877)
