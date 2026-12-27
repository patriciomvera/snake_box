import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def s25043 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 112162266251316) (lf 57349) (lf 57349)) (node (lf 26941055082509) (lf 138004682965102) (lf 26941055082509) (lf 26941055082509)) (node (lf 13758931085) (lf 1153055656166457382) (lf 13758931085) (lf 13758931085)) (lf 7986815033)) (node (node (lf 110511187370119) (lf 1130494775062216712) (lf 110511187370119) (lf 110511187370119)) (node (lf 64324987297813) (lf 9002749773083725561864) (lf 64324987297813) (lf 64324987297813)) (node (lf 761939) (lf 1153052359779008582) (lf 761939) (lf 761939)) (lf 3244301)) (node (node (lf 810733705035423890) (lf 792718756500865044) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 516139) (lf 8781388847497343172622) (lf 516139) (lf 516139)) (lf 1876069) (lf 3359063)) (node (node (lf 158333969596440) (lf 1130511270421233712) (lf 158333969596440) (lf 158333969596440)) (node (lf 1153027620096901296) (lf 8781478923887937257494) (lf 1153027620096901296) (lf 1153027620096901296)) (lf 130307497500845) (lf 1835104))) (node (node (node (lf 4630585349) (lf 138552156323916) (lf 4630585349) (lf 4630585349)) (node (lf 8707655931444491223180) (lf 1130537662727225452) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1679561) (lf 9076861030542101807152) (lf 1679561) (lf 1679561)) (lf 14020088513050675347516)) (node (node (lf 9887797112474035109892) (lf 1130534357481406472) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 9002839869819446395028) (lf 8707745983091911983112) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 2056403) (lf 140753998905462) (lf 2056403) (lf 2056403)) (lf 3260711)) (node (node (lf 963870386017198226) (lf 1130494776001740822) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 2056363) (lf 8707754993589701623822) (lf 2056363) (lf 2056363)) (lf 15906676901) (lf 3441009)) (node (node (lf 1324114369164197927) (lf 140754334122032) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 15503909063) (lf 7305658340891777351716) (lf 15503909063) (lf 15503909063)) (lf 1144045712696983726) (lf 138550143057966))) (node (node (node (lf 13221798021) (lf 7084369475098456277038) (lf 13221798021) (lf 13221798021)) (node (lf 7010555477762724118670) (lf 5460875831733246869512) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1761367) (lf 9076861034940148318264) (lf 1761367) (lf 1761367)) (lf 14093884496544902398014)) (node (node (lf 1215997189164187654) (lf 891797947766325260) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 135802505322663) (lf 140751984984072) (lf 135802505322663) (lf 135802505322663)) (lf 15101305037) (lf 3473723)) (node (node (lf 101715094462613) (lf 140754333909014) (lf 101715094462613) (lf 101715094462613)) (node (lf 16980123837) (lf 972859992816402452) (lf 16980123837) (lf 16980123837)) (lf 16040927463) (lf 3473789)) (node (node (lf 12416589991) (lf 1130512371275055172) (lf 12416589991) (lf 12416589991)) (node (lf 15638012103) (lf 1071975469576732708) (lf 15638012103) (lf 15638012103)) (lf 2007157) (lf 138552156323916))) (node (node (node (lf 13355786375) (lf 7896107283534492270646) (lf 13355786375) (lf 13355786375)) (node (lf 105564995961004) (lf 972858892499451912) (lf 105564995961004) (lf 105564995961004)) (node (lf 9076798002144061571270) (lf 9003074065242245660740) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 141304157438144)) (node (node (lf 1220629) (lf 1130504671069667342) (lf 1220629) (lf 1220629)) (node (lf 3825639449) (lf 1062968268711362572) (lf 3825639449) (lf 3825639449)) (lf 193520556818524) (lf 3211591)) (node (node (lf 1286299) (lf 1130504672680280102) (lf 1286299) (lf 1286299)) (node (lf 17114341567) (lf 9003056024455457079316) (lf 17114341567) (lf 17114341567)) (lf 1925227) (lf 95667980976156)) (node (node (lf 828759099600830600) (lf 138003206422598) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 7181279307) (lf 9076680881059448520742) (lf 7181279307) (lf 7181279307)) (lf 8523800663) (lf 139648446742556)))) (node (node (node (node (lf 1161938600137375748) (lf 112162400469046) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 90673421238059478307651620) (lf 1062977065811017832) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1663175) (lf 1153022671488221232) (lf 1663175) (lf 1663175)) (lf 206716105818168)) (node (node (lf 13490004101) (lf 1130504670667014152) (lf 13490004101) (lf 13490004101)) (node (lf 99517816152213) (lf 972868788104249352) (lf 99517816152213) (lf 99517816152213)) (node (lf 680011) (lf 1071984269159415912) (lf 680011) (lf 680011)) (lf 3277079)) (node (node (lf 1237015) (lf 1130511268542185492) (lf 1237015) (lf 1237015)) (node (lf 1548467) (lf 972868788506902542) (lf 1548467) (lf 1548467)) (lf 7047258149) (lf 3375457)) (node (node (lf 1315106069726666756) (lf 138003206242352) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 125358017413317) (lf 8707745990788493377558) (lf 125358017413317) (lf 125358017413317)) (lf 1067481769849749676) (lf 98967589650476))) (node (node (node (lf 2483200005) (lf 139654889193596) (lf 2483200005) (lf 2483200005)) (node (lf 1433647) (lf 1130538762238869612) (lf 1433647) (lf 1433647)) (node (lf 15034056904) (lf 1153056756349190192) (lf 15034056904) (lf 15034056904)) (lf 141304224719085)) (node (node (lf 112711552835723) (lf 1130538755527983112) (lf 112711552835723) (lf 112711552835723)) (node (lf 31339772796967) (lf 1153029265873731592) (lf 31339772796967) (lf 31339772796967)) (node (lf 9224371956932425629850) (lf 9003083094431732973676) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3391789)) (node (node (lf 1253401) (lf 882790749182656534) (lf 1253401) (lf 1253401)) (node (lf 4362575917) (lf 1071975468100337678) (lf 4362575917) (lf 4362575917)) (lf 9003074085041038983332) (lf 3375481)) (node (node (lf 12282355879) (lf 1130512370469748792) (lf 12282355879) (lf 12282355879)) (node (lf 1646665) (lf 972878685588095012) (lf 1646665) (lf 1646665)) (lf 7315726385) (lf 138550545711156))) (node (node (node (lf 1543577607) (lf 9371765740242601426990) (lf 1543577607) (lf 1543577607)) (node (lf 8781505959783715618958) (lf 972855593964519432) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 135804250415315) (lf 1153056756886061112) (lf 135804250415315) (lf 135804250415315)) (lf 9445881521099734106334)) (node (node (lf 148437156880390) (lf 1044920335097200652) (lf 148437156880390) (lf 148437156880390)) (node (lf 9076653869361651925142) (lf 9076861008551869251592) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 14832738461) (lf 3408193)) (node (node (lf 119309428007063) (lf 882795697320525860) (lf 119309428007063) (lf 119309428007063)) (node (lf 12684992669) (lf 972874286467776532) (lf 12684992669) (lf 12684992669)) (lf 16577847527) (lf 3383707)) (node (node (lf 15637880999) (lf 1130531062973005892) (lf 15637880999) (lf 15637880999)) (node (lf 128106595147913) (lf 1153051257985663012) (lf 128106595147913) (lf 128106595147913)) (lf 1024117) (lf 98966247473176))) (node (node (node (lf 11208417415) (lf 9371846814931498893376) (lf 11208417415) (lf 11208417415)) (node (lf 12148170899) (lf 6124994647185017716744) (lf 12148170899) (lf 12148170899)) (node (lf 9076798002144061472918) (lf 1153055658179723332) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3219847)) (node (node (lf 1946361877) (lf 118757658837006) (lf 1946361877) (lf 1946361877)) (node (lf 12416639157) (lf 9003074034455920082956) (lf 12416639157) (lf 12416639157)) (lf 17248821469) (lf 3375433)) (node (node (lf 1946329101) (lf 1130512369261789222) (lf 1946329101) (lf 1946329101)) (node (lf 1144019871287656622) (lf 1153052356423565332) (lf 1144019871287656622) (lf 1144019871287656622)) (lf 15906726091) (lf 109961632350236)) (node (node (lf 1044936280432230536) (lf 1130533262130511942) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 1663115) (lf 8781541983078813581350) (lf 1663115) (lf 1663115)) (lf 135805995245751) (lf 112161729380396)))) (node (node (node (node (lf 1138823) (lf 109964048269376) (lf 1138823) (lf 1138823)) (node (lf 130303739125901) (lf 1099005862830047336) (lf 130303739125901) (lf 130303739125901)) (node (lf 1958087) (lf 1153030368069730352) (lf 1958087) (lf 1958087)) (lf 1040507)) (node (node (lf 9597722763) (lf 1130512367248523272) (lf 9597722763) (lf 9597722763)) (node (lf 134702591025317) (lf 8707655911099364409352) (lf 134702591025317) (lf 134702591025317)) (node (lf 1810643) (lf 1071986468182671468) (lf 1810643) (lf 1810643)) (lf 3244321)) (node (node (lf 100615582834835) (lf 138003206012948) (lf 100615582834835) (lf 100615582834835)) (node (lf 1564851) (lf 1153018271159943182) (lf 1564851) (lf 1564851)) (lf 7852564517) (lf 3539297)) (node (node (lf 15369347237) (lf 1062946279485440048) (lf 15369347237) (lf 15369347237)) (node (lf 125358017388676) (lf 1098997066401480726) (lf 125358017388676) (lf 125358017388676)) (lf 1957999) (lf 112161729380396))) (node (node (node (lf 10000343173) (lf 7379508371979579588652) (lf 10000343173) (lf 10000343173)) (node (lf 61026184060943) (lf 1130538762373087342) (lf 61026184060943) (lf 61026184060943)) (node (lf 14430134419) (lf 1153030368606601272) (lf 14430134419) (lf 14430134419)) (lf 9445872513900345131228)) (node (node (lf 112711552966797) (lf 698139315498287116) (lf 112711552966797) (lf 112711552966797)) (node (lf 65424633159703) (lf 9002902895471056437256) (lf 65424633159703) (lf 65424633159703)) (node (lf 8389402717) (lf 1153055660864077932) (lf 8389402717) (lf 8389402717)) (lf 3244337)) (node (node (lf 1677910025) (lf 1044920335768289302) (lf 1677910025) (lf 1677910025)) (node (lf 4094074909) (lf 8781713106670514438158) (lf 4094074909) (lf 4094074909)) (lf 7047274567) (lf 3473785)) (node (node (lf 15503646887) (lf 1130531062167699512) (lf 15503646887) (lf 15503646887)) (node (lf 57729259970569) (lf 8707745998485074772004) (lf 57729259970569) (lf 57729259970569)) (lf 202317388120112) (lf 112162400469046))) (node (node (node (lf 2617368583) (lf 7379562419573154644020) (lf 2617368583) (lf 2617368583)) (node (lf 3288719405) (lf 9076437670186895654920) (lf 3288719405) (lf 3288719405)) (node (lf 135804250415303) (lf 1044953873959944260) (lf 135804250415303) (lf 135804250415303)) (lf 141304359002337)) (node (node (lf 1543675923) (lf 1071941932861472780) (lf 1543675923) (lf 1543675923)) (node (lf 1515577) (lf 1153052355618258952) (lf 1515577) (lf 1515577)) (lf 8523604055) (lf 3522881)) (node (node (lf 119309428007049) (lf 138003206144036) (lf 119309428007049) (lf 119309428007049)) (node (lf 4362592311) (lf 1153022669609173012) (lf 4362592311) (lf 4362592311)) (lf 16577781927) (lf 3539327)) (node (node (lf 15637815461) (lf 1130534361507938372) (lf 15637815461) (lf 15637815461)) (node (lf 128107668906181) (lf 9076590809066900946982) (lf 128107668906181) (lf 128107668906181)) (lf 8389566517) (lf 6715425574329711493144))) (node (node (node (lf 1122313) (lf 9372081002112122585152) (lf 1122313) (lf 1122313)) (node (lf 16308920467) (lf 972859992011096072) (lf 16308920467) (lf 16308920467)) (node (lf 119311441666201) (lf 1071975471858434118) (lf 119311441666201) (lf 119311441666201)) (lf 3547567)) (node (node (lf 99516071190675) (lf 1062934733740933134) (lf 99516071190675) (lf 99516071190675)) (node (lf 12416639129) (lf 6124994650483552600078) (lf 12416639129) (lf 12416639129)) (lf 1594336947366314084) (lf 3391821)) (node (node (lf 990878240020267148) (lf 1062940781927301158) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 141300197744817) (lf 7305658333195195957270) (lf 141300197744817) (lf 141300197744817)) (lf 1941613) (lf 1409068)) (node (node (lf 11611234443) (lf 1130537660177088582) (lf 11611234443) (lf 11611234443)) (node (lf 12249052438445024641036) (lf 1071975469710950438) (lf 12249052438445024641036) (lf 12249052438445024641036)) (lf 1144050111280365782) (lf 105564793733166)))) (node (node (node (node (lf 1089541) (lf 139650862661696) (lf 1089541) (lf 1089541)) (node (lf 130304007577741) (lf 140754334580840) (lf 130304007577741) (lf 130304007577741)) (node (lf 16040681671) (lf 1098997068146311216) (lf 16040681671) (lf 16040681671)) (lf 2056435)) (node (node (lf 7453250302387237781643) (lf 1130531058946473992) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 134702322458773) (lf 8781478916191355863048) (lf 134702322458773) (lf 134702322458773)) (node (lf 1827019) (lf 1108016364713328750) (lf 1827019) (lf 1827019)) (lf 3309861)) (node (node (lf 118209782161559) (lf 1071941933398343700) (lf 118209782161559) (lf 118209782161559)) (node (lf 1466539) (lf 8707745986390446866446) (lf 1466539) (lf 1466539)) (lf 15638241477) (lf 3391851)) (node (node (lf 125906229502117) (lf 1130537658700693552) (lf 125906229502117) (lf 125906229502117)) (node (lf 12027736550504451858438) (lf 9076861016248450646038) (lf 12027736550504451858438) (lf 12027736550504451858438)) (lf 16040943791) (lf 98967723868206))) (node (node (node (lf 11074117765) (lf 7527172396562072010796) (lf 11074117765) (lf 11074117765)) (node (lf 97318524477583) (lf 140754334679156) (lf 97318524477583) (lf 97318524477583)) (node (lf 1531287651155066948) (lf 1098997068683182136) (lf 1531287651155066948) (lf 1531287651155066948)) (lf 9335178535360133824700)) (node (node (lf 918828892453707914) (lf 792718755963994124) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 135802102669479) (lf 1062968268442927112) (lf 135802102669479) (lf 135802102669479)) (lf 761885) (lf 3408183)) (node (node (lf 3825410069) (lf 1130534358420930582) (lf 3825410069) (lf 3825410069)) (node (lf 8389107741) (lf 1153052356020912142) (lf 8389107741) (lf 8389107741)) (lf 7449927719) (lf 3375485)) (node (node (lf 11879637157) (lf 1130537659237564472) (lf 11879637157) (lf 11879637157)) (node (lf 13490512069) (lf 8781541981979301953572) (lf 13490512069) (lf 13490512069)) (lf 16577880275) (lf 112163071557696))) (node (node (node (lf 4765048839) (lf 9372080995515052818484) (lf 4765048839) (lf 4765048839)) (node (lf 11879702701) (lf 6124985639985762959368) (lf 11879702701) (lf 11879702701)) (node (lf 118211661586583) (lf 1108004268743245892) (lf 118211661586583) (lf 118211661586583)) (lf 141304291885280)) (node (node (lf 12013723795) (lf 698140415144149006) (lf 12013723795) (lf 12013723795)) (node (lf 35737953558553) (lf 972868788372684812) (lf 35737953558553) (lf 35737953558553)) (lf 1827031) (lf 3227973)) (node (node (lf 7969822186296669536392) (lf 1098968479434702884) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 8523341879) (lf 8707754996888236507156) (lf 8523341879) (lf 8523341879)) (lf 860233) (lf 100065759117336)) (node (node (lf 12416589961) (lf 1130538759554515012) (lf 12416589961) (lf 12416589961)) (node (lf 14564270217) (lf 7305793449980110340134) (lf 14564270217) (lf 14564270217)) (lf 138554908754100) (lf 7379562404179991855128))) (node (node (node (lf 9740205143286557491204) (lf 698139315229851656) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 64325255864371) (lf 7231862342004387381256) (lf 64325255864371) (lf 64325255864371)) (node (lf 119311374549144) (lf 1153049061244076102) (lf 119311374549144) (lf 119311374549144)) (lf 3293449)) (node (node (lf 99516071190661) (lf 1130537656418992142) (lf 99516071190661) (lf 99516071190661)) (node (lf 12953526425) (lf 8781325797102559870990) (lf 12953526425) (lf 12953526425)) (lf 1925351) (lf 3391829)) (node (node (lf 4362313753) (lf 140754334040102) (lf 4362313753) (lf 4362313753)) (node (lf 9445602264933595545776) (lf 972874286601994262) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 68726792233005) (lf 1572928)) (node (node (lf 1053937981860438154) (lf 138004280311912) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 13758980293) (lf 9003074048749571244070) (lf 13758980293) (lf 13758980293)) (lf 1144050110474928310) (lf 138550143057966))))) (node (node (node (node (node (lf 90117) (lf 138550545711156) (lf 90117) (lf 90117)) (node (lf 59926672416805) (lf 138005085618292) (lf 59926672416805) (lf 59926672416805)) (node (lf 15906480269) (lf 972878686393401392) (lf 15906480269) (lf 15906480269)) (lf 7852597305)) (node (node (lf 13490004103) (lf 792718755695558664) (lf 13490004103) (lf 13490004103)) (node (lf 93091568025198314593337380) (lf 1153011673687425032) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 761931) (lf 1153055658313941062) (lf 761931) (lf 761931)) (lf 3162383)) (node (node (lf 810731505810817156) (lf 828747553519894548) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 417835) (lf 1153011674090078222) (lf 417835) (lf 417835)) (lf 7315726437) (lf 3490135)) (node (node (lf 1351717) (lf 891809493645049904) (lf 1351717) (lf 1351717)) (node (lf 1613893) (lf 9076626829067826954262) (lf 1613893) (lf 1613893)) (lf 139104127393965) (lf 2064508))) (node (node (node (lf 1409392645) (lf 139652339056726) (lf 1409392645) (lf 1409392645)) (node (lf 8707709976289488486540) (lf 1108015258624950299) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1843405) (lf 1153051258790969392) (lf 1843405) (lf 1843405)) (lf 14020088513050675216444)) (node (node (lf 9887797121270128132100) (lf 1098963530357309448) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 9002857884217955877012) (lf 8781532959386884407304) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1728667) (lf 9076861061328427384936) (lf 1728667) (lf 1728667)) (lf 3309863)) (node (node (lf 7896026202252887867526) (lf 792718756635082774) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 2056347) (lf 1153030365788028942) (lf 2056347) (lf 2056347)) (lf 16443547845) (lf 3457393)) (node (node (lf 1324114368627269638) (lf 882806692436803640) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 14430036103) (lf 1153012775078117412) (lf 14430036103) (lf 14430036103)) (lf 7449976937) (lf 105565196386356))) (node (node (node (lf 7231862348606289805445) (lf 7379517380278345973806) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 8781505959783715651750) (lf 5534662808028219293704) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 65426780905495) (lf 1153051259327840312) (lf 65426780905495) (lf 65426780905495)) (lf 14093884496544365527102)) (node (node (lf 148435076464646) (lf 1130512367516958732) (lf 148435076464646) (lf 148435076464646)) (node (lf 135801968320663) (lf 8707908112678497615880) (lf 135801968320663) (lf 135801968320663)) (lf 16980386013) (lf 3522875)) (node (node (lf 119307280507029) (lf 747687708499165220) (lf 119307280507029) (lf 119307280507029)) (node (lf 12685058221) (lf 8707538824106122330132) (lf 12685058221) (lf 12685058221)) (lf 16577798375) (lf 3506557)) (node (node (lf 11879637129) (lf 118760410406980) (lf 11879637129) (lf 11879637129)) (node (lf 13490512009) (lf 1098997067341004836) (lf 13490512009) (lf 13490512009)) (lf 958579) (lf 139651667968076))) (node (node (node (lf 10134610055) (lf 9371846809433940754486) (lf 10134610055) (lf 10134610055)) (node (lf 1466419) (lf 8707529810309797806088) (lf 1466419) (lf 1466419)) (node (lf 8191327264458147414166) (lf 9076861041537218084932) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3162371)) (node (node (lf 15944596496403) (lf 882790748645785614) (lf 15944596496403) (lf 15944596496403)) (node (lf 4362543129) (lf 1098997065730392076) (lf 4362543129) (lf 4362543129)) (lf 15101321433) (lf 3227975)) (node (node (lf 1269907) (lf 882796796832153638) (lf 1269907) (lf 1269907)) (node (lf 12819292335) (lf 1153049057888632852) (lf 12819292335) (lf 12819292335)) (lf 7449976939) (lf 98966515908636)) (node (node (lf 1044936280432230564) (lf 1044943975603830854) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 1679563) (lf 1153029267886997542) (lf 1679563) (lf 1679563)) (lf 8523800631) (lf 7527046286976412385308)))) (node (node (node (node (lf 1106053) (lf 123157516910646) (lf 1106053) (lf 1106053)) (node (lf 90673421238059478307651596) (lf 1130533264412213352) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1958091) (lf 972885283463266352) (lf 1958091) (lf 1958091)) (lf 206716105719864)) (node (node (lf 13490135177) (lf 882790748243132424) (lf 13490135177) (lf 13490135177)) (node (lf 134702322573477) (lf 9002758780282980319240) (lf 134702322573477) (lf 134702322573477)) (node (lf 614427) (lf 1099005866923688040) (lf 614427) (lf 614427)) (lf 3440925)) (node (node (lf 47832447000599) (lf 891797948303196180) (lf 47832447000599) (lf 47832447000599)) (node (lf 1548459) (lf 8707610878401625505806) (lf 1548459) (lf 1548459)) (lf 7315693637) (lf 3408225)) (node (node (lf 1315106070263537668) (lf 1044931880975925296) (lf 1315106070263537668) (lf 1315106070263537668)) (node (lf 112163609419908) (lf 9076680872263355498518) (lf 112163609419908) (lf 112163609419908)) (lf 1135037413930401964) (lf 100067101294636))) (node (node (node (lf 4630683653) (lf 6641611587432091074604) (lf 4630683653) (lf 4630683653)) (node (lf 26941189349415) (lf 140754334613612) (lf 26941189349415) (lf 26941189349415)) (node (lf 1728595) (lf 972885284000137272) (lf 1728595) (lf 1728595)) (lf 141304224719069)) (node (node (lf 95118293049477) (lf 140747891343368) (lf 95118293049477) (lf 95118293049477)) (node (lf 31339772698647) (lf 972886380290555912) (lf 31339772698647) (lf 31339772698647)) (node (lf 1810525) (lf 9076870070726705397868) (lf 1810525) (lf 1810525)) (lf 3440941)) (node (node (lf 1677910037) (lf 891797948437413910) (lf 1677910037) (lf 1677910037)) (node (lf 4362575901) (lf 1098997065864609806) (lf 4362575901) (lf 4362575901)) (lf 1892455) (lf 3408249)) (node (node (lf 11745419399) (lf 118759605100600) (lf 11745419399) (lf 11745419399)) (node (lf 57729259987013) (lf 1153022670682914852) (lf 57729259987013) (lf 57729259987013)) (lf 202317522370664) (lf 139650057355316))) (node (node (node (lf 2617319431) (lf 9371810776238875213870) (lf 2617319431) (lf 2617319431)) (node (lf 8781505959233624260750) (lf 8707502788712033533960) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 119311441748119) (lf 972886384317087812) (lf 119311441748119) (lf 119311441748119)) (lf 9445881521099733975230)) (node (node (lf 11745222795) (lf 1130531059214909452) (lf 11745222795) (lf 11745222795)) (node (lf 9076626847213796245654) (lf 1153051256106614792) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 16980353181) (lf 3440961)) (node (node (lf 101715094446217) (lf 891802896575283236) (lf 101715094446217) (lf 101715094446217)) (node (lf 16980091053) (lf 1153018271562596372) (lf 16980091053) (lf 16980091053)) (lf 16040911047) (lf 3408255)) (node (node (lf 15637733513) (lf 1062957274601717828) (lf 15637733513) (lf 15637733513)) (node (lf 14564270277) (lf 1153052357497307172) (lf 14564270277) (lf 14564270277)) (lf 8389566517) (lf 112160387203096))) (node (node (node (lf 13355901063) (lf 9298077853035035983936) (lf 13355901063) (lf 13355901063)) (node (lf 16308936883) (lf 6789077433839769534472) (lf 16308936883) (lf 16308936883)) (node (lf 9076798001593970114710) (lf 1153056757691367492) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3449251)) (node (node (lf 3556974613) (lf 138003205963790) (lf 3556974613) (lf 3556974613)) (node (lf 101717107974297) (lf 9076861010750892507148) (lf 101717107974297) (lf 101717107974297)) (lf 17248821465) (lf 3408201)) (node (node (lf 33537050976269) (lf 138003206160422) (lf 33537050976269) (lf 33537050976269)) (node (lf 1581121) (lf 972867689532129302) (lf 1581121) (lf 1581121)) (lf 15906726059) (lf 112160655638556)) (node (node (lf 1044936280432214152) (lf 1071965573368102982) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 1679437) (lf 1153030367398641702) (lf 1679437) (lf 1679437)) (lf 140204310323415) (lf 138550008840236)))) (node (node (node (node (lf 1204359) (lf 112163071557696) (lf 1204359) (lf 1204359)) (node (lf 97318390243469) (lf 1130537662458789992) (lf 97318390243469) (lf 97318390243469)) (node (lf 1630351) (lf 1044953872617766960) (lf 1630351) (lf 1630351)) (lf 1007723)) (node (node (lf 11476770955) (lf 118757658787848) (lf 11476770955) (lf 11476770955)) (node (lf 134702591025301) (lf 1153018270757289992) (lf 134702591025301) (lf 134702591025301)) (node (lf 2056413) (lf 1099008065946943596) (lf 2056413) (lf 2056413)) (lf 3178789)) (node (node (lf 118207768879251) (lf 1044920335634071572) (lf 118207768879251) (lf 118207768879251)) (node (lf 1564843) (lf 972878684111699982) (lf 1564843) (lf 1564843)) (lf 6778560549) (lf 3162467)) (node (node (lf 12148056197) (lf 1071953478740197424) (lf 12148056197) (lf 12148056197)) (node (lf 1630279) (lf 1108004265656238102) (lf 1630279) (lf 1630279)) (lf 8523735087) (lf 123156845821996))) (node (node (node (lf 11074084997) (lf 7527082324569524437036) (lf 11074084997) (lf 11074084997)) (node (lf 25841409253391) (lf 140753461534830) (lf 25841409253391) (lf 25841409253391)) (node (lf 16309182611) (lf 1044953873154637880) (lf 16309182611) (lf 16309182611)) (lf 9445872513900345131196)) (node (node (lf 774704907278172292) (lf 698140415009931276) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 93696104730989123407855654) (lf 9076689871766028861448) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 6510321693) (lf 1153056760375722092) (lf 6510321693) (lf 6510321693)) (lf 3391797)) (node (node (lf 3825410071) (lf 1130531059885998102) (lf 3825410071) (lf 3825410071)) (node (lf 8389107765) (lf 9003074035555431710734) (lf 8389107765) (lf 8389107765)) (lf 7047274535) (lf 3506553)) (node (node (lf 15503515783) (lf 1062950677531951160) (lf 15503515783) (lf 15503515783)) (node (lf 1477237857281687620) (lf 1153029267752779812) (lf 1477237857281687620) (lf 1477237857281687620)) (lf 16577896691) (lf 138550679928886))) (node (node (node (lf 4764852231) (lf 7527136372163099492404) (lf 4764852231) (lf 4764852231)) (node (lf 4362477615) (lf 1152999579059339272) (lf 4362477615) (lf 4362477615)) (node (lf 119311441649815) (lf 1062968272469459012) (lf 119311441649815) (lf 119311441649815)) (lf 141304359002305)) (node (node (lf 10134659219) (lf 1098963530625744908) (lf 10134659219) (lf 10134659219)) (node (lf 35737953558581) (lf 1153055654153191432) (lf 35737953558581) (lf 35737953558581)) (lf 15101321431) (lf 3547567)) (node (node (lf 828746454143238280) (lf 1044925283906158628) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 4362592303) (lf 972885281584218132) (lf 4362592303) (lf 4362592303)) (lf 15503777959) (lf 85772107743256)) (node (node (lf 12416491657) (lf 1098986071620747332) (lf 12416491657) (lf 12416491657)) (node (lf 119310502109321) (lf 1153018272770555942) (lf 119310502109321) (lf 119310502109321)) (lf 139104664576181) (lf 7084360455804573614104))) (node (node (node (lf 40133852209159) (lf 9372081008709192351820) (lf 40133852209159) (lf 40133852209159)) (node (lf 1089971177462849682) (lf 8707538817509052563464) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 123709622395033) (lf 1098997069622706246) (lf 123709622395033) (lf 123709622395033)) (lf 3178761)) (node (node (lf 99516339626131) (lf 1071941932995690510) (lf 99516339626131) (lf 99516339626131)) (node (lf 12953526453) (lf 7231799294908138962958) (lf 12953526453) (lf 12953526453)) (lf 1892581) (lf 3457357)) (node (node (lf 990895282651873428) (lf 1071947981182058534) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 141300197728433) (lf 972868789043773462) (lf 141300197728433) (lf 141300197728433)) (lf 8389501005) (lf 1425454)) (node (node (lf 15772000427) (lf 1130538759688732742) (lf 15772000427) (lf 15772000427)) (node (lf 12249124496039062568972) (lf 1098997067475222566) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 1144050111280365750) (lf 109962840309806)))) (node (node (node (node (lf 872488965) (lf 138551887888456) (lf 872488965) (lf 872488965)) (node (lf 130303739076749) (lf 1071986464089030764) (lf 130303739076749) (lf 130303739076749)) (node (lf 16040845511) (lf 1108004267401068592) (lf 16040845511) (lf 16040845511)) (lf 2056427)) (node (node (lf 1155085) (lf 1062934733338279944) (lf 1155085) (lf 1155085)) (node (lf 6936804533563976614036) (lf 1153022668803866632) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 2056415) (lf 140753462034542) (lf 2056415) (lf 2056415)) (lf 3162407)) (node (node (lf 118209782145159) (lf 1098963531162615828) (lf 118209782145159) (lf 118209782145159)) (node (lf 1466523) (lf 8781532962685419290638) (lf 1466523) (lf 1466523)) (lf 15638241445) (lf 3285391)) (node (node (lf 1026919682631049348) (lf 1107982275759226928) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 1468229559387742214) (lf 1153052356557783062) (lf 1468229559387742214) (lf 1468229559387742214)) (lf 140203773452463) (lf 100067235512366))) (node (node (node (lf 13221601413) (lf 9298077842039919706156) (lf 13221601413) (lf 13221601413)) (node (lf 131403519221927) (lf 140754334695542) (lf 131403519221927) (lf 131403519221927)) (node (lf 1531274456344330260) (lf 1108004267937939512) (lf 1531274456344330260) (lf 1531274456344330260)) (lf 2089087)) (node (node (lf 7527046286980775231620) (lf 828747552983023628) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 135802102669463) (lf 1071975467697684488) (lf 135802102669463) (lf 135802102669463)) (lf 8389369933) (lf 3424567)) (node (node (lf 31337759285257) (lf 1130537656955863062) (lf 31337759285257) (lf 31337759285257)) (node (lf 12953559221) (lf 1153055654555844622) (lf 12953559221) (lf 12953559221)) (lf 7986798663) (lf 3391869)) (node (node (lf 12416508069) (lf 1130538758749208632) (lf 12416508069) (lf 12416508069)) (node (lf 119310502125765) (lf 9002902910864219226148) (lf 119310502125765) (lf 119310502125765)) (lf 16577880243) (lf 138551351017536))) (node (node (node (lf 9597689991) (lf 7379562420672666271798) (lf 9597689991) (lf 9597689991)) (node (lf 106114751783085) (lf 6789068426640514777096) (lf 106114751783085) (lf 106114751783085)) (node (lf 135804116164759) (lf 140751985475652) (lf 135804116164759) (lf 135804116164759)) (lf 141304291885248)) (node (node (lf 14161207443) (lf 738675560569667598) (lf 14161207443) (lf 14161207443)) (node (lf 4362543159) (lf 972874285930905612) (lf 4362543159) (lf 4362543159)) (lf 17114587351) (lf 3293509)) (node (node (lf 972878684850667656) (lf 140754334023716) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 8523341871) (lf 1153030366190682132) (lf 8523341871) (lf 8523341871)) (lf 15638257865) (lf 105563317338136)) (node (node (lf 15637881009) (lf 140750642962500) (lf 15637881009) (lf 15637881009)) (node (lf 15638012041) (lf 972885282792177702) (lf 15638012041) (lf 15638012041)) (lf 134706416615604) (lf 9371909843336049639448))) (node (node (node (lf 1188989885655097350) (lf 698140414741495816) (lf 1188989885655097350) (lf 1188989885655097350)) (node (lf 31339638464533) (lf 7305649318299359805448) (lf 31339638464533) (lf 31339638464533)) (node (lf 1008925627905540248) (lf 9003074066341757288518) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 3326217)) (node (node (lf 99516339626117) (lf 140754333843470) (lf 99516339626117) (lf 99516339626117)) (node (lf 864792845495992472) (lf 1153003977508569102) (lf 864792845495992472) (lf 864792845495992472)) (lf 1990887) (lf 3424597)) (node (node (lf 6509797401) (lf 828759098861748272) (lf 6509797401) (lf 6509797401)) (node (lf 1153027620231151800) (lf 9076590800270807924758) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 139104127639725) (lf 1638472)) (node (node (lf 1417261) (lf 129756868862060) (lf 1417261) (lf 1417261)) (node (lf 13758980237) (lf 9076861025044543668262) (lf 13758980237) (lf 13758980237)) (lf 9372058511608756486326) (lf 139649654702126))))) (node (node (node (node (node (lf 155653) (lf 139650057355316) (lf 155653) (lf 155653)) (node (lf 59926672416781) (lf 138005219836022) (lf 59926672416781) (lf 59926672416781)) (node (lf 130305886822541) (lf 8781478938181588418608) (lf 130305886822541) (lf 130305886822541)) (lf 206716105818216)) (node (node (lf 10268778629) (lf 1130500272620437512) (lf 10268778629) (lf 10268778629)) (node (lf 93091568025198314593337364) (lf 7231871349203642138632) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 778323) (lf 1153056757825585222) (lf 778323) (lf 778323)) (lf 3244303)) (node (node (lf 810733704834072708) (lf 1130504671472320532) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 94905178124558540946620442) (lf 7231871352502177021966) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (lf 7852597349) (lf 3359067)) (node (node (lf 1315079681447600132) (lf 1130512369932877872) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 5167980613) (lf 1153022669743390742) (lf 5167980613) (lf 5167980613)) (lf 1135037413930598604) (lf 2080894))) (node (node (node (lf 2483134469) (lf 138553498501216) (lf 2483134469) (lf 2483134469)) (node (lf 8707709974640019669132) (lf 1108015261108060268) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1843401) (lf 1153052358302613552) (lf 1843401) (lf 1843401)) (lf 14020088513050138345532)) (node (node (lf 95118293049483) (lf 1130537656016338952) (lf 95118293049483) (lf 95118293049483)) (node (lf 9002857885867424645268) (lf 9002893888271801679880) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 2056395) (lf 1153051262549065832) (lf 2056395) (lf 2056395)) (lf 3326247)) (node (node (lf 963870386017198214) (lf 1130500273559961622) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 9224227824150015983770) (lf 1044953870336065550) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 16443547813) (lf 3482023)) (node (node (lf 1324114369164140550) (lf 1130511270958104632) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 15503777927) (lf 972874287541518372) (lf 15503777927) (lf 15503777927)) (lf 7449976881) (lf 109963242962996))) (node (node (node (lf 1105927) (lf 7527091332868290822190) (lf 1105927) (lf 1105927)) (node (lf 8781442908838841073806) (lf 7231763262812585050120) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 12618104422856248672278) (lf 1153052358839484472) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 141304358953199)) (node (node (lf 1215997189164187654) (lf 118757658820620) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 7010591510958326464662) (lf 1153049057083326472) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 15101304989) (lf 3350935)) (node (node (lf 101715094462601) (lf 792723704772952100) (lf 101715094462601) (lf 101715094462601)) (node (lf 12685058205) (lf 1153003977911222292) (lf 12685058205) (lf 12685058205)) (lf 15638257863) (lf 3539325)) (node (node (lf 15637815463) (lf 138003206406212) (lf 15637815463) (lf 15637815463)) (node (lf 128107668906183) (lf 1108004266595762212) (lf 128107668906183) (lf 128107668906183)) (lf 7852679221) (lf 85772107743256))) (node (node (node (lf 11208351879) (lf 9371909859828724056118) (lf 11208351879) (lf 11208351879)) (node (lf 3691421747) (lf 8781316786604770230280) (lf 3691421747) (lf 3691421747)) (node (lf 9076798002144061571222) (lf 1153051260133146692) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3187075)) (node (node (lf 29139004465171) (lf 891797947900542990) (lf 29139004465171) (lf 29139004465171)) (node (lf 11511056563710617616408) (lf 1108004264985149452) (lf 11511056563710617616408) (lf 11511056563710617616408)) (lf 17248821471) (lf 3293511)) (node (node (lf 1269899) (lf 1130511269750145062) (lf 1269899) (lf 1269899)) (node (lf 17114325175) (lf 9003074038853966594068) (lf 17114325175) (lf 17114325175)) (lf 109412288176133265261412394) (lf 100066027552796)) (node (node (lf 1044931881714614408) (lf 1130531063107223622) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 15772262603) (lf 972886382303821862) (lf 15772262603) (lf 15772262603)) (lf 7986667575) (lf 95669054717996)))) (node (node (node (node (lf 1138821) (lf 138550679928886) (lf 1138821) (lf 1138821)) (node (lf 97318390292621) (lf 1071984265065775208) (lf 97318390292621) (lf 97318390292621)) (node (lf 1663119) (lf 1153029268558086192) (lf 1663119) (lf 1663119)) (lf 206715971502136)) (node (node (lf 900803497552822404) (lf 1130511267736879112) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 103916265447573) (lf 1153012773199069192) (lf 103916265447573) (lf 103916265447573)) (node (lf 104576584825608356753915930) (lf 1108013066178445416) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3490077)) (node (node (lf 10256777027746147745798) (lf 1130512368053829652) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1548443) (lf 1153012773601722382) (lf 1548443) (lf 1548443)) (lf 7315693605) (lf 3490145)) (node (node (lf 12148121765) (lf 1130531061630828592) (lf 12148121765) (lf 12148121765)) (node (lf 1026932878649892996) (lf 1153029266813255702) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 9298226494919463764140) (lf 105564659515436))) (node (node (node (lf 4630814725) (lf 7084333445201925619756) (lf 4630814725) (lf 4630814725)) (node (lf 26941189316623) (lf 1099009161364930670) (lf 26941189316623) (lf 26941189316623)) (node (lf 712787) (lf 1153029269094957112) (lf 712787) (lf 712787)) (lf 141304224719037)) (node (node (lf 112710479093893) (lf 140754333794312) (lf 112710479093893) (lf 112710479093893)) (node (lf 65424767508519) (lf 8707754990291166740488) (lf 65424767508519) (lf 65424767508519)) (node (lf 794717) (lf 1153052362329145452) (lf 794717) (lf 794717)) (lf 3457325)) (node (node (lf 13745439023113) (lf 1130512368188047382) (lf 13745439023113) (lf 13745439023113)) (node (lf 8389140541) (lf 1108004265119367182) (lf 8389140541) (lf 8389140541)) (lf 7449944167) (lf 3424633)) (node (node (lf 15503581351) (lf 138003206307896) (lf 15503581351) (lf 15503581351)) (node (lf 40136939708425) (lf 7305793448880598712356) (lf 40136939708425) (lf 40136939708425)) (lf 202317522370608) (lf 105565330604086))) (node (node (node (lf 4764803079) (lf 7084369478396991160372) (lf 4764803079) (lf 4764803079)) (node (lf 1450033) (lf 8781289765007005958152) (lf 1450033) (lf 1450033)) (node (lf 122610110881991) (lf 8707755023276515573828) (lf 122610110881991) (lf 122610110881991)) (lf 9445881521099197104318)) (node (node (lf 11745222791) (lf 1062934733606715404) (lf 11745222791) (lf 11745222791)) (node (lf 9076653869361651826838) (lf 9003083039456151584776) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 6510338135) (lf 3473729)) (node (node (lf 119307280490633) (lf 1130512369127571492) (lf 119307280490633) (lf 119307280490633)) (node (lf 16980091037) (lf 972878684514353172) (lf 16980091037) (lf 16980091037)) (lf 16040911015) (lf 3441023)) (node (node (lf 12416589989) (lf 1130533261996294212) (lf 12416589989) (lf 12416589989)) (node (lf 15638012101) (lf 6789194543922755797030) (lf 15638012101) (lf 15638012101)) (lf 7852564533) (lf 138548666662936))) (node (node (node (lf 13356032135) (lf 9298167925027583557696) (lf 13356032135) (lf 13356032135)) (node (lf 12282388627) (lf 7231799291609604079624) (lf 12282388627) (lf 12282388627)) (node (lf 123709622509769) (lf 1044953874094161990) (lf 123709622509769) (lf 123709622509769)) (lf 3482023)) (node (node (lf 3557007381) (lf 1044920335231418382) (lf 3557007381) (lf 3557007381)) (node (lf 12953526455) (lf 1153051256375050252) (lf 12953526455) (lf 12953526455)) (lf 1153045214564942040) (lf 3424585)) (node (node (lf 85837127663780156267462668) (lf 1044926383417786406) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4362543153) (lf 6494001593950499291158) (lf 4362543153) (lf 4362543153)) (lf 16040943787) (lf 138548935098396)) (node (node (lf 3154485291) (lf 1130534361642156102) (lf 3154485291) (lf 3154485291)) (node (lf 59928551710789) (lf 1044953871946678310) (lf 59928551710789) (lf 59928551710789)) (lf 140204310192311) (lf 139649520484396)))) (node (node (node (node (lf 1204363) (lf 123158187999296) (lf 1204363) (lf 1204363)) (node (lf 130304007577765) (lf 1108013062084804712) (lf 130304007577765) (lf 130304007577765)) (node (lf 1958111) (lf 1062968271127281712) (lf 1958111) (lf 1958111)) (lf 2072827)) (node (node (lf 13624254603) (lf 138003205914632) (lf 13624254603) (lf 13624254603)) (node (lf 103915996881045) (lf 972878683709046792) (lf 103915996881045) (lf 103915996881045)) (node (lf 1810587) (lf 1108015265201700972) (lf 1810587) (lf 1810587)) (lf 3195173)) (node (node (lf 100615582834823) (lf 1130531059751780372) (lf 100615582834823) (lf 100615582834823)) (node (lf 1564827) (lf 1153022669206519822) (lf 1564827) (lf 1564827)) (lf 15906709733) (lf 3309923)) (node (node (lf 15369412773) (lf 1098975073886666779) (lf 15369412773) (lf 15369412773)) (node (lf 1468220762355195910) (lf 140751985098774) (lf 1468220762355195910) (lf 1468220762355195910)) (lf 17114718443) (lf 138550008840236))) (node (node (node (lf 13221568645) (lf 9297969755648862617644) (lf 13221568645) (lf 13221568645)) (node (lf 34637770711055) (lf 140754334629998) (lf 34637770711055) (lf 34637770711055)) (node (lf 133055269986450) (lf 1062968271664152632) (lf 133055269986450) (lf 133055269986450)) (lf 9445872513900345000124)) (node (node (lf 918820095354028164) (lf 738675560435449868) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 93696104730989123407855638) (lf 1153030365385375752) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 761933) (lf 1153055660998295662) (lf 761933) (lf 761933)) (lf 3424565)) (node (node (lf 31337759301641) (lf 1062934734277804054) (lf 31337759301641) (lf 31337759301641)) (node (lf 4094009373) (lf 9076861011850404134926) (lf 4094009373) (lf 4094009373)) (lf 7986864231) (lf 3187075)) (node (node (lf 100617059360903) (lf 1130533261190987832) (lf 100617059360903) (lf 100617059360903)) (node (lf 1477237857281687560) (lf 972886382169604132) (lf 1477237857281687560) (lf 1477237857281687560)) (lf 16443662547) (lf 139650191573046))) (node (node (node (lf 2617434119) (lf 9298023803242437673012) (lf 2617434119) (lf 2617434119)) (node (lf 4362477613) (lf 5534689829625983565832) (lf 4362477613) (lf 4362477613)) (node (lf 135804250415255) (lf 1071975471724216388) (lf 135804250415255) (lf 135804250415255)) (lf 141304358772929)) (node (node (lf 12013707411) (lf 140747891376140) (lf 12013707411) (lf 12013707411)) (node (lf 31339772813337) (lf 1153056753664835592) (lf 31339772813337) (lf 31339772813337)) (lf 1843423) (lf 3178821)) (node (node (lf 972861642219094152) (lf 1062939682415673380) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 8523358271) (lf 1153029266679037972) (lf 8523358271) (lf 8523358271)) (lf 9076870068535266164902) (lf 1245208)) (node (node (lf 15637880997) (lf 1130537660042870852) (lf 15637880997) (lf 15637880997)) (node (lf 128106595131529) (lf 972878685722312742) (lf 128106595131529) (lf 128106595131529)) (lf 138554908754148) (lf 7084369463003828371480))) (node (node (node (lf 1188963496369373188) (lf 698134917183275016) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 1482805) (lf 8781325793804024987656) (lf 1482805) (lf 1482805)) (node (lf 123159866687688) (lf 1108004268877463622) (lf 123159866687688) (lf 123159866687688)) (lf 3211529)) (node (node (lf 86321931657349) (lf 1130534357884059662) (lf 86321931657349) (lf 86321931657349)) (node (lf 106115288703129) (lf 7305586271203111387150) (lf 106115288703129) (lf 106115288703129)) (lf 1925349) (lf 3490125)) (node (node (lf 990895282651873420) (lf 1130534359494672422) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 141300197695665) (lf 1153012774138593302) (lf 141300197695665) (lf 141300197695665)) (lf 8389500973) (lf 1474612)) (node (node (lf 11745452171) (lf 140754334302278) (lf 11745452171) (lf 11745452171)) (node (lf 12249124504285601153036) (lf 1108004266729979942) (lf 12249124504285601153036) (lf 12249124504285601153036)) (lf 1144050111280234678) (lf 112161863598126)))) (node (node (node (node (lf 1409359877) (lf 117661435084876) (lf 1409359877) (lf 1409359877)) (node (lf 6936768500368374268044) (lf 1130534364192292972) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 16040648847) (lf 140751985311792) (lf 16040648847) (lf 16040648847)) (lf 2072701)) (node (node (lf 42334217805837) (lf 1130533257969762312) (lf 42334217805837) (lf 42334217805837)) (node (lf 9002857885867424759972) (lf 7305793433487435923464) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1826971) (lf 1108019663248212084) (lf 1826971) (lf 1826971)) (lf 3211559)) (node (node (lf 819738705199775878) (lf 140754333892628) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 2056371) (lf 1153029266276384782) (lf 2056371) (lf 2056371)) (lf 16443613413) (lf 3375473)) (node (node (lf 1368103) (lf 1130538758212337712) (lf 1368103) (lf 1368103)) (node (lf 14430052551) (lf 1153056754604359702) (lf 14430052551) (lf 14430052551)) (lf 16040911023) (lf 105564793733166))) (node (node (node (lf 11074183301) (lf 9371864818334892130348) (lf 11074183301) (lf 11074183301)) (node (lf 105015105872015) (lf 972854494452875272) (lf 105015105872015) (lf 105015105872015)) (node (lf 1531287651155066900) (lf 140751985377336) (lf 1531287651155066900) (lf 1531287651155066900)) (lf 14093884496544902529118)) (node (node (lf 918828892453707908) (lf 1130504670935449612) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 135801968418983) (lf 1098997065461956616) (lf 135801968418983) (lf 135801968418983)) (lf 6241755165) (lf 3277113)) (node (node (lf 3825410057) (lf 1130538756467507222) (lf 3825410057) (lf 3825410057)) (node (lf 12953559213) (lf 1153056754067488782) (lf 12953559213) (lf 12953559213)) (lf 7986798631) (lf 3416479)) (node (node (lf 11208532105) (lf 140754334187576) (lf 11208532105) (lf 11208532105)) (node (lf 128106595147973) (lf 1153030367264423972) (lf 128106595147973) (lf 128106595147973)) (lf 16309182643) (lf 139650862661696))) (node (node (node (lf 10134560903) (lf 9298023804341949300790) (lf 10134560903) (lf 10134560903)) (node (lf 12953460911) (lf 7231790284410349322248) (lf 12953460911) (lf 12953460911)) (node (lf 135804653068487) (lf 8707908145663846449220) (lf 135804653068487) (lf 135804653068487)) (lf 1157564759124213952)) (node (node (lf 14161436819) (lf 747682759824424974) (lf 14161436819) (lf 14161436819)) (node (lf 3825655833) (lf 1153018271025725452) (lf 3825655833) (lf 3825655833)) (lf 2089183) (lf 3342661)) (node (node (lf 972878684850651272) (lf 792724804284579878) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 12953575607) (lf 1062968269248233492) (lf 12953575607) (lf 12953575607)) (lf 15638241481) (lf 1277980)) (node (node (lf 15637815433) (lf 140754334285892) (lf 15637815433) (lf 15637815433)) (node (lf 128107668906121) (lf 8707745999584586399782) (lf 128107668906121) (lf 128107668906121)) (lf 138554908639412) (lf 94568469331996))) (node (node (node (lf 1188989885655097348) (lf 738675560167014408) (lf 1188989885655097348) (lf 1188989885655097348)) (node (lf 64325255864357) (lf 972867688592605192) (lf 64325255864357) (lf 64325255864357)) (node (lf 123159866572952) (lf 9076861042636729712710) (lf 123159866572952) (lf 123159866572952)) (lf 3178765)) (node (node (lf 6641530511650192507012) (lf 738675560972320788) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 499739) (lf 6125057700878335901710) (lf 499739) (lf 499739)) (lf 1990891) (lf 3473749)) (node (node (lf 6510092317) (lf 1130504673351368752) (lf 6510092317) (lf 6510092317)) (node (lf 1153027620231151792) (lf 1153018271696814102) (lf 1153027620231151792) (lf 1153027620231151792)) (lf 130307900154029) (lf 1671244)) (node (node (lf 26941055131685) (lf 138004548747372) (lf 26941055131685) (lf 26941055131685)) (node (lf 14832738501) (lf 1153051258119880742) (lf 14832738501) (lf 14832738501)) (lf 7986913385) (lf 105565196386356))))) (node (node (node (node (node (lf 90119) (lf 105565330604086) (lf 90119) (lf 90119)) (node (lf 59926403915789) (lf 17181925592) (lf 59926403915789) (lf 59926403915789)) (node (lf 8707854107422429315212) (lf 9076626843361478115376) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 1693418338862825528)) (node (node (lf 110511187370117) (lf 828747552714588168) (lf 110511187370117) (lf 110511187370117)) (node (lf 101716973740181) (lf 7305658325498614562824) (lf 101716973740181) (lf 101716973740181)) (node (lf 778315) (lf 1062977069904658536) (lf 778315) (lf 778315)) (lf 3162391)) (node (node (lf 810733705035423876) (lf 882790749048438804) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 1564861) (lf 7305658328797149446158) (lf 1564861) (lf 1564861)) (lf 7047258181) (lf 3318163)) (node (node (lf 1315106070263595045) (lf 118759068229680) (lf 1315106070263595045) (lf 1315106070263595045)) (node (lf 11953940561512800755716) (lf 972885281718435862) (lf 11953940561512800755716) (lf 11953940561512800755716)) (lf 1135037413930598572) (lf 95669054717996))) (node (node (node (lf 4630618117) (lf 139653010145376) (lf 4630618117) (lf 4630618117)) (node (lf 8707709976289488437388) (lf 1108015258960576620) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 15101173961) (lf 1153055656837546032) (lf 15101173961) (lf 15101173961)) (lf 114852565098911132447113276)) (node (node (lf 112710479093899) (lf 1107970729612066824) (lf 112710479093899) (lf 112710479093899)) (node (lf 1499191) (lf 9076680864566774104072) (lf 1499191) (lf 1499191)) (node (lf 1663131) (lf 1153056760107286632) (lf 1663131) (lf 1663131)) (lf 3375405)) (node (node (lf 963870385950048390) (lf 1130504671606538262) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4362575925) (lf 1062968268845580302) (lf 4362575925) (lf 4362575925)) (lf 15369543845) (lf 3252619)) (node (node (lf 10847144912193109417990) (lf 891813891691561016) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1035945575462789254) (lf 1153018272636338212) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 7449944113) (lf 112162266251316))) (node (node (node (lf 1006706695) (lf 7896026214343152943150) (lf 1006706695) (lf 1006706695)) (node (lf 8781505959783715651726) (lf 7305550239107557474312) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 119311441748167) (lf 1153055657374416952) (lf 119311441748167) (lf 119311441748167)) (lf 141304358953151)) (node (node (lf 148437156880394) (lf 138003205947404) (lf 148437156880394) (lf 148437156880394)) (node (lf 9076653869361651925158) (lf 9003074032256896827400) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 16980353229) (lf 3375425)) (node (node (lf 119307280507017) (lf 828752501791981604) (lf 119307280507017) (lf 119307280507017)) (node (lf 16980091061) (lf 8707601874500905631764) (lf 16980091061) (lf 16980091061)) (lf 15638257831) (lf 3359103)) (node (node (lf 12416508041) (lf 1044942876092203076) (lf 12416508041) (lf 12416508041)) (node (lf 119310502125705) (lf 9076861023945032040484) (lf 119310502125705) (lf 119310502125705)) (lf 8389566579) (lf 7379400274593406222360))) (node (node (node (lf 13355835527) (lf 9298059838636526469184) (lf 13355835527) (lf 13355835527)) (node (lf 12282405043) (lf 1153002877594271752) (lf 12282405043) (lf 12282405043)) (node (lf 9076770979996205891734) (lf 1153052359644790852) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3195139)) (node (node (lf 1946329107) (lf 1130512367651176462) (lf 1946329107) (lf 1946329107)) (node (lf 106115288719541) (lf 8781713105571002810380) (lf 106115288719541) (lf 106115288719541)) (lf 15101305049) (lf 3342663)) (node (node (lf 1286173) (lf 891803996086911014) (lf 1286173) (lf 1286173)) (node (lf 17114325167) (lf 9076861015148939018260) (lf 17114325167) (lf 17114325167)) (lf 16040960235) (lf 105563585773596)) (node (node (lf 1044936279761125512) (lf 1062958374113345606) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 13758980235) (lf 8707755006783841157158) (lf 13758980235) (lf 13758980235)) (lf 69826975031351) (lf 98967589650476)))) (node (node (node (node (lf 1204357) (lf 139650191573046) (lf 1204357) (lf 1204357)) (node (lf 95119232770189) (lf 1130534363923857512) (lf 95119232770189) (lf 95119232770189)) (node (lf 1827015) (lf 972886382974910512) (lf 1827015) (lf 1827015)) (lf 1024123)) (node (node (lf 1006739467) (lf 891797947497889800) (lf 1006739467) (lf 1006739467)) (node (lf 101716973625493) (lf 972874285662470152) (lf 101716973625493) (lf 101716973625493)) (node (lf 1827037) (lf 140753059381352) (lf 1827037) (lf 1827037)) (lf 3522845)) (node (node (lf 84023517546404981246148614) (lf 118757658886164) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 2056381) (lf 972874286065123342) (lf 2056381) (lf 2056381)) (lf 7852564549) (lf 3514795)) (node (node (lf 11611185285) (lf 1062946276330831899) (lf 11611185285) (lf 11611185285)) (node (lf 125357748953220) (lf 1153030366324899862) (lf 125357748953220) (lf 125357748953220)) (lf 1135037413527748780) (lf 109962706092076))) (node (node (node (lf 9463472261) (lf 7527055302971760164908) (lf 9463472261) (lf 9463472261)) (node (lf 61026184060967) (lf 1130537662861443182) (lf 61026184060967) (lf 61026184060967)) (node (lf 16309215443) (lf 972886383511781432) (lf 16309215443) (lf 16309215443)) (lf 141304224653501)) (node (node (lf 112711552835717) (lf 698136016963354636) (lf 112711552835717) (lf 112711552835717)) (node (lf 65424767508503) (lf 8781541966586139164680) (lf 65424767508503) (lf 65424767508503)) (node (lf 6510321741) (lf 9076897092324469669996) (lf 6510321741) (lf 6510321741)) (lf 3506477)) (node (node (lf 31337759301653) (lf 138003206029334) (lf 31337759301653) (lf 31337759301653)) (node (lf 4094074925) (lf 140751985033230) (lf 4094074925) (lf 4094074925)) (lf 7986815079) (lf 3449251)) (node (node (lf 12282290311) (lf 1044936279022436408) (lf 12282290311) (lf 12282290311)) (node (lf 57729259986953) (lf 972885282657959972) (lf 57729259986953) (lf 57729259986953)) (lf 202317522337840) (lf 109963377180726))) (node (node (node (lf 1543626759) (lf 7379517383576880857140) (lf 1543626759) (lf 1543626759)) (node (lf 35737416622125) (lf 9002650693891923230728) (lf 35737416622125) (lf 35737416622125)) (node (lf 122610110881943) (lf 1153030369411907652) (lf 122610110881943) (lf 122610110881943)) (lf 9408965512754617893054)) (node (node (lf 95667109314694) (lf 1062926486128656396) (lf 95667109314694) (lf 95667109314694)) (node (lf 9076653868811560468630) (lf 9076870015751124008968) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 8523620447) (lf 3506497)) (node (node (lf 119309428007061) (lf 118758262923300) (lf 119309428007061) (lf 119309428007061)) (node (lf 1564735) (lf 8707691946493453205524) (lf 1564735) (lf 1564735)) (lf 16577781959) (lf 3506559)) (node (node (lf 11879620745) (lf 1071964473856475204) (lf 11879620745) (lf 11879620745)) (node (lf 13490495625) (lf 972874287675736102) (lf 13490495625) (lf 13490495625)) (lf 958517) (lf 139648178307096))) (node (node (node (lf 7305658333200028598407) (lf 9371954901322555981888) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 16308953267) (lf 7305586267904576503816) (lf 16308953267) (lf 16308953267)) (node (lf 123709622509721) (lf 1062968272603676742) (lf 123709622509721) (lf 123709622509721)) (lf 3514795)) (node (node (lf 86321931657363) (lf 1130531059349127182) (lf 86321931657363) (lf 86321931657363)) (node (lf 106115288719513) (lf 1153052355886694412) (lf 106115288719513) (lf 106115288719513)) (lf 843877) (lf 3457353)) (node (node (lf 846763051944411276) (lf 1130531060959739942) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 11806208975238779568176) (lf 7231871356900223533078) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 9224444023324234301610) (lf 139648446742556)) (node (node (lf 11745468587) (lf 1098987171132375110) (lf 11745468587) (lf 11745468587)) (node (lf 59928551661581) (lf 1062968270456193062) (lf 59928551661581) (lf 59928551661581)) (lf 135805189939383) (lf 100067235512366)))) (node (node (node (node (lf 80273610948740) (lf 138551351017536) (lf 80273610948740) (lf 80273610948740)) (node (lf 103915728511117) (lf 1130538761970434152) (lf 103915728511117) (lf 103915728511117)) (node (lf 1958031) (lf 1071975470382039088) (lf 1958031) (lf 1958031)) (lf 2089211)) (node (node (lf 11476787339) (lf 1044920334828765192) (lf 11476787339) (lf 11476787339)) (node (lf 134702859460757) (lf 8707691939896383438856) (lf 134702859460757) (lf 134702859460757)) (node (lf 1827027) (lf 140753327816812) (lf 1827027) (lf 1827027)) (lf 3227941)) (node (node (lf 118207768879239) (lf 1062934734143586324) (lf 118207768879239) (lf 118207768879239)) (node (lf 2056383) (lf 972885281181564942) (lf 2056383) (lf 2056383)) (lf 16443580645) (lf 3342691)) (node (node (lf 99517413499013) (lf 1098975076504469552) (lf 99517413499013) (lf 99517413499013)) (node (lf 1468229558448218118) (lf 1153049058022850582) (lf 1468229558448218118) (lf 1468229558448218118)) (lf 140203773485231) (lf 139649520484396))) (node (node (node (lf 10000375941) (lf 9298023798844391161900) (lf 10000375941) (lf 10000375941)) (node (lf 61026049777679) (lf 1130538762775740532) (lf 61026049777679) (lf 61026049777679)) (node (lf 7852302357) (lf 1071975470918910008) (lf 7852302357) (lf 7852302357)) (lf 9445872513899808129212)) (node (node (lf 918828891447050372) (lf 747682759690207244) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 101717107859607) (lf 1044953869933412360) (lf 101717107859607) (lf 101717107859607)) (node (lf 1024093) (lf 1153056760509939822) (lf 1024093) (lf 1024093)) (lf 3522869)) (node (node (lf 1677893641) (lf 1071941933532561430) (lf 1677893641) (lf 1677893641)) (node (lf 8389107757) (lf 1153051256509267982) (lf 8389107757) (lf 8389107757)) (lf 7449927751) (lf 3219847)) (node (node (lf 1035927981531652230) (lf 1130534360702631992) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1477237857281671176) (lf 8707755005684329529380) (lf 1477237857281671176) (lf 1477237857281671176)) (lf 16443662515) (lf 109964048269376))) (node (node (node (lf 4764917767) (lf 9298077846437966217268) (lf 4764917767) (lf 4764917767)) (node (lf 1369129474381430828) (lf 6051198663690790535176) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 135804116164807) (lf 1098997069488488516) (lf 135804116164807) (lf 135804116164807)) (lf 141304224555201)) (node (node (lf 14161191059) (lf 140754333827084) (lf 14161191059) (lf 14161191059)) (node (lf 3825655861) (lf 972867688861040652) (lf 3825655861) (lf 3825655861)) (lf 17114603743) (lf 3195205)) (node (node (lf 972878684850667668) (lf 1071946881670430756) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 4228309039) (lf 972886381095862292) (lf 4228309039) (lf 4228309039)) (lf 1908841) (lf 98966247473176)) (node (node (lf 15637717129) (lf 1107993270875504708) (lf 15637717129) (lf 15637717129)) (node (lf 15638143177) (lf 1153022670817132582) (lf 15638143177) (lf 15638143177)) (lf 1135041812513980596) (lf 7379517368183718068248))) (node (node (node (lf 1188989884648439812) (lf 698136016694919176) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 31339638579237) (lf 1153003977105915912) (lf 31339638579237) (lf 31339638579237)) (node (lf 123159866687640) (lf 140751985492038) (lf 123159866687640) (lf 123159866687640)) (lf 3227913)) (node (node (lf 99516339658901) (lf 1098963530759962638) (lf 99516339658901) (lf 99516339658901)) (node (lf 12416622745) (lf 8707538820807587446798) (lf 12416622745) (lf 12416622745)) (lf 1990885) (lf 3375445)) (node (node (lf 8117414155484147122316) (lf 1130538757541249062) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 869299194305118384) (lf 6789194535126662774806) (lf 869299194305118384) (lf 869299194305118384)) (lf 7315497005) (lf 1490998)) (node (node (lf 15771984011) (lf 127557845606504) (lf 15771984011) (lf 15771984011)) (node (lf 12249124504285601103884) (lf 8781713119864653971494) (lf 12249124504285601103884) (lf 12249124504285601103884)) (lf 1112522164304265398) (lf 123156980039726)))) (node (node (node (node (lf 2483101701) (lf 123158993305676) (lf 2483101701) (lf 2483101701)) (node (lf 8707709976289488486564) (lf 1099008061853302892) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1071978770662473870) (lf 9003074054247129382960) (lf 1071978770662473870) (lf 1071978770662473870)) (lf 14020088513050675347548)) (node (node (lf 9887652997285959254020) (lf 1071941932593037320) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 9002857885867424759956) (lf 972885280778911752) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1728715) (lf 140753864687732) (lf 1728715) (lf 1728715)) (lf 3227943)) (node (node (lf 963853893275631750) (lf 738675561106538518) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1400987) (lf 972886380693209102) (lf 1400987) (lf 1400987)) (lf 15906676933) (lf 3408241)) (node (node (lf 1324087980348203014) (lf 140749300785200) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 118210990497927) (lf 7231871364596804927524) (lf 118210990497927) (lf 118210990497927)) (lf 17114718383) (lf 112161863598126))) (node (node (node (lf 13221666949) (lf 9372080991117006307372) (lf 13221666949) (lf 13221666949)) (node (lf 131403384938639) (lf 8707493781512778776584) (lf 131403384938639) (lf 131403384938639)) (node (lf 1531287651154952212) (lf 1153049060304551992) (lf 1531287651154952212) (lf 1531287651154952212)) (lf 14093884496544902529086)) (node (node (lf 1171471) (lf 882790748511567884) (lf 1171471) (lf 1171471)) (node (lf 135801968418967) (lf 1108004264716713992) (lf 135801968418967) (lf 135801968418967)) (lf 8389369885) (lf 3359035)) (node (node (lf 84122774184073) (lf 140747891458070) (lf 84122774184073) (lf 84122774184073)) (node (lf 12953559197) (lf 6789077440436839301140) (lf 12953559197) (lf 12953559197)) (lf 6912794663) (lf 3441021)) (node (node (lf 15637733541) (lf 891820488761327684) (lf 15637733541) (lf 15637733541)) (node (lf 14564270279) (lf 1062968270321975332) (lf 14564270279) (lf 14564270279)) (lf 9224480056519836713138) (lf 123158993305676))) (node (node (node (lf 11208302727) (lf 9371810780636921724982) (lf 11208302727) (lf 11208302727)) (node (lf 12953460909) (lf 7305577260705321746440) (lf 12953460909) (lf 12953460909)) (node (lf 135804116066455) (lf 1153049061109858372) (lf 135804116066455) (lf 135804116066455)) (lf 141304291655872)) (node (node (lf 7748434236364146507923) (lf 792718756098211854) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4362543157) (lf 972878683977482252) (lf 4362543157) (lf 4362543157)) (lf 1843297) (lf 3162439)) (node (node (lf 237595) (lf 1130500274633703462) (lf 237595) (lf 237595)) (node (lf 12953575599) (lf 140751985082388) (lf 12953575599) (lf 12953575599)) (lf 128108541542600) (lf 94568469331996)) (node (node (lf 15637880969) (lf 118760544624710) (lf 15637880969) (lf 15637880969)) (node (lf 8560262138234951729288) (lf 8781532975879558823974) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 2023543) (lf 100066027552796))) (node (node (node (lf 10268778631) (lf 747682759421771784) (lf 10268778631) (lf 10268778631)) (node (lf 64325255864341) (lf 8707601867903835865096) (lf 64325255864341) (lf 64325255864341)) (node (lf 778333) (lf 1153051260267364422) (lf 778333) (lf 778333)) (lf 3195149)) (node (node (lf 702645114753925252) (lf 747682760227078164) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 516147) (lf 7305649321597894688782) (lf 516147) (lf 516147)) (lf 133056612319460) (lf 3539285)) (node (node (lf 6510092313) (lf 882802294390292528) (lf 6510092313) (lf 6510092313)) (node (lf 1153027620231119024) (lf 972878684648570902) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 139104127590573) (lf 1753174)) (node (node (lf 24741897609229) (lf 130856380489838) (lf 24741897609229) (lf 24741897609229)) (node (lf 15906480325) (lf 1153052357631524902) (lf 15906480325) (lf 15906480325)) (lf 7986913337) (lf 109963242962996))))))
set_option maxRecDepth 524288 in
private def p25043 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1772146c1490519177615884430bba37ba6f6c5191bd9386601d838e8d7f1d2435f83049c2f02c407f4e158b6617c2709c51500f538461558dee9c1f0534706c0310119378602c8de11bdd382e09987d69bc337843524e09872e1b8e06286850dc5126624f849908c1381e18582408d0f1cd43434e0585560692701c49f08c137ee01d8dfa851b115415d8120850f0a3414383249bc7378c03c4e01888217d26ffc0d1021d36fe2a283c51b7d37f61588dcd1bde376e6ed86e49bf710141c64df988ae12a269fc543078a34fa6fbc537072d375e02683968b6f16dc19242c18c52196a15ec2bd05820c926c9c04b00fb14f46c9407b8ace1622000c07b000201f2674cdd70c5207bc674858e9beb14fc6ca4dd39ba616126bac5b30c52175236bcd750dad37ce29e82b1034937c61b682e49bdb00fc6f64def8a7e06926f6c3d1071d37ae11681a29bd30a9c6f3c4410bed37963728ddb0345378e33d8de18d8a1b9c6c742178016333a106c217041a0c926efcd0f0dc111a623486a49bbb0a4c0814ddb8e0e1a8a227c4fd0b41112e227844b0951376611781a29baf18a46eac5871ba713f42ea44698d8a1b9c1cb446788ce125c2344dd18b66148c27f4d6f8a4635ba002c049021e001403c4dcf826201e238dc2b10e35373629d84430731372e03c86798e0e19e2166c54f00c20e9a165c2cb06220b326e4c02f1b4d0436027810c9b8f08b46e2c1a3018303046e1c69f0d0b1c9c3424dc189f636fe22983a69b7b003c005811c9a2b068c6be80788e3714cc02a81a48d13034409782ab034a177608786a1054b1c6c34442a1854a0c2415045d986ce3452092c3cd0a32157a090c125002604822c7c5dd09ee17622c5c58f09ea162a6ddc7410d5b1c943564db98a4e066a6dbc091016536d62d985d69b670d8c1624db181a6047a6d7c4f309ea16826d6c025040e06226d5c0d3020536a604880ce9b4f024405b4da58c2e185432e45f98b66176a2fac5f509f617e26d1c551036d0fde1af83f68ea31d44361c3050da61b0a6d0c2b50e9a1aee39786ba9b3f152432285f29b3b17cc2f882c308c5366e15d846282eb05840ba4d99812202d26a3c16502c202d2609cd471825365e0f880169b2b01343a34d93855a06926c8c35f06ed1b7e026801f0e8d199633986650dbe0e5a6c7c53f072d363664e86031875362e02c83989b13012c02c8ab09b0f099c1924d858bfe30ca6c1c14f01fd3606186831f043935fe2a684fe9afb1a6c3394d7b81b6112c21a4d798b9e17243d44d7780ee1a5634a8d758e6e19d2358c7270d611d1e1cb80770dbe1cd433946f78e8e1d2437b4d738bfa26726b8c1ef04811bee39786fa9adf0f4c01a838e9adb13fc30c85b9095135ae1e8855e9ad300fc1c74d6785ba0b8c42d4d6586a60dba6b1c73f0e5b1824335c66b0e593586258861e9abf1a4c6aec7350dbd188630786209ab701740464b3f826e04c409e8b3e8c3f183c30f4d598c1e0ccc3104d578a82157a6a9c6191aa5355634086969aa716d425440bd84f61424014818a812f07bc04b80ce817302e400680bc9aa318442f0863c9a9f0cdc2bc86248c6f185c1b084d70caa192c2a48341098618dc6a5c567020d120e26b8d4a87ef07bc12d824687e70fcc24183f69a9b12b42704d4b8c2e19546a4c3610c990e062638636820f185431a86370b66147427f41018202003c083437f87020c1c1bf4669807e0e2a333c0090cd2199a1fdc09507f602da67bc25b19ed351e6018601183535161b3864e9a8714641c44d418a12062269fc451074d34f613783249a77099c1634d39807e040a69bc1fb04c1193e30b864e8d7b1c6c35e4d358082005a699c409081f103c22c84a891eb23d447984a89a63149c020838c8db71c1c36d4d2f8e6e1a52696c453077e0e9a695c0d5064934a622885f68133059404c4d27831e005a692c4130822091a691c0d902393486069811c8d1b13143464d1f8826260a68ec4fd0bad346e0f782469a330be468bc33d04be0dda685c1611a15345630b84dd0b3e1932689c553036d1b6636c86818e4e1a02684c1611a111ade2d985d48ce319c435b4d118c2a18da687c7370dad1c063a487008d531cf43544d0d8e761c2a381c70f0e0534160b08d049a171324684c33f02e9341e26384069973132465c468b8d6a1cbc3454d0589960d340ba4d038b960ccc3114cf584ba33d2391c7230b59340635a872f0e7d33fe0f782428b03150c2af419183de16040c8821e99fb13cc2f94cfb8a9217ca391c7470e921c72336c66d0e45337e19a8cde99f3330c39c4cf7867a0dda67ac2f906ed32f617a8cbc99e70c641254cf1815a05d2677c1ef044533b61f384a899a3183c6684ceb99b20dba674c18d06860872359c73d0d65339e216843c99cb10b42224ce3998a16c2670c5750415337e25f85750c49337613381ef06860c923c7c2550f1d336e30782df0b960dbc3108cd98e761b2266bc34501ee05ca66ac17502e20d140814cd385e2056a668c4bf0c45333e291838e999b1a4c34dc7350d35332e3a8836f0da319c436847138cca1c4c2784cc986ce0d7c32d4cc781a6005a662c71f0e771cf439d4cc38e921d1a660c309058d32fe1798cbd86760dda65dc343043d1b1e3a387490d8d32e60b080b10d1b0d240ba466f8cde1a320b9c16102e5) (q (ReplayFast.packedGroup 6 0x37f459a8c9507b23a5c7384689828e356a172c35d197d04363d78c210d122fec737810d00ba016c5cc8b351c0a08b434f8685009d043664a8e7d0f5e30843448bfb192a04341ee8e6f05ca2cd4028822d1bd61a7c342847d192a051c0278b9885cb1ebc610868917f6325408683dd1cde104c20b8e0f18fa32ac5b38059045e068c35086a30d7a1b941cd844108f604a40a38b9906da0aac172827b03ae2f1a344c1cb021b32546518603195e32cc6b78c6307b213ac0868c7d0756377c02b8e90821b1a245fd805f194632cc64a84eb07b2154c67884131a5a110459a8b9908fa04a40a681bd16ce2f1c06880bd021a1a1c3494ddf8d122fec02f8ca31966325427583d90c0632bc6b78c631d261ebc6108e6f1c1e2d9c0158e87085231f41f583971bbe0e1a748cb99028e11f2344cca3192a180c6578d6f18c61ebc6108689008a018402d8c7d166a0eac68a4689994632543018caf1ade318c3d78c210d122bac7488c7d075601642d38cab082e345459a4e918f5e30847378413166a39fe0288e908d1332541ec8e0f16ce32cc2758e6f005e02340a38b990d12110423a4e6f9cde328c29685311cfd3a762088c7c9cdf39bc29f85391cff39fc63e4e9b804a08040c44e99805609ec0c54e9780b2017464a81470f5e30840468019006600bc5e38aeb04020624349869b1aba37bc15381211d2b11041cd4e0580aa3812749cc950a0e14146318d6f195d3a460478dc69d1f044c06f4e8d83be328a745c0590a7e3762744c41316693a1e2d38e7e9d0b318c28c8e469d07105c6554e6f83962fea71bc33d06ee0c4c11147af8f5e39ba705c03507151ebe64a83d903b231043d78b3500a2382c5b381dd039e328c5e380bd0d261a6c71b8b99028e32cc740c4eb08f939fe2088caa9c1732547058c7d00c20f1c7074e0b992a053401881c317f639fc70781d900ba07740e78c4105962e646518bc70e2e142434e8d2f1c160eac6318ccf195e0e2c13e8401031600945754e0b8556382a73fcc9507a6318c1ee8ca30f5e2cd4029853107520e5c37086e70d4a34bc28381d9039e31046f78bc705ae00b40c54e7b838a328a739cd2f03151ebe0ee8ca31cf6318c73981cf178e077465181d91882070c5fd87af00622d9c05e86931cae39c273dc1d9188207746518e7b19291ebe73f8c9502a2051c6208b9903862fec16583d90f5d39fe02d8e6d9cda023273ec4eb196539ee6b78603195d39e607b8345099205ca73bcc631ceb10041c54e73875639c62098c7c9cdf070c5fd4e6d87b23252721c02d1c86062a731c2b71cc6344a735c53f00b208bc6c24e4f847e15340db4b6b9c9e2daa731c1a9024115ae1778376842308442b58e628dc7014c6fb82310dc539a6133829a8193343c1c340c78192001c0634e67829a03fa732c4f90b0915b62b68e63812607e2027c04f01911b66285808f004e081405186d9070d39862648e509cbf0d941924e5d898618c272dc51f0721396602a8e369caf35746c74e558ace37426edc1a51bb60e62729c0350a320e326e1cdc30191394619f81729c9f110c5e24e4d85563782725c5431c293926264817081871a0c06147af85561eba71ac06119d138ae28c838e87cf0f9c04c4e11929625342544dfd80a238aa6eec5330345370e6e1819e9b3b014c68a4d859bca363a6b5c14708f1354626281709a9f08dc6e24d159b1e14fc1168de49a0714542af4cf18aa60e9a674c545074d338628e8ce899bf15446ce4cd580a2371a3a4c04b1a291cf60b08cd48e6f14dc71a4735866e3382397c14f1bb91c9e0238e2a8e4b012c6f5471980b237f238bc0591c211c562fe8d848e1f183c6a746378c6e120a386c4d11aa11c1e28c8d6a8e0b132467846278c1e189a0b6c15f02d918fe308863e8c831844320463d8c2218f20c8c25903211bd63078cde8da7183c68146238c1e188a312c60f0c49190e30886428d1f1b4c34746f38e1e1c32362c70f0de919ee362867a8dcb1c1c37246f18e4a1bca377c7250ddd1bb639786ec8d6b1cbc35a45658e7a1592360c73d0de112363a4848c8d231c9c348467f8e6e19fa004c7350011159638c856489e31c5c27846638e2a13c2246c70509190c1636083048013198c0044dd58c5214746ea4df780a637da6e0c06b1b8137be02c8dee9b5b14346d64d8f80b2363a1c0c615070133de1af8cf69a93185c6a44d2d80d634b2346c1610d19037e0b180de8b7f18642df46498c2e1922325c6170c95193630b864c82df05840b7417182c205c20bbc16102ed15be30d856e8c6b185431a46338c2a18ca318c6150c6118e630a863899a30ce46684e2789ba389a710c54f1c41344e0368d129c8f10041c6422787d212a2110c2210616089a722c3c708a20b326fdc51f1bf533761b18cdc9c8709d408146a58d8a1a92720c08f018538ce2a48e3288d314c42344e3f8e161be639e86f89c7b354c25480db086938ee06b84a88c5b18b42c74e39846e068a71bc5331c0938d66fb82371bc938ce32285f09aeb14746ba4e318a620e5a001c00300ed38be06580169c5b052423c4e2b8a6637aa714c13700f1389e2cf8d449c4b053c23c4df99afa01d222ec45d1bf136fe0358dbe9c4704c403a4e2180d6117c1d3468980aa1a2270fc3e30951387606286838e6a1a0a70dc13700e91776026812d01a2) (ReplayFast.packedGroup 6 0xd943258c950b1e18ac254844d1aa6035c21a40c78ce6357408680c715910ff627e84f50bb5031e1d78e30818332ac0638ca30b4e30841fe8bfb0a5a030459a452d8f5e14b475147af821a2b24023804d1d050ff60868ac900961ebc57580c719463a845e38509003632cc75186750ce634bc34d8d41031607ec74940c187fa2e6406087af15d632ac0868ac91d5619cc6ae8df71d513aae00d804700ed3a8665580c71946169c6108ea119563aac06087af15d60434564804b1cee14b459a4ead87960e3a755c3fd173204345648ea3009601345fd8ea99d5231f21ddc453077633c2754c5531d4f34b464a4ea38182043456487af15d6006c03b4ea183722fea296c6731aba030465580c7194614b42098e9f872e31f21fec10d159201240608cab018e328c29683fd18fa1994060810d15921ebc5758dcf8092006c6e743fd821a2b2402480c10f5e2bac00d80770ce61a0c2098e41166903060638ca301822e6474f8bc70a120ff274fc10d15920ea40638ca30762318c73ac5271ce301041c740c18f5e2bac0638ca3021a2b241d78c7d192a32ac696855308262fec59a804b046e023c0608ea087fb1ebc575810d1592006c0248e23021a2b240638ca30762318c64a83af18fa0ea43d78aeb003628a451286750ce634bc34d818b1ce239d41fe8e91881211321fec3fd071219a42918b67050232ba738c0c7194632ac03680671ce139d60868ac9018e328c1d78c7d075232ac67884131ce32fec7508b34889b113422384a88f5f031c651810d15921ebc1d483b118c6398e01d8e748f5f32ac0638ca3021a2b243d7804b17f6398c0e08ea29cc704340638e7103d6043456487af008e2cd4048804b17f6011411c80ce8f5f398c0638ca31ce22f1c2848e9f0f5e31f4655810d159201e433a86731a1e34bc34d8d41031607ec2d38c2119663a4c5fd81c1188209ec2b78b67195e325401b8e91077e13ac63184291d4b0fac1c34e939956031c651852d1bba069411482d704c20dd46204e63818e328c7388bc70a123a7c6558e631d4a19d43398d2f0d3635040c581fb0b4e0b846108cb31d263102731c1290f5e31f40868ac90092012c5cc8bfb027a325462084531cc53a9674f810d00ee2b22751c5a7184139c67518b350f5e39c2751cea51d463082752ccab018e169c6514ea3821a2b240238e9f00ee04345648047018e328c65586730d3606e45fd8ea1846e377274fc7af18fa0434564801f00422f1c63185271c530ee470c47af8f5e006401d8039006e318c5e38e2916cd3a5e09680789c530434564804d1d2e19e47144e97818e328c6558cb30b4e308428386a30d323a646a08c4103f63a4e1ba8261038208a46ee8bfa8f5f32ac0868ac9009a031c651852d0f5e0e5a748c3cb199d1ebe0868ac9009a1b9c33d8077021a2b2400f8021178e1b7e631852708020e42225c519079a3862063c44b184232ac0868ac9018e31f402686df0f5e0eb45758c9518c6006c6f68b671d2219d43398d2f0d3619f45fd81bf178e08040c2827b1bb13a466f68b67021a2b24575801b1c351b7e65580c718fa112c61086df1cd62fea36fccab018e31f429b810d159206fc36f8bc69d1b00fc6674e8980423652063c413018d39f60df8bc69bb307246204d5b87d6350a33ec5391bb1031e2258c21195604345648b35018e310433e869b1a9e07245fd467d818e310473e810d1592112c6108047195619cc33e807700ea3a24575808f1ab62d9c7378c7d0a6e07246e38bfa9ab73a2457583a9021a2b247468c63075a356c63e4e8d9cfa146401f81d5071a2f1c1f5820101453a263d78c7d021a2b246adcc951b7e356a73ec10d1592007c0ea8bc6818f043456480c7004200746318e3d96ce378e6f68c949a9f14e4392456f84fa15ba3a3c5170abd031e2258c21195608c40868ac9008e11d43398683018d11d60868ac900ee01d409a813b192a2e645b38dbf1bda31f41d68c62889732ac73e8de315d607440ed81c5178e31045fd85390e8e112c59a808f1a9d112e73883a9021a2b2400d8e7d145228941d68c9518c637b45b3827b027601d433a86731a5e1a6c0c58e050a222e646578d4307fa0fe4225847509aa38f23a3ccab038a2fec0868ac91bc62bac00d8e7d1cee2cd4209874718f93a1e28983868e8f32ac29c810d0e8e2b2273bc539003639da2b7c51103150f961f2856e9d0b099c1644e839d1231f273ec10d1592012c0e28bfa9bc7076c6208e7d195607145fd8539021a2b2402581d1178e007c74181a3046e2cd42098c7d0f5e378a741c10d1592007c6fc47af821a2b243d783ad0076318a69bcd37030939f6086813d159139de11b80771afa068a737c10d159204b45cc8dbf192939b670e86729bbf10dc6574d5b82622e623d7c10d15920ea41d68e84821b32546ad87af18fa0184017810d188205441e3808c8f5f043462087af0a623a323d7c10d18823a346ad802f192a0f643d783ab1ced1ebe64a87af1842377c02f8bfb00b62cd46fe83d90d461b94022810d188205441cc84411cfa11ea6efcd5b005e32540868c4102a239b26adc10d1882071c5fd87af1842356c5cc805503be328c29981d3178e2bac01282011a821a4c34d8deb166a068c1178e829ab72bac0868c410f5e30840e981df038e2f1c6518bfb0a1214cc74d86930d36))) (q (ReplayFast.packedGroup 6 0xbe41bd4ea186c20cf4329837d1d3f341426582191a213a760c68e930c52087a749c18d0539310619e825b188139f62e786089cf7063410f4e6f85f239ba738c4d308de13b2737c25f06fd390e17c8cf68e47164c3914e3d88de0e8c08b84669c6b13542764de38e86377e37984e09bb731f45e34dd9896e1b4a69bc2930b1d1c8e39186429a132294098893a9a0334041424ccf8e961cec3694cc78632087a659c377195f0c4c10f4cab86c219541be4ca3896e17243114c958b92334263ec60918c719ac3a64c61870a3162620c35f06f930862628e5097f7179c3204bc786b2178c3204b9984ca1afa5b8c32f096a02745b3c0ed02d92cd6335873e8e071c0c3a74aeb8e7e19ac3064ac98e821bc41fa4a6f83520902534c4c51a1128a62628174944f0d74177837a9447288c513805900ae29a2513ca23150e01545374a238092012c0268b708f5f144c74d43c9879238d23a4c5170a32318236fc04700e91a4609d8e990b5b1a54000456d806e040a1e2c063198d0ef629f81a2855335dc74d40c781aa09ca060c0c7082e030211ac01f1aee18aa064c0c90ce908ce22082a71bb505ae29383cb1c31043627e85da818f0434564816b18c600841198b35008e01dc3398d5d018e2fec0608411077908ce060810d159205ac63183ad1d3905ae0b580c717f604345648b35008e288c51382a915d632546f68ca3078a2f1c00f823300ee0ea420086688467142400f8533008e19d43398d2f0d3635040c587271bba0694132832f046608d420dc6bf0d4e082a1e2ce93055332541548ca302d600fc1e28ccf195e14140868ac9166a023c00d804701820e3c1c5852707d62f1c2b68675083601da2b6c10d1592006c33f8d2f014215bc0c58167188211d613a814f02010f160638bfb021a2b241548ca30a660ea400d83b90b590aa66f1816a851714646b4416b9bb230845b382a902d6043456483c5188204ec0638bfb003a2cd402380750ce60a2c575808f08ea2f1c2b68c63001203445cc869103a2328a348c10d1592007429983b11c7a16b66ca8c7c8adb149c0208ead192911d633a8d2f021a2b2400e80c104f602f40c58ca30a261504348428b8cea34bc0868ac9003a0a2c5e3827b017a062c65185130896318a145c0390dbe19d4697828b0a02377a145c0390cea03045148a2503360cec12e81d10ada328c1458cb306e20c92145cd2f0a0e377c0cd8437051632ba154c16b1bb2097c610416b82d613bc5b3810d15920f14620813b018e2fec00e8b35008e376461082a900f21d2433a8673045219fc697869b04c206940fd8305178e084c0c68aeb011e027c33380e505b61e8a182c27b03090aa66ec8c2116ce05ac0868ac9078a310400e8b350552328c23a86750ce60744697869b178e32ac13d82291a6d0aa61d485010a0e14246318e71178d05ae5b3810d15920f14620813b003a2cd40238075018e2fec3d78ca30a6637646108b67021a2b241e28c41003a2cd402380c10b22288c51386750ce619fc697869b017a37740d28bc7045208cc11a82a904c207ec1098aeb011e027c0b583050cda16b271ec0c10a963a9a3d7cdd918422d9c0868ac9078a310400e8b3508ea19d43398d2f0d361ebc1148caa88eb0434564804708e932ae0638bfb021a2b2459a8047018232ac0d14dd996ce043456483c5188204ec0638bfb003a2cd402380c100ea19cc34d8deb195714fc74e47af84c207440fd8189178d0f165b383c51946031c5fd8533021a2b247508cab0f5d0f160868ac9003a031c5fd8b35008e03042a083c51cde31f429f81db184237ac351867900ee0eb4348c12518c50f160868ac9003a2cd40238075018e2fec0868ac903aa2f1c00e8b35008e19cc34d81db184237ac0c0853f195e31f428b8c9501820f146ab43bd9b1e31f2063ce7b1946031c6ec41818a220a0403a86950315031e71e8e7b194604345648b35018e3084060854d008e39f45e3801f08ea19dc3488e43173204d41de827504f62d9c0c081009c870434564813d00d239ec651810d1592031c6108e7d178e007c59a804708ea19d4697856f195e145c71e80c10a9a0ef413a827b16ce034c2af8e4315d63a6c28983cd18c5390e74f803718c6144c7214e7d9cf606fc6514e3d9cf6328c59a80c10a9a04a47578c630392310473e83bd04f638f2757ce7b194604345648b35008e3abc6578dd9021a2b2401084750cea34bc2b78e7c8303059c1b681809d5f325473d8ca30a2e03042a68ea987ae157a751c3a90abd3a7e01b80170722029c08243bd821a2b2400f804700ea19d4697856f195e145c3398d5d031613bc2898c630abe04345648047077a0ea474f4ddf9bbe3a645e34ddf8a4e14946ef8c629d43043456483af0f5f1ebc63e4e7b818239ec74e4e8980760e2a73dc10d159239ec6318e89003e006c5e38e9395d610042964e898a6204345648e83875e365273dc531021a2b241d78e889c63149c7564cab803a36523d7c411018118ae2848e9a8a5b149c02083908833006c6ca41f983f20c92063ce7b01822cd40868ac9018e106420dc3af1d3910660868ac9008e06e45e3801f00ed08ee0108078818f031c0dc8bc6818f030411d810d15922cd4023854d0a12007c33a8d2f031609d40e08c410ade32bc05e8b67018e31f46898a29144a106c20c83fd0b42) (q (ReplayFast.packedGroup 6 0x9fc003889284ff001c186831f04463cec47a80e3040a129c24a827f07060fbc20387e884ff0c3418f82231e7623d4003827f01c608140b0888b007e1d7c43c427f81c608140b08035006209fc3af890684ff12542538035080e00c4019820507de3d241f78495094e101c186831b07b2104441c890b0756244c2a087470546077c13f40e390ea00d401885a91192038c2a083db0e8d038e4588f55117d001e47a800701c6104446040e3800e23d479d8417115e16a4464854101c60eb445f87071189038e00c85a91192013403b86750ce634bc34d80e3037e22dc29f8dea81c722d42868f39031222d2003c8f51e76001c33f80e30b52105c47640e3809a081400c808f0b521b5c4e38041007e254c4898dad0d261a5c34c80090d0219e404f80e300e91b5e1d686d88cff10442d489e283070fbc1d88386819319e400040078192143474d86990cf223d479d80190822001c1548eab009a105c4724007861a001c2868e9b0d261a6c2a08205063e088c33f83ad030604944e141838a82060c38389d2830701342a0818303921c1c4b1853f1bd6105c4714183892a0c3431c8183094e0c6c14e86d704fa250c4198707080d1b5e38389a28cff12541868639040a0c7c11189ef13be129c24a8707080e26fc1f78f56800f143474d86970d02150410280190a2e19fc05180071d460aa233fc0190cfe0f346ad467f87de145c28685410abe0ea41e082a9009a26fa064c8f5040a3cec00c830d063e088c2538163092a059433f86d71a6a00f428d819303aa101c13f80c907de268c4b189070276012c03a86730d3601f42fc89d6819315044198747075220ec47f89071206012c28582e1019201d241dc16101da1f8a13fc495094e101c18681610c7209fc41987e310761744076891a84ff0fbc4d189d3120e09fc4a1c57310691b5e1028019061a0c7c11184951286012c36b863912b23d442a084a7092a3d5c09284069eaf172441d46d78a2e3d442a081250abe25241d4850b070e1b5c03b4f518a823d6233fcf5711ea15041028f3b003206fc20b88db011e3d4433a867f01463d661f7812512913d46023801900ee3d4436f4f57837e07244a346d987de1b627aac43711a53d4e7a98041006a21f27a9c88b006625227a5c2b71b79247e0b18129027604b44a3891f056e047247acf3b061a0c7c1118f4b0b4a23d27a8c13b026a23f44a7891f007e36fc4a483ad12951d7e0b4875e9e9f012c33e48f59e72255c46880191b5a1a6433c8f4f006a00fc44f8919094e127424a84a3026e1b7c03a88f5009a104c4f54f4982c23d227a7c8d1094e125420389cf07de1fa27a6c41311e93d2e79d830d063e088c253816302c212540b28d35007a101c2d289cf11a224641f782051e9305a43f14f399e923ce44664f49840208144aa4f479e8e08c411689729e8f129c24e84950946237411788f49e8b05940674f439e8610444f34f438a7e01646f5841711e13d061d68d949e7f0ec479ec5311b293cee0b18165002d3ce610188b49e6f341401b8f1e836306c40f24f2f85323cba79ac1f5048d3cce27d84f30bb53cc61a686349dcf11242544ac989762b247734edd89963b7278fc4cb1e3d0c0e16f83029a3b147468e85869e5f14940cd4f2189963c82796c2f1035e0782795c4d90746107a124c59f048b0924189824496e30d145b8470f895e378c3874f0f8bda3c3a794c2df05b6213a793c11702b53c963208c631cfb0b7c73e4ce58bc23392791c4c519ad3c8607b8f1f869a05ca1c0c34d1a0a100c1c046c786de1b1c32046bf813603846a841c18382092a0fec5cb0af23b9c66d87390e7e1afc35a81fc9e3b0d8432a8f129e13130c7844f1b89621b4a5e3cddf178d037e077843101bd3c6619f8cf586be33d278bc1a905953c561a08657144d3c4e19d82f506f53c4612881ed0aee02741054edb9db61cfa787c11905913c361b0865306f53ba636086f91dd10fa61f4809896e303dc0b7468f866a2dc42e8868f0e8a3b9a785c6570c6a3444086c51d021a1622784c6571a213c1e226841e889f13ec22747518976189220dc1ed0835184630885e304ca1d4432045b981ae16e421a4f05856e01a4690472384a21c8a781c5bb018d3c0619d837a9dff182463186409dfb0d747684ef781363bda77dc6bf0d4e082277cc3f5090e138277bc0e102dd3bd62a485a09de71d3c3798d4c9de3149429086389ddf0d7c12e837c9ddb164c31f4eeb86ba0bb41bd4ee9887a12d424483f49dcf15e425d86269dbb0d3468846ab89761c3a181c5cf06520c0c364836f06020bfc10582850d6a1aaa181c6a90d663b720fec30303fa0a0a772c32904aa1cd41808cda9dc70dbc770c2ff05093b7e2e486089dbb082c18182849db71bec21e4ed9836a36ca76bc3551d6713447594ed586aa19022b5c35d0ad5377e6ef874e9da71c0c2224ed185da0dda767c4cf178d3b36379843d090a1382765cde30c453b2621685e1087a1bdc3204ec7831a0a6a762c5470abd190e2c986429d87147c1c74ec199d6188a758c2650ba23ac259ac4b70c122cd43114ebf8ae63af61b78cd90c493aee26186349d6f131475b4eb989ae19442764eb78d1a05cc01b80a501de005a758c3331d613ad626281729d6717843204eb1850a1ad439f86229d5f045c17c807f02b5338e671861e9d4f) (ReplayFast.packedGroup 6 0x1f1641d80728dc3147c3e2423580e61b8411a88ff003623d44958f3d124524ae47a86e100e608d447f816502c6005c01e831f062a104c692892b0ce61a6c34388e9077e169c47980470e4e25cc2a98cf11a5a110449bc8f3123224dc39380d1025a25cc08782a7036d23a62d389fe91b3011c02488e91a5a2362495c01b00023aac03b812911d2012408f88d89247169c4f548f58dc208d447f801b02ca058c69a80070a42159c47a87e90a0e105c20888e51d5619d4687838707d6349c2c448f58dc208d447a88ff82ca058c69a88bf124623fc46849238b4e01ca47fc02111fd08d603986e10b4e08d445a88d1003e23fe2088f3d118108d603986e1003608d403988b111fe253a48dc3cb0f89240e08f8928846b3cf42ab84a7093a12542518e11046a169c0258047009227ac4b388e51256393c15b81ea91ff08d42d3804713fe1074474458d89fa163247ac01b1e7922c61df877a8dc301cc370883b8b4e227a371c08f0dc51b8600388ab1076222c43a80270822223c2988845114e14c42b38507082e21dc2fe805311460e5c28e86290dc216146878ea4908b159c2a48645082e168443b8229011e014c704483b80e6001c18f8163061a059469a821d0b4e227c41cc5670a3e0ffc2c447e9882226fa3f1c5671afd17e60b1816101fd049e761897e80e701cc4c58f3b0fc6261c45c8007024e0ea42fc8883076225fc3e2c3ff071117e601a803112fe24041d5898302d202140b0811f124611d609587c4823f058c229811e824f261c383807313163cec2fc87e30032261c0038883024e01dc3f4847512f517e6283850912fe01044a244758cea34bc41c899b0bf225fc23a803d120210dc4cb85b30522176a23ac01902c225140218475031517e600c8041007e2514480818b04ea0a042fc8996907317f44cb899f0c520c7c1868dd50b1e065c10e47e98fd218044cd47e98c06265c6ba899e824f058c026804b0092260c4ae892308a6049c16182b7133618044bd47e39e7600644c380731172001c280851f0a4214744bf87e30086262c44183b1110625140b081eb03ca053c7828101124609d40c586990cf2373a3f1c99712fe00c421b89008e0f0f643bd46dd8a3e0f2c33fc3ff071901ce0398f3a8b5b13e42c64073930e01cc4bf801911720c7c18a85ad0a5615042a385451326257412189831e82220c018890102c23d1446f8169046e1d822d6c0070a5f14547544073800e14540208035007e261c1e8855f1202220c29585470a8a150c4ae89831336012c2ee892300e611040f081491b7a0a9c0d8cdef01c71a8c372839a80e7058c18a831b023e049c0a482c6800f3cec0038991117201cc4bf8987008200fc4808035003216b44c589451b5a1a6433c888301c606c44c1804d075e01da0d8cd2d0a5d038e4c5888301c60ebc4c1855303c9038e4a2888302c6038c094812d0362047449145ad808225144c888b91b5a1a6433c86930d3600fc4808035110600642d681251306151c2a1804d12ba266c6f785dd00fa0a9c491897b029236f22d6cdbf0a5f1a5c491450b8d2a01d2071c5ad1b5901ce00388b913223cec25384950706142c1f7840700e6081c4a289870066220c00c80e3070e1b5436e869b0cf600f448080331106058c0008129025a04ec491897b1b7a047c0dd82a708a625746f7898281c70c7c18a831b07620eb44c58983082234fc6df841303aa06fc692899313360b3c46f897b12ba08dc156884480e712542538383080e001c45c899107de3cec186831f044601cc01e80e3032620ca071c83b120101ce24a84a70706101c00388b913220fbc79d8019061a0c7c1118073008614bc07182930c723d5c4cb452f910625141f7850b063e0c5418d8dad0d3207ac0f086db0a8e0e1c1d68983130e34b469f8d25059206da071c0e3029e261a071c161020101ce0b087e3006205a448040079e760c3418f8223000e2334039889b00663ce4071427f87b227ea071c031122e05843af4073800e3cec07189cb119a00640398955007a19fc504852f1e7e09fa297c0071e76038c4e58019119a01cc4aa803d0cfe28241d888f11d5619cc4fd869b1bfa25c42d38a1b0a5e10446ca89e68a5f14bc2988a2513ce11441df8cf08cff245c4e5867f075a279c4fd85450822104c6968a1b11e224d40478231008e39b434b467f939601cc4aa89170cfe19cc34d8d5d0fd220e44f38d8f0e0d20e64fd8d3f018206fc0ea897100fa26ca3f4c04b0e0f06fc4b8467f8d2e01dc4fd8935009a36fc4f340738f5e1a6433c807313ce01341d6807680e719fc3d786990cf21a4c34180731d56104c478407380e610442098a1b11e21b5e0478231018919fe3d783bb8d3219e400086df075a19fa071c019008200d401f8f3912aa226c48b80e313f61a5c49a86d714123504349869b0e0e000403a83af0096279c1dd89708e0f058c094813b1b7a047c4d982a708a60adc4f38def12e11b5e00c8697126a36fc4f3804d1c351a5e024812d00e919fe478827f8826279a071c8cd0cea34bc0c481850c56144413a8a09143e27ec7998706813f176c2d98a24800f3cec186831f044623d4003827f0cfe125401a8031094e101c0718205013e0fbc7a4890e813f00d401880191ea6241c1028411137e36b434986970d02105c471808f00a6027c07380088cff)))) (q (q (ReplayFast.packedGroup 6 0x1f141d689fb139637b40ed851902ca058c69a809f92aa245c186831b13660a6c09d80750cea19cc697869b0ade01f404f8a1e908b0eb43bd482f863e0c340b0816503ae0774013821f005e02ca36cc16302ca01b400b46b18a2600b46bb81888c5707544d9454d809601da23ac2370a723712203c161011302243bc4305897e0ce431242cf8262010a12bc3cf00c2238c1d588e481a30ec44e140898eba05f43c0407387de20ba004c00910ee01cc44d84171106169444f407380e6009c004887700ce019443f806311060c7c18a80d1113e090c11780890a862562068c893125601ce013800910ee019443f888310ea01cc1178417113d01ce43b80651106225c03981e8811321ec43f888f093a0c5418d84a3114e0b3c23584430562211a039c87700ca21fc0228067111e14fc0d185a911361a74697862b10fa1484031887b0016058403981fb03360bdc147887902d211d2039c87700ca21fc0228067111e14fc0d1869f0d62058412b88ab0eba05f43c084eb112500260138009111e220c036887f045a0c5405f831f04821dca004c07311060224118889f112621d40478027001600240dd81bf110e225c71885310726222c47f86d91136180442240098a9a009c034887b10ea220c022800b094e0c7c18684950636087443e8201001221e4068888703d637b41eb888b0e8e1b5c451829d1136101c13e83ef106503460b181611b050026012820101a20024349862b060a225c0e488868113009c03981ab0ee501ce43f8027110614fc43a808f008a371a013c02700e6022479d4073863e0c344a1802702c605940398033002d01ce4ef877100e60804013894f02c2383c47e8a2d82d21d724efc77b13be001c01383cf063e0c5467082470486104c5164ce1800e009c1e7831f062a105c2088241145b072c45f49df804e01cc18683151e8a22bc3b9822d116e071c4edc3770145274e1008770917f22fc46483ab118119fe4e189f70756277a1e7c51f006a0f3c33f49a3894e127424a84a311820804708490f91da08b44b648f7863e0c540b280cf083a090a46ac3ab0ef51f160b18165116a34d438946d78a2a355a11ac1bf12cd031603b8d7d0cf9010e0258df90cf9009e11a80730f8a009c464889711aa010c506816302ca005c01f803d138e254c3d786930d06031420988ec818b011c36b404391aa08d4013807311921f14506831f02c60c3418a81650826091c4768231008634d410e895304021e1a021c073046a009c44b88d50f8a104c46488ed011e283411880471226006c0b1816511ee25b400b8043037603144d78685027619dc36f48f7811e011c29c8dc691ab08d401388c90f8a001c46a8a0d13c614dc44b801b1e82271a46ec16302c200f4147814f01f9235628f83ff13ee234e1e58388804f0c7c1868943004d22ee45b897312ce1b8c46e47138036008445f40278f8a001c01384210a2a0c7c18a87131d8a090a41cc30d062a0dda389c7c5000e009c21085151e8a171c2a2855e8b8f129c24e841e8147028c12982510f19028e0518786804f001c28a87c5094e0c7c24e83150b1213e4013855f03920f041218f45083d028e12a879c804f001c389816502c614542c48017003213e405180270f8a0c7c18a85c7037e00f4121855f07520f5c1e08f4511aa19cc6ae88bb1072270a45dc9ef145a37dc47b4839886e243a2e3c0070e2605940b180170032028c01380730b8e0ea41eb894f07ae0f0441c88d50cea34bc2b789d30f5e234a389c16502c6001c00b80190b16028c01387c500e60c7c18a86290b8e0ea41eb83c10e263d1412181bf134622ec46a49a392ae252c4a3c5371b29235603b804d13bd22ee46a86751a5e1ebc4ed48399176269c4d18947009a144c15447138b8e0f0424e87c5094e107a2e3c0070ac314542c484f90abd028e28a83ff0b1213e409240278f8a227c43a8073063e0c54013887f048614e47a28e7f10ed009e03987c5000e145443a88390b16161c2b0816502c6005c2e3888b004e001c67088aa804f0fac0138f45037e21dc43e808f0402144c74d8d550145171e445889f063e0c546bf85c710ee091c1188d8e8b8f104c4478537039206fc44388a30a1e0c3418d887d053a080413e8e9b106a1a4c2e387129b1f228c186831b037e072443e8887053a080413e882a9aff222c451850f113e0c7c18a887f04863d1443b80511afe21fc43e8e9b199a19f241cc88b107222ac314888b11463cec6bfc03d086e21e241cc89f1072256629788928fcb08bc3f2483990fa14ac2a3854510fe223c11780590f5e33340d147c5800e256441c87c49ab7277c1d689c2916b007c00d88b49073145403d85410842157a3e2c00712b220e411a80731192225c4e3801b0f8a254c3d785130d3219e469382a91d5601346bf4d27875a349a3e2c5210f8a14846ad807a9aff278c20e88ec9aeb00f47974d5b88421dea693c41113c5275e3588256933f0c7c18a899b8b42265e20b824092b30c3418f8943843a05940b18d26908b229c42288aa9257150429747c582ca058c69a83a908221f146ab88968f8b0ea43e283ad1aae278a3e2c3a91aae271a11ac007063e058c1868165046a1f143f48d35043a20e23f4c41111fe0ec41d787e891ff223c1d5888a8f8b08d41d48073000e1f141d885a70dc2273a47ac6e1137d) (q (ReplayFast.packedGroup 6 0x8400f800702c2059420180bb0436396c4a446658cca0312202c40507211996003866708061992333c0390016129c24e8495094607ec3338d2f1a823cf470846678cce19d403b466782ca0134025804712ce239411f80ce8ccb058405c427b811e001c3328983009a008c00c8531000e058401c8945080602e40fd827a8ccb001c0b08923009a14c42d38403004602e400c803903f6255c13dcd411abe0e5a04fc21b013d08e600c8d94818b008c00340c3843600e404fc4030175023e013808f00ca027c06183b912b9030e013808f00ca027c003827b0cee030c062801b1172169c46840c58a66009c02280770ce61a6c6ee80c5045e36544c140c58a6636544f540c3804e01144c588c912da283400d80c4813f105c047c27b004e01140038681013e278c47288c1011e08e40618eaa8833159c186849506370c6c34b81068637127418a831b094616fc314864a84730ea41d88239137d027e01380450cce0ebc29886e300d2106429883af115e199404f46e3875e009c02286e3003622e44578d15116d1b8e2988e828dab141c1c346838a7e1c92333c00711da2324013800b0cce011400d80770ce61a0c72046978ace19142d0468184f6009c0228007116a19dc03b86751a5e1a044f18983134635044a54681916a001c13d86771e7a009c03881e5036601a402288b5000e09ec33b80770ce6357433a8d2f1316254c46488ed12621ebc15486e31b9a271c2888a0d142a39545084677804e002c33383a913c60ec447a4667875e0eb44fb86dd138d18ae46d8df712ad09ee013807100da09ec0f245f993160ec44bf43bb8a7219f40d1823711bd09ee013806700da01ac0228071000e07a4208827f04f6264c4bf895d11be262c45c83b11ced09ee13d83bb11e6169c47643bb813e19cc34d83b90e4e353c50643b992da169c4b9427f877208e213dc007075208e4389827f04f60ec406889631252237439389070d4619e434b427b84fe1c4c4648931121e023c13d427f91da0ec4471427b9c3a27dc33988dd0d2e244a04fc0011d56027a11cc3ff1a61060645d895c81cf0dd432d40b380d61182050c03f0bf1027e09888b2804b147c1c440238806351a003c007004628241eb89fa8047001c011827f1135008e003802313ce0efc4fd40238a62013401189cb0042001c1d480250ce601da012c04d0046272c6ae888e8047001c1e589fa800f001c005802513961dec01188f100ce016c4f3889b075e38ac5044023814225c43bd80251396001c022800b063e0c3418a831b017e008c49a805d00d6226c4f383af141227ec22585191bda085c4668917143e006c0598955044a0a8c04f828103b62644120822d1e7220aa059cded08960c7c186831b03a20754111829f1b71008e01289cb000e002c07380231136007c00d8955119a149c7234023800e039c01289cb00161b54466807f004602ca073c0251396001c02286d5119a023c0c0807f1136039c061c0c30ce5060601289cb0daa23340b0875d02d2245c003800b0bf1039e0038045001601d434b8129016717e448b40a18ef600944e58007008a01b402f806913ce226c49a83af141227ec2258ded042e233448b8a1f003604b40df818112a900963bd800700160c5418d802511360ec41d680211412279c4fd85450db201ac05089550a2602cc0ed874713660b1450f85ff0abe289427b8d288167001c00586d912e2255403388f1008a0c7c1868991043e08b405988cd011e3a6c70e86928167001c00588748143001c035893500161b644b8806711e201140e889910c5608b409a82ab0dbe35f40cf4025800e002c03089e7075628244fd81d7063e0c340b08165004a233405981dd043d00960b18161004a399c48b402582c228b2003c30d02c20c6c1dd8a09105e2334003802513963cec3bd83b1113600c401981d9122e25544d9829b02d209ec3b1402582ca058c00b882f119a05940b18d3512aa009401a803f1136245c44383eb01ce279c20988f1011e011c09b816900ea0284340867681cf0eec504882f119a009400381610a620ebc026823911e2023c75587690cea039c333423982ca033c1148239072e37944b84887807e245c18f882f061a05940b18d35044a25544668161063627ec4698523143e0a8c140887b8ec61e2404e87a690ef148c469482f8776282436a89cb1e7600bc44d87c587621dea36ac03b0802351a23ac31f061a05840b280b5017200e410f43bb877620bc44d43bb88ea112c4e5802110ee245c43d89550a261b544b881c9136604ec1dd8e988dab0c7c23a87c5061a21dc48b887b043e25544c8844b1396012c44388a70daa1a6c33e8f431435229e22589cb004205844fd88a713ce0eb474388fd87d602e2453cdbf0d2e24d2447c3ad072d221e0258513004219d43398d2f0d36062c33e82811436287c2a0874690f7058c0b28039002d21de0b18165006e005a43ac16102ca02ca3e2c44b139600840e281d103b625c44aa89b300961f1434986990d3619e436d807d144a21dc12f8875122e00dc6a38423080d21d6010813b10ea01e243bc44b139600840b080b907d63a1c43ac3ad13f634fc4f347c58a2605840b281891d3207ec48b8037016511d646680070f8a279c209841111e2286c047882f1136011c0e2847512e11f163bd8007038a25c402c882f1136) (ReplayFast.packedGroup 6 0x48a11cc4510be908d628e8dd2830318a4093c4eb0cb10316140818a813f147c48d408f846e092c3f7406587fe1612011c4110495002600480651126049c003808f0046009a047c0830012027c013808f00c2001c3bd83cf0cfd023e04f8027000e1b5c030808e813f049c0624009813e00240308127078102ee1648d12813f019400388830012199c44b84111075002603280070176060404f80091bf623fc3bd409f824e060405d809f000e0f3c0118027047208d44c1897f07561c1a11ac05f046a259c46085331cfd08e602d82570ef508d602f85310ef60eac45f8e7f12c5060604f8065000e262c44b89e3024e008c01388c900be016c4b688ed0a7e39fa05dc3d90175049e005802f004d03f602c84048187016439b40bb80ca00241d483cb1116001c2018161004602e401b803903f621e443e80d10d3210dc36d88a30a3a22ac31480ba813f0f5c04f40bb805a3a1c1f58dd2813f001c28a8ec5000e1b5c032831f062a090c04f80c30016011405d805b1e8e03f4093831f061a1e1c0eb821c824f0c3418a81fb03be276a07ec0070cee030a05dc065000e05840b28009113e21fc6fd867d11161a742018d2f017607ec10d887d01a300b4289818881870ee4003409f894e1274441831b011f129c24e805b083d01960038065011e027c2a383a91a05027e003808f00ca0ea436b800704720194068808f013e0f346ad409f800e08e403280d10302049c047816302c20f3404f80c3075a259c025867d00861a740948d2f026e04f448589a70e5e03f40ea89ef04ea252c287818a8187171c13d8063018506064f583ad139e1b744ff40c392c6273c167892880cb001c047851500ca15140614065800e023c11c809f0302049c0628027008a01dc339869b046a01944b3867d082e27aa11ac49d0302125425384a3000e023c11c83cd137e03144608127013e009c02280770cea34bc3d78e110ce61a6c15489eb077608d2154c2a90dad0606003808f0472060404fc01f004205840b283cd0e26027c4a441818472001c0118007011e1dec0c08417055314542a0856709fe0c7c18a82a90482168421084190b090aa60df8d810842384a0c0c04d00ee19cc6ae869b024e023c33281811b2a13bc29b88d1055206fc3154665804e01943324181872606047a383bc8ccb37d43324127811e049c1eb8986824f001c11c86811306049c3bd43cd879a3b0a093c3a9075a049a340c987011e199c00343c1818a009a11cc08f000e002c013803b078225fc11c83ad1306261c333c5450a5d08e61e0823901a2260a11cc00b004e00dc1e089010072251401d897f0032001c047804d0cce25ec0e4895d0d02150411c822908091a064ae899304f61cdc46f4667821e04ec2fccdcb0d310f060688007011e0f042fc830d062a1dec212840703920dda2fcc5470016009c01d852f1ab50f061e080d1000e023c2fc800b004e00ec4b18967075a0064332c94712e50f06068800b004e00ec0478007033a012c1e08d5b0bf209ec7a386650ce61a6c33e81a30a7e27aa332c01900ed17e600580270ace15044cf859f04710f060ce80d1000e0f0404744058a7e36121e0c00b0773129c24e852f0a820c6e20f827b863e0c541218f448473145418684950ace13fc2d0831b0b0a02bc2c340d1811e15140688006821f144c74c40e581ca1d5c074876281cb03b4075875281a31454061c3c10abd023e0388007063e058418a808f01860ea46fd85f904720ebc1d880d1137e03140058019006e00e43f489071292273c20982470a12238c02382310ec209ec03a80430cea19cc4b18d2f0d0e154c6788d13031634b422082a701ca043c494427b825204b448142398186023c00383a91bf617e4038816102ca271c1d689e3080608e436c8664847327dc1d689e300420ea418f8315001600dc6938913141a104c4768247008e08e403a80430ce625b4343855319e2344c6968441054e37fc4984239825204b408f8930818709ec061896d0772278c202853f04711016062808e8773023c061827b12da262c02583b9138e008403b86730d3619f42088a0c818709ec04783b9138e030c36c80370072244c4a985130d2210144d7804912623d2c0a489f6880b09ec04783b9138e030c36c803912a6144c010816100ee1ac433a81fb1a1e23f41c340c3800e05840b289e3080a030c4a944058772271c06280371226144c0268021000e01dc34886750ce626bc6978d5d086e062c50889f704ea14742ed85b3142a373449881491e950ee6003828f8a3e00ec202427b811e01c4003827b07720064010801f003a1b6434b828e877309ec208808f04f6199c1dc86d9007625fc2d389ce8773023c13d86670d02001c34b896311ee012c1dc80768d2f147c71443b992fe3d1c1dc4681800e19de00580228ccf199c0478071018a00e40f243b98ce61a6c6ee83b88ccf023c13d86d9006e199c48085a708222462333c27b011e1a0433a86731a5e1a6c343841100da1b6401c85070cce00dc038831f02c20c5433b82471a2607ac17882b70d2e25144c3818b077e03b43e346978aa6236403685a711d224dc1df844119e119de1c980bf0cee169c68f4681826e000233bc4a7093a12542518f4c8ccf247c075818a8ccb02ec10d81e4851f252448385210436066c14781e884f7023c13d86650032))) (q (q (ReplayFast.packedGroup 6 0x15aa694c25506dd23d6169836e918b37642e88eda82230d2c46240c585e20442014c02901890c7e06588f4861b0c7c0048571061a088a0fec33703f9349e2618f0a9a3f1344764461186b2184268dc3431d3934561aa8f249a070d64420427182c609c2154c517055133c62298ab699c30d541a983511091336e14e8e8d053527ae4f38b09165208bc58749e793d6279c5e74a0d81e22832411c4cf099a208a665c4cf0f09331e1b483248f8f13642314497892e1f1a55bc06b074d29be2a984fe844b08941c54a2d945a2a7c5378ab6994713cc1d34c39868e18e25fdc4cf1da92e66188830705392d9e701841e966b005400780b681ff035c07f41978686087c0cb82229593132c31c4aab86763642079c0f302e528b65168c51075a31b2537c3ab155528b61d783b1189528362188a0c93b7276c3b84a259a620e2433485230541129e2658d050122129a50fc5170a360a7250dcb7f18760ac45ea42258082089250ac75502f705ec3ae458d89ee1632508c26706ca0b12506c2691d1d16b627985ac9413095c14e49ff82a211f2013c475004d27ee30b82671cbd27de29185d4844b0d0c01d803f044927be1d384fb086905f63bc817d0eb920ee17b883a93d708c41168bf093cf08dc60b49e389f615e627985d4836f07b42e48579036d277e56d82071749276e3558782939f1d540bf87788f8f127c20f475985b61d6214fc29f0f8d272e16e87ac938f15e419b8ac893870d546658eb2888b11143694115822a06d416541078996041a4dfc5590ef5224e29285d682a701fc08b8152831f063c44942bf815603d40b740d9857e0362067c0150026033a4d9c4dd082235224d7c2f90ced036606c89a78b7609ca498c33109722d9a0b8c4c901ea05c2088c1111261268e66c8d64933f0bcc78046c3822e016c0ad40b1869202c20ffc32f03fe09f413b86c28c4315d43104993846e2f4a4c8c3270509262e2ba866482e302b40b84219843209824c3c32d0c49189e68086269307240445b497f8a9e35b24bdc0eb19cd25ce2048d528c43172c310497187b2383a313c3330c4d25b6292805e92cf3c7c79b8102815f063c057496386960c924aec5230bb5256610e85670a4216124abc357173102be057821c92ab16f4218827285070994141495384b206a41b18cfe87870f0c04642718c3209c4192494f802a003c05a494b8cb231024a4c3330e0d251e01780b48bcf042c2f3488784ba0d7c76845cd86ca221a2e2c35d05da0de2278c5c50b9a13c24a2c54509fd250e216843a8b6716cc79985f2926b24d41dc493784860bc449ac319093924c6136849c8e5b1cfc170872c8bcf0d642f38da1092924ae12e837e8d871b0c3a28620925333e475949238a36088248fc4f30bad246e28b85d6923300e401b829a922f0d1c464837a9227194c2ec459b865208222cbc5970b35243e284818a92170ca410549078ad2107a481c00b01fd2406008800b016d12066908172888b120422248ff8806162a47ec51d0b0d23de2a885f691eb07d41f448f39b761882478c4db0c9d23b6290858691d316642ce84fe91cb13e42c348e3919a091246fc0b907d12326464853091bb16cc67e85d4832710c425440fb868a03ec0c948db89a2179c24a842d02163b4a14fc29b0a4a0a7a0dbc337041636ec313405f83c607ac02f81b691b336a40058db691a715642d848d18a9e17ca466c5510be51fbe05282190fde005a21ec4850df210f2464c2931e3d23162658d05043218e2460c1151db122fe2f18608917732bc1bc488386ae220a45cc34301f602ac0b741998686066208ec05d023922de017808c8333066428b829c916b150c2f948b38ab216ba457c4350951229e1ad8eb285130a2419248a3987a2e5409a8ac0889f152422785f2913f0d841bd409780c6025a154c1990551226e2a085a0912f097c65f489381560872447c5e30c7d222e1968622910f17b432748838bc63bb243fc571041521f62ac860c90f31704303419383260a6a43ac5df1c4d1d4e08b839f08cd0fce1c283f283e7186c0f98324816302c43a9483b831a078a417c0cd1c5d20ae2e48b348fdf078c02f81ea832f065c6cc47e99b52002c6d347c78baa0a7a079c0f301f6005a3d7c5250ba91e1e01b8e168ed30b6c40547618356020c0f345bf86320c2c14e426b84d616fa3abc269002d1d4e26481768ea305cc0ba8037016d1d260ba8173006e369a39bc3671a350a8e27b84f30bed089611282a28e4f33340c5472389ba19222cdc59b09fd0f960f983e48e270d2405882228e0f15cc3a8422586320892382c18d03d51b8e1ad87228db315d477246d780a2370a321c4ad087914461ad8642818b144406246b186ca3c3a34bc07f1e591a461a58e9e8d0f0d0c749461380a237aa2b2c6130ac912561ac8494880f137c2034681805a3a1a1dec0590779047e035811e8cff14543a4467786823c32333c4c31d7119961968cda8c5736342fe86011871171e0b0870484af148c12b453786823c22298c4cb1e61144e1ea8e528a1f01b467844ef808236e2253c1751e6e02da24ec1a91b6512562688bfa8833153c22b83a6880b0d2475b43cd8cc217621e0c8c7118a12a21ddc2531ac90ee61b18a6e86370c641848e7a85530d0c663829c85030cb4651427b8096377212bc03f0721092e02e80d3027e) (ReplayFast.packedGroup 6 0x180444c4005842a23b2000c82d03a20c7418b82c50066186430b80050002234445440018c32185c00089770a9e17ec228896a8003012c064854f142e24f472c81350d4619e411d89d900020a961d48e7484770ec411d40c98c36186430b84ff0a4a032448485fb08a2186424d8617094217cc23240c98c32185c50b85fb08a227e2002c82d03a20c7418b82c5006603244cb80050a0e0a941ccc3af07622702152c03310ca2242002ca230c32185c00285f311510016152800507310a9630c86170be624f2002c2ab026a001438b8e5913c9001630c86170d421a8c1528679000a01e422080210bf627621ccc6190c2e0f1a064c033144620b40e8831d062e0b1430b852b019225bc440892112d225dc1d786b70ce6357470083988d6f04d41d78000819300cc41681d10d6e152450b88a9127a27cc1d78e59026a032435146b78066288c41681d1063a0c5c16285550d6e0aac49984f30c32185430185d512751ade29581d10066069435086a3054a19e437286b70882231c4f2892d112204d4002890d87520ec473a89c0918f00cc1cc83a910ca0ebc45ace750a0d21961d4803311320eac73a888c909327e41d78894905b0c7418b82c50066126c25081e901fa20b429585410a8a11ac4248579147521265118317063a0b1445a884906420c5c1218617130a25a44f682ad045e211a424c321062e090c30b8849124225d41578443108e164c43248498c2e01f415686a30dca015c49c8847045e2492423c8470bc2212245ac321062e090c18e82c512fa258449389a9136e0ac422188c690bb27741d688ac905b00cc0f487198a36186c30c84fe8af30c3c18b86150c2e0ddc32d41cf92c2249c4d487191375060644a89e1075a271207ec6190c2e22d2019c619062e185c18e81bd03a603f40198181058a073c4688579063a0c5c162849b0c2e128423185f48af30ea47228e75063a0c5c162882d0756269430c86150c2e180c2f9857913a920b618e8317058a186430a86171352180c2f9857913e1073e01980fd03a6073c420882d121a217430089a890bb0eac42e490d93e60eac4ec482d9ade20b44dd89098c0628da416c6011b1d073e0de81d30302073c416831d062e0b14187837712d626244d68a0506da0ab440348c7845e211a42ec9d90c022692416c03301fa074c0e7831700c20c3c1bb84930752383c0b9808909d6092e4de86011475060607e83a903a606f418b831d03023884163824b03a603f41d481811c4221040194181839e06f40e980fd00660ea40c08e7500ba0c3c18b831d1086051c22a82c706ee348442e83ab135226144b489f3105a243242ec30f062e0ddc18e82c713b225944d28981121220b61568d8a83030c5c18e882d058e0604420cd8d135920b64208843132e20b44c4484393c20eac4e2482d89e615244f08321062e090c1d4830f075625ac4d68a01138a08bc1e78e191b0a0ddc11188c706da08144164841875235aa35bc6170be900ce07e81d70d6e00cc1d4868913f11af622a89f88d6f075c0de896f0d6e27940e781d313620c5c18e82c512661c5c15586a10d7a26344d88619061e0c5c30a837706da357c42e82750b96224c50946b7839e075c4c681bd12de074c42186b712de26c449982ab063a0c5c1628321133a10741218840933b25bc4d8893305560c7418b82c506423552421c1d7037a25bc0e989b101fa0ea40e78321062e0c747108a17058e0ab4421899d1aab0904420c98d13620c3c18b8840933b210c0eb81bd12de074c4d880fd0752388450b82ad063a0c5c16381cf131a0c84187841d048621061bb836d1081210e0e781d7131a06f44b786b7845e210c50743c78be625da125c4530303051c09040fd83a6073c0eb861501fa26344be86031332149430086b7133903f60e981cf037a075c18b831d030226c44b783c713ca016407e85df0e320ab403e82c713f224cc35181470dca3554220824b122a26c4187831706ee362e1b681390fa903f60eb81bd039e074c0c083c713ca362c07e896e9b17075c50b83c713ca06f44b786190c2e08bc5078de1054e33ea4cbc61b0c32149c27f43c783ae0f1c50b8e4513f10f1e0eb81bd039e074c4d8861b0c320c5c18e85df058e0f1c27f88e18a4a17fc5094843845a107447743c792de0ab419083170a96090c507822f10860f1c4fc41818302186c19083170c2e23842d389b70a9634942d048e18c36129430c83230936124c470897f09fe152c2d386011461238629085250b52180c510418186420c5c6c58997030226a44b084171b3a23820c0c61b0c2e3bd430185a90c2e18040608a37140a060451d4d8f8bfa26e26c6c6011409362e2d389b70b52180c50e8a2f0c2e28040c08a349b0b0f3c4fe450793ca27241d688988a0b141c28289d4884f39d4213852c9b0714fc3098ccd01a1188e1a086229b03080c0c44d7f84062b5a226c4e7089935f62bb85750f8135de19f816e80af015c221839a9abf04cc6f84b5f958204ec5af4d5b80b602326aac53f1b15353e016856e9a8335741cd49038026240a45dc33d1175334619d8b9906f518ce1a086328c47195c31a45e7898a05da25fc4bf09c23434668448d84ca179a21cc3410cae0df21f6cd6311150bf62e484bb0c1e10b42668d4d0e121c2c37c873b0872188c30f82fd07da123269ac25f067a)) (q (ReplayFast.packedGroup 6 0x131427642918406034213fc2031b0509ee20b8c548477080457040578a76015a111c4171575084e26a84a883d333342b741d18b9212fa0e7cc1b08862de20e6c4f309f216220dfc2ad045e068203cc049003e04d403c41bb84ea175a0dcc3370aea12c431241a58a1a36020c1c4c30c4505ae2a78dd08287092c50c40e78c2a185c07341278bfa27c2079c6190c2e154415c85f2819328642fe8a3880ef13ac03b40bb873222441d5888c80ef185430b8658806728543c0401d8bfa2292000c321062e0c740198001037e06e40dd8077075200742a9850f132e032407980bb13f103ce1d4850f0aa60c8418b831d076202ec44a40c98752143c2a98321062e0c744e280bb9a4a33c422880ba803b01dc00e8001037e00cc448890d13c901de00e8077000206e44c281bf13ca18642d485a713d227b4061c5210fc501de000804f0a4a06ec0dc81bf00ee26344be8603133101de000804f0a4a06ec03b8001037e22c44fc407780ee169c20889b680ef180c2d38411145d01960c189ac809f186c30c8a6e803b00740198001037e22640dd88890c32185402786030baa2292027c001037e00cc00e88990376222429280c8803b0e4c00081bf006600740798001037e00740268393009e01dc373867b00ca006c465816b13f101de02789970a56375a027c001037e00740268393139200840278065800206fc109404f809a19cc6ae804f142e14ec1cb404f809a01042208394803b007400081bb0372013c2bc8a38809f186430a87ae803b00040dd81b90039010630c861700810076301801c808315442f84001800225ac30a8617024e25e2002c6190c2e0192001c6190c2e2342000c0330002073400288850006010445285fd1152013c45640658a9e11442f8404f8c32185430b85a71142196c1768cfa8083073c00040058006001402083af009611a2020c0030002073402089890b4e280420889e08083000c00081cd039e013c02085270dba050c2d4861b094a0c8c24d8493144227a44bf85fd0181013e00081cf000a1a8c33c804b0006013c01083b100ed013e30a8617138227542fe89dd13b213ac11c82ed0cb9001602580030002073400283b1075e013c0e780c3032a012c0a18dfd0cfa06942088064834b186c25283230936124c51789ed12fe17f451841438c361294191849b092626144cc897f1ae5030e0a180c31301050e33e80c3138210444e840c389de0104190830f0185013e4c4867d0475001600086190c2a001400081cd0006013c0a18505009619f46fe8533034a0a9c2d481e90bfa088c010827b04a608ac025867d0a6606942a686750cf2343c0e886d48447186430b89d919f627420f4ca2f082e23e20e8c6150c2e173c2e485c30cc60f842b2874b110621c41798858839f186430a8004809f00040e6804f0287185430b8989024e2682032c41711cd013e025867d132e0104001800103aa16a40278549143a1b74500404f8b52012c33e8dfd132e149c30d86150286152c02780650181050e4cb855504fe2872027c5fd132e186430a8555082e23e4002c2911125000e027800103aa00cc44c896f039a2634025800513ca10442098a0f11de14e433e86a319aa19e400140059cd636740028a0e809f00040ea8033113225bc02581cd131a0a944e48507004227e42088a0f045e19f434f86a30d0a19e420988ef0dbe04a4027893300d6114c6d881371229030e0b586dd0445001620b88ee8003050c0e780050002186c30c86170186074427f8525142607a422f85f083d317fc50b41d18286073c061899712de001401989e50a0e08cc50b88e103a1030e1e381cf028625bc025803303d2000430b852b09e607442a785490d7a17d415381a50d4619e406188cb0036084e019807701e70ea445a40c3941e279401980390426066c07988ef01860ea470c850681e7084c01c830f0926018c04880f31b6d07460e78143000a285c30c86150c01050e002800100660c3c24d8317063a12840e8851b042a1c642a1855b058e1a843eb84610af20de435b871b0c320c3c30a831d02860a7a3ebc30f062e185c2bc83790fae218c43085e114751f5e30b82db10d2178c51d471b9ace1f5c16d87d88d6f3ca442d82d710a11a8628d82151cea15e442e89f4878f073c0028001006622640e8851b042a22443508997078d1a86440853f00b2221419083170c2e0c742a18541058e22a412188a100fa0ab411786a3108e1b9474a43c7842a224444086190c2e0f1c45482330302140e22a85f0846714fc02c86190c2e17c411985f2878f224444082ad1d46378210ac61b0c3225120e7c0050c32185430187af0c2a185c50181271471060e3018a028193180c452401d8af226f2002c9ad0c2a185c09389bc80030c5c18e82c5105a074400089b1003a26ec30c8617000a33ec0c189b4803b00cc000888912c2012c493882d03a226c438d86a30cf2032400e83a9076239d44d2401d8bfa26e46ba8905003a3a5a064c82d03a200044d88961124e1c6c34e8d0f0066222410a8213136a22f406489a5054a177c0e784110307168c4db40c98036140c0c14001905a074400080c9078e25bc499804b1b2604d435186790d42272401080748d43074430c86150a4e18062ff85d514250f1e3008000800b186c30a8004847727844e28a010a96265a064c1d10066) (ReplayFast.packedGroup 6 0xadc176846509d6369205dc3af017627cc0928126803b02ec092801c81cf01b400280e70286257c0918321062e26242758da50ef60ebc4c28d2505da344a0a1c001033a07940a189ff1311050e275898881cf039c00241258c3218544fb4123838e221208dc00106420c3c10e8dfb0a6501b60e480050c360c8418b86150c2e01b42a2808f00ee196c2af83750a2a262450085a513f9023e2a2841d0b42196c12e824080db001403b861b06420c5c30b81db00da15044cd406d800a01b40ed86170c2a077c50086590846350c0c0896b1cd62622036c06d12d227cc29e8001129a186c190830f0c2a185c0ef81db1122261400f804b011e27a4286820303121a4c34d81a30cfa08a444d89ec811f14542c3858508060872036c49b094203f403680678576018e03b8462808b14fc02c81b0800b018c50c800513ea011424d84a1011e046c07980fd00da25e415d853f00ce118a08dc08f00c6286400289f5008a126c2508a3b0a76046c0e4846112f2019e00289f500b2019c0318a19008a00044ad81df03b622b442e89a1003e14646f68e19123a235c10081231a821a4a091c00112b6186430a8029030a06ec51c411b9476018c50c800513ea011408d8941140e07240ef8979115a1774712891c8237281c7168044811f018c50c800513ea0114220806d1476110c5038e2d128101b630c861700d7150c2f8406780c628640228067008a00144fa80631432186c30c806b146a15040ed89a109fe00044ad85190a2a27742a68a2a80d7018c50c800513ea01140ed8e6b1341019e0e4897880c7281c00289f5008a01ac4568063075627740ec83cf134216a4515406380d622b4022806301e625e400289f504661524033406b800a01a44fa4063800a27d403188ad00d30ebc3bd406394761dec00289f50aae0eac03489dc800b018c0028a190a8a0492034cd6f019100165038063000a28ec2088a3500d2155c43b80c880d30ffc2d18a2a80c71dec4ee804500c628641d888ad0822019e51a81d90b4e2682031c00112b627740168a07008a15146df894100c622b4209852f03b623ec51589a105221a6433c81310dbd018e0ef8044800b00145034045808a26f403180fd147617fc1cb8a3880c726f430a86171432180c12588dd14710116031806713ea143c0228a1904961144503404580c6019c4fa8553008a0c5c18e8a071a7e33c4164406780c6048c4de800112b6186c1908619061e0c740338a190a8e13fc28b85190a2a287c0e28a3910ba28ac4d0821f04fa080c4184067937a00044ad8123115a007c1d7850900ce250403c86751a5e050c0c5406780c60b0c1254063854e26f4000895b024622b400f83170c2e0c744bc82c7058a38844fa8def0d3a34bc2b78a39140e050c22a818b1c96142450c4045937a00044ad8123115a007c18b8617063a0114153806300ce25e4162811b00d627d46f7869d1a5e15bc51c8e4b0286243c50c4067835e0112031c317063a0b1c03482c8808b26f409188ad0c36186424d84a1008a01b403489f51282018c51d846b055e110c43081b310ba0ebc27f85191431018e30c8617119901160228a3b00c6000c4fa406392f214fc0228a3b137a00044ad8123115a007c30c8617140e019c51c856f0d261a6c1de8e051282018c22a88fb0bf608dc2a48a3480cf185430b88dc808b25e402289bd0002256c09188ad003e0ab403e869d1a5e15bc51c806700d627d40478de080cf26f4000895b024622b400f8979008a01f434e8d2f0ade28e43518679055a250403c808f00ce27d2047c21710b9019e4bc8321062e019c47d8411011e28d2091ca0702460e1c0e585038c320c5c30b831d058e0b142a18502872f186430a8396870f048c30c8615070e0e5e28b85d4870f03f451d89bd0bfe28e2091c9bd0246050e000895b0c2a09d413e858f1471048e50c8a07028639144fa800112b6142409189a10c2a0e5c6b789dd005a0eac0c586990db60e1c2d483eb046a28aa1cbca19137a180c51c4123940e0e5c0ee8a19038625e436e89bd0002256c18b831d1c1e247405e86930d3639644a081470d12003c01a89dd075627d47228453058e048a1cbc1dd1432070c4bc86dd137a00044ad830f063a004c005807f00c201744fa894107561c5c4ee869d042e34bc14e80bd072d1b7636e86e303ba2862371c6e3140d1c66018805d027e0232371c00112b626f430c830f0c2a185c18e86e3123a0a6c05e86930d36396430189411472092c22a8db50dcf13cc2f846e3937a00c4707868900c2250472689f48dbb070c4bc46d5967e296c0958a6a8d7b0a3c4ae86388d6f03dc76346a18bc23452342cddf0a2119ee26b86488ce7196473745d786ba175a331c2e71a75197626785108c4b2c444c98c248c470d7c12d8cfe8c03194c6a445d785ce3a122e1cde3037115962bb86e28a670c84299455585de33da2a7caa9156a0eac562452b84be14aa2a6ce570d260a422a5c25f067a32aa299c001043d0a9612d82a48a570cfc1bb413b82762d02293c32d0e0d14966f186d28a430b9c1bd4507867e3b4225cc4b90a0b173c67344ef869a05da25fc5c908d30cb476043e1866633ac6ec43c788862e421d4c31b0d0d0e6613382e706ba0b121cbc1031239073e0e78c0e872b134c2314379867a32ca15cc2f515550a961af8d70853f))))) (q (q (q (ReplayFast.packedGroup 6 0x11a62e584688b73308426281610c2e135c2418123081616e425446f58dea33642c2450786ba141a3e9c6550bb106be0f78259035d1ebe210800484d709ac27f475f8a460e22135c42f04d5192e26e864a815b100412b40a7814e02b400b47378a2e145425c471b87461f1a1cbc4cb072d1c5e1708eb08c97198432546e38d56093c4d1439789ba0e5a28fc6f90e1635321c8c5e10dc501b626e806c84af0d34265803b010e00fc12b83910a3e12e2389ce3f09c11b8e17086088c631b8443b86308dbb0e8c04646db8986195c27643818ca20e02358c00509511a063348e890bcd19961c583890016328a331c061011919362e084b88c43104463340fd86ce03f230dc26705d61ac2301c4910f8d18061a680fc8bf315cc18245dd8caa13b21d7c33b1b0d0eb61d78c5f075a31e21d7c3b1075e313a2dbc2db05ba0b5c3e945a9898618e21eac03507aa38aa1dcc259077116161948d288b0712c46678ece894f0d34253406d86c20d04263806c8afb0c4467945798ace241a2a9c02f00b6366420288b68aa308b4028819e80ab01546f9454d8b6e18d22a4c69500510c8619086308a6b15dc0604533868627ea297c73f0e8a1ad43688ee28a1b0b7c19686651ab20bfc680446985be11a2284c4c70c71140e209824489df12c42e58d630da512e61a68ac888f713ac1eb847a825b2d340968a94891b03b425c448985aa123220ec35d0cc50ffe187853287cb15f41f241ff840e07fa1fbc2d718f90fa605587ee83fb183c0fe43cf8682349a112c02504490f161978620878309544c542a98a2a0aa21d5c4db072f0d041b0806d8ca601b430040fd8ca203f215bc24d056e2ce41168bfe870f18544b1437586ce0c921a3c2d304ca2642149c29305f50c861a385da828b05140a88464859318a45cc42c3896e17241f642bb8ca214c2043c4cb09dd020615d808701022dda043c2b1010e2f3215dcc07010e2dea15bc5910c4a08c41178b0c855f2d3c5b2827d168d0a7609c8a5485370a6c54a813914c10a6e09e813716990a3e1478131026e2d02147ca61025629c2125c13d02622dfa119c7410e8a1ab4368890b06020dba10bcd3316cd07962088466837f2dac5da41bb860e0b12061c36303de091c0b08349064a09b413780c3036702940558016836330d42ff8c92816b35f43c885730f290046008800b016906be2c1871283470fc4244843a830b093c6b241818b9e347a0b5cdd91a1a35320a1c59f07ed049e1af825d197d01b6036864a824b0e743e340c383de090467780c30439032e0f780a501960fa2091c4d70caa0d84325411b8b3e1cda07ec4d70986192c036864c817b172c16f83ec811f011c09e8074810f0abc1558bd081032dec1568b6c80f3021c040801680ef024401b83c480db15246a58d108037011c00d807480cf14d40df403b80760a3c1c885230c710076024813500e90016002807700390196494828080c710b4027c4b711890076031801d0c36019c027884100ca05ac047404f80da019c031801d000225444d689c5011e013c05e8675108238844978079112a070c4c485a70822280205ec00112a200b42848d0f1a5e1a04068818b01fa14742bb89fc811f186424d86170942337c420406d803a018c033806d0b820192036ca0300da210c02784110a3a28042d189fc80db186c30c852309fe1544420406780c6155c00e800103ce018c00e8001061e185418e806d00ce1c6414d858e80cf023c30d83170c2a0c7416289ad12d624bc1558e590d3a34bc05e89111d1a271406881fb11fa019c4fe408f80022542036c01d00ca018e031806d03ba023a07ec9ad04fa280a079c0f30aea15cc41940f390ae15dc41a408f80c601b400e808f112a22241cb81c5114a140c07e85ff1151023e002807700022544031806d003a071404780f30236048c502811b0246280c18e8317058e0004187829d135a25ac13e82ad109d048e18b831d1c420b1407e411b803e26b450189e10ade013409e85f881e70e5c031408f80c600740008619061e185418e808f030203cc746829b123503ce00f89ad14062784073c56f009a02ee09e850a811f018c0368005003a0714000861b06420c3c18b86150c2e0c742a28747053a196c047825d135a104c501896b140223ac13e82370f3101b6002801d0af1019e2ba880c803b00740368063800a01dc4fc401d80da0004073824d0176007403881e4803b007400280e7082201dc2d38a00803b0014073801d01e6018c2d38a3080c7001400e877b01ce02ec126811b00ce01b430b81230bea018c22a8849108601740a280350119018e24d84a100c5048e002801d0ef6039c05d824d0236019c079806d024613ac1768da4824709341908317048621244b581230fca2802079c6190936185c2508077140a33ec6cd8e3280cf186424d8617094227cc0798cfb00ce38ca079c12512d20934190831704861f944f6401d8ef603cc00e41258002253430a8203040227a447f88c281e7039c00280f300ee048e00089510406048a079c00501ce0934079811b823601dc42141239b0a210a079c0050bfa01dc252830f0936124c25088431406148c7468e1902e624443af83c08177039c126800501e6071c09180bb115200743bd40bb800a039c1268123038e03cc05d877a824703cc190849b062e12842878d251a26) (q (ReplayFast.packedGroup 6 0x7bc1b1822a8b73195409184d70906185c0b084c50b720a7c2058ee68c8705841a48176865f0d0c19744ef8bca13ba105c20b0ef9171612f85c4841705fc10544af85ce39a2105c83f139e082c1b084af02f6220419d8642895f082c0bd839711121dfc266870d099a12bc270870f0e16200c37c86ae8e1b12bc3f5870d0fcd22063298916907f1de4105833d02f63a84321473384be0b92386cde312911b1617087a28d5f173c4bd462583ea2202105c17f04150cbe0c6846884171de43c28a15065e1894444877f1a0a132c19f87510126026c30a81610ee215dc362874f0e661abc24a8777075e082c3ba46e382161dda312c61511121dfc79b8f1f067e133c25784e10e12330c24a865d0eee1dcc1ae81ef01862104417432f91120cbc3bf45ef8cba1e6a197c4cf0f0620fc25784cf09c21c2466184950eee1c2c39d87091986189445386e30ee50c0610885ee84170cbc2f08eb30e1a0b8430583010b4e082a3f1c5e10fc511de23b8b92901f1794407488983361df2434c329064e1e22430c4df1295066e0cd8869139d066e0198771142a332c4e78785095e21840cd870f0eee1e0c6828f37016e07d442a41e78352079a442cb35020522061b18d8690ef1d7404e877090e3210408146e385ce1b8a369caeb0da521864e7886110d328543b7833f0c852196469877a90c7163c60f48618efa1dcc43087848d8b12bc37986c51df1218626780330aca1dc242acf1f0c2a0cfc0b0835d075e21044b3483f8e1e1dc231ec4cf1bbe18f23b7c4cb07551b763b7809d0f2d154e6cb86dc852b154c6e44289852a0a2235bc2f70d6d0ebe1ae83ae877307bc1dc46e384b62aaa10bc4d9042d07fe30781fe83fb0b7c0fe4233865208ca1f4c21b07d1041e1a681068cc715cc4c341858652061223ac32d0dc5066e2678bc6810f15cc41f403d8786198a01cc19b007a00e404343c3805e0f0a186c00908ea0c32312c7751e361e0a230c54508c1165e3158c8a8a430d74290454d84be0cf477e42b78e6e157a138c6151dba132c13842a5856e18920f8c1f108cd09c62a685ba832314fc1cd40af83de064405781ad10aa20ba054c1ef015e07bc0c881ab0b2e09c405440c384b60a940da80c288eb15c423a485d823207922e6c5151245136e26d85cc90b713dc67e41f1885e17ca04cc1f10131079626c85cd0bda079242cc467085e367a3e8c3250fa2269c23246358c6a30620f9c4a303e5215e5af8c3c90ab09c427f484f89e63992426c4a30fa121060b18d2a8fab344c6d184668fa312844aa83248dbb005c0d98098824b049436e87c683e710bc4aa81f309fd1d6e0058d208a4733743d642258712148c11247598a8a119a31acb49086e302a136c34b092210bc31a826d1a211d4e196832b0ed9064e0b1819287cf00d401f815486eb176c2da846081530f9c054801682ef185c0f7837481eb0d2400b81b301ea05da3a5c7590eb519c617189ca8c230d240b9457b8af617be1fe84b88b6f17bc2db82e305be1f422f7c5b70faa0b8442645e98b9e172442a456b8ef20a043c143e787ce005a2a7c5ef0bd213fa234c1ef04b20872144c0010511113e6cb8386887f0d541ad8d02875b0eb42a743e79b2e0f9a0c7c1ef04b2063a1e1c031010d0cc60818017014a021a0c7c349031d0ace24b87c68227045c089426d8afe176a115c26d070d067603083c281ab11c43a9408186c23462019c4df01aa022401982f909be0354044808106c2345a040c4df01aa0224019833d19ea137c06a803301120be426f80d5011200cc3ae843f0f0602043ba825f197e39bc18883131a3502063c287730cba1d3435d859306b6332c0af83311a6a097c3bb85e30c22099416b82b5056604240ce822b0102113c602443f8f0a137c04480330eba0cf412f856b0eee3b3c3a5873b19290fb6267846881ab10fc1f689cf19ee0d7c0f7816101aa32e41a4864281ab185478f8f37070e03541438102887f0d241f68cf5087d190e3be88510f0510fe15f834907da07bc65c81610ef21df442887831e3e341479080e101de026c0528775002e0b7c2e7884f0f0a136c1b3843f070e1bfc1318671132110fe08b84ad0c8610fc215838510821dea427c4ad09be18ec267865f1a9a3b7438585711dd1044e089801687db0fb43b98cb90efa12bc1a48851109e1e0a428c4af0b9215cc6b0873f0e821d0c37d86f10de61384243848507ea3bdc32143f79d9e178c1fb484f9d42212666588478d0a1e12367c11301de055a0a9c0a502a6005a234cef30cb901e6238801700f23c9a1f6c9cf095a0afc2348f2119ae28345b88491091e029400b81170ef21e0c2e4888b0e861bcc36783a308d6177c2f683ed05b61dda367cccb1a9911a625687790ee61dd419382df0b9e11a478f80e107761b2436786f91d9911a63bc87750ee60d4c256878304a611a2421c2f1188d2106238839f08c51ade1a486b684df1a441bf84d5029e1b6a035c26f00d5002e009800b020507e600a80d503f120d62e7860c874f004c1d348338b9e03ac32145bb8afe15ec27f42bd857a16ec47b483185b60eea15fc349057d1cd66dd8734905b0d84295c2f90a55203667c8dd88573096c15c40ab81ea02ac6bb46198c3234f23f7c25f0a0d1f9674486691aa11f8e17084ee8fb3097c45d47d78b92338a25fc4b7097d) (ReplayFast.packedGroup 6 0x1dfc266808100da1f3425885250f91020604083bb809e1d521d5c0410af90d5e26c82b30b3a042a194c54705950c9e26684cf0fb5037e08980df002d0c662f085e510bd0bfe1c2877a857b01b43e44285887e212c1ab885e850719ac43e4277865a3afa0cfc01f033d09ce25d827684e30b8441a4251896e3ac211dc34904a10106020823a847f172c28640fb81ee03ea115c4d119c903e619380f882c7058c11540dd81ba09ca105c129041502be12c80ae815308fc054425182c209c211dc319057907e60b181f8840b0f2c31841fd864e14ba0d8c1b1018105c6516877a809f013c3b840ed8f8614443cf404f82e203b4027833f10a21df46858cf5013609443b9404f809e1e0a076c04f01d907461b086531d4d013e0b88341009e0be467a86770ee61594210877c830b12b426682fe809f05bc0e88171030a0cfc3ba82050f061214428804f0efa038473041d182e2061419f84ad05f233d433b88490ee506160c280ed82de1d743ba878301da013c24281d0830b05c41a0816f09be06140fe83ab098e10a20fec4ad0f0a07f467a8772830b1dfc2668775030a1d72102c5c30f05080610089df040a35fa100cbbf0476305203bc07702b907f62678684830b147c24641718ef21dc40b8818502de1dd416f83bb0f06276c23a87390e7e1d143b98cc30d6a1b441e081fd0eee13bc2ef85ed17f61e120fec5cb06520d441328285050607f4100848b138d0f0608c877706a20f021ddc16f0eea05c40be8f1f1a0a038404d859a849f046466941a38d821be40d1417182e21df20c2c16f02fa05c412783bb030a1dfa2cdc577060506160c2816f02e2166c2c784df0b9e162c33085771961166e266870f10050616256817d02de3c7c07087750a0a0b7c37f86f90da21cac0c28e7d0ab721d43b943bb9002207425684df0776208417a80bd1012177c23bc3650c950eee2668f1f01c20bfe3898504850b0d4447a424f8efe208c0b7878503ff1a843ba41e78aea21ca0dcc2f103cd05c63b8877902de0ca43ba825502e209843b9835303da093c3c184b1037215d43a08ebd0d5a07fc2cd898f04fa34744ca424f82e21dcc130816f0eea05f478f8d0500720384077809b014e093c34b877682e30a143c181b90e821ab412a816f0eea0ca40be85d102e2026c36c41718e7e1ad40b884c91c9205d418f80e101de0c242978347002e0b444608776850b05bc3ba817d02e23c7c68280ef014e0bfc78f84ad01c21384194870b0e221acc36882df0b9e0a1217fc4770ab6332a142c28505fe0eea290c09d0f150df608281631c750b4e36e87c283030d6c0c0424f83da093c19382d306fa06141a386c90b821aa443f84b889df0bc478b42f585ae13ba0b7c4ad05ea05bc4e743cd8bc2203a0b7c2f5079a05bc0be84cd1e42183a1e6c2f50a4205f479083cc8a43148479082f50f0a133c307c4e10e161cec2b5452182fa0bd617a85208ab7004c2cf882f07c63caa17ac77105ea06e43a186f3024e05bc26684e085eb1e0c17a86771996049c42387728a43049c03644ff81720c7a07dc34505ee03ec0008e6881f70bdc1a28267018a13fc46080fb002d021e043883c879b137c1e644ff82ca189223bc4cd0efd067e0258727033d01be0d5808300dd0fb62ad855d09fd07c662c8443170d042e0f8846280db05bc3b9810b00da1f3c1ad8eb30e9e1bcc2668d4c821701b44e784cd067628546a6870b0e760e5c3e6885103721f2c65c877080db137c03689cf0676042c1ae82e706f619641058a150f0a21546858f1f06b6084407084ad0c9a347a085c4410bea048426f87850eee1784085847680db273c105806d142a1e0c65c8d0b0e6a1dc21f5c4f709e617ea09dc13b14e106de19d85208337185c26e8e1e82df1dfc0b78773036e0fac0cd82f500660fb42b286770f061d742fc87410ee21ab43f4456599961dc42b2878487db00cc1f5819b1e421c045b841b782de1dcc1f6877d036e00cc1b0860f197a12b43c18421049a1dec2ac87710aea1f5a03bc07702b51cd604d825087db05bc3b98a150066222419d84c907da05d4380c09b0f061dc4128c1ed04a21cd40dc43ed8ede06de1f6878482df1dfc3808773110212b426f808911121df4019834501ee05bc04d80a3036e1dc2440c78302fa3c844444701939e39e40be466393c61d1a31ec8511025170e25885c285fb00cc17e877e8c1f0d84329899e8b8b0cf42e245bd89f6247a139c5bd04e518260ee837e888b0b7445f441b8bc2164c31e42798bca0b0a13bcde30cc508262e586090e521cac380873b088907fe0f685750c1e082413b81ff083508263078efb04f223cc104483f952e04dc5a7438d807e0e320ddc30903751fae3f5813d026629d23f5ca9902622e023f4c3351e21106e128841a80730d342658ef100710a0e16982828d171f9c34589308fcf03b43f3437d8d660df21ddc2df0b090c0e12a830281f30b7c1dd40f181e203e400b47e78b9e0d1a2b3c4cb19ae3b74086853089fb31843bd41c194d2060c29b851d0cae130c1a086150ea21624049809509fa159c0e0406586aa019237bceb30dee250a386c4b503010df63648184853f0c2c0fa875083830704534816109aa12a414f8b350fd23c1c21a41c186be0df41bd874903811abe2318467085e367c4714639869615fc28b86388457))) (q (ReplayFast.packedGroup 6 0x1eb201dc0390efe030c2028117069213140b9868d08de058430a80af0af638f438d842f0076058c2d982110b5100ee01c877f08de101408b84c5069232e4346803b0e36127c1d18e3d084a153c39b8daf1e56016c0b8406b81aa10a201cc03900d601041a28cf480d701ac01c8f230082020407d810680d73c8401cc0411e3200e2032c68d01361ea43d385270ae61d04378842507e61e9201cc0c3084600e4031806b018a033403d880500ca200a03dc0c3098a11040b08615069a3c7c68284a70ea203bc480809509aa12a44f78435092e13dc2da807b0b51033601c87fc818b01ac061803900c602bc3d180f30f521e9c3c487a50a4e0954053ccc511a501ae0318039018613141a4817301c2050c3fe880510021ffc1aa8385096a1bda031c425018500e601c8f19008100e601c817f00c500e60bf8039063220640be880680731de40bf80390c3a163c32d82df0b96210a01cc17f018603343c18d050072010422080c505e20604053807f1182045403581b883030104062834d0c2a0d8c262844102c20a7c3a88619012a10d410940cd8082101406683b882ff030c0a1877902fe1dc416f85cb078a09542ba82330d7e07f20bfc0c3015e1e0a0a1c0c3008211040b08349080a0afc0bb8013028505f616b85cf09a2376a0b7c1a9126d01060618f2300821dd2083c06d0066202c3b4827880c705bc3c24041818613140838041084a0b7c2e5806305020d4c39f82830fe5018e16f836b00c60f8407086110145041e06180410ef21dcc2dc878509a2203428840418082041c3fc40418082041c04082df01f21b2c33585cf0c1a1564212881a820f010413a810702fa02bc0b787fa815f1944057417d80661fda083c041020e05be26886a0820f010406182750f0a02bc3288f1f01c203e436486f90a0a12d421187c280830104027c42301850106027816f020e1fe4020804f02de041c61080e106b61c34410410784ea195c083416f8066010441280330fee00cc78f80e106b61c3440f404f809e108c036404f808209d4036804f10d618ec21288670fca0e1432d858f0bd231a20b5c27b162d013e78f80e1009d058e0638cc6809f204c3f884b503010106020816b02c6108c0274163867e07440b1416b806601040b5842310d905ae020816b0066108c437416b80660e0440a41079e3e03bc79b8531099638d439783cf01db1a441bf40c380661e02057c5311dba1474265816109ae3ccc1fe85db020e354c205867a8083010406180ed015d058e01985b9104903b613a80ed079e013a076c6530acd030e0208261014609d4061858b10d620dc2bb85e910c5030e40c806d0ca2159a036c03310290106020806d015f02042dc8828810300cc412406d9e3e3a84027865704dd013e01988268083205c019827504ae205440c84251022135421284cb1e3e0584328866705763b740a68f330e8e16ec4b983ac806700cc036817f0ea900ce036804f00661dfc0208785010201943c1408180da013c1b584df011201043c280330efe133479081fe80db01b4040816714290206036804f0102013c019877f096601043b9841b0f090206721806d02ce05f2036c0c3142a020403680ed0c3a0cfc02084df0cb23bba036c0ed0102030c057820b0992394419f85c700da05ac02087850fc61dd2057c0af0992394419f85c700da0f8c0b781630efd05be05784c91ca2038403182bc82d71dfc1f1816389b2040c3d78192815f0af402080af064e05aa076c9cf018702040b180c3009e010407682b90aaa1dd43f085830fbd03b63b980410fc2013c019877f0962106a061c16301021874061804f19720204019877f099a12c4020816f1bbe03b20b7c08105fa013a0b1c0810ece013c20380330efe133425880410f7a05ac27087a30e12335c66184930a221254291879c81eb0e44394872b19861acc7708640810303d43ae87830102058c3bf803302de066c3ba87770b9e0fda0b1c163030a32e40b7819b0eea1d54244877683370d344438163030a32e40b7835d069a3c7c682861512ce215418081f8830b082c3aa4163809e058c721804f00661dfc25684cf1bbe12542f741639a6a013a040c9cf099e013c01984ad0efe13843848cc30cba12543ce80810f5903d602087848197001469940c3809e01044304081809e032c265861503de010426f836302c6020407a84f3019a08ec061865e8103032c26581ef069205841b181630c320e1c07a88e9036a03342be4041810205bc02084df006602244e7877f19723c840c284cd0efa09cc3c1418589be02240b789cf1e4232e41a1863d102d0206040877482f71ecc29387b0828720bc713859f07550206040804102f90206040834d099605cc0708041139e013c01981850efd02f612a878a815f2224019804e8103010404080330f061dfc13a8333015e12c405e82f50bbe010426f84770eed02be019877f099a12c42f48eca8103013c4e7804182860204019825b067a389c2cf80af0c460c3402081768287050c0b78774828702044898081028604a41058a1509921e0c19f81730962038412e85070e2e1dda0a1c0810eaa390c02740af867a0d840a1859f0c460f94057408181020e5c04089af142902060bd8081025201b43ba417b810205ec3c1820b0992058478d873f0df6066c215883282f705ec040c3bb0066) (q (ReplayFast.packedGroup 6 0xafe6068c11108a2a4a15ecaf515e6211452142b9951e2114605429f860e381a14ec41104890a6e2c7806484cb09f4132403980721dfa0e8c18d0e0a0aa40e8428f8546160210fcd97043d0a0e722828285130a2408242858a7201442b1869d0d4a13c4739427b84f62e92141c50f05950a06176865e84f7030c2758ba684f32dfc6178443187509961328c7284ef131413c4041898a010413b4279807209de738877e84e715dc432426f86720cdc3ee426b85fe06140d186ea84d30cf45134265878e327211fc4bb04ed08ee17f8c5a83e307c46254233876a1dea0c2c3b70ef505fe1d9877a81530964054417d82fe05f2019c5710065038e29f80e281f70f446a1405b86aa03ea006c00d00b501460288184808308a4020422b99c20a120d3c211187102a61b380a881c7016407181a6842713146a880310e7907ce28c838c814f0c8468840898ef202243c281f30ef6108c3be8573014e0db412a82530ee21dcc04887770bc60b0a0f9c425011107ae2138220834712d40d1415585c61b12097c1eb0ef1037e0ae829b0ea902b6056812f01bd04d606b80db025b05540f940ad825a02b2097c12f026a2982108c4c30185026624f84310132005a107c3cd0efd082e338874a81eb0b842f084d101e907fe1ac81fe84130f142e5872c83ff0b742f184451dfe1cac23f843c83fb327c64785fd194101ce60589eb040201cc60a41f990ee1df20f9c28f0ea907ae0bc875c82df0d8c0b741e7867612ba0f2c4bb1d6107460f58ec503c106e60988a62836b13dc373419b8b7a38520cac4c107c6084a0c2c5391c7106060958b5082ff04dc0988b4482fb299c0958a7682f72b2c2d18ad082b3063410f831b1232365a075c669071600d40ac40d5896e03ac06a416397ca2fd42218b7282a7130c31c414d8a1e284207dc0fb1d65050e26b85dc820f0b8408341418862040a09dc4d308de1b6a08ac575066e0d4412a82d91d79041e26885e1041103ee381822a81ef09743b940ef89e6239206fc6d5167e0a72056c13b16fd021e043857703cd00ce05a8537006615dc05640d585aa09942e88626819b2bac30f40c5907e04f409c8a6280db0b8c03640bd832a09aa057c3ad0ef500ce01987be815b00cc3c940ab87ce0e2a053c0a70a4d025632d8c210cb102461dc841712a50206048894680f707bc4ac8cee8077131466b803a80f3108c334406f802a00e417b86b701ee1dfc1348b71057e054a035c2df04aa0f142ba823f02d208ca02dc3670b3e20bc79a403b80721dfc061846f0076163c00a8d790846162c02d406580f6165a02dc0b5192500ee061842301863c7c01d814b027e01941a68d05098a00e43bf816109a6185400a8f3707f612a4217846f015e129c3a8809300b6058c114808b06ae11746828f1f094e026c070877900f21dec037806a80f7170438a862b191901be05e82db0bc630ea035cc130ab2070c6198bed164a0b6c36b405b802a00e43bf80c309a611bc78f803b027e052c2538d051e6e18541a680af098a05841fd806500f616a4212806f0ae2026c070805b0ef6177c22e841f0b2201ac469871d198602041aa863e81031fb4181880480d715644698c8b0e3e1b04035407b802a00e43bf80c309a611bc78f803b027e052c2538d051e6e185403284c5084a01bc2e0816107f6016c2ef845d083e16443bd855911661c84335860480df093449a80a280b713bc02d403b80721dfc0b080c309a6131430a80151a0a3cdc1fd84a9085e0d3401d87370bb616a420181cd084a0ada035c5cf07e6214a01dc06300721dfc06184d308de0d3401d85a9002a34142628403039a15c403582d102c2185479b83fb095210bc35e809b1e3e0384057806f10d201e41aa82f10be601ec1b786cd0cda2192037c7b70f4615642e78c8a8077018c0618f3300721dfc23784d3098a13b431485c11e3e01ac0a082d1069a34140b08615002a3cdc1fd84a9085e1af407080af05e217cc211809b007601bc1a7886900f201ec1b786cb0cd621f43bd407b8f1e02f42f18abf191a0ec462c40798f2e1f0c2cd87aa80df1e343dc85350f7a178c3d6406b81860d3468284c500721dfc0b084d30c2a005479b83fb095210bc35e846f02b601ac22c817080cb00e43bf8f1f029a04fc39b808b00c901ae6828f371e3e03bc03c809508e2132c30a816102b6103c05683de80cb0adc2c0875880b70984609403b966a02dc04987d0802b00ec01c877f002a11bc7578404802b005401d80390efe14ac17c8e6f1d5e0d8436781b31a0a196200ac0390efe016c238803b015614ac3f782f91cde0c441b085b300d6037c00a806480d7016c01d852b06c21fbc2d98e6f05f200e43bf84710026019632c8d05097215fc2c083e880b700ec02d8673197200e43bf8d051e3e03bc03581b280b720b401dc0c3080a0afc009803b105e00ec0f780c300721dfc26984c508de13b4202834900ca01bc00280390efe045c00981610cb6332402d87d080df045c1cf806e80cb00ec06180390efe11bc2028117015e0e8c1dc835680b7045c0f2403b818600e43bf84d3098a11bc276803b0cb60d242c7817301c2101408b8cb90d1a109471e871b10ba1a042ef86470bd6191424f884d03e63cac108820f0d8614a4168855700b601946bc86070e561acc39d834702f5016e3d187bb04a2) (ReplayFast.packedGroup 6 0x3465f58845151901d663488451905015e153885a80ab2a6c5688ad315522a0c028804d805a07a2021ca9518562114617402b908a31da014cc5718e6211455e4019808600ac00c829d039214542088029046208b45fb40298032104c0e481db08220914014855d05fe030c211879e808700a402180c30056006420981c903b61044211824513ce0e143cf40498b4a2f02021c29d005600642ae8dbf0086011c024804d025203440948131000a13ac273893f0701012600c829d0a36030c27585a508222f2a021c1df0a36010c1408a828087155c00c83930aba08cc37787311b7e0a7401481df05a20a44349869b018613ac0c58a7700aa182a015c0290056008400c8413053a072428a804916162c9c6df8af70262010c2088b30809300a401580210032104c14e81c90a36015c57e8b09052236fc34c8af10cf2012471140578056157400c8413053a146c279841100ae2adc22985a51651015e02585a516022be4098804c80570064209829d03be145452584110b4a2932014c01908260a7428c851500522c642d28411163500a60158019053a072428d85190a2a15740148bb117ba007c1c9855702fe314c3768dbf0e422e2416785aa805300ac023802900320a740e4851b0a3215742798057003e01340d2812902621a4c34d80751c422adc2298c5917b614f4309407596de2e1c309847b0a7a11445c5405785022eba026c01f0a160692015c019053a077c28c8515154216942088aa2805300a400c829d0a32169431040298a3214546324019853a077c28d85190a2a13dc015804d00322eb46268a9d003e012c0d286990cf201d400c8519005615740a48e81189500660a485190056077c15e801909d62a7a00cc29d0a2a14640ef802b057a2a8428d8a790406145c0a484f7009a14042d28aa3039a2a9c54f81df154a14fc20b8a450c261a743518d2f0dca00a40c4818700ae297400c827514da053c6d542bd829200ac28c8515057a0a0462942bd829213dc28a85190a360a74015804d018613ac5d7801f0b4a0694349869b0d0605aa0a4c02b03be14645548c4f0a2a14640158c650056146c28c8bb309ee145428c851b053a00ac026801f034a1a4c34d8f4f0d062c7420b8c66809b07240ef8bdd150a2e7c00f81a50d261a646ae867917c607245ec81df150a2f6c02684eb0b4a2f7c0e6841717c22c1429d86df073604a4220847a80570a740e4851b0a2a157401588450042052415e8ba117ce0a4434c86790b4a2fa45f584eb01a2105c09486df160d0af60a4855d0056211414e851b0a2a0af41cb84eb19023d3c34e8d2f069d0e5e015804b029200841cb867501a201d60948074872f0524015855d108a0a7428d85150a2e34bc1cb8c7b176e0344014814f16b10e5e14885a517710af60a4802b00421574422829d0a36105c15e869d0d4634bc33c839709d60e7c148839915fd0e7e0a4802b00421574422851516420e6606881290dbd0e5e015855d108a0a7428d8515069f2ef41488c7e857b05242ae802b108a0a740ed85150a2e0af40618417069e3214205841509ce108c72e8397000e2c844f484a90aa2112415382a2872f2c8c27984f70aa202d415383ff061a3b9c2fb434f8a7a1c9459142bd82920a0627580c2839b367c3228280829315740158845053a07240ef851b0a2a13dc0e68be5176a0a44349869b1e9e31c463b8417163e154430982a70a7a367c63a402b853a07240ef851b0a2a13dc0158a7b150e2ab41cc829081a3157423e402b805607240ef855d01a20524544814f08fa062e0ef81c909d62a32068c02b03be146c2ae869301a229f40a7839708f9034614e81df0a2a1574280802d01a20a440c58e9b03f62ae413a8a3f029e11f4111c037084622120a4c55d03be0a7428c869b1bde0a9c29f861300b219f46ae81490322110423c8223149100ae14e81c903be146c28a85170aba0af40158437069e2ac45458ac7034a09fc6c48693149e1a6c33e841715990af652f8a5914ae298c02c802d034a09fc3498a410d3619f420b8a64829314fc02c869b1aba37bc33e86130322110415182bd082e2aec5678149056229d215eca4914a2052415882bc87331a4c34d85a5155e105c52385510c260a9c29e8ab31b3e2ad21cbc4eb1505064602c8190853b076c0e481df0a32157414e841305720e5c15f839905f211f21ccc417081a146428a85170cc21cdc1c68429060e0c2c1a58d07048623621cbc55d0a32077c0ed829d08260ae427582be85730ae4607438d8a1210a214ec0c303b6077c28c855d071a13ac15f838d0392076c28c84eb053a0e5c1c28c0c872f108c20882a50fe90e3628d81db04f607240ef85190a2a145c2ae850118322f3c60a8a8f181600844228c0f070f2c3c1428411182d01ce0398ada870b157417f43819d2211e21b1c4e90d6107360e68ab886b7172c36943578ca239721a7cbbb108a2a021a6c46f049d0d1e2f08eb318c618121a2cc8718de01a455c4337959631fc4228c64864f2ae4190cc530f8a321a181cab90603314c0e6c84518dd029e27d84f3039a029a17ec2db0bc61b1a0dcc1b9026e04ac53941b983722d0a17ac0e90fb90b666a18b5285ab0b9c19d8267143e16040e2841c82732d7409c8c34847708ec3be42c38732388420e4107908a2a6a07ac107025603d20b7c11902dd)))) (q (q (ReplayFast.packedGroup 6 0x30c21184f30aba145c28c851b003e00742d28047082e01545e582950b9a081c57740478046146c2ae8b23160621141488a530d26072c6ae8b0d00b201f40268b3c8053008c06185170a2a146400c801f18d2397421180b5075235e200ec413082201240e5850f005210242088005003a169465a8bcb15a22ce451980471936039c036c44d00d9007613d808f152600b434c8679183a34b400e8b7c80930a94014804917a616945ff4049816e02ec29c80510092068471082ad167902ee6128cb5167217fc2a88cb7055638845cd40b78d3a34bc04782910b4a2f2a047c27b1a9e309a014cc0d0b4a319a00fc0430046006428d85190a2e15740ee81c500522aa46348be31766007c2b786930d3635746c98c6b009a313c20984111c420124633404d89e613dc6f78de9032100a628b851b0a3200a4068807501762a0c55a802d0ade0164026405599022114568404d8d261a6c6ae807d1bde064456a82a708820a8a014c0c30846145c28d851909e6104c2088055004200a464d8cb517962ffc696804b0fd6039a014c4130a2a145c0618e5d0a3613cc0268047011e2e8c60080b501ce04a4014404d965e2c0c696804c811f01443518679011d0156529805515190136026804918022c34023818a809b1a743518d2f0cf215bc0478b3a809314e40288e0515f5010e2ae80230032146c28c85150a2e14046238bab185a310c0168043181207740e28a9b17ae2114618841308222c541428c448087010c0e58a9b108a30c420885a51889010e2d28c450822105c0d24023818613ac0114027854235e2011c5170a2a146428d8019008602dc0e581dd0a02008c13d8c151832302c5e7802d0ade1a4c34d8d5d004e303c2098386804f13cc27b80591bde064403e82a7088217dc60d40238aba145c28a85190a36006401180c3008602dc0e581dd084613a432a80050a02009c09c804918ae2ebc6298bdb04fa080c29f81870d26169434d861302d5012628b85150a36006401180c30caa010c0ee855d0a3202dc00284e90846072c0138139018e01246488bef177e324c117804c827304e4637402789ba104c2088409079201841248027014611740e4864e827331cc2d28c710c8a17fc63a40498a2e145428c851b0032008c0618043016e072c32a80c70272012402c84f309ee0a44349869b1aba19f46f7807d03220a9c6f38c98827316945f840c78c8a105c2cf80a303f6031c09c8d8317e617fc5fa4139965a17fc59540c7978617fc5e240b78396077461a8ba91856300c5ea85a5186e104420b8c2f04fe2c4a021c0c309d2157400280190a3213cc05b8a951356010c063815b04961d5205bc0c309d2008c32a855d000a006428c851509e602dc00383030822031c0ad87550416055426d814c818f34cc55b40b78186108c01185170a2a0d5c04ac77d0ae61e0a014c75504160554133819880470af404a851709aa145401180070aba006428d851909ee13ac2118029184229a419f803700ae0fec05b890106c6024c09c80c71dfa067a063c007000a07741b88303064a33a4063824f028104e604a85150a3600642758023000e15740028517027100a627580950a2a008c003855d000a006428d8517005204e6167819e805313ac04a80230032145428b802906ba067a014c423012a145c0c180230032146c28a85570052015c1bb824d0b621c7c39d878304de0c14383876a8053108c27580950a2e145401180190a360c241b9833d0272054c014819f90b606c20a9c0190a2a145c27984f70be206c209cc0b90eaa080408080b915c20bd4157887a812b008c00c85150a2e197c32d81a70e6e16a4184830709d606c40da885b00521d54080813880530d3408c81cb0589008e28a85170aba00a4011405784be32ca014c4eb0539008e28a851704660af42118095034e1cdc2d481530cae02e4011887b0052077407980568053108c011887b0a36145401481c5037d015e0518ada805302e400c851b03c2098411480290a0217fc51e8ad715b22b9402b819e837f108c05c82010f1103ce0ee81cb01e500a605c851715c5008e18583070a32145c2ae81bf03ba071413085cf0052104c01141bf8a2e146c18583070a3215740f481bf014634942e7802883d3145c28d81cb01e6028c0dfc27b04fa3062079c30b060e09d41214095857a108c11980190a36145428b865b037e0a8406f809501e607740f48231017200444a7833d043d08c62e680b483d302141708754837f0af40df803703d2196c12f823083d3173411841bf8cb60af421184d50466157400c851b0a2a145c27984f7069e20e40f480f306f2035c069836308120e543bf85f104ca06fa1bcc10502060054019434f84be02d2167c5bf075d0af628a85170aba0a72119c5150a2e1574119829d8cb2197c1a0838c8467006428d8515053a196c119829d04610a7e20688ae853b108c00c851b0a321cdc0a980b918562ea456f820787de081c3c84275882e0a7a079c65b01e608ce12f83788463108c05a41e9834e2e6465f865a839b169464d41c9860e32ba0d2cc3117ae2eac13f8b14809b01341de418b827a039a0c4c5150a2e31ec33f8845158d039e00f850b0add02ee05d8c2d1766313c00f80e6817703440108845009630c45de80bb0add01d603a8ad282ff00844228b2318622ef42b78695011d) (q (ReplayFast.packedGroup 6 0x3512000c0c3002a1d5406180150122034417d805d000200f442b875b114500f606180150122034417d85b700ba000401e834902c2196c26b817701d2037409080d90166348a076ceb5018502b6208850280bb030c00a809101a20bec2db84eb007a163c6bc8c468003030c02e809101a200541a481ef031e0964056846d07ba16dc17d877f0242078c00080ed0207030c00a875481db020c081884106ce03b2056c0c304b2063c00a834903de13146ad808d048a090403080ad02e5041e2db8050815b030c009803d0122034400a8d390b6e0bec2ce8cc9018e014202ec0c30122034400a85b7018600540c780ad00ba109404640ad818602b40c78015024a050404140ad8186063c00a819d0186024400a80d105f6030c0c780150122096405684251ab502b6061877f002a048413c84d5098a058408d824507d616642ce840b1ad9020e06183491d6900f60618091002a02b40978083007a04740698f1e8107030c1e1801508da041c046403d81860d2407e812f04b2134c1e18015010600f46ad83950d5e09b2041c3c30106030c00a8331073a0312097c0c3002a034417d85b70eaa0d2407e877f024203b62fa8126815b030c00a809101a20bec1a484c5015a09640f08175043613ac76e40ad818603b400a809101a20bec2db81af0eaa0d2407e84c5027204bc31c818f04b2078405680c309a600541a48dab0bce086c25c85b306e902b606180c5020602b209cc77f024217d413c412f84ae03aa076c0c3084a03b2093c3cd0dc62e0a083c01312cd03b606180150122034417d85b70c2a13140b080ed056e0e044df8c3281db030c00a82fb0b6e1d5430a834901da0e940618015069213140b0817301d234cc6d840ed818613ac0618f331d7503ae1ef817081d3092c54a40d18fde0342073cd791a1103460618cf705a20d7c12d84391842038465c877d0f061ddc0f28774818f00642af40c588620e5205fc0b5003902ee08c808f01860464237842305e203ac05bc9bf18a2027617f877c811f0bc400c807d80da0ca42af406d8032160202cc75500b201b402c804b00ea1ed416e8251005a1eaa03ac54b018501b60b3802d01c901663be85f90e8619bc19c84bd0ee20274074816c8097012c02c806d0ee6009c3ba877d01221a3c3b8406d8efa0ce4025870700b21d0435687e90a9a1dc202cc77d06721c1c39c8cc30eee0d64447404b8096164c3be83390e0e1cfc33580c3084a0164093877280b31ddc3ba89bf0bc6172c16b86068097164c2c8877d06721c1c3a0866d0e7e19ac2b984bd02ce030c0258773004e10943ba89bf10ca093402c816f0ea90166170835a80971dfc013804b0eaa1dd42e583908097009c3bf877d0ae618ec17787730eea33dc2f085cb0172162c0fc804303362ba2010cab500420164627402182521f14010806d18f230c400c85810abe32142a38beb009637e46c9406d829e2d6c3e28c7902920bdc21b855f1e66320a02cc9bf18f2108c6a140578a421d9202ac7c10eda02743ca4053825e1d52028cc3f185a2354618404d9862041c61640159e460052024c0191aad011e32a889e808700cc2c580c0804f009c296826705ce0cec50481e6804f030c2128027018606dc32b82e505aa1ccc2c580b500820b0c0e1832708a611442eb40418086030a013c0c3036e195c172826705ce0cec03182d5004e010412f80438b1602d401440419a62336a014c4eb0039009e28782c28047030c2628c2114d23c8c07087550046009c3c185c903fe1ddc2128005005100b619d82f3112e06345cc823500ad00a60b0833b05ca0d7413383af041a024c3a840278382195c46480ec8047030c2dc8784803f17243c1401d98a6321c46a8c6e8033145428d8019004600743ec8515003e00a401380230a2e146c00c801d0186108c27a84f306fe33440ee80f704ba16840168755018a04041118a68805b030c02080b9005a0b4c576402d817200b443d859315cd00b6621827d1791007e01185170032007406184230a2a18cc00f40298046006400e837f003a145c01185150c66030c211834f004e008c28b8019003a14542ae84f509e60dfc0ee81c501ee09740c48bf90b42104c65482371665009e011801d1366145c00c85190a2a15740138609066d009e31980c30846007e1a7837e803b010c2ae80050046146c28c85150a2e00746328cb1179200b42b786930d321a6c33c801f166e104c20b833718fe32b40ee81cb18463a2c5fe401f803e308c013833718fe072c5fe853f0c25009e0038411081232b40288bfd0396143c56586df00da325a00fc1dd038a0cdc5fe841100a232b200ec0430046146c28c85170aba13cc00f801d0052011c013808f18220afc349805303961a6c6ae8bd300fa01346144027808e02fc01480230086030c21185150a2e3974279855d0a32146c00c801f003a009c03a817f150609f41b687a3055202d2013c0470052008c02180c30846145428b8e5d09e6157428c851b0032007c00e81cb009208b40138bbd077a0db434f8d7d13ad009e148827f0d26320c34d855105562e3c38c8026809339745d18c0104fa0db405a83a90f45011e2ae8023003e13cc28b85190a36010c00e80c3084600a402485a5008e1a7469782911606105c5e540498a36146413d8b11057e0a542e6820715b9011e01480230086) (ReplayFast.packedGroup 6 0x43400d804f0cd2005600a8b5c803704d473a8bbf1cc62b84209804f00f22c9c3af8b5d003615246494135809e043a089c3a70869043e3aa80e90cc904362ab83210502319207bc08301fa37042048d7b0d6103be1e98e0a81bb013c4c1409798d632144228ad480570ae4015807b0606169404b40db983a073464b40cb9582323c3e28c5a812f31c40658c548043008404b88d500d22aa204bcac5108a317a015cc5b00562b0203dc281004a03dc004c0db081a031c2a2828100f615c404b817f009a002206dc0c7109e0a040908545009214542c0807b083e1264370877f014702b427e877c812f0a0407785150b0201242b080c709f6151c4278497024218bc06d84350306025c08680dd014504360ee81d702aa087206dc00f01b604d406b8d5b03be055a07bc6e1016d03be14080b68197211455d40bd9c560f5401f815c815b17843c2404d817a151c2a0804f009a02b406580d101bb1df43c285e10bc60bfc5ed8c4b18aa164c07140cb83ba013c42780ad012a0c0a026c1db09e6013c07380b1042207741c480bd13c601342ff8c9e810f032c0ee825f010e04ec0778303009e02d2043c25f03ba032c2a18123017a039c0278153109e1dfc18185e1010d032e27981db03ba35a40ae40bf9dd60d7466040ad8a2607cc05640bd8a860774051c0a3157d02b60ed80de814731d44228c5909e6013c1c4409997ea2fcc2ff8bd48127094c3b940898b1e35e4649407f90b21f1a001c00300e7022c0428067809e0e2a01bc0890f05005e081811308b60594113400d85fe3172001c067011603a400181c3021e104400680f7082626fc5f68c89046e2c92006c04f03b2003407080e9007600dc045807f010a01c400b80a90475005e2098409020602c40c9801702ca062c0bf826101321df404d8065937e09aa02fc08b01d2040c0a9825f0b1602fa006c08b010a03a408181570226116402f80050311000e033808b017601fc074810f00060034032841908be055c027840905ee071c0568073020618d4051830d033d01ce2d981210b1d0196027810301d2000c006803b011601fc20880bb010a017c17b81c703a6051406e84a30862104c056819902420da422780b9014618d4086807280bf03a4045808502ae044c0b28459020610240cf400d811603a417c837f1072055c05480ca8007000c248842f08ae003408180e902a602c40a5808b01760e8402f81910baa33d44b6405f81d2052c032400d810a040c00184a1093e1244074803b06fa02c422b8431094603a401d808500fe005c09f814b0116104405d804f0742104c006865b00be02b40fa8247037a0b24049405f80be0da414c80bd03ee0a22006c01701d2003447887d50335000e09f808b00fe02ec042810301d21194001804f0812068400b80f1032608440ccc77d05fe06620d0c08b01d2040c204804f02ca067e0bf823a83370c4c46f806f10760412020c04f0081043e033808b01d226fc63640678032022c074855f0a8a312c04580190abe1514036854101d2060c09f81cb03be075c0ee8c0f17ca30bc5da8b5718e231d40878ccd00cd06662c78d7918ad06562a280c683230a5c316418f94360aac1568b928317096427f4093838606f43ea8093063d062601e816519d9061e08180c700da11820c1c0c700da1d62062c45f00c9024e05c80931975030e06280c2804300840614047808e030a0bfc363018500a601480c282ef09dc06141438286030a0bac213018505ce0f580c282e30654061413b8276030a0b7c601018505b673880c280f301e4061403b8076030a0b5c7e50185059e2dc80c282c31f4c0614155852a030a0a9c6db0185053e2d480c2829b0aec06141238246030a0a4cc21018505060c180c2827b113406141399e2a030a09bcf1d018504be29b80c2824f28a406141259c6a030a090c667018504761e780c2823718dc06141078906030a081c4d3018503f627180c281d311bc06140e789aa030a06cc4730185034632880c28193195c06140b38caa030a058c4ed018502a627480c28107139c061407b89ca030a02ec4c5018500f626080c2802b04dc55c400b81861284249849b064612940058014806f030c24d8323094a128424980148017002c01b8005018613ac23983d90eaa04044568137123900de061800b09d60c5c0028473133e014a005c0c300163c8c24981730eaa030c2758615000a0f641eb88ad026204f44a089bd1a6e03241468a3a8017030c2758277092605d40b980370c2a002c6d589710b1e039c3aa401589da10941b14001818600040d681ab0352063c0688015069207bc0b085b705f600f403d81030106127c2508325047a154c21880db086617ec02e40838186034401e8103002a00040d482fb035a06ac0c780830bea216c054823908da0e3c06384eb020d02a60618001069200f40d480d10356040c04185f509a6005426280a90902118a054c0c3007a00040d485f501a2040c00a82fb0b6e063c22f80c3002a067407440838186005417d85b70692131424080c3098a058402e84d308ca11ac23680051d2101ee0618015031e0d240f78311063a21c4041405d824e1dfa01ec0c3069213140b980c3007a05841a4817706ce135c07e8617000206ac12c81a903de210478181b300f6351201ec0c302c20d240bb84d7000206a405480b11e06))) (q (q (ReplayFast.packedGroup 6 0xd60948015001a00140148035006206740998050806b00d40144015800a00a400a802f03be00d60998180805f00140018754802b001400a8755000a00540ef81d703ba00c40ce8d5b03960034014813306fe30c45eb8c2d18122eac58a8d8304aa1de2006c005006a019a002c02f00160034017800b0eaa00f40148005007e06540368547012e04c455a803915190016017808300160014014855702620104057403d805e020c00580050052031c01e80af0eaa04c4020c8ab070100fe0988ac4807b00bc005800d801a05f43aa40398562110c022402f805e032c6478039158201a40868c76807304b40fe402f8072060c3bf802f00da328201cc19518ed00a6027806300522e5c5ca8039171e2354034803c8073020c005893f128204d401c8e91014201844f7403d971a382c53b4029807a0f6c0ef8195018e0124014806d03ba2e141bf8b8f09e6151c5cd8b9d16fa0db403e8b75045e0c6415680e2807b29dc0318b95001606543aa8b8f02fa21140f98b8c807329dc03187c5172a2e3401c804f02fa043a01cc00b077e00343e28b8c805f110c5ca400f815e003c046801301ba05d2007c00f005e05d2016c76500b21eca012cb5511aa2d8a010c00b08f100764818e0c802f08440584015827e000a005c0d9001600541408028802b03640058195009e350c0368017002a03a4026400b802e03640054017828e0072005c0e9137e0a04027809d18be1994140804f010600840128205012a001a001c08b005a0e4c00182cd003a013c005806119d21dfc03d89bf002e321c05680d1012900b6016806d005a00740ef81cb0012119c3bf8279059607740e7816306da063c403402d803a013c70580b6803b0a04005c063009e002c00e80ef137e027462f401d815608ea005c00b003a17640bb806d018e01240ee81d7039603cc122808108d215843bf80ad01b6010404180a6803b0074005808b00121dfc03889bf009e03bc04e81850dd2330c62f808f005208ac3c280ad09a21902014c06d00921c8a00ec1250016022c01482cd003900a601e808b1c16123c005877f0052104432480a28053022c01e8e0b001600a43bf401d807a022c705800b0efe0074014c09d03e1007601e808b1c16002c01482f1003900a6005877f011600f4255807102ae038404e842d08761bf437789bf0309007614780b6801703a4001816d0726180a004c03905f200240598137008e163c6bc833d009e162c05a8cb0801300b42a68009005a00e417c801d01b20a041bf800b0386013c2c580b5000d00260278043003a00240da80d900da00b401c82f900f202d41c48007028e0a0c014803e80871534016c0390012083c2fa802d009e01062c580b5018100e617c8039003a036400481410082174c30a821101920d041bd831500960504097851d06fe097c021404b819e039c14f404384221854073804f0b12029c2b48579022612a2020c0c905f20504097851d06fe0ff412f804f0b1100e61af803901923104789804f023900e6027801d01b2390c2c580b5000e0544140892a805b097c016401d803a002417c80e7009e054c01c8107024604dc023859505460cf42c38033011100e60738153009e0074004802d0bea083c12f8042803b002401c8139003a04e40598143026e09a401e858f1af2162c0198c92805b002417c837f0166032401c801d809e012a00bc9bf1919002e1ae82c70612289a004c01700c60be40748187094612440c1806d0092002c02782170012055403b400981d2005c031818705f202f4248816d009e00240c18459018e021c09d89e300da38dc01981b0802f03140018393009e03a400b805d02920cfc0bb806f0e9204fc03180bb00fe0aca00bc0c5002e022c05d401780c6005c06282f90276017c1bf807300060e4c02780e900f60074019802d0535005e06282f90276017c1bf80b300e6000c1c9804f01d2040c00b815700fe042c0618031109e041465e831300c60acc0cb8040802f031417c805f06fe02a40058085002d017e06280030726013c039805e818b0be406280eb007a03dc0b640eb81d205740ad8117018a03c40b2800b00c6289407a80ca818b03a40ad815d0276013c2c780630cd2031407540f7809e03a40ae815b022e03c40b2800b00c603d651280eb015234ca06bc5cb066603d2005c30f00150286218847880f316b42c685f0809b02b43bf400d8142003201fc37f038606ec775401b823e03da00ac281012d001e003801b002a0d141408ca500d231fa006c08301fa19a401f840107f23ab435884f7001a035c0748434802b0054003830305020cda025c7850f06012c3ae40158a3201e40268d69002a1d52026c079000e112c063804d051605740ea80df840208843b84079809e03ea00dc00700360c0c03c8345089628fc0ed81d5152205cc4e98a7e80f3001c00d83450606013c0f980de80370a04565400d807e035c39e80fe800f001c0ca8383064e00345618281082205ea006c7c50706013c006877c800f013c00d80071416273428c8214800f006c003840900f2199409e8d43190d01e600d819518b9006e00d8079154104b6027875e821b013c7108669025901e655c814508a601e433481b9021d01e60a28447113a001c0b8401b821a01e400d8145809e199209ac0e708121ac200dc01b08a6013c33481b880f3) (ReplayFast.packedGroup 5 0x12d4005832d022a00443b8824d04a60c340bc882b01aa17242f18001019a0d0c2ab89bf0eba024c3c288b901da049c0f78643031a185c1b38287014a1d843ab4017809e1df42b9800a80031d8c00087988023013c001875505c608fc3be400b804a000e1b5803b0eba007c00b836b0022003c001803b001600d43b8801d049a013c01b806304220d2c092807b19dd00761b58011001e007400f80350ee20cac027877d06de270c36486cd0d961dfc39d866d0cd6149c3c18063069626fc05d80310eee053c2f18878806b013c3be82550b0a1b34336806304e5007e00e801705a20b6c01a877704ce1274084811900b61dfa00ec0110f09005e00887850ee6024c0318593137e16bc38e8cc31dae220c3bf80bb0eed004e04887768023000c1b5803b0016013c3be81210ea61e0c04a852709761cfc3a286fb0da2004c00b8775003e00743bf861b0eee0d4416d88310dea00443b9401d99ce05a4571823515c1005e009804f0efa002c09087830a4e1d14368806b01f21dc43b980910f06013c3be85270e7e1ad43f3877680270dac01d875c80230cbc3b8400380160dac008803b0f0a003c00187750eba013c05c809b006e018c108834b137e049403d814f0b820d1c3bf80bb0d161dda008c0030eea0dac01d875d0136002c027877d02421e0c29387430cde24c2001c2f700721ddc16d8351009e1df41b5803b0172002c00180110f0a04843c1856b012a12fc39f80930dda389c2ec80631c420bfc4df8225030a01ec180401186d600ec02780110072253c00181090eee0b6c1a8877d096a02e404d800b0c76178c00b824d0026098c18d82b50ae21ae435d86c10e9a0fd42438ed4802f0b6c1a8875d0656013c3be84b5003a0dbc24386c90d82018c17f83f08027039c1b5804f049a1a1c00982350582005a01cc04f06d600ec05c8343129e004413382eb1232000c6a38d9702120464299877f00b61e1201ac2df0ee900c62b885b0804b0094018875505c60dac3c1816f029a03441b2836701263b746828f1f04320a4c604402580620dac00787850f06018c78f80e11a0a026c027875505c61df417f89bf04d6068c03886c90e561614306802504e21dc42e087770eea044417481d080630dac029402f8efe1e0c06b87748053002407280091af2163c0808b60804b26fc2f1860a803b0d6417e401b85da02fa00ac00b0035000e005800280270d0c0ac400f8ef20d543c2400d81da15b409340038006056a002c02f002a00340028029025200d40ec800f002610440958b631696169c5b44013825600945ad400f80e203840188e0d033a004c00e8175001e026c3c380650ef9)) (q (ReplayFast.packedGroup 4 0x1c0108152800f001c3bf89bf0042013c00080090eaa000c3be88db05fe002c01680270052039408082d88017013c00080090eaa000c011802e800f001c140800700020024027800508a611540058149067e008c069800c801726fc0018001009e00243aa800b018e350c2a3801b005a0b742f18c4903be025a005c003000200240278ca70052178c013802c800f039c00380b10922061c4df8c8e800f013c03d84410002000c3be82ff000e00cc4df800b18a201b406381950cc6012400c8c5909f613e42a38c4b0bc6005c022809880170004027816b1a8608940144007809e1df417f80071c16314a001c785000202cc00185c5009e000400487550246000c2ef8167023602cc3b880b50b1602e4005820915da009c43d400b809e02e42c580b500aa2bb2001c0010246177c0b3811b06c202cc02780090eaa1df40018771016a162c05c816100161db43d087b300aa057c19a87e903da233c3538957133e200a005c04f01721df43558aed0e7e015c33582dd1dbd000e03a80018ef20dac00180010016003c008400184aa1dc400e82550ee2094c00080130f35000e0008777000609543b8801d8122024a001c0030eaa0b8c005832d00220d4c2ad882a802f077c02783ed03b607540158e1901bd000600b8351009e000c3aa82e30efa) (ReplayFast.packedGroup 1 0xc6039c00080090006001c064812f02a6027c0028015001611540068dbd0d12025c2f18776801b000400380c906823baa005c0e70002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25043 : (runProg 6 (evenMask 217) (s25043,get4 s25043 0) p25043).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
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
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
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
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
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
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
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
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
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
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 53] [60] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 53] [12] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6481 := (m.poolC false [23, 57] [12] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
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
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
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
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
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
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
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
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h8 h15 h16 h44 h60 h64 h72 h79 h80 h84 h103 h104 h106 h120 h124
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u40 := (R u104 Z2030 104)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z3981 u8 8) u15 15) u72 72) u79 79)
  have u81 := (R (R (R (R Z3982 u8 8) u15 15) u72 72) u79 79)
  have u33 := (R (R (R (R Z3983 u8 8) u15 15) u72 72) u79 79)
  have u97 := (R (R (R (R Z3984 u8 8) u15 15) u72 72) u79 79)
  have u42 := (R (R (R (R (R Z4777 u8 8) u15 15) u72 72) u79 79) u106 106)
  have u56 := (R (R (R (R (R Z4780 u8 8) u15 15) u72 72) u79 79) u120 120)
  have good : Claims4 f s25043 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z5238 u15 15) u79 79),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1107,(R Z6640 u44 44),Z1107,Z1107⟩,⟨(R u104 Z1963 104),(R Z7631 u64 64),(R u104 Z1963 104),(R u104 Z1963 104)⟩,(R u60 Z3061 60)⟩,⟨⟨Z176,Z5980,Z176,Z176⟩,⟨Z1327,Z6803,Z1327,Z1327⟩,⟨(R u45 Z2298 45),(R Z7793 u64 64),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3375⟩,⟨⟨(R Z508 u106 106),Z6186,(R Z508 u106 106),(R Z508 u106 106)⟩,⟨(R u29 Z1474 29),Z7091,(R u29 Z1474 29),(R u29 Z1474 29)⟩,Z2522,Z3716⟩,⟨⟨(R u16 (R (R Z798 u8 8) u15 15) 16),Z6456,(R u16 (R (R Z798 u8 8) u15 15) 16),(R u16 (R (R Z798 u8 8) u15 15) 16)⟩,⟨(R Z1658 u80 80),Z7349,(R Z1658 u80 80),(R Z1658 u80 80)⟩,Z2779,(R (R (R (R Z4779 u8 8) u15 15) u72 72) u79 79)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5283 u15 15) u79 79),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1144,Z6680,Z1144,Z1144⟩,⟨(R u104 (R u103 Z2057 103) 104),Z7680,(R u104 (R u103 Z2057 103) 104),(R u104 (R u103 Z2057 103) 104)⟩,(R Z3180 u64 64)⟩,⟨⟨(R Z269 u8 8),Z6016,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1357,Z6843,Z1357,Z1357⟩,⟨(R u109 Z2323 109),(R (R Z7832 u44 44) u64 64),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3503⟩,⟨⟨(R Z561 u79 79),Z6244,(R Z561 u79 79),(R Z561 u79 79)⟩,⟨(R u93 Z1497 93),Z7140,(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R u113 Z2555 113),Z3828⟩,⟨⟨(R (R Z958 u17 17) u20 20),(R Z6492 u64 64),(R (R Z958 u17 17) u20 20),(R (R Z958 u17 17) u20 20)⟩,⟨(R u103 Z1808 103),Z7492,(R u103 Z1808 103),(R u103 Z1808 103)⟩,(R Z2835 u120 120),(R (R Z4824 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5521,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1195,Z6731,Z1195,Z1195⟩,⟨Z2189,Z7725,Z2189,Z2189⟩,(R Z3234 u64 64)⟩,⟨⟨(R (R Z321 u8 8) u15 15),Z6066,(R (R Z321 u8 8) u15 15),(R (R Z321 u8 8) u15 15)⟩,⟨Z1404,(R (R Z6868 u44 44) u64 64),Z1404,Z1404⟩,(R u109 Z2357 109),Z3594⟩,⟨⟨Z594,(R Z6292 u64 64),Z594,Z594⟩,⟨(R u93 Z1530 93),(R Z7181 u44 44),(R u93 Z1530 93),(R u93 Z1530 93)⟩,(R u113 Z2602 113),Z3877⟩,⟨⟨(R u84 Z1020 84),Z6536,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u104 Z1850 104),(R Z7548 u44 44),(R u104 Z1850 104),(R u104 Z1850 104)⟩,Z2946,(R (R Z4874 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5666,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z1251 u72 72) u120 120),(R Z6757 u44 44),(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨Z2236,Z7760,Z2236,Z2236⟩,(R (R Z3316 u120 120) u124 124)⟩,⟨⟨Z459,Z6128,Z459,Z459⟩,⟨(R u60 Z1429 60),(R Z7017 u44 44),(R u60 Z1429 60),(R u60 Z1429 60)⟩,(R (R (R Z2456 u40 40) u44 44) u64 64),Z3644⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z6408,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1583 93),Z7280,(R u93 Z1583 93),(R u93 Z1583 93)⟩,Z2681,(R (R Z4754 u8 8) u72 72)⟩,⟨⟨(R u84 Z1036 84),(R Z6576 u44 44),(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨(R u45 Z1879 45),Z7595,(R u45 Z1879 45),(R u45 Z1879 45)⟩,(R u60 Z3005 60),(R (R Z5072 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R (R Z5249 u15 15) u79 79),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z1117,Z6654,Z1117,Z1117⟩,⟨(R u104 (R u103 Z2004 103) 104),(R Z7642 u64 64),(R u104 (R u103 Z2004 103) 104),(R u104 (R u103 Z2004 103) 104)⟩,(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩,⟨⟨(R u84 Z183 84),Z5988,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1341,(R Z6811 u44 44),Z1341,Z1341⟩,⟨(R u45 Z2306 45),(R Z7819 u44 44),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3427⟩,⟨⟨Z512,Z6196,Z512,Z512⟩,⟨(R u93 Z1485 93),(R Z7100 u44 44),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u49 Z2526 49),Z3758⟩,⟨⟨(R (R Z906 u17 17) u20 20),(R Z6468 u44 44),(R (R Z906 u17 17) u20 20),(R (R Z906 u17 17) u20 20)⟩,⟨(R (R Z1759 u97 97) u106 106),Z7357,(R (R Z1759 u97 97) u106 106),(R (R Z1759 u97 97) u106 106)⟩,(R Z2783 u120 120),(R (R Z4800 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5312 u15 15) u79 79),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1148,Z6684,Z1148,Z1148⟩,⟨(R (R u104 (R Z2082 u72 72) 104) u120 120),(R Z7687 u64 64),(R (R u104 (R Z2082 u72 72) 104) u120 120),(R (R u104 (R Z2082 u72 72) 104) u120 120)⟩,Z3195⟩,⟨⟨Z283,Z6024,Z283,Z283⟩,⟨Z1362,(R Z6847 u64 64),Z1362,Z1362⟩,⟨(R u109 Z2328 109),Z7843,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3528⟩,⟨⟨Z565,Z6254,Z565,Z565⟩,⟨(R u29 Z1502 29),(R Z7154 u44 44),(R u29 Z1502 29),(R u29 Z1502 29)⟩,Z2574,Z3858⟩,⟨⟨(R u84 Z967 84),Z6500,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1818,(R Z7515 u44 44),Z1818,Z1818⟩,(R u56 Z2853 56),(R (R Z4836 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z5531,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1199,(R Z6741 u44 44),Z1199,Z1199⟩,⟨Z2218,(R Z7732 u64 64),Z2218,Z2218⟩,Z3258⟩,⟨⟨(R (R (R Z325 u8 8) u15 15) u39 39),Z6078,(R (R (R Z325 u8 8) u15 15) u39 39),(R (R (R Z325 u8 8) u15 15) u39 39)⟩,⟨Z1409,Z6876,Z1409,Z1409⟩,(R u109 Z2364 109),Z3615⟩,⟨⟨Z601,Z6362,Z601,Z601⟩,⟨(R u93 Z1534 93),(R Z7231 u44 44),(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R u113 Z2612 113),Z3881⟩,⟨⟨(R u84 Z1024 84),Z6548,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1854,(R Z7560 u64 64),Z1854,Z1854⟩,(R u60 (R u42 Z2958 42) 60),(R (R Z4924 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5716,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u93 Z1286 93),Z6766,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2240,(R Z7767 u64 64),Z2240,Z2240⟩,Z3320⟩,⟨⟨(R u42 Z472 42),(R Z6142 u44 44),(R u42 Z472 42),(R u42 Z472 42)⟩,⟨(R u84 Z1441 84),Z7028,(R u84 Z1441 84),(R u84 Z1441 84)⟩,(R u104 Z2475 104),Z3652⟩,⟨⟨(R u16 Z682 16),Z6416,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R Z1604 u79 79),(R Z7289 u64 64),(R Z1604 u79 79),(R Z1604 u79 79)⟩,(R u113 Z2713 113),(R (R Z4758 u8 8) u72 72)⟩,⟨⟨(R u84 Z1040 84),Z6584,(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z7601,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,Z3041,(R (R Z5213 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5258 u15 15) u79 79),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1131,Z6662,Z1131,Z1131⟩,⟨(R u104 (R u103 Z2009 103) 104),(R Z7659 u64 64),(R u104 (R u103 Z2009 103) 104),(R u104 (R u103 Z2009 103) 104)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨(R u65 Z221 65),Z5996,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1348,Z6824,Z1348,Z1348⟩,⟨(R u109 Z2314 109),(R Z7823 u44 44),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3471⟩,⟨⟨Z541,(R Z6208 u44 44),Z541,Z541⟩,⟨(R u93 Z1489 93),(R Z7117 u64 64),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u49 Z2531 49),Z3764⟩,⟨⟨(R u84 Z922 84),Z6474,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R (R Z1763 u97 97) u106 106),(R Z7380 u44 44),(R (R Z1763 u97 97) u106 106),(R (R Z1763 u97 97) u106 106)⟩,Z2787,(R (R Z4804 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5433,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1158,Z6696,Z1158,Z1158⟩,⟨(R u109 Z2122 109),(R Z7704 u64 64),(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3205⟩,⟨⟨Z293,Z6034,Z293,Z293⟩,⟨Z1380,Z6853,Z1380,Z1380⟩,⟨(R u45 Z2332 45),(R Z7847 u64 64),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3547⟩,⟨⟨(R u16 Z570 16),Z6270,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u29 Z1506 29),Z7163,(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u49 Z2578 49),Z3862⟩,⟨⟨(R u84 Z971 84),Z6512,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1834,Z7526,Z1834,Z1834⟩,(R (R u56 (R Z2866 u40 40) 56) u64 64),(R (R Z4840 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5598,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u56 Z1205 56),Z6746,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z2223,(R Z7748 u44 44),Z2223,Z2223⟩,Z3293⟩,⟨⟨(R u1 Z408 1),Z6086,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1413,(R Z6880 u64 64),Z1413,Z1413⟩,(R u45 Z2394 45),Z3619⟩,⟨⟨Z611,(R Z6376 u44 44),Z611,Z611⟩,⟨(R u29 Z1554 29),(R Z7247 u64 64),(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u113 Z2616 113),Z3886⟩,⟨⟨(R u84 Z1028 84),Z6556,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1858,Z7576,Z1858,Z1858⟩,(R u42 Z2965 42),Z4979⟩⟩,⟨⟨⟨Z141,Z5752,Z141,Z141⟩,⟨(R u93 Z1299 93),(R Z6772 u44 44),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2277,(R Z7778 u44 44),Z2277,Z2277⟩,Z3339⟩,⟨⟨Z488,Z6150,Z488,Z488⟩,⟨(R u84 Z1447 84),Z7055,(R u84 Z1447 84),(R u84 Z1447 84)⟩,(R u49 (R (R Z2505 u17 17) u33 33) 49),Z3672⟩,⟨⟨(R Z719 u80 80),Z6430,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1641,Z7323,Z1641,Z1641⟩,Z2734,(R (R (R (R Z4769 u8 8) u15 15) u72 72) u79 79)⟩,⟨⟨(R u93 Z1076 93),Z6592,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1946 u40 40),(R Z7614 u44 44),(R Z1946 u40 40),(R Z1946 u40 40)⟩,(R Z3046 u124 124),(R (R Z5224 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z5267 u15 15) u79 79),Z35,Z35⟩,⟨Z1137,(R Z6672 u64 64),Z1137,Z1137⟩,⟨(R u103 Z2015 103),(R Z7670 u44 44),(R u103 Z2015 103),(R u103 Z2015 103)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z244,Z6008,Z244,Z244⟩,⟨Z1353,Z6835,Z1353,Z1353⟩,⟨(R u109 Z2319 109),(R Z7828 u44 44),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3495⟩,⟨⟨Z548,Z6218,Z548,Z548⟩,⟨(R u93 Z1493 93),Z7132,(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u113 Z2551 113),Z3803⟩,⟨⟨Z927,Z6484,Z927,Z927⟩,⟨(R Z1789 u33 33),Z7390,(R Z1789 u33 33),(R Z1789 u33 33)⟩,(R u103 Z2829 103),(R (R Z4813 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5464,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1180,(R Z6708 u64 64),Z1180,Z1180⟩,⟨(R (R u42 Z2157 42) u44 44),(R Z7715 u44 44),(R (R u42 Z2157 42) u44 44),(R (R u42 Z2157 42) u44 44)⟩,Z3209⟩,⟨⟨(R Z297 u72 72),Z6054,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1395,(R Z6864 u44 44),Z1395,Z1395⟩,(R u45 (R u42 Z2336 42) 45),Z3574⟩,⟨⟨(R u16 Z577 16),Z6280,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u29 Z1510 29),(R Z7169 u64 64),(R u29 Z1510 29),(R u29 Z1510 29)⟩,(R u49 Z2588 49),Z3873⟩,⟨⟨(R u84 Z1016 84),Z6524,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u104 Z1845 104),Z7535,(R u104 Z1845 104),(R u104 Z1845 104)⟩,(R u113 Z2933 113),(R (R Z4850 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5652,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u84 Z1228 84),Z6751,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z2230,(R Z7752 u44 44),Z2230,Z2230⟩,(R (R Z3311 u120 120) u124 124)⟩,⟨⟨(R u65 Z446 65),Z6106,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1419,(R Z6964 u44 44),Z1419,Z1419⟩,(R u109 (R u103 Z2419 103) 109),Z3635⟩,⟨⟨Z615,Z6390,Z615,Z615⟩,⟨(R u29 Z1566 29),Z7260,(R u29 Z1566 29),(R u29 Z1566 29)⟩,(R u60 (R u56 Z2645 56) 60),(R (R Z4739 u8 8) u72 72)⟩,⟨⟨(R u84 Z1032 84),Z6564,(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨(R u104 Z1862 104),Z7588,(R u104 Z1862 104),(R u104 Z1862 104)⟩,(R (R Z2995 u106 106) u124 124),Z5002⟩⟩,⟨⟨⟨(R Z165 u20 20),Z5962,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1311,Z6796,Z1311,Z1311⟩,⟨(R (R Z2292 u106 106) u124 124),(R Z7786 u64 64),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,Z3357⟩,⟨⟨Z499,Z6160,Z499,Z499⟩,⟨(R u84 Z1456 84),Z7064,(R u84 Z1456 84),(R u84 Z1456 84)⟩,(R u113 Z2511 113),Z3708⟩,⟨⟨(R u16 Z789 16),(R Z6448 u64 64),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨Z1654,(R Z7336 u44 44),Z1654,Z1654⟩,Z2754,(R (R (R (R Z4773 u8 8) u15 15) u72 72) u79 79)⟩,⟨⟨(R Z1091 u81 81),(R Z6632 u44 44),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R u104 Z1951 104),Z7624,(R u104 Z1951 104),(R u104 Z1951 104)⟩,(R Z3050 u124 124),(R (R Z5233 u15 15) u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5245 u15 15) u79 79),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1108,(R Z6644 u44 44),Z1108,Z1108⟩,⟨(R u104 Z1966 104),(R Z7636 u44 44),(R u104 Z1966 104),(R u104 Z1966 104)⟩,(R u60 Z3067 60)⟩,⟨⟨(R u84 Z177 84),Z5982,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1329,(R Z6805 u64 64),Z1329,Z1329⟩,⟨(R u45 Z2299 45),(R Z7795 u64 64),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3382⟩,⟨⟨(R Z509 u106 106),Z6190,(R Z509 u106 106),(R Z509 u106 106)⟩,⟨(R u29 Z1477 29),(R Z7094 u64 64),(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u49 Z2523 49),Z3722⟩,⟨⟨Z883,Z6458,Z883,Z883⟩,⟨Z1712,Z7351,Z1712,Z1712⟩,Z2780,(R (R (R (R Z4782 u8 8) u15 15) u72 72) u79 79)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5302 u15 15) u79 79),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1145,Z6681,Z1145,Z1145⟩,⟨(R u104 (R u103 Z2058 103) 104),(R Z7681 u64 64),(R u104 (R u103 Z2058 103) 104),(R u104 (R u103 Z2058 103) 104)⟩,(R Z3181 u64 64)⟩,⟨⟨(R Z270 u8 8),Z6018,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1358,Z6844,Z1358,Z1358⟩,⟨(R u109 Z2324 109),Z7835,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3505⟩,⟨⟨Z562,Z6246,Z562,Z562⟩,⟨(R u93 Z1498 93),(R Z7144 u64 64),(R u93 Z1498 93),(R u93 Z1498 93)⟩,(R u113 Z2556 113),Z3829⟩,⟨⟨(R (R Z959 u17 17) u20 20),Z6494,(R (R Z959 u17 17) u20 20),(R (R Z959 u17 17) u20 20)⟩,⟨(R u103 Z1809 103),(R Z7500 u64 64),(R u103 Z1809 103),(R u103 Z1809 103)⟩,(R u56 Z2841 56),(R (R Z4827 u8 8) u72 72)⟩⟩,⟨⟨⟨Z87,Z5522,Z87,Z87⟩,⟨Z1196,Z6732,Z1196,Z1196⟩,⟨Z2209,(R Z7726 u64 64),Z2209,Z2209⟩,(R Z3235 u64 64)⟩,⟨⟨(R (R (R Z322 u8 8) u15 15) u39 39),Z6068,(R (R (R Z322 u8 8) u15 15) u39 39),(R (R (R Z322 u8 8) u15 15) u39 39)⟩,⟨Z1406,Z6869,Z1406,Z1406⟩,(R u109 Z2358 109),Z3596⟩,⟨⟨Z595,Z6350,Z595,Z595⟩,⟨(R u93 Z1531 93),Z7183,(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u113 Z2603 113),Z3878⟩,⟨⟨(R u84 Z1021 84),(R Z6542 u44 44),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u104 Z1851 104),(R Z7549 u44 44),(R u104 Z1851 104),(R u104 Z1851 104)⟩,(R u60 (R u42 Z2949 42) 60),(R (R Z4875 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5671,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1254,Z6759,Z1254,Z1254⟩,⟨Z2237,Z7761,Z2237,Z2237⟩,Z3317⟩,⟨⟨Z460,Z6130,Z460,Z460⟩,⟨(R u60 Z1432 60),(R Z7019 u44 44),(R u60 Z1432 60),(R u60 Z1432 60)⟩,(R u104 Z2466 104),Z3645⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z6410,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1590 93),(R Z7282 u64 64),(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u49 Z2682 49),(R (R Z4755 u8 8) u72 72)⟩,⟨⟨(R u84 Z1037 84),Z6578,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z7596 u64 64),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,(R u60 Z3006 60),Z5093⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5253 u15 15) u79 79),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1119,Z6656,Z1119,Z1119⟩,⟨(R u104 (R u103 Z2006 103) 104),(R Z7645 u44 44),(R u104 (R u103 Z2006 103) 104),(R u104 (R u103 Z2006 103) 104)⟩,(R (R u60 (R Z3077 u44 44) 60) u64 64)⟩,⟨⟨(R u84 Z187 84),Z5990,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1342,Z6815,Z1342,Z1342⟩,⟨(R u45 Z2310 45),(R Z7820 u44 44),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3454⟩,⟨⟨Z522,Z6198,Z522,Z522⟩,⟨(R u93 Z1486 93),Z7102,(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u49 Z2528 49),Z3759⟩,⟨⟨(R (R Z907 u17 17) u20 20),Z6470,(R (R Z907 u17 17) u20 20),(R (R Z907 u17 17) u20 20)⟩,⟨(R (R Z1760 u97 97) u106 106),Z7360,(R (R Z1760 u97 97) u106 106),(R (R Z1760 u97 97) u106 106)⟩,(R Z2784 u120 120),(R (R Z4801 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5418,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1149,(R Z6688 u64 64),Z1149,Z1149⟩,⟨Z2083,(R Z7690 u44 44),Z2083,Z2083⟩,Z3196⟩,⟨⟨Z290,(R Z6026 u64 64),Z290,Z290⟩,⟨Z1368,(R Z6849 u44 44),Z1368,Z1368⟩,⟨Z2329,Z7844,Z2329,Z2329⟩,Z3530⟩,⟨⟨(R u16 Z566 16),Z6258,(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R u29 Z1503 29),(R Z7155 u44 44),(R u29 Z1503 29),(R u29 Z1503 29)⟩,Z2575,Z3859⟩,⟨⟨(R u84 Z968 84),(R Z6506 u44 44),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1821,(R Z7521 u64 64),Z1821,Z1821⟩,(R (R u56 (R Z2861 u40 40) 56) u64 64),(R (R Z4837 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5541,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1200,Z6743,Z1200,Z1200⟩,⟨Z2219,(R Z7734 u44 44),Z2219,Z2219⟩,Z3260⟩,⟨⟨(R u103 Z342 103),Z6080,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1410,(R Z6877 u64 64),Z1410,Z1410⟩,(R u109 Z2365 109),Z3616⟩,⟨⟨Z605,Z6366,Z605,Z605⟩,⟨(R u93 Z1535 93),(R Z7237 u64 64),(R u93 Z1535 93),(R u93 Z1535 93)⟩,(R u113 Z2613 113),Z3882⟩,⟨⟨(R u84 Z1025 84),Z6550,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R u104 Z1855 104),(R Z7563 u64 64),(R u104 Z1855 104),(R u104 Z1855 104)⟩,(R u60 Z2959 60),(R (R Z4928 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5723,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u93 Z1287 93),Z6768,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2241,(R Z7768 u64 64),Z2241,Z2241⟩,Z3333⟩,⟨⟨(R u42 Z475 42),(R Z6144 u44 44),(R u42 Z475 42),(R u42 Z475 42)⟩,⟨Z1442,Z7029,Z1442,Z1442⟩,(R u104 Z2478 104),Z3653⟩,⟨⟨Z688,(R Z6424 u44 44),Z688,Z688⟩,⟨Z1606,(R Z7313 u44 44),Z1606,Z1606⟩,(R u113 Z2714 113),(R (R Z4759 u8 8) u72 72)⟩,⟨⟨(R u84 Z1041 84),Z6586,(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨Z1924,(R Z7604 u64 64),Z1924,Z1924⟩,Z3042,(R (R Z5220 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5259 u15 15) u79 79),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1133,Z6664,Z1133,Z1133⟩,⟨(R u104 (R u103 Z2010 103) 104),(R Z7667 u44 44),(R u104 (R u103 Z2010 103) 104),(R u104 (R u103 Z2010 103) 104)⟩,(R u45 (R u29 Z3125 29) 45)⟩,⟨⟨(R u65 Z226 65),(R Z6002 u44 44),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1349,(R Z6828 u64 64),Z1349,Z1349⟩,⟨(R u109 Z2316 109),(R Z7824 u44 44),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3488⟩,⟨⟨Z542,Z6210,Z542,Z542⟩,⟨(R u93 Z1490 93),(R Z7121 u44 44),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u49 Z2532 49),Z3765⟩,⟨⟨(R u84 Z923 84),Z6478,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1765,(R Z7381 u44 44),Z1765,Z1765⟩,(R u56 Z2796 56),(R (R Z4808 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5434,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1160,(R Z6698 u64 64),Z1160,Z1160⟩,⟨(R u109 Z2128 109),(R Z7712 u44 44),(R u109 Z2128 109),(R u109 Z2128 109)⟩,Z3206⟩,⟨⟨(R Z294 u72 72),Z6038,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1382,Z6854,Z1382,Z1382⟩,⟨(R u45 Z2333 45),(R Z7848 u64 64),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3564⟩,⟨⟨(R u16 Z571 16),Z6272,(R u16 Z571 16),(R u16 Z571 16)⟩,⟨(R u29 Z1507 29),Z7164,(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R u49 Z2579 49),Z3863⟩,⟨⟨(R u84 Z972 84),Z6514,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R (R Z1839 u40 40) u44 44),(R Z7530 u64 64),(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,(R u113 Z2921 113),(R (R Z4847 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z5599,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u56 Z1210 56),(R Z6747 u64 64),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z2224,(R Z7749 u44 44),Z2224,Z2224⟩,Z3294⟩,⟨⟨(R u65 Z434 65),Z6090,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1414,(R Z6882 u64 64),Z1414,Z1414⟩,(R u109 Z2409 109),Z3620⟩,⟨⟨(R Z612 u80 80),Z6378,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1555 29),(R Z7250 u44 44),(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u113 Z2617 113),(R (R Z4733 u8 8) u72 72)⟩,⟨⟨(R u84 Z1029 84),Z6558,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1859,(R Z7577 u64 64),Z1859,Z1859⟩,Z2979,Z4980⟩⟩,⟨⟨⟨Z150,Z5816,Z150,Z150⟩,⟨(R Z1304 u81 81),Z6774,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z2286,(R Z7779 u44 44),Z2286,Z2286⟩,Z3351⟩,⟨⟨Z491,Z6154,Z491,Z491⟩,⟨(R u84 Z1450 84),Z7058,(R u84 Z1450 84),(R u84 Z1450 84)⟩,(R u113 Z2506 113),Z3675⟩,⟨⟨(R Z720 u80 80),Z6434,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1647,(R Z7325 u44 44),Z1647,Z1647⟩,(R u56 Z2748 56),(R (R (R (R Z4770 u8 8) u15 15) u72 72) u79 79)⟩,⟨⟨(R u93 Z1077 93),Z6596,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1947 u40 40),(R Z7615 u44 44),(R Z1947 u40 40),(R Z1947 u40 40)⟩,(R Z3047 u124 124),(R (R Z5225 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z5275 u15 15) u79 79),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1140,Z6674,Z1140,Z1140⟩,⟨(R u103 Z2020 103),(R Z7671 u44 44),(R u103 Z2020 103),(R u103 Z2020 103)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z247,Z6010,Z247,Z247⟩,⟨Z1354,(R Z6838 u64 64),Z1354,Z1354⟩,⟨(R u109 Z2320 109),(R (R Z7829 u44 44) u64 64),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3498⟩,⟨⟨Z558,Z6222,Z558,Z558⟩,⟨(R u93 Z1494 93),Z7133,(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u113 Z2552 113),Z3823⟩,⟨⟨(R Z934 u81 81),Z6486,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R (R Z1791 u33 33) u39 39),(R Z7394 u64 64),(R (R Z1791 u33 33) u39 39),(R (R Z1791 u33 33) u39 39)⟩,Z2831,(R (R Z4814 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5479,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1181,(R Z6712 u64 64),Z1181,Z1181⟩,⟨(R (R u42 Z2158 42) u44 44),(R Z7716 u44 44),(R (R u42 Z2158 42) u44 44),(R (R u42 Z2158 42) u44 44)⟩,Z3211⟩,⟨⟨Z298,Z6058,Z298,Z298⟩,⟨Z1396,(R Z6865 u44 44),Z1396,Z1396⟩,(R u45 Z2337 45),Z3575⟩,⟨⟨Z579,Z6284,Z579,Z579⟩,⟨(R u93 Z1527 93),(R Z7171 u64 64),(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u49 Z2589 49),Z3874⟩,⟨⟨(R u84 Z1017 84),Z6528,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1846,Z7536,Z1846,Z1846⟩,(R u113 Z2934 113),(R (R Z4857 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5653,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1229,Z6753,Z1229,Z1229⟩,⟨Z2231,(R (R Z7753 u44 44) u64 64),Z2231,Z2231⟩,(R (R Z3312 u120 120) u124 124)⟩,⟨⟨(R u65 Z447 65),Z6114,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u60 Z1420 60),(R Z6975 u44 44),(R u60 Z1420 60),(R u60 Z1420 60)⟩,(R u109 Z2420 109),Z3639⟩,⟨⟨(R Z616 u80 80),(R Z6400 u64 64),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u29 Z1568 29),(R Z7264 u64 64),(R u29 Z1568 29),(R u29 Z1568 29)⟩,(R u84 Z2664 84),(R (R Z4740 u8 8) u72 72)⟩,⟨⟨(R u84 Z1033 84),(R Z6566 u64 64),(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨(R u104 Z1863 104),(R Z7590 u44 44),(R u104 Z1863 104),(R u104 Z1863 104)⟩,(R (R Z2996 u106 106) u124 124),Z5046⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u20 20),Z5966,(R (R Z166 u8 8) u20 20),(R (R Z166 u8 8) u20 20)⟩,⟨Z1321,Z6797,Z1321,Z1321⟩,⟨(R Z2293 u124 124),Z7788,(R Z2293 u124 124),(R Z2293 u124 124)⟩,Z3359⟩,⟨⟨Z502,(R Z6168 u64 64),Z502,Z502⟩,⟨(R Z1462 u124 124),(R Z7067 u64 64),(R Z1462 u124 124),(R Z1462 u124 124)⟩,(R u113 Z2512 113),Z3710⟩,⟨⟨(R u16 Z790 16),Z6450,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R Z1655 u80 80),Z7341,(R Z1655 u80 80),(R Z1655 u80 80)⟩,Z2769,(R (R (R (R Z4774 u8 8) u15 15) u72 72) u79 79)⟩,⟨⟨Z1095,(R Z6634 u44 44),Z1095,Z1095⟩,⟨(R u104 Z1954 104),Z7625,(R u104 Z1954 104),(R u104 Z1954 104)⟩,Z3051,(R (R Z5234 u15 15) u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5246 u15 15) u79 79),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1111,(R Z6648 u44 44),Z1111,Z1111⟩,⟨Z1969,Z7639,Z1969,Z1969⟩,(R (R u60 (R Z3073 u44 44) 60) u64 64)⟩,⟨⟨(R u84 Z181 84),Z5984,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1330,Z6808,Z1330,Z1330⟩,⟨(R u45 Z2302 45),(R Z7796 u64 64),(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3385⟩,⟨⟨(R Z510 u106 106),Z6192,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R u29 Z1483 29),Z7097,(R u29 Z1483 29),(R u29 Z1483 29)⟩,(R u49 Z2524 49),Z3733⟩,⟨⟨(R (R Z904 u17 17) u20 20),Z6460,(R (R Z904 u17 17) u20 20),(R (R Z904 u17 17) u20 20)⟩,⟨(R u42 Z1723 42),(R Z7352 u64 64),(R u42 Z1723 42),(R u42 Z1723 42)⟩,(R Z2781 u120 120),(R (R (R (R Z4783 u8 8) u15 15) u72 72) u79 79)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5305 u15 15) u79 79),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1146,Z6682,Z1146,Z1146⟩,⟨(R u104 (R u103 Z2061 103) 104),(R Z7684 u64 64),(R u104 (R u103 Z2061 103) 104),(R u104 (R u103 Z2061 103) 104)⟩,(R Z3182 u64 64)⟩,⟨⟨Z281,Z6020,Z281,Z281⟩,⟨Z1359,Z6845,Z1359,Z1359⟩,⟨(R u109 Z2325 109),(R Z7836 u64 64),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3506⟩,⟨⟨(R Z563 u79 79),Z6248,(R Z563 u79 79),(R Z563 u79 79)⟩,⟨(R u93 Z1499 93),(R Z7152 u44 44),(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R u113 Z2557 113),Z3830⟩,⟨⟨(R (R Z960 u17 17) u20 20),Z6496,(R (R Z960 u17 17) u20 20),(R (R Z960 u17 17) u20 20)⟩,⟨(R u103 Z1810 103),(R Z7505 u44 44),(R u103 Z1810 103),(R u103 Z1810 103)⟩,(R u56 Z2844 56),(R (R Z4828 u8 8) u72 72)⟩⟩,⟨⟨⟨Z88,Z5523,Z88,Z88⟩,⟨Z1197,Z6738,Z1197,Z1197⟩,⟨(R Z2212 u44 44),(R Z7729 u64 64),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3242⟩,⟨⟨(R (R Z323 u8 8) u39 39),(R Z6074 u44 44),(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨Z1407,(R Z6873 u64 64),Z1407,Z1407⟩,(R u109 Z2359 109),Z3613⟩,⟨⟨Z599,Z6354,Z599,Z599⟩,⟨(R u93 Z1532 93),(R Z7187 u64 64),(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u113 Z2604 113),Z3879⟩,⟨⟨(R u84 Z1022 84),(R Z6544 u44 44),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1852,(R Z7550 u44 44),Z1852,Z1852⟩,(R u60 Z2950 60),(R (R Z4904 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5697,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u29 Z1255 29),Z6760,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2238,(R Z7762 u64 64),Z2238,Z2238⟩,Z3318⟩,⟨⟨Z465,Z6134,Z465,Z465⟩,⟨(R Z1434 u20 20),(R Z7020 u44 44),(R Z1434 u20 20),(R Z1434 u20 20)⟩,(R u104 Z2469 104),Z3649⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z6412,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1592 93),Z7284,(R u93 Z1592 93),(R u93 Z1592 93)⟩,Z2705,(R (R Z4756 u8 8) u72 72)⟩,⟨⟨(R u84 Z1038 84),Z6580,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨(R u109 Z1905 109),(R Z7598 u44 44),(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u60 Z3009 60),(R (R Z5208 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5256 u15 15) u79 79),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1124,Z6658,Z1124,Z1124⟩,⟨(R u104 (R u103 Z2007 103) 104),(R Z7651 u64 64),(R u104 (R u103 Z2007 103) 104),(R u104 (R u103 Z2007 103) 104)⟩,(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩,⟨⟨(R Z189 u72 72),Z5992,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1345,(R Z6817 u64 64),Z1345,Z1345⟩,⟨(R u45 Z2312 45),(R Z7821 u44 44),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3456⟩,⟨⟨(R Z534 u15 15),Z6200,(R Z534 u15 15),(R Z534 u15 15)⟩,⟨(R u93 Z1487 93),(R Z7106 u64 64),(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u49 Z2529 49),Z3762⟩,⟨⟨(R u84 Z920 84),Z6472,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R Z1761 u97 97),(R Z7361 u64 64),(R Z1761 u97 97),(R Z1761 u97 97)⟩,Z2785,(R (R Z4802 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5420,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1154,Z6690,Z1154,Z1154⟩,⟨(R u45 (R u42 Z2084 42) 45),(R Z7696 u64 64),(R u45 (R u42 Z2084 42) 45),(R u45 (R u42 Z2084 42) 45)⟩,Z3197⟩,⟨⟨Z291,(R Z6028 u64 64),Z291,Z291⟩,⟨Z1369,Z6851,Z1369,Z1369⟩,⟨(R u45 (R u42 Z2330 42) 45),(R Z7845 u64 64),(R u45 (R u42 Z2330 42) 45),(R u45 (R u42 Z2330 42) 45)⟩,Z3531⟩,⟨⟨Z567,Z6260,Z567,Z567⟩,⟨(R u29 Z1504 29),(R Z7156 u44 44),(R u29 Z1504 29),(R u29 Z1504 29)⟩,(R u49 Z2576 49),Z3860⟩,⟨⟨(R u84 Z969 84),(R Z6508 u44 44),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1822,Z7522,Z1822,Z1822⟩,(R (R u56 (R Z2864 u40 40) 56) u64 64),(R (R Z4838 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5587,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1201,Z6744,Z1201,Z1201⟩,⟨Z2220,Z7736,Z2220,Z2220⟩,Z3261⟩,⟨⟨(R u103 Z345 103),Z6082,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1411,Z6878,Z1411,Z1411⟩,(R u45 Z2383 45),Z3617⟩,⟨⟨Z606,Z6368,Z606,Z606⟩,⟨(R u93 Z1536 93),(R Z7241 u44 44),(R u93 Z1536 93),(R u93 Z1536 93)⟩,(R u113 Z2614 113),Z3883⟩,⟨⟨(R u84 Z1026 84),Z6552,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨(R u104 Z1856 104),Z7567,(R u104 Z1856 104),(R u104 Z1856 104)⟩,(R u60 Z2961 60),(R (R Z4935 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5745,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u93 Z1292 93),Z6769,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2273,(R Z7776 u44 44),Z2273,Z2273⟩,Z3335⟩,⟨⟨(R u42 Z478 42),Z6146,(R u42 Z478 42),(R u42 Z478 42)⟩,⟨(R u84 Z1444 84),(R Z7030 u64 64),(R u84 Z1444 84),(R u84 Z1444 84)⟩,(R Z2484 u80 80),Z3654⟩,⟨⟨Z696,Z6426,Z696,Z696⟩,⟨(R u16 Z1623 16),Z7320,(R u16 Z1623 16),(R u16 Z1623 16)⟩,(R u113 Z2720 113),(R (R Z4766 u8 8) u72 72)⟩,⟨⟨(R u29 Z1044 29),Z6588,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1930,(R Z7612 u44 44),Z1930,Z1930⟩,Z3044,(R (R Z5221 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5263 u15 15) u79 79),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1134,Z6666,Z1134,Z1134⟩,⟨(R u104 (R u103 Z2011 103) 104),(R Z7668 u44 44),(R u104 (R u103 Z2011 103) 104),(R u104 (R u103 Z2011 103) 104)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R u65 Z227 65),(R Z6004 u44 44),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1350,(R Z6832 u44 44),Z1350,Z1350⟩,⟨(R u109 Z2317 109),(R Z7825 u44 44),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3489⟩,⟨⟨Z546,Z6212,Z546,Z546⟩,⟨(R u93 Z1491 93),(R Z7127 u64 64),(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u113 Z2549 113),Z3773⟩,⟨⟨(R u84 Z924 84),Z6481,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R (R Z1787 u33 33) u39 39),(R (R Z7382 u44 44) u64 64),(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,(R u103 Z2827 103),(R (R Z4811 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5441,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1165,(R Z6700 u64 64),Z1165,Z1165⟩,⟨(R (R Z2133 u97 97) u106 106),(R Z7713 u44 44),(R (R Z2133 u97 97) u106 106),(R (R Z2133 u97 97) u106 106)⟩,Z3207⟩,⟨⟨(R Z295 u72 72),Z6046,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1383,(R Z6855 u64 64),Z1383,Z1383⟩,⟨(R u45 (R u42 Z2334 42) 45),(R Z7850 u64 64),(R u45 (R u42 Z2334 42) 45),(R u45 (R u42 Z2334 42) 45)⟩,Z3566⟩,⟨⟨Z573,Z6274,Z573,Z573⟩,⟨(R u29 Z1508 29),Z7165,(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u49 Z2586 49),Z3866⟩,⟨⟨Z979,Z6516,Z979,Z979⟩,⟨(R (R Z1843 u40 40) u44 44),(R Z7532 u44 44),(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,(R u113 Z2927 113),(R (R Z4848 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z5606,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u56 Z1216 56),Z6748,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z2225,(R Z7750 u44 44),Z2225,Z2225⟩,Z3300⟩,⟨⟨(R u65 Z440 65),(R Z6098 u64 64),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1416,(R Z6883 u64 64),Z1416,Z1416⟩,(R u109 (R u103 Z2410 103) 109),Z3632⟩,⟨⟨(R Z613 u80 80),Z6382,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u29 Z1557 29),(R Z7256 u64 64),(R u29 Z1557 29),(R u29 Z1557 29)⟩,Z2626,(R (R (R (R Z4734 u8 8) u15 15) u72 72) u79 79)⟩,⟨⟨(R u84 Z1030 84),Z6560,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1860,(R Z7581 u44 44),Z1860,Z1860⟩,(R (R Z2993 u106 106) u124 124),Z4991⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),Z5954,(R (R Z162 u8 8) u20 20),(R (R Z162 u8 8) u20 20)⟩,⟨Z1307,Z6775,Z1307,Z1307⟩,⟨(R (R Z2289 u106 106) u124 124),(R Z7780 u44 44),(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,Z3352⟩,⟨⟨Z496,Z6156,Z496,Z496⟩,⟨Z1451,Z7059,Z1451,Z1451⟩,(R u113 Z2507 113),Z3677⟩,⟨⟨(R Z721 u80 80),Z6436,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1650,(R Z7331 u64 64),Z1650,Z1650⟩,(R u56 Z2749 56),(R (R (R (R Z4771 u8 8) u15 15) u72 72) u79 79)⟩,⟨⟨(R u93 Z1082 93),(R Z6600 u64 64),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1948 u40 40),(R Z7616 u44 44),(R Z1948 u40 40),(R Z1948 u40 40)⟩,(R Z3048 u124 124),(R (R Z5226 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z5279 u15 15) u79 79),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1142,Z6676,Z1142,Z1142⟩,⟨(R u103 Z2022 103),(R (R Z7672 u44 44) u64 64),(R u103 Z2022 103),(R u103 Z2022 103)⟩,Z3158⟩,⟨⟨Z267,Z6012,Z267,Z267⟩,⟨Z1355,Z6839,Z1355,Z1355⟩,⟨(R u109 Z2321 109),(R Z7830 u44 44),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3500⟩,⟨⟨(R Z559 u79 79),(R Z6232 u64 64),(R Z559 u79 79),(R Z559 u79 79)⟩,⟨(R u93 Z1495 93),(R Z7136 u64 64),(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R u113 Z2553 113),Z3826⟩,⟨⟨Z936,Z6488,Z936,Z936⟩,⟨(R u103 Z1796 103),(R Z7397 u64 64),(R u103 Z1796 103),(R u103 Z1796 103)⟩,(R u103 Z2832 103),(R (R Z4815 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5480,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1191,(R Z6724 u44 44),Z1191,Z1191⟩,⟨(R (R u42 Z2159 42) u44 44),(R (R Z7717 u44 44) u64 64),(R (R u42 Z2159 42) u44 44),(R (R u42 Z2159 42) u44 44)⟩,(R Z3232 u64 64)⟩,⟨⟨(R Z299 u72 72),Z6060,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1401,(R Z6866 u44 44),Z1401,Z1401⟩,(R u45 Z2338 45),Z3585⟩,⟨⟨(R u16 Z582 16),Z6288,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u93 Z1528 93),(R Z7172 u64 64),(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u49 Z2590 49),Z3875⟩,⟨⟨(R u84 Z1018 84),(R Z6532 u64 64),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1847,(R Z7538 u64 64),Z1847,Z1847⟩,(R u113 Z2939 113),(R (R Z4858 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5661,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u84 Z1232 84),Z6754,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨Z2232,Z7754,Z2232,Z2232⟩,(R Z3313 u124 124)⟩,⟨⟨(R u65 Z452 65),Z6118,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u60 Z1423 60),(R Z6981 u64 64),(R u60 Z1423 60),(R u60 Z1423 60)⟩,(R u109 (R u103 Z2422 103) 109),Z3641⟩,⟨⟨(R Z617 u80 80),Z6402,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u93 Z1580 93),(R Z7273 u44 44),(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u84 Z2670 84),(R (R (R (R Z4751 u8 8) u15 15) u72 72) u79 79)⟩,⟨⟨(R u84 Z1034 84),(R Z6568 u64 64),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1864,Z7592,Z1864,Z1864⟩,(R (R Z2998 u106 106) u124 124),(R (R Z5058 u15 15) u79 79)⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u20 20),Z5974,(R (R Z167 u8 8) u20 20),(R (R Z167 u8 8) u20 20)⟩,⟨Z1322,(R Z6799 u44 44),Z1322,Z1322⟩,⟨(R (R Z2294 u106 106) u124 124),Z7789,(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,Z3372⟩,⟨⟨Z506,Z6178,Z506,Z506⟩,⟨(R u29 Z1471 29),Z7082,(R u29 Z1471 29),(R u29 Z1471 29)⟩,(R u113 Z2515 113),Z3712⟩,⟨⟨(R u16 Z793 16),Z6452,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R Z1656 u80 80),(R Z7342 u64 64),(R Z1656 u80 80),(R Z1656 u80 80)⟩,Z2770,(R (R (R (R Z4775 u8 8) u15 15) u72 72) u79 79)⟩,⟨⟨Z1096,(R Z6636 u44 44),Z1096,Z1096⟩,⟨(R u104 Z1961 104),(R Z7626 u64 64),(R u104 Z1961 104),(R u104 Z1961 104)⟩,(R u60 Z3054 60),(R (R Z5236 u15 15) u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z5247 u15 15) u79 79),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1114,(R (R Z6652 u44 44) u64 64),Z1114,Z1114⟩,⟨Z1975,Z7641,Z1975,Z1975⟩,(R (R u60 Z3074 60) u64 64)⟩,⟨⟨Z182,Z5986,Z182,Z182⟩,⟨Z1336,Z6809,Z1336,Z1336⟩,⟨(R u45 Z2303 45),(R Z7818 u44 44),(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3422⟩,⟨⟨(R Z511 u106 106),Z6194,(R Z511 u106 106),(R Z511 u106 106)⟩,⟨(R u93 Z1484 93),Z7098,(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u49 Z2525 49),Z3756⟩,⟨⟨(R (R Z905 u17 17) u20 20),(R Z6466 u44 44),(R (R Z905 u17 17) u20 20),(R (R Z905 u17 17) u20 20)⟩,⟨(R Z1735 u33 33),(R Z7355 u44 44),(R Z1735 u33 33),(R Z1735 u33 33)⟩,(R Z2782 u120 120),(R (R Z4799 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5306 u15 15) u79 79),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1147,Z6683,Z1147,Z1147⟩,⟨(R u104 Z2067 104),(R Z7686 u64 64),(R u104 Z2067 104),(R u104 Z2067 104)⟩,Z3183⟩,⟨⟨Z282,Z6022,Z282,Z282⟩,⟨Z1360,Z6846,Z1360,Z1360⟩,⟨(R u109 Z2326 109),(R Z7842 u64 64),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3527⟩,⟨⟨(R Z564 u79 79),Z6252,(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u29 Z1501 29),(R Z7153 u44 44),(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u113 Z2558 113),Z3854⟩,⟨⟨(R Z962 u17 17),Z6498,(R Z962 u17 17),(R Z962 u17 17)⟩,⟨(R Z1815 u97 97),(R Z7511 u64 64),(R Z1815 u97 97),(R Z1815 u97 97)⟩,(R u56 Z2847 56),(R (R Z4829 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5526,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1198,Z6739,Z1198,Z1198⟩,⟨Z2217,(R Z7731 u64 64),Z2217,Z2217⟩,Z3244⟩,⟨⟨(R (R (R Z324 u8 8) u15 15) u39 39),(R Z6076 u44 44),(R (R (R Z324 u8 8) u15 15) u39 39),(R (R (R Z324 u8 8) u15 15) u39 39)⟩,⟨Z1408,Z6875,Z1408,Z1408⟩,(R u109 Z2363 109),Z3614⟩,⟨⟨Z600,Z6358,Z600,Z600⟩,⟨(R u93 Z1533 93),Z7210,(R u93 Z1533 93),(R u93 Z1533 93)⟩,(R u113 Z2605 113),Z3880⟩,⟨⟨(R u84 Z1023 84),Z6546,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1853,Z7559,Z1853,Z1853⟩,(R u42 Z2952 42),Z4911⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5715,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u93 Z1281 93),(R Z6763 u64 64),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2239,(R Z7765 u64 64),Z2239,Z2239⟩,Z3319⟩,⟨⟨(R u42 Z466 42),Z6136,(R u42 Z466 42),(R u42 Z466 42)⟩,⟨Z1440,Z7027,Z1440,Z1440⟩,(R u104 Z2472 104),Z3651⟩,⟨⟨Z671,Z6414,Z671,Z671⟩,⟨(R u93 Z1594 93),Z7285,(R u93 Z1594 93),(R u93 Z1594 93)⟩,(R u113 Z2708 113),(R (R Z4757 u8 8) u72 72)⟩,⟨⟨(R u84 Z1039 84),Z6582,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R u109 Z1906 109),Z7600,(R u109 Z1906 109),(R u109 Z1906 109)⟩,Z3018,(R (R Z5209 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5257 u15 15) u79 79),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1127,Z6660,Z1127,Z1127⟩,⟨(R u104 (R u103 Z2008 103) 104),(R Z7653 u44 44),(R u104 (R u103 Z2008 103) 104),(R u104 (R u103 Z2008 103) 104)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R u1 Z195 1),Z5994,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1347,(R Z6822 u44 44),Z1347,Z1347⟩,⟨(R u109 Z2313 109),(R (R Z7822 u44 44) u64 64),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3458⟩,⟨⟨Z536,(R Z6206 u44 44),Z536,Z536⟩,⟨(R u93 Z1488 93),(R Z7111 u44 44),(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R u49 Z2530 49),Z3763⟩,⟨⟨(R u84 Z921 84),Z6473,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R (R Z1762 u97 97) u106 106),(R Z7369 u64 64),(R (R Z1762 u97 97) u106 106),(R (R Z1762 u97 97) u106 106)⟩,(R Z2786 u120 120),(R (R Z4803 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5422,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1155,Z6692,Z1155,Z1155⟩,⟨(R u109 Z2121 109),(R Z7698 u44 44),(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z3199⟩,⟨⟨Z292,Z6030,Z292,Z292⟩,⟨Z1370,Z6852,Z1370,Z1370⟩,⟨(R u45 Z2331 45),Z7846,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3533⟩,⟨⟨Z568,(R Z6268 u44 44),Z568,Z568⟩,⟨(R u29 Z1505 29),(R (R Z7157 u44 44) u64 64),(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u49 Z2577 49),Z3861⟩,⟨⟨(R u84 Z970 84),Z6510,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1828,(R Z7524 u44 44),Z1828,Z1828⟩,(R (R u56 (R Z2865 u40 40) 56) u64 64),(R (R Z4839 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z5588,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1203,Z6745,Z1203,Z1203⟩,⟨Z2222,(R Z7740 u64 64),Z2222,Z2222⟩,Z3263⟩,⟨⟨(R (R Z347 u72 72) u79 79),Z6083,(R (R Z347 u72 72) u79 79),(R (R Z347 u72 72) u79 79)⟩,⟨Z1412,Z6879,Z1412,Z1412⟩,(R u45 Z2385 45),Z3618⟩,⟨⟨Z607,(R Z6374 u44 44),Z607,Z607⟩,⟨Z1553,Z7243,Z1553,Z1553⟩,(R u113 Z2615 113),Z3885⟩,⟨⟨(R u84 Z1027 84),Z6554,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R u104 Z1857 104),(R Z7571 u44 44),(R u104 Z1857 104),(R u104 Z1857 104)⟩,(R u60 (R u42 Z2962 42) 60),(R (R Z4936 u15 15) u79 79)⟩⟩,⟨⟨⟨Z139,Z5746,Z139,Z139⟩,⟨(R u93 Z1293 93),Z6770,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2275,(R Z7777 u44 44),Z2275,Z2275⟩,Z3337⟩,⟨⟨Z486,Z6148,Z486,Z486⟩,⟨Z1445,(R Z7033 u64 64),Z1445,Z1445⟩,(R u49 Z2490 49),Z3656⟩,⟨⟨(R Z718 u80 80),Z6428,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R Z1628 u64 64),Z7322,(R Z1628 u64 64),(R Z1628 u64 64)⟩,Z2731,(R (R Z4767 u8 8) u72 72)⟩,⟨⟨(R u93 Z1070 93),Z6590,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1943,(R Z7613 u44 44),Z1943,Z1943⟩,Z3045,(R (R Z5223 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R Z5266 u15 15) u79 79),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z1135,Z6668,Z1135,Z1135⟩,⟨(R u104 (R u103 Z2013 103) 104),(R Z7669 u44 44),(R u104 (R u103 Z2013 103) 104),(R u104 (R u103 Z2013 103) 104)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R u65 Z232 65),Z6006,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1352,Z6834,Z1352,Z1352⟩,⟨(R u109 Z2318 109),(R (R Z7826 u44 44) u64 64),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3491⟩,⟨⟨Z547,Z6214,Z547,Z547⟩,⟨(R u93 Z1492 93),(R Z7130 u44 44),(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R u113 Z2550 113),Z3774⟩,⟨⟨Z926,Z6482,Z926,Z926⟩,⟨(R (R Z1788 u33 33) u39 39),(R Z7387 u64 64),(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,Z2828,(R (R Z4812 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5462,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1167,Z6704,Z1167,Z1167⟩,⟨(R u42 Z2156 42),(R Z7714 u44 44),(R u42 Z2156 42),(R u42 Z2156 42)⟩,Z3208⟩,⟨⟨(R Z296 u72 72),Z6050,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1394,(R Z6863 u44 44),Z1394,Z1394⟩,⟨(R u45 (R u42 Z2335 42) 45),(R Z7851 u64 64),(R u45 (R u42 Z2335 42) 45),(R u45 (R u42 Z2335 42) 45)⟩,Z3570⟩,⟨⟨(R u16 Z576 16),Z6278,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u29 Z1509 29),(R Z7166 u64 64),(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R u49 Z2587 49),Z3868⟩,⟨⟨(R Z988 u81 81),Z6520,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R (R Z1844 u40 40) u44 44),Z7534,(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,(R u113 Z2928 113),(R (R Z4849 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z5623,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R (R Z1222 u8 8) u20 20),Z6750,(R (R Z1222 u8 8) u20 20),(R (R Z1222 u8 8) u20 20)⟩,⟨Z2229,(R Z7751 u44 44),Z2229,Z2229⟩,Z3306⟩,⟨⟨(R u65 Z441 65),(R Z6100 u64 64),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u60 Z1417 60),(R Z6952 u44 44),(R u60 Z1417 60),(R u60 Z1417 60)⟩,(R u109 Z2411 109),Z3633⟩,⟨⟨(R Z614 u80 80),Z6386,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u29 Z1564 29),(R Z7258 u44 44),(R u29 Z1564 29),(R u29 Z1564 29)⟩,Z2628,(R (R Z4738 u8 8) u72 72)⟩,⟨⟨(R u84 Z1031 84),Z6562,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R u104 Z1861 104),(R Z7587 u64 64),(R u104 Z1861 104),(R u104 Z1861 104)⟩,(R Z2994 u124 124),Z4992⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z5958,(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨Z1309,(R Z6778 u64 64),Z1309,Z1309⟩,⟨(R (R Z2291 u106 106) u124 124),(R (R Z7781 u44 44) u64 64),(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,Z3353⟩,⟨⟨Z497,Z6158,Z497,Z497⟩,⟨(R u84 Z1453 84),Z7063,(R u84 Z1453 84),(R u84 Z1453 84)⟩,(R u113 Z2508 113),Z3707⟩,⟨⟨Z722,Z6444,Z722,Z722⟩,⟨(R Z1653 u80 80),Z7332,(R Z1653 u80 80),(R Z1653 u80 80)⟩,(R u56 Z2750 56),(R (R (R (R Z4772 u8 8) u15 15) u72 72) u79 79)⟩,⟨⟨(R u93 Z1088 93),(R Z6630 u44 44),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R Z1950 u40 40),Z7623,(R Z1950 u40 40),(R Z1950 u40 40)⟩,(R Z3049 u124 124),(R (R Z5230 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z5280 u15 15) u79 79),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1143,Z6678,Z1143,Z1143⟩,⟨(R u103 Z2029 103),Z7679,(R u103 Z2029 103),(R u103 Z2029 103)⟩,(R Z3179 u64 64)⟩,⟨⟨(R Z268 u8 8),Z6014,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1356,(R Z6841 u44 44),Z1356,Z1356⟩,⟨(R u109 Z2322 109),(R (R Z7831 u44 44) u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3501⟩,⟨⟨(R Z560 u79 79),Z6238,(R Z560 u79 79),(R Z560 u79 79)⟩,⟨(R u93 Z1496 93),(R Z7138 u44 44),(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u113 Z2554 113),Z3827⟩,⟨⟨(R (R Z957 u17 17) u20 20),(R Z6490 u64 64),(R (R Z957 u17 17) u20 20),(R (R Z957 u17 17) u20 20)⟩,⟨Z1800,Z7491,Z1800,Z1800⟩,(R u103 Z2833 103),(R (R Z4817 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5508,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1193,Z6726,Z1193,Z1193⟩,⟨(R (R u42 Z2162 42) u44 44),(R Z7722 u64 64),(R (R u42 Z2162 42) u44 44),(R (R u42 Z2162 42) u44 44)⟩,(R Z3233 u64 64)⟩,⟨⟨Z300,Z6062,Z300,Z300⟩,⟨Z1402,(R Z6867 u44 44),Z1402,Z1402⟩,(R u45 Z2339 45),Z3589⟩,⟨⟨Z593,(R Z6290 u64 64),Z593,Z593⟩,⟨(R u93 Z1529 93),Z7177,(R u93 Z1529 93),(R u93 Z1529 93)⟩,(R u49 Z2591 49),Z3876⟩,⟨⟨(R u84 Z1019 84),Z6534,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u104 Z1849 104),(R Z7547 u44 44),(R u104 Z1849 104),(R u104 Z1849 104)⟩,Z2942,(R (R Z4871 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5662,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u84 Z1238 84),Z6755,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z2235,(R Z7758 u64 64),Z2235,Z2235⟩,(R (R Z3315 u120 120) u124 124)⟩,⟨⟨Z455,Z6122,Z455,Z455⟩,⟨(R u60 Z1426 60),(R Z6985 u44 44),(R u60 Z1426 60),(R u60 Z1426 60)⟩,Z2435,Z3642⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z6404,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1581 93),(R (R Z7277 u44 44) u64 64),(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R (R Z2675 u120 120) u124 124),(R (R Z4753 u8 8) u72 72)⟩,⟨⟨(R u84 Z1035 84),(R Z6574 u44 44),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1868,Z7593,Z1868,Z1868⟩,Z2999,(R (R Z5061 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u84 Z175 84),Z5978,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1323,Z6801,Z1323,Z1323⟩,⟨(R u45 Z2297 45),(R Z7790 u64 64),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3373⟩,⟨⟨(R Z507 u106 106),Z6182,(R Z507 u106 106),(R Z507 u106 106)⟩,⟨(R u29 Z1473 29),Z7086,(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u113 (R (R Z2521 u81 81) u97 97) 113),Z3715⟩,⟨⟨(R u16 Z796 16),Z6454,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R Z1657 u80 80),(R Z7346 u44 44),(R Z1657 u80 80),(R Z1657 u80 80)⟩,Z2778,(R (R (R (R Z4778 u8 8) u15 15) u72 72) u79 79)⟩,⟨⟨Z1101,(R Z6638 u44 44),Z1101,Z1101⟩,⟨(R u104 Z1962 104),(R Z7629 u64 64),(R u104 Z1962 104),(R u104 Z1962 104)⟩,(R u60 Z3056 60),(R (R Z5237 u15 15) u79 79)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25043 ok25043)
