import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1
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
private def s32716 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3440973) (lf 57349) (lf 57349)) (node (lf 1286173) (lf 6715398548333900709904) (lf 1286173) (lf 1286173)) (node (lf 1564843) (lf 936856485035114564) (lf 1564843) (lf 1564843)) (node (lf 1663131) (lf 134154378674256) (lf 1663131) (lf 1663131))) (node (node (lf 9740205138888510980100) (lf 878288798419763216) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 15637733513) (lf 819738700165857304) (lf 15637733513) (lf 15637733513)) (node (lf 1630403) (lf 101164465455116) (lf 1630403) (lf 1630403)) (node (lf 16577798375) (lf 1153051261475323992) (lf 16577798375) (lf 16577798375))) (node (node (lf 11745239183) (lf 900827138327379996) (lf 11745239183) (lf 11745239183)) (node (lf 11142328850567594819598) (lf 7084333437505344225310) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 119311039013001) (lf 135249997512726) (lf 119311039013001) (lf 119311039013001)) (lf 134706416615604)) (node (node (lf 47832447000599) (lf 1008913531129298998) (lf 47832447000599) (lf 47832447000599)) (node (lf 65424767508519) (lf 7896107279136445759534) (lf 65424767508519) (lf 65424767508519)) (node (lf 186922882859028) (lf 135253218738246) (lf 186922882859028) (lf 186922882859028)) (lf 3424537))) (node (node (node (lf 7158066364012550996100) (lf 3440987) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 86441664369572064459407374) (lf 7379562399781945344016) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12953559221) (lf 114358336749576) (lf 12953559221) (lf 12953559221)) (node (lf 141302345441489) (lf 8707800052675719594040) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 110511187435657) (lf 1008895936393117712) (lf 110511187435657) (lf 110511187435657)) (node (lf 1044936280432214152) (lf 7084261378811794538524) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 12027736542807803314182) (lf 107761669537806) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 7449976939)) (node (node (lf 1225023080250851336) (lf 819741998096760862) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 11879702701) (lf 7379562407478526738462) (lf 11879702701) (lf 11879702701)) (node (lf 44535388872717) (lf 135250937036836) (lf 44535388872717) (lf 44535388872717)) (lf 7047159865)) (node (node (lf 118208171532435) (lf 1008916274136809539) (lf 118208171532435) (lf 118208171532435)) (node (lf 100617327796375) (lf 8265105214304626065460) (lf 100617327796375) (lf 100617327796375)) (node (lf 135804250415255) (lf 16376463464) (lf 135804250415255) (lf 135804250415255)) (lf 3309861))) (node (node (node (lf 10000375941) (lf 3375473) (lf 10000375941) (lf 10000375941)) (node (lf 10773348923200854310916) (lf 702645109854011416) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12953575583) (lf 134152230862856) (lf 12953575583) (lf 12953575583)) (node (lf 1892515) (lf 8560226106682844512324) (lf 1892515) (lf 1892515))) (node (node (lf 42333143965709) (lf 819738699561877528) (lf 42333143965709) (lf 42333143965709)) (node (lf 11068532865973856059428) (lf 783712102170083356) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 57730333745223) (lf 1099008060980822030) (lf 57730333745223) (lf 57730333745223)) (lf 130307833233580)) (node (node (lf 1543675923) (lf 900814494413422636) (lf 1543675923) (lf 1543675923)) (node (lf 12148170899) (lf 810742496027377708) (lf 12148170899) (lf 12148170899)) (node (lf 16040681615) (lf 13960085584) (lf 16040681615) (lf 16040681615)) (lf 17181884606)) (node (node (lf 31337759301641) (lf 7084234350616960499728) (lf 31337759301641) (lf 31337759301641)) (node (lf 35737953558553) (lf 1008916274136842312) (lf 35737953558553) (lf 35737953558553)) (node (lf 6510288983) (lf 972874287676063782) (lf 6510288983) (lf 6510288983)) (lf 3375413))) (node (node (node (lf 4765048839) (lf 3375485) (lf 4765048839) (lf 4765048839)) (node (lf 10847144907794593103878) (lf 774702703892070424) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 141300197744817) (lf 1153030365385375752) (lf 141300197744817) (lf 141300197744817)) (node (lf 15638241445) (lf 8560262136579375169606) (lf 15638241445) (lf 15638241445))) (node (node (lf 774704907479523460) (lf 774708756574732316) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 130303739076749) (lf 8265006121918684200988) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912455614661) (lf 8707836061681529323540) (lf 114912455614661) (lf 114912455614661)) (lf 1657385143260479568)) (node (node (lf 86321931657363) (lf 819754099167117364) (lf 86321931657363) (lf 86321931657363)) (node (lf 134702322573461) (lf 8265105209906579554348) (lf 134702322573461) (lf 134702322573461)) (node (lf 6510223377) (lf 135252279214136) (lf 6510223377) (lf 6510223377)) (lf 3383707)) (node (node (lf 101715094446217) (lf 6420178585559972954128) (lf 101715094446217) (lf 101715094446217)) (node (lf 12953526425) (lf 13153894427) (lf 12953526425) (lf 12953526425)) (node (lf 123159866687688) (lf 972885283463430212) (lf 123159866687688) (lf 123159866687688)) (lf 3440961)))) (node (node (node (node (lf 1204357) (lf 3391829) (lf 1204357) (lf 1204357)) (node (lf 1279055281468424204) (lf 8264925050528321617936) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 855787295240175770) (lf 78074452492296) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 6510338135) (lf 140751985311832) (lf 6510338135) (lf 6510338135))) (node (node (lf 84122371432583) (lf 810737552788455440) (lf 84122371432583) (lf 84122371432583)) (node (lf 12416491657) (lf 864774696439644184) (lf 12416491657) (lf 12416491657)) (node (lf 5167980613) (lf 129751768203276) (lf 5167980613) (lf 5167980613)) (node (lf 16040911047) (lf 1099008067020619880) (lf 16040911047) (lf 16040911047))) (node (node (lf 96217938911367) (lf 963859940924637212) (lf 96217938911367) (lf 96217938911367)) (node (lf 131404458762415) (lf 8264925058224903012382) (lf 131404458762415) (lf 131404458762415)) (node (lf 8560226109437932765320) (lf 7674674279463350894614) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 7986798647)) (node (node (lf 84022336846697872777953286) (lf 105558217089088) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 65424633159703) (lf 8265105211006091182126) (lf 65424633159703) (lf 65424633159703)) (node (lf 65426915254295) (lf 129756331606096) (lf 65426915254295) (lf 65426915254295)) (lf 3440925))) (node (node (node (lf 2483101701) (lf 3440993) (lf 2483101701) (lf 2483101701)) (node (lf 104464276209806) (lf 900799095412162576) (lf 104464276209806) (lf 104464276209806)) (node (lf 12685058205) (lf 130851011411976) (lf 12685058205) (lf 12685058205)) (node (lf 140752589619408) (lf 1153040264211398712) (lf 140752589619408) (lf 140752589619408))) (node (node (lf 1006739467) (lf 702645109250031640) (lf 1006739467) (lf 1006739467)) (node (lf 7181033515) (lf 8264852999531353325596) (lf 7181033515) (lf 7181033515)) (node (lf 13490512007) (lf 127552879132686) (lf 13490512007) (lf 13490512007)) (lf 16040943787)) (node (node (lf 114908697059469) (lf 900827138461597726) (lf 114908697059469) (lf 114908697059469)) (node (lf 11879702673) (lf 900806791993557022) (lf 11879702673) (lf 11879702673)) (node (lf 12248998395249496195084) (lf 107763280150566) (lf 12248998395249496195084) (lf 12248998395249496195084)) (lf 1693418338057388088)) (node (node (lf 118209782210711) (lf 117660831105100) (lf 118209782210711) (lf 118209782210711)) (node (lf 135802505322663) (lf 8265006136212335362102) (lf 135802505322663) (lf 135802505322663)) (node (lf 135804116066455) (lf 135255768875116) (lf 135804116066455) (lf 135804116066455)) (lf 3227943))) (node (node (node (lf 13221666949) (lf 3482023) (lf 13221666949) (lf 13221666949)) (node (lf 11611185285) (lf 6420178589958019465240) (lf 11611185285) (lf 11611185285)) (node (lf 1564855) (lf 7305793433487435923464) (lf 1564855) (lf 1564855)) (node (lf 1990851) (lf 8560262135479863541828) (lf 1990851) (lf 1990851))) (node (node (lf 86321394720907) (lf 900803493190197272) (lf 86321394720907) (lf 86321394720907)) (node (lf 11068532865973856010252) (lf 7379508363183486566428) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 57729796874309) (lf 101165002326036) (lf 57729796874309) (lf 57729796874309)) (lf 15906668716)) (node (node (lf 12013723795) (lf 1008900880973791267) (lf 12013723795) (lf 12013723795)) (node (lf 16308920467) (lf 7379517379178834346028) (lf 16308920467) (lf 16308920467)) (node (lf 130855844003982) (lf 15973351534) (lf 130855844003982) (lf 130855844003982)) (lf 17248813248)) (node (node (lf 48929945329673) (lf 8264825971336519286800) (lf 48929945329673) (lf 48929945329673)) (node (lf 4362543157) (lf 140747891343368) (lf 4362543157) (lf 4362543157)) (node (lf 794713) (lf 1153029267886997542) (lf 794713) (lf 794713)) (lf 3522869))) (node (node (node (lf 13355786375) (lf 3473789) (lf 13355786375) (lf 13355786375)) (node (lf 12282290311) (lf 6715398552731947221016) (lf 12282290311) (lf 12282290311)) (node (lf 141300197695665) (lf 1098992667415150600) (lf 141300197695665) (lf 141300197695665)) (node (lf 16443547845) (lf 1153049061244076102) (lf 16443547845) (lf 16443547845))) (node (node (lf 25840603766799) (lf 878297595318222876) (lf 25840603766799) (lf 25840603766799)) (node (lf 8707655931444491223180) (lf 963856087936237596) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 119311039013063) (lf 1099008061383475220) (lf 119311039013063) (lf 119311039013063)) (lf 202317388120144)) (node (node (lf 99516339658901) (lf 98966985867316) (lf 99516339658901) (lf 99516339658901)) (node (lf 134702591025301) (lf 7896017207143898185774) (lf 134702591025301) (lf 134702591025301)) (node (lf 123709085524113) (lf 118760409858116) (lf 123709085524113) (lf 123709085524113)) (lf 3326217)) (node (node (lf 828746454143238280) (lf 7379409277394614468624) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 499755) (lf 13959913552) (lf 499755) (lf 499755)) (node (lf 123159866572952) (lf 134153573367876) (lf 123159866572952) (lf 123159866572952)) (lf 3547567)))) (node (node (node (node (lf 1204359) (lf 3539285) (lf 1204359) (lf 1204359)) (node (lf 990895282651873428) (lf 810727102864588816) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 4362575901) (lf 7674521149379438624776) (lf 4362575901) (lf 4362575901)) (node (lf 1585320401457315920) (lf 134156391940206) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 110511187370119) (lf 900799095143686160) (lf 110511187370119) (lf 110511187370119)) (node (lf 15637881009) (lf 8265042148516679974936) (lf 15637881009) (lf 15637881009)) (node (lf 125357748953282) (lf 8707691942095406694412) (lf 125357748953282) (lf 125357748953282)) (node (lf 15503777959) (lf 140753999134838) (lf 15503777959) (lf 15503777959))) (node (node (lf 6420178585566483398790) (lf 1008892084880957468) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 131403384971407) (lf 810734799445983262) (lf 131403384971407) (lf 131403384971407)) (node (lf 1663051) (lf 8707836062781040951318) (lf 1663051) (lf 1663051)) (lf 135805995245751)) (node (node (lf 118207768879251) (lf 1008911880586788928) (lf 118207768879251) (lf 118207768879251)) (node (lf 93696104703966975552176150) (lf 7379562419573154644020) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 103367511432038939215151126) (lf 127557845188696) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3359007))) (node (node (node (lf 4630618117) (lf 3539297) (lf 4630618117) (lf 4630618117)) (node (lf 417827) (lf 8265105194513416765456) (lf 417827) (lf 417827)) (node (lf 4362592311) (lf 1098969577670623240) (lf 4362592311) (lf 4362592311)) (node (lf 1892581) (lf 1108019661100728376) (lf 1892581) (lf 1892581))) (node (node (lf 13624254603) (lf 878288798956634136) (lf 13624254603) (lf 13624254603)) (node (lf 11745452171) (lf 7084324429206577840156) (lf 11745452171) (lf 11745452171)) (node (lf 1646665) (lf 17181032462) (lf 1646665) (lf 1646665)) (lf 7315742797)) (node (node (lf 114910844559501) (lf 963857187447791646) (lf 114910844559501) (lf 114910844559501)) (node (lf 106114751766673) (lf 8265105202209998159902) (lf 106114751766673) (lf 106114751766673)) (node (lf 14027415751) (lf 129753513033766) (lf 14027415751) (lf 14027415751)) (lf 3113020)) (node (node (lf 7896026205551489900690) (lf 1008923970718318659) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 9076653869361651925142) (lf 1008906378532192310) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1108004270018969750) (lf 17181818990) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 3375405))) (node (node (node (lf 1006706695) (lf 3375481) (lf 1006706695) (lf 1006706695)) (node (lf 99517413499013) (lf 7379409281792660979736) (lf 99517413499013) (lf 99517413499013)) (node (lf 1581121) (lf 8707745983091911983112) (lf 1581121) (lf 1581121)) (node (lf 7047258181) (lf 8707908145663846449220) (lf 7047258181) (lf 7047258181))) (node (node (lf 95117487743109) (lf 107212584878104) (lf 95117487743109) (lf 95117487743109)) (node (lf 130303739125901) (lf 7084369465202851627036) (lf 130303739125901) (lf 130303739125901)) (node (lf 57729259970569) (lf 16375775252) (lf 57729259970569) (lf 57729259970569)) (lf 1958123)) (node (node (lf 29138736029715) (lf 810743601377476654) (lf 29138736029715) (lf 29138736029715)) (node (lf 29140480991253) (lf 7379562415175108132908) (lf 29140480991253) (lf 29140480991253)) (node (lf 5436448841) (lf 107764488110136) (lf 5436448841) (lf 5436448841)) (lf 3219847)) (node (node (lf 10330573028832560988168) (lf 6641530507245635469328) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 12416639157) (lf 10403037198) (lf 12416639157) (lf 12416639157)) (node (lf 729113) (lf 1099008062591434790) (lf 729113) (lf 729113)) (lf 3522871))) (node (node (node (lf 11208417415) (lf 734170311808974864) (lf 11208417415) (lf 11208417415)) (node (lf 12416508069) (lf 7895990173451506008088) (lf 12416508069) (lf 12416508069)) (node (lf 1153027620231151792) (lf 1098997065461727240) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 7449944167) (lf 1098997070293565520) (lf 7449944167) (lf 7449944167))) (node (node (lf 87420906365067) (lf 819744752848519196) (lf 87420906365067) (lf 87420906365067)) (node (lf 1433647) (lf 6641602572536254922782) (lf 1433647) (lf 1433647)) (node (lf 128106595147913) (lf 107762206408726) (lf 128106595147913) (lf 128106595147913)) (lf 16443662515)) (node (node (lf 702645114753925252) (lf 1008905283517022260) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 9002857885867424759972) (lf 819750794793762862) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16309215443) (lf 16376168516) (lf 16309215443) (lf 16309215443)) (lf 3408145)) (node (node (lf 972878684850667656) (lf 6420241635954756255760) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 516123) (lf 15838961772) (lf 516123) (lf 516123)) (node (lf 680011) (lf 1062958375522631750) (lf 680011) (lf 680011)) (lf 3211591)))) (node (node (node (node (lf 1335435) (lf 3490135) (lf 1335435) (lf 1335435)) (node (lf 10551816850382935736334) (lf 7379517363785671557136) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 499765) (lf 11812274184) (lf 499765) (lf 499765)) (node (lf 193520556769360) (lf 140753998577782) (lf 193520556769360) (lf 193520556769360))) (node (node (lf 10268778629) (lf 107212048007184) (lf 10268778629) (lf 10268778629)) (node (lf 1044936280432230564) (lf 6346391615862070296604) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 125357547602052) (lf 90169483231246) (lf 125357547602052) (lf 125357547602052)) (lf 860233)) (node (node (lf 44531361898505) (lf 783715955963707422) (lf 44531361898505) (lf 44531361898505)) (node (lf 8781442908838841073806) (lf 7379517371482252951582) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 44535388921925) (lf 101166076067876) (lf 44535388921925) (lf 44535388921925)) (lf 1112522164304265398)) (node (node (lf 100615582834823) (lf 109964249628744) (lf 100615582834823) (lf 100615582834823)) (node (lf 105015777091751) (lf 900818886621462580) (lf 105015777091751) (lf 105015777091751)) (node (lf 135804250415315) (lf 135254426697816) (lf 135804250415315) (lf 135804250415315)) (lf 3490079))) (node (node (node (lf 9463472261) (lf 3342691) (lf 9463472261) (lf 9463472261)) (node (lf 1466531) (lf 6641530511643681980440) (lf 1466531) (lf 1466531)) (node (lf 4228309023) (lf 936845488643768328) (lf 4228309023) (lf 4228309023)) (node (lf 1876131) (lf 8560181070686570725444) (lf 1876131) (lf 1876131))) (node (node (lf 42332338626571) (lf 783709902542848024) (lf 42332338626571) (lf 42332338626571)) (node (lf 24741897609229) (lf 6641611578635998052380) (lf 24741897609229) (lf 24741897609229)) (node (lf 40136939708425) (lf 1098986070747938830) (lf 40136939708425) (lf 40136939708425)) (lf 892973)) (node (node (lf 7674638247921714299016) (lf 810742501865848876) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 3691421747) (lf 7895990184446622285868) (lf 3691421747) (lf 3691421747)) (node (lf 14027382927) (lf 17181229094) (lf 14027382927) (lf 14027382927)) (lf 17249001663)) (node (node (lf 1253401) (lf 6346364587667236257808) (lf 1253401) (lf 1253401)) (node (lf 1515577) (lf 8265042170506912530496) (lf 1515577) (lf 1515577)) (node (lf 5973401673) (lf 134152231092260) (lf 5973401673) (lf 5973401673)) (lf 3359023))) (node (node (node (lf 1543626759) (lf 3506553) (lf 1543626759) (lf 1543626759)) (node (lf 30239724199943) (lf 6420241640352802766872) (lf 30239724199943) (lf 30239724199943)) (node (lf 175926223028284) (lf 7969885227341442498568) (lf 175926223028284) (lf 175926223028284)) (node (lf 6778560549) (lf 7969930297422576746566) (lf 6778560549) (lf 6778560549))) (node (node (lf 702640716170477700) (lf 1008913529116033048) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 103915728511117) (lf 8264961085922410414108) (lf 103915728511117) (lf 103915728511117)) (node (lf 57730333745161) (lf 972874286468104212) (lf 57730333745161) (lf 57730333745161)) (lf 7449976937)) (node (node (lf 3556974613) (lf 107214061273134) (lf 3556974613) (lf 3556974613)) (node (lf 11363464596172608782356) (lf 900814488574951468) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 5436448785) (lf 127555697705016) (lf 5436448785) (lf 5436448785)) (lf 3449251)) (node (node (lf 119307280507029) (lf 702640711807500304) (lf 119307280507029) (lf 119307280507029)) (node (lf 12416639129) (lf 11141341222) (lf 12416639129) (lf 12416639129)) (node (lf 123709622509769) (lf 134152768061496) (lf 123709622509769) (lf 123709622509769)) (lf 3522875))) (node (node (node (lf 1122313) (lf 702640711203520528) (lf 1122313) (lf 1122313)) (node (lf 11879637129) (lf 810731500911099928) (lf 11879637129) (lf 11879637129)) (node (lf 581699) (lf 1099008060578168840) (lf 581699) (lf 581699)) (node (lf 7986798663) (lf 8707908156658962727000) (lf 7986798663) (lf 7986798663))) (node (node (lf 96216999387271) (lf 864776894858919964) (lf 96216999387271) (lf 96216999387271)) (node (lf 11142112669538808283150) (lf 7895981169550786134046) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 128107668906181) (lf 127553416003606) (lf 128107668906181) (lf 128107668906181)) (lf 1108019665060905138)) (node (node (lf 810733705035423876) (lf 900819985864613942) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 9002857885867424645268) (lf 864786791067549742) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 186922882973764) (lf 118760544075846) (lf 186922882973764) (lf 186922882973764)) (lf 3162391)) (node (node (lf 1286299) (lf 774698305845559312) (lf 1286299) (lf 1286299)) (node (lf 1548467) (lf 2097307) (lf 1548467) (lf 1548467)) (node (lf 1810635) (lf 972891880533196880) (lf 1810635) (lf 1810635)) (lf 3424585))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3457357) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10478020865789331144716) (lf 7084333429808762830864) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1564827) (lf 134153573195844) (lf 1564827) (lf 1564827)) (node (lf 120960373571738) (lf 1044953872617767000) (lf 120960373571738) (lf 120960373571738))) (node (node (lf 9740205143286557491204) (lf 774708755769425936) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 12416589989) (lf 7896026202248525037592) (lf 12416589989) (lf 12416589989)) (node (lf 1663171) (lf 107761535320076) (lf 1663171) (lf 1663171)) (node (lf 15638257863) (lf 1108019663248212056) (lf 15638257863) (lf 15638257863))) (node (node (lf 96217938911371) (lf 89620667269148) (lf 96217938911371) (lf 96217938911371)) (node (lf 97318524510351) (lf 7379481342685233922078) (lf 97318524510351) (lf 97318524510351)) (node (lf 128107132035209) (lf 17181098006) (lf 128107132035209) (lf 128107132035209)) (lf 16443539636)) (node (node (lf 30238650327059) (lf 900825489529700416) (lf 30238650327059) (lf 30238650327059)) (node (lf 65424767508503) (lf 8265042160611307880494) (lf 65424767508503) (lf 65424767508503)) (node (lf 1761367) (lf 17181491270) (lf 1761367) (lf 1761367)) (lf 3490073))) (node (node (node (lf 1089541) (lf 3318163) (lf 1089541) (lf 1089541)) (node (lf 855771350710796430) (lf 864770298393133072) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12953559213) (lf 118756383326216) (lf 12953559213) (lf 12953559213)) (node (lf 123709823844560) (lf 1098992670636376120) (lf 123709823844560) (lf 123709823844560))) (node (node (lf 13490069641) (lf 1008885487811190800) (lf 13490069641) (lf 13490069641)) (node (lf 1400875) (lf 7379409283991684235292) (lf 1400875) (lf 1400875)) (node (lf 98531217821732469624815622) (lf 108861181181966) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 7449960491)) (node (node (lf 1225023080250834952) (lf 864780749256523806) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 106114751783085) (lf 864777994974527518) (lf 106114751783085) (lf 106114751783085)) (node (lf 59928820162573) (lf 17181212708) (lf 59928820162573) (lf 59928820162573)) (lf 206716105719896)) (node (node (lf 118209782145171) (lf 1008916280780783688) (lf 118209782145171) (lf 118209782145171)) (node (lf 135801968418983) (lf 7379562420672666271798) (lf 135801968418983) (lf 135801968418983)) (node (lf 135804116164807) (lf 135255500439656) (lf 135804116164807) (lf 135804116164807)) (lf 3326245))) (node (node (node (lf 11074117765) (lf 3408241) (lf 11074117765) (lf 11074117765)) (node (lf 10773348927598900822020) (lf 7895909108658213191704) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1581247) (lf 140749300629512) (lf 1581247) (lf 1581247)) (node (lf 1990891) (lf 8707800059272789360708) (lf 1990891) (lf 1990891))) (node (node (lf 42334217707533) (lf 864774695634100248) (lf 42334217707533) (lf 42334217707533)) (node (lf 11068532857727317475340) (lf 7895990175650529263644) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 48933166964745) (lf 82473304375316) (lf 48933166964745) (lf 48933166964745)) (lf 130307833233580)) (node (node (lf 10134659219) (lf 94568939356204) (lf 10134659219) (lf 10134659219)) (node (lf 16308936883) (lf 7896017206044386557996) (lf 16308936883) (lf 16308936883)) (node (lf 16040648847) (lf 14496956504) (lf 16040648847) (lf 16040648847)) (lf 17181819070)) (node (node (lf 48929945346057) (lf 7379382255796850196496) (lf 48929945346057) (lf 48929945346057)) (node (lf 4362543159) (lf 8265105225299742343240) (lf 4362543159) (lf 4362543159)) (node (lf 53332287348761) (lf 1062946280223637542) (lf 53332287348761) (lf 53332287348761)) (lf 3391797))) (node (node (node (lf 9597689991) (lf 3391869) (lf 9597689991) (lf 9597689991)) (node (lf 10847144912192639614982) (lf 7895981166252251250712) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 106115557171377) (lf 7969930263337716285448) (lf 106115557171377) (lf 106115557171377)) (node (lf 16443613413) (lf 8707836089169320017990) (lf 16443613413) (lf 16443613413))) (node (node (lf 1171471) (lf 878296495806578716) (lf 1171471) (lf 1171471)) (node (lf 130304812884109) (lf 900805692481929244) (lf 130304812884109) (lf 130304812884109)) (node (lf 119310502125765) (lf 1098997066267033620) (lf 119310502125765) (lf 119310502125765)) (lf 202317522370664)) (node (node (lf 99516071190675) (lf 864790088797028387) (lf 99516071190675) (lf 99516071190675)) (node (lf 103916265447589) (lf 6715425586424339398702) (lf 103916265447589) (lf 103916265447589)) (node (lf 15101206729) (lf 17181376568) (lf 15101206729) (lf 15101206729)) (lf 3178761)) (node (node (lf 119307280490633) (lf 6641539514444890226704) (lf 119307280490633) (lf 119307280490633)) (node (lf 864792845495992472) (lf 13154607172) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 123159866687640) (lf 1044942877501489220) (lf 123159866687640) (lf 123159866687640)) (lf 3473729)))) (node (node (node (node (lf 1335429) (lf 3424597) (lf 1335429) (lf 1335429)) (node (lf 103914386137229) (lf 6715425569931664982032) (lf 103914386137229) (lf 103914386137229)) (node (lf 1548349) (lf 1098956383530893320) (lf 1548349) (lf 1548349)) (node (lf 6510338079) (lf 1071984266475061352) (lf 6510338079) (lf 6510338079))) (node (node (lf 9731907719) (lf 819744752043212816) (lf 9731907719) (lf 9731907719)) (node (lf 15637880997) (lf 7896071238244798824472) (lf 15637880997) (lf 15637880997)) (node (lf 6778626117) (lf 16375709708) (lf 6778626117) (lf 6778626117)) (node (lf 16040911015) (lf 1108019664321953896) (lf 16040911015) (lf 16040911015))) (node (node (lf 10671480967) (lf 963856087936163868) (lf 10671480967) (lf 10671480967)) (node (lf 131403519221903) (lf 6715425577628246376478) (lf 131403519221903) (lf 131403519221903)) (node (lf 8560262138234951729288) (lf 1153030366324899862) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 7986667575)) (node (node (lf 84023517546404981246148614) (lf 963875884313002048) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 93694038668630720082395158) (lf 7084369478396991160372) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 65426780905495) (lf 16376266832) (lf 65426780905495) (lf 65426780905495)) (lf 3473693))) (node (node (node (lf 4630585349) (lf 3473761) (lf 4630585349) (lf 4630585349)) (node (lf 303139) (lf 8265042144118633463824) (lf 303139) (lf 303139)) (node (lf 12684992669) (lf 16375676936) (lf 12684992669) (lf 12684992669)) (node (lf 843877) (lf 1099005864776106040) (lf 843877) (lf 843877))) (node (node (lf 5033287691) (lf 878287699444989976) (lf 5033287691) (lf 5033287691)) (node (lf 11745468587) (lf 6420241642551826022428) (lf 11745468587) (lf 11745468587)) (node (lf 15503909063) (lf 129751902421006) (lf 15503909063) (lf 15503909063)) (lf 1071986469458493610)) (node (node (lf 97316511015049) (lf 89620801486878) (lf 97316511015049) (lf 97316511015049)) (node (lf 106114751783057) (lf 8265042151815214858270) (lf 106114751783057) (lf 106114751783057)) (node (lf 12249124497688531386380) (lf 108862791794726) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 206715166064696)) (node (node (lf 118209782145159) (lf 123156241842252) (lf 118209782145159) (lf 118209782145159)) (node (lf 135801968320663) (lf 900819986133090358) (lf 135801968320663) (lf 135801968320663)) (node (lf 1108004270019068102) (lf 17181802604) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 3260711))) (node (node (node (lf 13221798021) (lf 3506545) (lf 13221798021) (lf 13221798021)) (node (lf 15369347237) (lf 6641539518842936737816) (lf 15369347237) (lf 15369347237)) (node (lf 12819226783) (lf 7674728314962298044424) (lf 12819226783) (lf 12819226783)) (node (lf 1990819) (lf 8707836088069808390212) (lf 1990819) (lf 1990819))) (node (node (lf 95117487743115) (lf 900827138058944536) (lf 95117487743115) (lf 95117487743115)) (node (lf 97318390292645) (lf 810733699934355484) (lf 97318390292645) (lf 97318390292645)) (node (lf 44535120437257) (lf 118757188632596) (lf 44535120437257) (lf 44535120437257)) (lf 1957999)) (node (node (lf 14161207443) (lf 1008900885470511148) (lf 14161207443) (lf 14161207443)) (node (lf 8929043885775664726162) (lf 819749695282135084) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 130855843971214) (lf 1999024) (lf 130855843971214) (lf 130855843971214)) (lf 3162371)) (node (node (lf 48932092846101) (lf 5829873768000938803216) (lf 48932092846101) (lf 48932092846101)) (node (lf 3825639449) (lf 10403020812) (lf 3825639449) (lf 3825639449)) (node (lf 6510288921) (lf 1153030367398641702) (lf 6510288921) (lf 6510288921)) (lf 3359031))) (node (node (node (lf 10134610055) (lf 3506557) (lf 10134610055) (lf 10134610055)) (node (lf 100617059360903) (lf 7084333434206809341976) (lf 100617059360903) (lf 100617059360903)) (node (lf 869299194305118384) (lf 1153035862943596552) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 16443547813) (lf 1099008064738918470) (lf 16443547813) (lf 16443547813))) (node (node (lf 25840603750411) (lf 810737553593761820) (lf 25840603750411) (lf 25840603750411)) (node (lf 8707709976289488486540) (lf 1008892084881031196) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 128107132035271) (lf 1153051256911921172) (lf 128107132035271) (lf 128107132035271)) (lf 1990771)) (node (node (lf 99516071190661) (lf 107214463926324) (lf 99516071190661) (lf 99516071190661)) (node (lf 134702859460757) (lf 8264952088618760306734) (lf 134702859460757) (lf 134702859460757)) (node (lf 123159329702032) (lf 127556503011396) (lf 123159329702032) (lf 123159329702032)) (lf 3178765)) (node (node (lf 972861642219094152) (lf 711647911062257680) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 499739) (lf 14496235547) (lf 499739) (lf 499739)) (node (lf 778323) (lf 140750643134532) (lf 778323) (lf 778323)) (lf 3178821)))) (node (node (node (node (lf 1335431) (lf 3359063) (lf 1335431) (lf 1335431)) (node (lf 990895282651873420) (lf 7896017190651223769104) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 532541) (lf 8707538817509052563464) (lf 532541) (lf 532541)) (node (lf 1585320401457315920) (lf 140753461706862) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 13490004103) (lf 900827137522073616) (lf 13490004103) (lf 13490004103)) (node (lf 15637815433) (lf 963853888912982040) (lf 15637815433) (lf 15637815433)) (node (lf 109964384813188) (lf 1099008060846604300) (lf 109964384813188) (lf 109964384813188)) (lf 1908841)) (node (node (lf 1187857) (lf 1008913529384468508) (lf 1187857) (lf 1187857)) (node (lf 131403384938639) (lf 7896017198347805163550) (lf 131403384938639) (lf 131403384938639)) (node (lf 7181279307) (lf 1153040261929697302) (lf 7181279307) (lf 7181279307)) (lf 16577781975)) (node (node (lf 87421443301511) (lf 1008911876090257472) (lf 87421443301511) (lf 87421443301511)) (node (lf 93696104730989123407757334) (lf 864790089602433076) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 103367511405016791359471638) (lf 129756868477016) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3408159))) (node (node (node (lf 2483200005) (lf 3162467) (lf 2483200005) (lf 2483200005)) (node (lf 1351843) (lf 5829873772398985314328) (lf 1351843) (lf 1351843)) (node (lf 4362592303) (lf 1153012773199069192) (lf 4362592303) (lf 4362592303)) (node (lf 1925349) (lf 140753864425528) (lf 1925349) (lf 1925349))) (node (node (lf 11476787339) (lf 774708756306296856) (lf 11476787339) (lf 11476787339)) (node (lf 15772016811) (lf 774704902915325980) (lf 15772016811) (lf 15772016811)) (node (lf 44535120453701) (lf 972874286065451022) (lf 44535120453701) (lf 44535120453701)) (lf 59930564993069)) (node (node (lf 114910844559497) (lf 963877533244899358) (lf 114910844559497) (lf 114910844559497)) (node (lf 12953460881) (lf 6641611587432091074604) (lf 12953460881) (lf 12953460881)) (node (lf 16040730827) (lf 130853024677926) (lf 16040730827) (lf 16040730827)) (lf 25502253116)) (node (node (lf 7896026202252887867526) (lf 1008923977362178134) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 9076626847213796245654) (lf 8265105215404137693238) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1108003719927611542) (lf 16510779510) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3391789))) (node (node (node (lf 1543577607) (lf 3408249) (lf 1543577607) (lf 1543577607)) (node (lf 125906229502117) (lf 711652309108768792) (lf 125906229502117) (lf 125906229502117)) (node (lf 1441187619047702584) (lf 1098986070345285640) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7047258149) (lf 1099005865581412420) (lf 7047258149) (lf 7047258149))) (node (node (lf 95118293082253) (lf 963853888912908312) (lf 95118293082253) (lf 95118293082253)) (node (lf 103915728511141) (lf 7379517370382741323804) (lf 103915728511141) (lf 103915728511141)) (node (lf 57730333810761) (lf 135249863294996) (lf 57730333810761) (lf 57730333810761)) (lf 16040943791)) (node (node (lf 3556941843) (lf 819750800632234030) (lf 3556941843) (lf 3556941843)) (node (lf 33538930286629) (lf 864785691555921964) (lf 33538930286629) (lf 33538930286629)) (node (lf 44535388905489) (lf 108863999754296) (lf 44535388905489) (lf 44535388905489)) (lf 3293443)) (node (node (lf 10330573028832560971784) (lf 6715317483540607893520) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 101717107974297) (lf 10403086356) (lf 101717107974297) (lf 101717107974297)) (node (lf 6510288969) (lf 936849889374634040) (lf 6510288969) (lf 6510288969)) (lf 3359035))) (node (node (node (lf 13355901063) (lf 684626312694005776) (lf 13355901063) (lf 13355901063)) (node (lf 11208532105) (lf 8264925054926368129048) (lf 11208532105) (lf 11208532105)) (node (lf 1153027620231119024) (lf 1153040260990173192) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 7047274567) (lf 8707908152260916215888) (lf 7047274567) (lf 7047274567))) (node (node (lf 96216999387275) (lf 819740898585133084) (lf 96216999387275) (lf 96216999387275)) (node (lf 25841409253391) (lf 7084324430306089467934) (lf 25841409253391) (lf 25841409253391)) (node (lf 119311039013061) (lf 108861718052886) (lf 119311039013061) (lf 119311039013061)) (lf 16577880275)) (node (node (lf 810733705035423890) (lf 1008905279020490804) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 9002857885867424759956) (lf 7896026214343152943150) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14430134419) (lf 135253084520516) (lf 14430134419) (lf 14430134419)) (lf 3440913)) (node (node (lf 972878684850651272) (lf 6641602564839673528336) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 417835) (lf 1999003) (lf 417835) (lf 417835)) (node (lf 679963) (lf 1071965574777389126) (lf 679963) (lf 679963)) (lf 3293511)))) (node (node (node (node (lf 1597579) (lf 3539287) (lf 1597579) (lf 1597579)) (node (lf 10551960965571011592206) (lf 819734302119346192) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 4094009373) (lf 101164197019656) (lf 4094009373) (lf 4094009373)) (node (lf 123709890961617) (lf 7674728341350577111096) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 110511187370117) (lf 963849490866397200) (lf 110511187370117) (lf 110511187370117)) (node (lf 1044931881714614408) (lf 6420178592157042720796) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 1630279) (lf 91268994875406) (lf 1630279) (lf 1630279)) (lf 15638257865)) (node (node (lf 44531361882121) (lf 810737553727979550) (lf 44531361882121) (lf 44531361882121)) (node (lf 8781505959783715651726) (lf 819741998700740638) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 59928551710789) (lf 114360215797796) (lf 59928551710789) (lf 59928551710789)) (lf 7986815065)) (node (node (lf 118207768879239) (lf 963880277192015939) (lf 118207768879239) (lf 118207768879239)) (node (lf 101717107859607) (lf 8265042163909842763828) (lf 101717107859607) (lf 101717107859607)) (node (lf 119311441748119) (lf 17181638744) (lf 119311441748119) (lf 119311441748119)) (lf 3522847))) (node (node (node (lf 10000343173) (lf 3244399) (lf 10000343173) (lf 10000343173)) (node (lf 1351717) (lf 6715317487938654404632) (lf 1351717) (lf 1351717)) (node (lf 4228243487) (lf 972874285662797832) (lf 4228243487) (lf 4228243487)) (node (lf 1925351) (lf 8707755023276515573828) (lf 1925351) (lf 1925351))) (node (node (lf 24740957888523) (lf 810737553325326360) (lf 24740957888523) (lf 24740957888523)) (node (lf 59926403964965) (lf 6715398554930970476572) (lf 59926403964965) (lf 59926403964965)) (node (lf 48933703852103) (lf 8560226076996030562318) (lf 48933703852103) (lf 48933703852103)) (lf 7315497005)) (node (node (lf 936845489248256140) (lf 819749701120606252) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 3691405331) (lf 8264925065921484406828) (lf 3691405331) (lf 3691405331)) (node (lf 16040730767) (lf 12349472824) (lf 16040730767) (lf 16040730767)) (lf 17248936127)) (node (node (lf 13745439023113) (lf 6420151563962208682000) (lf 13745439023113) (lf 13745439023113)) (node (lf 35737953558581) (lf 963875879145537600) (lf 35737953558581) (lf 35737953558581)) (node (lf 729175) (lf 140749300858916) (lf 729175) (lf 729175)) (lf 3408175))) (node (node (node (lf 2617368583) (lf 3539321) (lf 2617368583) (lf 2617368583)) (node (lf 56628540203047) (lf 6641602569237720039448) (lf 56628540203047) (lf 56628540203047)) (node (lf 175926223028280) (lf 8560181037701221892104) (lf 175926223028280) (lf 175926223028280)) (node (lf 15906709733) (lf 8560226107782356140102) (lf 15906709733) (lf 15906709733))) (node (node (lf 774698310208405636) (lf 734173611149213724) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 130304812916909) (lf 7379562406379015110684) (lf 130304812916909) (lf 130304812916909)) (node (lf 99135754527527676485877828) (lf 134152230961172) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 7449976913)) (node (node (lf 1946329093) (lf 1008901984982138926) (lf 1946329093) (lf 1946329093)) (node (lf 11363464596172608667668) (lf 8265042159511796252716) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 6510223433) (lf 129754720993336) (lf 6510223433) (lf 6510223433)) (lf 3482023)) (node (node (lf 101715094462601) (lf 7895909104260166680592) (lf 101715094462601) (lf 101715094462601)) (node (lf 12953526453) (lf 1441947) (lf 12953526453) (lf 12953526453)) (node (lf 123709622509721) (lf 140749837828152) (lf 123709622509721) (lf 123709622509721)) (lf 3350935))) (node (node (node (lf 40133852274697) (lf 878287698908119056) (lf 40133852274697) (lf 40133852274697)) (node (lf 15637815463) (lf 7896017195049270280216) (lf 15637815463) (lf 15637815463)) (node (lf 614467) (lf 1099009160089813000) (lf 614467) (lf 614467)) (node (lf 7986798631) (lf 1099005866923589720) (lf 7986798631) (lf 7986798631))) (node (node (lf 9731956871) (lf 878307490923020316) (lf 9731956871) (lf 9731956871)) (node (lf 11142328850567594852390) (lf 8264916051025648255006) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 119310502109321) (lf 129752439291926) (lf 119310502109321) (lf 119310502109321)) (lf 16443654372)) (node (node (lf 1237015) (lf 100060658843683) (lf 1237015) (lf 1237015)) (node (lf 1499191) (lf 7896071250339426730030) (lf 1499191) (lf 1499191)) (node (lf 1531272257321074708) (lf 127556637229126) (lf 1531272257321074708) (lf 1531272257321074708)) (lf 3277079)) (node (node (lf 1302683) (lf 7895981161854204739600) (lf 1302683) (lf 1302683)) (node (lf 1548459) (lf 16376004763) (lf 1548459) (lf 1548459)) (node (lf 1810587) (lf 1044949474571255888) (lf 1810587) (lf 1810587)) (lf 3457353))))) (node (node (node (node (node (lf 1106053) (lf 3490125) (lf 1106053) (lf 1106053)) (node (lf 1279038238836817932) (lf 783705505100316688) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1466539) (lf 140751985139800) (lf 1466539) (lf 1466539)) (node (lf 15101304989) (lf 1071975470382039128) (lf 15101304989) (lf 15101304989))) (node (node (lf 9740205143287027277830) (lf 774698305241579536) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 11879620745) (lf 8264961083723387158552) (lf 11879620745) (lf 11879620745)) (node (lf 1728707) (lf 114358605185036) (lf 1728707) (lf 1728707)) (node (lf 15638257831) (lf 140753864687704) (lf 15638257831) (lf 15638257831))) (node (node (lf 10671480971) (lf 85767007789084) (lf 10671480971) (lf 10671480971)) (node (lf 97318524477583) (lf 783713201681711134) (lf 97318524477583) (lf 97318524477583)) (node (lf 8560262142083443769540) (lf 828759098526203926) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 2023543)) (node (node (lf 30238650327047) (lf 900825483422752832) (lf 30238650327047) (lf 30238650327047)) (node (lf 30239992635415) (lf 963865983540887598) (lf 30239992635415) (lf 30239992635415)) (node (lf 65426915254343) (lf 118761215164496) (lf 65426915254343) (lf 65426915254343)) (lf 3375389))) (node (node (node (lf 872488965) (lf 3375457) (lf 872488965) (lf 872488965)) (node (lf 87421510402190) (lf 7896071233846752313360) (lf 87421510402190) (lf 87421510402190)) (node (lf 12953559197) (lf 127552476479496) (lf 12953559197) (lf 12953559197)) (node (lf 140752589652184) (lf 8707836081472738623544) (lf 140752589652184) (lf 140752589652184))) (node (node (lf 13490135177) (lf 1008913528579162128) (lf 13490135177) (lf 13490135177)) (node (lf 3154485291) (lf 711654508132024348) (lf 3154485291) (lf 3154485291)) (node (lf 12027736550504384708614) (lf 114358739402766) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 16040960235)) (node (node (lf 79724190736521) (lf 864777994370547742) (lf 79724190736521) (lf 79724190736521)) (node (lf 97318524526737) (lf 7896071241543333707806) (lf 97318524526737) (lf 97318524526737)) (node (lf 59928551661581) (lf 11812519974) (lf 59928551661581) (lf 59928551661581)) (lf 206716105719864)) (node (node (lf 100615985488007) (lf 117658683621452) (lf 100615985488007) (lf 100615985488007)) (node (lf 135801968418967) (lf 864791189114060854) (lf 135801968418967) (lf 135801968418967)) (node (lf 118211661586583) (lf 17181769832) (lf 118211661586583) (lf 118211661586583)) (lf 3162407))) (node (node (node (lf 13221601413) (lf 3441009) (lf 13221601413) (lf 13221601413)) (node (lf 88255274414894044026257412) (lf 8264843990133075312664) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12819292335) (lf 7674674271766769500168) (lf 12819292335) (lf 12819292335)) (node (lf 1925315) (lf 1098992671441682500) (lf 1925315) (lf 1925315))) (node (node (lf 42334217805837) (lf 864780748853870616) (lf 42334217805837) (lf 42334217805837)) (node (lf 11068532865973856059404) (lf 8264925057125391384604) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 57729259986953) (lf 792716007721582612) (lf 57729259986953) (lf 57729259986953)) (lf 15906717868)) (node (node (lf 12013707411) (lf 107213927055404) (lf 12013707411) (lf 12013707411)) (node (lf 12282388627) (lf 8264952087519248678956) (lf 12282388627) (lf 12282388627)) (node (lf 130855844004038) (lf 15570698344) (lf 130855844004038) (lf 130855844004038)) (lf 16510730430)) (node (node (lf 48932092846103) (lf 684626313297985552) (lf 48932092846103) (lf 48932092846103)) (node (lf 3825655833) (lf 1008923970718318668) (lf 3825655833) (lf 3825655833)) (node (lf 5973401673) (lf 134152231108646) (lf 5973401673) (lf 5973401673)) (lf 3424565))) (node (node (node (lf 10134560903) (lf 3416479) (lf 10134560903) (lf 10134560903)) (node (lf 12282355879) (lf 8264916047727113371672) (lf 12282355879) (lf 12282355879)) (node (lf 141300197728441) (lf 8560226073697495678984) (lf 141300197728441) (lf 141300197728441)) (node (lf 15906676933) (lf 1098997069622476870) (lf 15906676933) (lf 15906676933))) (node (node (lf 17043571204107) (lf 783715955829489692) (lf 17043571204107) (lf 17043571204107)) (node (lf 6936768500368374268044) (lf 7896107269240841109532) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 128106595147973) (lf 1099005862360186900) (lf 128106595147973) (lf 128106595147973)) (lf 202317522370640)) (node (node (lf 99516339626131) (lf 864790095440904244) (lf 99516339626131) (lf 99516339626131)) (node (lf 103916265447573) (lf 7084360467899201519662) (lf 103916265447573) (lf 103916265447573)) (node (lf 14027399313) (lf 108864805060676) (lf 14027399313) (lf 14027399313)) (lf 3211529)) (node (node (lf 119309428007061) (lf 6715326490739862650896) (lf 119309428007061) (lf 119309428007061)) (node (lf 516157) (lf 13288128539) (lf 516157) (lf 516157)) (node (lf 119311374549144) (lf 1062957276011003972) (lf 119311374549144) (lf 119311374549144)) (lf 3506497)))) (node (node (node (node (lf 1597573) (lf 3473749) (lf 1597573) (lf 1597573)) (node (lf 846763051944411276) (lf 7084360451406527102992) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 4362575925) (lf 81372987424776) (lf 4362575925) (lf 4362575925)) (node (lf 6376054815) (lf 134156257722476) (lf 6376054815) (lf 6376054815))) (node (node (lf 110510650499207) (lf 864780748316999696) (lf 110510650499207) (lf 110510650499207)) (node (lf 15637717129) (lf 8265006119719660945432) (lf 15637717129) (lf 15637717129)) (node (lf 97926681079912863791333380) (lf 135249326424076) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16577781959) (lf 140753864818792) (lf 16577781959) (lf 16577781959))) (node (node (lf 11745222791) (lf 963877533110681628) (lf 11745222791) (lf 11745222791)) (node (lf 96218744414351) (lf 7084360459103108497438) (lf 96218744414351) (lf 96218744414351)) (node (lf 8560262142083443769480) (lf 7969930271034297679894) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 16577880279)) (node (node (lf 87421443301523) (lf 963875879145463872) (lf 87421443301523) (lf 87421443301523)) (node (lf 93696104730989123407855654) (lf 7896026217641687826484) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 103367511432038939215151174) (lf 135253889826896) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3490077))) (node (node (node (lf 1409392645) (lf 3490145) (lf 1409392645) (lf 1409392645)) (node (lf 319523) (lf 963849490866470928) (lf 319523) (lf 319523)) (node (lf 864795044384964764) (lf 135249057988616) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 843843) (lf 1099008063799394360) (lf 843843) (lf 843843))) (node (node (lf 9597722763) (lf 734173610880778264) (lf 9597722763) (lf 9597722763)) (node (lf 11611234443) (lf 6641602571436743295004) (lf 11611234443) (lf 11611234443)) (node (lf 14430036103) (lf 16375726094) (lf 14430036103) (lf 14430036103)) (lf 1941613)) (node (node (lf 114908697059465) (lf 86866519416862) (lf 114908697059465) (lf 114908697059465)) (node (lf 12953460909) (lf 963857187447865374) (lf 12953460909) (lf 12953460909)) (node (lf 12249124496039062568972) (lf 114360350015526) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 3113068)) (node (node (lf 6715326495144419672198) (lf 123151745384515) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 7010591510958326464662) (lf 8265042165009354391606) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 972895731106496662) (lf 16376512622) (lf 972895731106496662) (lf 972895731106496662)) (lf 3309863))) (node (node (node (lf 7231862348606289805445) (lf 3539315) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 12148056197) (lf 6715326495137909162008) (lf 12148056197) (lf 12148056197)) (node (lf 1564847) (lf 7969876220142187741192) (lf 1564847) (lf 1564847)) (node (lf 8929278100447367282850) (lf 1098997069488259140) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 95118293049483) (lf 89620398833688) (lf 95118293049483) (lf 95118293049483)) (node (lf 97318390292621) (lf 7896017197248293535772) (lf 97318390292621) (lf 97318390292621)) (node (lf 57730333745221) (lf 127553281785876) (lf 57730333745221) (lf 57730333745221)) (lf 7449960495)) (node (node (lf 7748434236364146507923) (lf 1008900880973979692) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1482805) (lf 7896026213243641315372) (lf 1482805) (lf 1482805)) (node (lf 130855441318030) (lf 16510222454) (lf 130855441318030) (lf 130855441318030)) (lf 3187075)) (node (node (lf 48932092846089) (lf 6346382602065745772560) (lf 48932092846089) (lf 48932092846089)) (node (lf 4362543129) (lf 882790748511567884) (lf 4362543129) (lf 4362543129)) (node (lf 729161) (lf 8560226090190170095654) (lf 729161) (lf 729161)) (lf 3408183))) (node (node (node (lf 11208351879) (lf 3539325) (lf 11208351879) (lf 11208351879)) (node (lf 8486322024707295297670) (lf 7379481339386699038744) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 9445602264933595545776) (lf 8560262102494514708488) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 15369543845) (lf 1153056757825585222) (lf 15369543845) (lf 15369543845))) (node (node (lf 25840603750407) (lf 810733699330375708) (lf 25840603750407) (lf 25840603750407)) (node (lf 8707709974640019669132) (lf 8265105201110486532124) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 114912455614601) (lf 11812388886) (lf 114912455614601) (lf 114912455614601)) (lf 1666396741031313458)) (node (node (lf 99516339626117) (lf 963869287243235380) (lf 99516339626117) (lf 99516339626117)) (node (lf 134702322458773) (lf 7084369475098456277038) (lf 134702322458773) (lf 134702322458773)) (node (lf 1728595) (lf 129755526299716) (lf 1728595) (lf 1728595)) (lf 3244303)) (node (node (lf 972878684850667668) (lf 7895918111459421437968) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 516147) (lf 14496784472) (lf 516147) (lf 516147)) (node (lf 778315) (lf 972886382975057990) (lf 778315) (lf 778315)) (lf 3195205)))) (node (node (node (node (lf 1597575) (lf 3408215) (lf 1597575) (lf 1597575)) (node (lf 8117414155484147122316) (lf 8264952072126085890064) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4094074925) (lf 90169080578056) (lf 4094074925) (lf 4094074925)) (node (lf 193520556818520) (lf 135256306221174) (lf 193520556818520) (lf 193520556818520))) (node (node (lf 84122371432581) (lf 89619861962768) (lf 84122371432581) (lf 84122371432581)) (node (lf 15637880969) (lf 1008889885857775640) (lf 15637880969) (lf 15637880969)) (node (lf 1026930679425286276) (lf 1153051256375050252) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 860263)) (node (node (lf 9346855575561) (lf 774708756708950046) (lf 9346855575561) (lf 9346855575561)) (node (lf 7010555477762724118670) (lf 8264952079822667284510) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1925323) (lf 1153049058022850582) (lf 1925323) (lf 1925323)) (lf 16577781943)) (node (node (lf 100615985504407) (lf 1008913531800387648) (lf 100615985504407) (lf 100615985504407)) (node (lf 101717107957927) (lf 7896071253637961613364) (lf 101717107957927) (lf 101717107957927)) (node (lf 103367511432038939215052822) (lf 130856380121176) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3440927))) (node (node (node (lf 4630683653) (lf 3195235) (lf 4630683653) (lf 4630683653)) (node (lf 1368227) (lf 6346382606463792283672) (lf 1368227) (lf 1368227)) (node (lf 4362592287) (lf 882802293115224072) (lf 4362592287) (lf 4362592287)) (node (lf 1990885) (lf 7674737355146901635140) (lf 1990885) (lf 1990885))) (node (node (lf 7453250302387237781643) (lf 774702703288090648) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8633859947400709554314) (lf 7895981168451274506268) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 48933166964805) (lf 134152230912014) (lf 48933166964805) (lf 48933166964805)) (lf 893029)) (node (node (lf 792713258540826760) (lf 1008893184392585246) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 864788446912544912) (lf 7084333445201925619756) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14027415695) (lf 16375922726) (lf 14027415695) (lf 14027415695)) (lf 25502253116)) (node (node (lf 7896026205551489900678) (lf 5756068777307456864272) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 9076653869361651826838) (lf 900825483691229248) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1777753) (lf 2097396) (lf 1777753) (lf 1777753)) (lf 3457325))) (node (node (node (lf 2617319431) (lf 3424633) (lf 2617319431) (lf 2617319431)) (node (lf 8412526040113556504708) (lf 7895918115857467949080) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1441187619047702584) (lf 1153029265873731592) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7315693637) (lf 1153049061109858372) (lf 7315693637) (lf 7315693637))) (node (node (lf 95118293049477) (lf 1008889885857439768) (lf 95118293049477) (lf 95118293049477)) (node (lf 97318390243469) (lf 819740899189112860) (lf 97318390243469) (lf 97318390243469)) (node (lf 48933703852041) (lf 17181081620) (lf 48933703852041) (lf 48933703852041)) (lf 1958119)) (node (node (lf 29139004497941) (lf 864786796906020910) (lf 29139004497941) (lf 29139004497941)) (node (lf 31339638464533) (lf 7896071249239915102252) (lf 31339638464533) (lf 31339638464533)) (node (lf 6510223437) (lf 114361557975096) (lf 6510223437) (lf 6510223437)) (lf 3350935)) (node (node (lf 84122774184073) (lf 7084252365015470014480) (lf 84122774184073) (lf 84122774184073)) (node (lf 12953526455) (lf 10403102742) (lf 12953526455) (lf 12953526455)) (node (lf 6510288921) (lf 972878686393663544) (lf 6510288921) (lf 6510288921)) (lf 3391803))) (node (node (node (lf 13356032135) (lf 878285499884830736) (lf 13356032135) (lf 13356032135)) (node (lf 15637733541) (lf 6715425574329711493144) (lf 15637733541) (lf 15637733541)) (node (lf 1153027620096901296) (lf 8707908112678497615880) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 7047274535) (lf 1099005866386718800) (lf 7047274535) (lf 7047274535))) (node (node (lf 9731956875) (lf 878301993364799516) (lf 9731956875) (lf 9731956875)) (node (lf 34637770711055) (lf 7379472335485979164702) (lf 34637770711055) (lf 34637770711055)) (node (lf 128107132035269) (lf 114359276273686) (lf 128107132035269) (lf 128107132035269)) (lf 16577880243)) (node (node (lf 810731505810817156) (lf 1008913530995081268) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 9002839869819446395028) (lf 8264961095818015064110) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1089988771729391762) (lf 17181474884) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 3457297)) (node (node (lf 237595) (lf 6715389541134645952528) (lf 237595) (lf 237595)) (node (lf 11584834534455200006170) (lf 16509747227) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1558297153620230170) (lf 134153707585606) (lf 1558297153620230170) (lf 1558297153620230170)) (lf 3342663)))) (node (node (node (node (lf 1335443) (lf 3359067) (lf 1335443) (lf 1335443)) (node (lf 10551960982613777399830) (lf 7896026197850478526480) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 499757) (lf 107761266884616) (lf 499757) (lf 499757)) (node (lf 141302345474265) (lf 8707746009480191049784) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 13490004101) (lf 963877532305375248) (lf 13490004101) (lf 13490004101)) (node (lf 1044936279761125512) (lf 6641539521041959993372) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 12027736550504451858498) (lf 11812323342) (lf 12027736550504451858498) (lf 12027736550504451858498)) (lf 15638241481)) (node (node (lf 1224988445433233416) (lf 810734798842003486) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 8781505959783715618958) (lf 7896026205547059920926) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 42336231399437) (lf 118758262374436) (lf 42336231399437) (lf 42336231399437)) (lf 7986815033)) (node (node (lf 118209782161559) (lf 963880284506996808) (lf 118209782161559) (lf 118209782161559)) (node (lf 135802102669479) (lf 963869282075770932) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804250415303) (lf 129757942218856) (lf 135804250415303) (lf 135804250415303)) (lf 3178789))) (node (node (node (lf 11074084997) (lf 3285391) (lf 11074084997) (lf 11074084997)) (node (lf 10773132750418740527108) (lf 7084252369413516525592) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 12953575607) (lf 1044931879700856840) (lf 12953575607) (lf 12953575607)) (node (lf 1990887) (lf 1098987173883461700) (lf 1990887) (lf 1990887))) (node (node (lf 42332338626565) (lf 810731500307120152) (lf 42332338626565) (lf 42332338626565)) (node (lf 59927477723173) (lf 7084333436405832597532) (lf 59927477723173) (lf 59927477723173)) (node (lf 57729796874311) (lf 1098992667817803790) (lf 57729796874311) (lf 57729796874311)) (lf 7315497005)) (node (node (lf 936845489248256136) (lf 864785697394393132) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 7717969971) (lf 6715425585324827770924) (lf 7717969971) (lf 7717969971)) (node (lf 16040681671) (lf 13154779204) (lf 16040681671) (lf 16040681671)) (lf 16577847487)) (node (node (lf 31337759301653) (lf 6641512492847125954576) (lf 31337759301653) (lf 31337759301653)) (node (lf 31339772813337) (lf 1008911876090331200) (lf 31339772813337) (lf 31339772813337)) (node (lf 5973401625) (lf 1153040262869221412) (lf 5973401625) (lf 5973401625)) (lf 3457327))) (node (node (node (lf 2617434119) (lf 3187075) (lf 2617434119) (lf 2617434119)) (node (lf 10846928735012479320070) (lf 6715389545532692463640) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 175926223011896) (lf 8707754990291166740488) (lf 175926223011896) (lf 175926223011896)) (node (lf 16443580645) (lf 8707800060372300988486) (lf 16443580645) (lf 16443580645))) (node (node (lf 774704907479523466) (lf 711654507528044572) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 130304007577741) (lf 864776895462899740) (lf 130304007577741) (lf 130304007577741)) (node (lf 99135164195684672269221896) (lf 1098979474080727060) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 7449944145)) (node (node (lf 3557007381) (lf 1008901980485607470) (lf 3557007381) (lf 3557007381)) (node (lf 101716973740197) (lf 963864884029259820) (lf 101716973740197) (lf 101716973740197)) (node (lf 53331750363153) (lf 130854232637496) (lf 53331750363153) (lf 53331750363153)) (lf 3514795)) (node (node (lf 119307280507017) (lf 8264843985735028801552) (lf 119307280507017) (lf 119307280507017)) (node (lf 106115288703129) (lf 12348489755) (lf 106115288703129) (lf 106115288703129)) (node (lf 119311441666201) (lf 891820490170613828) (lf 119311441666201) (lf 119311441666201)) (lf 3375425))) (node (node (node (lf 9739988966106397196292) (lf 734173610343907344) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12416508041) (lf 8264952076524132401176) (lf 12416508041) (lf 12416508041)) (node (lf 680003) (lf 8707538819708075819020) (lf 680003) (lf 680003)) (node (lf 6912794663) (lf 1153049062452035672) (lf 6912794663) (lf 6912794663))) (node (node (lf 96217938927759) (lf 900809546141335580) (lf 96217938927759) (lf 96217938927759)) (node (lf 11142328842320922066958) (lf 6641611579735509680158) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 128106595131529) (lf 130851950936086) (lf 128106595131529) (lf 128106595131529)) (lf 134706416615604)) (node (node (lf 30238650343447) (lf 963870381587324982) (lf 30238650343447) (lf 30238650343447)) (node (lf 31339772796967) (lf 8265006131814288850990) (lf 31339772796967) (lf 31339772796967)) (node (lf 186922882973716) (lf 130855172161606) (lf 186922882973716) (lf 186922882973716)) (lf 3375385)) (node (node (lf 1269907) (lf 8264916043329066860560) (lf 1269907) (lf 1269907)) (node (lf 1548443) (lf 891820483057057819) (lf 1548443) (lf 1548443)) (node (lf 1728715) (lf 1062963873080770640) (lf 1728715) (lf 1728715)) (lf 3375437))))) (node (node (node (node (node (lf 1138821) (lf 3375445) (lf 1138821) (lf 1138821)) (node (lf 1279055281468424212) (lf 7895990169053459496976) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 1466523) (lf 8707493781512778776584) (lf 1466523) (lf 1466523)) (node (lf 15034196124) (lf 134154915545176) (lf 15034196124) (lf 15034196124))) (node (node (lf 9740205143287027277828) (lf 783715955024183312) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 15637815461) (lf 7379562404179991855128) (lf 15637815461) (lf 15637815461)) (node (lf 1613893) (lf 118756651761676) (lf 1613893) (lf 1613893)) (node (lf 16577847527) (lf 1153056759033544792) (lf 16577847527) (lf 16577847527))) (node (node (lf 11745222795) (lf 107212853313564) (lf 11745222795) (lf 11745222795)) (node (lf 131403519221927) (lf 7895990176750040891422) (lf 131403519221927) (lf 131403519221927)) (node (lf 7969930299079227113608) (lf 972874286602321942) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 7986896951)) (node (node (lf 47832447049751) (lf 105564055633984) (lf 47832447049751) (lf 47832447049751)) (node (lf 65424633258023) (lf 1008901980485681198) (lf 65424633258023) (lf 65424633258023)) (node (lf 48934106488855) (lf 127557308317776) (lf 48934106488855) (lf 48934106488855)) (lf 3391773))) (node (node (node (lf 1409359877) (lf 3408225) (lf 1409359877) (lf 1409359877)) (node (lf 104464276209814) (lf 8265006115321614434320) (lf 104464276209814) (lf 104464276209814)) (node (lf 12685058221) (lf 129751499767816) (lf 12685058221) (lf 12685058221)) (node (lf 140752589652176) (lf 1098997068682952760) (lf 140752589652176) (lf 140752589652176))) (node (node (lf 7379382255801213173892) (lf 734172511369134104) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 3154468875) (lf 7895918118056491204636) (lf 3154468875) (lf 3154468875)) (node (lf 14430052551) (lf 118756785979406) (lf 14430052551) (lf 14430052551)) (lf 15906726059)) (node (node (lf 97316511015053) (lf 900806791725080606) (lf 97316511015053) (lf 97316511015053)) (node (lf 12953460911) (lf 8265006123018195828766) (lf 12953460911) (lf 12953460911)) (node (lf 12249124497688531386436) (lf 101166210285606) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 206716105588792)) (node (node (lf 118208171532423) (lf 117653516156995) (lf 118208171532423) (lf 118208171532423)) (node (lf 105015642742935) (lf 7896071254737473241142) (lf 105015642742935) (lf 105015642742935)) (node (lf 135804116164759) (lf 16376496236) (lf 135804116164759) (lf 135804116164759)) (lf 3211559))) (node (node (node (lf 11074183301) (lf 3457393) (lf 11074183301) (lf 11074183301)) (node (lf 12148121765) (lf 6346391613663047041048) (lf 12148121765) (lf 12148121765)) (node (lf 12819292319) (lf 8707691939896383438856) (lf 12819292319) (lf 12819292319)) (node (lf 1925283) (lf 1153035866970128452) (lf 1925283) (lf 1925283))) (node (node (lf 81000834017446539126980612) (lf 864774695835664408) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 90673421238057828838834188) (lf 7084360458003596869660) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 48933703852101) (lf 11812372500) (lf 48933703852101) (lf 48933703852101)) (lf 130307833233580)) (node (node (lf 14161191059) (lf 963864889196724268) (lf 14161191059) (lf 14161191059)) (node (lf 16308953267) (lf 7084369473998944649260) (lf 16308953267) (lf 16308953267)) (node (lf 114362766901390) (lf 15839133804) (lf 114362766901390) (lf 114362766901390)) (lf 17248821441)) (node (node (lf 31337759285257) (lf 7895891089861657165840) (lf 31337759285257) (lf 31337759285257)) (node (lf 35737953542169) (lf 10402988040) (lf 35737953542169) (lf 35737953542169)) (node (lf 5973401625) (lf 140749300875302) (lf 5973401625) (lf 5973401625)) (lf 3506485))) (node (node (node (lf 11208302727) (lf 3441021) (lf 11208302727) (lf 11208302727)) (node (lf 11745419399) (lf 6641611576436974796824) (lf 11745419399) (lf 11745419399)) (node (lf 141300197728433) (lf 8707800026287440527368) (lf 141300197728433) (lf 141300197728433)) (node (lf 15906676901) (lf 1153040265150922822) (lf 15906676901) (lf 15906676901))) (node (node (lf 17043571204103) (lf 783712101566103580) (lf 17043571204103) (lf 17043571204103)) (node (lf 8707709976289488486564) (lf 8265042150715703230492) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 110514274869385) (lf 1153049057888632852) (lf 110514274869385) (lf 110514274869385)) (lf 202317522337872)) (node (node (lf 86321931657349) (lf 864790088998453300) (lf 86321931657349) (lf 86321931657349)) (node (lf 101716973625493) (lf 810743595539005486) (lf 101716973625493) (lf 101716973625493)) (node (lf 15101206673) (lf 114362363281476) (lf 15101206673) (lf 15101206673)) (lf 3293449)) (node (node (lf 119309428007049) (lf 7084261372214724771856) (lf 119309428007049) (lf 119309428007049)) (node (lf 499763) (lf 13288824902) (lf 499763) (lf 499763)) (node (lf 1008925627905540248) (lf 1071964475265761348) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 3522881)))) (node (node (node (node (lf 1138823) (lf 3490133) (lf 1138823) (lf 1138823)) (node (lf 990878240020267148) (lf 7379508356586416799760) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4362575917) (lf 82472499068936) (lf 4362575917) (lf 4362575917)) (node (lf 1843297) (lf 140753327489132) (lf 1843297) (lf 1843297))) (node (node (lf 10268778631) (lf 864770297789153296) (lf 10268778631) (lf 10268778631)) (node (lf 12416589961) (lf 900803493458673688) (lf 12416589961) (lf 12416589961)) (node (lf 125907571875973) (lf 17181016076) (lf 125907571875973) (lf 125907571875973)) (node (lf 16577781927) (lf 140753864851564) (lf 16577781927) (lf 16577781927))) (node (node (lf 11745353871) (lf 1008895937198424092) (lf 11745353871) (lf 11745353871)) (node (lf 131403384971431) (lf 7379508364282998194206) (lf 131403384971431) (lf 131403384971431)) (node (lf 8560262142083443753096) (lf 1153035863883120662) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 16577880247)) (node (node (lf 100615582834835) (lf 1008911876090232867) (lf 100615582834835) (lf 100615582834835)) (node (lf 93696104730989123407855638) (lf 8264961099116549947444) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 103366625961301253300994070) (lf 17181573200) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 3522845))) (node (node (node (lf 2483134469) (lf 3514795) (lf 2483134469) (lf 2483134469)) (node (lf 352291) (lf 1008885487811264528) (lf 352291) (lf 352291)) (node (lf 1564735) (lf 17180983304) (lf 1564735) (lf 1564735)) (node (lf 106994141370981130044981282) (lf 1153051259327840312) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 11476770955) (lf 711652308504789016) (lf 11476770955) (lf 11476770955)) (node (lf 15772000427) (lf 6715389547731715719196) (lf 15772000427) (lf 15772000427)) (node (lf 8486466154191170060422) (lf 135249460641806) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 893035)) (node (node (lf 97316510998665) (lf 107212987531294) (lf 97316510998665) (lf 97316510998665)) (node (lf 11879686289) (lf 1008893184392658974) (lf 11879686289) (lf 11879686289)) (node (lf 12249124497688531337228) (lf 118758396592166) (lf 12249124497688531337228) (lf 12249124497688531337228)) (lf 25502253116)) (node (node (lf 7895918115861830975622) (lf 123158389325900) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 9076653869361651925158) (lf 963870381587398710) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1108004270019068054) (lf 135255903092846) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 3326247))) (node (node (node (lf 1105927) (lf 3252619) (lf 1105927) (lf 1105927)) (node (lf 15369412773) (lf 7084261376612771282968) (lf 15369412773) (lf 15369412773)) (node (lf 1564831) (lf 8560172030501967134728) (lf 1564831) (lf 1564831)) (node (lf 1876069) (lf 1153040265016705092) (lf 1876069) (lf 1876069))) (node (node (lf 86321394720901) (lf 83567984533528) (lf 86321394720901) (lf 86321394720901)) (node (lf 130304007577771) (lf 8264952078723155656732) (lf 130304007577771) (lf 130304007577771)) (node (lf 48933166948361) (lf 129752305074196) (lf 48933166948361) (lf 48933166948361)) (lf 1648378493627318318)) (node (node (lf 1220629) (lf 1008913530458210348) (lf 1220629) (lf 1220629)) (node (lf 31339638579237) (lf 8264961094718503436332) (lf 31339638579237) (lf 31339638579237)) (node (lf 1712209) (lf 2097328) (lf 1712209) (lf 1712209)) (lf 3195139)) (node (node (lf 10330573028832560988180) (lf 6420169578360718196752) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 106115288719541) (lf 936833944040112140) (lf 106115288719541) (lf 106115288719541)) (node (lf 5973286937) (lf 8707800042780114944038) (lf 5973286937) (lf 5973286937)) (lf 3473719))) (node (node (node (lf 13355835527) (lf 3383707) (lf 13355835527) (lf 13355835527)) (node (lf 11879637157) (lf 783709903146827800) (lf 11879637157) (lf 11879637157)) (node (lf 1153027620231151800) (lf 8707836055084459556872) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 9003074085041038983332) (lf 8560262142076933308496) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 9961448974183116652550) (lf 878300893853155356) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 8707709976289488437388) (lf 6420241643651337650206) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 128107668906183) (lf 101165136543766) (lf 128107668906183) (lf 128107668906183)) (lf 16577896691)) (node (node (lf 6641530511650192507012) (lf 1008905279020367907) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 6936804533563976614036) (lf 7379517380278345973806) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 712787) (lf 130855037943876) (lf 712787) (lf 712787)) (lf 3375377)) (node (node (lf 7969822186296669536392) (lf 8264852992934283558928) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 516139) (lf 15570526312) (lf 516139) (lf 516139)) (node (lf 778267) (lf 1044943977013116998) (lf 778267) (lf 778267)) (lf 3162439)))) (node (node (node (node (lf 1204363) (lf 3424599) (lf 1204363) (lf 1204363)) (node (lf 1302559) (lf 7084369458605781860368) (lf 1302559) (lf 1302559)) (node (lf 4094074909) (lf 91268592222216) (lf 4094074909) (lf 4094074909)) (node (lf 193520556818512) (lf 17181868208) (lf 193520556818512) (lf 193520556818512))) (node (node (lf 9731907717) (lf 79169938022416) (lf 9731907717) (lf 9731907717)) (node (lf 828759099600830600) (lf 8265105198911463276568) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1026930679425286276) (lf 82472901722126) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 860261)) (node (node (lf 44531361898509) (lf 774706001822973982) (lf 44531361898509) (lf 44531361898509)) (node (lf 8781505959783715651750) (lf 7084369466302363254814) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1663115) (lf 11812503588) (lf 1663115) (lf 1663115)) (lf 16577650871)) (node (node (lf 118208171548823) (lf 109956263641155) (lf 118208171548823) (lf 118208171548823)) (node (lf 101717107957911) (lf 8265006135112823734324) (lf 101717107957911) (lf 101717107957911)) (node (lf 119311441748167) (lf 16376332376) (lf 119311441748167) (lf 119311441748167)) (lf 3473695))) (node (node (node (lf 4630814725) (lf 3309923) (lf 4630814725) (lf 4630814725)) (node (lf 1400995) (lf 6420169582758764707864) (lf 1400995) (lf 1400995)) (node (lf 4228309039) (lf 891809492369981448) (lf 4228309039) (lf 4228309039)) (node (lf 1876163) (lf 7969885260326791331908) (lf 1876163) (lf 1876163))) (node (node (lf 1155085) (lf 783715955561054232) (lf 1155085) (lf 1155085)) (node (lf 1417261) (lf 8264916049926136627228) (lf 1417261) (lf 1417261)) (node (lf 57729259987013) (lf 140749300678670) (lf 57729259987013) (lf 57729259987013)) (lf 893005)) (node (node (lf 936828446616682632) (lf 783720904101576748) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 1466419) (lf 783720898263105580) (lf 1466419) (lf 1466419)) (node (lf 16040730823) (lf 135251071254566) (lf 16040730823) (lf 16040730823)) (lf 17249001711)) (node (node (lf 7896026205551422750854) (lf 5829855753602429288464) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 9076653868811560468630) (lf 7896107289032050409536) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510288983) (lf 17181884534) (lf 6510288983) (lf 6510288983)) (lf 3506477))) (node (node (node (lf 4764803079) (lf 3449251) (lf 4764803079) (lf 4764803079)) (node (lf 1368103) (lf 8264852997332330070040) (lf 1368103) (lf 1368103)) (node (lf 1441187619047702584) (lf 7674737322161552801800) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7315693605) (lf 1099008064604700740) (lf 7315693605) (lf 7315693605))) (node (node (lf 6346382602072256233604) (lf 1008889885857701912) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 130304007577765) (lf 7896026204447548293148) (lf 130304007577765) (lf 130304007577765)) (node (lf 57729796874249) (lf 828759098391986196) (lf 57729796874249) (lf 57729796874249)) (lf 1958063)) (node (node (lf 1946361877) (lf 95668450983982) (lf 1946361877) (lf 1946361877)) (node (lf 11363464596172608782372) (lf 8265006130714777223212) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 53331750395921) (lf 118759604551736) (lf 53331750395921) (lf 53331750395921)) (lf 3416479)) (node (node (lf 101715094462613) (lf 7379400270195359711248) (lf 101715094462613) (lf 101715094462613)) (node (lf 106115288719513) (lf 11007123492) (lf 106115288719513) (lf 106115288719513)) (node (lf 5973286937) (lf 1062950678941237304) (lf 5973286937) (lf 5973286937)) (lf 3473723))) (node (node (node (lf 7305658333200028598407) (lf 734172510832263184) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 12416589991) (lf 7084360455804573614104) (lf 12416589991) (lf 12416589991)) (node (lf 565315) (lf 1153049057083326472) (lf 565315) (lf 565315)) (node (lf 7449927719) (lf 1099008065410007120) (lf 7449927719) (lf 7449927719))) (node (node (lf 87420906365063) (lf 864780749122306076) (lf 87420906365063) (lf 87420906365063)) (node (lf 61026049777679) (lf 774706002426953758) (lf 61026049777679) (lf 61026049777679)) (node (lf 114912455598217) (lf 118757322850326) (lf 114912455598217) (lf 114912455598217)) (lf 16309182643)) (node (node (lf 810733704834072708) (lf 864791194952532022) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 9002857884217955877012) (lf 7379562416274619760686) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 5973254165) (lf 114362497499206) (lf 5973254165) (lf 5973254165)) (lf 3522833)) (node (node (lf 253979) (lf 7084324422609508073488) (lf 253979) (lf 253979)) (node (lf 1564861) (lf 16510050422) (lf 1564861) (lf 1564861)) (node (lf 1810643) (lf 140750777352262) (lf 1810643) (lf 1810643)) (lf 3408201)))) (node (node (node (node (lf 1597587) (lf 3391835) (lf 1597587) (lf 1597587)) (node (lf 10551960982613777399822) (lf 8264961079325340647440) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 499741) (lf 108860778528776) (lf 499741) (lf 499741)) (node (lf 141302345474257) (lf 7969930289725995352120) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 10268844169) (lf 1008885487810928656) (lf 10268844169) (lf 10268844169)) (node (lf 1044936280432230536) (lf 6715326497336932417564) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 12027664485213765386246) (lf 101164599672846) (lf 12027664485213765386246) (lf 12027664485213765386246)) (lf 128108541542600)) (node (node (lf 1225023080250851340) (lf 819744752982736926) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 8781505959233624260750) (lf 8264961087021922041886) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 59928820162629) (lf 16375906340) (lf 59928820162629) (lf 59928820162629)) (lf 7986683961)) (node (node (lf 100615985488019) (lf 1008916274136809507) (lf 100615985488019) (lf 100615985488019)) (node (lf 135802102669463) (lf 1008905279020564532) (lf 135802102669463) (lf 135802102669463)) (node (lf 119311441649815) (lf 130857453863016) (lf 119311441649815) (lf 119311441649815)) (lf 3195173))) (node (node (node (lf 13221568645) (lf 3342703) (lf 13221568645) (lf 13221568645)) (node (lf 10773348927599370608674) (lf 7379400274593406222360) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 12953575599) (lf 1062946278210371592) (lf 12953575599) (lf 12953575599)) (node (lf 1892547) (lf 7969930296323065118788) (lf 1892547) (lf 1892547))) (node (node (lf 24740957921293) (lf 819744752580083736) (lf 24740957921293) (lf 24740957921293)) (node (lf 59926403915789) (lf 7379481341585722294300) (lf 59926403915789) (lf 59926403915789)) (node (lf 44535120453641) (lf 1098997065864380430) (lf 44535120453641) (lf 44535120453641)) (lf 15906717924)) (node (node (lf 936845489248239752) (lf 864785690951942188) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 12282405043) (lf 7084360466799689891884) (lf 12282405043) (lf 12282405043)) (node (lf 13624729743) (lf 13288996934) (lf 13624729743) (lf 13624729743)) (lf 17181884654)) (node (node (lf 48929945346069) (lf 6715299469142098378768) (lf 48929945346069) (lf 48929945346069)) (node (lf 3825655861) (lf 8265105220901695832128) (lf 3825655861) (lf 3825655861)) (node (lf 53332287348809) (lf 1099008062457217060) (lf 53332287348809) (lf 53332287348809)) (lf 3506479))) (node (node (node (lf 4764917767) (lf 3219847) (lf 4764917767) (lf 4764917767)) (node (lf 10847144912193109418018) (lf 7084324427007554584600) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 106115691389105) (lf 1098987169856929800) (lf 106115691389105) (lf 106115691389105)) (node (lf 15638241477) (lf 1098992671575900230) (lf 15638241477) (lf 15638241477))) (node (node (lf 774704907278172292) (lf 878288799225069596) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 130304812884133) (lf 7896071240443822080028) (lf 130304812884133) (lf 130304812884133)) (node (lf 99135754527527676485861384) (lf 1153035863748902932) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 7315726417)) (node (node (lf 3556941829) (lf 1008913530592428078) (lf 3556941829) (lf 3556941829)) (node (lf 101716973740181) (lf 1008900880974053420) (lf 101716973740181) (lf 101716973740181)) (node (lf 5436416017) (lf 16376070200) (lf 5436416017) (lf 5436416017)) (lf 3547567)) (node (node (lf 119309428007063) (lf 6346391609265000529936) (lf 119309428007063) (lf 119309428007063)) (node (lf 12416622745) (lf 12349300792) (lf 12416622745) (lf 12416622745)) (node (lf 123709622395033) (lf 936856486444400708) (lf 123709622395033) (lf 123709622395033)) (lf 3408193))) (node (node (node (lf 79791760533807327459983364) (lf 711647910458277904) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 15637880999) (lf 7084369463003828371480) (lf 15637880999) (lf 15637880999)) (node (lf 1614019) (lf 11812306956) (lf 1614019) (lf 1614019)) (node (lf 16040927463) (lf 1099008065946878040) (lf 16040927463) (lf 16040927463))) (node (node (lf 10671497359) (lf 900805692213452828) (lf 10671497359) (lf 10671497359)) (node (lf 11142328850567594852366) (lf 6715398556030482104350) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 128107668971721) (lf 16375791638) (lf 128107668971721) (lf 128107668971721)) (lf 16443654324)) (node (node (lf 47830836387863) (lf 1008906378532118582) (lf 47830836387863) (lf 47830836387863)) (node (lf 31339772698647) (lf 900815588086579246) (lf 31339772698647) (lf 31339772698647)) (node (lf 186922480205844) (lf 16376184902) (lf 186922480205844) (lf 186922480205844)) (lf 3408153)) (node (node (lf 1269899) (lf 6641611572038928285712) (lf 1269899) (lf 1269899)) (node (lf 1564851) (lf 936856480001851419) (lf 1564851) (lf 1564851)) (node (lf 1728667) (lf 1071971072335528016) (lf 1728667) (lf 1728667)) (lf 3391821))))))
set_option maxRecDepth 524288 in
private def p32716 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4016041876790461d9a1dac68d00d212ba1d9c3b307fe0ed2801c039024a37fa7c2c22b1f091eae11687aaa003110c77c476d8f52213c3b64fff8c9218f47fec59f095d3fee0048005035920f600281ae8f5719d402e82628ef708b40a081bd06fe098c0c587ab107a1dea1bcc5670c450dd61bc83f906e93fe625385aa9e5711347954ff78826107459f470388921d020dac1b5199207246ab41b5838e073466541b1836a00440d846ff886a182c7b946c98e0618d437f46c58d9218cc3624ff581863fce7bc86bd058a3fc643487b590921ed27f7c2a505fd3fb6336825490c70bfc43188650f753fae37786fc84530ff41fb82289fd304140104fe7949e292c1dd8a4c9fcb11141d64fe3828606ba120c22b005e0afc120422783f611047518227028605d27f0c0ad022137fe05680da9bfb37f46ff86d91bf53f7e11a826d8d1e09b27b6c43f1ed93f763118fdb8bf2151224cc47f09313f661fd84011faf0cb423847d987ea1fa43ec4fd588fe19a424c4f2d88963cb2109c1f904253f4e05680d89fa307fc0fc80d89f9f15043014fcd846e0ab40104fb180ae3ec27e5c38104c53f2621f846a9f8f03ec09e474d8ec61d343f784a09f8b004c3264e838cfa128623c84a0892311fc2484e319c621c847414fc388f201842514fc188fe00fc24c4fbf867e10227dec04902e13eee11a868b0c993ee63d287628b37052c2cd85749f6f018c7c14fb581021e7e3cf8fb390be1d927d8c479094202047d7c7ef10ba1d8a7d6c2ab06293eae2bc8fa990ce202e42b880a9f4f1b5c08885469f4b11fc27d803f092d3e8e32686f30c053e8630787489f3f198c35f4f9d845600bc32982449f3713e434f47578c121d5a378c6f10df53e66001879d10ba1d2a7cbc43308a91d5e39688630eae209c30a4f9590ce215639387598eb22152246c4770919127623c849c9f2721743f74f91845609027c7c065014d3e3614c82a104ce029a7c5c5b30bc91cbe20c872e9f1311dc32884c909193e1e6a18d450e3635327c2c3550ca600cc1214f83855602cc0884f81828605c2070c44f0e85037606e800701c13dfe2ab811e9d87111c7614f739ee618527bec7170e813dee0fb843902fa08727adc4331eb53de620e8f778d7a1cca7bac6171ee711647b8c82d105e1f927b7c1fb044d3db6155832306353dae35b8eb09ed31d1c7b3c4430e853d9630681f702fe086c23ac59102f3205c3ca417382e600240bc447388ea0fdc2394f638092124a3a8c5730a7216b23a7c0030ea21d3a058c0b101b53d861918efe8f03215c3c04f53889a1d12695c65f09211e8e029805500ae014402787a3194633cc69f8d2b060a09ec6bd8f530d1e360438e82771aa53d4e13d8d7b046a09dc1368d5307561c746c04ca58ca609023d1c11b00a601443d18cf50a72325a3d1c11b00aa014402787a31a823294696830504f63ca413b8d870756355438e8d8c8f47046c02a805700a2013c7978f530d221e8c13b853904f632a46538721193d1e8e24087a29ebf1674257430d81660c340884f5d867e0eba7adc41308b13d6602481749eaf005c0d74f55828606ca7a9c53919353d4633284989e9f14c42d286029e9b19b402584949e97217c3cf47a38b3e13a425747558eaa1e8a05ac1ff01691d7e3cd86170ebe20c279fc017036d1e4679f87909e9309b4345868f0e893d1e11a826c9e8b05240d64f43828606b23c6c6050f193d06155832106353cfe43788249e7b190c37e4f3b85560c6a79cc53b0a8635da79bcf1f0c2d3cd61f08f3388463cc6196846a9e5f350464e85391a7d3cb60fd810f04513cae36b87429e5308d4348826c9e4f10942384f1b83f23c6a792c6ef0df51f263af87c89e47217c3f6481390de204a790c787104d1ece43287b29e3f3aac4134f1d902621bc4304819905e206240bc759102d3c6e21282129e330c9c2364f1788463bca78ac4190e613c4e35286c09e230c9c77d4f0f8f8a215c4334f0d85560c5a785c6810d3d3c2632e86fd0c7a1a7a783cd5f1b2e1c846d04f058eba21aa423c0b70d5a3bca3adc75b108d3c0e20d8edc9e033aac77e4eff884611aa77ec4170e613bee1f0846a9df30f747504ef7880a0c7a77ac23704721022779c2ab05d51d863b087cb071d3bc62188ec69ddf1f7c3c3c8650f0d3bb676884549dd7091c21382e48f8721943e14ee9890612143014ee78b763b962b7857c9dc715bc2c84ead9d5a1ba2770c6b91ab53b7e35c82c49dbb1ae43994edb867e3b6615584270811081e0fa82069daf0f2476ac4551da71cbc768ceab0fbd3b3e214816904213b36109820f085205d2765c43308622dba764c2ff07e60e3a763c339071d3b161ec81f09d8707ec0ca82269d8319a424b4ebf8f3a1e9642e87a49d7b03a464e47e78ebe1f9a419c74d106618ba75dc3d9011e06640f847bd90921ef275cc2ff10821ee643787b89d6f050c0104eb583f608a2759c24d05393ac63728eaf8e663ab64218eab90ca218a754c1f7086a116410f8ea78fba3a9643787908f3320bc3cc4ea387b63a86210846a8f1b10ac109475d8eba1e3274fc1f5017e082408f8e9d8f0e21943b8445d8c8618ec0fd8227032e065438c421183f2084222dc45d07ca116a74dc1f50822081a74cc1f70c1610d410e4e97814a07ca74ac3c10862116a749c5150a89) (ReplayFast.packedGroup 6 0x84a864c7870efd431e33290c585ca430e15786be9d4310f41e78ea0a183099418a50bf8c0a3c6a85ec60504253dfe06180e9043e3dfc85dc7750f2d3ebe02a84c30cfa020c7d784a2a17307547f1505989e2416285bc65d0cbe395a75bc06b1d6d42d633e8260a16305141a5431380da0c4a840c65300521d943b18f4b0f4a08ac1219081082a0a9485850b381061e8c00050b18cea01548408263067210dc1fac2ff0f7a0fd2810c043027d1ec627c84968e9f010481081771dea3d22316c7d30f620b120c4c7630ef21e943b2822d211e0dfc0a0862d04ba1d3c0c450af89e615aa821c659208540860209020a15b20542c650ab89c6124a336c66d00961262854c43d1df1429e35482b4a14b00ac0415033804a014481950a382860d9c0ba50a18b3e138c42b509f8a62165e2cb8602a13b0114249509b85ee420224ac65f09ea1252760c0491d81426629f8602a12f197434f50958cb21232825c6592095424e19f83b0a12319dc1304fb98cee015408c82f701023ee4130476b8006031e3b580c6806b00d41aa8242a11f01741bf8262a11b06440a6508ba0ca1e72844c67f0d3d00f601e82e8a10f108c235840105d5421601f8492a1073d2c1df8242a08700dc8218242a10319d4130502d8eca1d8c7a587a504863e441308263082a0d4415284370e961f341c7468b80aa40b2189c3130d163d1a1b0c14306c23f8a839c021033e04420c4c141037a0622353c3d708d50b4616886a720e541fe30a907d8faa209a83dc33f06dd41e6159864c8c0318042a350778c761afa83ac6a920e702bc15a50718a321f52837c44308e141b62208470a0d7110475a4f898a3e3e22834c4490811419e3c38e9a872f0e5c0d94fcb80ba3f2a832cf931d05418e0a18ffd06f606ca7cfc0311f3d418601f9056a0bf1094108505d8682053282dc3450299404e80984a29feb00fc0348ff4a0b301a442650578cbe125a825c5210919406e34484ae9feb12bc31884969f3f14847c44ecd9d9a3a0a7cdc5fd0a8d3d2606480209de33aac7814865828621947f14edf8c0a10a4109476d8c0a083a077c0ef0eda0982766c7f50f5e098274fd04b0c4532962278eb490df06bc432c1b3088e3ad242ec65b0d3d215e34884ae909b1a0c257474f81d61d3a424c061203520e60fc8ecc906f106c74f482f883a3fd2416c6a51f3d208e11a8f489043107476f422b8456329240fc65f1f3508660fb8218843f07dc10f423f845608fa122c22b048908f6115823c848708ac121420983ea0822101c1f5040508160fa82048fd30eec778422183ee088210ec1f70439086e0fb821a84bb08b412e44a388f2128a130c22d04c1097e116825e894b11e425247d18fd21f423cdc7e90f351e3e3f4878e8eef1fa43bb480f905e20b2402c82f101d1f6e41788048f0720bc3c147698fb61da23a9c8230ea51fce41187f29007212440147fb90921fea3bac8490ee91fe642b87f88f8b215c3e247d590ca1f523a5c8650e951ffe43287fe8faf21bc3eb47cb90de1f2a001c85d00051bb642686ec8c5f20e4317481d906e18ba2fac8210be91f5e40e85f48fab207c2fa43f58fae0fd23a5c7d507e9000e3a580028ea71d4c001500b8cc6402a82ac6430d81414e30286229fff01cc7ff501f80c2407a1dac48107693fb61198fec8483195c120459b890a166a741c0611d053d8e23f8f629ec310fc7b04f5188fe3d42695c47f1a550c36036830c8f1b07e43c6414d83fa053215ac237056908360fc820c841f07e4107421583f2085212ac23304a9124e23f8492895f1204257434b84720d2a2bac4850ae908960fd8224844707ec1115051883e1cc2427c68d109d0b3e11b82ce9efb11247be4f2980ea3ca27a6c47f1e99413e2028401075d41360c6802086c303c401042ef86c21022174c2e907f60bba825c5f90a9141261718408a08f17e42a350458cca125276dc4451db5410e1a681748f5f1f6c3d75041872a102281fc6a51d2540f6233840890132194404503b9dde114a81cc1470c0540de11682f704c1098e11682629f9708b433a8fca859f1a9c1675035860e09b23a6c6730e9940ce08a808084db01c411a83ab04d940c63318f24a05f19cc250502d804e0724041502b820e0082814c6d71ea53d7e0398f5e909f120403985a9095d1dee02e877a9077213c41d501d8cbe40723e9c86f0fa60fd241ac6831069409e2138376a04b196c789449f88f2127a811c1e3203300ec053500f88863a8a7fec0611ffa407a042c061010a3ff680c87ae892f11fc24b477990ba1de27e5c37f04c5125623f804509290d961b2835f0811021611680849ebf1a0c24084ef1ff9217e80787f2906b197c81147ef8b46180a16cc2d90fdd0ea6240868109de3d7a167c303059e02cc15a43a387460ea4204408790be20d431740858cf63f2a000c0850002021a811c4e50d3d3d560eb8f54a03b11fc80e5009a0121afa7d9c10102791fb67d987eca043082c0bb501d8092407280fc22d0cfa098a80ec4f9092d406e23c822d0cfa098c251837b0b061c6280cc7db0fea3a0a80bc4790cf216142515015889e3dba16cc85d0ec6020a166c2d9059a1022809cf230fe1404638c86871ed1403e41187aca01b0b7406d500b8d82402632186faa00f17a425385e29f4b19a47d24ec188fe3b023d5c3890f55)) (q (ReplayFast.packedGroup 6 0x107c103525b84ca3f9292cc40f08a5495e225810f0445495634685a3095d446e215911aa4a7034c8b952518e923caa927c74901c149363048614a4970f3422d5249867e109c899447588ea0872923c40107ee0cbc1735245843e42ec09052438c1a05fc10e524181fe3ad291fc5b71dc5430622290c0a47b113c3a0523b832a111c1d65239880a0fe412382e6a1d7109c8758370a46b104c3985221a46a110c9108bb9089a2ddc2278b21144203a42248ba3085e0fdc91d9239144202dc1098adb01822ed291dc76f0ee23a94755821902fa3c545438b9120a2464456d523996ee2c8451080e9176a288491bc559023d48d6221922117722884302923395b62ed4918c0c1083e48be104922d8f1e48ae4368730a453107c10492278f1e48964368734a447047c3b787711d4a1ffc872821ea443110c51085610c1e110c2278a2117722c84305842f089a2ddc074921f8ebe087a90ec0c1041147ae02182e104a90e4e01586730ba2020c3b18f930b7647aa1c8c39307da0e4290dcf4b208548660248498a013198c80451db80e6213c8ed51ed8cca47b28edc59f23b5485e5f18bed096a2f9a3bcc0610ef1401601b86591f213f1600a8fc49d9b00d40e390050f411de633e8ecc806b196401a418b8f3a1de40c552158cca011424c52138ca212328f2c7170b65138627091e49e6f3cdc399521180da48421dbc717076d48460ff81fb060a0442907c12b17b548363cf8f84a41727cc0628a10a41319a48f64ebf9d7e3e42250c4b909413ed67da8f90a3fb01a401f91fd09ce18e424b5207809205da077c2f70cee03ba902c4110dfd480e20f8732a4033a9c22b4faf8386161c7d751ff890215128d7c159235d47f60fe81ff08fe00fc01051fb87be0a5a8fcc717076147de32d86c323eb18ec34f51f38cca12428f8c0c513e147be3328f12a3db13cc24851eb80ae128a8f4c1fd03f2011c0b846a58d4a3eea8f3c565027d47963328496a3c707f40fd859f035d47860e68082a3bf19fc2a251dd8cb613fc34f47f3a03e1eb43f984a4a3b707f4201840703f606bc0db81df075d42ce8598240a3b3014c0dd807ca3af3afc12050b38f421d9c85951d5891a1fb404051b78c1646da600c4810a992f3e21a8456979b2f3c291851f17992f3e5e785251801474e27384e5053547460bf821aa39f0e1c17d51cd818a08228e5c1a1034e00828e4c5e90b61471e158831aa38b1c1c39351c3888e06a47b751c1888e065411151bf832e3dba8dec447034a088a8ddd1b51e42185a8dcc619023e1dde3bb8830a36f087c164c7910c290b0e16483e9058546d620d80bf041146ce7208c650972396a8d8c0e3027546be39a8fa9219946b62cb8546a357166430150cd8ade16f42be4f77a19a3dda8c6c40f086a46328d4c16906e9469e20791509e7b198c79e86c0a34b099c14b51a387b209a414b51a1895a153218ec6d706330c742008318a2e710a48b9519fa1ee3de28cec265076545e638b9178a337198412a519987921c9a8cbd0d32291465688787dea3273aac82851918c0a3b3a8c7c31b04ee0c7a8c6c6b91dad460622187472301462e05b820ca3130c4c09e5187854a20ba8c2c57302993c4621f8f10a30717dc2d751198c0a109410884430e8e4464237518188420f74237517f854a1aec06282c4a2fb213c42b83aea2f745144335179833a0ec28bbc517016945d621f832b08d545ce0b4820ca2ab10fc8aa50db8836436c3c7886d1eed45c630283788c5b0a94316516f828e1bcc2ba50d58c0a43548b2516d9fe21cca8b5c6f5216145a6210846ea2cf3e5482851658e8e189a8afc0b722bd458e30290fea2c314ac2f68610a2bf053c106515d87f60fdc1fc8265062e1cdc1d7515b86720efc1ab5159884a11ba8abc5c90c2120162e887268f8f053c2be45f386b21f043e387d3100a17cc2be515586563be28a9c5c90af9454615282c4a29f01e414e514d881e20841f78ed6a297027c1ef81f2a29316ec39351478ade16ec2c85145901615f28a1c70b071d45060bd8590a25b145c896513f84d63f9240ec75310391a9e21e86a6a27b21b4828513b87aa11aa89cc339077e442a89bc24706820dba897c0d1225d44d6155832502021b5c226831aa267091c1b751318d0a1a7a897c0cb004144b607a80b4a2570cbc1238296a2530cfc1b945198a3215e2893ceed0e611f263e48810a1e70a8c879512584d20eb2891c72721a61cc2890c6b71da9447e8688526a237181488d511d8d6e149a88dc78d042201040668161004144660f28624a22f0ce4885c419221544563028210810f021c3f8510d88564432889c78f102144463f3885aa21f3aac398510d8c0a432a885c3590f8a219c39851099d5a1cb2883c6ad0e6544161238370a2071d6c37351018ace18a287fc5670c4d43f62ed8624a1f7176c31150f98ab23daa87bc86b101e184286cc44b21b143d62e08618a1e708ec17250f182aa081a877c3391e1f106478a81551e1e0d62876ceab1e2943ae20282e6a1d311ac873c40105cd11c6221874708e143962f6852aa1c7202c2bc50e1865610fc23850df887e0c6a86ec60520bd436e20a80c502ba080a86cc0fd1d69435e1f0833308e543563a384430c0a1094109813108e1434e3ac8866a1a31f6c43550cf90ce1d6439550cd90d2200c29550cb81a6) (ReplayFast.packedGroup 6 0x38c17f53658e2e1d124afc7df1d561f74752905112bd4d8e22d8f5b25e94d8690e91b516bd49be213926f06dd4d7e0c68fe8a5b315645e242b385664b629aec4a725a74b4c2d652238ab2488a9adc6db023d4d6634c872a8d57145436886aaa6af03842278eb50a76363a9aac5dd26a7129c283535181d20e129a7c4e90a993aa63068ea8a2831c148a0534d817e31fa9a5c24d06dd4d261268374a68f1c1481446cd816e0822154c2a90d9a0bfa9a2c0e91d514d0e132923aa68305ac1b7533f8822487299ec6cb0e0a4a5a085c3df02154cee0ef8f6ea6731d246a7410ba4a2042a997c4a70a954c96244852ea5fb08e496b52db8dae4b6a973c2af08110e160fb8ea50f720e143e9504d83264132085c10b08263b0c97e410ba582042c20984590fbe3aac97352ef8d720a94160526d9fd23ad2085d2ef02164bec99b495fa64a2b12085c449067e109c0fd923b032a4cbc77a840904ae089436582ad01c6042c123836f24da058c0b5895f00414cde20992eca66b4c14103514f82421a4c8a7526d88660c049368f5aa517113c9455333884e10241b782511f994cc68c987df08b14cbe2138449067e07ec94b81951dea1c3c1128247220a0dbc0b1816b1fd218dc37d532d967646d4562532b844a3fa60858fe8a6533a9c10e5327848e0a62992caa926322bb2948c3370fa50c4e978929125aa0c4a96fc43b043d0c4e928831316ae2df43ccc2a5105e2ef2189c313164e1e648998edb0e922fe2899c33f22f22efc3068b7d01d210ec10f87932266464c5704799a4a21e62815c10d20553b660fe83411db11e661898b27084e2df407493250da21b543cc82470e921d041ff836f029e05a457087bf883e44f410347998d962df45938ba908724b7c12b826d060202943df8799043e18345df85dd03e14c961898b2717522df40748439084e1d243a183ff014a091c1b7814f02d22b8420f82070f0a1e24752880b043e08642f5817b0afa16d40f843139d860c4c36b924e8627113c92783130da21b5496f93238e9248f296fc991132a0294123829d0d3a19341a186ef2209042608492dea64309440b58374a63f16842f151238ba2448a98ec5c70bc6355a98dc23b06dd4c66074843b25194c5e3da878aa62b3f840028dfea6271bec1b85133884e0cfc0b49132a6231f9c7ad530f8df60dca986c16502da0082985c6fb06e94c261e683c315094c1e2028316a60b3bbc22c53039d4e1162980c435079a480492152ff9d4e087a978c41325aa4a44928874925e2038497ed2ed25f710cc21a8b08a5e34bc497752f7a3963dba978d2f10e7a1d2497b8335246a21b43f38f5b16761ae497cc6c51c1d4bde19f8bf90826109c20492490e6221b43f38f5b08b2116c4af8435079a2c24539923b02c605ac1348fcca5eb0f3453952f3a53e3d6a978c7490e064bbe20992c125db4a7c22c52eb904601b475a43138626208c0388222a5d3104c973886d0fce3d6c59d9285170d4b9e93b8edd16bd4b961518408a5c72a5c0c38a56a5c310141fd8370a5bf040c0104c01890630025d9ca85176605fc58f47e59296253c3264783839e1e0c3f252dd8d722d7a96dc44d021e3d0296cc5150d554b5e1a08020a5ab4a84948438585f20e1410c513d8f1e44f2913c41d244e46d2967c413259e3b5294ac71525294b4e2fe8544a5a33d4c301868d0de6168c38c50799dea41e420452cf886a10c458f52c188664b02966c25707214b2e1098211008237fa964ceef08b54b1e123829aa58b31fc6a0811719393e0e7c18fe11dd54b0e43687e708b54b062188b74a57f046c63f4f3b889a3cea95ec0ad1dd54aee1a18408a57318d43188718a56f49bc1bb52b588123bd4157864ca3ff120c8ff52b180e2208a956c01703654a86950874925594a8625892a10e924ac46a782dd051e323c08d8c2ea563091c15b8d4f1b1e348c16e828f04ee0a446478c2f1a7236947ce81150f3a32c47c985391d06360a950d2a10e924ac2959c6fb1b694ac65de92af8d6e36aa956cf2b25494aae769845aa5533aac39952a782f60e3a952c3351a9d4a8e05982b4a5430ee422d929f8fbe4a767559234a5370944174435d86ba102294cc6cb252f113c3a2436786ce0ba294ac70f0c994a463a48b9708263cac9485293814a143a948cb6b251f46547ad528d8c1a087a945c0e31d694a26074928782fa0862942c4131ef220bc43683ef0fce1162941c44708114a063da91a6a4ff061c93ec60d043949ee35b85591d5a49da93cc7e7249549de35b8732a4eb093c15052739e063c148da52718d7236aa937c40505d91ede3ed87b6a4db1ee43ee526b88520842934c2470541062625385b080bb01740c44f7f88763dfa8a6c6b922990e4e25b839281df016c077526788263b528f0c05523c142ce01790b2a47f182491f44a180ae12828bcc44922f146be20c91aea347023c8d151d18c1a47428ecc02723b143c620b90f0a20b109c882468b89b21a2a84dc0552135412e017904a872f05241cb500d808a4032932c41b239947ae20f8208a12b00dc84a50b580c242d28f1c07323c542de32d90b6a173019485c50cb8856432a850c07321413b5e2098ed69c6338c438e871b1c4d418633391ea90af19a490c44fd89fa418203ac07510ad3fb60258feca4c711048df52618aaa185a92fc15724bb))) (q (q (ReplayFast.packedGroup 6 0xb0a9d0c5790be2149a033c2990542019c7a350bb94ca461c54a411da17604729cfc03b02e14e7612b83aea69305ac9a4481d84b6096440e539b80d606b23c5c2a5017e46d43c587b510414e663428f46a72f053c3df53958d724e4e7698458a71f10449c753919da211629c7c43326614e367689050a6db0cfc9b6538b8a3e42529c4c1570ba216029b0c6990dd11646385856f0b76061c2c8468182161a049b082a524e620bc575536182162adc20f905110d61d749b05387867e45e2996c4411df11a06562913d265919fe33f8680a54f4a9c7b7538590aa1f829c1c56b1b1d11d6385856f0c1a11d2864c6930539074e86481d2a703064c1125377894e16b296ac411243b055c103513f833244fa8a7c00d003e05c274ec44108dd2c9e3a187410da24a52186c3ff08dd042e186844d0215175e06680b48627107c90e410b861a10bc085834d0226110c227844916fa2c9c5d4831307724b545dc83df151a4a240be85d68627042c186844316fa113c59380e908922ea41ff84271d3a091c1b78313151a05f47cc8f43078a33ba74ec10b061a110c227844917520ffc213824706de453c189c14f02160c342218b7d089e2c9c074842f0802109c1a68113062605a49bb8bb915c21e143c4878f083e3a94405886d043e1cd42f586ad0afe15f417684cf016e3a729bbc14f02d24974570430da6ee4944186537f8dae0c7a9becd390702358a9bbc3db26ed4dee25b8c56a6ef3d841864995867e0eb22ebc79500f6175c3c081d0861b0c346a789950e914dd62ac852a932b0f6c4ca53739ede01ac75a52f5884e05b406a820ca57b1fc47a582449f1b349464e82f71a913e0e7d4872c9d7b17e42a646818d021d12654c4a70a89325e20282e4932b042c1868427132a4ddc134846b16fa044c75e8427021611ac8e18bbf1d862a342f185c71a8526561239377084e11ac5be899505421a147a3806d00e2088c9bd4995884e11ac5d4824726ee2df44c889950226019c6548a8d1f1a2c9c7c180e902fa325c4af81ac9f1b3dbc95e8247084e257c9b98f8d1d694af61238427007600e497a4f8da3963f3495e4ca9a6ee019c7c682811e52109c2358ba916fa044c04c80a517724dd45938f8301d2328c6578ca9193e0e0c2608c9703ba329a9bdcc9d01d22c9a9bbc42708d626444ca8247052e0a649bb8ba9067e0ebc1d6910506de1a044af80650dde197401d80210c9a07fc9735377884e11ac9bb8a8d078a34ea9bcc039014d4dde213846b16fa091c14b81130132023c9ba8ebd964e3e0c75e53759322265471452a181d2326a186c30d02160cb41488749069a044c6d2869925422ee29afc00702214cce2ba86029d3b47ac74e811ca5ef364c6ca86d91b2148461a08408a267414481ac86b0eba497a714cf6f26be3ad24c7c42704a205b41b7430d82160d34089832d16fa263c13d8e29164e03a4186831322662ee4411806d0d3232a2186c32d02162df47148b27131e03a42138113151a40d419f921108121d241868cb0a42348445e8503596fa03a45d4817d10463e660368071192d38a64c7810b065a265471481fb1d92492419f826902c64cca714c98f02160cb454682791d921d2491e80e11efa40d45df85e30b8e38a468981c118e5263e085832d16fa091c21392f7164e03a44c78ba9067e0ebc1d6913306de1c5c7f1874900d632c24c7c10b16fa2c9c21d80e9048e0d34089914f0626042c5dc855f1326263c15b834d02262ef42b586b71a361cb443088691d4a1dd43ad8219023e1ba40c1818501723e628a7c10b16fa2c9c074843b048e2a3494487970eea1d6c5de86b70ab2453c37452f782160cb497b833f075a48ec3a481a9151a2efc2f185c71b354dce03281b2a5ef0cb43a4810b1322265491e80e126e61a1c1238427080a0ab415792e106de1bbc38c864d0cba0a7401d92f6a6e70cb43a4810b01c248f43438ba903f6109c20483430e32358c8df9371878a2a329b1c44308dd4cce2138409266605ac7e650eb84a643aa978c009036544961968ea2a20f0cb42394f8d80ce3f7a085c45102150d7e0d2912482174d8c155810b0772091c19091068217044c085834d25e24d8c155835f084e091c19082e71dd603547c691f58cb647d435f53638216104c398886d0fce4d8a9b7c413224d441e213841308b61f7c755910705cd3e7606a82e49dc716f47714f999f3a00bc7cc536d83520ec29b5c17d071d4da636582fea6cf0f4469d52f59dd610141b752eb9f3616b2967c4310782115a960c95f03650d7e928835e9d93113c975495f8682050c1b7435f82160adc1a6874917f2353c1238d231d924bec4af83b904ee0a441e8828f08b634e46d28c2f0fba1f7c329867500aa1ee43e58eab047e1e743d28f9304c2098c1af92c10e7a36dc3d58d030362160c2528d830a8614dc65881191b1d4b066d886d9259d0d7e6a784270e861d04365870506be102416682a3191e045417f435f87720cdc1af838f19aa06ec8288a4492bf358c98492f51eb63df44af4ec98e92042c6a782471a460adc1a69367077209dc14883d1051e116c69c8da5258230bc3ee86530cea01543dc87cb047e1e743d2826104c6113c070923d1ede3ad4365870502f6038c76453678e922fe42138d6326124bd419f8447086610241518f5b0fba1ee40708eb50d96) (ReplayFast.packedGroup 6 0x38be35c8e330cc638baa2dcf7d14620f5450a84430e821c144e485c722b227241e5916713b92c7e5548a5721de2c7aa2cc44124810bce75287cb0fa60864179838aa5c710241ca8314a35f1ae48d7516ba2d610225d9d2e31765515e1e281d0a8ab021ca165169888645a2335c66b0df93b360158ecca8a710949b1539b87aa0f6c1a54fc5a8323f14326535f80c64d7c0535343a8864e6a971d34325c53e761248f9ca8a30354a27c167041951361f18d62a89712c47fe543d874a50f2a24d23d084a3a742278f6f073e329407081f9287a10241968310a88f31fc60c8115193951162ee9376a887005c00881109f8b3f1400d8110a88314dc7b3543f8696102214cc299052e029434f543d829250e2a1dc3df049a026414b54398dea0d2aa1bc10d0631441e1f09106a86b07d40fb8aa8a7b3063c9ec4863854a218a8b4c3db22d14f760be93dca6734ce410c543380e23d12a18c4411edd49160749244a44b105415c834f24490c1691d83052381371e17b8dc68fd305ec3f4542f85ba0cd261ecc3b187a130461b53819fd24e040104fa38d1a3e8aa16c6c91b6950ae2b784890af150a60ac90cca84f0a9420a874aa0db1094836536b86720ef49b540678cd6019a9e0d3c10a9150960e390cca5531ae420e92a8a73b1e4c3cb874b0f7a0cdc9ce82f8a84736ac96ec6b725b9508636b9408a83f14ec6525369a6d24a5aa0ec15502de331aa0dc23b06ad506600c80130221505e38591488f071e0c22d4fd788463f5aa0ac3bd071d504e3648d4aa8231ab417454079dea102417394070dea092c326540f8c9a4a5436a87448def1bdc2b9834aa7c7503c9f18b96a81f0f241df8ba8a81b0d1c1d7540b86720d5aa04c32104ca111478644ed89da029aa03c649003e0d2aa02c01700120362a01c01701b150060ac910aa7ff104422c513b887a44ea9fec4a70a194fee20c9276a7f34f347828f14a7ef08cc11a8298a7ab0fcc19b93d4a54f1f2c95353f5807203629f9c4411df54fc69e28a84a7df1c5c81453ed814a07ba864c079047643229f5c155198d4fa6193843f22754d962249364a7cf10f41ea846ca7cb05741ac51998b7646629f1c3c3171d47368a8931723994f8613290c106320c3e202830e9da73b4c7ad5307843605ec8ce925b0e6e4c1a9efc4350d014f7621c87cb1d4a0e2c10c825701c60c52251c4a30f114f6e1e48456a7b30d1492d50a786160cd2188c311214d4f5e1ea84729baf376479e8dd690ab219c1e58854a7ab0ebc9e9c25705f548963ec9224a7a31ae49e7cd471e7a352a180c43508b10bf618083ef05f94f169e28efca79b105c0ae8206a79705748854847883e1e1c7558846a7930c4c7829276a4ff10e493f4847a3d6211c39953c78f0e081a9e2c86b0eba43c29e1c04300820dba978d37125e2036a9e0c54d094e15aa9dfc40f0589488e1ef9222a77b00140b853b786e6011c1b85371801e001406d5341849a4d02984d309276d021e9b88086a77317442e68a90a6e30f6c9dc80878e923cac0435309a6124dc29ddc52f21a23de29dcc087089a1084193846aa76f4c245d453a38d8a36aa9a8c43108a54d2e330865d06e94bae25392eaa68706040be8b308c77190c31d8718a6731e043ca52e98cc61b023e8c7d110b51a3e3478718861f1cdc18752a586221022944c26505310c3e18783aea4db06940cf8020a46f03748bb5223867e4d0a8fcc04100860dd2085c3352671021e0858113010e0cd499c808787b6021a853c0b3214d42ee3c391b4929f2a342e38bbe929315cc301470788521ad60b6934a8d5f3ba49364681881e1162043d2a5010e1d22319c79509471e040e740878d02042c91b8087054a20bc31986c50d72128c6ad90bb078a17445d88d932386178a319c087246e0a944178443165e1ae4152882f083a03a421d92e910c23a943dc935104320be40bd8257132a2ec2251d173016e096e35c93a8810f1a04221810b246e10a40fc91f915f632947b7894f14ca1744043833f238610242f180b3056a365c32182598c661bea043ca650ba225244a68ec9169e0f146ab8d5f1a4e178c2d0859f0bd2402c12c825b0b0635846a984b11ab61c1c25186b50d5e021a4a7c10b0d0248dc22191f915f632944a7842903f23bd40b4926322e638a476186c516be400c1268ec90ab21adc0f9829d1b1213fc2f051f9821610a40fc80e90876488c53285d127464edc9448b4f067e47e29dbc7930f2e1e5475587bd0eb21cb417f86cb0db21d149dac7050e454e8e21d810b05460fa42048731067e21845a78ea52511488e085917316be02dc35b9222a5d3107439951f9887603a498c821916c205ec8fc5237821648dc9748b7ca46f042c59d86b9083a1ccc4348775088648dc9da8b08a46f042c59d923714e62e1c35c841d0e6621a4401877510c23a940618559105e14ac362812307de17b46ad81c1043948de085868116761ae420e873310d2200c3da877502d245cc3628b87016e356c667855924f648dc9d181230a5e00cc34c80e71d994ed60858b3b1d6a038c5c39237818648da9d9c14f21994ec64d589af00414e9e4308730a54b042c9d392a4a75f0dbc3358372a75b1b146a352a582264a929d5c447075d4ea620e916d05890d7e223835ea5070cfc94153a78d0210a49b153a5883a1cc29d1c0c30d7a)) (q (ReplayFast.packedGroup 6 0x224e2da89991126107c32286370d7e1adca828bf113463ba430e8daa9127266424084832a5e24a44ce88cb1346182c44949298902120c30688939252151c07f92311125232e2ed9133119554be4cc952f134654b63108bf92a5954be2a7841f0c32209c7559276aa5b186c774552b8aee1efa820c47f1ae90e661cc9040aa53045403e552780a2046426b80808cab014c32a4fb580ae00a47da46558052070404140318caa00c2a90d5211b22361425e8d7899e7549c67985891b01549e2c385851a0154962bb8d70aa47350c6a287211a755486a908d87098235daa90c4d3097635eaa86c41f1dda480a018c0312a19547e33984a0aa3b015c01381c701051fae3f5951b9f261282a8cc6b71131545e02981c101dd54560158f88a147011c851551380860b54a88c1271bfd3e8e2408fa2aa1f009408d8080aa1b149424640ef89a24292054c0a901dd542e0518a86aa131e3c18955078c36165aa82c5550d6e3cdaa81c4250419128e0ab84a324395406219845907d20bfaa7fc56101d2487a7bac4350c163dd2a7ec41d0d723cda90fc60b243d53ee1e19350a9f3055c92e8f219e425382a7bc063014d53d601480809f8719f47e154f3806e091261bcc35096a30daa78c421298e11b2a77c55b0ac228a29dec011277953b62ea8618a9d705f421c9478a9d3181410a54e7a96e1842a72c5630c45146e2e4856f0c12455c412882710123aac2bc87310e5a0fac28d87d6a72b104c9ca54e38dca1d6c415485988ae3dc430c4819903221629edc40d27b5538630485c10c2945ee8bd8f148b2318342c8439380ae0e4a9ecc3d927b14d261ef93488da7109474e42b38da60aca816c03320590d860358360a0e701ac839517d80e645f2a6ac41129a943ae32e90eaa9bf167ca654e05a9be037a626cc4d099231b26e0c3711d820dba659ccb31c0a3702a6fc01702e153762a4851701bd536e1fb83b0a8fb0944a3e54d9801e001406f54d7a4ca2d1aa6ad03b041142360b1908ca9a703a49f854d19e0a3de2a67c43524854b7e07492dea99b215c97054cb80e612ba3c8c7910c2d012e0258492a96352bc62694b118d9532631884aea98f0ffc1fb83709eef030c7bb54c59ee2116aa61c0170012036a642c525190953060a38170a96708cca594fc988423f22a5fc5570aba2b8aa5ec07b03a152ee2688e3ea50707ec94154b9a61a0842a5bd193104d52d62088208a95f52bc72484b91cc152ce11b82e6a96312dc62c54af898a134471b51f9a3f237fa846c573211952b60ce8994a9573de44ef54a99e9a12447b1866906e95286a508492a94f3a9c34054a58b9616dc54552b7883a51ba025c04b256d528e3ac8728a94310a40b6804504194cce1a083432665527e21492fd06e60dc4119930ca93b104c5e7549b82f651e2a4cc43b28f1525e1198235053952161199484a92b030454c475f8c161d7c10d549395e649945505491867e523e22483aca11b0d04846548d8b822a9a164c60b0592086aa45c007000a0442a44d297089e213c7b752b5884e4ad2a43c3f70e89521611a8296a90710ec5bc54819cb239bc2628c62979b2f345f8547f86820ddaa06c4490e1e5032a3ec16b009951ee2198eee8f231e4410e54798c160b2410e5477818602fc5524363886a4bfa1aec36306b941a619f9068a8eb4ae4792547382d6058c7f454718cd21bea95bc427008a012495b546fa21e209aa36d23907be441295fcd41257e3062a35c4af0c7a15d2a34c16302d640aaa33c1970bba16b2a32c0c11561518e0748954a70b4e1422d5461885207e496bcef525ae1022993c3df264d517e305843508263dd2a2ec4130dfd381617b8e04a8b718f431886faa89308cc11c9448a3f7091c8fd54498c9618e498954279d563de2a08c60b086a487aa03c42903f2190c95192baa7e310ec8db477b8cee1dea9ebc3730dde4a9a9d7c80f0c314ea62ea8728a61f18247b952ad878626fa953d3af261d4736304858ca3830f1450b50ef883a2cd2837c00f25593dde35e841d1eed3c7678e923e9fd7004400281769faf03fc8e042f3887607dc1794ef18aa24d82777d2651dde1a02717c4472481228607f8ca48f83031435d91cc8eff10ec921477d86623c9a3a5c2a505f5073e221874b06663c9c0e783b908e5073e3a594590666435c22187410e0a3cac3e08b1514fa2dac567843b11422e3c0be81570ba2073c3be877f0f961e1c1c783e724392c7e20f87871d5647ac39980b7282122867be93e71742108c9218b451de21e4a3e0c74b28b20ccc86b84430e823cac9eb8b1f0e0a50d483784230f822dd456290ef14e51f0621d87c1148a2b6455b936b0672509c3e647c1a7e24a9c9e28a648e973d9c36a86d11e56515450a8a091142287c3e083bf13de07dc4508a1f086e285419c84430e821c147eb81f9084a106471783e113924dac3e68eab284e1d2c39789fd05461ab419694069c5f11b4719832d1fd638bc4fe4fd793de27747eb89fd254f0a9420b81f720db10dc19c86b90fa6218439747c19ece1b447958a091142287c50a83bf0f82512483647c1942a277420b8f2b14123d9c36888a1143e10dc19c84430e821c140ae8359254e1f02450c8a511422854221874107aa4a54a2d94531d862774a1a8fd713de105c4fe843b054a3c0c35c8e2f10d24ea43da922525dd) (q (ReplayFast.packedGroup 6 0x178a144c0d3066204fc17482892ac548e629289b308862f9c21590472472034c2b28331041a17a40f29562a47314945f390f5a1ea244c2b549b38a4a2f9c4d1c6370c921d24959487ba47a54f498f452590f614946a0487b865e21ea292c87b065e21ec2b29569135e18fc31b869f208e268c4d78749136614924d1c48108fe108c221846b0a4a1a646b58d7b29a254e2292c525120123be198847090f7411c4d1887a91d31044aaa487b8d96411c36b8893135e16d431b864911d221ec30c88271d563c5447786fb065a48e247dc32d24d121ee4d7887b0b6a23ec30c882510621ee43f3950101c603a465288de88e3108c2385239a9c61ab491c83db220955a64d19046990b359c6428d88a9c7538c30c5567814204f23e0c41b0f815596755872c9f5b0c8c7d65563884a11aaab0c43527fd22662aa8898aabf104c93b4ea7a99e3a9c5e7555d8c8a006c2fd86070812551415a555b912622aa4d9c47f136635d27bac4111ee93e9e24080150906006c7d38544a9df1554a775559898a312a83ed07d0c25074e90e815703a5555e401882a9ee33dc422b5555886611628f2c481090a4792aa9c3c308b547960ce91e4aa7b48f4761953caaa3178c6cd554f9126237a9d7d3af10d555361e7846ea48b10ec922554b8d261caaaa4d3cd222615f2aa2c01f001a10acaa255478dfa352aaa2c0d32a8705d4106508786ce421a4d7c6450c6e1afc4d786370c921bec6d3554188a21d22807c333201d54fe7688bce8d8f1b1c6d3553d8c7e192438c953b889e46fa0efc1df0b6514be93b86b710d2200c297553989723092776c4191dda3c52a9bc0a103e554d619f83cf087a0eb24d9c4811b0626cc25b8da49133158444c5533915624340bf88deaa6343b4413552d8aae185aa95c55910f52f9e0fc8be69e2f0c8c78b552581863222a90c1fb0c05251635b86b9128953fe6798cf6a95f3d1c14d546787ba3f227d6c43f1f594f863028624a76311249f0537b9bc212e46f65217a95e130c26c84cf1c71404e25a84c1189d26be35b89ae92d7133462d47918c1610e43c84913a08e22943a484430c9218dc37d88a50c8a404c2c185e312261afc2b788a5003e0054006801b1b4e1adc35c93b1128a538441388091d56454c78a814f12d6540c1ee8ef905aa46a2489c8a51126244ca7088271d564e9478a88e311de0cb477c50138c9218dc37d88a50c8a18dc240801f002a003423f801b0d7e485c9d88d711afe369c35c89452026362c2b088990662352a809c4b10a0213fc6158da10056015c33990132425411e82386370c921bea823c6450c6e1afc4528d97208e485e35b8da6a08f007c00a800d003617249d84f0588963ad246cc5cb27e1229644986450c6e120423f88d91e0a43d445292170c3a181435f89070a0e1adc6b68d890a421564644887b024a411a90bc8d91dd1229645289010c0a24a431150f58c6e19249594f058ac6229444988d912022f9e3028ee891b318dc32486fb17e52296240847f11b1224e240847f1126229446cc8d91e0a485c5f384b313453c167828483090a43d49bd861d0c054dee24089b32a4143d624184852083187c3014f0591b212046c19041096a268c6cd48d991b2120423f8d751aca2f8c25d89291ad12296449848108fe43d44d98f051aca35ac26088a5296e1862452cf0508fe12046b2889321ea26cc6b584c5183a359c9fc88a5026634f2782c89326f643d425a94672326209c30c8f04a8cf224c87a89b326f612dc25c8c2528ce361aa68c015001a079c0539467826635129bdc6370c921bec2408d7ea1eb224c87a848108fe4dec6b284bd1ad54dee25984c91af543d64d98892a083120423f8d750966360a4d9c4b10c7e18dc34f495989a24dea497c92f27e22562465c8cb24b926a6a689264926710eca7f48b1a23e480a449c8b1112618dc32486fb1b15224e292893327f222942b28892926722c449989a3aa5a2fa44948d8e926724cc45889a32a56361430f8d9a934724cca958bed1dd123461958ea0913b0cbc12382e8910354ac30c452591a224cc44088270f0e3aac8f58525240522064588893090211fc30c86170b6a182c30488810aca028c28348818902121444e89a328ce48c444049a3a462175443a489da4622272468c8b1112652dc4684933916223644c0893291a3120424286190c2e43d42ea860b13522344a33892e93034144435880f12eb172430c48d991b2410423f861f17c63ba2499c8b111263c142b288d98c6e192423f86fb1c8922c645888d89253187477448d98c6e192437d847f1ae122c649488932326209c42986370c921beca9789a30b6a153c2408483226624cc2ee88d90c2a182c458854701fe158443a49338f7e053c9fc89a30b6a153c240847f126654944ba89b30a121a4c395872307721c143858375130209d42248f5c926724cc30a552f9346177c89988d0aa4b4fe489988a5014223624d1c54f08fe12042828507014a0a54051828d13453c169fc88a4934708043228637003e0034324801b02e21bec1ba86bf01b2268c9fc896a934724a44d148a5914a021c4ba49a388fe268c291c5231ad9268e23f8c82933b52dc4cc49338c12182c2a78481090624cc2a380ff0ac222724ccc5c90c2924a6290851f2451232e78292029127224c31b864908fe1bec3df95251b2d) (ReplayFast.packedGroup 6 0x5ec0ce89090c1a305415f879718564ba461347978d26236c08a811b04361e5c3ad86e8982b02fc46d8113002608cc00c8c15022a326410d81111d4a0c9c3ee93df11ed1c0605b91730c72192c38086470466347c15f86c6aaf310f42128ef4aaef346415f95758d82356aa0ac33928291a9622282ab063607e42158409068a0d1c35280cd01aa0082ab9c09904920a5aab8ce2d0e3e39faab7c6b90d6e27e2a73c5c929cd55b60438a2a9893404c62440d9801e001406c4ec7830e0efc38584391d8d11d62dd8474aad7480410e55699ac2355c38d8d58a4f3185493c8830aabb05fc2e19478aab703fc1124223889603f4111554f889651caaa4c17b0431551691a953da4f221b2a9cc65d1e49146628c87d69edb1b5c7b65533a84e1852a97c43f064e3a8aa13d427104d1dde3bb8120aa571b2c7b4551981e200329cdc4250c0a42f49cd82108e271c4c386864ca9eb170c926539ba8624cec83553938c164b7a8bbc41327254336866939b24851a9615583151de61a941724107855603340839176a9a31d1c22187409e771b5c79d54b99d4a3a62a4fc0b70f1951ce75a800d1edd51a62b186288c6710d4319821c9d4f0f342098ea6a8c3027c0f9503ba0764872a07c15d2a914e6e4058794a7171b54368864ca703132c3f64ebf8052015475f82628137026c0488020a3ab00ac265805523a94cee056804100194cae75a83f704254c366c68caf023230b279bd21f07ca3cda982c41306014bf620987311da23a5296bc56f0c12163a95ac5150da2152275bd0690e3100360068eb6a5670034a5c52a5801a527a94ac00d25694a4600692fca4db0034a395239801a51a28ffc00d25ad47960069460a39700349865175801a49b28a7c00d27014136006904ca25f0034a07511b801a4caa714c00d1c512c9e0068b26a05700348154fe9801a3fa2084c00d021141e60069078a1eb003494a50e1801a446a85dc00d23951d3e006874ea10700348974361801a0d82839c00d20e53f360068fcc9f7700347dd464d801a1932010c00d00414206265938aa0e319d402a802920e2098c84083c50105420632990830ec941c602a865300521e9c3d68f4b0ece090c1e58082a0cf0b74a88504b80aa420477d504782323ec27d3c56f22f53d2635c86b716813c6632d86be9e1b107457b47eda0961fb4a874efb80aa53d2774c0a700760852709c6210bd11fce33e80610fe5373e34894de9b8f00ec03281d5014d33c611285a90a9533ae21a8cb788224c141044be7878e3a9a4d7c40507f60dba4d1c00d019e3d224a7ccef183606ec6644929a94a253a352c00d0cce1a9241ec0091079244e2b2850e91c7162c6bc48a5882253ea449c80b10010036452800d13451d7e3ee8bce8c6f0f342b086368c8b0f3431bd4c529d9120e2b086188903419c4134367881a0f1c22b428988921d0a006c00d08860a24489833108463bea006c44317ce0d9c006954e86cf0a2448983310c8a18dc06995632a8a540c35f8366801b120445289af08862f9c006955b0baa53ac49480e309061d1438b88e289071d7c44995328903003424084830a9e1512600c82529c12f9ea2c8913914a003424084830a8a15ac4898f6693671c1449748ab887a22aa4a2c3cf1eb924be221874492530034600490d996e371c7094907887e0c8c78649019a6e36bc17b8cae91eb034c17248e3912623d246fd3a510d6203ca7648ab879e424a144c8a5135e0a242a78975104e3aac4a2872c91334adc4ba487ba176209a43ac3dd23511b4e43092910811192608083188a4b43dc9d245218baa1852242c4250d4d11fe21f8f18851300348ff4085897a135c624401f8ade05648bd401b888e3dba00ac5210a3e3222006c015135e003444c8015135e00342a790470b6a120424186d70a8e22840718555125d0056006854f208e120400f8015090611fc5f3801b1126241c46f855103ee24042a385df0bb2038c4559533035e24348e88cf10c1a15bc838879280372f9c006904703f6113c92089290e82021400d953d1ede453c2d085e505121564a974289aa3221d40ab8cea810b54ac483401b8c8a18dc35f400d801a0214144801a83bf38cc748871d1d19006e4a28daa801b02140068289208e006c30e8748810b0a2432286370d81006e774894517e10036144800d0c6e192437d86450d82369c35c889311c5003643d8be7084a110c144904709020034242801b010a17a42f081df01b608340ec81e50b661cdc23741dfa3ca10940fc84430c8a120400f800d0906192400d81df056a151c2048525069654448b941dfa08e120424290e122ea1cdc0ef408588862f9c43d80850d8607e4774842503f2007c32483330146558c751813d27364a94aae46c3866618fe1f09562810b006c322828903f2110c212808508121b5c15a4085896226cc14486450c6e1b0c43d8be70886411c31f8481003e0054324832727363e9c7b786d325661cdc7a389451cba36a46e780851c4126ce221801f0c924e6cab1487b83f2110c212801b0c8a0a2436b82b508122f9c823887b0ad617a4199852490f72f9c2b290f48a4b007c32486a71df20d2a144c9b30886149482386450c6e1afc91c82891f4e21ec99d931f865a558a43dd0470a4a2f9c91c86371366110c32286bf05123e9c7b7887b122617a2959cec30352))))) (q (q (q (ReplayFast.packedGroup 6 0x24e449d9491244605ec48a84350c1a4ca4ab048bb91764e54939843510fa3b0c4455313886a4e5245dc6410c7208d4119832905310976453825d17ae523ca5383c91176109c459931324e610cc43890d9116d529e8ca88a6a91f229c915c3cd232b10448ca845a84bb007400981af08a2529c91583b9291e0972915c411245610443f3878f179e497445681551235529e828886d0fce116c00e8013035e08d41dc9491120634d421383cd26254df69618f028b2b16543df5313a72a22ca74fc5671d3d240e11c823311d74e5c1b748a791d6229c1e6841308b61f7c755927712054516a6294e091e34df46db48eb91d6242447849958b764e12484c3c3254923ae8a28909033a4c4c46d8435132a23aca31c3c926dd265611a83d3132a0fdca2453ab88260f249c6d53f1e294c4e8a291c3121145168a28ec311b545168a283b9260710d49b752c5a46a3c7e78f94e0a28b523c0bd860d086a104c8a288eb079255aa8a2c6390c9608cc37d856f246a16ec1ba8867029e4512952c43126dd4a8635c893aa4b7002c00c80d711e2222c9a6893aa47755f46448c7faaf631fa18ac431086634d418a895286cf0d9c1f69400a3af0ce4a0051118c163dea22bd38d08ad42ce2e3870b0e4d2f5e0fd8bd688eb061c23a503b882240ea1dbc447046a08e40d483b69a6b10d4218891e9933182c29044f18b8e13c2251c5d109450c5611a823708960c52645c8f10e1624225ebc44f1de916562ca8bd6917f0ae43e9472988ae4444394425d84ba25844bb83c7117d2fce20e950497b3110c5ec4bdf8d721adc4a14bd98c72192c96284212a8d0c5607e831497af22ec0ae88a6934b08d4009801d047206bc9d581b292831814a7248fd9a46358c1aa87be91c3191c31c842b0d7e52ca466c6b911c11e8e04f94848ebf10c421989528c6714dc2d843679e2a3b441b3459582ae056447544f18c1a05fc319425d84ba0ef41dd88c484bb22ec1e089648223044431c864b0df5044600c800b09e2004c08981111916035c952825d1abe16543af8445283232b43cb83c928c6248a3cbc91b01d225423afc5950032002c00992a504ba08cc68f8d5f17e608dc11c8409041633441aa896512361c0621a93368b2b00640058013254a09741198d1f1abe2fcc11a82370472111c91d8409041633441aa8965079a22ea278c6390c960f4437e837b07aa08d411b84f1088a165438086d7062d1c06323863905220c2c6d086c11b5a1b646d345958466347c11b82351a6a191c31c831505220a3c6d08c2b0d82194c33a8da70d723afa278c11306c70cd46a5425d83f255e2088c36304ba030c4ab859506c6097406181130222329438083d509e2044c3cb4701994a327c278c0e9125504463238639046655dc2248013003204447b7863904660f541cf9297066a3c4cabe4363888a09742ca8235046e1b5c9f7831f062e038c1938f2d0186261c49583630c1a26921b1c36308b509762ca825d07a20f641ea8939116624f420684f11e5a24543af8ea5299e4fbc4a344f18b2a09741ea893d08920f4449c840d07b222cc1bd89370866114c3ee87e10f721e0427891c3128e171c6528f6f01c605ec1cf94bd03a21d1408d86cb1e723ff417e44f1926e044c48a941901d21e5a12ec5950226097449b84f1088e2454a0c80e9193d13c612e859517be044c77a8d3b066a119c6b1425d8466165468c82351a4e191c31c823906f60bc4222925b075e09743d38f4b048255d212ed01f04be09746a986750f46213c6ac84f11835165632386390d820ee411a82390b2a11241d745958e020ee411a8239119a48ec48a81b9016e08cc47e89470c1a165425880a5052e11241d6817b12820c9c49e84350792087449c8ea522e61f74ab088e0928324540898233126e50640748cab193242cc60445958e020ee411a8239119a48ec48a88fd128e18340898595128224dca0c92a0928308d45ec83b9047248ec48a86410c72192c222925b20f24c4c0bd840b086a1e56981821c8b2b004c32083b90e02233447e84af046a08e491d823706f6475c222859501c64dfa2cac3b904721c041bd8235119a48ec009864111fa12bc8eb925b02f6250448a89470c1a1c1410d87951d4a205c3ee8bd7203e17142ca4bd7888a18e400587a71e964c4c5eb8241200a125c6b65313877218e411a8237127a0c9c9fb9089062d2f5e1198bd7088a3bd42058300a3af24540898233126e50640748cab194632648eb901e91fb08e48bc48cd8e0222cc1dc86390c9608e411988cd079624e42109312919b22cc1e6893c8e030ee438088fd294e08dc11c823312d22334204557d9a8e55ee15f8d1692d32f5c15f8bf0919b02fc0618903119a10a42128969078e261aa53c6470c721b02962cbdb1de923f605b8113046a002c0098233087a111c2229419066a0a5c9fb92c50a06029a3cbc33519391c061dc82350e021e5ca4880bf046a08e491d88db022608cc0bd819d1212183447e836f03aa5214abd811504361e5440b94a7075e1c148a3557b978e3bd4a53c43d088a0cd247ec0bf084223dc21a94a704391e5e38080bf046623ac3cb80a511fa55ec0ea819d03ba24242e28d1d06aa332aabdc3b9291f08d411c948e8f2f1c041dc800b003a1e5c60ac17703d11e5e38080bf046608d41dc829d290a08e491d88db0c8e) (ReplayFast.packedGroup 6 0x15401389c32a1e48246c649c380ba368c66980330eca3d2c1158241056e402c6d4468b9faa36ca315d4a7004d138603e8d211a9a0afc1478c2c857f12c402e8da304ae015426284d71b02363415f80450a6e3234270879d0f4a18ac13044e1804e09048f642bf89c236a434582bf213a3232345c05d1b46334c019825704561e743d282610a6e18ae29c890080fb0a0c6a640279a9a18ac6b0811900ba368c6a6862b1ac21d346cc807d185a334c0138bf50ca6270c69b80550d1640b43b2876302f63d2c3d281eb0486098c1a6837b07c611a46db49c39a9a18ac3bdc2771ac11d3633a807e8c5701749ea8da2892b1d34a8e41198506348203fc2771a6d01f66cc8d4d00ba4eec6d1406d89ae14e46c6405d9a9a1dec669806d00fe12546c68caf0232009c0288291050e09ec6b08d211a6e52b41aa807d0eca01747a58d0104863d7c3158d810f6312fc8234495892a0a446468d61005a0a4c61694ad050e09ec69083550f6101fe03f877b852630b203fcd9900da32bc669807900a2009c0e48291050e09ec6b081f31a420d543d88d8d261a135403f877b0eca36047a584e50486270c32b9045026d1ec669b8caf00a2125464695290eca1d8c7a587a5047a090c12082b70c5636a413091ef12011dee028807f0ec63e4c741827b1a6d01b63bd806d1a6e1ec480e477b8ef6407669082871a991dee3bd8d371f5f09ec6a6477b8cbe1dec6c684f509211ec66a68293185a00a432f800500d601bc6808d811f5e1ec46cc477b9a9a412c6d18293185a0a446b094bd096212fc26a8d811b3221342a1901d0b3e160c6d78cd30ef63402a5ed04b1b4635341488d61052630b40148055295a020c3b1883520ca3602a56c1cd038e366480e8cd2a09735348258c8d015a049c80686df1b51412e0718bf5295a30b426b811b0dba412aa59d3bb1b3152b66a6828f1ac21c846cc94a79f4a36caa47d4491b5d52162a18caea08b41146d454498a6e3632a0cc5371b5d47b68f68da8a7ef0a146a653d58e4236629ddc28f0e4235829b5c7ed1d9a32349a0d33b19a54cd635e93baa6673e5478a439b801200140d9439587360e540a653298c4213fc2f3530b883a4aaa96bc6b724513a6620887dd0fbe3a943c38e99037e081a187c449061d2f9e2db92d688eb10e423a440d881a2f9a97fc15d1dcd404e261901292b313244ac4f7f8c163dfa4a2c43d1289428e0eb90a2a5e31964a795225857e489240ec22d10394bbe21b8384a5c7111497152b387da4f52357c1fb0d5d4a8683792f0809747cc025514388524aca203c40726653b7620a8edca25f112489750eb883a4bba7b8c65b21d53afe21c936a9b630f7c9a04b2788922c9a67ec7130e8132c61a386f892a73dbca8c8ca492a33dc430a491f877e450a47ac2370472110c20448e5885623d23d5c23717f208e42048233084a10845ec88e512a2118c47e467b885e1134224895512a60e261e1936e8703061c6814309861236c41c0846117b10e0618482351a660fdc009801d089e112439c8daf0cf61eac1c083891aba33f40d681d7042223c630287488f5710bc3d5467b86121ce46d78449089e113411a8d33085e19ec6ae83810f574cdc4bb467b8e920ee411a8d330026007412e8955124625dc47b83870712107c67e82f3035a21841ef8f150b7d0c2639d86470c7208d43d58da51a9e112439e83090d8236ac14888f125410c2611a8d3906121cf46db867b0892113c3d58da50466348c15b891f1b56195c1498291185e23c475f491f85ba323c48f8c2f065e08d4a0c8291196223c408a888a8f57353c1198d23046a34e41848443089e112439e8db7123e30bc01492ff0f56044c19a9419056e32c411581190f3a363c83285371b05247e11a930b28320a3c65888f11116254c074891ea61708d43238639065e0a3c36088f1254236aa3d5c2331a4619ec009801d00aa00a497f80811f621d8c6c187a50f561c6c6818d9b0b3e06da97fc4c509ae360c29b8d8ea3ab19648ea524d8bbe18a2911c6410c724fdca4280a30d3d46565fc8ef4822f104421a860b1eea116408b92fe9a6b1134204497188224cd24b6c40f268906262ec818892c31764a7249478b36180a394c6990e511e5e4bb843712a916fe1db89648b2b523c48184211279115e2df924c876f0974453841108ae25c491a886b10da203c3f394e1133253ec4b6860b12c20edc48d4457a7f2229a12ec25d08ae165431c800b003a192c11981712615165612e8595114d115e12e88a70b2a09744538639001600743258239046605c437d83770772109c9be913311650976453825d0f2e115c1dc83d326de10bc8df8d3488af0ee4208845727f210bc21a91bf12351e5e3cb825d0bb6251c005801d232a0a4c0bb81f2a32b176c31c864b0dfa3c1a4a3c6390c8208d4119829892570f241e189608f2f08d412e944907ee52b48df8d35266d097612e8797114d22ee4ab892b01d222523cbd19507720f0c1e488bb0f2e0adc4a34ea988664e524a3c4510c8218e411a823305320cd404f94970d3e177c9cb8e968f2f22ec3208639046a08cc14c8797126e251c49c893b08663d6ca488ec30fba05ec48a8ea524f91e5e208832f291e25b44b088891d861e5c754891a917722ec9949222a91f109c48153298c8218e411a823306420a62911c235128e)) (q (ReplayFast.packedGroup 6 0x18e432386c1046636ac35c88cd11fa24e208cc8f50c8e18e408c8bf1065a1b0208cc1fb02321ae4196891484c73cb448a4119864e085c221807f0c8e190431c864b1f8a04640748bd11de908ae2ef94e4823304644ad85610c1653f4196893682331d1c3d5407f80fe0464446845f08c611a48ca411980fe0ee408c8431086610d4445888710fa329480a830b073e3d4a08cc41308aa1f7c2098eab24ee225203fc119111a08ac131827700fe1adc44a4277886a2f5c43e4263920621dc0fc9337085e3bd2115c23700320fdc009800b023208ac13191e51112220c35c83350c72191c360888d0472356c03f83bb078e10d44458871060a21f2131c8830d7218e432386c1111a0974116c7491b5508ae08c888d064210ac443938f114d062e32086390c9608e422690788233046423386470c720cb436088830d722fc447a4119823210849b141198c8e18e419686c111061ae431c864b0dfa3a3a077c237046610ac176407f9dae2222036c4130baa1bfa02ec1c50382308a029c267286d00de2ec86228063050402c8002804f01746d180271ae600c42688c2d045a00dc6b08031004e35cc02e8da30992363425b8d8100a613346cc84d1185a01b40ee81e31a02334c7c2879d0f4a423c69b82791a9901b601b8d61006212c40138d7300ba368c2648d8d096e360402984d1185a01a42668d991a9a09e40998d372046029c66980091f0a1e743d2908f1a02167c29c886e806f01746d180271ae600c42688c2d051e3532018c0271ae601746d18277185a35340368d8d00621d9479195151f3e36a464682dd0d8900c602e802704ee00c403685091b1a30b46d18037057e062a01bc05d0062009c13b806d0a12143c61680371ac235cc6d195171a02167c0158d8d2a4e32bc041950f0372071c64689a5268100de13b8c2d00ba01b46a6807f1b1a368c36e86df1b5e36a40778765006e0462077c05d0062009c13b806d0a1235cc616802b0102150c986406d9a9a09dc6168031004e35cc02e8da301de1d8c3d28f932a3e360427485370a7236646d78caf213601b469b40ef84ee30b4018805d1b46009c6b9822b09d214e425384a91b3232bc028857701de334c0dc81c310ca3402115cd4d004e35cc13b8c2d005601746d18d8100ae03bc81787f11e463d2c90982630d7608ac690828304de358469b83c51ff90afe028948484ef353402e8da304ee36a415f86df1b1909de16b82771b5d0afe018805d057e368a16bc05d1b4600c436e8d8d057f1404a59405380ba368c3389418806f009c6b982bf1b6500c602e8da3004e35cc01b8c2d0056014c79180311b1a1b747c48daf1b5209de4168db2806301746d180311b02014c7a585371b5e1b64131cd4d04ee36a2018cd4d00ba368c0138d73006e30b40298f23072636646d98db7201236a4a8a8d8d0c4200c4131856a84ef1b140138d73056e0b5c8028d2084c704c464640539a9a1e9c3b28037185a009c6b9805d1b46014c6cc87211b6635846db874d08d201fc07785770372334c1b4827707c634dc1bd826280ff015403f40538eca009c6b98037185a00ac6db82f50372020c02a805300ae34dc6808dcf1b010bd63b2805d1b461a541838d8106a636bc36e82f486a7009c6b98037185a00ac02e8da30a8632bca939448860f1fc40138d73006e12846164037806e353217ace131b190afe7a59005056e402a01bc03704f234da15dc345230900de01b822da7ee348201bc05d1b4608b46c080371b521b7c36c948e806f01746d18d4d045a360401b8db30cc61e9c14793bb1ac236647e58d0120ee537a01bc0271ae600dc02e8da31e9608ac15b82bb0d8a36a215dc05d1b46009c6b980371e9608ac79186bb242508b66a680271ae600dc02e8da30ca20a3c6b0822d0fe21fd47a587af04860efc80f422d80ba368c030902e80bb01741168d6105223532116d01d1f5e34dc02a80271ae600ac32c82bf1d9a334c18387650ec63c8c7a58f93200a090c15b834f06a612546c6822d0a723a0c6c0422d9b66197415b80271ae642547c987a51f5e34dc32c822d08ee2fd465784e11e2636a415d86b30a6e360433e90b51f8620cc17a856f0fb21bb2270cd371b5e24048484495804e35cc7d78d371a9a015401587ed210232346d48041204a419c6d78fb9195d0c1e7d78d3700aa009c6b982bf1d9a334c1dc802b00f2478432a80830102366468081b902863d7c6c083071b1a4c349b5800b134a486c2c187f11f850c1e7d78d37004e35cc32c84ff2116090c1a68f091b650afe0138d73096212e46c08683212e36ca03ec4b92a39017661682931a99009e02e802680db1c843bd405d90ae36ca013cdb3057e01b46c0807d1ac2009c02e8da319a63e946168f4d098a54749068d20857f01b46c0807d1ac2009c02e8da319a612c427d8c2d00ae1252036c02709c601b47a68d2080db009c03694a71859062e36e8dae80db062c03e8d6100ba368c0368d37057e41c2036c07d1ac2334c03c805d1b463e143d08767004e138c5fb90a100ea340432a91d900da044c98685312a0e15aa0c5c07d1ac2009c6a6805d1b46334c33986750ce2360469b8daf09c609bc850807504f20c1c6908d010b0630b47948f8500a606ec0a0837b031501f66a6805d1b461d346a6807f1b661a2c0228c8d00fa3484270862b185a) (q (ReplayFast.packedGroup 6 0x1fd623e847b0fdb1f5c9d347e38fc617d4a7285f90bee158c21a87b3134e1f9635b91768fc707dc23e847b0c1a1f5c43092348f6732a439b8ff88f5f15c430047ab8e2e16c23d3c4a71af11e8e35b92028f2f1d1c47c4789a1c61e223bdc6b711611d7e23b847d0e9b3eac91a46ed8c1a1bb237ec7470c4917d60fb85b50bb2177c37e88d30c1a17d237ec6fd10121c4e2da86ff88ee11f42bc46fd90a617642da847708fa1bf430685791016219c91a898d29a21d1c2218705100a41441dc915912151bf62da86ed83ee17d623b847d08f6438c2fa46c788fa11e40bf858e8d8310847df46b394822b2c56e836787920d9a357cf1515391a9623d847d0fa91a2e2e58f1522f621ac2f5880f0a410bd61e183c5077e29da00ac2f5002919ee0b0849482e30104a0181708ceb0c84860467186c23dba32ac34d0c9b1b246af464baada2e6a323c42b042519061ff8ef68017002c67e46398016254a315c00b2675026e005809a8c03002c9c545bf80161c4a2cac00b2a9d148e005947289c7002c35244e180164e6a24ac00b13450036005800c88c7002c8a1445f801649b2216c00b24710ede00591ca86d3002c7d14361801645d21a9c00b229d0c56005904c8617002c89743098016446a183c00b1c510c1600586ae85db002c59342db801640aa16bc00b1fd104260058108857f002c87a4299801642ea141c00b2105097600590e08473002c1b04235801641ca119c00b0c990086005802082231b6c36f8e0a815308341fb8f6e803b06fc0e58d0480271d24707400b8016004c323863911c21b045ef8d468033181487d400b80262f6405480190016104499840198032231489988f68033006412e88f7083e007405b922e803b004c119801d07be16543d18c7f244e223200ec0130c72192caa340198032007447b89911246182c08883b907b20f7c4bb896502df0ce49e541119322004c11a8233052e1e8c052888d130615742e991bb0c3224f458f8826803b004c3208639046a08cc14c83df076d006600580130c8218e411a864b04660a641dc83d9003254ec38c801d004d035e20885c1261d00766458411224d0066320864b12ee54ec4c587190e16009a005c239002600740058431062a496a005c01317b204440058019127a23dc4bb84391246436414180d7269904463af8796803b05bc0098bd90222223447b800b003a488c1ec83d1118a50744b2416f80260444005801d086a0afc46d887d24460f641e888ad02de4fac48d42bf886604445eb8ec3050622dc1e6801317b24d9c21642838026191c31c800b0466006486c888301ae1b0491d4239802610bc32086390c9608e45ed92952a8d09de21a8237879a4dba099c5d51ee504be2018742802b0054641407f81fe4caa009c01300fe191c31c86bf1b560cbc5ef412b8b9246da054c8a711ed004e03f833300fe0cbc03f812f02562f7c009893d130e0afc20e9277016e21a43ad874900fe18141bc90bd0eda10a413b8ef11305004e3a480a9025e01fc45082db082618141bc813307ee10a40098455046e1f7a009c6410c7208d4009801d047208cc1dc892b053a0ebc1d6869f0b42177c0d7423780fe18141bc8bdf0c8218e4005801d046e02dc3b682770d3e525c0f2883884ef002c00e85df02e908de75587b3082608da099c0a9025e01fc30283790ace228416d841317be07e485e8ef5016e049c39d854b0266525c1dc84550fbe1ecc7558237a4ee250c8d389568267190431c84ef0d3d04be03f832f00fe3e84097825d02560a0a097c07f05ae0ca415f412b820209da054c6470c721afc03f812f025604cc11b823301520ff430091fd05da2f345e58969128502a603f832f060a01fc097812b17be02a41fb9241060e322416b827705b64cda183c07f025e002c00e842911e2083c04f8174815301fc097812b022608d477a8c89061234c40548caa860b0ccc03f42f5990a005429142db886610d448c42d7927a23dc0628986857f255449e8987054a10747f942838c8e190431c864b13221f944d5895b28f6243a13bc235046e11349bf426388b63b4476e425f8c164d12120c56129f9062e87b8f14823316dc7b940ef884e41a203fc0ef0482046403f825d0e9101fe08c807f04be03be131811900fe191c32086390c9607e421586bf01de261c35b8ef517ae11344918fc512aa03a465540ef84c618e432386bf01de02dc21581f900fe062c2098bd71dea10bc18484590fbe1f8c755877524ee255c45d935b1da5062e131842b03f2062a120c263023201fc13b824104ba097e47b9231130d0906a2a85611b1e090419089551266248ca0f80e0848308cc6918bf9046a34e432086390c9608e445392f30cf63bd4166929505b6323c2df8dab048223f499b879d077210c43d2845b04be1f8c33a8677220509de08c82630c8e18e40fc842b0d7e09dc979867b1de909de957898684c7098c08c833504ee0a0c00582370026006422691e512720f2477683ed086210d4a00893b122a3b0c45942838c720464131864b046e006419a844d0026002c8f286fd0d72191c363427784c6046419a86390c8e1b0449e86b90c72002c11b80130c96006422691e50dfa369a131c119066a01fc131825d04ed098e1318277927a49cc47b4263914e49cc4a585611eea098a08cc11908461094210846708c6) (ReplayFast.packedGroup 6 0x205e23d847d20fd1fee447897289bb137403f88d70c121fec18987d5115d1fee03f88d70c1211f423c858f10ee205c0fb8829115e1844450856110e51fde07b91bc8fab11f423d81f720fd0fc623e847b0c2a0fc441283eb0fad1e2678f8f1487e311f423d895107e241fa389c6112aae14a2363c07f0aaa24d226ec6c700fe1c4c26e89348e27160c03f847d08f6223c2f1871317d6182483f471380fe25cc03f80871142228a26ec60909ba18522dcc07f0ebe264a26ec8b5104d0c4e0bd901480ff22cc26e83130fee01fc48585b90e2501fe45984dd0626222c03f85b9a232179203fc07f0fee0c4c47f89050d6e16e2389c7f70e2613749f0890a8aa71794314407f91661d1c26e831300fe266c2a786290b6a22cca6891650e0a181447f899703ea1a94306892728b21f5203fc54f0c4e1fec03f86050aa6153c31485b511661544a6887050abe1a9444b860d0f111fee26e8551134d154e0fa89050aa62252352c47d08f21a9226ec4dd0fef222c2da88648f13516449647138e8e22ca26ec713120a22cc86a871309ba225a389c8b3111616d43898605217e417c05b814f08ee11f423d857b101a200c3bdc6b70a591c4e38983130aa223fa389c88b0b6a0c4c389877b114e23fa3bdc8b3111616d423b847d08f6181485f905f016e053c29488930af51c4e44585b5062611dc23c8713101a1fec3bd89968e271c4c44544dd9116176c2da88b70f1213743fb88ce89bb222c2da84dd101a1bfa26ec789116e22cc44585db0b6a11dc23d87fb1006137429480b7018242fc4544789916e22cc44585db0b6a0c4c23b847b132e23243c486ff11fe203444d90be916f044c189855f0faa265a3fbc4dd0fee22d640486fe916722cc03f8313130a15444c448b3911616d403f8313130a229e23b847d08f215e440687fb0ef5222e453807f0626261434c85cd1115229e453874727c1229e23b8313114e1d1c6cd8d751a56124c6d2803f09b230ba453c8b3114e0c4c2fa88fe9167153c456c7470c51229e18989970d32222c18985cd132d222e23b84791115226e40180b70a5122560fa81f710f321e447c945911b921de23e847910ed01fe03f85cd0ebd19fe33f869e912332942a1948880ff0c4c03f899682f3061c93f81790b1d1656215878d019a084406a8594911f11dc23e8fab1e291a9635290ac89bb11dc23c807b09b922362498491000a5322445cd691b2220d46bc45b988ee11f423d85b90a4e224c2bc407f80fe1ff621a87e48fab15442ac88908b27181421585238f1a033410880d5089e148a03fc7d50b260c4c23b847b0d6e104c93b87fd10d2200c293852d0aa202dc47f88910c0a01fa3eac31308ee11ec49385510fa9212e3ed884a8ef71a6426d45f588ee11ec3bd45939112222c224820106261adc2c987fd0bea4904448488b862625e435b85f4911310c43f2459386261c042c945f588ee11ec2a888b08b2711dc23d8927125a23742a8877a8627164c2b483130bea222c3af85bb0ba224c44418888911722842c9c5630b251f5620987d4910f3bf41e492c290e31814215878d0c5608423fec4130ff91e5e148828f0a1d164e2c987968ffb11dc23d85590fab1adc88f92768f2f0c4c3cb87d50ffa414c22791bf115217443af47fd8626104c2fa8889079a116c3ef8eab24ee21c23eac3130ffa1e5c2fa888303f6113c8df923527f244cc4369273117a22d43f38f5b114a1f52441d23527f244cc436891d115e1f9c452892110ff0cfc1e991788f2f0c4c2fa888711060c4c43f92350ebe44cc43687970fce3b0c452897c90ff21fc189488991ba006445748838626414c441488790fe24c2441c90b10ff16ec3af487d8bee16b2438c5f512591ff62fa887f0b260c4c3af85d10b7621cc44d8623032e17dc9bb4593862616d43af43138b2621c4189887d0ffa21942dd85d11136498c439487d90e251642c948778d4a20542c748718ffa17d42c9831310fe11dc23e905110ca219c2da85d1101622bc2bf80a1029e05740f983dd12391ff62fa8593062611dc23d87fd10fe2374302910d1e36245c05b8839925a20467bc86bd10d2200c29647fd8b260c4c2708441248221e22c9c31308ee11f444785690b2623e4829910d0b6a24fc20e8fab0e61164e189888f0bea249423b847d2266231c2ef80a120a2219c405857f029e15e40f585bb0ff90c4e2b183130b2623e441c89888f1311dc23e87888b2717d42b18313124a181482980370b6a177c6529015131a231c00f8967085249ac31590bc862717d423b847d08f21d1ca6887050626459431486050b6a176446e890b286205ec2c98813100e15e2189d4d10e0a1d1c2fa86290b6a1764189817b202a24b437f950910210c4e37f847d08f2201c40888130f1e164c18989a68f131e2492f486588ee11f47d59050907311dc23d85590ef520ce30286268ffb065c4c647d591723b6c46046c78c1a07dc23e847b0b7a1f5436347f5a6a6197c28646c7902a1b1a3f1c6ad1e2d17d63f185f48f2f16ec46945f58ffa15a441985f50c5207dc31186050fea107c3cb48338bea15a4314860d0c4617dc2fc88328ffb17d42b194e50c5217dc2fc86050ffa1834419c5630e8e1ecc4c647fd83ee11dc23e847b0fae1ff443088330f4621e42ac911c90672414416c41f0fe91f8e2fa87e328d1)))) (q (q (ReplayFast.packedGroup 6 0x28944088179138e113c302882d202a32949b9810310e2118c13189fa90cb3bbc35d80c524ca0fbc98b93be907310cc3f248118bea289441c8a070866204241cc5f524a11ede2138247067e23aa2fac27713da1edc27089db0bea20543dbc27713da11043db85ed146220e44ed8ca526e6041451686b70aaa2194413897490cb1ffc755852b1e2a02dc50983b72a0520e651887b7083e17b451686b724ee155443588b1101e22023ead2770aaa4eba3dbc27713da1edc51887d513b613843028a25089e05e480a8ca526e6271c43889fb105a040c231826394260f1c131482d84ee27b42709015194a21c44fd86b9066a4eb23eac7d5144a200613b89ed02f2200240bc3cd0dfd1f562fa87b7102a28c2363d565104d05060a0873084ef1b1c3ea860b04ed1f5636387b704ef28c43ea8277144a205619684708fab1f545128435102345dc35b8a2c8fab276c3ea8801a266271a3eac747220e1b1a3dbc999145a1e9e413876b8d6e55923afc05901d61bb63c38eab00591b1e4fd86c713f61ae43768a310c1627ec20e950514591bb63a393a28d8f4c4c51245f593f626a4516457f8e8e3caa0a0c86b101e2662016c07f083e49741049277028200b43b54277a756284c8c88277138d11e60bd88aa88ef52dc64c41799d86242450e40a9892a513a03fc07f0b9201fc054860908ee1d7c4c6817908f102a6054807f03ea205a26dc4db252d137620892ce89b7150c112447980fe172405486c708ee249423c8883126111f6224847b8e2e16e223cc0a900fe07d443244778dda02a403f81f508fa11ec2bf907f0c1211dc93185f5134d11de03f80a908fa11ec0fa857f20fe182437686c708f224c423b89270bba1e9a23bc07f08ee11e434c855b09ba136a376c57f0dda02a43639133115d1bb603f94590dda02a489988728beb01fc05485550be91dee38b88aa8d8f01fc30580a903ea20b22bfc5c900fd15e633484908a5b10440c3860d2ad50fc6224870f0e8901fe03f83f11146021c4b993f901510fc6450807f07e2264c49a84350a5a18344d886c726dd14b6054847b08fa07d43eb886100fe14b21f8c0a9083e01fc23b83f111ae4874889938887e302a420f807f08ee11f43df93f90e62053c4b9886707ba021c40588a30af216d42e69537134102a603f857f07e215fc03f80a90b7626c42e888d72a7624d4363930287e3264c2bf807f015217344d085d111ae24442da83f112e605a41ee8e9687e30fc405b807f0afe11dc23d8f1510d2200c3bd89ac87e301fc2bf80a90ba2235c48891732a0625cc0a783f08e271d24a2a46ff8d724c2a31cc44f0c7115fe2e480a887e311dc23e8f151f5215fa1f5c3bb254902a61f580a907e1163e38b858f26c91b1e03f83b907860f241e6897f12e64e1c46b458f8a7a16ca1f8c3f10dfe202c433872d0d6e269a1f8c58f07e21c4c36388a108ee11ec80a8ca50f6e02dc056829901aa225c40888848f6f329480a81a105ae1edca81820d08521f523fdc3cb0ca91f563af888f12cd1ede23b8479009205b43648e4d0b3e38f2363c47708f624b436386b71002149a389c6ed0b1d05e60bc807f0e9105e623c81788ddb1bfc4048483904e120a0bcc17920291a96227871726d916e63a487408b1f01fc37f880b10ce14b639686b7135914a62b981a102ca417226ec6190ff220a21f5c07f12220fac46e83f18c161f521f5c07f12220fac2aa890487d70fac47c80a9121601fc4888619104a20c43dc87e7194a038c08788e708b654043659365078623ca1f5c21720d6405422880a9121601fc488847910f2158479c892f0b4216a46bc4179a47a16842d48e66815301fc23e847901522444304817911ba40540bd858f07e220541f5910e82f302a40bc88f9088607dc03f89110c12137423e847b07e205ec0c388f307ae1a943eb870510c2424c78a88ec87e302a403f89110c1221da0bcc0a900fe2444304852d02f223cc224843508fa11e4a3c861507e205ec41283b91026473438285288a5b02a446e80a900fe2444227860908fa11e41f886150772209440991cd0b1e1c140bd838311e614a684983c911d902a626e80a90dda14b42dc86090e26225c2aa847708f618448cf88270a522212389c60908ee11ec38989890aae18448cf8827127e14a63ff842b231614a2389c6090c2a4a7441345b98b7214b6376807f08ee11eca8180b70a5a228c4d688010ab214a2296c6ed0a5a225c2bdc5550a3514b629685610c1211f423d87130af624b2389d50308ee11e4a1884411d6a4dcc0bd818d015a21dc010804517fe14e45fe452d8c1214b4a8146ed82d201fc3fd816708ee11f423c847b0c1241fc5f58be121562f922bdc1f720f914b62ab847708f602dc38940f7831e066424a40a989ba1bb4054814f08ee11f42bd8807102605a403f87fb02d205840b3814f08f22f9c0bd889301e20892054c07f015226b449a87b7019e032429680f713251ede03f847708fa0834215894d0af23ea47bc452d80fe11dc23d80b7019e03240698315129a088c35e895d0a5a1edc8d340a98c1211f423c883922e622d440a858f02f602a4447891c907302dc06780c901a620e418a955a907311dc23d8839122d2006400880b0dfd03de18a943081e303dc0788020912711f48bd891c91171104183417988fa11e40bc48658c12) (ReplayFast.packedGroup 6 0x1bd434745ef831a3dba2cad3931d4a2094305952c85ab18d482a415382a60b542f7883902063da48c086cb083e43e49fc8b9c854f108c19693f282a717bc16a857f0bde20e416a81530205057e34c927a82a73da4a6885f523021b2c5618ae9159a054c4608aa682a7106438286cb20d650c476180e302f62b5c21b833920221bac1df838f0f9a1f3c3e18eab0f7a0d641ab873505fa0bfc0af81530cae1ac415342d58bde20e416a81031e5a1d9c2ca8701118d165645891910b2a1b2c20987a121f210d459648b1954e1ff45744595a3221e841f784350b2a2cb4417940915f11e863f288e68ecf1d9c3d08ade8ecf2eec8c88b95083218143b342d5907222c416a48e187863e5a458c8b111790b5616a8adf02061e869188bba8ecf49ec34c822b176d0b5641c85ef23220b5419a941285ab17bc41c9191009f18140dc82b711a6097432386c9009e36d46a5942f05aa023c6d38d1f1856195c0148f910f421d9c04184b1092635c426784cb1b2e18846c545ef91c211442f748e1a4a22382473d463173923862f788bd0bde20e4458cec3266e10cc45848d9889e0c1c469c42b28a123167818ff110410a9e153881c90030f8498f45ef8bde231408188d31002021c191941291af157c9b048d38206236446b856102063cb4469860b15f249cc55348d38c2e52dc46948dd8c161daa46bc42511ad236e191946691b3108c46bcf111071234e1208ab4918b49442f74877a84e185a169c41f108d0b2e16582d3081117be41c81030bde231443b88cd88863cd243bc8cd10ee2e245e2918716c123365838b2d230e2be2462c103119a23146a0832d0d8a22cc6c448c590723294761844102060c1c29d8f67252e117495c86bf11a60f8479988b3118a48c49398b5c91a73b0c95c844108ba40540c68ca503f610943c881671e4a22cc95195031a8e1024a898469235250e2467c16903d923362b092d891671adc35c8b5c8f23059c06a95028bdf2efc5bd8bbb0f22461c9188b2516aa2b7c22781fb08563b0c75a8f6f174e038c13b843711762e5436584191e2a0ce494b950510da50f42f792e50fb120e6466825f1166040c54988390ffa295241cd28514c620e4538807f2462290a466d5451165204658f87de8b2b10d4408407f8c0a1652018c07f0061207603f881c800701fc001462f80fe18ba3a9c07f0ea522f699b843508662c1a45cc42b062922ce12f88b3151615fc459825f151629c40818a930bea290c35b85591172295483580e32a5622ea45cc0c10ee122ce45988bd1171232635b9374802b005464248bda26622f2463d231165922f612f8103117a2ba2462cae902062ad436280dd2a4922f645e8aa71ed21d1c79586cb1586230607488ba917b41ac0718f690e8e1b2c45d8f2b158522ee35b85591ed61b941f483e51d7122e6459913315bd22ce45985f504bd22de196817891672eec35b81030ab2097c45988b59b1240246c548b38ac62edc5dd85cf0912228c454d09d1ec61db2451cd750fff18846b4477181d2047c3b787711d4a1ffc87292de84db1b246c5425f914609b412f810311522a2c4598a7125b6298c9428a92916710cc8bb86b7152522c62188b729153040c2b08645115122be21b94149153097c081826d0ac22eec35b94a529c61b2c92745d78a2e175a453c4330d0109b613688a3952e040c2f185d1010e226e3648d9684db09b4796825e84db097c220810304da29c42e485e31526461c531832d1d461b2470348978ac22602136c4410206329480a937301c617242f185611b3618646c2882b0eea14ec29c856b252e35e4258826d1a5e220c090846920c606d244ac7230db21cb2447c3db11f5221695d8eb6905b1ee417e476b883a05021e3c4192a09097e081876b04be2efc54b808717420f1c209938d1661097e3b5925104bd20462188b1c84bf2044081825f105a220620988478c160502416c87116f520460818b2514aa2cb42ab86448f2324cc5bd425f951629c4209825e822f045c675476b82061dac54b808717421e4421f83cb10024f1421182ab15da07e42048337280120060438b610d720c9c9e7479182062cc454b8087174210645c480e908761e445b093c515da2f1493b88611d4a0864196817917651e465c48103230e2f123b5c1030ed62204305882d06463d843c88a930ac21adc79b80e31ed91e4642381f90f222004408482d8c16040c4168103064e211c0fc860b087e558c3c8824110022d32423c60b110a108c19185610c2e209c75588471e2a2b345218ea10f222b5a442c60b0482224c55a48838b92220a440c1030ed62954440832311091dae081888f0c1622542b08617104e1dac5c248959266040a449c56129cd223e52a8881065a221652a85d51107178c6a148818ac2237c57c48018c16158430b88271d5620947528241084a0f3c40082ab25c6038c10f83e50e6121e613293b101c64c1a43bc60b1266090459c479182fa15843c848738baa53aa438c0e911b120b61208a62902332641ed882721da2e32400cb430ce354c464c45f5a1ba18140fc8f6929a24594299916f0c05111e7818ed124b10c5630290bd042201042238671015a3ad213bd2f522e602b418a4263a5ea3b3c8b981690bee033418a8f6f07fe05341a94179887a0f54ab141038bea2894081880113b5040e13b89ed0bea)) (q (ReplayFast.packedGroup 6 0xa6614c8f6e92fb103c7cb497985063baa2f9c3bd067205642f949778aca17a24bac42b0c2125ce214816d041925a602f8967866a3e846a748b19d6a1004458932a8cf319e430149658d0616aa4aece311cf5256e1ee941292af10f4aa64955865a108c89d485f90be42d24a9cc6b1a1e06ec66f494d8ece51121bbc66306ed129633e84a489c7108c7ec82e684d70c8c7d6826b09c5252e0358f4486bb0d7417249498d9217246cb49438e2e251249fc19d0b1d24f60e08d0c927710140a68fcc9263129c49845b38bee16ca49cc66d299924de3648f06926b1c74013492b884624d202fc05f065a108c4958935888611aa319c2472345163e9b287170c65151e2a38f9b0b1d24c62a58f9b124d24b6283850d008a1a7424c42bb83460aea3bbc24b0eed24ae02f83db065a504a37cc6c90df1249e39b85b2835b3fec06c81ac924b092c14d42d79ede068416b4923865a35022d7c4090cf250e42d741ada80606b2490c663121d247625591de923700fc7ea41b5836a303460d81cb184524663189076922f17fc33c490fa18a0ba2485c24725c23baa47fcf291fbe16c247bccd91baa06f468346f7a886522c0ba466785d6199c17246798dee102205ac0210d1e02d2329c4d9099a312a24ed4b70c2908fe33c8da480bf3e84339849d0962129c6c185c900be366a048c72307061caa025cba509122e8a012c90b0b6a024401286730c1e08fc2ee856b29de012c30c8d6710fe20c447a87e727fe276424489d6847f19cc485860f1f42127425890071b06017e02f87f11e960d3415b82471a4608fc80286531aea13e46d248f5886210cc50047f59ff63e023bbc2af0465012e24886690095009601285eb8c1e494208bc5eb1331009601281170eee1044339929f2aaa1164218922b15fe21fc52447779e5a1dda3d5c6830b611dde012841123861eac41388310f0e1f9c99f94fb2aaa2dc2012c091004a1eac41887e7104a3a94339860f24a2116c1e683c30eee21fc51b939314651dde54f9393157500963d588310fce0244796845b077215843fa84a7096219cc65285c90d4a038c08291b90eee009447a83c3157523d607188310fce20943dc843308b20fa417c82ff25320d3415b90150b420a646bc825120ca34743ce823c8feb02442e494bf0c1e1eac41887e70ce615ac3fa908d194a038c22f82d704a2116c8dc8777077202dc03c94a900991fd62f48d848f7b4c4441847ab8ac225d239ec717076519e625b8d828c9f1064563459d877e1c9a29ecf4d05d114062e58a50893b183c24e44f38c16185226dc43327b5127e29e8596893b53bc9c1442f8b3a136a129c1fd1291091601f804903d508560ce87aa80bf160c24e849f0cf2017c47f4115994e045464340918122112438b860f0b7107be28685070cbe126204dc2ab1a69024612285010bba026c0b4842f26ee17dc10a809107be07ba04dc4f30a0207e421582452a76177421793770ae6129c2d894390f7a153c2b885fd0962183c15b874904a6182c30b88271d5623d4a0880e327821cf430084090c9e0ab404d824b0b92399c6398fb51b791ef69bb8571094e16c497592d30e7a18042048fb70fe910be2e4842e8a03183c12294ef0b921d24280442f848a54ec279860f02f6494421789e712122792217d479086a10ec501425391ee279a122c90f0c1e245c48585e90962401c27985c90856160c3a487a11a061ef46c1805f093e1fc47a589190e1a09142df86010a2a3a4c3a1854d0a9e10bc071921e848b0d3415b864f04a6348c12292f1005235d427d8c2e92330d34307874903f20adc2dc873f0b6610bc36886d50bee17f42b891b70466038c12991ad1a4642bc9788d74922f243c80a4915a55a2702488c3cd2381243e48585a109e617240bd842b1222183c48785b89223242c2d0860f2645243e21794790f41242e30785c90e92366a482c42b04211ef67be87bd05eb0bd447d48fd853a19b428544f38b9213ca17ac2f511f9240e0d581a3004124061e28b1691ff009c2d08d028f7b3df4a2644f389e619ce364860f0ca31d246da44f389e6183c3a485610a03366c3de8d8e89e70d3430782b70e9215846cd8d8f0bd2401c28084ff09e6091c6c18c2f1b4a35d46918673094200a432892bc91fb0f341e48a7486bf10ac1af48fb85ea29fc1e58b8a91f317544e248f793ca0fac4f148f59e2a283210ac42b02d2423410a48f3a46a279a478c2ab06420b923bbc7770c3123b68d989592ab238d2463c0cd118d23ae84c85ac91cf3d6401d850a8d17056434548c781aa0a62458c5f901691f3e15583210f9d1be62b886f8907342642d947cf88563e723e6c3df0642091c04791a48f8721b43f393048ecf066c3b34215842a1a3e066868e8c8f10ac2fb85730c8e084406a817489db01a427647bd8bba15aa3d6c6cb13651e864f586118b9218423b3c191004118462aa86b70e5a219c434886b1016200c40786110bda17ac295915f22a51d4e17282e90cb6430a39ac5eb22f5175e50d8a110a530ef48eb43098a524bd418482d7034e0a647e685d6823b4e4c074811c8deb17242e88a968de74b2496a46eb8ea61eb2358c5c92aa11a3e06a80208c5f1a5431745758de6052c2ba435f83f60f44123833f20d226bc1af898f055a05940104369a57218ec1b4463586720efc9e543a38746) (q (ReplayFast.packedGroup 6 0x1aec37482c32192048a44cc2eb05d21014156824906c20ec243dcf551edd21de1998178811b03ec04647db88765572012c1450bd60092240c431086a2c6a13ed4eb1749072e208860b086a072c30a8951090251e20d3c40f08222aca0a2c02d028a0094307827d00be271453082410c16069c529427d828a09f4016802511be266a13ec02d028a1f6c530802521b2294c30594fc828b0094796814500be00b413e8af70bae27aa13ec14510ee1584305814500be00b4a7688251d4a226413e4877805a009447c94eb27de286a13ec24110f50516016802512be051413e8af70dae227443b427d804a00b44af8145087e0cacab181011262153c09e827d063924c630594ed1262209475294fd10f5257e0128101005a257c36b8f6d113a2bdc43bc9c710ed257e01281010baa00b43058615104e3aaca75802527de2b547b68f031695250e95b8c989263175430c88271d560cac75093a51e2a2d0243dcaf71ef62d2a3c2caa521e22c42280c87b0c3103b60768ab2891f25fc4df41a7a4ae40a436b810f134a4f040d081a70b5216842b585150a2e00842df848f013a1a7428542b3849a0a82016c0251e5a0acc3c2802d149e140402f89b7250a291a394c4132a0914061598785005a293c0129135148e103c28093ef20521b5c44e8a4d0e0a294421883c30e5100b63c282b3005a26dc9188930805b1e1415980250fb6291c35d8555274a00b4062893194661094308402d90d614040164877a74a21ac4078930811b023409e47858aaa268a363c3db08fd0ace159855713310ace36382b300be1554a7688271d5652aa363c6c70c16155c4d046c78aaa0acc305887700be55bc4cb468b888a3efa337c9cb018a277a280c8df0a01185e21580d3064a3bcc30b86be85670acc2aa86448c2f10ac15580d30ccd148615588e485670acc29086170baa1a2c4138eab1ef225d457945218c1614842aa864511321554159898b0c2e009421580d3064a3bcc35686c6839710440e58e99179e1e140e294b883973a6c2088e9903962f3a30bc2b3004a1f6c44c86170cde1554498c1010dae18644c885008cdf209c41887870fce524c337845a8c2f182c30b926091bf1b5c44e46178c16185a337c3cd2925185e41288271d4a1e1c2ea8f7b130e0f3430594eb0c2a209c41887870fce52744c342b38c2e0094195843f2ac60f6c0128617087e0cac0a286c52ac61b2408090290dae0c7415985bf113a09c413f827d0cde427409a4899a7de00920a2c42503f20cac15580d31132026c4729503028a09240ba489d8202264244cc0d306b91f6e89a80248f4f0f3c4d64617804a44d42ea832b0c2e1a2e2aa86188c2f20944138ea51d563de478a87a315322ab43058f7b1d422aba016c80f0fb64582012c7a7005a017c0128b37140a29bc2ebc56111bd0096016805f0f4e00944e28a6102db158444c4025805a1e9c012889d0baa05b4a69805f0886120c57b856120d6038c16b91b90d1602dc4b98b4082db185c15284430c2e4e94434886b0f6a203c4108c99016e27ac83591c305ae540c0b685d6913b17543d3802d113a017c4988483a552120a498d1331565227689989d881db43c45a0402d8f4e0094a2c802d160a182c53785d529d618545b888271d564e9478a8b3716ce108c1988943079e1dec134824712be2272016c02d0f4e0094a2c80ed14a5151e152825a81db5164221868b12d22c42016c5c90c1618544138eab005a1e9c01284431e2a4e9453c8a6106623a8a016c5d529d6182c30a88271d561e1ca4c817b27e203b407580e30876044c3d38025274a25dc2a7855b0a8e25ec5a58bab088600b419889311e4e2b522a3ceab1e2a151c3bd8b9892ef3aac9d287a7004a183c4c78b4b066235044bb8d42931f3aac78a93a502f61e9c012860f0e2e4d94455898f16820cc46a049e796ce43c456047a78aaa17243d38618932f017c4cb89b893b7030ca4a49858aca4baa280c5d30a0124866aa871d1b0d242e03b8282913b091c141889d1242242a4b4c3331d450e261c480c101862aaa1c4d1f1139d00961c48969130a21cc11b8024938f156c5944025871225a4012888114a526362098140804b25a45378389114200944c64481837a120205acfcd016914b621c852c81530024054442f8b3e10ba467c3dd119d270e21391368d8310f436049b38cb63c2a00fc5bd003d0e861d094328457181411549b180be054a273c4e71fe919d61558674935b0c8c7e4435d9ec20aac21f832317b6108c1ae49ab878a42ca4d2ccf1252d266e2ad8a8e90e710cc21a8b048c2f017c4fc4389930a0e24307847d0c2e15545918873174926161c488a100be0cd47d085610d8a55bc70749698aaa0e2230bc617071124c6a3c91b702f6038c49846178aaa2a222a3c4a70aca151a1c4c61728be185c4b483890c8a29221c4c61712d20e242198984871310cc307847d0712293230bc60f08fa266c3058617104a3a944d189a49317182c30b88251d4a26944138eab13163dec4d3cf79168d26965448f7b1749268e30589a18f4e185a4cdc9691646293c4ccc6b7132f1b1ca7649938d322a1a4c8c565265d263e2b2853723912636219939522ee1adc530498b951221dc52f4969914225a24c4c0c513ed261ea6b8ad0930b104c42cc5d5079a21624c1ca5924ca28da4bfc40f29f5) (ReplayFast.packedGroup 6 0x1b2ca044051882649dc43687e71eb6014405e81390172222453441399112297205ed285091d02e6209927710d61d7435b807f22ee10c44df933f147501464448a4c80072a345448003147a48c44e080511142293a028ca890f4621a43ad88611d4a1adc91480b7246227044d48a5f226a29ac21d8567017201442a88a87065e028c09c80e3043e0864306817b15161c5c0c440518ace10ec19780511516183405e821e80a3159c9b286cb0dc21a4c34c8a870bb2014205cca892462270435b87a310c226a452f913514d6159c21d8ea5245202dc53f927f151602e42a88a870bb2129c19780a302724d4c28680e30cbe08640bd935d0f5e4dda05cd231138226a452f832f017102f60718ef12a1604e205cc5671a81014605193fc80072a2435b8003221a297c362841d1ef2218443487b50eb62284527805114fe263c5359151016e42f421480538d92369a028cea50c0a49fc5458ef10ace00dc543400395121adc4e0805114be10ac0018315149e014c53580e911761b2c9b28153263255943c94053885607e404d83450cea1f3c16d4051951227042ac86b7018610747bc9187266a20bc93d8eb110d21a8c34a86990d9e1dd441f811f02461da402890a48007000c2c98a4e800710ac53f89c10ab21adc461843900a629ac0748771016e02f405c94e9029e08e4752821903060614001879d047a29dc47d9116847b0adc1a68247047a346c2b189932211014e53f8439085607e4226809b066e08e43e586d720521c1408382ab085607e419087cf00a60c5c8ff825711f60e3211cc6b710c21cb20e8c42711bd072eaaf8a8c8267158450d40ed930e03b4307802501e2097c099898b143615843228ba482671ddc221860f004a03c4076813303f6072c652901526e641bc1cd800d2522540c16692a08397183c01280f104be261c076877703960604a7a88290eb21e042e186090472276438583c5275207443498079111e0904559423981e2183c01294f904bd072ea7a88271d56414456a41338c1e0094078825f01da261c0e585c30c1253ac09941cb86be170c58d87db19320b245b8882701c63aac7b6827c82670d7c58d870b078a3b8c40c880481e31ddc0768987004a072c07883610266113c11c9015194a43649b9906f0736479415ac99105690d865d792fd177503c60e580ed130e009430788850baa178c3d394f5104e3aac13e818119ee06c4837839b194a436431c80f102920d8213ed3a51695072e0768987004a1fdc0e5898b130e03b43fb80250396182423b8ba48267170c304827d0826120409941cb8c1e2ebc5748bbb083e3a540e583c508621f84227950d10b21d642dc87050dbe4ea23fbd459004a261c07687a729ea209c75585c30fee53ac8288aa48fef53d44138eab0f0e2c6c56a92030fb647ac3568b71016e3c5c4a18b4a8f4f2ebc2ea94eb13f51e16385933286c3113c0fd84252a06102415a907512f50d7e0c0817f163509f613e8b2284d702bc06d40ed84d60d7c0768777004a1ad44d6435f81da09ac3bb802506c21ad40a994f5104e3aac4c3835f0f091ad680a87f7194a067c24a897301e10d8613580ed03f232942128777067e0f3c36080b30d6a0d823bbc0250c1e178c2ea889a84d709ac4c380250eee2cb44d28b228eef175430587a711321dda4afc40f260122660bf860b0c2a209440993471dc51dde3bb8ea5104a53d23d3c477177509ae13580ed08520f3c22489870f4e2264a70882710123aac9d2895115ed2266076826b08920f3c3d394f5104a3a9492183e50c1205023d3c0250c1e054c4af85d50bc622cc3628d928eef533ca4192428ce3530c9b881ae84d700944c380ed0ce209ac3bb801f16211ddea7a88251d4a261c30792510eed09ae33894f5104e3aac4128ea50f4e55743ed91d107ca038c13547e387aa11fa135c7330f123d241358b668ce32cb43388b9c8f4f1e24588471582ae056456541cb9776072c59640ed930e0094076871529ea209441388311d4a3aac3f387a715ba533c55281fb13da4e947ad8ab31db62b023d3c025130e53e438a4785a74a2d4a3bbd4cf0fb62de238ad13315d111de2ea927881db261c012847729ea209c4048eab01da464c9d28ab313361c3e0a78ee681db03b4012898708ee53d44138eab0f0e11244f690f123d6480c05b86ad1e92108c1ea832d11320bac58f870f0e2a1dda076c025130e11dca7a88271d5603b4a7c8aa5274a1f6c55987a7158103b6012898708ee53d44138eab0f0e1e14aae87db07ca279c5028209016e4e9439987e301d928164c389ec88ef054c574847713f7516459649ed8f122b2a4f2c0411c09271e19693e6935b26940a942398856034c11c49a5879a45124d1c3d12251268689a86d728122792457c181115d266e211824713330f3c83d49978aae146a4c8c31112f521e60c0817f13c911fe221832710f211fa358c60f0d61263e080832904ca0c724c5c6090b861854412881303021c2c7714239a02a32941cd82390419261e2aa8998859b0b34441497f87b626b2442c025110925ee31d929692ef182424e4975879628324afc3312ac50d861b09014910b183c19888828d0f1a1c442468b85621a2a4a8c33f07a2091c9d9836e9263034c19783d1048e3bac4d782ad076e022c134912a91f310141fd837291bf091c478489d8186)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x183c2dc874925723c9470b4373889e10a419ecec30d9900be450802e86773c7482842b595622b7c78f93a4805f113c4419125005d08d60a782348553113c89242358c12172430a882710123b9a05dc3db06e500be44181fb194a40540718105056a08d44588991136a26e44df93a508ee07d4152843710c2219c43487b90fa61d643da82a905f20cf419d837d21d620841c3802f0176207434b872493230ad40fd8ca5202a041411a9133194a038c4e6835313a610744308437078a1ee47f786cb252e1c1489148b191060ad4076899084b3158441b423588420cfc1e786c1046a4edc18892a307e2096215acca5020a113c9b98145076e22c41e782b49323172444b898f890628d2203c607080d220e44186b180be183c3584883931e0cd43078882931f405419a844f0c1e17246a185a10b7126162ad94fc92f3269c5d248b18882558c210906b1ede4dcc08283b72a06544c83d92c086a74e944e64193914225e207fc3c3130902a607f92412ab60fdc0c68193092a02a445883528b97172c2db8a70856b113c9b9901507364a446528429280e0ad495346a5848e41ea1bfc3d10d490bee1bf82fa92f325e402f92c502a525e64c7897908a227c43078749066a038435c8e0f0da24ba470b498f88a2183c3a4856126ad262e4d885c112ed2616385899492f325ec4bc49838b82054a366c5b90e9218ec366497b93620466219860908260462358c7490d6125e6228896692e747e48b943978d963fba15ac1fb072e0ad4204427d86ae0d6411d814f054209f40f9490f9d8e1f44a0b475f9d561cba316c4351eb61f743ef8ea5043e1d7c10e434f8d723b52160c2a50d720b041a792250c5923ee97d9462858345b416048998ca6226246fc009000a06da45dc3331175235632e8da691771d24197884b2845194e45d8653039522ee26384d309aa313a45ccccb1986070c60648b798ca52042608c569133313463144978092125a442cd891b3a13246b64859841a181a425c32f0d8920fe0a18fbc9033034494d46f583721bd240ac6830a952016200840507b20eb23f6c1ed03d202842f0419983321fb23fbc18f0f5d1fb60c782828f9b02848f347c986621a9a3e3c09f03d11f0e2e8872a8d7b028c35e47af813e3b123b0c41b22fd0f9e1f387608f4f05f41e284a28deb171c37a4781a5fe1f2420b476988921ee440982fb04ae52448a08f5c8eab0f7c0f444f1879a13c237fc8a116291b360fd8ca5089e48f407092a30d0d058e1ef81628b8703ec01041638b86058c4e146bd8aca04f235ac1010aca559a355c2830269105e20b93e48d2b0a8434a82968d470abc355462f9de2212c317468190164bfa33ac3df1d2d088e15193d3209d03f611180fd031a064c141868081f30c9413293d90cea0f6407c80f32ae600822e1c3250556170a34ac6851e8e1a7c046c56501191a0604f8329026919160bd81f08c73038caa481ea8c5f154499245f582c605ac01045c38f9a25e2296c2ad225914ae2ee89848a270f0c29642318ade16eca07422f845e08c43e9448f9ed253443a3853b0b4218a2245ca33030e28ea23bc41f083a28d21c6c419083e28e21c0c56f0fd90dde128802086c30a0c01e813e86bb1af47bc928110d10d162ec8504862b150494b4037806e17642fb85f90f6618a2166c0df026d0b262b787c684fb16d4aa54213848e3bac9cb89ae82cb10a49358165092a084a12fc329218108f61aa82c28473158c2ec93528397390473784cf18c9062666385771a850616a589217189104e651e815d14ed000e0018139152a06143628a650d6e351c19989c9230e0c9c539418582722a540c489c9010e29f49fd88691006219c3ac87c5083215640c2800308460adc35b88d508860cb423588b707722a1488b8339029e0d5ca8180b70a5e14ac2458577200a144c39591c50eaa18ba0c4c1850006108c069820d02720cc454a86b7031240246a54189a10e014a0c2c139152a000c522923113920614a2c8a56830b107c35b9229016e48c44e483310f46219c3e28bdb030a29cc221886103ea10ec198842308d60ee44b483d514fa2a1419c835721e61f4a0c2c443084611ac1dc82ab01360d741728337283629f209cc003102a1b1409c874724e2298209cc003102a1b143a392ae817b1d1ca688f6903f218142fa93e122ca14cc8d540b9921e10141bb405183620e02001c00300a22a540e5886d0fce3d6c9288a7280a3000c02880bd01721c047178a52817b000c02880bd0ffa04e43628185082649dc3f2886b08661d744c18a5914921ad437f83c914cd061635b81838652351a09cd135082649dc43687e71eb638bc52440bd80060144209927710d621b43ae87e71eb61f0c05e94fb14d102f686c8a4d08624d443408fe7148e109c123910d11e21b3451940518826014405e928f14dd02f602880bd0892271409c8a610d8a49cc35c8a412626294c18a8f051ede351c21490a714f23d4c1e4839f1ab504e63808a5303f601fc76d8a41110e29e205ec0510173104c540843125d90146209927710d621b43ae87e71eb61ff402880bd017229244dd933f117228da05ec41324ee21ac3ae80bd136e26e493286ff136a0f2418a8429137902f6209927710da1f9c435875d267e4a1451a8a4708b60c541e4842914b502e63fe80b925b626da05cc41321f2) (ReplayFast.packedGroup 6 0xd4e3078a5f274a21ac40789290c29093e1278a4f1d52291a127d4f5104e20c475587e71eb64e94579411d81d600b480781528193129c49687cc805b03c408e80c90b2a182c0758443005a25a402f824f104e4982127d56f1d56480c1a940c981d60474078802f005a403c02f824f24620322127c9cb230e2a62064c7c113bd00b6075811d005a0dcc8b98ecf0bf200bc1ee80c9262a183c9e0907526e205a40fc8421088621fca2988230e6e009c95d8601049e4d2c14e80a529de15ac490411d81d6403c08e40c9a11a05a48b980c9019e12543b3808903d10476075849d004a00bc078811d00be03c4169860b126617be3b589cc823b017c3078ecf0bf245cc98a93c100be45cc83a9371016e1b140b481f907ba1084307844310fe208c36a86d1257608cc9a5824f053a21d403c80a5123604742b58a292ade22122e5c73723411276075802f201e1272295c62b03e114967868140893b017c4f5816d15ed120e24189ca88f340d49d242c790c221a43e987b5066e4c6c163447781da2a4a1b9d25313610cee3b589f6855302b4010423781da2952095d45b212d042e1ef809f048e0cbc9348f710d2903ae078810b005e04ac11b82a91102182c4ce8ade80b310ec3059479236e185402c80eb104e3aac19d42a981e208dc017810b0256220415442ffa62618b2154c5c901e20bfc154433b9e061bb2154c60f0876182ca3c91b70c2a05ec071882510563a943ad847d15a2444451e852b15b62b7435b8ef0846f00bc078810b02564bcc55085c9083e1f54591412b846e182c09582a924a603b45498a8b24c220c43f3845b078624c4541412b8c1e04ac3a486c5116636aa11bc12b164a10cc7548af924a608dc52a42a9a4a60092095c025211a05a48b980cf019212543b380890ea9042e307815300be042a078c02f04b22bf430580f1133a2ae2078c259005e2bf419d8373055203c421187c916c610e419880d3013e04d4071812a86e709640178afd0c1626345b242a984b20aa4599433b84b227fc19d8b33136209644cb8b6686770964154c02f11ba2bf207bc16922e603dc3e34263a74a156c87b425984c6403c01780f104c6096415489b129c22094752927f104e017c1ee91930676538441388090b82182c210814106e63b941f2833f029e51e49eb84788677108419d861116e10cee0b481f907ba108421e833f090a0b2c83d42a9805e03c413182590c161dac4f885610552260455542a98842184459b425984b20aa4577833120010aa612c841d07ba11dc9d28a9b10d61d74407820729c2053c58382a91606156c4c042a98bba54da12cc9e104b205b457789b10a362c12131c02f01e20cec305898d0b9200bc078833b0c1618544138eab0552098c92989b11406265c5bc433b9602104c91a814110da18243f38b0729f60cea23bc4290c222c121b9cac308ea2aea19dc87f15fd03c607885ca84b315844f040f181e203b412c85c9146e00bc52482ff8c16127212cc4210c2229ba078c0f104b10aa68288abc81e3009417f80f114e229bc304872884c72c0430590ef028109663588966805f22840178193055209645b282a7032600bc154825916ca498c5b489ff1666098c55c8f212369098e0c9802f055209645b28425088217bc599926316d207ec7619015049a2d8c204870b287a0d2c35c82d51b51096613182a70676498c0a98ec3194a4054071817b04b227c49188b368677110493181531df20f7421081fb1d8632941268ec9081214940b4917312e6544c801847684c7280c1318abd16f203042ab833b136218242e08613104a209c4098787040a053c1be8b6d0e1646e4071822502f648fa19dc6a51669098e307953b04c60dca12cc25914021c2c19d45258c12273c2928aaa8d4b280c2b086cd15790aa60c9802f0552516417f42a9805e0aa42e5ca67130e2d9a22ec423138d0aa6441802f01da26ec2b0802514de29c42e586090552467c52c42ff94d6261c5bc402f914200bc0c9845d05fe1a941538a0c8d4b0bfc22e802f032623644d882a70c12224c56342ff88ba00bc0c986a5141a11044f982a503f63b0c65290151d92282c071818d086e4e9443088690f721ed444582ff21d61b2c11d92971ece50e41f08099049a40f414b46a588ba00bc0c986a50de2498c0a988970c122ab4292c5c10ac21492378cb3f158e1584366d28b106d1a96227845d005e064c0fd8ec3194a40540c686a5084a09343648409069650e416a92970a763d242b08e768d4b2cfc8c38b928d2f4e6414b4541818202fc5a0445d88ba00bc2a0805f02a61ddc4cb8a7888bb00bc22e85418eee26f222ec193005e117453b8a5b028a117e0a98609048111760178776880f090455643138882558a017c44f248200ba126cca5089e4a8c188845d252d00be017860f2a760934213831307ba3b0c65282631116117c128932106de1bc495c92970a82101a189c24d03260c4c017437d884e0d0e1e986a4862754ec0a98263068627547618312868754ec0a985c10c12109c307856122ae2094413882910123aac3ac856f089e1d242dc80e10e0a3b9439891490d961b540a783e907ca0ee43b4871906864f5a189ca170e160c4c19d424d805e0df421083dd1d863294764888b08be093404c8db1269211de14e838786864d2c37d437d805e3b0ca9d8335089e)) (q (ReplayFast.packedGroup 6 0x22849798a9a805b220405480fd153a14b408e8259005a18242198413291a3dca2aec7cd011a0a0a296d135015111fe1e9847e8a430f2c3e14477804a11da241c5b50ca500de2b1803688bf17249dc402d8b0600b2203c3250a410e8e0788b6a856b06e41164119869a046208ec34d023909661a682588197032c29640ed837203b20c5c4190be5061e473817482db10141d140fd81fa00ba0a0d5711b51032630581408153172415a867302da109405480c9080e061c30585610315101e06480a9056a03dc339816d084a27cc4998f1101e10ad63ea816d815203240b693f90152182c06485c903161554559416d8c1603dc0a0c99d155902a633980c90152050421282b4828302a406480f715e2045c54c40c991ba02a433980c902da03dc0a084070d921ae422f85dd0b921b1473f416d91ba050406480a901ee05b413193f90b92120a131d273153905b64e589e30b9205742f782630de20294081854f090e4d520a0c16d0281090630582408a031ae473b42638e6a062a0a0c0c9015203dc13189e90282283a131c0c90b9219cc13180a90f5a101e21287a084c7172405480f704c61074423875684c7098c2ae8501019202a407b86150c16062c20346158aba14042414263819202a407b87770f92106c131860b0c2a1ac2131c9e304c6057439a47c993961eb630582628eef275c4f48a0f083618560ae86148eaf1ddc58746b1930a283a295c191033a0d2a279c8df03d109f629581f28193172433984430d861074339875701520ccc1f0809f01923c54433886b0f8a1d64407827d09e6110c23583f922f22a7c86d8b1a819303dc064860b05a654cc56540c9813e19cc199841d0eae02a407b87310d72219c43487590eb61ac458785dd0aca0322358c6990ab61c8c3d686e08c2b182c358861484fb0efc19c827c8eaf1f543ab80a901ee1f243f695330c12436c55347c98f921fb630595328f932c4c30495328eaf19cc3e487568fab19cc3e4c4430d851e162dc86148eaf02a407b875702821e123e3c6db1c191e1608b8aa48eaf1d5c3058acb083651bc30a475796261ae43ab478186563eca3bbd3f915451dae0a181b68ce703dc33941418c1610540a04755877e243a394c19d1d891c6620c81408de33c547d485808c274bcc07845b99e02209a0c7c18f004116dea5188448b3b05dc0fe903883273cb44e741338d6e2d4a054cec32a763cb401780a902a618242db818b0c26155409940a98152064c796802f022f4f343c388270b92045ca0741938de2498c307844f01ee064c56385c91e2a16e423e88670e0a2b443ac859c83273cb40c946f19e5a00bc45086ed8f12054a366c3d923391a961df94168c270efc3c245578672155a2f7c5b71f4d155e1df87808a4b0ce43c044e991be536479f80de8677040409a42b58c222bda158cf952749061e30889f881ef0d34352811d0c1200bc12c80f70b92185441887e7030e3d6c3094187a01e0d34352802f045a047430486ed01ee061c0b49503262a3b3c2c185c90c2a20ac3ad88271d56183c29294ab0aae1b1435b8d931b121b942f084e90d963af20c3c76b153103de1a686a5023a170419d82b1069a1a9412c843b0dda0474304822d0c2a51e44138831030e3aac3f380f70b060ad207bc0f7246a25e215ac5ef114e0ad22f7d23515610cee1a686a5023a160c4c1834d0d4a096408e82b10c12534c962833a85630d34352811d0b8217bc1a6822d0d4a096421d811d0c12160c307861528f2209c0bd880905920ac22f7c34d0d4a04742f78583130517be1a6822d07ba1a9412c843b0dda047430485830c1e534ca3c85ef02f605a446786cd014a1782376c34d0d4a04742e0834d0d4a25dc08e42b187ba1fb212fc5c129a503ce19483df067e09949ec913f2876008407982b104bd1b561ef8429067e4f641a9913f0e0e0082366c1f303d216d4a4d46a5aa5e17aa07bc3d301ed1a2e2ee93ec8c271dac57944a1a0a22a82245c9db28ee2bda23fc33f227e0d4c2fa42d980ae0b64250435383fe1a2a177c36b05dd08de0138cf50b1635da116c34d0232183c928822d069a25fc08c422d8916009407682370c12538441388311d561f9c366822d06a64f7caaf8a60845b03b4245823729c2209c75588251d4a1b3493f86d5079e08b42148609069a11fc08c422d81da122c11b94e1104e3aac362860f0d4a1adc11680ed091608dca7088271d561b3441285c11d4a49fc36a834d0232234430946d595023de452e46cd94a63de4523423781da009411b8a9314c6182c5f946c79f0244a2358d3c7104d0616a588185242e404c4b546a594c23c0c5204695897e3982159c0970565184e30991931369184e8c9898e84671a6c34e82328c03101486f457b8e0a459a24ec4210d8d122e1a68f2d023108d61db820c823303c408e811901da122c017849d08760f3c19f84210b9251e40bd88ab046a4f5a245c0ed0232108408e80f1005e127421d85c9091651e40c38611150112762bd8a52892b125493f448b8b925384a3c88272326122a24acea518010dce2108956849f340c677846919d9046608e80f1005e093c07681190b06183c52788c3126612541b98a3c892b293c49989c10876160c307892928f2061c4988a7e849f0474078802f049d0dce4948058849f093c3ed824f0c12160c1a985b728b9) (q (ReplayFast.packedGroup 6 0x1b147a488910eda370c6f89003008a19f461f81cf1bc9032608b919101e2098c13582b508260324588918715e10ad6302842b0422053c13bc5bb028a48d2135c263022e46440788b93232209ac8c38b3e84d718142158211029e3b9c40586b710ce1cb2131c117232203c45068a11022e4644078841304c627cc1ae8f79016e219c3b6880b0e1d098e08b8605085608440a782418e6216ec0a2cfa91dc9045e01280f1022e0e8c0438a08822f03c408b8ec3202a32947648241084a098c0b4917307ba09dc8018dff12e605149e1426391b20ad2120c117089e329480a8583048210a413b833c8483009408b80f1142a23641318b44828b0e1c7594087804a021a08bc0f1028a045c07881f925e6090421282b5067e1b048b98db104d50ad60128b45142a098e8c38b9e848300945ab8799144d045e0788145004a112408b92f310022e5a08bc42b022d05160a2822d804a021c4f78475143d05160128b8f08ea2c52078c0f1028a1384761834d037232942278ec911b20cd411583071122008c0b3876d200601143648c411b8a37d46f4867d039f12e416c4145804a05140788ec316ea236438583bf0b760ac459d4145804a03c41a681f91d864054227818d028a03dc21281cf11b2093496e86c5081250e43858da8839f00945d8918711b22d3a0a2c0251d86287c38583bf023b465c78a40f7804a1c4a078c0f7023a03c411583c928c648d42dd843310ce172458141338866518a08ec02511f603c207bd3ab01e303c405e80f682331ae409940f781e20d3436483630c0a10ac108814f01f903c60128419069a03c45be8b09141207dc30686c9088615bc78a85bb01fa218443487d7029e1d6c2889503170e20042ac8f6b0d6e3bc436293151cee1b2c5c1934f1cfd03c601280f128aa1d2422180f7165e20048c38afa81ef0094a2a80e901ed03f62b785bb22f503de3a48443100200941a687490d924b7478a86c510ce330440593150e1e540a078c0250832289c4f787550ade3c542dd8a1f10d245ec21e87b5029e540c05b880125ba45444fe40ed8866480498c40c98c1a4d12054c025039d01b61ea928880bf557c50d402f884e0f4c1a9847f067e41ec89f8376805b0b6c0164025804a017c2f5402da0521b5c2504025845a00b4012802f01520ad4036863713c501b6054806d005902a601280f1005a032407e897b01510326012802d01e203244d894e10f7a03c2064c60b01ee02a452d896d137900b601280f1005e017c30780c9005a04645868a770baa1f6ca758b9508fa2e2a064c02501e200bc02f80c9056a2c344388a0c819303b4304899d019103b6012805f023a26c40548a7681930094078802f00be051407689b100be009401780c929c2209c75588251d4a090447989971645090621589b1004a03c402f893324fe283450b811782d20d0a076caa113aa165456e40c981da2a2452789c10b2a29aa012c22d0049017e11680c9022e017c0b6c323084640a436b890717b605b404d40c985f6032421280f7004a045c28c855b0bae2bc43058c990baa2094a758ea50fc62cf2064c0f7004a156c12080c915e1090612082628ab7146407b89e3128627ca28cc0a901ee296c4de824114950bee796811684bf0c9c1ea915d2275009617d80a9004a1bb20a2c0f70152296c53c8a4b1efe26f208bc0ed022e516408b802f05f6051208bc14504be08b402f8519022e03c228cc145045a017c0a9825f0232156c116805f0a32054a2adc9330f12292a28cc7891379097e0a2825f092b110c40043e98ade146212fc14504be03c401682fb80be1bb2164c80910a61c8a12fc14505921584016805f02a61824211825f0f1253842e08a9d104a209c41483dd0f72204c4048eab0eb215bc3988ee507d20f940a7855b153e1c2ca0b9147112a0bea164c02d028a15844e5843b005a017c0a9878913a20f74211844329c212542e0882713a651e4404833f02f60ec416493d68ac300b44c581448ab70cfc3b492a70d960fc20a2c0a901ee183c0a285e3129112860b6864088ef1a141d94457814a19121e3d46516a50b3e167943e871b1b2c959432583b24d2a169c3f929b504e60ab813884b3237c122422d805a03b401282590c160b4c23b822d078e29ea169c0ed005a08b4169878914f10b4e016822d04b2182c0769505081618441c64259805a2284076822d149600943c48a54822f1e2453840fd823200bc525405999620c2a016c0a900b200b419286b4802f005c2b040eb8aca1e0206bc0b70a9e04fa016c02d0152233408b80f1015203f43098b0d023a538441388311d561f9c2504059815244d402c802d8c16267401640598152233402c802d0152045c07e80f1161e2c8421980d701d5045e08b802c80b302a489a80a9119a00b402c834d01d6096422b882710623aac3f382d3094302a41a680fd005a080425088e9005901662e9802d022622842ad92050b7203c44b180588b7300b42e985c28ab7174c2dc855b0c3116e64138eab0b723bf458645b990621f9c2dc8f5b01e117263ac93588b87182c3c2456187be17d44e14555826a0584296c0cb0b8500b605488cd0059146e2b9894c805b02a4016809f01a610ac10688d302c202a4065802101f60cbc09a402d805a2284550860b0e3200b40548ac715ba155489a851b023900b601693ab0a5a) (ReplayFast.packedGroup 6 0xf647a3885d05351de61fc8c968eef0e8c1fd86cd081a1b52012c02525f51da601288ba80070094001464b804a192a3abc02517651d5601294548e770094a1a4739804a4b7239ac02527c51c8e01293088e3300945324713804a227a387c025143d1bfe0128a088ddb009459d46d5804a2c22366c02514e51ad60128a268d63009451746af804a2dd2340c02515b119f60128b8e8ce700945d84659804a2eb2329c025175119160128bc28c6f0094576462f804a2f12316c025177d18660128b2a8c2b00945544613804a2cba308c0251629183e01289ee8c1700945464609804a2ef22f9c025177117be0128b448bd700945cf45d7804a28522eac02514f9174e0128b968b93009452245c3804a2a422e0c02513f916e60128afa8b6700945af45af804a2d5a2cac025156d163e0128ae08ac30094573455b804a2baa28cc025159d144e01289dc894300944e44495804a2e1a241c025158911fe0128b8887f700945be43f5804a267a1d6c02517810e4e0128a2a870f00945cd4381804a2e0a1bbc02516b50916122849286c70014008954286bb30bc0dd8cd486ab02b409293f486a7181476780c8868701a425742bd87c20044047819b1829090e29f85968237306c68c80291a4e0a5c14e867d0686354408d8c9f0f62090a08dcd191836046c121cd5509ea0c7a08dc0e30cfa00a45ee84bf1d063ec43bc8ffd0fe2044c08d84371e963204056900d1ab6195c7c88243054a0af419c86db07e90d0e33e84b906861fac84a434386a6327c33e951b0972196402b80290ec61e7477d8083200a090c06182b702b232041a18cc886a712e432c805700520d4c3b1879d1df6020c81990050486044c0dc8c81056e0564a618cc90082410a1a9c4b920c90d0e0209510863f04ac6af41998c0a49aa07cc02501b62b845df802504622e5a06dc0f901b622840cc888726262c4a0ccc31f159903e606d80f911420d0c4438025079206645544343804a4c4c58a40f99142036c1a1888701b60adc1a98aa50d7616ec07c85df154650ac778875b10190d4e06d918d06870d0c15b93131622031435d85bb01f2177c3178b0e868716ec15b8acb0d7603e42ef8ac91de24aa442140f98d8a1b2473f40db81f2036c4508887063f4eac55342fb99e6238c01340f981b608c406d88a101f109de07f8aae81f34eac3578a9910da03fc3f38a9f09b603e454d421ba02a1c2c3f4420b8d02219a0ccc4351dd9036e06d870111422c4a06dc02501b62b3c37f8025168a25bc089860d0a2618b45c780f90745036e450856701b61c0457840db88261c0413b80ff0e62053c585886d0fce44d457e8f970772027c197813f033207a2064c2d90046054c2ed82fb01b6086c1468293052a00b436286c91c1a376410580c882bf113436b831e819300b40af82d90046054c2ed860521f624fc36480c91b720d546ec431f85b6471a10dc6c91e0e0a3c6a540db8046054c16c85db01b61814364821b21f600b40fc92cb07ee14ec29a87450c06169c0f5816705b60d8a064c02d05b21814011815321f6153c064815e81b70b6401181530bb6181431290fb005a036c17d8f09063e0a446a5431f8046054c39481f903e207cc0cd8f4f02ce1d9c28b854d0e76422436b8661066a208c14b420b87923d2206dc2d905f6008c0a988a90d92176c302862521f600b40fc893f1e0e0d0c10580db1e9e30ac6bf8da11b2e0e4c6b840db8046054c2ed802d03d6059c06d420ba17a0c7c1fd86d7231d036e0fc820b01b50d0e2268739066a3e1a064d13901910cf66d4871b1cfd0c7e19a94470d921b14ab78e0c860b25747188e2b0e3e3a2a131cd9704c6368217dc22b05b31b2432842c3833a1cf215ac7390e2e45aa131c71b004d072e44c848304c6072c2658e4884c7135ca5d425d8d9238ca06dd4c301b602bc2d7423d804a28541e48a26843705840c881ea805b125401641338336078c03485b30421045e012917b142903c60128a15222e287a05ac0251e2a2852027c16702c202d2016c04f055600b401181530c0a176c12e90fb0856008c0a9819b002207e422680f10b5d013e027802c81e3066c2c7402da4a203dc0128a15004a28240998a268047008c796802d2322008c36a822c805b045c01680f082bf3fdc5068b9302be2e42078c6c91e921b146d3402d81e200b2064cb470d723b74434875b0dd21a641158ba2805b032410d802d07921064302802301fe03f491a8995029e21a4382876d04221ed47a980b708561b2c8a689f521f22d2a016c0c9043600b420c80230e62219c3ac86a51e5a2c5a016c419004603f42dd87310eaa053c434876d0f6a00b405b8b470d720b0c1aa93470561086e10d83c907b2195210dc0231e5610640648ec30c0a1b2410d80fd0e62053c434876d04221ed405b842b15e61ae411e82628437086c064426b8c1a07dc1c0421b8c0a03f40a7821107f20fec10d426387b2357a0e7c44504ca1b3440281ce84371834011844504ca0f641d683af02f61c1439b9147063e206c071879b0435073e39b831e822f0324011802d8b0607e4215825d11a6026c008802c81930324078c023084a3c42064d2510047045c05e80f1022e03248c88b6500461c0457e40c9822e02f408b80f10192008e7618605232206e480a8ca5089e3b2446c818d066a0c14115802302ce)))) (q (q (ReplayFast.packedGroup 6 0x33da0dfcc23037e303a1b2c3e522450d2621a94b5040e02dc0a78639026d0cee476833b099612cc62d433b989e12fc71c43318bf2188a18dd18321f50c4e899800285ff01d4a4842ef88221cc4208843527210b867e680ee85bf464400142d9884e254216bc70529a10af63a38f7c857710a485e8199194a18ac80a42b5856a30dc61d42b5a6f6133c2618ddc850730f41418ded09b237ba141c4c3098a380a13ec6b9083a10c41e08ed484ef47cc29e425d96ee03fc5b74249a2460f9c428411d8b2a09743a3811d22d22ab208ec59504922a6412e94d10e0a106413b811d24c6448c51a411d956a09dc2ca825d29a21c1408e427784922a641e583bf146a3b0c557425d95620974aa28a3484bb092454c844f237e2ad4761827684931654124874704b909ce092827c84bb2ac421a87e51565092655986c5255d08f69da94d0821307ec1819211021108ce7569202844f4f1404383a2834b0c9c1968333034a1bfc3aa846108d2119c37686ff044e030c24a42278dda1bfc3aa86b9044607e435c86ff010e0e8c76e886904b61d6c15188d708120e041138745004e1b2c371871d0ca9089e37f8087074650f411387fb0d99089e0fc8023014a11fc15a81e88447489c24141a586660cb41938223017a1b1459b83890349088e3a386b9065a4e8a0d2c0dd19121ae435b8b3683231ae4559418b8d6e1ae457b418797a62f1c0dd8bd481e30c9c5ed40b381661284212802d0b82175c20c870f067200e4307843903ee3b744308f110fa60a9437f40b38bae14a43874039888249040c580390d8a138439c818724c6000c220937320d6470c38783c50a5202cc2eb950307b6400c14140b383f2053c0788191076e38b405982ee8343433c396403980721094220818b1ede231c10691c324c60cb4189822721461f3c3a992b1053500e6212844103163dbc463820d0342498c01c912502e9061e220818b1ede498c21281a5118e08340c38039065a089a0c3c18b09c206943aa842508823dbc463820d02260684931906b03f20c24111856b0a7214ec497870d056a16841578233030d088e19692be834b13843aa84e10e721b140c59263000611049b9906b020a0b5c01c81a5076e014a0d2c28308d2351a0cfc6af0a520e8a0c8c1f9076e02cc1b24039807600e4a81418ba8b2054c011819f286241bc0c58249084a4a8411e820c831711042128f3108823dbc2128441033e0694a2c81530046000c79684e120d601ac111868f0e1e1bfc0c88437054616f40c583db0bad09260cf945902a6008c220839b1edd06969b98248833f11047b7945902a6008c0cf81a510de51640a98023033e069400184e104ba540c347900304e50a0e6ad8c27038e333a139c5e3036a0f3c0e742718d6e1ac212ec1a528b2054c011800309c204141db81ce849321ec106423d888241ac0068f6e8447033422080d50532044c0a980230006021c0e7c5e30dea226a0c8c441084a07e47b781490811058e46490d127f5042e43087b90445025604a800281a3025406881630c1503460c880d105b221fc04381530046144a068c0d10322104412482710e2e054c08580870e26183c30681cf05fe1bfa0e7d3d9005e4c4c2e0410b82a603440c8823d04ba1d5421a860d268a042c22c87dd1d4a4a3410e80e302f6073a138d02904920344208819108920ee4012827110fe021c84981530c1e05ec306879484e303dc11e425d87921842124cec30321034606882d883231cd406887350786021c387416389420f2404385d482170f241d140f9867e008c0b4842902a641ec9eb819d076609cc0f440d1810e1ad204ac1b90e460f341e585d30892021c04a87490e861d247be862d0b8e06e42f18c051d0a034449884290b5e41a435c86a925d23a02068d1330b1d02561e686b480ef19648ad8386809f021c3df8512802f1f942ad400b8322013c197807701f20cbc04f800b002e49a48fd8f712261005e197808d002e1572027c09f03221d24a16800b009e0cbc0f480cb0bea058c319810a809f1da4065800b0ece0254068819d0322013c0ebc7490e6a09720c8c00b02530cc4495407791a6027c03b400b87be0cbc005809f07c203e4469807781a610ac2aa820c809b1adc24a400b8196002c3b38191065e157412481db0322066c0eb804c809f109c40c8251218e51f2005c32f0692027c03b81eb001612b4298853904e2013c30382528017027c03b800b0aca16b42d8857305060aec174812912150aee4d9829a850716b42b985b1073a0aec141833b1fbd0aee2d685f7219607ac1ef8fea80ef002c2b2809f0196079403b804d01f604d406983df0d9200141ef82bd0ca10136141802105d247cc0264077801200442b9918505761e0449d83ff0ef224648ee88e50252181c1298533063652ba005c09f00ee004400582e105be04d429a875104a6079442c4077813e01dc138c4ad0a721aaa03bc09f0196146c07d827100ed002e065800b0a370924010400b97b60d242b9800b03ca058430385ad0a62180a005c5730012461449d83f907fe0bac069860704a614541f0824b0e92002a1a4c09f019604fc09e80d101a603ec0108bdb211a146c3c291850f020d241f087490cd636d23c2c57303ca181c47547818ae6461449d83f905cd146e04f813f01a2032c09e80fb0042146c080891905c2) (ReplayFast.packedGroup 6 0x558c24180630dda3c0c433880b22f24bfc23f40b38bde4f1438c409b81660242031c1950016018c2118443040e0c8c1558f6d02da40a407893ef0e1a026c1a5852b280a199c30384dd0cf1081e104820707ae018c153800b0122084c30a84830ca203a498c81531e2a0b0c9b2886104ae1b2c4164213a7f2082610383d700c60a9c39d8443032a002c04884230a3218441d180e9065a10ec104928d02a60b0c9b2834722f21b2413486d11f76101465a8fe10ccd082620f87930f0e3aac58f82090e66092c05b86ad05d60a8c15782bf2739081e03182a708860654005842307c20cb4103868127f219f2103c091040e146430883a301d210e420f86c917f641446ec8cb510c2510c752838504320a8c1c1840928723852103c3bf0d9237620cac063001604ce0438090819b1a3c09f406380161e448838423005a008c0b491731d9e0f740a980cd0bf242343b38021119e07a409980630b950246048804f22d218cc0ca804f1ef9065608181950426175c103822c84270244027834d0151081e048804f06e5024635a81950122183a027c1950c1e013c35a809181a24c0a027c51301221c3c02786ff040e175c11893ef0205081e02781a501223a84387404f8a26013c9fc85d6809f02443878513083e013c398814f10d205543da823b21d617dc2e040918a2618b4289913d0a260654307841f012210e48f5925d016e053c398886910da1ed4210841f03ea081c2e082a521d61f6411d833706dd081e1ed832d0425024628981950c1e1bfc10380910f7d081e28984a12a5e4f142eb4091883e1bfc21c81f507c2081c04885d706720efc77e886110ce21ac3e987c50eba0d5c8f5823b016e0ae447885c081230f840a781a50dfe10e446d85c11e0621844338ea50eb249fc08180910432038c81486d70c024f5a048c14f02f61a2c1c986990b9a0242103c4230842119c2e085d70d720efc6eb41959e5a051435a86ff086606542e0824d0a26104406884530fbe1e1c20892d5279a081c25085d7029e0df20cac24d0436051406881950942470c98e8102832b09340ca821b028a034435a8513194a038c79686ff08660a944be87dd0fbe1ee43c382f9279a095ca4885d6849b051435a85130822034480a817b049a128c250424d8a260514387953b02061c2c06885ae8437051435a85130436104406883df0499086e0a283110a260f8ca9d86b50e1e175c45287dd0f96086c08143119d86144c0a286b508220344126c4a1202a05ec2514155884226620a2c513049a12840ab8f2d02aa0f6c0aa8513049a1284188870f06fe040c2e3814520a10c46289824d0942055418892970e0a107c1e2912286231084220846b194a038c37f81fb0d960c443878437071e0cb42e0438f90c63c0a188c42120d2449418841558a26093425085d702aa0f2c77e910b10c2445c1f983ed0f724054652870f0352038c08781030dfe171c8b3870526d1093680a817b1d861c3c931810308820e3c2eb8421265a069421b82a705e2107c0fd81f50b82093415286d31e050e3e20f870b06720efc77e886110ce459c3e587c50eb217141c7839128161c941c9843704ae08ec34980a5034a0a6a036c1a50dfe1a4c03647118dfe06947e446f98c0a1db4108937900c608a2050c56901410d1e38883470df11c8e80a806b19491c4e35783bf074514d629a80c30072184a358c43903ee1f4c15193dc8d570ccc85446a9aa821d520b1c51102c516be2dd91668b2b0f4c07c45658b5e000a2aec6db1a8115562aa85650aba165462c469587c251821dbc09720410d7e1db835f175d16be0b981b48143177c2d780a10d1f09cc09e432b87aa0cac89d915d08e519ae36482628cab159c09d465382e61b240ac8cd08ca343b43c9460b8e724eb229ac5350d6203142894535818602fc2ad45298cee40da13ec44f04f9007647b801d198a071466b43c785320f1c05f8adc827304e40ac8ac68a2b48c456d427d9ede09f475a436f87b60dba01ed3790079046e08d8d5284fb04140fd929701c216842d38fdd0a6a4102082c105007203dc13e44dd8bfa14542df8838820b470c082953b27f2172429486808613067c3664105820a1464a9d91330ba90a6606080c3023909f645081050bae09f435a86b12abe21b43f38f2d09b61bfa13ec0390a2654ec25081050bae05548e1870f06720ef48854105810e09f4a2c8039020a144c2e08f0310d21ed435887611e5a1bfa13ec10506fe54ec305808711421284387827d0b8104160828651089e3a8a082c3090ca2329408288a106fe113ca9d860b010e128438785130532137412888108ca30c24450837f25b654ec04384a10e1e1bfc2898437065a182c31cc3c1207518ce289870f0c5b18d42eb460b91421ad48e186532a76182c04385290ba502e621380b905d10b96213832f1032094405cc0b905c917de1e892488b7b0cbc77f45af814215a409f45ad9a2a31dc0dd8ce68b2f342462281c31c3d16562b284bd18d915962aa855d09a612ec62d455d89ae135434a4555916e520426c84c31cb514f66ca8d5d039a30a219dc5f70c450c2ea06830a810b0cec47689590109138667d84e1184d146e8f1818689c306ec66744ad99f206ec66643e78b2e51aa1dbc35f02fa2cb21cec41310e64bb21c4c43512e107260e68cf6837f22e40df81bb0392)) (q (ReplayFast.packedGroup 6 0x13c0b6803300a2041c03f86351722032c0788a868197013c0b680d51442032c5db85f3006601448468bb50d6e26a43df922916a2053c05b832f05ca14b432a4107809e05b40658bb70066014407893f9150e21fc5c840d582da013c0199232819705b402785f3019600cc02886b70f4626a428a922910c22d445108249016e3a9419791350ace2c845bb843b23624a32065c04f02da2ed2017ced9005d02fe6a086dd1a91013e02780030066014492f878f10da00cc828805080ef0cb412394f0809f01dc8c0804f285901de02780770eaa0e4a03bd0d7009f01dc3a3803300a2107c93180cb00fe035445086450d723c0c027886110d202fc3e587b522a20b140d283ef07e64cb480a838702f6247a03bc0cb00fe00cc028841f0e8e186406a84390d723c0c939922910c2219c1c987c5088625a403f803300a207d41c38077067222fa06ac06306ed032e3a3803300a2018c1bb841b03ea3c0c93986b91d8621844348393119618643da832b029e0e0421d82a521d61f4c11d835102aa0e1a061c8551db900ce0b680c30be600cc1a6864b0666030c0b685f300660d34325842501aa034c065823501f6022c09a40d5875a1adc9d6403381860e1c0b685f3075a1adc397886110ce1f1420c803307261da406a832b00ee08ec203805281ab05b42f984250702110c23583b902da17cc01c861910ee1b0c03f85c3067205f4179403381860eb40b685f3022615642b580330702461c49183768067030c1d686b70e5e21a43ad816d0be600e430c84190f6a1dd421283f505e2035403f80331e22170a06ac3ad0ab205b42f9942104ca0f5444e837680a71b1402940c381861d1c12e40c38c0a05b45da80c316ee03548c38b510856041c2918b20820f05b40618b77176a03548c38b510ab20984a4f877081ab05b40618b77176a0984510910d16a21b1420e8f7910d2159c3da824b22a1030e0b682610186288488686c50305030e0fc826102da2ed47968b2102260d4c00180c3020e10ac302878d042202dc06a82a7021a0b6c23181471722058c30142a783f209840b68f2d1642044c1a98003018608761908f3a823f350c16e8d92818705b45da855902262d4436280c3083a3de47b5886110d220bc3658ea50eea200c1f792430246047c464815301c614442f6854d0a920874a8381c31b25098612e874702da1adc5da425da2c6181431285b503f205b405e92211442189c3a1874106a61b5c29d85330e0a000c5bb8ca50c062c842b6859901d23d940a9424b816e1db47b1801482db4bcc0b6824b04c22c0a125c16d08a20974536844f1d8646fc125425d82da492c3ef8eab2abe2dfa0b6c25d086a4e540b6425d82da3cb412e805110ca2ca212ec25d054e21b43f3845b07920f3416f8b0e854f3de4594416d82da3cb415380510e02114412e811306a6551452842a782da3cb41779231165105b6796825d02da1c044f4910d15e905b602884111e5a0a9c3ef816d060227a2153c2a702db3cb489a816d15e90a9e755955f14510a8e1e887b684c31ff45bf425d84ba0984484807e84c30984380861884c33f5c2e184131142186415182610b8601fc1e0841326a21f7c755955f07590a8e980864484c31124228847a84bb114407b8392849b3a34748871b1d09092e12e8b8084932284510422d93a20a6456542278a82482a111c48b0cde27aa0cfc1bf000505460a885c902ba17520a8c15902ae1462028c19f02a22b6c2b08051154641ac11181b90e8e3da429d85528213042418192830735088e0a88adb0ac2088c5649181147d088e0cf8ae50446007c51f422388320144551819f15ca3b0c03f873121a61a92028c19f15ca054456d8561044601fc93f87931d5601448c08ac927f62b8a028c15115b6158410b819f15ca088c03f874700a1088e0a88adb0ac21d1ca16815115b6158410dc74706e5081e7a68dc0833f158410385db147e16d40cf8aa302a22b6ca6882bd0e0a01fc21c817d04270f141248726841311a4a1642078ac2054456d87472202054456d819f0ac23da436589d715462b8c2bf88c1157d067e2b0815115b650c4247906a82a3054499b8431086a01fc8e18aa282a32b940a89545147d05460a88aa31d8603fc03f416f8e2e4d942ed819d042a14dc18d416d886a104c22c93130fbe3aacaaf8b5882a310d43f28ae280ff05445d1807f0e022c6203fc8a100fd054603f8bab0cb202f44778ad313522d2203fc07f174619640a880bd15a5054620f8a1927922eaa03fca1917564a145a486590fca48c421a8ecb15a601fc58c40f1a2662b6a073ca1713aa05bc5064025869a039401280e70eee11fc23e80f081cf00941a680e7061103c607283fb07d61aba073d1c3004a1b3400f847e804b03941fd923510ce1d64012953b1d8611fc35286ae804b03941fd802528c5039607386cd00c61bb41a680e50e2606941f0816c81cf0d340cf80e581ca03c436640e581ca4f1443b848281cb1bfc07886cd044e120c1ea8443034a558a019c17d067210e41e5886110ce3a943e587c504323afc1c5940b06b2039c072870904c200cc0a886ea82db0adc35c8dd681e30694221806307c2558c37686b901e2088c04840f187c2069422195630906018c3768f0310ce1f144b483a301e21abc3898339082d03c62218969074606941f0846b07f2) (q (ReplayFast.packedGroup 6 0x4ce16286150e76172403183d7023a04cc3b4832b2152120c28c843b010634ea099c0510eaa04cc12f8482826704cc28c822100a1105636593650c6d0886031811d058a1854074843b0d720f5c39d843d01061d7c3c987bb10a63fbc36593650e8a18dc382860d0e4e08842da845705d50b161ea843d058a3ccc7618105023a1ae42e486370b8e178c713900b1c490b1676185c928b201441e580870a31013e2dc86b90b72123c0d2804f0f161852027c5b9054a013c3088415058a1ed4434804f0c223b742dc448f822614d2246c0d30ea51226340817d0c2903c6078851882a305440b986c919a111fe32190b125cd11ee6f58df7056a310a231cd771ace0abc6c3445991420142229c2610dcd073603781cc828b00e43aa8144886f0a94462441b856e10547fb435198760ad46f0434b86a20d2c15783091bd9069e0d38608882f05d4a81440980da2b72203cc7706123152202c30918390fee6398c77058e31821facc1f054e30721f9c0272ad21c7c38e8d9087df008c0a943a39b0e0c3c6b3431986320e8a1f6cc5f050631a21f5d2b91e150e8e60e8c25055e307a1c0c3810e81039607283a286330c646b582b51af50c66172830f1ac9013618c8e0f121a0132177c3eb05de08d461a43eb98720c446ef43c180ea0eca1bbc7491b750c0689a887284d735ac1bb8d90834f4cdc21a84330c263cb424a40f3a53e16cc07989f908a2116c1e683c300062d2c1248ec3034e0c0457b40f381e609ac00140f381e64bcc59b40f39e5a2bdc21a80f326dd0d162b485df20a503ce1e183c9169603cc5a0426b879a22849818af6845f055c120421f8d12150c25781c3a9b204da0adcc1b1aae070c67740c78c0a008c87e81528157158c25383448063183421a81f708264144120826b0ade16ec430886b02b61d34752822f0eba49f410f91eb015600c428e80c6805f111401743ad86ea053c1c443938c864a8a1c8c16304c21ba21c7c0951ac50e2e20f841d02390e1e0f481f3010a13a42cd91db213204da1c2ce4123ee390a1c1c5632499090e80a80e1247a32941218fce81832a840608b2287031a1c3a141f581ba07d21b1c3631af636441538d6a86fb0df417b83091b090df66b482651acd0dde11a8d8686df366c6ba83091b490d8e1b182c7061235921b1cd79055e35a21adc35b06c639141538e7086c70ae41418e4c86b7399471e82351cbd0d5e80d835686b3394c11a8e7a86af03d474f43519bc637bc1538e02869737841638ddc868f49442414215894e085219bc3031c0d02062588080863712c4246400189620002019c4df00650c462678032861f13440194309899a00ca181c5cd00650bee2af803285f3132c01942f7899200ca177c4d500650bae2e2803285cb131401942dd898600ca163c4c100650b0e25f8032858312f401942b9897600ca15ac4b900650abe25b8032854f12d40194283896600ca13bc4d9006509c626b803284cb134c01942618d3200ca027c039009d09762ed831a84b710ac1b14059857e0162125c4f91a5501de1ed807682bf427413b4007800e057a124c11306a5090e2d38574847f0cbc5ed405b80b614a43d4883b05ee19dc35086ce81071074160402b805630a426184cf1afa20d46b7402b985200cc27f84eb09ea1a6c6ca853d1afa35bc02b802b1b5a020c3b187a51f26405c01386ef109234cc13d8d48847700cc15a8d2b050508d62638032804b00941d1410b8216165a116c5cf0065089e3aa805084470beca7f42138556108c21f840880f701ec01941f58d8a088c0c58c88839b1a0c0e5c243095d0716113822c83570f344ba4097879a288a045c097011600820d1c1f3036a000a0cac1eb033d042e08581cd1279061634886850109060e0f4800305ea253a0b6c1cb0a1e00ca0b4c24328d5058e2a88032817f02fc6a241179a8e045c6a241399a8e15746a441119bfa04446a341358486179208bc6df1a81043684488150d3d02260448fc68217318c0e28c10820f00cc11f8d7481f3002c02840f1a27a021c10081b902a2497206ac1b90271032e22f85e90d9205cc0a88ce28193244448a40b58a1a155401940858a120214019409b830a00ca048c08700a101b6244803280a301b4028809100da014425080b506fe1bd404d80d10d6a4e143829322816b026c06886b52606183a048c5950121026e028806d079e024407c809b02a6024401c860f00a201b41e7833f085207e48348f7d0e2e4d943bd830f0d9606ac0d186ff0e0e3f3421d85c102164e9204dc0910072183c250805100da10a404d880710c225449d285c0813705fc3068ea510261dfc77193470dfd01b603686b50e1e10c4068936e80db01441ed80910072183c387809b094205f421c807f0e0a24bc36581f700da02d42e0841d274a0a9443087d30f72473a05ac443263e024204dc70f012200e4307843903ee0144214819507ba05a42e0806d22e609c420e93a5054a02dc163407f8ba2084a036c71100a3175c02880910d6a03241b384a080a3024402881530072183c04d85d726ca1c5c05a86cb10c2219c3dc87c50eb201b4250802d090a0f5c16185c1034a095c21d874a80db106421e83cb02b21484a00835b04760f54959806c80a3175c04880230ade16ec2508159022d013e027952f0da9013e2dc900f054a183c29a825a8067) (ReplayFast.packedGroup 6 0x1b244258449013e01ac33f81310c42059c6c490b705f231e20b3c32f0d721adc07941318ed2000c8b880da80d71da400180db22e21da4001800f01b622a4302884b07b2027c310808500ea12540ec816707660df439b826100d6394473982f918e901ae6cf86db1b9a016c65d400f8262000c00781e500d5087e036856f0e9907963b485db0bbe0a441ef8261080904c6001800f00d607940f387690bbe0b7c3b681310d920a44425821f1cee3a241388c78843f01ac00187690bbe176c00781e505be079c3b6813111520fb4302821108160ee4450832f08c6062c7a4843108aa1f743e58ec7116501ae3b4917100d6120c0078003065e0bb410f86c505220f7c3648e771d12099473f421f87722284197811903160644209845b0fba1f7c7528787013e0d22035c00f0ed2000c0358567013e0a440b6888d016901ae3b48569001e000c450879700d6096424c406b8006003c1ef80db0ed215a414887970cd2199495c840502320cf2007c76900062284197809f0882087c2b485df1d2e07c40a188df036e003c03591710599087e2208003013e1da41d68387043e0b7c8b1809f0ed20e1c450821f092a053c1a7862107da0cbc207846307764a92207c3ed065e1b14250840f1c410fb6364832f0d8a04641f644a188260f0c1e4824117190eee23183bb1e91125630281e90422213ca6583f70d121d121c3c8a103e2068c039876a843f027c3b4832f070e159c244821f095e1a3439f438791421da404f834f00ea0cbc310861d09122134257829d0c7a0e1c023837d072d122600280fb072d0eb624488a10006110404f834f065e0bb404282870256125408c818b03220eb406d4495813e0214095832f0d8a0d1c73b448f985e35d415a8d8289131da42b3876905be22840018441013e0d3c042812b065e47dc1a38e7708c604647a483bb1c45118e35b86b916951106001832f0d8a0ca404f84410ed2176c0f8819b0346118c2418f630912123c6378c51061231d2247c48f1c9609dc728448f861e0c4473c448982560502241c0370ed1119e33684e50539118e0d18fdf0b52115c2b488fd0a0e1a7490c44579ec61052220c7690bb645c43b485db034610fe0a7838991420cbc08c818b0712064220ac41518ba31bc1538c50882b105472582dd1c75105618882b51cc5103e62382f91c3910360d18f6302d9101606d832f0d8a1b2408c8e8887db395c63c82f91ced0e5e09b821f29b90df603780f50a7e17d401081610b390d3e2498f6309e50d1e1a38e3d0586314a1a3c2f907d90cae0f881a302da0bce0a1920685e30e5c3a242ef85ca3082176c5670ed1064608e86bb03210466199832f02310b661d18c2085ab055c0ac8a9c859f30942028c22858b08b46cd426b9b1e0be4617425f9aea363c1418d82844335d46d282f71b1d051684e9085027d04ce1778de11bf20be461d410f86de187c1be826a820b118c0828d6b050635ea082c2f705823592076c7690e92025639c92f8802f0254041858f0d0210c400b409581da025408e800b0106041430a85c908fa03b404a811d0106163c31b8145299e14643c9880905b1041671780ed8106163c0768615086a014404394630a3103b6076808301a103b60418ca500a2021c28c858f021e120c2198eec812b020c076851901220d1c041858f0866103c04a83b9069d025607685190d721da404181330d02112415b87491bb6383c04a809f0e860bb4812927481db03b4041858f1142463430a40ed8106163c1e480ed194a038c22d87dd0fc21ee43ac825f090610cc7f786cb020a088494b425f9e5a03b602880830b1e0f2409986810c2a4f7c3ee87e10f721d64076848320524fbc110c705233218da076c0830b1e10d40998681081e03b407484151fdd05161a680830b1e18dc06d840d0b9104ce04189090b1d020e0418681026601443b48221023a097c2418f2d0c2a0b1428c91550b9205f41e282cf08723a943e5821901c640a40a2831c858b020c34083390266014412f84831e5a185421f8221071604743b483bf058a172435882f0858b020c340813300a21da41df82c484bf020c340825f0a32088408e82a507160b5439d906c85e3218476e42d582665164028425f8886097a167c8612749097e210813300a21da41ed846a844304cc02894590266014411091350905088604180630b92122430a8681078a088428c833908320bcc12f422187b604cc094c12900a1051638292cc8267021c28c8133028a088403182f1034a020c34083390b920ef41558615087e4f7412fc8611e29051609982f1034a021c0a242219e5a04ca0a2d3d1023904ce0438151022604cc30a8145044211a4233844103f6021c28c808300c6047435c888b20d6002412f8d5b05aa0b3a12fc083077e1a02110c483022604cc30a80870a32020c34083bf058a172412f8220858b0f8469d425f8e1622bc3e889aa844304140a94133890603a410b80870a32044c04186810eaa0efc099811d00c61724244824f268632742348c9e8267106476e82a525de2182041c08309060cac028825f0ea9020e099808302261d540488519079608842348d5f065a047479e8ee08443020c0898133012214641e583d51a75020e028843d07aa020c2de811c81070f543b482c5087a020c4b4851881071ae415b861508761cec1a680831bad))))) (q (q (q (ReplayFast.packedGroup 6 0x13429c8141026e11ec3a483e10bd1050618183511bd901363308291052a197c32d865d0d3a01341f08141066e000c2b3861b0c42138c0e18de5187e0ad45f881331be1070eab7807b1831050602683db07c20a4413f82950cbe1a7418e80e50bd20c0c6598c3b1bc214dc15a8dec809b0a4413f82950cbe196c34e81410e9211ec29b804c828304dc14880891a8104de09b82910c42353a09bc2910cba1a7419b4133a13e1792066ce5d056a319a054c6db026d022634e81630112069c054865b11a902a604481410d3a058c2a786610cbe196c32e86b90152491c8869241019a2b74189910d15ba003c04f946d02662e4c2ed815d01fa2eea066c301266d02a60798b5281130504007869d02c6198432f865b0cba516404480a90386033436d83031c2e381c5fd8de91c221874141849f1be903362a780bd001e076411e8203013e176c066423da98e25a2101c00302e61c5467441d9801e0a541ed83d507c204fc09e8173000602b42708ffb01bd070e47781408153003c34981c3010602a439c842300c60b9c00193c50bd60f6c97040a983b20fe421085eb01524f1423280031c5a45e41df867283b3003c22181d908d608b41f0800283b3003c23583b90341070e0078693084a123439c830303420ee4221956281130504a2c800f0d3a058c330865f0cb6070c0ec855b0c5e02242128877091a0bac00185e706be06c439c8d108387050434e81630a9e080c0e1862e8407107c0a0869d0cbe196c0ec8089045e000a044c00f0a9e018c04f80890e72213408d41d98282153c34e81c38e8e435c2a941418d3a058c17d86610cba1a4c0a0818f13b20144181905110ce1d6411e418f817a01420a0c16305f6288c0288303246a219c3ac872b0772025c1e4800314220d4c1ba939713b104de6f382831be5046e08d82830586314208dce3b05f2317208cc1050c420d8a029cfed23364264042404b8096181486588b300a5012e0ec9191001e159c829808d0bc9003e0c7832f02320ccc08d8b55083a1cc443087b90096003c89187050ed206e40e185e50ad2228459281410652028c5bd843b0a8e02dc85e813707ee038c17841f784c21caa0e1c76922e2050608c818f06660cbc194811b16aa2b7c5bd87c11775046e0c781190652228445e41198ed20cbc362811b22e2003c01b81410096064437981188283003c025822d04c238941488e78824f0b640938c1d05ee3092093c27103ed046e3b485d90096050414881c3050e09ec1498261023620d40938c1b05f235420e1c7690c42358a0a0c7690bb205041768261001e07dc7b18d87095a0b0c2cf8d7a82831da42ec82610096356414787690bb2098461241279aaa0a446c3404b831e003c199832f0ed20f341e5832900962cfc5b28b950ace05045c987c1158e18144b0826102c622a4036838480970ca400783c5079a063c199804b174e063c1998b7b05da0cbc5aa800f03721da45dd87c115be181476f9053024e17940b284a9085207e42a5907520d1012e3b481c30ace003c1e283cd0ed200dc1998261065e2d1c1018ad129422e9402581630d760e12101c333065e2d1c23c800e838711240e141f79ad60be41d141c3867e003c1dc832f0ed21c5c9b283af04f209a413d81c303b244cc08e41d98c0a05920e1c769083a1ae475786cb0dca1b8c2a782610bb24ff20c7c18f001e2284199832f03b2070c55081e5871608ba0e1c1d9031e003c1e688a103864dbc2198329153507660078ea7031e0cbc199838b001e05fc30681f703b2047400f93a5158e21843dc8813065216448a38abd15a21c1421d82a508920f443a2838d0fa507660c7832f071608bc00741c3a456003a0c7c1d90406070c0f2800f031e257c19986b90c1a07dc3b485c7065e2e4c362927710c2219c434880b0eb60e442b486c907d239da101c3330386106c0f2c18f0386003c199832f03b23a9c59f418f8386003c450832f031e007c578418f8386063c45081d903ca0ca457e41e58d72003c1e6843324cd076600f800e831f063c0e1c1c30ed206640a78f831dcd070e450832f03161da40cc814f001e13c408c418f801e2284199832f15e646bc5864167883e48b410141418d762e4a098c3471cbe31a415a8e4480d70ed41e04055888a01d48be8fe4801f003c3b48003013e0f6402a82df00d6177ca54813105da021413d85df29221124192867e82631da42ef809f02620f6403a81411d66159c03a832f02ce12bc1cb868d01ea063c1d9416780de070a0a0c32f0ed221342b3848880d7003c02a876905be000c04f83d91d76452c3d785f5029e05ac035856910960e240f78141122603d413d869d256a0c2a0a0c00307b2215c23383ab028101ae3b4809f02623aec8a585f506ae0cbc0358f63013647dc22b406b887e452a02ac76900aa4404007876900aa000c04f813100d6458c06d406b8ed2159c3b480030bbe003c02a870307b2027c1f68167049619b40f483ab053901563b4800f0006027c098884b00d6046402a85df0c421b241f68e7718f2092c1388e8880ab1da4001800f013e04c4035844907b23aec3fb81a300aa159c0b3c09f1ec60fb202ac09f0ed2068c425811917e215a482986c90e9e0cac0bb8e7718f2324c13d8287009237446df8e5700aa4e02098c5db0e5101ae3b4800301b60d143b4800f0006) (ReplayFast.packedGroup 6 0x44c04883ef000601e401c817b03821d5c1ea815a80e73f8c3158f9900e6326ca258ca2853f02f4089809107de178a14ec3cb078a19f2048c113017a02443648d4b0d9202f414e81a500fa03a4656429d817a021c14e821b80c6086a14ec0bd010e0a740898425007207e400186c9053e083466881bb19fe3fec9a1894b042637fa14fc0bd010e044c01c86f7064e504a14ec113084a4fa44aa8201012200e4a459443262a105a023c297053e011c8cd422788d2089a0e4c07902b607040e44257810e086e36486c50e72369a10ac6651f81080602785dd042907660ff81fd004105be73a8e45061239c2027c16f009d06a610d81d8809f06a404881a900a211f403183d72a760674a0981a5009e03a417d93650e7a1b2c12b82fd0f72210422941a988fa0f5c00786a707f245e2068c3d9005603420c7c2770622395207fc40718e5034606484770d3d03260158f0a818b000c062841f08460144a6880d10e0a0ee489140c580621adc10080510046037436280c50e8e325204bc53b0a7209f2018c03113d6025c50880c91446063c4ec80512302000c20f80cd0f4e286a064c0c9012e284407f89d9006227ac98982d88193286c1e180c881ff025c50880512322000c1e680c8812f025c51183c9019300c498189ea812f014404b80bd13b1025e028809714361064398886710164bfc15e8102812f014419c83bf017a4f2c4ec403181fe286c8e1810300622844064800300a2025c511803913b20f2c2e3829c81ff00c450880c900060ef419c8097144600e478789d8806303240018051012e288c01c89d9083e03340188a1a8193025c16b8a22812f01440648a1b1d86000c07f8a110576025c4ec40ff8192286c7618003202a06a400f81528193113c0648003237e03fc0a940c9886218e44ec843108a20dec028835301924dba04bd3c51422114404b937d05b30a8c4fc42d780a20b5c4fc844f237e0fbc4ec8ec31436054c211918101a228441dc852485af014422791bf07de27647618a1b02a60b5c51191810aae284216bc44f237e0fbc4ec8ec3143610c41e18446848707ec12142d39a16162473642a5808a04fa011c0510046040c0f289f7054a26e41a9811d08261cc49fc886d13e61f9c43f88a513e90a960f289f70046040c20983cd0e6221b43f392fd06ce2f3c4fa89f306fe277a0f2c023020607944ef8051054a0af44fa42a580a202f408e838b0f4e26e48c0863513e5079602880392386498c1c589f5137200c61e282d72245008e01889f7004627cc02880bd230204740f289b8846300ac33f403180a2114411889df1d4e26e41a98031023908c611889f3054a104c02882bb023a08bc4dc42a59d8603fc4fa4231804601441188353003e26e2011c2a51372008c11842a58796171c02880bd29a215ec08e42318462047214ec57b29a109ee21c9286847b05f411694568437086c11a83091bf5086e6ef82651bc500b68c8802c83b33784701834b05ee14e46fc41c39ebe0ea416941ab814a30520a0d3791dd1033e007813f019e04f40f5867b026f01bc0f7411b80da4e82085c02b211103463a39362819b086c02840cb88420f6c8928247298e402416f40898236033203ec039065a013a01ac0350f3e01f203ac2dd058e0a9c60c8d4509fa34f202ec00f025a045a02dc00f027d00ae015865d1b6901560078d408057032c0158621011219746c5402b8cba196c34e80890cbe03440158293050201547068d3d1a4a0a9c69f8f2f0a6e016c6a440558cba00ac1498e06809b0b343a2402b8d3a013432f81c3019603442b3861f0e8e1a74026865f0cb618c40158bf1082a14dc02a81f100060174609807b019206ac9b282fe80ab3d3ca65402b8d3a197432d865f0cc2013406580d100aa187c11e85390a6e14c403a802b0216050402d813680eb09ec03a82cd17b61fbc3a2414199420c446044137853a305a085cd43194e09ec02d8d2e80ab159c30f8747021608f429c85370a62350c13d8335205219045f687ef00aa4b42085c10b062205046a585390a6e09ec0ec8c7b00b630c2085c5670c3e08b4175800302a605046018f4f03e1034634e865d01120b9a065c69d009a022432f865b0cba0a94065805105da0b640688e0108860a4c0d281371122013c07482f1021607c4280871885e3213c3a2854319790b6617680cb00a20a9417840d181a20b641498dd285e3022434e80f7065a018c22f8df885db0bb4065c2a5009a198432e869d001e1d2422195630b7a0bc41ba869501950bc639c804d001e558c32d865d0d3a3a8c0b98e7f216e027c1888c7885cf0c0c73842a5809a1d2422182f1001e558c2de860705ce0bc439c865b17e21a742f085e9213e027c15242f185ce0bb634e856a85cf1d2404482e70cba3804196873885cf022432d865d1ced0b7e19690e885b3386c70f831118890b361fb90e6854b196c32e8e6b216e0ad463c429d862234a2143cdcb056a30ca12cce071bea0a9c6f4423d8406308c45182b51af1080e1fa831105ba35920ecccb5197e32e414983111815070e6ab8c1b06223542015c02b1b2905060a081c318a60a9c62f41c385ba0c4471e41419c9a399415a8c7080c301842524137826e38fc62582dd1c6904de09b8311056a396209bcc57054e318a066c0cd1c85013614880891a820a4414a865f0d3a)) (q (ReplayFast.packedGroup 6 0xa4c07b40998c620a44149849703e5019e0968226809f001c05280990925001e13281a7000e0a0c147812d014a023c04c804f01a60dba027c53104a600840ff87ef07e5001e13281a7025a0a0c003804f0b5207b41ef9412809f04b4003804f07be19aa027c12d014a02640f6876703fe16942988296805b034c7a74007853a15c42d1800703c2029402784ab005a093c37d8f1100cd00b609681e10609001e14e85a30ae6027c12d8099011e07540528537009e14e4010812d000e1d1447f802c853b0784047812d053a17d449b429d814a04b429881ff052f09cc1b7402d880248dc016932702ed0a0e13280a5050304b41b14265814a00ac34f8683019204b414a82931bda009c38f8d52834f02940d3812d01ca029408741a7825a069a127c36b0d9108d611a8265049d08d614082b9046a38e2140ce41054e396a127c275058e0c2471a4095812a34f428f8d46842b1a0c00241eb8a0e03da0d3c19d000a17f448e419d800a03244b2416f82de0d6413282f71c99039e00280c90f55006609680e7033a0064140828281cf0064140812d02da07840ea824f206204b47834019803206740d3812d0032039c81883f2834f0064073812d03da08540ce81970a0a0d6a0cec919014a00120cbc5a90609039e0d38215025a029414a810e803304b414b91f327fa0a5c7a8803f242a47cc336812d03e60ee40f5819d032e092400c869309ca16ac3628705052202e41f092bf0ea6039c205872510a6216c75587e7179e23ca14bc12d02da0a0e32d891926a61a7a140c0491ea102b63e680ad027909fe6b48d790506361213ac2751c7e38dc1608e4884eb09d472c82af1cdd09d614182f71cc100062c98000805b00b40004273a0820002025c04b000102ae055800082330464000410f821e0002134c3830001097637e800084b70d4c00042579fba000200cc0190001095637c800081430284000424f84ba0002124c33b000108e61988000846743f4000422b857600020ccc1990001089e456800084370924000420392c200020ebc239000100de01b8000839f22a400041c9914600020e1d4d1000106d623880008357539400041a9a1ba00020d3d0fb0001069687f800082f3443400041678eda00020b1d0530001056e1bc800082a34044000413b9ed20002096c5db000104a62ec800081f3177c00040f18e8e0002076c563000103ae314800081cb188c00040d78c420002069c61f0001031e30e8000817b186c00040b38c0a0002058c0b11aee0a9c6b340b1857208d46b2409b813e07aa04ac00f0226345c6a08d3d183247546924091807e0212041c0150e2901f62b3800080e3445400040638d6e2c8a028c6270001011e4198000806b25040004025800210ac88a401785f6058c01840138a16026a008c7ff0001002e05e80018022000403e805110ee056a000c179001606e400083e303ad000600581b902f205440bc800b0372110c00b801308460004041807d00a2003c0fc80d32a061df412d86471e8611fc30b80e51046009409d813f014617a40a281a8804b004c00581b9000201f4028800f004a24bc2df8925014604b42f4845f1965009629b8926802f020c00581b903621d5c00581790161004e03e8051001e182a008c0172266002e001807d00a2002c03e86c50e720044028800f0025004603e80510006003c800821b000500060128011006a09fc000807d00a2003c2218062806b03e4008c02504fe04a4000c0250d0a0004002c02b0d3d0006002807d00a2003c000848507ae10f423586ab004a09d4023868504d2345c35e87cd04e602dc0e1881f0d9237a40088dd9188200d46fa4001804a09fc03e80510e9209d402381b90d0a003c1bb8c431bb600043b28f4b1c2e01c46f5881f1c1254e438f8e1880e301f4028800f200a0adc04a4005804a0a04342802b0d3e01f40288091001e110c77c827f0d8600140758f468023059c00b40058022001403881aa812302440764063aac60542012c02500fa014406387490056028c84480c9125d011e03e809f00a1009603e8051001e011c0ad8025084a0a2c246860a804b056c02380f1004a018c1ed8150804b005c0128693016601f4028800f0d7210dc06b823281670f6c1f080b2804b0f6c01240f180fa014400786d70c91011e0ad804701e21b12023c07d00a2003c023829682f303e40adc749018d04a63a4838e81f301f4807805081ef080c6118d79056a35a2023c66100fa014400780f701f2110c235842104aa011c1db81a309fe08c207cc0f701db01f4076805081ef03c43a492af034d03c603e8128818f01f402880af801e353a048c07d01f1021e82b803f801e00fc152408388b201f607b808300fa0244221863e80fb01f400b4083815e000a03ed3f9010e1aa42e980af0baa018c2f7927300fa020a058c29d049d02be04380f7015e01f603e9412815f06e4043865301e101f605e807c812301f486e90bf00821814089842503f200b4063919107de43ec0b080b1045611a423085db2082013c84e8917015e1d9c01081f100d20a4c08c407d865a095a039c113007201e405e809107de000c03d829f02b605e40d28227036a07240a1883d010e105c03e81b106f603a403941798122044c1f7803902f206c415e83db017a073c00142bd853e044c04883ef0392000a0adc29f017a) (q (ReplayFast.packedGroup 6 0x20c446812680df077403740878512035c05e85310a6e021a044cda505ca360a043c73f025e0da2016c0a5010e126c027806f005a001c034901b109a4bdc043849b009e027c1758152810f021c064809f00de16c41118152810f00b40378245023101be04f802d011201bc043408981ae03e409690590192005c0a2408781f200b408c80f9013e005c01681e701f204b407f406b85a6399a016c09f005a04b40278233093621f2016c0a5010e0f640358087014a034401683d903da0d8c7608f06810f00b40a980a5210a021c1f583b506c5021e075873f0a6e088a016c0a5005a021c29b83b50e7d021e052806700de041a016c0a5005a01bc12f40678192042c39f402d811e0294426810e802700b400980f9013203c42398067010e03dc149810f0209021e033809901e211cc00980f9010e0a4c0698106810f021c00980f900ce034c18c40878026019c07880f901030014341848e80cf004c125801301f2022404c80f100ce050c3648131010e0ff40404087802603e4044809901e2019c0a186c9026211bc20180819ec607a4043808082871084103413180de004a044c01301f206e404440ff81ae355482c83b5126a361a07bc131042a049a044c24b00de0224041409987ba1b240b0895a810336846bf82e5185d004e009822680cf0fe4186401380ce004c09d853705260294842836280cf0f8404040138026026403383d71d4212140f982f303e1019e0e18013005a4ae407882690921004e078806702da51040094099805a003c1f78067013206ac07682690bf605b405a8469095207cc0f881430092222c0bb81b712721b0204cc099005a019c446816d01a714dc09d4099805a019c05a801304ba034c2bc84911ec607cc1eb92b90499019e0e1822701da0322016c12d005a03fc0ce83e101ee039c2d280050132516c12c402d81fe00b4033804f09360a02033d08509ee019a016c02d07ba504c01683dd041105862348db4805b04b40f981f1033605842fa81ff01fe52a4016804c82c304b40f881f30d9203fc7b18197002500b6a54840d005a004a07fc0ed00cd028600780a100b9012e025815280e302cc03e8f6301fe01c4482820f1bfe08a20afc2550076371ca7b822482b7037ca6c8f5682af01f42f2859f213a02120a6c07d20c200a4336816c828f2aec97e8abc824b26244ea40759a7e01d46a14083810604920a2c12d02a6077411b408381060b0c1388d7a8273107c0e941259aee0bbc6c3411785f20bdc63b411398aa09c472a410f9b1e369417b82711aea139c617410d82ae2a7207fc0450092059a07dd1e3010d02fe18a8ca4810730941608c1e810303c4239405780fa003c1ec918880a701a424f901a8053028c014800f183100a607c807d001e00a41db8057001e01f409e817302ea051c8f480b302f2014a02bc02901f2000c03e800f198e071c69d828b022d00a6041800f1a2e195c014800f00fa04f408981390a8634fc02b80810eca3c8c7a58f910d760c6c08b84f91a7902c667681bb198d02a64278f6303290226001812d1119021e05e8fff0a62251a041c00f1a8d01be27d908480bb0174008c07d00210176087807d042a02c202dc2cf03c20c3c13b8d68809b03fc0c78e7d061e393a01fcd83007e0abc1728c54807f31dc15a8e54801b01e44a982710b59002606b800902b600ac086400981ae0024006810501ae004601f8492801b035c043800901ae003400780a91a81003600680c9009a03d4008800901ae016c001800701120494146829502560dd40418ce880b7027c00780d7028a016c04280c9017e04ac026934901bd0026063800f00122f6c84c40218a36000a004c00d002203d407d80c701ae003c00385ff24aa07340108009009a037c02e813e809b031ca4382108043031c2ff80fb02d1003607d80c701ae00342fe85ff028e0f9c2a2400d802203d406380d7001e001c010803b241e078c0069099029a045a010cf6301ea03ec02d862b0082008406f81fd02c242642f28085019220e2008c0f501f6031c06b8007047e0134010806f00223d8c0a3909902630214002945b026105360648f8a8023001c06b80fb00de013400880f5004208fc063800f02be05bc33681350a8a02142fe905b029a091c14583ff0b7a060a0b7c7810bc9057e00380d700de013411f80c7001e07a4249815f059a08c4042909924aa1d120afc28b02b7035c0078007022101be007812505d20a3408b404d801e00241b0401181f608fc07a80c701ae003c003802102964264008806f0192415c05f8247009902fe784813080df035c007815f01090046007812505d20a343368104800f47cc008800701ae24640028104803340fc78c8084802324640088017000e031c06b8be900324ad435f86631b15006603781ca8023001400380c701ae003c5ed8011027a0d0c24f80be802303ec0e54007a3ea40248f9816f000e000c8f9822d002200646c8830f1845006600c853123e6056c139900900d24954131415b97c62fb41848bee803347cc1b14007a3e60d8c00391f3046a0062003d1f30936001c047815a803305b40d3801900d2056e48c84ae821f043c0ad424f907a3e3a11ac23503c30784167423581ae0b3c13b830f002107866c883111ad5067e04d819e834f08d413a40f7a0ae13f402481f2816302c413f40998132) (ReplayFast.packedGroup 6 0x34e1e180d281bf10d405b8cb681b702dc06d8435196e002406d843508a2096c4e883c901a5036e00480b708a2096c05e800908a2096c01880d307924b5c4e840d38012104c8908030817b002405b803108661adc9148193139502ee2538152815f00dc0a940a98392359a053c2ab04ce0c8418b4029801200a202ec3c500b9028e004867080ab160c02a409f8606087a04ac41f045d02460378674811b01bc74b408b80de03ea041c083273d02260949376810301bc994407f81e245a203ec01300a101c6004801304b501a6225810880c309041f290cc80bb0d9403f405980120f1c0928030807b002401e402780121adc0138ad110fe054c030886d0e59009e013805d0d6e002421c84750e5a054c4308ea500b1017600486b700b9009e0048aa12a76054c7618ad100de009a030c06f0f3601845508ec315a2009e35b870b0b76009c6cb90311b25018600486b724fe4c645688abd005e017606e86c50532322202cc05902f6086407180e9043a2af202cc06f006e00340738261000e367202bc34d0d9203c46da40558012340c1af818110f205fc9188a9e80a703b49fe4051801200c410d8add27f22e4c3df814f00de19d40378261060601366c8812b1b2d011e070941f01d5011621080ba808702b4086403d807a029a01dc045055100a6094804680330f3422d87e10eb200462e881f6801f40a455e4009815e00a4007807d00aa04f4080813f00860144004808d1142015c0158011036220f47f181af0296056c22481fd029217dc02686c90d460162008c00900521a6c015800f00fa015409f813d00a2015c0088449003203940cf892d0bf605cc4f28543067e0fc494a4019889200ac03e8051001213bc27c801900a60f4484987371d260afa008c00f00fa015409f805700060044020809e8023003c03e8055027a0404004808d00521a6c7a3802b027e03d402880570006037c24c801109de067c0b9824700761ab42e8800f00fa047c09f403b80fa017401d8d8480bb015c2e8800280230024007808d00fa015409e80f5005200ac24c8051027e037c080869b1e8e004400c8053048e00ee02a807d001e0252014c00f00fa015409e810101ea04fc02180510012023401d802900ba3d1c7948631030a024424c405d801e01f409e80f5027e014402e83d124d20acc06f405d801201f4028800f027e04f407a803b0202015c001817300a605340c386c505c60b441cc82a08053003c03e813d020204fc004808d1142015c0d8883d1fc606bc0a5815b07420e9c2fb839503fa0134014856480ab028c0044043801201f4094808880770024007829b008600ec0a640538012015c0b98029033d0146004800f011a01f4059817902c605943628028809b0b44824403ba58e037a010c85f00c1004603e805480130084057803b011607f402e80c70022014c004403b804202bc02e80c7002201f40ff80f50a2e014c2a440218022017402b807d001e00840fc80b3026a04f2010c011001e01f409e854300ba008400481a48043003c03e8021027e017402b80c702ae01a2010c011001e01f409e805d00420734063803a804301f4008800f00ba04fc02b823f13ca008201dc07d002201747af8068805b045c089401180ba0044085807d1fb60024028401180fa0044082400d805a003401d828f1a9d00ee0dc808100d202bc026800d00e200ec276810680e301c4681402d801a00b40014081801a0a4c6a74069801a00b400180af001a013468180eb04be08840348295204601c66b181bd19a90136842800d809a01bc038800d01023692006c04d001a02f403785b50d2602a401f8bc9026502a618781c880e33d8c001806b86ba340a006c04d00d630bc349830f04e2391c037800c80d701ac63b8d2b04d63152035cd8f00d634ac17c8d7480d70be4026806f022600360018f6300190136035804d01a639f40388c7305ca02a473340d380d6034c06d83fb04ee0b7473440db81520132069c06b009a01c62bc824c80d701ac02e80d301ce054c03880c91d0d034e035805d1a06161c073815280d7017410a80e702a6032403540d18026000a042c06f010605b2038c58b0b0a344a023c06f02be011c037815f01ae113c118842f039e0212023c04700e202cc0fc909f04fa042c01f40c5818a274a067c05d049e054c11180c901320d8a058c6ef02a102b60ac815d146502860a78198813f02c460c409b9b22365436e8d84813301bc2f2408f8a76089a043d3bd203101d619681b4809f01bc03a804f2a4501d60ed802c809f015c037808702a6013c24d808f1a82140c03a408f80ae00dc00b408780de350c05282ea81070754016405780de01f404f808302da19b402e800f0f9a02d490a80a123a6015c088408380de027c007807d00ba02b409e87cd010e026c0208083026e17d2041c06f00ba003c3e680870136023c0a7807d013e033c05b801301b6020c356872d10d61d741028ac701fa2b7a041c06f00fa027c02e80870136003c3e68041027a1b240f785430105023e037805d00fa022611c82490f6603aa043c07d00de028402e800f0f9a027c09e862b07be24b4364883519b6381c2bb8de8810701f40078e010f8e3842037c0f901060854695806f01ee035c247408381060224096853701ae021a044c08301ae01bc07c8089185d020e07c806f025a)))) (q (q (ReplayFast.packedGroup 6 0x28400380630e5a219c4058b231dce1604054804a8027001c00085d1226655145508b0d16460f2c0ac86f1003e028c243806d0026012a008c007079a2402000c0150022153c1158163005203a400086c51e5a017c6a3801f1e91004600a8011005203a400080b30456090c36480d70d8a007c7a48e768023005401a8015037204140e780190022016a00cc029013100568998001023a205c8998001002a028c56e4015a26604749d288690eb61ae4372933d2266174408e82b1078a2b440618ac7274a21a43ba886710160dfc074942500b20252008c44f04610006aa280152266000456e85d10d6e1cb443387590032006c06a85f715a20f1401b801080372b7435b872d10ce202c2c084090252338c8048ce080332b7435b872d10ce202c051814f0b02121c20480ab0d26442200ac0e90046006c01286c9201217dc0bd85c7000206e40a780e7107e00541e68782802b44cc56e801901da0052012c01b000206e4012842707a20cfc9db86c6804b171c00081b9226636d46cb86b301ae028c1364023804a000465281b9202a0e6c05e8f810e4606cc01186c9048e270c14780b88047008c213824728fd008e0dc8022804b06e480a839b089e009411880990926016a012c1b9000240543918ca5036605240a5839b017a3e0422781fb01da038c16580250d9251d47ea89c3247a02fc3cb80c72a4100960dc902700470f8c17a8d5e802704a407680ab03ae0a5470f400f802630ba003c007001e008c015858300e2085c01e804d004a0172026c17f03321b2467f403d8056053c030402b816600aa018c0b3040500ae101804a8047001c010c0710005003e0038071000603ec0038071042e08b403d8033042a003c2c1817f0042004c08184fd019e020467a4021801a040c61740139842035c611400f845a00cc01580fb000e12440098021001e0fdc118402180f61fcc010817d087208f40579338802708546c18215006235da007c0050d0a003c69680d71a5d003e00286851b920014342821500e202cc0068065050d001e03e8013000e008c074822d00660324085807b01f6183475380f70276003a011c0ed042e03a40bf8ea7004606e407880571b1e340c05181b106e62b2a011cadd01461adc45a4007806e004c03e8217045a01ec0038033021600143428023020230ba011c07b045a03ec0dc80230322032c02b832d120e041c0b98ab91f1a037c606403384c201346d2401981f6006404f8adc800f03ec0dc807b045a09840338023000e064401e804d02164d940a380af01761dbc3b98ea50ff209ec019806d15a901361308d9101ae043201ec2610dae113419080a7046200f4612401380fa004c026844d000600dc037826104620c0c6c8404d80fa004c02680ed01a203a436b90290e0228f403785bb013654e46cb404d81d20bac001801784c201bc02640138006004c3808abd00a203a406987931d562b7400b93fb158d014601b801304c2014400b864f019903be19f80ef08921c5c15689030761043613080fb1b0d019e0338da480fb1c04899800301b201f2084c07b01f63082043c08718450406149829508e501960328100810b215c04240db8826036a083c6b70e29009e1ef926e802f009c00b4087822a005a004c009010d0416004815e8207002412740c18182005a039c073002d0406004814081ff3ddc00b40fd801207d207dc2fb002d01ee03d801681f300240e240f7a48a005a07ac48b002d03ae00481ac81d300240a940e7801205c2072d447002d038e95f801681c300249a140df80124d7a06ed187002d036e87c801681b348c400b40d3a632005a066d27b002d03169398016817b00247e940bb8242005a057c0e9002d028e2ac8016812b048c00b405f80120cd202ec0a302cd00c606b8d788047001c6c480d71b25005e01180f1002e117400480230026000c0e180170e2e040c2e38705001603c40f2956f0d8a03740618c95019a071200bc009004603c47b386cb03861c140058013000600c406283c500ba098400b822d0d6e017a02ec0090046004c00580c5000600dc08181810012070c382800b0026000c02e80c48047002401183030b7602ba011c009004600c405e89d50f4621a440188671016034c0048023017a025450680af0012008c01889d504161e8a04ac00901da008c04a89c100de00c405e89d50f46219c40580a50122053c0b581ef1dce02ea04ac009004600c405e89d50f4621a440188671016034c0048037012a040a05ec0090062008c35b80b304b6000c05e872d10ce21a4405880301a6080c08194291dce028450640d3801200c435b8017023502f62da81ab045902a624380ab00d9027e036822d0151008e0048023000600c4a9e955e80bf16dc37040238012008c761805f1e5a23d202fc0090046034ca9d81030012008c761805f10ce202c01880bd08224bfc04f82411416053c04840bd8012008c761845104b600c444489d280470024228825b0062008c3fe89ca804700240188865004602f4aaf886d0fce554c7ad80d901b626849d594211415036e00480312abe21b43f38f5b13c24eac4ff40d9854600240e88a00817b0024228825b016e036405e8cb70012114412d89cb1d86038206cc00908a2096c06e80db084e501406c80df067e0f4c9e18fd105c1037e00480df086a114412d80e193a6) (ReplayFast.packedGroup 5 0x6c4078806a801f03b42a7800d0b6a002403d800e801b001c0058001000a06a400481b9037e004407585d1001a03d4643400d802200342e88009000a002c0df81b9000206a4075832301c2021a006c001000a06a400581b9002200240df80eb17b6003407280e11296084a006c007000200140d4801101f9002e00586c9000a0024006864d1856071c668400d87aa0002005c0010016470ca18906b03f600140dc8421079e055419f8ea10d8201a41238393254d002e00080151d4200340058000802b0034000801500170f5400580051991002e003800b00010056000800508420f3c0aa833f003100361dc8015001a0cfc0008421000a41ec00cd3d704de251200ac0011d42003600383cb000200140d4801e800b000407881b9000a05cc004800d000100160048001000a00360398c2e800b001400680e900020f3c0dc93bd1eaa50c402a400d802a0db400084211d3a00140dc93bd1fc600644f2800c8033000424e8009111e11741968696802b00042108e9d000a06e403b93bd13ca3f8c006c007001203d40c586c518fa301c0e08c90800b006400a8ec1058a01ec004945b000a00b4635803f0116003200cc015058a000421081b900323a7400d80c9000a1a144a287f50019006e0ef85a1001900661ed8000802b00240dc8015107e075a00ac009002a01240eb401583720062004c009004600c400a8009004602740dc8f810033530404440158012008c09480150126000400c81b90036108402289a307b60dd47a282850039008e00c802319a2001c000801500320024049809d03b2008c012800b80160b52012c421008a0f6c47c83ff01e20e02011c001001600640dc802302e6020c210834106e203c4221828508d9008e00081b907b6002c0b9401b800e00040d480150ba200640dc804319c5006600c8009003654e437794710155006e0008019016210f43648421003654d41e780f104f211b200dc00100321b2421080b10dde00541d290b9073e4a9a00cc1c300010026000800b000e08b400a80190372002400d83b900660014146945b06ea007e8998a9c8037001c11680150032000400d8a9d07b60c7c019401b845a01e409c4019800e06e40048015069a0f2c05686c919ba0a541308ce4802b0004835803906aa004e02b807500fe03c401c86c51e9203e464a4011800204ec047906a800355140038013000217448998aa11646018c0fc80a30e5a219c40580150772004419f870700323b9c2be804b0be203fc0778af28033001c00080151646018c39688690eea028c0099133154210a40a781c7041a02dc04a4015800e0004031801322662a842e881a10d26)) (q (ReplayFast.packedGroup 4 0x1afc003873701d216ec97b400f80020024002804f001e224411d400f800a00040018009000e013c31d92b90d7e1cdc22780ed060e095c08884e501c634f40208188800f002402380048007000476180048003000400140058002001c002800f149e01c4550806f01822c8c051841f019a14bc3498261090e03b4949400f800200840008007001e004c06d86cb002a2a6c7a98705082603341308a33014a49dc434880310c2204c34980a30d6e01bc076805302da02d407484870936149c2f685f10022163200ac001000e003c2098013019a49dc43687e704c21a4c51980dd09b63e5c470811d153a0ee454f80ed01220cfc04291048027001c0078aa480231b6439092aa801f000400180070022031406c888701e62c4400986d72052113401792b90c763d0476c800f09021afc21682db07860944a6a80b7004d004e06c839c80230804484800f800e036458d400d85d6005a005c00b014a329480a8723252e150c0c680b503d607bc01d804901c60a44046400b801203ec1818d84801300040378002800b0344000c00b000200140d481b9001a003c8359431001204a41cd80bd0002004c0074009801a0264000800f286200342cf807b20d6002413080fb012e09f40858c64801f0034004800f002204a408440118016001400480010372) (q (ReplayFast.packedGroup 1 0x40028009194a113c00180078e8a14ec0054003800203a400680010012003c05280030d260a440d1814f01d216ec1648ee68007000c004863b2572) (ReplayFast.packedGroup 0 0x3000a54ec0004003800a0024000844f194a000c38280068007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32716 : (runProg 6 (evenMask 217) (s32716,get4 s32716 0) p32716).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1.H2 := by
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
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
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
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
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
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
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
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
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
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
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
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
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4477 := (m.poolC true [26, 37] [16] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [12] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6537 := (m.poolC false [33, 39] [12] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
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
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h16 h24 h42 h56 h60 h62 h64 h80 h84 h102 h103 h106 h120 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u46 := (R u62 (R u45 (R u42 Z2335 42) 45) 62)
  have u111 := (R u127 (R u109 (R u103 Z2422 103) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u58 := (R u62 (R u60 (R u42 Z2958 42) 60) 62)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s32716 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3674,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z671,Z4814,Z671,Z671⟩,⟨(R u93 Z1490 93),Z6538,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2326 109),(R (R Z7664 u24 24) u58 58),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R Z164 u20 20),Z3984,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z1025 84),(R Z4993 u102 102),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6935 u16 16) u80 80),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2603 113),(R Z7826 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u103 Z336 103),Z4152,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R Z1173 u24 24),Z5224,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1862,(R (R Z7305 u16 16) u80 80),Z1862,Z1862⟩,(R (R Z2997 u106 106) u126 126)⟩,⟨⟨Z522,Z4496,Z522,Z522⟩,⟨Z1369,Z5545,Z1369,Z1369⟩,⟨(R (R (R u42 Z2162 42) u46 46) u58 58),(R (R Z7459 u16 16) u80 80),(R (R (R u42 Z2162 42) u46 46) u58 58),(R (R (R u42 Z2162 42) u46 46) u58 58)⟩,Z3434⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3737,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z750,Z4849,Z750,Z750⟩,⟨(R u93 Z1527 93),(R (R Z6785 u16 16) u80 80),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2478,Z7707,Z2478,Z2478⟩⟩,⟨⟨Z185,Z4030,Z185,Z185⟩,⟨(R u84 Z1041 84),Z5062,(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨(R Z1788 u39 39),(R (R Z7072 u16 16) u80 80),(R Z1788 u39 39),(R Z1788 u39 39)⟩,(R u49 Z2682 49)⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z4207,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R u84 Z1228 84),Z5258,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z1937,(R (R Z7409 u16 16) u80 80),Z1937,Z1937⟩,(R u60 Z3072 60)⟩,⟨⟨Z551,Z4571,Z551,Z551⟩,⟨Z1400,Z5638,Z1400,Z1400⟩,⟨Z2225,(R (R (R Z7476 u16 16) u58 58) u80 80),Z2225,Z2225⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3826,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z906 u20 20),(R Z4912 u102 102),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u93 Z1582 93),(R (R Z6826 u24 24) u58 58),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2514 113),Z7742,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z262,Z4075,Z262,Z262⟩,⟨(R Z1117 u24 24),(R Z5106 u102 102),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1826,(R Z7164 u58 58),Z1826,Z1826⟩,(R (R Z2782 u120 120) u126 126)⟩,⟨⟨(R u1 Z408 1),Z4330,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1286 93),(R Z5434 u102 102),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u103 Z2019 103),(R (R (R Z7426 u16 16) u24 24) u80 80),(R u103 Z2019 103),(R u103 Z2019 103)⟩,(R u127 (R (R Z3260 u111 111) u125 125) 127)⟩,⟨⟨Z573,Z4740,Z573,Z573⟩,⟨Z1419,(R Z5756 u102 102),Z1419,Z1419⟩,⟨(R u60 Z2248 60),(R Z7571 u24 24),(R u60 Z2248 60),(R u60 Z2248 60)⟩,Z3563⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3873,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z959 u20 20),(R Z4957 u102 102),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1641,(R Z6855 u64 64),Z1641,Z1641⟩,⟨(R u113 Z2552 113),Z7776,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z299 u102 102),Z4130,(R Z299 u102 102),(R Z299 u102 102)⟩,⟨Z1140,Z5143,Z1140,Z1140⟩,⟨Z1845,Z7273,Z1845,Z1845⟩,(R (R u56 Z2861 56) u64 64)⟩,⟨⟨Z486,Z4422,Z486,Z486⟩,⟨Z1343,Z5494,Z1343,Z1343⟩,⟨(R u56 Z2050 56),(R (R Z7442 u16 16) u80 80),(R u56 Z2050 56),(R u56 Z2050 56)⟩,Z3341⟩,⟨⟨Z605,Z4770,Z605,Z605⟩,⟨(R u84 Z1456 84),(R (R Z6309 u16 16) u80 80),(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R (R Z2289 u106 106) u124 124),(R Z7645 u24 24),(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3708,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z695 u16 16) u46 46),Z4821,(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,⟨(R (R u93 Z1499 93) u125 125),(R (R Z6733 u16 16) u80 80),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u45 Z2383 45),(R (R Z7672 u24 24) u64 64),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z172,Z3998,Z172,Z172⟩,⟨(R u84 Z1029 84),(R Z5003 u102 102),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R u42 Z1723 42),(R (R Z6941 u16 16) u80 80),(R u42 Z1723 42),(R u42 Z1723 42)⟩,⟨(R u113 Z2613 113),(R Z7834 u58 58),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z343,Z4166,Z343,Z343⟩,⟨Z1183,Z5230,Z1183,Z1183⟩,⟨Z1867,Z7345,Z1867,Z1867⟩,(R u60 Z3008 60)⟩,⟨⟨Z533,(R Z4519 u102 102),Z533,Z533⟩,⟨Z1380,Z5572,Z1380,Z1380⟩,⟨Z2199,(R (R Z7463 u16 16) u80 80),Z2199,Z2199⟩,Z3454⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3760,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z774 u80 80) u111 111),(R Z4859 u102 102),(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨(R u93 Z1532 93),(R (R Z6789 u16 16) u80 80),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R (R Z2486 u80 80) u111 111),(R Z7717 u64 64),(R (R Z2486 u80 80) u111 111),(R (R Z2486 u80 80) u111 111)⟩⟩,⟨⟨(R u1 Z195 1),Z4051,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u29 Z1057 29),Z5068,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u103 Z1798 103),(R (R Z7076 u16 16) u80 80),(R u103 Z1798 103),(R u103 Z1798 103)⟩,(R u113 Z2720 113)⟩,⟨⟨Z383,Z4216,Z383,Z383⟩,⟨(R u84 Z1233 84),(R Z5268 u102 102),(R u84 Z1233 84),(R u84 Z1233 84)⟩,⟨(R Z1946 u46 46),(R (R Z7413 u16 16) u80 80),(R Z1946 u46 46),(R Z1946 u46 46)⟩,(R (R u60 Z3077 60) u64 64)⟩,⟨⟨Z557,(R Z4600 u102 102),Z557,Z557⟩,⟨Z1404,Z5658,Z1404,Z1404⟩,⟨Z2235,(R (R Z7481 u16 16) u80 80),Z2235,Z2235⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3830,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z921 84),Z4923,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u127 (R u93 Z1592 93) 127),Z6839,(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u113 Z2518 113),Z7748,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z275,Z4083,Z275,Z275⟩,⟨(R Z1121 u24 24),Z5117,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1830,(R (R Z7191 u16 16) u80 80),Z1830,Z1830⟩,(R (R (R Z2786 u102 102) u120 120) u126 126)⟩,⟨⟨(R u65 Z446 65),Z4349,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1299 93),Z5444,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R (R u103 Z2027 103) u111 111),(R (R (R Z7430 u16 16) u24 24) u80 80),(R (R u103 Z2027 103) u111 111),(R (R u103 Z2027 103) u111 111)⟩,(R (R (R Z3316 u120 120) u124 124) u126 126)⟩,⟨⟨Z580,Z4746,Z580,Z580⟩,⟨(R u60 Z1426 60),(R Z6026 u64 64),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u60 (R u42 Z2254 42) 60),(R Z7596 u64 64),(R u60 (R u42 Z2254 42) 60),(R u60 (R u42 Z2254 42) 60)⟩,Z3570⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3877,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u84 Z970 84),Z4967,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1650,(R Z6860 u58 58),Z1650,Z1650⟩,⟨(R u113 Z2556 113),(R Z7786 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z308,Z4136,Z308,Z308⟩,⟨Z1144,(R Z5159 u102 102),Z1144,Z1144⟩,⟨Z1849,(R Z7284 u58 58),Z1849,Z1849⟩,(R (R u56 (R Z2866 u24 24) 56) u64 64)⟩,⟨⟨Z497,(R Z4434 u102 102),Z497,Z497⟩,⟨Z1349,Z5515,Z1349,Z1349⟩,⟨Z2074,(R (R Z7446 u16 16) u80 80),Z2074,Z2074⟩,Z3359⟩,⟨⟨(R Z612 u80 80),Z4774,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1470 29),(R (R Z6318 u16 16) u80 80),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R (R Z2294 u106 106) u124 124),(R (R Z7649 u24 24) u58 58),(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3715,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z720 u80 80),(R Z4829 u102 102),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1503 29),Z6771,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R (R Z2456 u46 46) u64 64),(R (R Z7682 u24 24) u58 58),(R (R Z2456 u46 46) u64 64),(R (R Z2456 u46 46) u64 64)⟩⟩,⟨⟨Z176,Z4011,Z176,Z176⟩,⟨(R u84 Z1033 84),Z5016,(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨(R (R Z1759 u102 102) u106 106),Z6987,(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨(R u113 Z2617 113),(R (R Z7852 u58 58) u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z347,Z4171,Z347,Z347⟩,⟨Z1190,(R Z5238 u102 102),Z1190,Z1190⟩,⟨Z1871,Z7378,Z1871,Z1871⟩,Z3041⟩,⟨⟨Z542,Z4534,Z542,Z542⟩,⟨Z1384,Z5598,Z1384,Z1384⟩,⟨Z2212,(R (R Z7468 u16 16) u80 80),Z2212,Z2212⟩,Z3460⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3764,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4889,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1554 29),(R Z6815 u58 58),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2506 113),(R Z7730 u58 58),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u65 Z227 65),Z4056,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1082 93),Z5091,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1818,(R (R (R Z7081 u16 16) u64 64) u80 80),Z1818,Z1818⟩,(R u62 Z2742 62)⟩,⟨⟨Z395,Z4231,Z395,Z395⟩,⟨Z1241,Z5298,Z1241,Z1241⟩,⟨(R u103 Z2004 103),(R (R Z7418 u16 16) u80 80),(R u103 Z2004 103),(R u103 Z2004 103)⟩,(R (R u62 (R (R (R Z3181 u46 46) u58 58) u61 61) 62) u64 64)⟩,⟨⟨Z561,Z4675,Z561,Z561⟩,⟨Z1409,(R Z5675 u102 102),Z1409,Z1409⟩,⟨(R Z2240 u111 111),(R (R (R Z7485 u16 16) u64 64) u80 80),(R Z2240 u111 111),(R Z2240 u111 111)⟩,Z3527⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3858,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z926,Z4927,Z926,Z926⟩,⟨Z1606,Z6843,Z1606,Z1606⟩,⟨(R u49 Z2525 49),Z7754,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z285,(R Z4088 u102 102),Z285,Z285⟩,⟨Z1131,Z5127,Z1131,Z1131⟩,⟨Z1834,(R (R (R Z7199 u16 16) u58 58) u80 80),Z1834,Z1834⟩,(R u127 (R u103 Z2827 103) 127)⟩,⟨⟨Z462,Z4370,Z462,Z462⟩,⟨Z1315,Z5454,Z1315,Z1315⟩,⟨(R u56 Z2042 56),(R (R Z7434 u16 16) u80 80),(R u56 Z2042 56),(R u56 Z2042 56)⟩,Z3320⟩,⟨⟨(R Z590 u16 16),Z4755,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u84 Z1441 84),(R (R Z6110 u16 16) u80 80),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u60 (R u42 Z2258 42) 60),(R Z7624 u58 58),(R u60 (R u42 Z2258 42) 60),(R u60 (R u42 Z2258 42) 60)⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3974,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u84 Z1017 84),Z4973,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R Z1656 u80 80),(R Z6866 u58 58),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u49 Z2576 49),(R Z7800 u58 58),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z328,Z4142,Z328,Z328⟩,⟨Z1148,Z5209,Z1148,Z1148⟩,⟨Z1854,(R (R Z7297 u16 16) u80 80),Z1854,Z1854⟩,(R u113 Z2928 113)⟩,⟨⟨(R Z507 u106 106),Z4450,(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1355,(R Z5523 u102 102),Z1355,Z1355⟩,⟨(R u109 Z2121 109),(R (R (R Z7450 u16 16) u58 58) u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z3393⟩,⟨⟨(R Z616 u80 80),Z4799,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u29 Z1475 29),(R (R Z6330 u16 16) u80 80),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2306 45),(R Z7655 u24 24),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3722,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z745 u16 16),Z4839,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u62 (R u29 Z1507 29) 62),(R (R (R Z6781 u16 16) u24 24) u80 80),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R (R (R Z2461 u16 16) u46 46) u64 64),(R (R Z7687 u24 24) u64 64),(R (R (R Z2461 u16 16) u46 46) u64 64),(R (R (R Z2461 u16 16) u46 46) u64 64)⟩⟩,⟨⟨(R u84 Z181 84),(R Z4016 u102 102),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u84 Z1037 84),Z5058,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨(R (R Z1763 u102 102) u106 106),(R (R Z7068 u16 16) u80 80),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,(R u60 (R u56 Z2645 56) 60)⟩,⟨⟨Z360,Z4198,Z360,Z360⟩,⟨Z1197,Z5248,Z1197,Z1197⟩,⟨Z1925,(R (R Z7400 u16 16) u80 80),Z1925,Z1925⟩,(R Z3049 u124 124)⟩,⟨⟨Z546,(R Z4556 u102 102),Z546,Z546⟩,⟨Z1391,(R Z5608 u102 102),Z1391,Z1391⟩,⟨Z2218,(R (R Z7472 u16 16) u80 80),Z2218,Z2218⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3774,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4908,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1565 29),(R Z6821 u24 24),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2510 113),Z7735,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z251,Z4067,Z251,Z251⟩,⟨Z1101,Z5102,Z1101,Z1101⟩,⟨Z1822,(R Z7134 u58 58),Z1822,Z1822⟩,(R u62 (R u56 Z2749 56) 62)⟩,⟨⟨Z402,Z4318,Z402,Z402⟩,⟨(R u29 Z1255 29),Z5425,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u103 Z2010 103),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u103 Z2010 103),(R u103 Z2010 103)⟩,(R u127 Z3244 127)⟩,⟨⟨Z565,Z4736,Z565,Z565⟩,⟨Z1413,Z5712,Z1413,Z1413⟩,⟨(R u42 Z2244 42),(R (R Z7509 u24 24) u58 58),(R u42 Z2244 42),(R u42 Z2244 42)⟩,Z3536⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3863,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z953,Z4952,Z953,Z953⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z6849,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2532 49),Z7769,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z295 u102 102),Z4104,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1135,Z5133,Z1135,Z1135⟩,⟨Z1838,(R Z7231 u24 24),Z1838,Z1838⟩,(R u56 Z2841 56)⟩,⟨⟨(R u42 Z475 42),(R Z4388 u102 102),(R u42 Z475 42),(R u42 Z475 42)⟩,⟨(R Z1330 u58 58),(R Z5464 u102 102),(R Z1330 u58 58),(R Z1330 u58 58)⟩,⟨(R u56 Z2046 56),(R (R Z7438 u16 16) u80 80),(R u56 Z2046 56),(R u56 Z2046 56)⟩,Z3333⟩,⟨⟨Z595,(R Z4759 u102 102),Z595,Z595⟩,⟨(R u84 Z1447 84),(R (R Z6298 u16 16) u80 80),(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨Z2273,(R (R Z7640 u24 24) u58 58),Z2273,Z2273⟩,Z3596⟩⟩,⟨⟨⟨Z141,Z3979,Z141,Z141⟩,⟨(R u84 Z1021 84),(R Z4982 u102 102),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6875 u58 58),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2589 49),Z7818,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z332,Z4147,Z332,Z332⟩,⟨(R Z1169 u24 24),Z5216,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1858,(R (R Z7301 u16 16) u80 80),Z1858,Z1858⟩,(R Z2942 u125 125)⟩,⟨⟨(R Z511 u106 106),Z4475,(R Z511 u106 106),(R Z511 u106 106)⟩,⟨Z1359,(R Z5533 u102 102),Z1359,Z1359⟩,⟨(R (R (R u42 Z2157 42) u46 46) u58 58),(R (R Z7454 u16 16) u80 80),(R (R (R u42 Z2157 42) u46 46) u58 58),(R (R (R u42 Z2157 42) u46 46) u58 58)⟩,Z3422⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4804 u102 102),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1485 93),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2315 109),(R Z7660 u24 24),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3675,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z692 u16 16),Z4815,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1491 93),(R Z6558 u58 58),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R (R (R u109 Z2328 109) u111 111) u125 125),(R Z7667 u24 24),(R (R (R u109 Z2328 109) u111 111) u125 125),(R (R (R u109 Z2328 109) u111 111) u125 125)⟩⟩,⟨⟨(R Z165 u20 20),Z3990,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u84 Z1026 84),Z4996,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z6936 u16 16) u80 80),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2604 113),(R Z7830 u58 58),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z340,(R Z4154 u102 102),Z340,Z340⟩,⟨Z1177,Z5225,Z1177,Z1177⟩,⟨Z1863,(R (R (R Z7306 u16 16) u64 64) u80 80),Z1863,Z1863⟩,(R (R (R Z2998 u106 106) u124 124) u126 126)⟩,⟨⟨Z524,Z4514,Z524,Z524⟩,⟨Z1370,Z5546,Z1370,Z1370⟩,⟨Z2189,(R (R (R Z7460 u16 16) u64 64) u80 80),Z2189,Z2189⟩,Z3437⟩⟩,⟨⟨⟨Z35,Z3756,Z35,Z35⟩,⟨(R Z771 u80 80),(R Z4850 u102 102),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1528 93),(R (R Z6786 u16 16) u80 80),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R (R Z2483 u80 80) u111 111),(R Z7709 u58 58),(R (R Z2483 u80 80) u111 111),(R (R Z2483 u80 80) u111 111)⟩⟩,⟨⟨(R u84 Z186 84),Z4031,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1042,Z5063,Z1042,Z1042⟩,⟨Z1789,(R (R Z7073 u16 16) u80 80),Z1789,Z1789⟩,(R u49 Z2694 49)⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z4210,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1229,(R Z5259 u102 102),Z1229,Z1229⟩,⟨Z1940,(R (R (R Z7410 u16 16) u64 64) u80 80),Z1940,Z1940⟩,(R (R u60 (R Z3073 u58 58) 60) u64 64)⟩,⟨⟨Z554,Z4572,Z554,Z554⟩,⟨Z1401,Z5653,Z1401,Z1401⟩,⟨Z2229,(R (R Z7477 u16 16) u80 80),Z2229,Z2229⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3827,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z907 u20 20),Z4915,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u127 (R u93 Z1583 93) 127),(R (R Z6828 u24 24) u64 64),(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u113 Z2515 113),Z7743,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z263,Z4077,Z263,Z263⟩,⟨(R Z1118 u24 24),Z5109,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1827,(R (R Z7173 u16 16) u80 80),Z1827,Z1827⟩,(R (R Z2783 u102 102) u120 120)⟩,⟨⟨(R u65 Z434 65),(R Z4334 u102 102),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1287 93),Z5437,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u103 Z2022 103),(R (R (R Z7427 u16 16) u24 24) u80 80),(R u103 Z2022 103),(R u103 Z2022 103)⟩,(R u127 (R (R Z3261 u111 111) u125 125) 127)⟩,⟨⟨Z574,Z4741,Z574,Z574⟩,⟨(R u60 Z1420 60),Z5774,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2249,(R Z7573 u24 24),Z2249,Z2249⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3874,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z960 u20 20),Z4960,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1643,Z6856,Z1643,Z1643⟩,⟨(R u113 Z2553 113),Z7777,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z300,Z4132,Z300,Z300⟩,⟨Z1141,(R Z5148 u102 102),Z1141,Z1141⟩,⟨Z1846,(R Z7275 u58 58),Z1846,Z1846⟩,(R (R u56 (R Z2862 u24 24) 56) u64 64)⟩,⟨⟨Z488,Z4425,Z488,Z488⟩,⟨Z1344,Z5509,Z1344,Z1344⟩,⟨(R u103 Z2061 103),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u103 Z2061 103),(R u103 Z2061 103)⟩,Z3351⟩,⟨⟨Z606,Z4771,Z606,Z606⟩,⟨(R Z1462 u124 124),(R (R Z6310 u16 16) u80 80),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R (R Z2291 u106 106) u124 124),(R Z7646 u24 24),(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3710,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z714,Z4826,Z714,Z714⟩,⟨Z1500,(R Z6745 u58 58),Z1500,Z1500⟩,⟨(R u45 Z2386 45),(R Z7674 u24 24),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R u84 Z173 84),Z4002,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R u84 Z1030 84),Z5006,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R u42 Z1729 42),(R (R (R Z6943 u16 16) u58 58) u80 80),(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨(R u113 Z2614 113),(R Z7840 u58 58),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u103 Z344 103),Z4167,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1184,Z5235,Z1184,Z1184⟩,⟨Z1868,(R Z7369 u64 64),Z1868,Z1868⟩,(R u60 Z3009 60)⟩,⟨⟨Z536,Z4530,Z536,Z536⟩,⟨Z1381,Z5587,Z1381,Z1381⟩,⟨Z2209,(R (R (R Z7465 u16 16) u58 58) u80 80),Z2209,Z2209⟩,Z3455⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3761,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4863,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1534 93),(R (R (R Z6790 u16 16) u58 58) u80 80),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2490 49),(R Z7720 u58 58),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u1 Z207 1),Z4052,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u93 Z1070 93),Z5088,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u103 Z1808 103),(R (R Z7077 u16 16) u80 80),(R u103 Z1808 103),(R u103 Z1808 103)⟩,(R Z2731 u125 125)⟩,⟨⟨Z385,(R Z4218 u102 102),Z385,Z385⟩,⟨Z1235,Z5272,Z1235,Z1235⟩,⟨(R Z1948 u46 46),(R (R Z7414 u16 16) u80 80),(R Z1948 u46 46),(R Z1948 u46 46)⟩,(R (R u60 (R Z3078 u58 58) 60) u64 64)⟩,⟨⟨Z558,(R Z4602 u102 102),Z558,Z558⟩,⟨Z1406,(R Z5663 u102 102),Z1406,Z1406⟩,⟨(R Z2236 u111 111),(R (R (R Z7482 u16 16) u64 64) u80 80),(R Z2236 u111 111),(R Z2236 u111 111)⟩,Z3503⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3831,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z922 84),Z4924,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u93 Z1593 93),Z6840,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2519 113),Z7749,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z276,Z4084,Z276,Z276⟩,⟨Z1122,(R Z5118 u102 102),Z1122,Z1122⟩,⟨Z1831,(R (R Z7195 u16 16) u80 80),Z1831,Z1831⟩,Z2787⟩,⟨⟨(R u65 Z447 65),Z4350,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1304,(R Z5445 u102 102),Z1304,Z1304⟩,⟨(R (R u103 Z2028 103) u111 111),(R (R (R (R Z7431 u16 16) u24 24) u58 58) u80 80),(R (R u103 Z2028 103) u111 111),(R (R u103 Z2028 103) u111 111)⟩,Z3317⟩,⟨⟨Z581,Z4751,Z581,Z581⟩,⟨(R u60 Z1429 60),(R (R Z6042 u16 16) u80 80),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u42 Z2255 42),(R Z7604 u64 64),(R u42 Z2255 42),(R u42 Z2255 42)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3878,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z979,Z4968,Z979,Z979⟩,⟨(R Z1653 u80 80),(R Z6862 u64 64),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u113 Z2557 113),(R Z7788 u58 58),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z314,Z4138,Z314,Z314⟩,⟨Z1145,(R Z5160 u102 102),Z1145,Z1145⟩,⟨Z1850,(R Z7286 u64 64),Z1850,Z1850⟩,Z2893⟩,⟨⟨Z499,(R Z4436 u102 102),Z499,Z499⟩,⟨Z1352,Z5516,Z1352,Z1352⟩,⟨(R (R Z2082 u102 102) u120 120),(R (R Z7447 u16 16) u80 80),(R (R Z2082 u102 102) u120 120),(R (R Z2082 u102 102) u120 120)⟩,Z3372⟩,⟨⟨(R Z613 u80 80),(R Z4775 u102 102),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u29 Z1471 29),(R (R Z6321 u16 16) u80 80),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2302 45),(R (R Z7651 u24 24) u64 64),(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3716,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z721 u80 80),Z4832,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u62 (R u29 Z1504 29) 62),Z6774,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R (R Z2457 u16 16) u46 46),(R (R Z7684 u24 24) u64 64),(R (R Z2457 u16 16) u46 46),(R (R Z2457 u16 16) u46 46)⟩⟩,⟨⟨(R u84 Z177 84),Z4012,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u84 Z1034 84),(R Z5023 u102 102),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨(R (R Z1760 u102 102) u106 106),(R Z7028 u58 58),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,Z2628⟩,⟨⟨Z353,Z4172,Z353,Z353⟩,⟨Z1193,Z5241,Z1193,Z1193⟩,⟨(R u45 Z1879 45),(R Z7382 u64 64),(R u45 Z1879 45),(R u45 Z1879 45)⟩,(R u127 Z3042 127)⟩,⟨⟨Z543,Z4535,Z543,Z543⟩,⟨Z1385,(R Z5599 u102 102),Z1385,Z1385⟩,⟨Z2213,(R (R Z7469 u16 16) u80 80),Z2213,Z2213⟩,Z3462⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3765,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4904,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1555 29),(R Z6817 u64 64),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2507 113),(R (R Z7731 u58 58) u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u65 Z232 65),Z4062,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1083 93),(R Z5093 u102 102),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1819,(R Z7111 u24 24),Z1819,Z1819⟩,Z2744⟩,⟨⟨Z398,Z4232,Z398,Z398⟩,⟨(R u84 Z1244 84),Z5418,(R u84 Z1244 84),(R u84 Z1244 84)⟩,⟨(R u103 Z2006 103),(R (R Z7419 u16 16) u80 80),(R u103 Z2006 103),(R u103 Z2006 103)⟩,(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64)⟩,⟨⟨Z562,Z4676,Z562,Z562⟩,⟨Z1410,Z5693,Z1410,Z1410⟩,⟨(R Z2241 u111 111),(R (R (R Z7486 u16 16) u58 58) u80 80),(R Z2241 u111 111),(R Z2241 u111 111)⟩,Z3528⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3859,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z927,(R Z4928 u102 102),Z927,Z927⟩,⟨(R (R Z1627 u16 16) u24 24),(R Z6845 u58 58),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u49 Z2526 49),(R Z7756 u58 58),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z287,Z4099,Z287,Z287⟩,⟨Z1132,Z5128,Z1132,Z1132⟩,⟨Z1835,(R (R Z7200 u16 16) u80 80),Z1835,Z1835⟩,(R u103 Z2829 103)⟩,⟨⟨(R u42 Z469 42),Z4374,(R u42 Z469 42),(R u42 Z469 42)⟩,⟨Z1318,(R Z5455 u102 102),Z1318,Z1318⟩,⟨Z2043,(R (R Z7435 u16 16) u80 80),Z2043,Z2043⟩,Z3325⟩,⟨⟨(R Z591 u16 16),Z4756,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1442,(R (R Z6174 u16 16) u80 80),Z1442,Z1442⟩,⟨(R u60 Z2259 60),(R Z7635 u24 24),(R u60 Z2259 60),(R u60 Z2259 60)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3975,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u84 Z1018 84),Z4974,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R Z1657 u80 80),(R Z6868 u64 64),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u49 Z2578 49),Z7803,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z329,Z4143,Z329,Z329⟩,⟨Z1160,Z5211,Z1160,Z1160⟩,⟨Z1855,(R (R Z7298 u16 16) u80 80),Z1855,Z1855⟩,(R u113 Z2933 113)⟩,⟨⟨(R Z508 u106 106),Z4451,(R Z508 u106 106),(R Z508 u106 106)⟩,⟨Z1356,Z5526,Z1356,Z1356⟩,⟨(R u109 Z2122 109),(R (R Z7451 u16 16) u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3394⟩,⟨⟨(R Z617 u80 80),Z4800,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u29 Z1477 29),(R (R (R Z6338 u16 16) u58 58) u80 80),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2308 45),(R Z7656 u24 24),(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3724,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z746 u16 16),(R Z4840 u102 102),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1508 29),(R (R Z6782 u16 16) u80 80),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2472,Z7689,Z2472,Z2472⟩⟩,⟨⟨Z182,Z4027,Z182,Z182⟩,⟨(R u84 Z1038 84),Z5059,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1765,(R (R Z7069 u16 16) u80 80),Z1765,Z1765⟩,(R u84 Z2664 84)⟩,⟨⟨Z366,Z4202,Z366,Z366⟩,⟨Z1198,(R Z5249 u102 102),Z1198,Z1198⟩,⟨Z1930,(R (R Z7403 u16 16) u80 80),Z1930,Z1930⟩,(R u60 Z3060 60)⟩,⟨⟨Z547,Z4567,Z547,Z547⟩,⟨Z1394,Z5612,Z1394,Z1394⟩,⟨Z2219,(R (R (R Z7473 u16 16) u64 64) u80 80),Z2219,Z2219⟩,Z3467⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3821,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z883,Z4909,Z883,Z883⟩,⟨(R u29 Z1567 29),(R Z6822 u24 24),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2511 113),Z7736,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z255,Z4070,Z255,Z255⟩,⟨Z1102,Z5103,Z1102,Z1102⟩,⟨Z1823,Z7146,Z1823,Z1823⟩,(R u56 Z2750 56)⟩,⟨⟨(R Z403 u80 80),Z4322,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨(R u29 Z1266 29),Z5426,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u103 Z2013 103),(R (R (R Z7423 u16 16) u24 24) u80 80),(R u103 Z2013 103),(R u103 Z2013 103)⟩,(R u127 Z3246 127)⟩,⟨⟨Z567,Z4737,Z567,Z567⟩,⟨Z1414,(R Z5719 u102 102),Z1414,Z1414⟩,⟨(R u60 (R u42 Z2245 42) 60),(R (R Z7511 u24 24) u64 64),(R u60 (R u42 Z2245 42) 60),(R u60 (R u42 Z2245 42) 60)⟩,Z3538⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3864,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z954,Z4953,Z954,Z954⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z6850,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2549 113),Z7770,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z296 u102 102),Z4122,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1136,Z5138,Z1136,Z1136⟩,⟨Z1839,(R (R Z7235 u24 24) u58 58),Z1839,Z1839⟩,(R u56 Z2843 56)⟩,⟨⟨(R u42 Z477 42),Z4402,(R u42 Z477 42),(R u42 Z477 42)⟩,⟨(R Z1333 u58 58),Z5468,(R Z1333 u58 58),(R Z1333 u58 58)⟩,⟨(R u56 Z2047 56),(R (R Z7439 u16 16) u80 80),(R u56 Z2047 56),(R u56 Z2047 56)⟩,Z3335⟩,⟨⟨Z599,Z4762,Z599,Z599⟩,⟨(R u84 Z1450 84),(R (R (R Z6302 u16 16) u24 24) u80 80),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨Z2275,(R (R Z7642 u24 24) u64 64),Z2275,Z2275⟩,Z3613⟩⟩,⟨⟨⟨Z159,Z3980,Z159,Z159⟩,⟨(R u84 Z1022 84),Z4985,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6878 u58 58),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2590 49),(R Z7820 u58 58),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u103 Z333 103),Z4148,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨(R Z1170 u24 24),Z5217,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1859,(R (R Z7302 u16 16) u80 80),Z1859,Z1859⟩,(R (R (R Z2993 u106 106) u124 124) u126 126)⟩,⟨⟨Z512,(R Z4477 u102 102),Z512,Z512⟩,⟨Z1360,Z5536,Z1360,Z1360⟩,⟨(R (R u42 Z2158 42) u46 46),(R (R Z7455 u16 16) u80 80),(R (R u42 Z2158 42) u46 46),(R (R u42 Z2158 42) u46 46)⟩,Z3427⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4807,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1486 93),(R (R Z6482 u24 24) u58 58),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2317 109),(R Z7661 u24 24),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3677,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z693 u16 16) u46 46),(R Z4817 u102 102),(R (R Z693 u16 16) u46 46),(R (R Z693 u16 16) u46 46)⟩,⟨(R u93 Z1493 93),(R Z6650 u64 64),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2359 109),(R Z7669 u24 24),(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨(R Z166 u20 20),Z3991,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u84 Z1027 84),Z4997,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6938 u16 16) u80 80),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2605 113),(R (R Z7831 u58 58) u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u103 Z341 103),(R Z4155 u102 102),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1180,(R Z5226 u102 102),Z1180,Z1180⟩,⟨Z1865,(R Z7332 u24 24),Z1865,Z1865⟩,Z2999⟩,⟨⟨Z529,Z4515,Z529,Z529⟩,⟨Z1374,(R Z5553 u102 102),Z1374,Z1374⟩,⟨Z2197,(R (R Z7461 u16 16) u80 80),Z2197,Z2197⟩,Z3451⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3758,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z772 u80 80) u111 111),Z4853,(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨(R u93 Z1529 93),(R (R Z6787 u16 16) u80 80),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R (R Z2484 u80 80) u111 111),Z7713,(R (R Z2484 u80 80) u111 111),(R (R Z2484 u80 80) u111 111)⟩⟩,⟨⟨(R u84 Z187 84),Z4032,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u29 Z1044 29),(R Z5064 u102 102),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1791 u39 39),(R (R Z7074 u16 16) u80 80),(R Z1791 u39 39),(R Z1791 u39 39)⟩,(R u113 Z2708 113)⟩,⟨⟨Z380,Z4211,Z380,Z380⟩,⟨Z1230,Z5262,Z1230,Z1230⟩,⟨Z1943,(R (R (R Z7411 u16 16) u24 24) u80 80),Z1943,Z1943⟩,(R (R u60 (R Z3074 u58 58) 60) u64 64)⟩,⟨⟨Z555,(R Z4598 u102 102),Z555,Z555⟩,⟨Z1402,(R Z5654 u102 102),Z1402,Z1402⟩,⟨Z2230,(R (R (R Z7478 u16 16) u64 64) u80 80),Z2230,Z2230⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3828,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z908,Z4916,Z908,Z908⟩,⟨(R u93 Z1590 93),Z6831,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2516 113),(R Z7745 u58 58),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z267,Z4078,Z267,Z267⟩,⟨(R Z1119 u24 24),Z5110,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1828,(R Z7176 u24 24),Z1828,Z1828⟩,(R (R (R Z2784 u102 102) u120 120) u126 126)⟩,⟨⟨(R u65 Z440 65),(R Z4336 u102 102),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1292 93),Z5438,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R (R u103 Z2024 103) u111 111),(R (R (R Z7428 u16 16) u24 24) u80 80),(R (R u103 Z2024 103) u111 111),(R (R u103 Z2024 103) u111 111)⟩,(R u127 (R (R Z3263 u111 111) u125 125) 127)⟩,⟨⟨Z575,(R Z4742 u102 102),Z575,Z575⟩,⟨(R u60 Z1423 60),(R Z5802 u102 102),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u60 Z2250 60),(R (R Z7575 u24 24) u58 58),(R u60 Z2250 60),(R u60 Z2250 60)⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3875,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u84 Z967 84),Z4961,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1645,Z6857,Z1645,Z1645⟩,⟨(R u113 Z2554 113),(R Z7779 u58 58),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z302,Z4134,Z302,Z302⟩,⟨Z1142,Z5151,Z1142,Z1142⟩,⟨Z1847,(R Z7280 u58 58),Z1847,Z1847⟩,(R (R u56 (R Z2864 u24 24) 56) u64 64)⟩,⟨⟨Z491,Z4426,Z491,Z491⟩,⟨Z1345,Z5510,Z1345,Z1345⟩,⟨(R u103 Z2063 103),(R (R Z7444 u16 16) u80 80),(R u103 Z2063 103),(R u103 Z2063 103)⟩,Z3352⟩,⟨⟨Z607,Z4772,Z607,Z607⟩,⟨(R u29 Z1468 29),(R (R Z6313 u16 16) u80 80),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R (R Z2292 u106 106) u124 124),(R Z7647 u24 24),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3712,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z718 u80 80),Z4827,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1501 29),(R (R Z6749 u16 16) u80 80),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2395 45),(R (R Z7679 u24 24) u58 58),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z174,Z4006,Z174,Z174⟩,⟨(R u84 Z1031 84),Z5007,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1735,(R (R Z6944 u16 16) u80 80),Z1735,Z1735⟩,⟨(R u113 Z2615 113),(R (R Z7841 u58 58) u64 64),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u103 Z345 103),Z4168,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1186,Z5236,Z1186,Z1186⟩,⟨Z1869,Z7370,Z1869,Z1869⟩,(R u127 Z3037 127)⟩,⟨⟨Z539,Z4531,Z539,Z539⟩,⟨Z1382,Z5592,Z1382,Z1382⟩,⟨Z2210,(R (R Z7466 u16 16) u80 80),Z2210,Z2210⟩,Z3456⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3762,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4870 u102 102),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1552 u126 126),(R (R Z6791 u16 16) u80 80),(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u49 Z2497 49),(R Z7724 u58 58),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R u65 Z221 65),Z4054,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1076 93),Z5089,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u103 Z1809 103),(R (R (R Z7079 u16 16) u58 58) u80 80),(R u103 Z1809 103),(R u103 Z1809 103)⟩,Z2734⟩,⟨⟨Z386,(R Z4219 u102 102),Z386,Z386⟩,⟨(R u84 Z1238 84),(R Z5279 u102 102),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R Z1949 u46 46),(R (R Z7415 u16 16) u80 80),(R Z1949 u46 46),(R Z1949 u46 46)⟩,(R (R u62 (R (R (R Z3179 u46 46) u58 58) u61 61) 62) u64 64)⟩,⟨⟨Z559,(R Z4603 u102 102),Z559,Z559⟩,⟨Z1407,Z5667,Z1407,Z1407⟩,⟨(R Z2237 u111 111),(R (R (R Z7483 u16 16) u58 58) u80 80),(R Z2237 u111 111),(R Z2237 u111 111)⟩,Z3505⟩⟩,⟨⟨⟨Z87,Z3841,Z87,Z87⟩,⟨(R u84 Z923 84),Z4925,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u127 (R u93 Z1594 93) 127),Z6841,(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u113 Z2521 113),(R Z7751 u58 58),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z281,(R Z4086 u102 102),Z281,Z281⟩,⟨Z1124,Z5121,Z1124,Z1124⟩,⟨Z1832,(R (R Z7196 u16 16) u80 80),Z1832,Z1832⟩,(R u56 Z2791 56)⟩,⟨⟨Z455,Z4351,Z455,Z455⟩,⟨Z1307,Z5448,Z1307,Z1307⟩,⟨(R (R u103 Z2029 103) u111 111),(R (R (R Z7432 u16 16) u24 24) u80 80),(R (R u103 Z2029 103) u111 111),(R (R u103 Z2029 103) u111 111)⟩,Z3318⟩,⟨⟨Z585,Z4753,Z585,Z585⟩,⟨(R u60 Z1432 60),Z6062,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u60 (R u42 Z2256 42) 60),Z7606,(R u60 (R u42 Z2256 42) 60),(R u60 (R u42 Z2256 42) 60)⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3879,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z988,Z4969,Z988,Z988⟩,⟨Z1654,Z6863,Z1654,Z1654⟩,⟨(R u113 Z2558 113),(R Z7796 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z317,Z4139,Z317,Z317⟩,⟨Z1146,Z5178,Z1146,Z1146⟩,⟨Z1851,(R (R (R Z7295 u16 16) u24 24) u80 80),Z1851,Z1851⟩,(R (R Z2916 u58 58) u61 61)⟩,⟨⟨Z502,Z4446,Z502,Z502⟩,⟨Z1353,Z5521,Z1353,Z1353⟩,⟨Z2083,(R (R Z7448 u16 16) u80 80),Z2083,Z2083⟩,Z3385⟩,⟨⟨(R Z614 u80 80),Z4778,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u29 Z1473 29),(R (R Z6322 u16 16) u80 80),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2303 45),(R Z7653 u24 24),(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3718,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z722,Z4833,Z722,Z722⟩,⟨(R u29 Z1505 29),(R (R Z6779 u16 16) u80 80),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R (R (R Z2458 u16 16) u46 46) u64 64),(R (R Z7685 u24 24) u58 58),(R (R (R Z2458 u16 16) u46 46) u64 64),(R (R (R Z2458 u16 16) u46 46) u64 64)⟩⟩,⟨⟨Z178,(R Z4014 u102 102),Z178,Z178⟩,⟨(R u84 Z1035 84),(R Z5024 u102 102),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R Z1761 u102 102),(R Z7030 u64 64),(R Z1761 u102 102),(R Z1761 u102 102)⟩,(R u60 (R u56 Z2633 56) 60)⟩,⟨⟨Z354,Z4194,Z354,Z354⟩,⟨Z1195,Z5242,Z1195,Z1195⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z7387 u64 64),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,(R u127 Z3043 127)⟩,⟨⟨Z544,Z4536,Z544,Z544⟩,⟨Z1388,Z5602,Z1388,Z1388⟩,⟨Z2214,(R (R Z7470 u16 16) u80 80),Z2214,Z2214⟩,Z3463⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3767,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4906,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1556 29),(R Z6819 u24 24),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2508 113),Z7733,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z244,Z4063,Z244,Z244⟩,⟨Z1091,Z5096,Z1091,Z1091⟩,⟨Z1820,(R (R Z7115 u24 24) u58 58),Z1820,Z1820⟩,(R u62 (R u56 Z2745 56) 62)⟩,⟨⟨(R Z400 u80 80),Z4235,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R Z1251 u120 120),Z5420,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R u103 Z2007 103),(R (R (R Z7420 u16 16) u58 58) u80 80),(R u103 Z2007 103),(R u103 Z2007 103)⟩,(R u62 (R (R (R Z3183 u46 46) u58 58) u61 61) 62)⟩,⟨⟨Z563,Z4733,Z563,Z563⟩,⟨Z1411,(R Z5708 u102 102),Z1411,Z1411⟩,⟨Z2242,(R (R (R (R Z7487 u16 16) u58 58) u64 64) u80 80),Z2242,Z2242⟩,Z3531⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3860,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z934,Z4931,Z934,Z934⟩,⟨(R (R Z1628 u24 24) u64 64),(R Z6847 u64 64),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u49 Z2528 49),(R Z7758 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z290,Z4101,Z290,Z290⟩,⟨Z1133,(R Z5129 u102 102),Z1133,Z1133⟩,⟨Z1836,(R (R (R Z7201 u16 16) u64 64) u80 80),Z1836,Z1836⟩,(R u127 (R u103 Z2830 103) 127)⟩,⟨⟨Z471,Z4378,Z471,Z471⟩,⟨Z1321,Z5458,Z1321,Z1321⟩,⟨(R u56 Z2044 56),(R (R Z7436 u16 16) u80 80),(R u56 Z2044 56),(R u56 Z2044 56)⟩,Z3328⟩,⟨⟨Z593,Z4757,Z593,Z593⟩,⟨(R u84 Z1444 84),(R (R Z6234 u16 16) u80 80),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u60 Z2261 60),(R Z7636 u24 24),(R u60 Z2261 60),(R u60 Z2261 60)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3976,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u84 Z1019 84),Z4979,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R Z1658 u80 80),Z6869,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u49 Z2579 49),(R Z7805 u58 58),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u103 Z330 103),Z4144,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1165,Z5212,Z1165,Z1165⟩,⟨Z1856,(R (R Z7299 u16 16) u80 80),Z1856,Z1856⟩,(R u113 Z2934 113)⟩,⟨⟨(R Z509 u106 106),Z4452,(R Z509 u106 106),(R Z509 u106 106)⟩,⟨Z1357,Z5527,Z1357,Z1357⟩,⟨(R Z2133 u106 106),(R (R (R Z7452 u16 16) u64 64) u80 80),(R Z2133 u106 106),(R Z2133 u106 106)⟩,Z3395⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4801,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R (R u29 Z1483 29) u61 61),(R (R Z6341 u16 16) u80 80),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R (R (R u45 Z2312 45) u46 46) u61 61),(R (R Z7657 u24 24) u58 58),(R (R (R u45 Z2312 45) u46 46) u61 61),(R (R (R u45 Z2312 45) u46 46) u61 61)⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3733,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z747 u16 16),Z4843,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u62 (R u29 Z1509 29) 62),(R (R Z6783 u16 16) u80 80),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨Z2473,Z7692,Z2473,Z2473⟩⟩,⟨⟨(R u84 Z183 84),Z4028,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u84 Z1039 84),Z5060,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R Z1786 u39 39),(R (R (R Z7070 u16 16) u24 24) u80 80),(R Z1786 u39 39),(R Z1786 u39 39)⟩,(R u84 Z2670 84)⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z4203,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1199,Z5252,Z1199,Z1199⟩,⟨Z1931,(R (R Z7404 u16 16) u80 80),Z1931,Z1931⟩,(R u60 Z3061 60)⟩,⟨⟨Z548,Z4568,Z548,Z548⟩,⟨Z1395,(R Z5619 u102 102),Z1395,Z1395⟩,⟨Z2223,(R (R Z7474 u16 16) u80 80),Z2223,Z2223⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3823,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z904 u20 20),Z4910,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u93 Z1580 93),(R Z6823 u24 24),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2512 113),(R Z7738 u58 58),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z260,Z4071,Z260,Z260⟩,⟨Z1113,Z5104,Z1113,Z1113⟩,⟨Z1824,(R Z7149 u58 58),Z1824,Z1824⟩,(R u62 Z2754 62)⟩,⟨⟨(R Z404 u80 80),Z4326,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R u29 Z1267 29),Z5431,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u103 Z2015 103),(R (R (R Z7424 u16 16) u24 24) u80 80),(R u103 Z2015 103),(R u103 Z2015 103)⟩,(R u127 Z3255 127)⟩,⟨⟨Z568,Z4738,Z568,Z568⟩,⟨Z1416,(R Z5720 u102 102),Z1416,Z1416⟩,⟨(R u42 Z2246 42),(R Z7551 u64 64),(R u42 Z2246 42),(R u42 Z2246 42)⟩,Z3540⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3866,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z957 u20 20),Z4954,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z6851,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2550 113),Z7771,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z297 u102 102),Z4123,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1137,(R Z5139 u102 102),Z1137,Z1137⟩,⟨Z1840,(R Z7245 u58 58),Z1840,Z1840⟩,(R u56 Z2846 56)⟩,⟨⟨(R u42 Z478 42),Z4403,(R u42 Z478 42),(R u42 Z478 42)⟩,⟨Z1335,(R Z5475 u102 102),Z1335,Z1335⟩,⟨Z2048,(R (R Z7440 u16 16) u80 80),Z2048,Z2048⟩,Z3337⟩,⟨⟨Z600,Z4763,Z600,Z600⟩,⟨Z1451,(R (R Z6305 u16 16) u80 80),Z1451,Z1451⟩,⟨Z2277,(R Z7643 u24 24),Z2277,Z2277⟩,Z3614⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3982,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z1023 84),Z4986,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6927,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2591 49),(R Z7822 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z334,Z4150,Z334,Z334⟩,⟨(R Z1171 u24 24),Z5222,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1860,(R (R Z7303 u16 16) u80 80),Z1860,Z1860⟩,(R (R Z2994 u124 124) u126 126)⟩,⟨⟨Z518,Z4491,Z518,Z518⟩,⟨Z1362,Z5537,Z1362,Z1362⟩,⟨(R (R (R u42 Z2159 42) u46 46) u58 58),(R (R Z7457 u16 16) u80 80),(R (R (R u42 Z2159 42) u46 46) u58 58),(R (R (R u42 Z2159 42) u46 46) u58 58)⟩,Z3432⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4808,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1487 93),Z6533,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2322 109),(R Z7662 u24 24),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3707,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z694 u16 16) u46 46),Z4820,(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,⟨(R u93 Z1494 93),Z6726,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R (R (R Z2381 u102 102) u106 106) u126 126),(R (R Z7670 u24 24) u58 58),(R (R (R Z2381 u102 102) u106 106) u126 126),(R (R (R Z2381 u102 102) u106 106) u126 126)⟩⟩,⟨⟨(R Z167 u20 20),Z3994,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R u84 Z1028 84),Z5002,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1712,(R (R Z6939 u16 16) u80 80),Z1712,Z1712⟩,⟨(R u113 Z2612 113),(R Z7832 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u103 Z342 103),(R Z4156 u102 102),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1181,Z5229,Z1181,Z1181⟩,⟨Z1866,(R Z7336 u24 24),Z1866,Z1866⟩,(R u60 Z3003 60)⟩,⟨⟨Z531,(R Z4518 u102 102),Z531,Z531⟩,⟨Z1375,(R Z5554 u102 102),Z1375,Z1375⟩,⟨Z2198,(R (R Z7462 u16 16) u80 80),Z2198,Z2198⟩,Z3452⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3759,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z773 u80 80) u111 111),Z4854,(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨(R u93 Z1531 93),(R (R Z6788 u16 16) u80 80),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R (R Z2485 u80 80) u111 111),(R Z7715 u58 58),(R (R Z2485 u80 80) u111 111),(R (R Z2485 u80 80) u111 111)⟩⟩,⟨⟨Z189,Z4050,Z189,Z189⟩,⟨(R u29 Z1056 29),Z5067,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R u103 Z1796 103),(R (R Z7075 u16 16) u80 80),(R u103 Z1796 103),(R u103 Z1796 103)⟩,(R u113 Z2714 113)⟩,⟨⟨Z382,Z4215,Z382,Z382⟩,⟨(R u84 Z1232 84),Z5263,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨(R Z1945 u46 46),(R (R Z7412 u16 16) u80 80),(R Z1945 u46 46),(R Z1945 u46 46)⟩,(R (R u60 (R Z3075 u58 58) 60) u64 64)⟩,⟨⟨Z556,(R Z4599 u102 102),Z556,Z556⟩,⟨Z1403,Z5657,Z1403,Z1403⟩,⟨Z2231,(R (R (R Z7480 u16 16) u58 58) u80 80),Z2231,Z2231⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3829,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z920 84),Z4922,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u93 Z1591 93),Z6834,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2517 113),(R Z7747 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z270,Z4079,Z270,Z270⟩,⟨Z1120,Z5116,Z1120,Z1120⟩,⟨Z1829,(R (R (R Z7190 u16 16) u24 24) u80 80),Z1829,Z1829⟩,(R (R Z2785 u102 102) u126 126)⟩,⟨⟨(R u65 Z441 65),Z4346,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1293 93),Z5443,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R (R u103 Z2025 103) u111 111),(R (R (R Z7429 u16 16) u24 24) u80 80),(R (R u103 Z2025 103) u111 111),(R (R u103 Z2025 103) u111 111)⟩,(R u127 Z3300 127)⟩,⟨⟨Z579,Z4745,Z579,Z579⟩,⟨Z1425,(R (R Z5970 u16 16) u80 80),Z1425,Z1425⟩,⟨(R u60 Z2252 60),(R (R Z7577 u24 24) u64 64),(R u60 Z2252 60),(R u60 Z2252 60)⟩,Z3569⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3876,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u84 Z968 84),Z4966,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1647,Z6858,Z1647,Z1647⟩,⟨(R u113 Z2555 113),(R Z7781 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z305,Z4135,Z305,Z305⟩,⟨Z1143,Z5152,Z1143,Z1143⟩,⟨Z1848,(R Z7282 u64 64),Z1848,Z1848⟩,(R (R u56 (R Z2865 u24 24) 56) u64 64)⟩,⟨⟨Z496,Z4427,Z496,Z496⟩,⟨Z1347,(R Z5512 u102 102),Z1347,Z1347⟩,⟨(R u103 Z2065 103),(R (R Z7445 u16 16) u80 80),(R u103 Z2065 103),(R u103 Z2065 103)⟩,Z3357⟩,⟨⟨Z611,Z4773,Z611,Z611⟩,⟨(R u29 Z1469 29),(R (R Z6314 u16 16) u80 80),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R Z2293 u124 124),(R Z7648 u24 24),(R Z2293 u124 124),(R Z2293 u124 124)⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3713,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z719 u80 80),Z4828,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1502 29),(R (R Z6764 u16 16) u80 80),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2435,(R (R Z7681 u24 24) u64 64),Z2435,Z2435⟩⟩,⟨⟨(R u84 Z175 84),Z4007,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R u84 Z1032 84),(R Z5012 u102 102),(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1754,(R (R (R Z6945 u16 16) u64 64) u80 80),Z1754,Z1754⟩,⟨(R u113 Z2616 113),(R (R Z7847 u58 58) u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u103 Z346 103),Z4170,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1187,Z5237,Z1187,Z1187⟩,⟨Z1870,(R Z7376 u64 64),Z1870,Z1870⟩,(R u127 Z3038 127)⟩,⟨⟨Z541,Z4533,Z541,Z541⟩,⟨Z1383,Z5593,Z1383,Z1383⟩,⟨Z2211,(R (R (R Z7467 u16 16) u64 64) u80 80),Z2211,Z2211⟩,Z3458⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3763,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4871 u102 102),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1553,(R (R (R Z6792 u16 16) u64 64) u80 80),Z1553,Z1553⟩,⟨(R u49 Z2505 49),(R Z7726 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u65 Z226 65),Z4055,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u93 Z1077 93),Z5090,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1815,(R (R Z7080 u16 16) u80 80),Z1815,Z1815⟩,(R u62 (R u56 Z2736 56) 62)⟩,⟨⟨Z391,(R Z4220 u102 102),Z391,Z391⟩,⟨(R u84 Z1239 84),(R Z5280 u102 102),(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨(R Z1950 u46 46),(R (R Z7416 u16 16) u80 80),(R Z1950 u46 46),(R Z1950 u46 46)⟩,(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64)⟩,⟨⟨Z560,(R Z4604 u102 102),Z560,Z560⟩,⟨Z1408,(R Z5674 u102 102),Z1408,Z1408⟩,⟨(R Z2238 u111 111),(R (R Z7484 u16 16) u80 80),(R Z2238 u111 111),(R Z2238 u111 111)⟩,Z3506⟩⟩,⟨⟨⟨Z88,Z3854,Z88,Z88⟩,⟨(R u84 Z924 84),Z4926,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u127 (R u93 Z1595 93) 127),Z6842,(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨Z2522,(R Z7753 u64 64),Z2522,Z2522⟩⟩,⟨⟨Z284,(R Z4087 u102 102),Z284,Z284⟩,⟨Z1125,Z5122,Z1125,Z1125⟩,⟨Z1833,(R (R Z7197 u16 16) u80 80),Z1833,Z1833⟩,(R (R Z2813 u39 39) u63 63)⟩,⟨⟨Z459,Z4352,Z459,Z459⟩,⟨Z1309,Z5449,Z1309,Z1309⟩,⟨Z2030,(R (R (R (R Z7433 u16 16) u24 24) u64 64) u80 80),Z2030,Z2030⟩,Z3319⟩,⟨⟨(R Z588 u16 16),Z4754,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1440,Z6070,Z1440,Z1440⟩,⟨(R u42 Z2257 42),Z7607,(R u42 Z2257 42),(R u42 Z2257 42)⟩,Z3577⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3881,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u84 Z1016 84),(R Z4970 u102 102),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R Z1655 u80 80),Z6864,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2574,Z7797,Z2574,Z2574⟩⟩,⟨⟨(R Z323 u39 39),Z4140,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1147,Z5208,Z1147,Z1147⟩,⟨Z1852,(R (R Z7296 u16 16) u80 80),Z1852,Z1852⟩,(R u113 Z2921 113)⟩,⟨⟨Z506,Z4449,Z506,Z506⟩,⟨Z1354,Z5522,Z1354,Z1354⟩,⟨(R u45 (R u42 Z2084 42) 45),(R (R Z7449 u16 16) u80 80),(R u45 (R u42 Z2084 42) 45),(R u45 (R u42 Z2084 42) 45)⟩,Z3392⟩,⟨⟨Z615,Z4779,Z615,Z615⟩,⟨(R u29 Z1474 29),(R (R Z6326 u16 16) u80 80),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2305 45),(R Z7654 u24 24),(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3719,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z724,Z4838,Z724,Z724⟩,⟨(R u29 Z1506 29),(R (R Z6780 u16 16) u80 80),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z7686 u24 24) u58 58) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩⟩,⟨⟨(R u84 Z179 84),(R Z4015 u102 102),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u84 Z1036 84),Z5042,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨(R Z1762 u106 106),(R (R Z7053 u16 16) u80 80),(R Z1762 u106 106),(R Z1762 u106 106)⟩,(R u60 (R u56 Z2639 56) 60)⟩,⟨⟨Z357,Z4195,Z357,Z357⟩,⟨Z1196,Z5247,Z1196,Z1196⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R (R Z7399 u16 16) u24 24) u80 80),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,(R u127 Z3044 127)⟩,⟨⟨Z545,(R Z4555 u102 102),Z545,Z545⟩,⟨Z1389,Z5603,Z1389,Z1389⟩,⟨Z2217,(R (R (R Z7471 u16 16) u58 58) u80 80),Z2217,Z2217⟩,Z3464⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3773,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4907,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1564 29),(R Z6820 u24 24),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2509 113),Z7734,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z247,Z4066,Z247,Z247⟩,⟨Z1095,Z5097,Z1095,Z1095⟩,⟨Z1821,(R (R Z7117 u24 24) u64 64),Z1821,Z1821⟩,(R u62 (R u56 Z2748 56) 62)⟩,⟨⟨(R Z401 u80 80),Z4314,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1254,(R Z5422 u102 102),Z1254,Z1254⟩,⟨(R u103 Z2009 103),(R (R Z7421 u16 16) u80 80),(R u103 Z2009 103),(R u103 Z2009 103)⟩,(R u127 Z3242 127)⟩,⟨⟨Z564,Z4734,Z564,Z564⟩,⟨Z1412,Z5711,Z1412,Z1412⟩,⟨(R u42 Z2243 42),(R (R (R Z7488 u16 16) u64 64) u80 80),(R u42 Z2243 42),(R u42 Z2243 42)⟩,Z3533⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3861,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z936,Z4932,Z936,Z936⟩,⟨(R (R Z1629 u16 16) u64 64),Z6848,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2529 49),(R Z7760 u58 58),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z294,Z4103,Z294,Z294⟩,⟨Z1134,Z5132,Z1134,Z1134⟩,⟨Z1837,(R Z7227 u24 24),Z1837,Z1837⟩,(R u127 (R u103 Z2833 103) 127)⟩,⟨⟨(R u42 Z472 42),(R Z4386 u102 102),(R u42 Z472 42),(R u42 Z472 42)⟩,⟨(R Z1329 u58 58),Z5459,(R Z1329 u58 58),(R Z1329 u58 58)⟩,⟨Z2045,(R (R Z7437 u16 16) u80 80),Z2045,Z2045⟩,Z3331⟩,⟨⟨Z594,Z4758,Z594,Z594⟩,⟨Z1445,(R (R Z6294 u16 16) u80 80),Z1445,Z1445⟩,⟨(R u60 Z2262 60),(R Z7638 u24 24),(R u60 Z2262 60),(R u60 Z2262 60)⟩,Z3594⟩⟩,⟨⟨⟨Z139,Z3978,Z139,Z139⟩,⟨(R u84 Z1020 84),Z4980,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6873 u64 64),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2588 49),(R Z7809 u58 58),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z331,Z4146,Z331,Z331⟩,⟨Z1167,(R Z5213 u102 102),Z1167,Z1167⟩,⟨Z1857,(R (R Z7300 u16 16) u80 80),Z1857,Z1857⟩,(R u113 Z2939 113)⟩,⟨⟨(R Z510 u106 106),Z4470,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1358,Z5532,Z1358,Z1358⟩,⟨(R u42 Z2151 42),(R (R Z7453 u16 16) u80 80),(R u42 Z2151 42),(R u42 Z2151 42)⟩,Z3399⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4802,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1484 93),(R (R Z6342 u16 16) u80 80),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2314 109),(R (R Z7659 u24 24) u64 64),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3653⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3735,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z748 u16 16),Z4844,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u62 (R u29 Z1510 29) 62),(R (R Z6784 u16 16) u80 80),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨Z2475,Z7705,Z2475,Z2475⟩⟩,⟨⟨(R u84 Z184 84),Z4029,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u84 Z1040 84),Z5061,(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨(R Z1787 u39 39),(R (R Z7071 u16 16) u80 80),(R Z1787 u39 39),(R Z1787 u39 39)⟩,(R (R Z2675 u120 120) u124 124)⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4206,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1200,Z5253,Z1200,Z1200⟩,⟨Z1936,(R (R (R Z7408 u16 16) u58 58) u80 80),Z1936,Z1936⟩,(R u60 Z3062 60)⟩,⟨⟨Z550,Z4569,Z550,Z550⟩,⟨Z1396,(R Z5620 u102 102),Z1396,Z1396⟩,⟨Z2224,(R (R Z7475 u16 16) u80 80),Z2224,Z2224⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3825,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z905 u20 20),Z4911,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u93 Z1581 93),(R Z6824 u24 24),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2513 113),Z7741,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z261,Z4074,Z261,Z261⟩,⟨Z1114,Z5105,Z1114,Z1114⟩,⟨Z1825,(R Z7155 u58 58),Z1825,Z1825⟩,(R (R (R Z2781 u102 102) u120 120) u126 126)⟩,⟨⟨(R Z405 u80 80),Z4327,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R u93 Z1281 93),Z5432,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u103 Z2016 103),(R (R (R Z7425 u16 16) u24 24) u80 80),(R u103 Z2016 103),(R u103 Z2016 103)⟩,(R u127 (R (R Z3258 u111 111) u125 125) 127)⟩,⟨⟨Z569,Z4739,Z569,Z569⟩,⟨(R u60 Z1417 60),Z5738,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2247,(R Z7558 u58 58),Z2247,Z2247⟩,Z3542⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3868,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z958 u20 20),Z4955,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1637,(R Z6853 u58 58),Z1637,Z1637⟩,⟨(R u113 Z2551 113),(R Z7773 u58 58),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z298 u102 102),Z4124,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1139,Z5142,Z1139,Z1139⟩,⟨Z1844,(R Z7271 u64 64),Z1844,Z1844⟩,(R u56 Z2852 56)⟩,⟨⟨(R u42 Z479 42),Z4404,(R u42 Z479 42),(R u42 Z479 42)⟩,⟨Z1336,(R Z5476 u102 102),Z1336,Z1336⟩,⟨(R u56 Z2049 56),(R (R (R Z7441 u16 16) u58 58) u80 80),(R u56 Z2049 56),(R u56 Z2049 56)⟩,Z3339⟩,⟨⟨Z601,Z4769,Z601,Z601⟩,⟨(R u84 Z1453 84),(R (R Z6306 u16 16) u80 80),(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨Z2286,(R Z7644 u24 24),Z2286,Z2286⟩,Z3615⟩⟩,⟨⟨⟨Z163,Z3983,Z163,Z163⟩,⟨(R u84 Z1024 84),Z4991,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z6934 u16 16) u24 24) u80 80),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2602 113),(R Z7824 u58 58),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u103 Z335 103),Z4151,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨(R Z1172 u24 24),Z5223,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1861,(R (R (R Z7304 u16 16) u58 58) u80 80),Z1861,Z1861⟩,(R (R (R Z2995 u106 106) u124 124) u126 126)⟩,⟨⟨Z519,Z4495,Z519,Z519⟩,⟨Z1368,(R Z5542 u102 102),Z1368,Z1368⟩,⟨(R (R (R u42 Z2161 42) u46 46) u58 58),(R (R (R Z7458 u16 16) u58 58) u80 80),(R (R (R u42 Z2161 42) u46 46) u58 58),(R (R (R u42 Z2161 42) u46 46) u58 58)⟩,Z3433⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4813,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1489 93),Z6537,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2324 109),(R Z7663 u24 24),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3672⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32716 ok32716)
