import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s31834 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277107) (lf 57349) (lf 57349)) (node (lf 11068532865973856059404) (lf 900819985864507408) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 99135754491495030974873608) (lf 138003206160422) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 6778560549) (lf 9076626836764408348708) (lf 6778560549) (lf 6778560549))) (node (node (lf 13356032135) (lf 3162479) (lf 13356032135) (lf 13356032135)) (node (lf 31339638579237) (lf 105565196386356) (lf 31339638579237) (lf 31339638579237)) (node (lf 8707854109071898083468) (lf 127557845606504) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 132507057873101) (lf 8707800052675719594040) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 7748434236364146507923) (lf 918820090991370268) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12416639157) (lf 900815591442022446) (lf 12416639157) (lf 12416639157)) (node (lf 14832672917) (lf 792711609138135052) (lf 14832672917) (lf 14832672917)) (lf 16577896691)) (node (node (lf 11611185285) (lf 963877534855512118) (lf 11611185285) (lf 11611185285)) (node (lf 1441187619047702584) (lf 138003205914632) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 8389402717) (lf 118759068172308) (lf 8389402717) (lf 8389402717)) (lf 16980549869))) (node (node (node (lf 1204363) (lf 3178821) (lf 1204363) (lf 1204363)) (node (lf 8707655931444491223180) (lf 95667980976156) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 128107668906181) (lf 127555161251944) (lf 128107668906181) (lf 128107668906181)) (node (lf 7449927751) (lf 1071975469576732708) (lf 7449927751) (lf 7449927751))) (node (node (lf 13624270987) (lf 3506553) (lf 13624270987) (lf 13624270987)) (node (lf 6936804533563976614036) (lf 109964048269376) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16040845455) (lf 1130538762775740532) (lf 16040845455) (lf 16040845455)) (node (lf 8855504637150434525356) (lf 1098997069488488516) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 118209782145159) (lf 13087719478) (lf 118209782145159) (lf 118209782145159)) (node (lf 1548459) (lf 8265060179407863906358) (lf 1548459) (lf 1548459)) (node (lf 119311441748119) (lf 118759068106764) (lf 119311441748119) (lf 119311441748119)) (lf 139104664576181)) (node (node (lf 11745419399) (lf 1080973869248479299) (lf 11745419399) (lf 11745419399)) (node (lf 680003) (lf 138000521609230) (lf 680003) (lf 680003)) (node (lf 6510338135) (lf 8560027923010472411158) (lf 6510338135) (lf 6510338135)) (lf 16107962560))) (node (node (node (lf 4630814725) (lf 3457357) (lf 4630814725) (lf 4630814725)) (node (lf 105015105872015) (lf 7084360458003596869660) (lf 105015105872015) (lf 105015105872015)) (node (lf 15772262603) (lf 1130533261190987832) (lf 15772262603) (lf 15772262603)) (node (lf 1908841) (lf 1044936280431722552) (lf 1908841) (lf 1908841))) (node (node (lf 95118293049477) (lf 3506559) (lf 95118293049477) (lf 95118293049477)) (node (lf 93696104730989123407757334) (lf 13691240524) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 62127843385361) (lf 6789149491433807593480) (lf 62127843385361) (lf 62127843385361)) (node (lf 16175194343) (lf 8781713142954398154832) (lf 16175194343) (lf 16175194343))) (node (node (lf 237595) (lf 16107462768) (lf 237595) (lf 237595)) (node (lf 4362575901) (lf 1080973870188331080) (lf 4362575901) (lf 4362575901)) (node (lf 9076798002144061472918) (lf 1108004264985149452) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 69826975260727)) (node (node (lf 15637733513) (lf 117660831432790) (lf 15637733513) (lf 15637733513)) (node (lf 15369609413) (lf 1130537656821645332) (lf 15369609413) (lf 15369609413)) (node (lf 15101272273) (lf 972891878788300822) (lf 15101272273) (lf 15101272273)) (lf 3293449))) (node (node (node (lf 4764803079) (lf 3440993) (lf 4764803079) (lf 4764803079)) (node (lf 16174686381) (lf 117659287601196) (lf 16174686381) (lf 16174686381)) (node (lf 114912724082885) (lf 1130517868967493702) (lf 114912724082885) (lf 114912724082885)) (node (lf 16040960235) (lf 127557845778536) (lf 16040960235) (lf 16040960235))) (node (node (lf 95667109314694) (lf 123158389325840) (lf 95667109314694) (lf 95667109314694)) (node (lf 9076653869361651925142) (lf 7527136367765052981292) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1728659) (lf 972885280778911752) (lf 1728659) (lf 1728659)) (lf 16175194345)) (node (node (lf 1835164) (lf 1008913530458210348) (lf 1835164) (lf 1835164)) (node (lf 16980091053) (lf 1130480481410842632) (lf 16980091053) (lf 16980091053)) (node (lf 1810643) (lf 972886380693209102) (lf 1810643) (lf 1810643)) (lf 206716105818168)) (node (node (lf 1044936280432214152) (lf 13422362640) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 14430036103) (lf 138000521789476) (lf 14430036103) (lf 14430036103)) (node (lf 1892515) (lf 828759099465728036) (lf 1892515) (lf 1892515)) (lf 3178789)))) (node (node (node (node (lf 548871) (lf 3424567) (lf 548871) (lf 548871)) (node (lf 95119232770189) (lf 105561572507664) (lf 95119232770189) (lf 95119232770189)) (node (lf 119310502125765) (lf 1130537658029604902) (lf 119310502125765) (lf 119310502125765)) (node (lf 15638241445) (lf 7674737337554715590692) (lf 15638241445) (lf 15638241445))) (node (node (lf 1140924421) (lf 3375473) (lf 1140924421) (lf 1140924421)) (node (lf 64325255864357) (lf 123157382692916) (lf 64325255864357) (lf 64325255864357)) (node (lf 14966988999) (lf 138005085618292) (lf 14966988999) (lf 14966988999)) (node (lf 130307900154029) (lf 1098997068683182136) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 99516339626131) (lf 1134992876326379548) (lf 99516339626131) (lf 99516339626131)) (node (lf 516157) (lf 7084369478396991160372) (lf 516157) (lf 516157)) (node (lf 1098999269854691476) (lf 6125057699778824273932) (lf 1098999269854691476) (lf 1098999269854691476)) (lf 16577880243)) (node (node (lf 15369281669) (lf 900827140743299136) (lf 15369281669) (lf 15369281669)) (node (lf 12953575609) (lf 1130533257969762312) (lf 12953575609) (lf 12953575609)) (node (lf 8389369885) (lf 972891878654083092) (lf 8389369885) (lf 8389369885)) (lf 14093884496544902529118))) (node (node (node (lf 1597587) (lf 3342661) (lf 1597587) (lf 1597587)) (node (lf 1433647) (lf 112160655638556) (lf 1433647) (lf 1433647)) (node (lf 119311039013001) (lf 130853696135278) (lf 119311039013001) (lf 119311039013001)) (node (lf 6912794663) (lf 9076861023945032040484) (lf 6912794663) (lf 6912794663))) (node (node (lf 24740152582155) (lf 3375485) (lf 24740152582155) (lf 24740152582155)) (node (lf 9002857884217955877012) (lf 138551351017536) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1071978771065159822) (lf 972854494452875272) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 1957999) (lf 8560226107782356140102) (lf 1957999) (lf 1957999))) (node (node (lf 963870385950048390) (lf 13423370312) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1564843) (lf 1008906380545622070) (lf 1564843) (lf 1564843)) (node (lf 135804250415303) (lf 7231952416195958210572) (lf 135804250415303) (lf 135804250415303)) (lf 16980549813)) (node (node (lf 100617059360903) (lf 109959619084355) (lf 100617059360903) (lf 100617059360903)) (node (lf 1728707) (lf 1130485979774369812) (lf 1728707) (lf 1728707)) (node (lf 1843423) (lf 972868789043773462) (lf 1843423) (lf 1843423)) (lf 3195139))) (node (node (node (lf 13221568645) (lf 3359063) (lf 13221568645) (lf 13221568645)) (node (lf 8781505959783715651750) (lf 7527136358968959959068) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 15772246155) (lf 891820488761327684) (lf 15772246155) (lf 15772246155)) (node (lf 13282160193960349040712) (lf 1107986675215024184) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 774704907278172292) (lf 548880) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 135802505339063) (lf 14362329174) (lf 135802505339063) (lf 135802505339063)) (node (lf 15101206733) (lf 882802293115224072) (lf 15101206733) (lf 15101206733)) (node (lf 16040911023) (lf 1099005866923688040) (lf 16040911023) (lf 16040911023))) (node (node (lf 1286173) (lf 16912449603) (lf 1286173) (lf 1286173)) (node (lf 8389107765) (lf 9298122895628379537484) (lf 8389107765) (lf 8389107765)) (node (lf 123709622509769) (lf 6125057700878335901710) (lf 123709622509769) (lf 123709622509769)) (lf 135805189939383)) (node (node (lf 12416491657) (lf 138551552360572) (lf 12416491657) (lf 12416491657)) (node (lf 1630279) (lf 138000521674774) (lf 1630279) (lf 1630279)) (node (lf 876645) (lf 1108004265656238102) (lf 876645) (lf 876645)) (lf 3162383))) (node (node (node (lf 2617434119) (lf 3539297) (lf 2617434119) (lf 2617434119)) (node (lf 1466419) (lf 11543756844) (lf 1466419) (lf 1466419)) (node (lf 121510062301381) (lf 1130531063107223622) (lf 121510062301381) (lf 121510062301381)) (node (lf 16040943787) (lf 1062977067220303976) (lf 16040943787) (lf 16040943787))) (node (node (lf 44531361882121) (lf 138551552344080) (lf 44531361882121) (lf 44531361882121)) (node (lf 1515577) (lf 7896125292435443646508) (lf 1515577) (lf 1515577)) (node (lf 14564352197) (lf 972886380290555912) (lf 14564352197) (lf 14564352197)) (lf 16175194289)) (node (node (lf 15033958556) (lf 878307492130979886) (lf 15033958556) (lf 15033958556)) (node (lf 4362592303) (lf 1130493675550572552) (lf 4362592303) (lf 4362592303)) (node (lf 1827027) (lf 8707908115977032499214) (lf 1827027) (lf 1827027)) (lf 1024123)) (node (node (lf 7181033515) (lf 16107044880) (lf 7181033515) (lf 7181033515)) (node (lf 44535120453701) (lf 118758262923300) (lf 44535120453701) (lf 44535120453701)) (node (lf 1990851) (lf 118759068303396) (lf 1990851) (lf 1990851)) (lf 3326245)))) (node (node (node (node (lf 1138821) (lf 3350935) (lf 1138821) (lf 1138821)) (node (lf 130304007577765) (lf 1080973869248479248) (lf 130304007577765) (lf 130304007577765)) (node (lf 128107132035271) (lf 107763951951940) (lf 128107132035271) (lf 128107132035271)) (node (lf 16443547845) (lf 9002902910864219226148) (lf 16443547845) (lf 16443547845))) (node (node (lf 13490004101) (lf 3178869) (lf 13490004101) (lf 13490004101)) (node (lf 93091568025198314593337364) (lf 105565330604086) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14966988943) (lf 1130534363923857512) (lf 14966988943) (lf 14966988943)) (node (lf 139104396091565) (lf 972886384317087812) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 10537312389) (lf 11543273516) (lf 10537312389) (lf 10537312389)) (node (lf 516147) (lf 819754096684089396) (lf 516147) (lf 516147)) (node (lf 1761367) (lf 7305649320498383061004) (lf 1761367) (lf 1761367)) (lf 8389566579)) (node (node (lf 1368103) (lf 1080969474624847936) (lf 1368103) (lf 1368103)) (node (lf 1581245) (lf 738675560435449868) (lf 1581245) (lf 1581245)) (node (lf 15101304989) (lf 9076861015148939018260) (lf 15101304989) (lf 15101304989)) (lf 16980517089))) (node (node (node (lf 1409359877) (lf 3342663) (lf 1409359877) (lf 1409359877)) (node (lf 61026049777679) (lf 138548935098396) (lf 61026049777679) (lf 61026049777679)) (node (lf 7969930299079227113608) (lf 135251742646390) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15638257831) (lf 972891879862042662) (lf 15638257831) (lf 15638257831))) (node (node (lf 42333143965709) (lf 3473789) (lf 42333143965709) (lf 42333143965709)) (node (lf 65424767508519) (lf 123158724870216) (lf 65424767508519) (lf 65424767508519)) (node (lf 53331750395977) (lf 972858892499451912) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129856897071) (lf 1098997069622706246) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 3825393685) (lf 14362001443) (lf 3825393685) (lf 3825393685)) (node (lf 1466523) (lf 918839885556187200) (lf 1466523) (lf 1466523)) (node (lf 118211661586583) (lf 972885281047347212) (lf 118211661586583) (lf 118211661586583)) (lf 8523800691)) (node (node (lf 12416508069) (lf 1008918479804039244) (lf 12416508069) (lf 12416508069)) (node (lf 97926681079912863791333380) (lf 1130504671472320532) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1585320401457348688) (lf 1044931880640380950) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3350935))) (node (node (node (lf 11074183301) (lf 3490135) (lf 11074183301) (lf 11074183301)) (node (lf 8781505959233624260750) (lf 918820094346887196) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 59928820162573) (lf 118760410406980) (lf 59928820162573) (lf 59928820162573)) (node (lf 132506789388489) (lf 936857585956028486) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 7527046286980775231620) (lf 107214463729680) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 135801968418983) (lf 138554572243056) (lf 135801968418983) (lf 135801968418983)) (node (lf 16175079633) (lf 7231952413996934955016) (lf 16175079633) (lf 16175079633)) (node (lf 62129856946257) (lf 8781713156148537688168) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 85837127663780156267462668) (lf 1597566) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12953559221) (lf 1008918475173527628) (lf 12953559221) (lf 12953559221)) (node (lf 761939) (lf 972867688995258382) (lf 761939) (lf 761939)) (lf 1112522164304265398)) (node (node (lf 15637881009) (lf 900805692213133328) (lf 15637881009) (lf 15637881009)) (node (lf 12027736550504384708614) (lf 1130512368188047382) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1892581) (lf 7231871364596804927524) (lf 1892581) (lf 1892581)) (lf 3522833))) (node (node (node (lf 10134560903) (lf 3309923) (lf 10134560903) (lf 10134560903)) (node (lf 12282405043) (lf 109962840309806) (lf 12282405043) (lf 12282405043)) (node (lf 130306155323533) (lf 118761215713360) (lf 130306155323533) (lf 130306155323533)) (node (lf 68726792478765) (lf 1108015262517346412) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 1225023080250834952) (lf 13087506460) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 4362543159) (lf 9298167914032467279916) (lf 4362543159) (lf 4362543159)) (node (lf 14161584277) (lf 8707800026287440527368) (lf 14161584277) (lf 14161584277)) (lf 16175177937)) (node (node (lf 1351843) (lf 918833290969448500) (lf 1351843) (lf 1351843)) (node (lf 8523341871) (lf 1130504670667014152) (lf 8523341871) (lf 8523341871)) (node (lf 1728715) (lf 6125057704176870785044) (lf 1728715) (lf 1728715)) (lf 2056435)) (node (node (lf 11745452171) (lf 819749693805658128) (lf 11745452171) (lf 11745452171)) (node (lf 44535120453641) (lf 1130534359360454692) (lf 44535120453641) (lf 44535120453641)) (node (lf 7315726437) (lf 1098975077108449316) (lf 7315726437) (lf 7315726437)) (lf 3260711)))) (node (node (node (node (lf 1138823) (lf 3473729) (lf 1138823) (lf 1138823)) (node (lf 130304812884133) (lf 1135030259721961488) (lf 130304812884133) (lf 130304812884133)) (node (lf 128106595147913) (lf 114361021718608) (lf 128106595147913) (lf 128106595147913)) (node (lf 1892455) (lf 9002947946860493013028) (lf 1892455) (lf 1892455))) (node (node (lf 9597722763) (lf 3375481) (lf 9597722763) (lf 9597722763)) (node (lf 101716973625493) (lf 123157516910646) (lf 101716973625493) (lf 101716973625493)) (node (lf 16040681615) (lf 1099008061853302892) (lf 16040681615) (lf 16040681615)) (node (lf 130307497500845) (lf 8707800059272789360708) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1237015) (lf 12080930868) (lf 1237015) (lf 1237015)) (node (lf 417819) (lf 7896125296833490157620) (lf 417819) (lf 417819)) (node (lf 12618104422856248672278) (lf 9076536751577721241612) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 7852564533)) (node (node (lf 10847144907794593103878) (lf 918844286085726280) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1581233) (lf 1130504670935449612) (lf 1581233) (lf 1581233)) (node (lf 16980353229) (lf 7231862349700968775702) (lf 16980353229) (lf 16980353229)) (lf 16913400032))) (node (node (node (lf 2483134469) (lf 3490121) (lf 2483134469) (lf 2483134469)) (node (lf 131403519221927) (lf 7379472334386467536924) (lf 131403519221927) (lf 131403519221927)) (node (lf 8560262142083443753096) (lf 1130517868027969592) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16577781959) (lf 882806693846089784) (lf 16577781959) (lf 16577781959))) (node (node (lf 81000834017446539126980612) (lf 3383707) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 65424633159703) (lf 117661435084876) (lf 65424633159703) (lf 65424633159703)) (node (lf 53331750395921) (lf 792723703497785352) (lf 53331750395921) (lf 53331750395921)) (node (lf 110621361578709332567834670) (lf 1062968273274765392) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 153935386165268) (lf 15033720928) (lf 153935386165268) (lf 153935386165268)) (node (lf 2056347) (lf 9298077857433082495048) (lf 2056347) (lf 2056347)) (node (lf 9076798002144061571270) (lf 8560226075896518934540) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 8523800631)) (node (node (lf 11879637129) (lf 112161125810252) (lf 11879637129) (lf 11879637129)) (node (lf 125907840344261) (lf 138003206012948) (lf 125907840344261) (lf 125907840344261)) (node (lf 193520556802128) (lf 972878684648570902) (lf 193520556802128) (lf 193520556802128)) (lf 3514795))) (node (node (node (lf 1105927) (lf 3440987) (lf 1105927) (lf 1105927)) (node (lf 12953460911) (lf 100067101294636) (lf 12953460911) (lf 12953460911)) (node (lf 100344827885064449117683724) (lf 1062957274601717828) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1080992019110461640) (lf 1062963873080770640) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 9961448974183116652550) (lf 109964249595920) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 135802505322647) (lf 8855220876281263800364) (lf 135802505322647) (lf 135802505322647)) (node (lf 132506252353737) (lf 8560117987306438590472) (lf 132506252353737) (lf 132506252353737)) (node (lf 1657386792662138960) (lf 9076897092324469669996) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 14832345229) (lf 918828892922937388) (lf 14832345229) (lf 14832345229)) (node (lf 12685058221) (lf 1080987064327864416) (lf 12685058221) (lf 12685058221)) (node (lf 778315) (lf 828759097989333006) (lf 778315) (lf 778315)) (lf 7986913337)) (node (node (lf 1044936280432230564) (lf 11677319184) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 127008023060679) (lf 1062934734277804054) (lf 127008023060679) (lf 127008023060679)) (node (lf 1876131) (lf 8560036937906308562980) (lf 1876131) (lf 1876131)) (lf 3391773))) (node (node (node (lf 11208351879) (lf 3309929) (lf 11208351879) (lf 11208351879)) (node (lf 16308953267) (lf 131953073193006) (lf 16308953267) (lf 16308953267)) (node (lf 8707854109071898132676) (lf 1062963871671484496) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 62129722466349) (lf 7674737348549831868472) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 12013707411) (lf 900809546141335580) (lf 12013707411) (lf 12013707411)) (node (lf 4362543157) (lf 8264961095818015064110) (lf 4362543157) (lf 4362543157)) (node (lf 16443449541) (lf 1098997065461956616) (lf 16443449541) (lf 16443449541)) (lf 132506789224625)) (node (node (lf 1351717) (lf 98966986276916) (lf 1351717) (lf 1351717)) (node (lf 105565935550638) (lf 1130512367248523272) (lf 105565935550638) (lf 105565935550638)) (node (lf 1663131) (lf 7674584206371291693076) (lf 1663131) (lf 1663131)) (lf 14020088513050675347516)) (node (node (lf 59926403915789) (lf 918829986595848208) (lf 59926403915789) (lf 59926403915789)) (node (lf 57729259970569) (lf 138000521805862) (lf 57729259970569) (lf 57729259970569)) (node (lf 7315693637) (lf 7674674287159932289060) (lf 7315693637) (lf 7315693637)) (lf 3391789))))) (node (node (node (node (node (lf 90117) (lf 3375413) (lf 90117) (lf 90117)) (node (lf 90673421238057828838834188) (lf 1135007169977434128) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 12101532530700077023240) (lf 1130531060959739942) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 15906709733) (lf 7305793448880598712356) (lf 15906709733) (lf 15906709733))) (node (node (lf 7305658333200028598407) (lf 3244399) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 31339638579221) (lf 109963242962996) (lf 31339638579221) (lf 31339638579221)) (node (lf 14027415751) (lf 138004280311912) (lf 14027415751) (lf 14027415751)) (node (lf 132507057873069) (lf 8781587028970692018232) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1220629) (lf 918841536836894748) (lf 1220629) (lf 1220629)) (node (lf 12953526455) (lf 918829989951537198) (lf 12953526455) (lf 12953526455)) (node (lf 16443285653) (lf 6789041407241773760524) (lf 16443285653) (lf 16443285653)) (lf 16443662547)) (node (node (lf 15369347237) (lf 1135007172595253302) (lf 15369347237) (lf 15369347237)) (node (lf 175926223028284) (lf 1044920334828765192) (lf 175926223028284) (lf 175926223028284)) (node (lf 6510321693) (lf 1062946279015677972) (lf 6510321693) (lf 6510321693)) (lf 16980484317))) (node (node (node (lf 1335435) (lf 3195205) (lf 1335435) (lf 1335435)) (node (lf 8707709976289488486540) (lf 100066027552796) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 119310502109321) (lf 138004279984232) (lf 119310502109321) (lf 119310502109321)) (node (lf 7449927719) (lf 1098997067341004836) (lf 7449927719) (lf 7449927719))) (node (node (lf 7453250302387237781643) (lf 3539321) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 9002857885867424759972) (lf 112163071557696) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1071978771065159878) (lf 792710509358055432) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 9298240007368015970476) (lf 9003074065242245660740) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 100065692762246) (lf 12886237248) (lf 100065692762246) (lf 100065692762246)) (node (lf 1548443) (lf 8855401025763917086774) (lf 1548443) (lf 1548443)) (node (lf 122610110881991) (lf 1062946278478807052) (lf 122610110881991) (lf 122610110881991)) (lf 16443662517)) (node (node (lf 15503581351) (lf 1080973874818842696) (lf 15503581351) (lf 15503581351)) (node (lf 1614019) (lf 1130504671069667342) (lf 1614019) (lf 1614019)) (node (lf 8523620447) (lf 8781388851895389683734) (lf 8523620447) (lf 8523620447)) (lf 138554573062336))) (node (node (node (lf 9463472261) (lf 3490125) (lf 9463472261) (lf 9463472261)) (node (lf 131404458746023) (lf 7084369465202851627036) (lf 131404458746023) (lf 131404458746023)) (node (lf 13758980235) (lf 1130534360702631992) (lf 13758980235) (lf 13758980235)) (node (lf 7584161895) (lf 1062950678941237304) (lf 7584161895) (lf 7584161895))) (node (node (lf 112710479093893) (lf 3539327) (lf 112710479093893) (lf 112710479093893)) (node (lf 101717107957911) (lf 123159664394326) (lf 101717107957911) (lf 101717107957911)) (node (lf 62128917192721) (lf 7305658325498614562824) (lf 62128917192721) (lf 62128917192721)) (node (lf 132507192058031) (lf 9003074071839315427408) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1286299) (lf 16107044931) (lf 1286299) (lf 1286299)) (node (lf 8389140541) (lf 1135017065716875336) (lf 8389140541) (lf 8389140541)) (node (lf 9076798001593970114710) (lf 9076861010750892507148) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 69826975031351)) (node (node (lf 12416589989) (lf 1080987066810892384) (lf 12416589989) (lf 12416589989)) (node (lf 13758931077) (lf 1130538756333289492) (lf 13758931077) (lf 13758931077)) (node (lf 1843417) (lf 8707800033984021921814) (lf 1843417) (lf 1843417)) (lf 3326217))) (node (node (node (lf 1543626759) (lf 3473761) (lf 1543626759) (lf 1543626759)) (node (lf 132504104607917) (lf 123156845821996) (lf 132504104607917) (lf 132504104607917)) (node (lf 114912724082829) (lf 118760544624710) (lf 114912724082829) (lf 114912724082829)) (node (lf 15906726091) (lf 129756869034092) (lf 15906726091) (lf 15906726091))) (node (node (lf 9346855575561) (lf 131948912074768) (lf 9346855575561) (lf 9346855575561)) (node (lf 9076626847213796245654) (lf 9298023798844391161900) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16309215443) (lf 8560172030501967134728) (lf 16309215443) (lf 16309215443)) (lf 132507192074449)) (node (node (lf 15033958556) (lf 1080971124496269356) (lf 15033958556) (lf 15033958556)) (node (lf 16980091037) (lf 1130481580922486792) (lf 16980091037) (lf 16980091037)) (node (lf 1810635) (lf 972891878251429902) (lf 1810635) (lf 1810635)) (lf 206716105719864)) (node (node (lf 1400875) (lf 13690830864) (lf 1400875) (lf 1400875)) (node (lf 15503777927) (lf 1130504672546062372) (lf 15503777927) (lf 15503777927)) (node (lf 1990891) (lf 882802294994272292) (lf 1990891) (lf 1990891)) (lf 3195173)))) (node (node (node (node (lf 155659) (lf 3359035) (lf 155659) (lf 155659)) (node (lf 130303739125925) (lf 918844280247222288) (lf 130303739125925) (lf 130303739125925)) (node (lf 128106595147973) (lf 1130538757541249062) (lf 128106595147973) (lf 128106595147973)) (node (lf 16443613413) (lf 972886382169604132) (lf 16443613413) (lf 16443613413))) (node (node (lf 4899086345) (lf 3408241) (lf 4899086345) (lf 4899086345)) (node (lf 64325255864341) (lf 131953475846196) (lf 64325255864341) (lf 64325255864341)) (node (lf 16040730823) (lf 138005219836022) (lf 16040730823) (lf 16040730823)) (node (lf 132507057823949) (lf 1108004267937939512) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 10537312403) (lf 1135014318951071772) (lf 10537312403) (lf 10537312403)) (node (lf 499763) (lf 7896026217641687826484) (lf 499763) (lf 499763)) (node (lf 1098997070428668052) (lf 792723703766220812) (lf 1098997070428668052) (lf 1098997070428668052)) (lf 16309182643)) (node (node (lf 99517413499013) (lf 918839888039215168) (lf 99517413499013) (lf 99517413499013)) (node (lf 12953575601) (lf 1130534357481406472) (lf 12953575601) (lf 12953575601)) (node (lf 1843421) (lf 8707800032884510294036) (lf 1843421) (lf 1843421)) (lf 14093884496544902529086))) (node (node (node (lf 7158066364012550996100) (lf 3162439) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 25841409253391) (lf 117658213859356) (lf 25841409253391) (lf 25841409253391)) (node (lf 128107132035209) (lf 138004682637422) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040927463) (lf 828759099599945766) (lf 16040927463) (lf 16040927463))) (node (node (lf 24740152582149) (lf 3391869) (lf 24740152582149) (lf 24740152582149)) (node (lf 9002857885867424645268) (lf 12885934144) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1071978771065127054) (lf 792711608869699592) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 69826572574827) (lf 8707800060372300988486) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 117659959222406) (lf 13691543628) (lf 117659959222406) (lf 117659959222406)) (node (lf 1564827) (lf 1080963974583681078) (lf 1564827) (lf 1564827)) (node (lf 119311441649815) (lf 7674674273965792755724) (lf 119311441649815) (lf 119311441649815)) (lf 16443547829)) (node (node (lf 127005875364007) (lf 109964250038344) (lf 127005875364007) (lf 127005875364007)) (node (lf 1613893) (lf 1130493676355878932) (lf 1613893) (lf 1613893)) (node (lf 1827031) (lf 828759098526203926) (lf 1827031) (lf 1827031)) (lf 3219847))) (node (node (node (lf 10000375941) (lf 3408215) (lf 10000375941) (lf 10000375941)) (node (lf 8781442908838841073806) (lf 9298023790048298139676) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1679437) (lf 1130512371275055172) (lf 1679437) (lf 1679437)) (node (lf 132506789404873) (lf 891820490170613828) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 918820095354028164) (lf 1597456) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 101717107859607) (lf 131956428636256) (lf 101717107859607) (lf 101717107859607)) (node (lf 16174948557) (lf 891809492369981448) (lf 16174948557) (lf 16174948557)) (node (lf 1080995317913796782) (lf 1108013066178445416) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 10478020865789331144716) (lf 16913031292) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 4094009373) (lf 963882478899740748) (lf 4094009373) (lf 4094009373)) (node (lf 15101272265) (lf 792723703900438542) (lf 15101272265) (lf 15101272265)) (lf 135805928259798)) (node (node (lf 15637880997) (lf 10469212176) (lf 15637880997) (lf 15637880997)) (node (lf 12027664485213765386246) (lf 1130504671606538262) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 827427) (lf 9076861016248450646038) (lf 827427) (lf 827427)) (lf 3244303))) (node (node (node (lf 4764917767) (lf 3162467) (lf 4764917767) (lf 4764917767)) (node (lf 3691421747) (lf 98967723868206) (lf 3691421747) (lf 3691421747)) (node (lf 130306155323589) (lf 1062958374113345606) (lf 130306155323589) (lf 130306155323589)) (node (lf 9224444023324234301610) (lf 1071984266475061352) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1224988445433233416) (lf 13087260688) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 35737953558581) (lf 8265060173910305767468) (lf 35737953558581) (lf 35737953558581)) (node (lf 16443449555) (lf 8560181037701221892104) (lf 16443449555) (lf 16443449555)) (lf 132507191877809)) (node (node (lf 303139) (lf 918829992434565166) (lf 303139) (lf 303139)) (node (lf 8523358271) (lf 1130494775062216712) (lf 8523358271) (lf 8523358271)) (node (lf 1827019) (lf 9076861011850404134926) (lf 1827019) (lf 1827019)) (lf 1040507)) (node (node (lf 11745468587) (lf 16912449552) (lf 11745468587) (lf 11745468587)) (node (lf 57729259987013) (lf 1130531060825522212) (lf 57729259987013) (lf 57729259987013)) (node (lf 1990819) (lf 1044931881579905060) (lf 1990819) (lf 1990819)) (lf 3162407)))) (node (node (node (node (lf 1204357) (lf 3375425) (lf 1204357) (lf 1204357)) (node (lf 103915728511117) (lf 1080976068271767568) (lf 103915728511117) (lf 103915728511117)) (node (lf 114912455614601) (lf 138001864065092) (lf 114912455614601) (lf 114912455614601)) (node (lf 16443547813) (lf 9076689887159191650340) (lf 16443547813) (lf 16443547813))) (node (node (lf 109960357789828) (lf 3277173) (lf 109960357789828) (lf 109960357789828)) (node (lf 99517816152213) (lf 109963377180726) (lf 99517816152213) (lf 99517816152213)) (node (lf 16040730767) (lf 1130537662458789992) (lf 16040730767) (lf 16040730767)) (node (lf 132507057627309) (lf 8560181070686570725444) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 12147990677) (lf 13087637548) (lf 12147990677) (lf 12147990677)) (node (lf 516139) (lf 7527136372163099492404) (lf 516139) (lf 516139)) (node (lf 65426780905495) (lf 972867688861040652) (lf 65426780905495) (lf 65426780905495)) (lf 7852679221)) (node (node (lf 30239724199943) (lf 1080971125838446656) (lf 30239724199943) (lf 30239724199943)) (node (lf 12953526449) (lf 1130493675819008012) (lf 12953526449) (lf 12953526449)) (node (lf 1810637) (lf 6125057705276382412822) (lf 1810637) (lf 1810637)) (lf 16980517057))) (node (node (node (lf 2483101701) (lf 3408201) (lf 2483101701) (lf 2483101701)) (node (lf 11142328850567594852390) (lf 10470015004) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 8560226109437932765320) (lf 138005219508342) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16577847527) (lf 8707800042780114944038) (lf 16577847527) (lf 16577847527))) (node (node (lf 42334217707533) (lf 3506557) (lf 42334217707533) (lf 42334217707533)) (node (lf 65424767508503) (lf 131954818023496) (lf 65424767508503) (lf 65424767508503)) (node (lf 62127843418185) (lf 6124994647185017716744) (lf 62127843418185) (lf 62127843418185)) (node (lf 69826572574767) (lf 1108004268877463622) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 3825393673) (lf 14362632278) (lf 3825393673) (lf 3825393673)) (node (lf 2056371) (lf 963875881829974080) (lf 2056371) (lf 2056371)) (node (lf 135804116164759) (lf 7674737324360576057356) (lf 135804116164759) (lf 135804116164759)) (lf 7986896951)) (node (node (lf 11208532105) (lf 1080976073842098252) (lf 11208532105) (lf 11208532105)) (node (lf 11953940559313576148996) (lf 882790749048438804) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 193520556818524) (lf 1098975076168925206) (lf 193520556818524) (lf 193520556818524)) (lf 3416479))) (node (node (node (lf 13221666949) (lf 3539287) (lf 13221666949) (lf 13221666949)) (node (lf 11879702701) (lf 963856090620674076) (lf 11879702701) (lf 11879702701)) (node (lf 59928551661581) (lf 138003206406212) (lf 59928551661581) (lf 59928551661581)) (node (lf 16175145189) (lf 118760544796742) (lf 16175145189) (lf 16175145189))) (node (node (lf 918828892453707908) (lf 105564055535632) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 135801968418967) (lf 16107159664) (lf 135801968418967) (lf 135801968418967)) (node (lf 123709085556937) (lf 7305739390291907379208) (lf 123709085556937) (lf 123709085556937)) (node (lf 62129856913489) (lf 9003074085033454960744) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10537312397) (lf 810742501865848876) (lf 10537312397) (lf 10537312397)) (node (lf 12953559213) (lf 8855446079352376918102) (lf 12953559213) (lf 12953559213)) (node (lf 761931) (lf 8560027918612425900046) (lf 761931) (lf 761931)) (lf 135805122822326)) (node (node (lf 15637815433) (lf 1008892084880637968) (lf 15637815433) (lf 15637815433)) (node (lf 14430052551) (lf 138003206029334) (lf 14430052551) (lf 14430052551)) (node (lf 1925349) (lf 7305658340891777351716) (lf 1925349) (lf 1925349)) (lf 3424537))) (node (node (node (lf 11208302727) (lf 3342691) (lf 11208302727) (lf 11208302727)) (node (lf 12148170899) (lf 112161863598126) (lf 12148170899) (lf 12148170899)) (node (lf 130306960629957) (lf 138003206504528) (lf 130306960629957) (lf 130306960629957)) (node (lf 62129722662989) (lf 7674728341350577111096) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 1204243) (lf 774708756574732316) (lf 1204243) (lf 1204243)) (node (lf 4362543159) (lf 7084369475098456277038) (lf 4362543159) (lf 4362543159)) (node (lf 14832836805) (lf 1044953869933412360) (lf 14832836805) (lf 14832836805)) (lf 16175177905)) (node (node (lf 1368227) (lf 918841538447507508) (lf 1368227) (lf 1368227)) (node (lf 12953575607) (lf 882790748243132424) (lf 12953575607) (lf 12953575607)) (node (lf 2056403) (lf 792723704303091732) (lf 2056403) (lf 2056403)) (lf 2056427)) (node (node (lf 15772016811) (lf 864785690750451728) (lf 15772016811) (lf 15772016811)) (node (lf 57729259986953) (lf 1130537657895387172) (lf 57729259986953) (lf 57729259986953)) (node (lf 7852597349) (lf 1107982276363206692) (lf 7852597349) (lf 7852597349)) (lf 3309863)))) (node (node (node (node (lf 1204359) (lf 3506497) (lf 1204359) (lf 1204359)) (node (lf 130303739076749) (lf 131949851967504) (lf 130303739076749) (lf 130303739076749)) (node (lf 119311039013061) (lf 138002669371472) (lf 119311039013061) (lf 119311039013061)) (node (lf 7449944167) (lf 9076734923155465437220) (lf 7449944167) (lf 7449944167))) (node (node (lf 11476770955) (lf 3408249) (lf 11476770955) (lf 11476770955)) (node (lf 134702591025317) (lf 131953610063926) (lf 134702591025317) (lf 134702591025317)) (node (lf 16040845511) (lf 1108015261108060268) (lf 16040845511) (lf 16040845511)) (node (lf 139104127393965) (lf 9076734940747651481668) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 5838659603) (lf 12080144436) (lf 5838659603) (lf 5838659603)) (node (lf 94905178124558540946620442) (lf 7379562420672666271798) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 12618104419007622332438) (lf 6789149493632830849036) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 68727329300533)) (node (node (lf 10847144912192639614982) (lf 918844280247222339) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 565315) (lf 1130531059214909452) (lf 565315) (lf 565315)) (node (lf 14832738461) (lf 7305649325995941199894) (lf 14832738461) (lf 14832738461)) (lf 16913400000))) (node (node (node (lf 4630618117) (lf 3375437) (lf 4630618117) (lf 4630618117)) (node (lf 131403519221903) (lf 7527046286976412385308) (lf 131403519221903) (lf 131403519221903)) (node (lf 1663051) (lf 138003206307896) (lf 1663051) (lf 1663051)) (node (lf 16577781927) (lf 891813893100847160) (lf 16577781927) (lf 16577781927))) (node (node (lf 95118293049483) (lf 3408255) (lf 95118293049483) (lf 95118293049483)) (node (lf 93696104730989123407855654) (lf 123158993305676) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 62127843418129) (lf 7674584199774221926408) (lf 62127843418129) (lf 62127843418129)) (node (lf 13503521126143666995246) (lf 1071975472529522768) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 153935386165256) (lf 15033172035) (lf 153935386165256) (lf 153935386165256)) (node (lf 9224227824150015983770) (lf 918844283602698312) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 8191327264458147414166) (lf 1044953870201847820) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 7986798679)) (node (node (lf 15637815463) (lf 112163273293900) (lf 15637815463) (lf 15637815463)) (node (lf 112713432342661) (lf 1044920335634071572) (lf 112713432342661) (lf 112713432342661)) (node (lf 1843423) (lf 9076626829067826954262) (lf 1843423) (lf 1843423)) (lf 3547567))) (node (node (node (lf 1006706695) (lf 3318163) (lf 1006706695) (lf 1006706695)) (node (lf 16174686383) (lf 105564659515436) (lf 16174686383) (lf 16174686383)) (node (lf 100344827939109294114947084) (lf 1130533261996294212) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7449976939) (lf 1071971072335528016) (lf 7449976939) (lf 7449976939))) (node (node (lf 9961448974183116652550) (lf 112155286855696) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 135801968320663) (lf 9297942734051098345516) (lf 135801968320663) (lf 135801968320663)) (node (lf 1080987069898653896) (lf 9002839845076273135624) (lf 1080987069898653896) (lf 1080987069898653896)) (lf 1657386792527921232)) (node (node (lf 8117414155484147122316) (lf 918841537910636588) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12685058205) (lf 137997836312584) (lf 12685058205) (lf 12685058205)) (node (lf 778267) (lf 936845489046421518) (lf 778267) (lf 778267)) (lf 7986815033)) (node (node (lf 1044931881714614408) (lf 12080021520) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 118210990497927) (lf 1130537656955863062) (lf 118210990497927) (lf 118210990497927)) (node (lf 1925351) (lf 8781397866791225835556) (lf 1925351) (lf 1925351)) (lf 3473693))) (node (node (node (lf 13355835527) (lf 3342697) (lf 13355835527) (lf 13355835527)) (node (lf 16308920467) (lf 138550143057966) (lf 16308920467) (lf 16308920467)) (node (lf 8117504253868195217548) (lf 1130533262801600592) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 68726792429613) (lf 972886383511781432) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 12013723795) (lf 900805692213452828) (lf 12013723795) (lf 12013723795)) (node (lf 466997) (lf 819750798149206062) (lf 466997) (lf 466997)) (node (lf 14564237461) (lf 1108004264716713992) (lf 14564237461) (lf 14564237461)) (lf 16174948529)) (node (node (lf 10773348923200854310916) (lf 107214464335924) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1581121) (lf 936833943771676680) (lf 1581121) (lf 1581121)) (node (lf 9224371956932425629850) (lf 972867689397911572) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 14020088513050675216444)) (node (node (lf 11068316684945203691532) (lf 819754091852234768) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 57729796874249) (lf 1130504672680280102) (lf 57729796874249) (lf 57729796874249)) (node (lf 7315693605) (lf 972878685588095012) (lf 7315693605) (lf 7315693605)) (lf 3457325))))) (node (node (node (node (node (lf 155653) (lf 3391797) (lf 155653) (lf 155653)) (node (lf 11068532865973856010252) (lf 100064014286864) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 12101532530700077006856) (lf 1062940781927301158) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 16443580645) (lf 7674728330355460833316) (lf 16443580645) (lf 16443580645))) (node (node (lf 1122313) (lf 3285391) (lf 1122313) (lf 1122313)) (node (lf 64324987412517) (lf 112162266251316) (lf 64324987412517) (lf 64324987412517)) (node (lf 16040730827) (lf 129756868862060) (lf 16040730827) (lf 16040730827)) (node (lf 139104127639757) (lf 9002947957855609290808) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1946329107) (lf 1080971123422527516) (lf 1946329107) (lf 1946329107)) (node (lf 12953526453) (lf 9298239972726016966702) (lf 12953526453) (lf 12953526453)) (node (lf 1098999269854691524) (lf 792714907673067532) (lf 1098999269854691524) (lf 1098999269854691524)) (lf 16443662515)) (node (node (lf 12148056197) (lf 107214598553654) (lf 12148056197) (lf 12148056197)) (node (lf 175926223028280) (lf 1130531058946473992) (lf 175926223028280) (lf 175926223028280)) (node (lf 8389369933) (lf 972878684514353172) (lf 8389369933) (lf 8389369933)) (lf 16980484285))) (node (node (node (lf 1597579) (lf 3227973) (lf 1597579) (lf 1597579)) (node (lf 8707709974640019669132) (lf 105563585773596) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 128106595131529) (lf 129754184507500) (lf 128106595131529) (lf 128106595131529)) (node (lf 7986798663) (lf 1108004266595762212) (lf 7986798663) (lf 7986798663))) (node (node (lf 1155085) (lf 3187075) (lf 1155085) (lf 1155085)) (node (lf 9002857885867424759956) (lf 117660629778496) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 999913480043151502) (lf 6789032397843495747592) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 9298226494919463764140) (lf 9076861041537218084932) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 117657878806662) (lf 12885450816) (lf 117657878806662) (lf 117657878806662)) (node (lf 2056381) (lf 963870384271835190) (lf 2056381) (lf 2056381)) (node (lf 135804653084887) (lf 1098975075497836556) (lf 135804653084887) (lf 135804653084887)) (lf 16980549861)) (node (node (lf 12282290311) (lf 1135017065582231619) (lf 12282290311) (lf 12282290311)) (node (lf 1630403) (lf 1130531059349127182) (lf 1630403) (lf 1630403)) (node (lf 8523604055) (lf 9076536757075279380502) (lf 8523604055) (lf 8523604055)) (lf 3162371))) (node (node (node (lf 10000343173) (lf 3539277) (lf 10000343173) (lf 10000343173)) (node (lf 131403384938639) (lf 7896026204447548293148) (lf 131403384938639) (lf 131403384938639)) (node (lf 1925323) (lf 1130537659237564472) (lf 1925323) (lf 1925323)) (node (lf 7584161893) (lf 1071957878195994680) (lf 7584161893) (lf 7584161893))) (node (node (lf 112711552835717) (lf 85766403489808) (lf 112711552835717) (lf 112711552835717)) (node (lf 135802102669491) (lf 131955757547606) (lf 135802102669491) (lf 135802102669491)) (node (lf 12396644407632368042000) (lf 972868788104249352) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 16175194287) (lf 9076861048134287851600) (lf 16175194287) (lf 16175194287))) (node (node (lf 1269907) (lf 16107724912) (lf 1269907) (lf 1269907)) (node (lf 4094074925) (lf 8265105227498765598796) (lf 4094074925) (lf 4094074925)) (node (lf 15101272279) (lf 792714907807285262) (lf 15101272279) (lf 15101272279)) (lf 113039213249465437307715638)) (node (node (lf 11879620745) (lf 1080987068958376032) (lf 11879620745) (lf 11879620745)) (node (lf 15369543813) (lf 1130494776001740822) (lf 15369543813) (lf 15369543813)) (node (lf 1843409) (lf 9076734915458884042774) (lf 1843409) (lf 1843409)) (lf 3195149))) (node (node (node (lf 2617368583) (lf 3490145) (lf 2617368583) (lf 2617368583)) (node (lf 16174817457) (lf 131952938975276) (lf 16174817457) (lf 16174817457)) (node (lf 130305886871749) (lf 138003206422598) (lf 130305886871749) (lf 130305886871749)) (node (lf 15906726059) (lf 130856380661870) (lf 15906726059) (lf 15906726059))) (node (node (lf 44531361898509) (lf 131954482479120) (lf 44531361898509) (lf 44531361898509)) (node (lf 9076653869361651826838) (lf 7527172396562072010796) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14430134419) (lf 8707745983091911983112) (lf 14430134419) (lf 14430134419)) (lf 132507192074417)) (node (node (lf 15033958556) (lf 1135001675037114412) (lf 15033958556) (lf 15033958556)) (node (lf 1564735) (lf 1130484879457419272) (lf 1564735) (lf 1564735)) (node (lf 2056413) (lf 8707800029585975410702) (lf 2056413) (lf 2056413)) (lf 206715971502136)) (node (node (lf 3154485291) (lf 14362001424) (lf 3154485291) (lf 3154485291)) (node (lf 8486466154191170060422) (lf 882795697320525860) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1925315) (lf 891809494249029668) (lf 1925315) (lf 1925315)) (lf 3227941)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391803) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 130303739125901) (lf 963880277192015888) (lf 130303739125901) (lf 130303739125901)) (node (lf 110514274869385) (lf 101166882185272) (lf 110514274869385) (lf 110514274869385)) (node (lf 15906676933) (lf 8560181053094384680996) (lf 15906676933) (lf 15906676933))) (node (node (lf 9740205138888510980100) (lf 3457393) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 64324987297813) (lf 138550545711156) (lf 64324987297813) (lf 64324987297813)) (node (lf 14027382927) (lf 1062977065811017832) (lf 14027382927) (lf 14027382927)) (node (lf 132507057823917) (lf 9076861034940148318264) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 12147925139) (lf 107212853723164) (lf 12147925139) (lf 12147925139)) (node (lf 499755) (lf 8264961099116549947444) (lf 499755) (lf 499755)) (node (lf 1098999269451923604) (lf 6789140486433576091660) (lf 1098999269451923604) (lf 1098999269451923604)) (lf 9224480056519836713138)) (node (node (lf 125906229502117) (lf 918839882200670272) (lf 125906229502117) (lf 125906229502117)) (node (lf 1581247) (lf 1130537656016338952) (lf 1581247) (lf 1581247)) (node (lf 15101305037) (lf 1044953870738718740) (lf 15101305037) (lf 15101305037)) (lf 14093884496544902398014))) (node (node (node (lf 1089541) (lf 3211591) (lf 1089541) (lf 1089541)) (node (lf 61026049810471) (lf 123155772080156) (lf 61026049810471) (lf 61026049810471)) (node (lf 128107668906121) (lf 134152231018612) (lf 128107668906121) (lf 128107668906121)) (node (lf 16577798375) (lf 936845490657034278) (lf 16577798375) (lf 16577798375))) (node (node (lf 42332338626565) (lf 3416479) (lf 42332338626565) (lf 42332338626565)) (node (lf 1499191) (lf 112163608428616) (lf 1499191) (lf 1499191)) (node (lf 1071978770662473870) (lf 6789041405042750504968) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 62129856929839) (lf 1044953874094161990) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 963870385950048390) (lf 13690830915) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 2056383) (lf 900825487046672448) (lf 2056383) (lf 2056383)) (node (lf 135804250415255) (lf 972878683977482252) (lf 135804250415255) (lf 135804250415255)) (lf 1135041812513980596)) (node (node (lf 8486322024707295297670) (lf 963882481382768716) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 11953940561512800755778) (lf 96767426330644) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 1843297) (lf 936845489583292438) (lf 1843297) (lf 1843297)) (lf 3293443))) (node (node (node (lf 11074117765) (lf 3424599) (lf 11074117765) (lf 11074117765)) (node (lf 8781505959783715651726) (lf 864776898818342940) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 59928820162629) (lf 936856485035114564) (lf 59928820162629) (lf 59928820162629)) (node (lf 16175145191) (lf 936856486444400708) (lf 16175145191) (lf 16175145191))) (node (node (lf 918828891447050372) (lf 107213926793232) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 135802102669463) (lf 138553498501216) (lf 135802102669463) (lf 135802102669463)) (node (lf 15101206729) (lf 936845488643768328) (lf 15101206729) (lf 15101206729)) (node (lf 1974385) (lf 1108015265201700972) (lf 1974385) (lf 1974385))) (node (node (lf 10478164998020038606868) (lf 1335422) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 8389107757) (lf 8855446073854818779212) (lf 8389107757) (lf 8389107757)) (node (lf 123159866687688) (lf 6789140487533087719438) (lf 123159866687688) (lf 123159866687688)) (lf 135805928259766)) (node (node (lf 15637717129) (lf 783712100156669968) (lf 15637717129) (lf 15637717129)) (node (lf 12027736542807803314182) (lf 882790749182656534) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 843843) (lf 792724804888477732) (lf 843843) (lf 843843)) (lf 3408145))) (node (node (node (lf 4765048839) (lf 3195235) (lf 4765048839) (lf 4765048839)) (node (lf 7717969971) (lf 100067235512366) (lf 7717969971) (lf 7717969971)) (node (lf 114912724033677) (lf 1130537660177088582) (lf 114912724033677) (lf 114912724033677)) (node (lf 1941613) (lf 1071986465498316908) (lf 1941613) (lf 1941613))) (node (node (lf 1225023080250851340) (lf 10940022812) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 3825655861) (lf 918828890439909420) (lf 3825655861) (lf 3825655861)) (node (lf 14564352149) (lf 972891877848776712) (lf 14564352149) (lf 14564352149)) (lf 16175177961)) (node (node (lf 319523) (lf 1135002774548742190) (lf 319523) (lf 319523)) (node (lf 4228309039) (lf 96767426232328) (lf 4228309039) (lf 4228309039)) (node (lf 2056415) (lf 792716007721582612) (lf 2056415) (lf 2056415)) (lf 1007723)) (node (node (lf 11611234443) (lf 1032208) (lf 11611234443) (lf 11611234443)) (node (lf 40136939708425) (lf 1062939682415673380) (lf 40136939708425) (lf 40136939708425)) (node (lf 8929278100447367282850) (lf 1062946280089419812) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3211559)))) (node (node (node (node (lf 1335429) (lf 3408193) (lf 1335429) (lf 1335429)) (node (lf 130304007577741) (lf 1135019264605519888) (lf 130304007577741) (lf 130304007577741)) (node (lf 128107668906183) (lf 108863463579718) (lf 128107668906183) (lf 128107668906183)) (node (lf 15369543845) (lf 972891879727824932) (lf 15369543845) (lf 15369543845))) (node (node (lf 1138699) (lf 3252619) (lf 1138699) (lf 1138699)) (node (lf 134702322573477) (lf 112162400469046) (lf 134702322573477) (lf 134702322573477)) (node (lf 16040681671) (lf 1130538761970434152) (lf 16040681671) (lf 16040681671)) (node (lf 139104127590605) (lf 972891881875308612) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 12147925125) (lf 11678277678) (lf 12147925125) (lf 12147925125)) (node (lf 516123) (lf 864790092957876276) (lf 516123) (lf 516123)) (node (lf 12618104422856248672326) (lf 8560027917512914272268) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 68727329415221)) (node (node (lf 56628540203047) (lf 1135012670153392192) (lf 56628540203047) (lf 56628540203047)) (node (lf 12953526449) (lf 96767426265100) (lf 12953526449) (lf 12953526449)) (node (lf 2072797) (lf 792723704437309462) (lf 2072797) (lf 2072797)) (lf 16980385985))) (node (node (node (lf 4630585349) (lf 3424585) (lf 4630585349) (lf 4630585349)) (node (lf 11142328850567594852366) (lf 6420241642551826022428) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 8560262138234951729288) (lf 1130511270958104632) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16040911047) (lf 8707908129171172032550) (lf 16040911047) (lf 16040911047))) (node (node (lf 42334217805837) (lf 3539325) (lf 42334217805837) (lf 42334217805837)) (node (lf 65424633258023) (lf 138551887888456) (lf 65424633258023) (lf 65424633258023)) (node (lf 44535388905489) (lf 7305586267904576503816) (lf 44535388905489) (lf 44535388905489)) (node (lf 69826438324271) (lf 9076861042636729712710) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 3825377289) (lf 14362001475) (lf 3825377289) (lf 3825377289)) (node (lf 1400987) (lf 1135012667670364224) (lf 1400987) (lf 1400987)) (node (lf 122609976533143) (lf 972886380558991372) (lf 122609976533143) (lf 122609976533143)) (lf 8523800679)) (node (node (lf 15637733541) (lf 1135019264605519939) (lf 15637733541) (lf 15637733541)) (node (lf 11953940561512599404548) (lf 1130511268542185492) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1585320401457348688) (lf 1107982275423682582) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3449251))) (node (node (node (lf 13221798021) (lf 3359067) (lf 13221798021) (lf 13221798021)) (node (lf 106114751783085) (lf 95669054717996) (lf 106114751783085) (lf 106114751783085)) (node (lf 100344827939109294114947140) (lf 1044942876092203076) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15638241481) (lf 118761215885392) (lf 15638241481) (lf 15638241481))) (node (node (lf 1171471) (lf 105557613084688) (lf 1171471) (lf 1171471)) (node (lf 105015642742935) (lf 16912466044) (lf 105015642742935) (lf 105015642742935)) (node (lf 132505178579145) (lf 7674674271766769500168) (lf 132505178579145) (lf 132505178579145)) (node (lf 62129722695761) (lf 9076861061328427384936) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 14832345237) (lf 864785697394393132) (lf 14832345237) (lf 14832345237)) (node (lf 12953559197) (lf 1080981566769725526) (lf 12953559197) (lf 12953559197)) (node (lf 761883) (lf 9002749776382260445198) (lf 761883) (lf 761883)) (lf 1112522164304265398)) (node (node (lf 15637880969) (lf 85770362912784) (lf 15637880969) (lf 15637880969)) (node (lf 15503794375) (lf 1044920335768289302) (lf 15503794375) (lf 15503794375)) (node (lf 1990885) (lf 7674593222366639472676) (lf 1990885) (lf 1990885)) (lf 3490073))) (node (node (node (lf 13355786375) (lf 3178857) (lf 13355786375) (lf 13355786375)) (node (lf 16308936883) (lf 117659421818926) (lf 16308936883) (lf 16308936883)) (node (lf 121509793800333) (lf 1044949473161969744) (lf 121509793800333) (lf 121509793800333)) (node (lf 68727060930637) (lf 8560172056890246201400) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1543675923) (lf 810737553593761820) (lf 1543675923) (lf 1543675923)) (node (lf 466999) (lf 7527091332868290822190) (lf 466999) (lf 466999)) (node (lf 16443482329) (lf 1062968268442927112) (lf 16443482329) (lf 16443482329)) (lf 16175145169)) (node (node (lf 1400995) (lf 1008913530995081268) (lf 1400995) (lf 1400995)) (node (lf 12953575599) (lf 1130511267736879112) (lf 12953575599) (lf 12953575599)) (node (lf 1728667) (lf 6789140490831622602772) (lf 1728667) (lf 1728667)) (lf 2072701)) (node (node (lf 8633859947400709554314) (lf 900814488306286608) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57729796874309) (lf 1130538757407031332) (lf 57729796874309) (lf 57729796874309)) (node (lf 7047258181) (lf 7231952429390097743908) (lf 7047258181) (lf 7047258181)) (lf 3326247)))) (node (node (node (node (lf 1335431) (lf 3522881) (lf 1335431) (lf 1335431)) (node (lf 6936768500368374268044) (lf 138546921832464) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 128107132035269) (lf 14496956571) (lf 128107132035269) (lf 128107132035269)) (node (lf 7047274567) (lf 1044953871812460580) (lf 7047274567) (lf 7047274567))) (node (node (lf 13624254603) (lf 3424633) (lf 13624254603) (lf 13624254603)) (node (lf 103915996881045) (lf 138550679928886) (lf 103915996881045) (lf 103915996881045)) (node (lf 14966907023) (lf 1130538762238869612) (lf 14966907023) (lf 14966907023)) (node (lf 9298240007368016167116) (lf 1044953873959944260) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 5838921751) (lf 12215148598) (lf 5838921751) (lf 5838921751)) (node (lf 1564861) (lf 7896071254737473241142) (lf 1564861) (lf 1564861)) (node (lf 12618104422856248573974) (lf 828759097855115276) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 13724936101522781798452)) (node (node (lf 88859811120685952352403462) (lf 918844288233209928) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 581699) (lf 1062934733606715404) (lf 581699) (lf 581699)) (node (lf 16980353181) (lf 7674584207470803320854) (lf 16980353181) (lf 16980353181)) (lf 16913268928))) (node (node (node (lf 2483200005) (lf 3391821) (lf 2483200005) (lf 2483200005)) (node (lf 96218744414351) (lf 774704906270769180) (lf 96218744414351) (lf 96218744414351)) (node (lf 7181279307) (lf 1130531062167699512) (lf 7181279307) (lf 7181279307)) (node (lf 15503777959) (lf 936849889374634040) (lf 15503777959) (lf 15503777959))) (node (node (lf 112710479093899) (lf 3441023) (lf 112710479093899) (lf 112710479093899)) (node (lf 93696104730989123407855638) (lf 131955086458956) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 62128917192777) (lf 972867688592605192) (lf 62128917192777) (lf 62128917192777)) (node (lf 16175194347) (lf 1098997070293794896) (lf 16175194347) (lf 16175194347))) (node (node (lf 153935386148872) (lf 15033983072) (lf 153935386148872) (lf 153935386148872)) (node (lf 4362575925) (lf 8855401035659521736776) (lf 4362575925) (lf 4362575925)) (node (lf 9076798002144061571222) (lf 1062968268711362572) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 7986667575)) (node (node (lf 12416508041) (lf 1080981571400237142) (lf 12416508041) (lf 12416508041)) (node (lf 15369576645) (lf 1130531059751780372) (lf 15369576645) (lf 15369576645)) (node (lf 1843421) (lf 7674728322658879438870) (lf 1843421) (lf 1843421)) (lf 3178761))) (node (node (node (lf 1543577607) (lf 3375457) (lf 1543577607) (lf 1543577607)) (node (lf 132504104607919) (lf 109962706092076) (lf 132504104607919) (lf 132504104607919)) (node (lf 100344827939107644646129676) (lf 1130537660042870852) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7449960491) (lf 1098992670099800144) (lf 7449960491) (lf 7449960491))) (node (node (lf 11745222795) (lf 112163272884240) (lf 11745222795) (lf 11745222795)) (node (lf 7010591510958326464662) (lf 783720901618548780) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1761491) (lf 7305793433487435923464) (lf 1761491) (lf 1761491)) (lf 132507192107241)) (node (node (lf 15101075613) (lf 963877534184423468) (lf 15101075613) (lf 15101075613)) (node (lf 16980091061) (lf 129752774959212) (lf 16980091061) (lf 16980091061)) (node (lf 104576584825608356753915930) (lf 118759068123150) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 7852597305)) (node (node (lf 1044936279761125512) (lf 12214255632) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 127007083520135) (lf 1130538756467507222) (lf 127007083520135) (lf 127007083520135)) (node (lf 1990887) (lf 9002758795676143108132) (lf 1990887) (lf 1990887)) (lf 3490077))) (node (node (node (lf 11208417415) (lf 3359083) (lf 11208417415) (lf 11208417415)) (node (lf 8929043885775664726162) (lf 11677974574) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8707854109071898132620) (lf 1130537660848177232) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 68726792233005) (lf 972891881070002232) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 14161207443) (lf 900827138327379996) (lf 14161207443) (lf 14161207443)) (node (lf 532537) (lf 864786794422992942) (lf 532537) (lf 532537)) (node (lf 16443449493) (lf 8707908112678497615880) (lf 16443449493) (lf 16443449493)) (lf 8892402629997261095088)) (node (node (lf 10773348927598900822020) (lf 900819991971561526) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1441187619047702584) (lf 1130517864806744072) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1810525) (lf 828759098391986196) (lf 1810525) (lf 1810525)) (lf 14020088513050138345532)) (node (node (lf 11068532865973856059428) (lf 864790088797028368) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 12101532530700077023300) (lf 1130511269750145062) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 7852564549) (lf 8560118002699601379364) (lf 7852564549) (lf 7852564549)) (lf 3359023))))) (node (node (node (node (node (lf 90119) (lf 3359031) (lf 90119) (lf 90119)) (node (lf 97318390292621) (lf 1135012667535654928) (lf 97318390292621) (lf 97318390292621)) (node (lf 114912455614661) (lf 1130534359494672422) (lf 114912455614661) (lf 114912455614661)) (node (lf 15638241477) (lf 972885282657959972) (lf 15638241477) (lf 15638241477))) (node (node (lf 1140924423) (lf 3342703) (lf 1140924423) (lf 1140924423)) (node (lf 31339638464533) (lf 117659824472116) (lf 31339638464533) (lf 31339638464533)) (node (lf 14027415695) (lf 130856380489838) (lf 14027415695) (lf 14027415695)) (node (lf 139104127639725) (lf 1044953873154637880) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 3557007381) (lf 1134996726765027356) (lf 3557007381) (lf 3557007381)) (node (lf 105565532897460) (lf 1135002772065714222) (lf 105565532897460) (lf 105565532897460)) (node (lf 990910679371776148) (lf 792716007184711692) (lf 990910679371776148) (lf 990910679371776148)) (lf 16577880275)) (node (node (lf 15369412773) (lf 900825483422752832) (lf 15369412773) (lf 15369412773)) (node (lf 175926223011896) (lf 1062934733338279944) (lf 175926223011896) (lf 175926223011896)) (node (lf 6241755165) (lf 9002893894868871446548) (lf 6241755165) (lf 6241755165)) (lf 9335178535360133824700))) (node (node (node (lf 1335443) (lf 3293509) (lf 1335443) (lf 1335443)) (node (lf 8707709976289488437388) (lf 109961632350236) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 128107668971721) (lf 138004548419692) (lf 128107668971721) (lf 128107668971721)) (node (lf 7986798631) (lf 8707908128071660404772) (lf 7986798631) (lf 7986798631))) (node (node (lf 15944059559947) (lf 3219847) (lf 15944059559947) (lf 15944059559947)) (node (lf 9002839869819446395028) (lf 131954281152576) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1071971074081079438) (lf 7674476113383164837896) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 9298240007367613317292) (lf 972891882009526342) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 117659959222418) (lf 13422362691) (lf 117659959222418) (lf 117659959222418)) (node (lf 1564851) (lf 8855446061760190873654) (lf 1564851) (lf 1564851)) (node (lf 122610110881943) (lf 1107982274752593932) (lf 122610110881943) (lf 122610110881943)) (lf 139104664461493)) (node (node (lf 15503646887) (lf 1135017070347386952) (lf 15503646887) (lf 15503646887)) (node (lf 1663171) (lf 1062934733740933134) (lf 1663171) (lf 1663171)) (node (lf 15101321431) (lf 7305658333195195957270) (lf 15101321431) (lf 15101321431)) (lf 3187075))) (node (node (node (lf 11074084997) (lf 3244369) (lf 11074084997) (lf 11074084997)) (node (lf 7010555477762724118670) (lf 819740902544556060) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1663115) (lf 1130538758749208632) (lf 1663115) (lf 1663115)) (node (lf 7584161865) (lf 1098979475960266808) (lf 7584161865) (lf 7584161865))) (node (node (lf 112711552966797) (lf 1335312) (lf 112711552966797) (lf 112711552966797)) (node (lf 105015777091735) (lf 138552827412566) (lf 105015777091735) (lf 105015777091735)) (node (lf 14027432137) (lf 828759097586679816) (lf 14027432137) (lf 14027432137)) (node (lf 16040943791) (lf 1062977069904658536) (lf 16040943791) (lf 16040943791))) (node (node (lf 1269899) (lf 16912769148) (lf 1269899) (lf 1269899)) (node (lf 4094074909) (lf 8855401037858544992332) (lf 4094074909) (lf 4094074909)) (node (lf 14564384969) (lf 6051207674188580175886) (lf 14564384969) (lf 14564384969)) (lf 135805995245751)) (node (node (lf 15637815461) (lf 131954482593904) (lf 15637815461) (lf 15637815461)) (node (lf 8412634141899923931268) (lf 96767426347030) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 843877) (lf 1044953870872936470) (lf 843877) (lf 843877)) (lf 3244301))) (node (node (node (lf 4764852231) (lf 3514795) (lf 4764852231) (lf 4764852231)) (node (lf 1080969475564880044) (lf 138550008840236) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 112713566560397) (lf 1044943975603830854) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040943819) (lf 135254427172982) (lf 16040943819) (lf 16040943819))) (node (node (lf 44531361898505) (lf 138546787147792) (lf 44531361898505) (lf 44531361898505)) (node (lf 9076653868811560468630) (lf 900814491930394668) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16309182611) (lf 7674737322161552801800) (lf 16309182611) (lf 16309182611)) (lf 16175194321)) (node (node (lf 1835200) (lf 864786796906020910) (lf 1835200) (lf 1835200)) (node (lf 4362592311) (lf 1130485978969063432) (lf 4362592311) (lf 4362592311)) (node (lf 1810587) (lf 1044953870336065550) (lf 1810587) (lf 1810587)) (lf 2056315)) (node (node (lf 7181017131) (lf 15033171984) (lf 7181017131) (lf 7181017131)) (node (lf 1646665) (lf 1130512369127571492) (lf 1646665) (lf 1646665)) (node (lf 1925283) (lf 936845490522816548) (lf 1925283) (lf 1925283)) (lf 3309861)))) (node (node (node (node (lf 1106053) (lf 3473723) (lf 1106053) (lf 1106053)) (node (lf 97318390243469) (lf 1008916274136809488) (lf 97318390243469) (lf 97318390243469)) (node (lf 119311039013063) (lf 138001058758712) (lf 119311039013063) (lf 119311039013063)) (node (lf 15906676901) (lf 8781541981979301953572) (lf 15906676901) (lf 15906676901))) (node (node (lf 13490004103) (lf 3482023) (lf 13490004103) (lf 13490004103)) (node (lf 93089501971846011145191444) (lf 12080627764) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 16040845521) (lf 1130533264412213352) (lf 16040845521) (lf 16040845521)) (node (lf 139104396091597) (lf 7674737355146901635140) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 99516339626117) (lf 11544059948) (lf 99516339626117) (lf 99516339626117)) (node (lf 499739) (lf 9297978767246163886132) (lf 499739) (lf 499739)) (node (lf 1098999269854576788) (lf 7231862344203410636812) (lf 1098999269854576788) (lf 1098999269854576788)) (lf 2007157)) (node (node (lf 8412526040113556504708) (lf 918841539252813888) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12953559217) (lf 1130538755527983112) (lf 12953559217) (lf 12953559217)) (node (lf 16980386013) (lf 8707908119275567382548) (lf 16980386013) (lf 16980386013)) (lf 14093884496544365527102))) (node (node (node (lf 872488965) (lf 3293511) (lf 872488965) (lf 872488965)) (node (lf 34637770711055) (lf 131951865233436) (lf 34637770711055) (lf 34637770711055)) (node (lf 8560262142083443769540) (lf 138005085290612) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15638257863) (lf 1107982276497424422) (lf 15638257863) (lf 15638257863))) (node (node (lf 24740957921293) (lf 3441021) (lf 24740957921293) (lf 24740957921293)) (node (lf 31339772698647) (lf 117661166649416) (lf 31339772698647) (lf 31339772698647)) (node (lf 1712209) (lf 972855593964519432) (lf 1712209) (lf 1712209)) (node (lf 69826572574823) (lf 1062968272603676742) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1543675913) (lf 13691805772) (lf 1543675913) (lf 1543675913)) (node (lf 1466539) (lf 9298077853035035983936) (lf 1466539) (lf 1466539)) (node (lf 135804116164807) (lf 8707691942095406694412) (lf 135804116164807) (lf 135804116164807)) (lf 2023543)) (node (node (lf 11879637157) (lf 963882483530252364) (lf 11879637157) (lf 11879637157)) (node (lf 11953832472922519257092) (lf 138000521658388) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1585320401457348688) (lf 118759068188694) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3326211))) (node (node (node (lf 13221601413) (lf 3473751) (lf 13221601413) (lf 13221601413)) (node (lf 8781505959783715618958) (lf 7527172387765978988572) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 44535388872717) (lf 1130517868833275972) (lf 44535388872717) (lf 44535388872717)) (node (lf 15638257865) (lf 118760410579012) (lf 15638257865) (lf 15638257865))) (node (node (lf 918828892453707914) (lf 98966985670672) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 100617327796375) (lf 15033417824) (lf 100617327796375) (lf 100617327796375)) (node (lf 16174948553) (lf 118759068073992) (lf 16174948553) (lf 16174948553)) (node (lf 62129856946281) (lf 1108019663248212084) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10478164998020038606860) (lf 1032259) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 8389107741) (lf 9298167931624653324364) (lf 8389107741) (lf 8389107741)) (node (lf 778333) (lf 7305649321597894688782) (lf 778333) (lf 778333)) (lf 135805928128694)) (node (node (lf 12416589961) (lf 864776894657298448) (lf 12416589961) (lf 12416589961)) (node (lf 98531217821732469624815622) (lf 1130511268676403222) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 106994141370981130044981282) (lf 6789149506826970382372) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3457297))) (node (node (node (lf 9597689991) (lf 3260771) (lf 9597689991) (lf 9597689991)) (node (lf 92487031301390908245950482) (lf 105564793733166) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 121510062301325) (lf 1130538759688732742) (lf 121510062301325) (lf 121510062301325)) (node (lf 62129722712141) (lf 1099008063262589036) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 1225023080250851336) (lf 10469531676) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 3825655861) (lf 8855446056262632734764) (lf 3825655861) (lf 3825655861)) (node (lf 16443400389) (lf 8560226073697495678984) (lf 16443400389) (lf 16443400389)) (lf 132507057856721)) (node (node (lf 417827) (lf 864790095440904244) (lf 417827) (lf 417827)) (node (lf 8523341879) (lf 138000521560072) (lf 8523341879) (lf 8523341879)) (node (lf 1826971) (lf 972859992816402452) (lf 1826971) (lf 1826971)) (lf 2072827)) (node (node (lf 15772000427) (lf 783720896249823248) (lf 15772000427) (lf 15772000427)) (node (lf 57729796874311) (lf 1130533259848810532) (lf 57729796874311) (lf 57729796874311)) (node (lf 1876069) (lf 1071953479344177188) (lf 1876069) (lf 1876069)) (lf 3227943)))) (node (node (node (node (lf 1597573) (lf 3440961) (lf 1597573) (lf 1597573)) (node (lf 103915460010125) (lf 112158642372624) (lf 103915460010125) (lf 103915460010125)) (node (lf 119310502125705) (lf 138001998282822) (lf 119310502125705) (lf 119310502125705)) (node (lf 9003074085041038983332) (lf 8560226089090658467876) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 1006739467) (lf 3309943) (lf 1006739467) (lf 1006739467)) (node (lf 134702322573461) (lf 117659958689846) (lf 134702322573461) (lf 134702322573461)) (node (lf 13624729743) (lf 1071986464089030764) (lf 13624729743) (lf 13624729743)) (node (lf 139104127590573) (lf 8560226106682844512324) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 810733704834072708) (lf 13087653934) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 417835) (lf 8265042163909842763828) (lf 417835) (lf 417835)) (node (lf 12617996332616565440534) (lf 8781388846397831544844) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 8389566517)) (node (node (lf 10847144912193109418018) (lf 1135014321366990912) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 1581241) (lf 138000521592844) (lf 1581241) (lf 1581241)) (node (lf 1810589) (lf 6789140491931134230550) (lf 1810589) (lf 1810589)) (lf 16175079617))) (node (node (node (lf 1409392645) (lf 3457353) (lf 1409392645) (lf 1409392645)) (node (lf 97318524477583) (lf 7084324429206577840156) (lf 97318524477583) (lf 97318524477583)) (node (lf 8560262142083443769480) (lf 1130512370469748792) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16040911015) (lf 9076861025044543668262) (lf 16040911015) (lf 16040911015))) (node (node (lf 81000833945388945089052676) (lf 3359103) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 65425170161703) (lf 13422805064) (lf 65425170161703) (lf 65425170161703)) (node (lf 62128917192781) (lf 972859992011096072) (lf 62128917192781) (lf 62128917192781)) (node (lf 69826438291503) (lf 1044953874765250640) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 153933104447496) (lf 14362894422) (lf 153933104447496) (lf 153933104447496)) (node (lf 2056363) (lf 8855355999663247949896) (lf 2056363) (lf 2056363)) (node (lf 135804116066455) (lf 972891878117212172) (lf 135804116066455) (lf 135804116066455)) (lf 8523800663)) (node (node (lf 12416589991) (lf 1135019269370642508) (lf 12416589991) (lf 12416589991)) (node (lf 13758963909) (lf 1130512368053829652) (lf 13758963909) (lf 13758963909)) (node (lf 193520556818512) (lf 7674674279463350894614) (lf 193520556818512) (lf 193520556818512)) (lf 3482023))) (node (node (node (lf 7231862348606289805445) (lf 3391835) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 132503030849709) (lf 98967589650476) (lf 132503030849709) (lf 132503030849709)) (node (lf 100344237589254090412032012) (lf 1130531062973005892) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16175145161) (lf 1044949474571255888) (lf 16175145161) (lf 16175145161))) (node (node (lf 25839664226311) (lf 109955995164688) (lf 25839664226311) (lf 25839664226311)) (node (lf 135802505322663) (lf 6641611587432091074604) (lf 135802505322663) (lf 135802505322663)) (node (lf 132506252353741) (lf 972878683709046792) (lf 132506252353741) (lf 132506252353741)) (node (lf 1657386792662171728) (lf 9076870070726705397868) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 12684861581) (lf 900827139401121836) (lf 12684861581) (lf 12684861581)) (node (lf 16980123837) (lf 9298240000213807661152) (lf 16980123837) (lf 16980123837)) (node (lf 778323) (lf 9076536752677232869390) (lf 778323) (lf 778323)) (lf 7986913385)) (node (node (lf 828759099600830600) (lf 11543085072) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 13490512007) (lf 1130531059885998102) (lf 13490512007) (lf 13490512007)) (node (lf 1876163) (lf 972868789983297572) (lf 1876163) (lf 1876163)) (lf 3375389))) (node (node (node (lf 10134610055) (lf 3211625) (lf 10134610055) (lf 10134610055)) (node (lf 12282388627) (lf 123156980039726) (lf 12282388627) (lf 12282388627)) (node (lf 130305886822541) (lf 1130531063778312272) (lf 130305886822541) (lf 130305886822541)) (node (lf 68727060930605) (lf 8707746009480191049784) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 10134659219) (lf 864780749122306076) (lf 10134659219) (lf 10134659219)) (node (lf 4362543157) (lf 7896026214343152943150) (lf 4362543157) (lf 4362543157)) (node (lf 14832836757) (lf 1071975467697684488) (lf 14832836757) (lf 14832836757)) (lf 16175145137)) (node (node (lf 1466531) (lf 1080971125033140276) (lf 1466531) (lf 1466531)) (node (lf 12819292335) (lf 891797947497889800) (lf 12819292335) (lf 12819292335)) (node (lf 2056395) (lf 7305649324896429572116) (lf 2056395) (lf 2056395)) (lf 14020088513050675347548)) (node (node (lf 1417261) (lf 94566456066064) (lf 1417261) (lf 1417261)) (node (lf 44535120437257) (lf 96768164585510) (lf 44535120437257) (lf 44535120437257)) (node (lf 7047258149) (lf 7305739405685070168100) (lf 7047258149) (lf 7047258149)) (lf 3375405)))) (node (node (node (node (lf 1597575) (lf 3547567) (lf 1597575) (lf 1597575)) (node (lf 8707709976289488486564) (lf 94568469331996) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 114912455598217) (lf 16846094512) (lf 114912455598217) (lf 114912455598217)) (node (lf 7047274535) (lf 1062968270321975332) (lf 7047274535) (lf 7047274535))) (node (node (lf 11476787339) (lf 3449251) (lf 11476787339) (lf 11476787339)) (node (lf 134702322458773) (lf 12214845494) (lf 134702322458773) (lf 134702322458773)) (node (lf 16040648847) (lf 1130537662861443182) (lf 16040648847) (lf 16040648847)) (node (lf 9298240007368016167084) (lf 1062968272469459012) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 118209782145171) (lf 12214362166) (lf 118209782145171) (lf 118209782145171)) (node (lf 1548467) (lf 864791192469504054) (lf 1548467) (lf 1548467)) (node (lf 119311441748167) (lf 936845488912203788) (lf 119311441748167) (lf 119311441748167)) (lf 16980549875)) (node (node (lf 12282355879) (lf 963880284506996808) (lf 12282355879) (lf 12282355879)) (node (lf 614467) (lf 96767426281486) (lf 614467) (lf 614467)) (node (lf 1826911) (lf 972867689532129302) (lf 1826911) (lf 1826911)) (lf 138554573062336))) (node (node (node (lf 4630683653) (lf 3440973) (lf 4630683653) (lf 4630683653)) (node (lf 131403384971407) (lf 783712105525526556) (lf 131403384971407) (lf 131403384971407)) (node (lf 1679563) (lf 1062950677531951160) (lf 1679563) (lf 1679563)) (node (lf 9076870068535266164902) (lf 118759605272632) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 112711552835723) (lf 3473791) (lf 112711552835723) (lf 112711552835723)) (node (lf 93696104703966975552176150) (lf 138552156323916) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 53331750363153) (lf 792724803009429512) (lf 53331750363153) (lf 53331750363153)) (node (lf 132507192090799) (lf 1108004269548552272) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1269787) (lf 16107044899) (lf 1269787) (lf 1269787)) (node (lf 4362575917) (lf 9298239987019668127816) (lf 4362575917) (lf 4362575917)) (node (lf 9076770979996205891734) (lf 1098997065730392076) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 69826975260759)) (node (node (lf 15637880999) (lf 1135024764781297750) (lf 15637880999) (lf 15637880999)) (node (lf 13490495621) (lf 1062934734143586324) (lf 13490495621) (lf 13490495621)) (node (lf 15101272273) (lf 972886381230080022) (lf 15101272273) (lf 15101272273)) (lf 3211529))) (node (node (node (lf 2617319431) (lf 3408225) (lf 2617319431) (lf 2617319431)) (node (lf 12953460909) (lf 112161729380396) (lf 12953460909) (lf 12953460909)) (node (lf 100344827939109294114897932) (lf 1130538759554515012) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 109412288176133265261412394) (lf 1107999869354557520) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 11745222791) (lf 123156241842192) (lf 11745222791) (lf 11745222791)) (node (lf 9076653869361651925158) (lf 7527082324569524437036) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1990867) (lf 7674728314962298044424) (lf 1990867) (lf 1990867)) (lf 16175194349)) (node (node (lf 1573020) (lf 1008900885470511148) (lf 1573020) (lf 1573020)) (node (lf 12684992669) (lf 138004682096667) (lf 12684992669) (lf 12684992669)) (node (lf 1827037) (lf 7674674275065304383502) (lf 1827037) (lf 1827037)) (lf 1693418338862825528)) (node (node (lf 1044936280432230536) (lf 12885426192) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 15503909063) (lf 96768030367780) (lf 15503909063) (lf 15503909063)) (node (lf 1892547) (lf 9076545771971115532324) (lf 1892547) (lf 1892547)) (lf 3522845))) (node (node (node (lf 13355901063) (lf 3178861) (lf 13355901063) (lf 13355901063)) (node (lf 1482805) (lf 100067638165556) (lf 1482805) (lf 1482805)) (node (lf 8707854107422429315212) (lf 1130538760359821392) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 110016382146554406048989228) (lf 8560226100085774745656) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 14161436819) (lf 918823944650850332) (lf 14161436819) (lf 14161436819)) (node (lf 106115288719541) (lf 7527172397661583638574) (lf 106115288719541) (lf 106115288719541)) (node (lf 16443482309) (lf 9076861008551869251592) (lf 16443482309) (lf 16443482309)) (lf 1990771)) (node (node (lf 12148121765) (lf 900827140072210486) (lf 12148121765) (lf 12148121765)) (node (lf 1441187619047702584) (lf 118757658787848) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 6510321741) (lf 936845489449074708) (lf 6510321741) (lf 6510321741)) (lf 114852565098911132447113276)) (node (node (lf 11068532857727317475340) (lf 918833285130780688) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 12101424440460528091144) (lf 1130512369261789222) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 7852564517) (lf 8707691955289546227748) (lf 7852564517) (lf 7852564517)) (lf 3457327))))))
set_option maxRecDepth 524288 in
private def p31834 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4176046812f006a416e6bc84fb1c0941660188fb4a0af37e482ac1d11bcd414e1ce816d0c52066c1e782ad0a221d42828c62902da0e7445b874f0bc6144436583cf0452413e417903d033141363e1881110623f22825c4dd0a85412627d8d788427084c103833aa08f14b4822c5c30a993d467a88e18a0873cac416504180fe40fe0998d9ca07b216c3f9503b9fda208281cc3930b86059a81bc633116e40d62f186ca8a4f085423b80cc8a43149c290857aa0670f34818cf9f10e940be1cd85fd07651506408883107990f2e1ce83ca8a7f14fc2b48540a05b137429e502b8e0218442f650298096054c7ea502785724042812c39302bd408e3128513079d408642d87c085cb18e403a83e485c70b8c19382e4a03f010c7f14f9182d63e42808c16d202140763c0869d087e13d423d501b8252004c04950198fde1f2e44a87caa02f14ac1f250158026003c0915013801e0492808c61f00d2066a155c185022a0a9e155831f054d403e2d583d30a7104ae20e86070cb1049e095801b024d403621f84a48d4f03dc08b46a38d4e174c351500b89a6163424050098ed2161405987ab0cfa0804803c8b10ff7223c3fd50058956128c801c0a101c120ae4158fc8a00318540c74fff89e215ea7fec09901913fee380872c9ff31c04308872c9fef0ddc16e4ff58bd600aa7f5cfeb1d6d34fe07b81249a5b34fc6964ff38ba2174c3654ff19d763adc3678eb890f7204443d4fef8c1a3c6269fcd3f0eba34ea7f6c8a510560f320bdc16b007207e40bd4feb9d7a1d7473e4fe98e0222da7f3c11305493f9604c80e09fc7026406647538ede1e723a7c74f0bba1d4a7f0ce591cb61b3c72b4fdf82e606b631d81ac88b30dd422c4fdd857a3f6e45e8809913e20227ecc4e70b2e042c2844fd78e9a1d2c16d853a9fab02640654fd3828e050c0654fd189be1c327d4cfa91cad3e0e7c18e609f9f05d40f6802a9f6b01847da4fcd8562066a7e5c01d0bd93f2631483cd873a0f32767cecf0eba3a2a7e3c39d00da0f3a449c88511253f16138833a9f871d647434fc182e618dc2f64fbf8fd61ef27dec5a909493eee03780d28fc702343f18fb9914e1efa7dbc7eb10e93ed61ce83cd011a20ac45287bc9f671d5c6194fb18eae31fa7d7c3fb07de2de27d6c1eb048d3eae622828717813ea672e87571cbd3e9e2f687710e0e15ea58dc2f505fa2c6a7d2c31b102622e440548ab86d20dfa3d9c8ab0f66217c2d9489d915e1d843dac7b511393e8e1a187789f4316043bb43b187360ec27cfc8a510553e762b3857908f53e6e0b5817a8ef31da43bc4f9980e2024a3bbc7690eed3e5e3b483490ef11c0e3b887029f2b0e6c2fa83f507613e4e277857a8e071c0c2bd4f91850e17dc01e817c81a707ac04f80e0819f033c00880d28aa7154c2d94f8f8b260edc23d4f6b86d23daa7c6c7250e3e17b27c5c76b0e6e1e223d5c34d0cfa1df22a9c38308bf2194433881a88b307ac12a824c801711642a9845e800b002c002844f016d1ea600687ab0f51118e04e846301993e26299857a9f0f16d43c78f859dc221723e9c89f0fa53dd62e0852b1ee93e0e71f875b1ccd3e062fb817a9e9b0e947a64f7f8a520f927bec4ef09fe15ea7bdc2db1ea13de604f823d01c13dde0b3859102bd3dd6207854c9ee713cc2bd4f7184f20cea7b7c59308f93db613882de9ecf3d9c0704f6b86860e0a7b4ce7d1d6e1d6c75f4f67804204927a4c1431e913d9607b81289ec70e642e28166871f0e3c19d4f61874605c402a802a9ebf13742bd4f5d81fa04a27adc5930af5220645288809eb3120c24485310af53d5e30a8055078d209e42d88269eab048c01080e09ea7229c3f14f518e021d427a7c27f060d3d36295840f07c91fa607c833a8f631ec43f440a3828e028a7a5cf1d07653d262bd832502b53d1e31a863d04913d162c6843f099211ea7a1c18100553d06246848b04993cfe1cb8daa9e7b05cc0d64f3b81f6048a79cc0f702453cde0f5825304993cd6088810b00553cce2c985069e633c9c2da4f2f82e618f40d64f2d8b1a134c23d47c7912a1f1a795c8a71045212645c88489e531f6442f47f9915a1fe2793cee310bd214643388509e4b1ed44264f23904e216c3f34f218b3211fa78fc3531e153c7641188a710ed3c6e38b83490ef53c66330869e911b223436b4f1783d6092278ac62d0cb13c4e302872d0bba1962788c5d10e993c3e2dc88b2916f18cc3a6488d916e22e444447b78f6e223277bc34b1ded3c161a38f049e1b05d40bb833a9e1707ac1114f09888615ea783c76f06c21a6c3c348c38ed2230a782c7690b121c5c3bd4eeb86ce3baa781c8150fb322b43ec4f019dda0dfa77fc17f06b20872402c8ad10093bf61d383a90af53bee081870f0a113be633b82009def162433b877c9deb09c4779c1eb06b20cea778c1410b120532777c76905f21c5c1bf87791ddb3b8c40a4eeb84d60af2461c5890ef521ae3f087eb914a1faa40ec8c306fe1eee3dd881c8f4f1e9c43585ce8fff223c3ff4ee986ea1e6a3fec8b90ff93b9e07b802a9dcb13742844ee3915a22aa770c8b9116d1f761ac821e8f9b22dc45c88128f730d040a08383015e206c0a785b98f721f721c3c7d9115a1f321c2c38706120e122dbc5b90a9e16da76fc2f106ce0e1276ec66b066a15ea76dc4450945) (ReplayFast.packedGroup 6 0x1dfe3b4877e82fb05ac0be414f8282053a0a8c14102a1052e0a0814a875b0e6c1d643af87360eba1dac39b0769215e1758eea833b05b40ce43cf873a0f3a0ccc16d0331065e0b681968f171dac3c5478d8ed61e323c4c76b0f1121563b48ef6903f1da478d477b8ed21dea1e8c39d07a11df63b4877c8f1f1dac3c747df903e1f7a3e8c81f0fa1210e43388649073219c421481190ce20e23eac8670fa91ebe40887ae8f8720443e147ad90b61eb2417c85b105d21064478840906f223c41b47cf911e1f3a41ac89f1069200645688008f4b22b43d2483d915a20f232fc8b90cbd157645c855c900f22e4403426f910a09ba423c895108d1f1645387c4801b2294006465f90fa197a2e7c8730b9d203e43885ce901b21bc2e7455d90aa1572400c8570ab90c6e407831a8f4b203418d426f900209ba006c7a500191eb63d6800c8f5f1ebc006501d80ce421a800c06d20c90b961d282e49fa305c48004fc98ee23f420bdc5fb02f53de60368fc89e9b01fc7a64f5780f23de2080c14502011c363b8870c83eb05d40fa415b8286056a0c7c171031d19ae3b9866a87cb0e941f2427d82ee09f23c3c76f0f0d230e1a788c2878f0e8c1e3482b8c7220aa797c0811e5d3c1e1d18f569c1316647834dd588da0f1a287c32f06520b7a044c50f1c12022403690571ba9385626e85389977004c092450f9976143c70a84172161089e305901c8443088419082269c37158c2544e198d8a1bf2702c09701b537e601f83b29bcf054c08b8021019135e620b83a50a520b92044c0891c12143c6bc83e707d6385470284f91c321d5c8204d799af2379a6cec6610d3935e628780891c12187417a909b0112386c70a450f9b3a143c6bc81311bcd143e70a850f1bcf379c65d81cf1bf1415e6f381b919753d4630690569deb0ddc77a47f590221fd270dc75b1c3618ec29682db1ea1430e1cb8166a18310fc23e50bf809242f60378092a17718cc3a54fb79f6e192285cc6611db5150630e8540a16f40cc3245031a062192285ac5710a8542ce21f84a2a16314ac82243b3873617d41d950af9e060df265dccbb1c293ffe1cc81688a0314047ff50ad82da08c40cc509d892a15ea833c39b0bea419a0cdc16d033540e60b6861f213932ee65d90391bcd413e0b690870462413a65dcdf9197604d42878d78a157038c04641ad80fa05cc16d81ac9ea302243ae8f50a14f18741e645c98b92192284bc153022d216606e802a909b14542ae884d113e2162287c0890eba143a82ac61d2065411e331857aa083411c70d4f4b873600d47a5487b8f8621ec324503f8fea173c408887281134154044501780fe405a276c4ed0af5385e24e857a90570e9403f853707c9022670a8e171056022403a9017207d12ae02983c70a0212aa044cdf9197620ac8208df91c2e20ac0448e190eb2386c7bf8e14811320ac04483e71c2e18bc84b86050cb21bdc0eb4f878b463e1a84bce17038232ec70b882b0102425c6fc482b9056379a850c14920e30dec0af482b905632ec0e98e1690574154704882b1c2912ae21f857a894f129c2b584aaa0ab41546f347c9914a1f2282ac1d11c2d220e44a8882a0930f9c04948878d761fd44088886a07f37e404483e721423672415c08907da38144158df8901722e4405831a905704d482444818b261202044ce17011220ac82a8075197601fc81f50618c5e41c2415ce1701124154415505b8e021d2a415d0a71c1232ec70a8df900b240fc03e8dd520b60e7409a8d79105622944109060a103180c33086dd0d4141868409060a1530abc8324089811232ec70b90a783a6379a850d0a1012542960228092a147406406d50a1808a04c46bc450f89fa3862285c50b0ac2143a84fc353043941ee2b8856b0a71208e41188a700da41ea3e0c0430125022670b80890f81172e2e585c7213b0abc0cd50918ae214e282bc3a3009e4242044ce150112415a84dcdd50a824192044c089026a35e4840c4fb09fa42047025099887e12a27e6c16d1f99425e0999096a11b054c0654089811238246f3908d212f425c6ce508d8266423284bd0171c2942560a9815ea02f18bc1d28415202d417e2ef85e100550226044905ea0f30b0c19d505fa0be41e46ea5023873a0ae48119065207b40f441750799bce018441588a5104238541ce90792119424e1d28603009e102c848c477078d423e23a84670af542360e88df8a0e3181c838508b8b5615ea83cc13520f142261cd83b29eff0e9431684151efd40fe81f8df8a10f18841e6508582a6012c0655083833e1d3a2a0c5410fe942062fe8e18a0ff1e043cd507d85a20b5c19d48978b8e3ed2436c8a710da173a3a2c625073a408c289882f0e8a216c44b507b905a3f22103c04b02a6026c10380c8a0f341846bc50778b8641d61cc8166a0e705b402f8fcd8c4e3f32838c40b0cb141be301904ca0db0ab4094504d8dda19623e0ce170f824132835c39b20cd41a629a857aa0cf00d41d947c18f82385282ec1f306753ee67dc88228f8318bc1d2841507ca14ac2948d9d1c36017482e87c110b61fcc8338dd502da189c15c819aa0cf18bc1d2841507ca14ac6ce8133037e37e2826ce091c2a413470b506582da18a40cd50638c4a3ed2830c4fb07663812826d04d1baa417e0dd8de6a09b018482d904d0119416e01a803120b5)) (q (ReplayFast.packedGroup 6 0xec006803b000a0f246a44d4d8c763dea6a4c1c1037a354c6a68d49094d00ee00281c1000a06f46d080890d760f9c6bd8d99084600ea6ebc20d1ba719946ab4dd18ff60c6a400c5b31002217a01dc0670075373e3698dee9b4b09c41504da18d76366420b8005037237926cfc1f30bd9366e2b48571095136666bd8de89b2f0dec0b34d93887e111c8464d7b83720012684c75b1be500ee6f58de31bc218743ad875d079a00ec7cf8d089aef15bc2bc84a49aeb176c34e4d718cd2355e04d81f49aab0e5c6a8c5ad02cd353e0af8f7702b535263ad875d1aae28046aa4d47889a3e5268cc5931a2f10fc23c4d0f8b5a0582031c0692071001635d8005085a4392002c00500c637aa383c707217517262c5850680c71aec00285c900c6373435d83e71bca21c48278d0f1be5344e1cb81688b931aec00280631b2a17246e64d0990ea414a2e4c3e7011e17241568f651bca37a46b98f79084620b46f18f2b1bf117261f3904f1bc9018e20b8de880771b4c6f78df3140237c2002c6bb07ce073c002803b1bb237f486f8e0d082e387201dc005039e1aec1f3803b1a923534157904f001b00346a7403b800a1aec044803b00c618746848dd280c7073c6e785c91ba217d403183e70eb61d746eb8ddf1bba105c3808dd32176376c688c3cd0da640c2684c4171bad17262118dd68077073c1f385c9007634246fb8871209e3804687c2ad0e9d342620b8dfa8077187c03183e720720abc3f987eb105e21d47bc803b082e380c829875b0da6384c3ae8d711c1d00ee01d8e068b93073c1f3840d084637ec03190390fe620bc7bc8e0a800b1aec1f380051a8e35240068d131a9d149e4118da281e73e7c7bc400d882e3542002c1cf0d760f9c04480051b42364c6cb80650c3e00346cd8f79209e17247cf82ad1b4a21d429380f31b31149e2118d9e801b105c6cf4005839e1aec047809107ce00146848527085e35ec044800d1ba6373c6e880670c3a0f347cf887520a61b4c3ad875d1bb6377c5008ddc801b02247c0800d1bee37d47bc85f5209e20b47cf82ad1e5621d40949053004203dc36a8d751bfe00fc10a8d10801b01940068129055a066c3f98d0f105e3de43ae84fd1c21003603280f71a1e00340cd4d118762112c0664d0f8fda1fcc795882f1ef2380c6fc8d768a4f342400286bb07ce35ec2118dd70846023c04883e701123e047058f79209e3e7c1568875025200842938e1f0be21b543244d09839e1aec1f38417081a37ec0448e1d1bae019470382f500771d6c712861f03361d743f58e2310ea1c0482990bb0da63882002c1cf0d76023c1f38089000a35ec8368f551a1200ec6e9903b1ba100ee0b68d1300760e6c7014d099a22342468780670c3a3de4453904f1f3e345c3ad82ad10ea3464079d0530d9a3b7201dc09700ca3e046898e03007603ca7aac3e708463d52836cdf71a26373a7aace0b1a26375a6bdce0d1bb2344e827800d855a049a002c6bb011e022420b840d1c0e34fc1cd8dd71af6344c70e816d00ca00dc07280971b462084412800d0f8e041400240f39b4620843f5800d033603cc8364883887e3e3a35dc6bb21621aec0e0808919763d5435d888300c601cc77c81bd037242a46f250c5821a0402854cdeb1bc237a430e87c1079a342c4168f2b1b46408e6f184f90eba37c26d1c03b204535c67088a018e0242ea441c1b91b291aee44181d30d7628046a54d15833640f41e74d0d823a0f3a500c6bb1aa632ec7aa8d471a9228046a781cf21be3532500c2e51aae1d6c0e78d4c8d771aec441d0451bd11aee35d8f551976220c0e78f5501122784500804301260064557811d141a054c686904f1ae2373a686d0eb1bed28360af825f0191280607290a91a22437c6864883839e366c6c98d9705ea413a35dcf551976022435d807520a20f9430c85c905ca0b8c3e0888301ca345468c875b1a19220e506811d14011aee0e780750126010c86289e08b9336846c98da300ca08c436981990fde1fac44188750b921aea875c1311aed35c60988d70a1d30124873c607078d3d568228f549f03187c3148e0c9eab02247aa8f8121cb074c6f44f559eaa438e02490e180ea024a86fc2af209d4376254843f21b7027406550d98dc2196286bc62d20b5435613b8100a1a7141c2b8847aa1a310fc23d503b8c3a019c01d903b20453d567aa80751dee381c1fa8e1ca19f0f1c3088508a19b183486050cb80ea3bda864c4430145369615782b11b49431e22783b0a18b039468550b18372352a854c0e51a1606e46844cbb80e232ec7cc509b9e3a414a843d0530bea00fc43b90659e56422282bc4470951414e2fa8648a0a318d41f2504f9ef2410681e9000a057180c32c5023889e3e527b3cf671ef1406e30683c6a0131c342f64fd78ad215c42524fc384623e2e06d901903313e0670583ef1c393d9e41887f503313d5670583e91c0d3bae2af8eea9e3716a48064ef98c7a0f9277bc62f07c93bae2b184a49dbb18cc8284de780da414a255c3a30955375631d8fd6917301dc80d48ad8096379a453c621209d1d160358744914b0d34804489f80ee3d5244ac0771ecd223e3b98edc910b0d3477c487d874637522e5c0690b9521ce1d1902a90e301b4811486f80da42a2433c7571f8521960b58f808f571da43d5485b8b4a3e2a0a6c1410299) (ReplayFast.packedGroup 6 0x18471b8d6b1c433ad42468ec50da613b47528ecd0a56102477c4e1d853a019c67f80031a8600bc04680e9207122b60338cff115a38a409990189c170a7476b84ab1daa186c32490531c15381e7cf829d1dae12ac76a861b091a0f3475a48ad89563b5476b829d0bee019c67f80031a86017481c887b805e186c07486d30a4721ec046429d853a148c6e5429d8006350c2558ed500ce33fc1fd8ec507e63ad4766829d1dae3d3431e848d1c6e35ac02f8231012e428c06d452389563b540338cff1d9a0fe4752812f1c0d147e24184f38a46147c2bd429d80ce33fc0718e20800712ac76a806719fe000c1fd83f307f23b1475a8ecd1d4a42c42e884fb1e9a3872001c4ab1daa0a7471485f700063b5c30d88ad09e61efc3de90211ea61fac43c886502fa19240fb86cd05f639c484d8e8c915b019c67f805900be016c71b8d6b1fca08dc73844f38006019c67f808d1ce212ac76a829d1c5217dc00184f31d6a3b5c30d806719fe3dd476286d301ce19246b5887710ea01ec7a987eb10ca05f40fb827f115a364409a8e8d203a3f927bac4f31d6a41246e58f751d99439602581530d4e09fc6ff9088a093019c67f812f026636447668e8d02a617041c98168853b019c67f829d1b2204d480cce8d038639c214ece71193a326c1078153040e22b414e829306760e2c0af40db846235ea001c4f31d6a12ac76a8ed700ce33fc64e8c9b000200b40018033006a00c47148ea51b2218548588ec5209243646b58e71035e38dc11880db203235ea86cc497093a1402824c06719fe039c8248d6aa17f082419d50b1880e21f284dc39504ce40760db82291af638da279c06719fe018476b84ab1daa13cc6b588a7203a38dc4168f53213639c40d78e29215317dc0be82fb036e3a3284dc3c9094e019c67f8033006a38a4752861510fa106c766504982a63ff41078e7089e7327464d90491d4a426c76284f31d99426e0338cff00c23b5c2558ed51a2217dc7148e710386283474644f389e613a424384910af5344630d8d10a09312ac76a85f500ce33fc0308ed70c3640cc32486d3207339c47b1cf631d893fb67148601211112ae2558e709f8718041d88f9b089607dc7f14f659fda1f827aac35502b521f6027887c9c4b181c70f4e17892e385a708c1531ff937ee144909a8df3181432c44ab9dae019c67f8f651bf6350c0e881bb1d1a38dc31184ab0df235ac04b80e31f851be60338cff0df23ad42468ec507ee3a9476684fb202e384237cc06719fe0fb47aa44ab9dae06ec71b862303a23a340e38e2900ce33fc6fd8d43005e3d942558ec50df213fc6b5848d1d6a3fb441081351d9a364421385c109f6136c752844b0a6b18041d844ff8c4600bc0718e2489573b5c0dd8e370c46074474681c71c52019c67f8dfb1a8600bc7b28c9d193603a48248edd207202340998d6b1d6a1efc6e5807b1e563d4c77b906d0a6a14c424b8ea50af6181c2558d91050e05f42ff84ff1db1426e2ff817ca11b0fb41e6504987ce019c67f8dfb1a8600bc7b28ed701d202343df8f2b20da4124752506d8c02431a824c40b1d6a40ee3109039805e03a47da5031888219aa7c0c27105c13dee7108eb49ecb019c67f805f037638da6fdced700ce33fc0e881bb1d1a38dc02f8133026a28346e58ecd1b2235ac80b804b1d6a37ec4534a0d8132019c67f81351b22012c0a98a0c9eab04d47528e071d993b76311805f01ce3896118808d1f7e066270ece1d1b95388e79583ae9c4312346b54e1f88160f1a6fdc06719fe0f9c1f883ed1bf538760978d909c2338446e54e138b821532708c1311b21383e22583cd20860ec2706c03f050e05f2705c5f31d4a13e476c4e0789f63642701c4dd211538062c990c09bff20a43d8817c80cf019c7384dfd82a605826fdcec51d4a181c43e4df786be087a6fac06f0f81377631590d89bb7011c0494dd98c023e6c791908880cf019c6ec4b1b82fa38a2079c1f7041e21947144067839e3a340798d6b00ca019c6c881d3038a3b54714861f1f221f843f582f50335019e0338eb500ea3b3420b90a480cf3b340dc8e3700ce42940e7807103a63a341718ed516360fac27d8ea496370e6458d40679d9a108c752842d1daa03cc6b580670c3a0f9c1e6882d10621fd47a985f5039e071474690011c520bbc020817c9b4316ac29c45279ea605f2079c1d31daa377475280f307ea0fac6ed40f39bba3a940e28e2903a63b540e78e8d037238dc2938da1008a3b146c88f910fc203cc6fb4ddd9bba42fa6edcdf71d8937660dc8e368a4f01bc04981d303723b5471b8dd91a863b3421484171d8a149c75a4dd98086376c7628dd90372071471b8e290c3e37ec75283f51be937ee03790490bee187c037864910ea03cc75a840d012537e611b80e09bb701bc0218ddb012537de2468eb49beb01042fb864910ee3cac7a983b11f36112c0fb901e9bbf11b426d4dd9808601bc0498dd91d4a37762118ecc9bb339c43698ed7037238dc24f8eb507de37647628ddb88523b326ecc5f50da63b5c73881cf038a3a34714849f00823ad482780f305de1f840be4da1808e01140218e291b22350c6d188290f6239c47c881cf1d19366602090889af7187c0cc4d53a1a210fc2af84a29a93091435dc6371e7913b684d8da28077139c3848100801b13dc27640058d76))) (q (q (ReplayFast.packedGroup 6 0x12b2885c4cb213144261a580af029d441e21f847e99df3a5c67783ed1d5144160cf824aa207069417151018ba2176c35286fca1ff0cfc82c424f8c26063a125c24f0652092a3d5c57f1e621eaa87ec68f08f143ee0cf82e2a1f3067c2878248a1ef18240c747cd8f9a1e3287ac6a903220dd412450f38b02207a878c1e5114943be2728100a1db079433c80b5040143ae72187811c8d432e22380a2a163040c71450358bba40d2855c5850ef942a6165807d1e71227639b889d1185428e359878aa137067c12450658c26183c3c34cb58b4632d282cc1e5040141262c287aaa0730c44148501d833e077a80cc6a90f1d3fb60d48ff69fb71a3434185ec9d6b169475a4f7b86d61e327bac8510a31372e6ef86d70ab2372c44548a1908622827b1c17f04e60a827a7c17f05413b9e359878e9db319d41bf8ed79dda1df241cc83908a93b5615e8fdb0f193b36770878e9d8b09dc270810091471eec4514eb58e6e1e32752c17f1d1a3a8e3c0821e9d1b05fc1514e7189ba14ea71bc3df0bd938a638782a49c4301e40154e1d8d66377a703c8430b5d377e446878e9b9720f422d4da786e229c26ccc107029936461548d6b865e087a6a4c7611a871ed445e44eb89d615ea68ac7430f1933fe08e82bc99870dbc65ac7390f1932ce22b88410fb5214642888c0907320e44594c9d915e1ed43b24b1b9162210422d4a0d8c1a208e10e87c583de1a72375c5090a0a1b8e029901a8d4f067c123431b86361a9c036806b19651a9e18d8cc300d232d218dc05d00be01846d342078832432a05bc6050c0e3a8a033c0771dcd000e05b800300ce33fc64e8c9b09421264103803500623a942808d90840f000c05b849f1d6a019c67f84931d8a0fc41038e70842718a40cc4207840e074474680b7037638dc001806719fe124c24f8ec51d6a18a47da80e9141a350a103c0b70006084c0338cff1daa0fcc18d82071c51172e14e833a872701e46a442079ce202dc0338cff038606bc7468e37026604d46e58d9100ee081a18dc0b700ce05e418d807903ba0e4c0ed42358bee00cc3df87bd1ea61fac432817d1af60d140f282348727000c05b823b00ee372c0338cff025e3644766839309fa1ba42e1826702d21e8c1af81550f0d0c6e0338cff1daa0c6c75a83f30c3a00cc05b800309263ed476280e91a8639c404c823b01c10c6e05b849f000508d630f805f1af6066c135836d046a1ffc18d422f8976208a109c49f1d69081e07b862900ce33fc02f81251e7214441568d1481e7185420d887c816f02dc109806719fe35ac02d822f1d4a00d4371808d0f7a1fac1038e370b96066c73882ad0d4e3b542fa80f307260c1a079c0b70426019c67f8d6b00b608bc75280350dc602343df8f5301e609fc14c8b1a8d4f39c40e880b68b97084c0338cff1ad6016c1178ea5006a1b8c04687bf1e56171c84440b79d1a172c109806719fe35ac02d822f1d4a00d4371808d0f7a3e7c3df87c501e6081c71b814902a6350c04b80b7089e3b14001848b1c0d172e109806719fe35ac02d822f1d4a00d4371808d0f7e3cac07985cb00a23fb22e5c21300ce33fc6b5805b045e3a9401a86e3011a1efc79580f30b9636647149089053e17f476c45cb8426019c67f8d6b00b608bc75280350dc602343de87eb0f7e3cac07982071c6e1a9c6e585cb21111b8e7668d6b00ce33fc0718d4301e6054c0738ec508d317040b04213845e3a94001806719fe0fdc1f68212845f03cc27d8ecc845717dc019861f00b61efc3de8f530fd621940be8d7b033609ac1a2822b045e118640587f7040103ce0338cff1b2211a46c880f31d990ece7a7817c81e71b8c76a8e7100ce33fc01882071c6e35ac02d80030766038c0738d431d8a0e4c2e086eb08c23a941fc85f51bbe103c75a8f79105a20c47a987f501e635ec11482669bbf000c26d848b08963ad4411c8230761118620d8dde8767019c67f812f1ad61b8c76a806719fe00c402d82071c6e1184046861f20b23ad400187bf1e56372c03f852b20a210241d946e383a239c2095c6e30255381e7bc8eb49b3318046cc48ad8e0a09f2230c06719fe0fcc2308eb4840f081c73844618006019c2308cfe8a470234255d0650f7d0e3e2fb8522853b19a40fa4207840e06ec76a4207800635ac0338cff053a081c1fd83f304273b142458eb4840f000c11c863700ce33fc02d8c9d1936382c6a181af1c5200cc04680e71d8a1bac8248dcb00fa06dc79e8e8d05aa0b3c09a82131b22099c103838e853b0a740d78e2888c30fec2458ec4853b019c67f80330f7e3d4c85440038006387473840039dae12ac76a829d08c238a400185f70c3619243698ec500ce33fc02d80611ef5000e4568dcb053a000c6a18ed709563b5430d806719fe21e48108e0b1ad601dc703805f00c2388471b4e0780ce33fc0018d43053a21e48108e0b1ad621d476b84ab1daa118471485f710f6381c7624e1d80ce33fc76b84ab1daa000c6a1829d08c238a42fb887b1ec5382e017805b2155118614e806719fe000c6a1802f09563b5470e87bf1e5611841d9c3b31d4911a609a8e8c88c33b5c2558ed51c161b4c7628ecd0b7e22b46e58c9d1936106c783846908c214842a64e0b9d9a387481088791c1538764568dcb053a000c6a18ed709563b5430d806719fe387402c805f00b6) (ReplayFast.packedGroup 6 0x51c1d180490055274650589d1016a27d282fc3350656051c070849f04912dde30186dd16ed225e04687bf1e56225c1d841638286058a826c4c902c12e46019802f17213fd6028911a96ef18ac32c4adf89162dcc1fc83f315bd2dce5bb83eb16e52dee5bd83f907f631325bdcb7b07ea2dca7cec0b513dd2f365d9812b025e2f32711c5e30d492b7e2458c4891eb01841e748cf8cc23f0205ccc111832017630689fe80af02e461088cf00ae307400383350646017447a8b6d07f20fec1f98c111832305402a805308d608745d68adf0bb61bc435048f5809230441fa913f183104ae0a2852b0249017605c8c21119e04b40168c1d172a15e40a1856700ba01240238045227e30445ef8bad183211ec6d1844f10521ec40be81070122293a02ec0b91842233c096802d183a2e545b6805d025611a4046412d8bea17dc608805517bd04ae3df8f531e5600b48448c1100aa23d45ef405d828a018402f805d182a2fdc5e3852b025a0b6c1658c310eb6303202bc8cf005a307405c8c21172a001c2f7860d0c1e182c6088bdf185a388c5b6805707f2422441487c30f6237ec6068469011a017c02e812a88d3050c07484691831388e2b38575008a1432467cc1d227e233a689c145028e17a47fa4af58c1a106c4ffc46b078d23d60be84fb09f22eb41468c2c919f02e40a38145119e00ac0b88173028607642e18d12919f306405c8c21172a001c2bc83350646159c1d183a50bae1794608847b182a0fd4227899d0866233c36686a10d3a08743c08c2d03921d7460648cf9b463cac43b861d07ea414a05ccb950af205142b381470172233c01583a3074a304460a88f5183211ec22783e9133a30742168b6d01d223724a9c7810a0923d605c86ff000e1f1c60e48cf81721bfc0038c1d0f8e3074191833502e208742f380070c062e542bc8567119e11ec37686a0919f05c45ef832302860cc427d8bad09f230b4154828d11ea254c05788ce8f5b0ab480046ff828a051c82f45f98bb61a9205cc0b9183904ae5e390a917ed02e60958c11005a2e5419a832b0bf2186431586310c5e092460a80b916da011c022913f18323e7422786fe817302e489645f9825630440168007172a0cd419187ad008a01445b6821d17be17e461489ff14731f1c60c49ff81d20fdc81d906d182a20a480b87c3178e017404647e587ce10542138c15207630622fcc6030af2159c36e86610bf21a84213847a8f5b04ac608802d000e2e543d685f907ce1054213842d182a30645b6806101d2113c0468e230f7d1eb65d6812b1822001c5ca8c290f5a011c5b687c718320fdc81d913918291f1e30186ef084e19623d6c12b000e180c02b842d0cb21bb400346ff97be2eb419a832306560cc40a381c103aa092460682a101c20a1c5cf80e513fd04ae00386030092014c60e8421025641322fcc6030dba1962095cbad16da1864318862f17ee305402f812f178e029c2889015055a4004082c7f3105e0f4205cc14701c644ca053c1450249001e1918335044644c46128b950bf2304460e805517be07e40298bad00922db4016817b0fca1f9c3e39021025630840538c1908a203a41fd80b9000e0232053cc2117be05ec3f3902103f205ac5b6814308361bfc56f8c15073a01841f9808d1472041405387ac95bf3d3457a46ff96da0514097911d02462f1a095c05517be30945ca817b0fc21fac0298bad00922db400a80170dfe44e40958c150c622fdc800812f055a40545e346ff972a30945ef81f9175a0c8c19a82230af2159c198847d1832114427c8c2d05520a3456f412b8c0e2f7c612817b0fc217ec0b58bad22723054095839d184a15e42b785670aea223c61485ed0cb6188437f5139a02e2bd60978bc68bf32e5461291310af2159c1d585f908a611fc89c81f917be30740238b6d005a2bd41d888210fd601445d6804716da05140978135178e303480a812503620ab42958bf72002305257ac33506560cc41fc83ed07ee308460a8c1909163dfc80b848d039606d47a08c2918620b9c5cf8c0d17ee08c41588af4a273159c2bc83ab08fe2e54612845322620c8c19a8223228a011c0288b6d175a44e489dc135181944e689c8bad053644ec56f5139875644e28a2cb95184a44c40168bdf08a617e41da88290f6205ea8a1d13f1909450602480450a0d44fe0a18468a27b114c1fc83b0a277050c0838a3aa273159c2ba850c8dff1bfc3d35137874a12b289ac14701c144ce0708b9ea2630c8c19a82230af205142b38147184a2e548998bdf03f244c423f83a3121e00aa898cbdf03f205140a3913108a2114c60c8c11074600ac0b985d9078e107c20e81daa2672e546128323066a088c2bc81450286159c0a381711ec200ac23f8c1108a6256c48180af11b944c60a2814712b2256c015512f881a102c0ed512d87da3ed2895c0b5029d44a6340868b0bd9449e306860b0a0944961c08809102d448e3b986670af544862c18d98a23f13742a38506a23b069c0ed511b853e093a393c3a3074e11e2390c7210e4e17b288cc5a3196a3e142d94cb586de32d27c9cf9308f1445e2c191091e5216ca88ac58322123ca42da51138b6e03b43e8c7d110d144460ad85030901443e32583d9085d0c36061815a840b15c42b5853c83ff081418681fea20b096c882510d81aa12b285ac5ab216a)) (q (ReplayFast.packedGroup 6 0x211c5c380d11766013c5ce8c11025a2e445cf805b0a452e46001814317212e76001814301ce30445cf8b91893e30a430d86d320a621dc7958f53173a2e440674bbfa0be2e7a5d9c84701a22ecc0018143028e03245c88f2317392ece7e9884681a32e1c1d28847010a000c0a18147005a00d4019803109da2ecc23b8f5101a2102410d8be897672f945d9860f0436063c14c81de970f2e1c4234ba7848a03825c3cb8718292e76225847108ee30647ca8c109723000c0fb821b10ca2f7a5aec143028e2d725c3c0610006050c0a38b5d0006050c0a38b870196171c064844b08ee30640fb821b18223e545ef88290f6221925c3c61d028601345ef8b87009e3044096861d1c1d2e1e06781f71eca21925aec02d16b92e0e60a817300f23ed40a28147005a00d401583a318212d7601a803318222f7c23b821b01a1211e4238c1518422d740178b9496bb18741f984691f6927d62fa83b090f7198436f86ca908f211c02b808110f601ec007800309162d744fa8bf696bb101c02e49f598522e4402b805908d226643f99021011a30841fc8c109333188c0cc8231173d21ee02b807b010201640018847091611ac6148c1117ee2e7c6108b9507f213fa235c40708d5211e195805700f60cd4040824700fe00740018bf7173e30845ca8bc71832187c01783fb1dba382c61487bf0f7a408433086351e561fac43c8da3204e30446188873185a17cc32486cd0d952096798877c8fc73c9c3be446b88d63c1a3e4c7810dcb0e543cd45cd98ce0fb462a45c788e23f4a29ac06f1aed13160a1911a895715e42b7805700de44ca1c7c3e7211108de1f384aa84570f9c046413f90d63e6a05bc53510521ec47cd40038006450c63c4097866a0c8c0a181470196033c026821e800f01844108f9f2119000e2bc856f095e08dc252838f00062e740278007081a4382003c003173a0e3c02783a3046e2e9c04b8bed16ba04fc5c3803301ce016c61284c509da3014003808d1dba08ac64b80b7191913b60a2814702e6020401544c5846e15bc2bc84af09490e3e25785670af211e462c8237174e025c5f68003173a03647e981f700862e1c07383f700b6180402087e31f3508de11b8c25095e0e3c03c8c0518d612bc612838f00de2e1c1f8807717b2050c86f9025187d0e3e2bc856f028e038411d84a2846f000c5ce84af184a03640a3807b04a6038211ac21f01b315e40a18567028e033c064804f08f1025e0018b9d009a050c0a38c25041e0322003cb8707ee453462c8c8517b213ec0978bbe800702940018ba701b2025c11a8c0500f206bc003409781b2025c5c384af0af2159c052847d07ce0fdc7838c58846b036404b8b8700062e9c0528235191a08dc0e38006846f01dc0e58b82846b025c5c380e9005e017c04687bd1f3e1fac3df8f2b01b2000c5d38145028e187c6d1819b18b23d8403d807718d634345ec40d9812e2e1c01780e900062d7409f8bed01b232341fd85f7046e301402f887b046a023211bc003174e02940a380791bf2001a06cc003174e029406c8c05037601e402b40d997da08dc62c80d9066a02941918225071d036630383a3012e2e1c25785790ace029423e856f066215d41f383f101b20f1c6358c85111e003c00a862f1efe13e4804438f812e2e1c02f802f01d212bc2bc8567014a11f40a1808d0f7a3e7c4e8840b1ef231aa11bc097170e00bc07483f720da309441481bb0f86301402f808c812f000c5d384af0af2159c052847d0ade01bc8a58007047608dc64b8c050946025c62c85cd0c461b4c1fa84ec8007000c5c380d5095e15e42b380a508fa0cd40a283230ade051c25283a500ea001c04b8c59089e13141c785c70056011c11244c5895e15e42b380a508fa000c5c3856f01aa129404b8c59089e01d400380e502860f9c20c8c8d1b46209442384c50b5a3ffa2e3c4af0af2159c052847d00062e1c2b780d5094a025c62c8075000e03940a185c70b9b074c64645c787ea27421c7c99903a60fd4646409780ea01244fa840d0bb20f1a001c0d5095e15e4052856f0006025c02b80810949025e06a84af0af215bc2548097187e000c01780a501b206bc0dd8e0b17da32343df8f2b1ea641b46fd8f9118b232642818bbe812f06dc001cc0500b6039404b80a50f92325c06c8e0b1f7e000a06cc4af0af2159c23e83f107f60fdc6358c8d18b2181c70f800f000e02de37290608007025c072805b180a1f2464b85c717b205b40178e0b0f7e1ef47958f531f3e03647bc8c6b184a000c0cd90110b9a32343d480f503a22efc61f80b7038e2fb205bc4af0af2159c052847d20da37ec62c80b700a6387a001c229005e0ab415782b9187e000c0e88c8d03862fb41c786cd206d171e602802f00b6453470587bf0f7a3cac7cf8f7918d6171c3f5819b055a3e2a2e3c5c70c3e189c6468c9b1056102c8638c58a29b0fc41fd8c6b191a405c6424f8b8f7a3e7c0a28f7918d601fc09147c98462188c7c540d98f9203621c7c3fb0c3e0e3a8a5c14700de03828a4c5f10c91451e2c4834f0ef945161fc8c50a273050c0af513380ea1292898c3f120752e0e5ec8133187d2dce5b98b82a25b050c0b0511d8b8a1292234c057172a11a45cf80e5183244fc60e446980de2db42348c1c93ff1834024841f13fd446e1cb815ea1530e9425149f5828a) (ReplayFast.packedGroup 6 0x229445a83131bf31eec1c14d9186b205fc1308d909bcf1eec5bb4dd98ae211e26ccc3590226031c0ad4d938cea42aa6bdc18703c135ae2c491089a9b21542c48f0f221134560c385ec9a270cbc1124d118cca0cea64dc1530541326635e86c10bd9325e21481e0991b05fc0f04c858b5612a2361c35904ae06340f5821e8d7f1afc36185ec98f3166c8884c7586e23872117c4c1045d31ae3b58f868a470fbc29147c98de61f225bdc61f22912b7e56f8b7a98cf0fbc6884c5986e23b9a5cac43f172914d62ff853498ab01848464c49868e366261fc3591d1930c60258d92985b01dc09240db80be036a614c03920d91db60208dd88cbf1db432f426f82de09ba5f2c34b17c92eee1b78bba975b16a45d64897869e225a43dc58d10f5084e0368212984b01c469f4c218a5a353260ec3431ddd305676787570eb63a22232c60f08c903e614b80f889db0e942764c11884a43a2602c0811df12fde02a8fd097db068c78b4be98afe12dc2da4be58b0e44aa5ecc583068e16cc794912097ab171426d4bcd8222056a5e3c34f0b121f64771814d2162230a5dfc19f1fed2eee2d28d14976716941b587370f9a2dda5d6c43f099212a25d3c33f06f91f962c387e4973f18e429783e4973b168c2d94b95a19a11ea5c3c27311592e0e2d085830b652dde17e838496db3b843c7878b0ab60ad44054b5d86de2a4a51cc5b31f0a1e32353c3770d4d26662a8854f06d61cdc7ba878c92fb0cbc18f817f043d22b6124824d01323882453c3591ad60a8a44bc589029d21ee21f8871899211f2423c14f0fbe22d43be47cb8f9612a23f7c4cb21811f96058814e8f973f9403d84a288e70a840848fce88cb013410d818e86231194239857a8583182c46742bf85820c4415f40f981f222b23e3c05f1af51efe2c987bd887e380a377c145028e2e1a2e3c5290e9d15be2df87988a6b0a340be452380da344227fcfb7033112ae263900c876301dc070412b98c631441f48c70814f029c60e40b78c0201041d840a7814e02dc03a8417025502de05380b7025644fc29a412b8f82015a05bc0a7084610a405b800f0086015a05bc0b70006050c0a3812b095502de25583e717be304402080b6891701b445343b1a05e0a346ff40a7814e2db2195c7c103ad0b9e34980ca825b0f5c32c412b84360322068c01f1f9502e6263869c814f0344001812d05ce0ec461480a709fe015a053c003014e0cac095812d182a02e47a88c11016f000c0a181470196032422581f704362f7c30080b68763000c19580a705ce3064095812d182a02e40308143028e188481d8fb5079a2e54073882d1ea203245cf8f2b1ea6304410d8fc317bd0cae0178b5d1729029e1738c19000604ac0968c15017203441958421182200d4053862d0a461bfa053c2e7025a15e42b780a70946122c00140a781a20cac05383b10842304401a82e7000604ac0968c15017201842bc856f1a26171c04687bd0fd63e7c6f38bf7094a04ac0968003182a02e417385c70dde30a43108b828ddf051c5d345c79832305403085790ade039c5cf8fe5094608a412285c717ed029e173812d0af215bc251812d182a0184001812b01720cac1738c1901a2108460880350a46029c618862507623ed40738b9f048a3f92053cc310c4a05145fb8871178e029c28883cf024620c415687f52001148e618852301ce2e7c03c807717ee21c45e34523a0c630c21d8c0d106561084608803505ce3064001812b025a305405c80610c0615e419a83230ace015c2348b9508f6007c00e808d0fca113c3df87bd18523cac3f586610c5642041d885ed043a17f40e581b5185a30345fb87011f9a30c2195c2e71832000c095812d182a02e4068808508620cac02b8b95207630a427fc62b091715e42b7887b01be1292195c0030256148a173c0d105ce109c60e42e780060344095805d182200d40968c1501720184173844b08e211a444b42e78006034460e86ef108d017620e805c81730f9c1f683f1017104b660e812d07ce0b9c03d8b9f074a04ac2768bf700be03440018b771852266411887ef0f960cac2348e0517290cae317909318220fdc51c412d85ce01ec5cf83a5025613b45fb805f01a2000c60e841516ee30a427f8b9516ba3b7409642e7874a04ac27680d10c5e000c0a2814700ae00ac8498c11091630745fb832b06623dfc80b841518620b9c5e382b912f9122e30183e707ee3064377865882570344001800f00ae013c608812b07da0fdc60a8c19183a18bc3e3412b801e015c0258bad01a204ac0df913a8257122c60a800f005a0344001812b17ee30645ce8c291dba2efa5cec62f066a0cac43d8b91893e091a245c00f00ae012c5d6800301a2018409a8c0d037e2fdc245862b10f608a42e3448b97ee30a424588a7173d211e2e084da8b8f18a47b3448b866a0cac124913488231804706412b8c5e180c37784110cb103460428003108e03441f38f5102560fcc1fc8b7b228a3124245800f00962f32095c0d1108e000c1f38f5118aa0fdc63a85c719020fb4633800f00962eec097812b17a903460688c20970f05c4026802a8a4711dc7e9412d8b8e3062068c12d01a2211c0428c19091601340ed448b8b8e000a096c0d1170e0e9442384ed009a04b4042833502860cac60c848d049a3cbc0f0830302bd04b62458c1881a3)))) (q (q (q (ReplayFast.packedGroup 6 0x151c7a851b381663482428c8510a2946c6272857aa2570d6c087912a8fef1fdc0b3518d867e0e0a3fbca770fee1e4c0b08399236240ec54c8acf0d6646328d8c7f70f262b2a81dc2711c6f1ca47db4dd382e205dc15148a58952129c2228e368fef1e640b38acd236229dc1b9816106b60e648d98e8903ca22941a6919304e205841ad847302a640ec15287f70ff61c3c458877b0a9e2b3c770835b04e2054c15081710f1a24f455d872f1ba60b7a8d9c47314c546c6566839902c211cc53b8a6303ca229455d859b087e2b3c0a18a990e720bd46078e491c061d3a6e9c35b0286054c8d782a1036a374c64c8d710ee20cea6e9c43f09961f2c37e856d1ba546be1508613054946b622286a4a0770d6c05281532075464621f84cb09521af48c84d1582263edc15382751a2946ae0ec81e100e63cf2794cf290675374e6e9833aa35338f472286d31c814096812820096db0dc43fe8b6c9edf02943368f6ea34f195c0ef51a586d60e0a8d1c077024508b61b68ee1100e08b440551a1821a0a928cfc04f1ff9467677688c2a337130407851998c8e1b6a8cbc6390e99465631d874c8eff1f7c3bf40eb815e03aa8c9c371159d464626584a90d8217b4894861108f1463e2b985650a0d32b60748caca21b20f43e7845b01da10ec886516383d6094c10f4dcb89760dc43598dca96b319040ee4b519fca003c7ea4b2980de01cc1234b27865e0a5410f447388e6059a590c0e3198d11ce239835904be0c140bf8b2106ea07ac7528eff043e09d434b869b0f020a9c8149085049a091c01288ce964311cc1828b2104e21ca461f4b2188e60d6412f830522c605fc3c9876f225a3c348c986970d0e1a6c3c08c3f138a0a9c13a8eff0096421400c80250bda463c8c58fdf0c6207840498b5115f22ca45938b210d6612ec7c184291cb52d460f08b5923222d4417a84bb1f0610a471e4b59a3222d628c9c47304be0c140bf8729114d464617a87391c91463e0ec81d70c9e024a8b1c17f060a097c1ac9162a1470db4851418b86b2062c8b6518d8e720bd472490371c89462e31b86caa2ef42ac3655165869e1f92778c34f1de111ce23981668cd73f6c33585ec88e70e340b3839722ee05cc239825503d605fc77f81a102c224f48b24ce787d6339a8bbc47304aa3c5c3628798a2df09c416e5167811604ea239c167072e11ca7ffc0a522dd211e1a78589108d1dfe45a877e85cf0b9c10e4d019dc22eea239d07506b23ffc0bf916702fe0d6423981e102c245dc15081531a0208828bbc17f08e607844be8d018dda1e62239c17f02e60d6403991771e7a177c0b091651dfe0cbc2394cab995634040748d5aa313157c2b184aca30f1bd437084a6994732ac65180e51999461621f84ac9fff41d40bf81d703b205840bf83591ffe45dc0bb832f04e625f477f86030dda031c05d869d0bca176c015808f0cb1460e0388122a30319342f6517f81a63f94111517d87a645ee2d584a2a2f30cbc10e517782fe454e1ac80450086454a89bc5ab226d45d6316874ca2e7004407043878982191c36c40eb912e0e1c075517186e23ad28b7c5b9112d45960609164825301c4094516d808608728b5c07701a545a63188248a2cf09c4150811302c145961ac815301763e441505163864e0ca41508dfd1dfd458639185eca2bf348466780e31ab945760f081d922b701cc7ef46bb80e61aea872c04121c908be020822ea2b31ce43c551578b4a31626ccc59b1b311b0e34686c2a2ab030410e4df99bf222d28a9ceff065e0a828a8c17f04e23ffa744c5971d11453e2c284510ef945367eb853a9c0b0d9c702514b84e603dc150514986861dea89fc25b0346193489f824a84a309440d7824ca28b156c3c6514399360cea851c739214508b6116878aa07740ec0fd50ff82fe098411050cda1fe0cfc3fc90cc968b12ec5a2513fa03e077a89dc1f30cd544de798853aa2670f4c2184fc39f861f923afc70f0ebd44ae0c282a0a237061415351118f020a9a874c3410fc9437e1e984a6970f0c9c1978b86a19b20541c150c782ee3e42858c4531ce542ae3b981ef067542a62d5910a96db2db4119509387a6133c21b4f7f818e3dfa846c5890ef908b618b822d057541b6771877c90b3037c42c5063828a09cc779502f8b120d3c817814ca0bf043c186503b82f20a82817cf0f118540963fd87daa023062c7ea50099fca003c7f14fff82260a827f3c3b7223d3f462cb8efc99370d641048c9a8ca30894379821c8c2f19440c686169f970424087802a9f873c0c1c14fbf8b263a327dbc35b1fcd0a4e1ac832f0526087209cc11d02713e6e1978321066a367a4e2c32f06420a8a4b0c3a7226d257e4af89610bd91f563ea881a9387270c4e285ec95d719dc575466b888a19aa7c8c27300553e2e1ac8ef31e1a09d42f64f878b260edc6ec85049eff166c0ad4f798e1e0aa27b3c33b03c608027b2c59308f13cc62b884a29e53110422181f481b3159c2bc80d908f93c8e02784389b3f3c346cf833a9df309d419d4eef87460e942174617877a1cac30b4d139a260aa2773c59702b53b7619d8f0d03de17b2767c3a721513a361db84789d13044c0ad4e2189be141270fc4c70901387646181030e1e142a707c7d90fc938362638f8e9c170d7c06382229c03031c7004e0585e60e026ffc3432092) (ReplayFast.packedGroup 6 0x11e2711c5d51c454a261ad90c7054a0a8c0b88fcaa50f166c23c528582e205cc0ee527fa4fe275a941c7230dda1934329913b24c949b60b8926ca5033c1c153527f93962f944f1527d8162287a93dc3c7002a17b293cca61158e19f455c4edb8bf20f942518edb0ae2158c352872b0a19431613990c48bf317442fc527780920f1a93ac72b05453f263918fc8942b16042bf8a14a4e710e41db83bd0d4949c63038504a4df004400780e089d713d427551a18e46468276ec3591db942c68588e80a4db05cc0eb526b8fb22f92934cea71d6e0fcc6765267816602bc51452658bda401c6a1452f8a5e385a931c07700f245ba51bc0b1146d49862c0857f157d48a62b8843f2452141a92fc35b02863e467868f910675380634984cb1c0149762b184a29bf30d0c6fc9148a4b734840fc8de8a4b324bc48990491295495e82489eaa4ab1bd42514aff897e12e457f52538ae212b26c0ce3f199e04d46c052519b5e333c0978d80a49f210c2db524d811612fc1ff524b8b421452450c8a10b6d46662599198a49312a42bd84df236d491e1b5881d1d6947168e2881ea42706ac364824aa11b0d3c3ec8ee3112e42340529212a48b069c0ef5243a37a2a6278cc6031e3149063368e00a47f184c396523d9eae41f26a1d2171a8617b28b9c06f22e6024a91dc60f031d48e65fb818f0c1e11e22e5c02104ee172a8aac18122a90b36166830681f70b4c07d42eb86ce0baa91bc0431fa9006e010801b01c1350e068802501c103ee07d870904f90a0e2ca85048503350c3b1415182820a0414181509eff0d7c7bf4bcd8b2e0d7c0608bcca46b01f479d4f67814a3d9a90ec677243948ce0bc828ea463050c3df522f8c46189c3c5503f82da40fc0cb408387c2020a916c33d070548ae1a1877ca453013c7f1422d9dc208b42ad8cc2a44f138c2bd52258b2e380a911d1d70f813e9e31c8fa6a44312d407847a583ca0d143d2521f8b0a207a90ec7170ef12d5e3498e0a969f174430791aa8fef16ac3fb8c84911b1acc44690a2969b03040ad4af19dc61de4142c7f90f4a07f614281fc95df15543be4aeb95d62d3c578867916ad2bae577867515d52bbe5a68aee90af0d8419d42eb85d6215a90dc18303b146063299180a4330874330860f0d39485e011801d01c11ac635886430db1485617682bca42719b411052118e0a1cb23edc7db0af547861a791e0a41f012c08b470b8e16139413e520d84f20b7a905c42903bd386e2af8e1aa413094c0cf83771e2d104e2098092a40f139c38652058ee209ec19d52038042004c06552018d521e228f8c33d23e108b6135822ca3ff0f4c21b4fc386823f0a8fec71510d947ee0b8817303b139161cb8e44a3f31d1c17051f78086032a8fac5d10d953f7608e8fdc845b1dac39c822ca3e719b436b51f186d60be41c04b59810a05e45ac431783b20c5c0ef51ef8c2601340c751ed8d5209228f5c7010e9947a638987190b9d374631785ec85070a1c1418dd103f50a061a28280a3cf1a9c1978bbe8fb7138426f827c847f0d9c5d3409f847e027a140c7d70fb6202c3fd8280862f011c1274281862e0a040fd4fdd86de1d0c7ee8bbaa3b706a412351258b12476c7824857a24a215a8f2c5891891478e0228116a3c345947878d92a3bf174439651dd8c0a1cb28cec0a509010df68ce837ca3b722cc2dc8c488eff16241a7877f112d476601180150195473e026804b0541042608481669abf34ac66a80e31abd2c8668e8b211ab11fde25683d309b504b633184ac82130e5c084812d04e24772096c10906ba058474491df04e609d4084835d02c2476c1cc87f706ea1dbc8968f0d239e054c65582a7030e0cbc8ec8247049a06840d991b71e76009409651df8212477671b8160a3b71ca408451d9927a21628ebc019001e0332096c93d005621640d080830496077c31a812ca3ab009400b80c8a3a70d7439491d18b2a1e1a8e7c7930211192e267864b07aa10ca8e6c59308fe15c428651cba02a3e628e4c6c522152d3633e8b4c821304240b351c7816603c28e2c5510a31470e0f880bd219104261cc8108a383182430282a6a29b0f4c2d5914c821304240b351bf8d52092a084c397021146f608e8ac2a377151c26e8f33876e3cca8dcc2fd1c7d44fe305869e821304240b3505d83e2432a803c17502e609227f6c1a91fda01dc1254109959a04243cc4473888a380a087ce431bc207e468e41098fee058423986c5127a1fdc1ba810902ee4172084c35b127a1fdc1ba81431fee0a94151810f021205c40c391b903e200ac0d08859049511ce3fb86c502c20d6c49e84730fee0dd48038177065e09d413982951d1222b402181e10dda194c89d913ea00f058449e811302c20d6c2398a63237a0a840bc8171235e1fdc1ba81431fee1c3c1a691b92376078c3bc9007040546f605280b302b6166c55d51bb8fee05841ba835b02863fdc8d782a102e211cc3368723227f0d6c2f68e890c9a44fc26586fca3730d6c0a18ef90492068c2f6511b8c1e1a7a82ec32f04e6093442c810f22353fde3b9905c847b08f47fb51b78d8e1b242f64f5f89ba151c2c983b70a093be63b88ef89957012c02682a6853b164c7af409f813e0a72651cca31956038c0738d1ea0bf166c1ad905e8fef430c3fb51098fb2442267fc73d19fd46d626e850d0a12)) (q (ReplayFast.packedGroup 6 0x14b43a548b98eb630ea031c06317f1208620b852b11711eb6607875b1865018e3f58c0f00c62f243ad8c33183e35e42968c170f5a1d3a01fc1c9038a07344108c23181e1d746178c1f09f2304c2fa908909fa00fc5d752ed98561b4c60d52eb8da6305c31a8c2aa5d31dcc3b88171074618542f652dd8eba4b72973cc4725cb1d5c971cc3b09f23112970c5c50f314b7696e92df8eb6322a96ec4f90eb632824ffcc4113fe30e296dcc6918ae0fb45c252d98bea17cc62e52d7896e19d441252d58c5618dc0ed43d180d6144c1e844ff8c3e13fa5cec36b0b022e72969c6b318d54b461a6867710493d6e21f8f5aa59f01147cc4fc78c523f1a3e6c36b0b4a1f348d2481d903a3dea966c58b0a094b2e2b885630a094b2608b850a966f169c7384a11966e28442588a12966f12fc25c8b36941712f42618a0aa58f16440ad4ee58b1615147724d1386b205fc68952c5a24e1a74823c773208d4b0e1358fdc973b0d0c5ce8a3910be21a477187bb22921d641c04b8784ea46dc5c352c18dae1edc43152bf8b5a44b43df4f859f0a16da17cc33d05f2491a818c68520614af634a87250f0d4aee2d085b295c70dc451c453586822b8a01ec03d0a6944861a39120a40f037482e513b84f6481a363c6c72275431e19a80a70cda0c8c111500780660222113c4f9044d22b680388ac9d4b0d6475248258b0220927e5c35b1f96431c15452b9877e43140154af386de2bca6e9c3411ba548160a29204a56f254476692b586e2245a766c5a31d9a16ca946c52b25194abe1b5836906ce2bea955cce107ea33ca914c34d0ef547062c08583121542be1a5814e95c70d2c571506d868641b2798d0910945374e857814e9af718b47984d118ff2080a64dccb5152d118e2d185a11591027e2d68167073216b40b38d0f06b6118c35e86c10d8a1b9c37086df2452027c2d68c9b087e166c943872709f2430c6e98d1499370e5c1ad8143071a34441388e8902263edc6bd91af0e46402464d85ed06760e9c1d290118ada12926bdc35b1d12044c7db91cf235e077c39180cd004a3f02688c35b02860e340ef8f3d1af600640688ef9191a07d24b0c5a313d9223e3ec8897014a0d64111832f178d118e2d692292186404404f816102ce44b41c69285191a07846bd81df030a344426584cf0de21534744859709ba044c2d5846322862584256888f0e064a02688c35b094e386c6cd86fd25560e9431e8e89022634448da850d08121532688c723052a34442f65011a452027c8c384150c5e0e9437a85ad21864aac6cd8e1b0a9a05840b3912d190a1efc1ad8113071a11148e0901122854aae2b692a98aee12a2952c85f0b694a862d5853aa4a715a4929528d80fe0f92941c019001e0322940c63d0bd949ce28485070e56499602783c6a45316b40b08113255635546c0466b8bda07bc33551699b82458667092a519e5450e940850ca12315c42b18508a0233c348b04e079c0e2302766cecd10b9229e84884ac893b008400980cc813f16b424e86df0d8a1b0435e86e9013e450c6aa88a7031a350c13a8fb702c140260b892a89db70d6410f9011044513ae2ce8786813f3b6c24e86bd0d821b1437386df23a6027c24c85ad0f3a0d441c6914309d603647b283c12011450e39587231a8540766078c230eba30ba804cef91a853b6e24e86df0b5a474c9464b2786d631aa24ec49d164e1bec6aa86f519192c9e6aa85ad093a1a443ce8b2704c60dd40f5824906b23b6c37e81b5043d3bbe1d2868e964f16b424e86910f3a098c6aa8b271db71bb46464b27893a16b4348879d04c60d646aa917f00f61a3c5934d919526446455b4b278b5a1a443ce8161071a098c1ac81431d12192c59391428d1f15b42bb84a28c97044c6c8449d9aaa127425784cb0df61bc437a85ad256a05848e980d51d1240740529113255d13ae9508e891a1d12766aa85ad22d240240b092ab0dfa3a2424e87290d1e4a8224ece8901ba037c95586fd0cda029c3ce838d200e3b6c777843f0d161a04932905f087e0edc219864b074a127489492890ee213aa777cfe3009a078276dce890b2e044c1ad92291dde3d448c785071c060ea42b484e10056417c76d4eef9dde49ca804c5ad22d2058495586fd0226165c744900908ee3f9421f807b0f9610cc2b485ab0a9a141a8b4c5ad2556355437691d30f3a0e348b4843f0b261fbc7b2872701320f0c1db8ffd02264adc06f928325114ade3e58fe50b5601dc8229250a55f4abc2c089eaa2d316b437691d30f3a0e341a892ab1aaa4ad489d8161200e044c74491c125423f8c3918017239e17b41979168a56b16b480492b39d120582571c34f15c54ac679781de9d130d6c74452ab8de60e6495552af93ba44644f652658a9a16ac3df8ecf09461dc41ef9264a18b13848624fc984ea3f22956c3f91d2949ce21c9273077e1dcc3328f908d231a448e952aba3a61e72951c21f009a032a6e0d2a31d3a0fb47564d8999da37040978d88a55305d410f52a7a5463384952c3eb19d14a8e1f983f91d2146961a191a4a54332ac7f1529f8cda029a798cf310a854a760998daea4af495c4eb529b8c9a3cf294cc6050c120a8a94bcf270ef54a5639e8dc8a5270dcc1ba8f2ea5231ce4522528f86e20dbc5364b2786b22c9a946c3970f3949762af925c9473168c51c528b8b32) (ReplayFast.packedGroup 6 0x83e107804d00ee026406680e104b21a3c2648166940314b4641497f8636071c31383d1192a1dc43b78759192648fc14f8755826a2ef20e3c2110ada0cb4199857302e2182430c81c70c9a18b416f8127176a14e20e4c76f176a1e642e28c72838f05c43048619038e189c1e88211007e1dcc3b892e90bda305c0e483ed0eaa30cc199832d05be2614500865713561ce44bf4a01976a30024c2c2b1130a1cdc1e7475583920fb43b8874b0e9a144429682ad18020f3e8208fc683931dc45fe8629079e317c3a5874d0a2214b415681c9200240f447a43cf97fa18a419683330e5e41cc15882df0fe620bc629898500c21cdc1e78bb507e21bd46274627863600fc5c281c716dd18663b98771074a374218dc3d1042200fc32081df0c4e1d545b58b75007e28045bc8b810a5618643b8831a9403187c01f83eb0eb62e3c5db90530eba2e0457d8b8d0a5a28045c54bb787d601b482a4ba38bea2e661fc906a964b0e947d34755842200fc32081df0c4e0f443ad875d0eaa1dc43b7923f053e463c59282650b861d4a592cbb5231d1d563b8876f25b232246508c090a5a42ec02f874b193e18e46368c6718fa1bec2b7462787a2189c3aa8b250eba3222592c503026a2ee23aac62707a213e427d875d026a2f02313c3d10c4e13e401f875d1719189e01f8b808c331d6c5c743d18422189c61a8619186e0f4462392e90c5e4b9461e46198c321d5461e48b9976a30ea30cc627186a4ba401f8b7117f6017c32083f303be22e482a8618961700bc074808c8c332dec62086f30c3122e6366861918821b3c36a8c43187218cc623876f0ade22e2313cbfb007e189c61b875503be30f42fa803f16e20fb4314805f216e30ec3b786cd0c32310436a856f18711d560e38c0e8c4f1dcc3b88171074a189c61e86091ba1189e5fd8211007e2dc41e88c470c4e0ccc19682df074a19041fc81df0eaa18d46218b0b20a61b34367861918812c2e02f88750fd6066406d822917451d563b9877102e217b40c38b0a87a31dc429b831b8c721d2a108c03f0ee20cb419982dd07a2071c18d8b7117f630f45e5861f0422311c5cc8bb7186a2c945e28c370c721d542948c3a964b1dc482986cd0c3222dc5928c40978b187c02f88750fd63e7c6869000976f00fc5b881c7187a2e6402f87730aee0ce42b6856502e20e8c30a8fa7186e41549748633188615b40b883a30aca1dcc2bb83390c2a3e9c61b8055007e2dc40e38c3d17324b8c30f85f30a46192461d8c390d9e2bd46204b9987f20fcc61a8c370c724ba2108c03f06362dc45e583d1038e30f41088757188a3fd40978bb096171dc43b78757247e3112108c3d1038e0c6c61e8bfb1796409c3f68f2b007e2dc4108820f18822e6458592e518692c963678c42961700bc2f8913c86370f440e3831b1616224c3ad831a8c331dcc3b786189617071c01f875b17092bee3b9876f0d9a1b3c5c486198422446a18dc3d1038e0ccc19682dd007e1dc418d8619232e2e3a30ccafb0c72186257dc3a50ee61dc40b885ed0c26224c58587550a522bea585c75d19412bee3b8856d0ae61d3429e489382662f5a18dc333065a0b7401f831b11252bde1f983f91895224e3b888930e9a2e3a449c1330ee21d345ee431b807e0c6c5b5813317890c6e01f831b0c662e3c30cc13317b90c6e01f831b07a2071c199832d05ba18fc44982af16ce2f5c3a78bd107e618642b685730a2214ec1e7882d1e561d745ed84f920ce2f3a449c619038e00fc2b6857303361fcc417874f0a2214ec4498bd102662de2449c03f079e224c1f98bd725b604c427d8bbc912700fc5c28b6707d604c45ba84fb16c90f46199832d05ba00fc2b6857303be018c44986190c9a18ac317854307a22ed464543d186360cb419982dd181e305c19b832d04920f445e28c070566144c57b8b250d662c8a1e8cfcd0fe620bc1e88bc895ef2bdc39b8afa912705c4199832d05ba00fc0ef860900c61dcc3b892e90bda077c585856d0ae60e942a18333065a0b745db889317fe302c5c78c6f07da317a605c98105620ae45e54bff96d62ffc1f68bfc976f195c5da4981930a1cdc4c04bb58ede170c3cc4b0b86660cb416e8c3b18020e942b685730a862f4c157898513021cdc64548938ada15cc1d2854306660cb416e897f133e26ac3a18c4718160abc5ee41c9970231941f68c5280c71dc48ba403f8ee20cb419981b3038a072401f92ef25e60b740319197112527fe62983f518e5224e4498333065a0b742b685730a761d3a449c047064a0ccc6bc88930c2a13e427d82a5031e27fc61b92f517a127fe6bc889309f613e41f38337064a0fbc58589ff187219b49784b0b8eba2f040988bda948b303c5d781311791224e44983eb179e30d43ae8c5d026213f45da4893986e2f440988bb70eba13f46364063a5e64bbc01f83e7039206cc03192df11262914585875b186d2c2e1f5875b1869291663783eb18bd224e2b685730a86011c19283330c2a0f1c27c84fb054a063c7bf8893188e2f740988bc291270c9419982a5065a0b743ad8bfb179630dc5d882b90a262c2c0838a448fe3224c3f852f582622eda979c04725e600fa96fd2df18754bce1f38f98a5e321f411152ef839a0714611406380ea00fc1f38dda807f07140e68c23007e07240e281b300c52e8e44f8ba2a113))) (q (q (ReplayFast.packedGroup 6 0x2f2c42e885f1dd649747708ee317f61aa446185470e2230b44d790bb1b7a216c74d811d0e89258e1d38f8e911f3b8c8a3866d0eea1e8c4b1897707320e5c44740b981722f4461c88e117b3311444b40b997a230e447089290172131c46e84f5099e239227ac34f0b124b5c6c986750ab220e205cc0a5017202c405784f4817324a43ba85e50bae1bc405c44f59252131c5e88c3911c22f2c49483a312b616dc42f8bfb0a8e13dc4d785a109ea2f64689897297972f2c0818ef1188b1f64621c85f0b6d2f2e5e58c41a49e22ca5e5c3a307522f2c4614c398b8a0e8c6278c4d1815238661c85890eea175c2f483a311c225d4084881f0e5a22cc28585b902063bc261cc7750bae17a42e188e112ea042438b872d029200a400b83a3020e045c6c34c098bbe17a43a54bd192522f146048bd1095e26c25e8cbd118120d3c2a58c21116616e461ac7e511c130862c4881f12e930265e88589186a30246104c3597a2162461a8c2190be308261acbd1095e16241d283a30fb23b8c44b9147014a19b42408c2110ba151c5e78ee1135e49743548c34986f130c46e4c3590b626ea610c54713812f162a58bd0936326c42c98bc4938327042d94bfd86d60e025e8cbfd074605243ba85d70052005c2f48bd111c2042439692c892eb23840848974981716ec2de8efc97fb0e8c6078bfd1815303e2d189509383168c2d089c0981716242d94c09869e1f64771914f112d2ffe46584b9125d2ff642f8bfb8fb23b8c70e8ef097bb3c3c8a34bd187460ea42c58bd10a0e2f6e3878103205d2f461d183a925992f3e1d183a90fb23b8c77888c302062f2e387850c979319b48e64bc5874e0e8c393847b0cda2f0e05288469783010c7914bb79cce144c6d7476d8ba2176c350408d82a6033c0fb876c80b7016c07383fb01192ea62fb864897330d3433b85810ef92e367aa816696e3433c2834b658cc247d434e4afb8df64b8257bc34f1e02451a107c5c3041d2bd62d6879891271dbc44949f5818e05824bfcb8d0eae2e3c0e58b8091eb31f43ab8c7f039631ca45cc577202121f66a38f1d10f9224e1cc879a90fb187436a90528f8f03dc616479d8c3a31523adc5730a191d063a0886c84731dcc11c918a8c4f0e643cf456f8b7e1dbc37a87988a832bdc5bc83eb16e911ae7d78b7d07e6318214fcc5318ca0fa463941878ede15ba01fc03f02e2061c0798613036206bc0da901c8537224c61e403f807e061c0d78c1681e71dcc3b883a5250100fe01f829b17020a6c01f80f316ea11ac0c381b5170a18740d88b710ee21dbc3ae8b8d247e0a7c5da8b650d9a421a079c18707921dcc2bb87710ada0e8c30a8fc10946061c0d881af064a0ccc079446b830e06d401f829b170a0f240d881af064a0ccc1f58faf16ea2df45c080f389f213ec15280f2867313ec641429b8536061c0d781b518450a6e0c3829b25d218ec96e833887a31b4c6154339830e0a6c974863b03624b9a14dc187036206bc607829b030e0ce4644813317b61d6c65083cf8a5a0c6a19cc18706720a7c09a813317722ea4610875b17850ce63b8876f247d0a6e0c381b105361d7461a429b830e06c41f9861d00c240cc14d431b8ee2071a14dc61d20a61d7436688b8838f18ec3a54187838e070c0c38bf883971dc40e5429990ee3cac5d142118ee2465a0c3c03f038e070c0c38b6e839718e4294874a830f072c0c3821107e6017c2a04211830e1fac43a87f320421fb479581cb0c3e071c0e187710ede0a6c108831b05324ba430a83a302e20ce42f98c888637084418d92d9079d0846108831b25b22e6462942118ee21dbc14c83d10422101c60b43d188d63192108c615066e0c942b2857310fa142411182108537072c0e381c302e20c6c14d83a30c2a0f4219cc33907f64bac32443398ee615dc19c856d0aca318463e8fa71f610a6e0e3831b030e1fac43a87f320421fb479581cb03864b6414d83cf879e0fec245c3f9189d0f3e609861f0c92017c01a89f5011a12ec60d429b838e0c6c0c387ed1e56072c96c8b990ede312c62e875718be16fc2e383030f39061e0e581c703860a6c1fd83f907e6307c18d83cf030e304c1d1817107a31dcc2bb83390ada159460b8c2f1f4e3eca1e7cc13183603ce5fb8055066e0c94079429b838e070c0e5829b0c3e017c0cd82ad0ee2304c18d8c2f07a21d5c6198c1f0e9a171c1e78c1687a317d47a5431b8ee21dbc14c429b8396071c0e187730aee1dc419c856d0aca1dbc0b883a30c2a0a6c7d38c330eae0a64617429b85364ba430f805f182e0f3c18d8c2e879f1dbc2f987570c9230cc60f86cd0c6630ac3cc8c670b7e306a18dc4f9183d0a6e974805f10ea3e7c14d8c2b0c6a429c60b429b81b62e8443a8f9f0c2a0e8c30f805f03360ab43e382290ee615dc19c856d0aca05c444f8bc9204e047461988f51f4e305a14cc29b247d084614c8bf6841f0e5c3a941cb838e072c0e18c2281e703cc57a8222838f071c18d83d104221dcc3b88171041e0f3c1d285ed0c26324c24585370e95122e3ac8c94879f071c18d820f25d2300c01f8c6925b625fc3b8874b0e9a144415683ce841f189c18d81c7180600fc0ef82110ba225fc31c863318d23244500874f055a083c5cd913118ee413c1f38e131905083e6488c69007e083c5d2848b07ce0fc496d887d18ed) (ReplayFast.packedGroup 6 0xa0e14185c30b991e7e01f821e8b9b1e642f285df0b9a16a42d586cb0256059c1cb85df0bd21d2c49e8029003e239409290fb0bbe17a43a5888f1b6e371417a89808b9b177c2f286cb02560e9c1d284a50ede08ec4b98c6e82570a0c2e0848f0f3e04ac1f388e109b617346228c428b9b0f9c2ef85d7074a0e8c2cc8efd0cb22b7c2e68b72825724a43cf85e50bbe123c36586a9098e2374263893d095e17942eb85b710ba217c7708ee311e21a74481814306aa3bf44d181590255240e4d8890d0b461e3c482890312160c246c948f1a25a31ba46ec93d091e12bc35485b710ba218c4348ee10f6e1eec46e8bdd02d1237649e84a1095e265c46e85a30f1e4694184899325ae263a46ec9c7137619d436b479f891e177c2f286cb05061aa43b7879f074a0e8c2b788dd07ce23842a048dd927a1dbc47884db130a2372478c4af098e1dbc2f285d70d3a31b22a0c54125b512864d9876f188d0a0e14184a1068f17f4263892885072c9c25084af017224f43548c3f11e224344db85b510ba217c77087d9050605340818bfa85070c241a3878f12f61ca414149b78172303c49e490d806e30fc25789b1136e168c63585b5061223a4707885e91e32c9c25086a911e22432637c5951df923c605c893d095e23c24d8c9b113912c9e2508143091e3f4405c893d0942123c5ee86a90bfa17942ef86cb130a175c34e84af18da1e7a4cbc997164e2722636cc471312268c60785b49347217c7719258931300fc19b832504aa087a4c2cbdd095e131c62289a3134e26ac1928337007e16042d18c6b25a20dac4ab8989126f0954063821c894302e42f285df074a00a400f83a3126e10c421781c103a607540b086cb0f322f742d584a1181204948f3888f0bfa0e946e48da91b7e26146dc4c65874e0e8c2cd80c708f51d1612a874498c31a6c9454c5f8bca175c1d383a323aa11ec2408c378b321a7a478cc3f0b4631ac2da830910be232c4788e0f125d239661b88e498bb04d46b74c37896e30da508c3431b25223e4478920936715f461f81431df923964d984b911c9236646c88e5097e268a46cc4c3097a2362505ca11096e282a627c3a50746313c67783eb18a70fcc66f4c4f874a0e8c74787b11d5131362d8884110c5117e22f8380989749ac42f4c43988623c2623c5810afe26da622c1430b363bf21d4c3a30752164c2864c43806e252a61fc5830afe240a61cc6cb094d30d63c9816692bf16644af4c21827a1f4c40b838093870e9c1d186931385302e1b1815a854b0d441524bfb87460ea42ca850697bb1dbc0a1859d1df925f64be8c3e97b33c0c0a642a584e20bfc1524bd1868638125e7c27105fe0dcc16e4bcb82fe0a9a5e2c3711d992ede1b58a389387166c063847e89b312e42da412b84aa3c2a05cc0b9126e1364095495f874e0e8c87e412b8172257c370812a936300dc48640b98b5216f405c876f0f2a44e477e40b98bfa26c44a580b911e126c60ae879a92e7007c00b8fd300ad258e12a8f1e92bf0e941d1893712b7133421749378bfa24a246ec9a7006e23f2468cbb71ca520a62d3853a8e8b0dd47d645fd802e0f9c00f80930e8a0e8c1d288291b821bd41d183a5105217f46e0488f823a24da414c74510521bd41d283a322c10a0e1d183a9050520a62eb85df07ce0e8c1d292a70cb233ca3a2c3a507461d146708ce907d233b23a2c3a507461d141f883f71d211d161d283a31d2a0fb475347279c5248a214fc58d0e4d04ae2d48ece806f02e401b85c3074a0e8c14f8c0b0b8a04aa14fc3a50746171414f45fd87ce177c2eb8658806f02e41f385df0bae0e94468803707ee0fa41fa896319d6196437b8cca806f23443a280370bfa029444b87df116a30823d8c3f919cd17f63a280b9069e17942ef85d7074a17a44d885fd0fbe22d48a390491b2619b4229895f138634cc13083ed07d6088465381cd1a7117f63a289b1069e30d201bc3a30b6e217c3ec8ee3111e3bc444b88c3228e00dc05285fd0cda12041da88290f6205ec04491e512e605fc4ad8d6b11b923463a280b907ce177c2eb83a50746234474788e119be0fcc74b86590dee3932468c0b907ce0e941d188d1178a3a4c1fd88e119b92f262c9847a978b0e941d188d101720f9c2ef85d70cb21bdc72548d181720fbc1f883e7074623444708ce291a302e41f883e70bbe175c32c86f712c60e8c664474591a21d124bbcbdd1de125d613883591e9d258e1f388e091a312bc1d188d10b6e217c3ec8ee31de2225c4619147020602943878bc891a302e41f384db095e310c05c83e70fb2238404f912111a1238600f801701252346468916512e520e62c48839228d02e64948bc501721d1689289748e2309ac90a40b997a216dc05c871112520e8c42f87d91dc6225c8a380a50cda387a05cc0b90e8a217c447c7d91dc6225c22991468e8b2f442db471197a216dc2c4885f0fb23b8c46191470e1e19b440f897311ba3bc444b80a5020635ac689895a89eb02c465940b997a230e44708bd9014a2f4405c8c3911c224a44b18711016a13d462088c289eb2f4461c88e10e2213d405c8bd1187223842c483a50e8a3b3c92e859f179e4a923a2c71717a20e8c05c8c3911c224a42f485b71d2a217c2a3888f21761b8474d87571d2d1c461d28bd1074602e47478c3911c224a401485e90b6e)) (q (ReplayFast.packedGroup 6 0x197432d8460874b00fc5b4861f175221dc7a9803900f617dc27f817b84523f9201cc03f16d21dcc2bb85650ede2d8401c817b10ca2e240fb86f3074a1a7a1e8c299039608e4485846b039e00fc5fc8c1b17c230ac5d083d10bee122e118806509fd11ae0e7806f007e2fe460d8be10c3e0f445d4809310ee01240218f2b1826368c5cb429991b2083c64141cb91b2072c611820f1219072e46c81cb0532307a0e5c1cb039e11ac27c848b07f60fd45ba448b89162df2235c46b12fe0fec47a41cb983624141fa81cb182630cc27c8757185d242e485876f072a1ba43cd4913807e17dc2f98bf2921b320c14cc1cf17020fec63942398532242c37482389217083c60f429991b20a640db92ed18450a6646c81b70d1e00fc5f0816b1856308c30d85f7121605cc3b780f3037a2ea45b788771ea60a64019817d182618443068c2f184e1bf432d8b3f134247f214cc03f17c20a645d4490b836e308c60d83fb037a2dba482cc2318360fbc60b48eb8aca15cc86748d9841e074460f479f80ea1f02377c0491f3117f63b8832d06660b7c16e862d211117a601f8771064a1dbc19988eb23b917962e8874a8bbf13742a2850488cf056c2838509009e184423383c68baf005c111821f01323d0a2bec1eb0d4e0ddc19d8bbf014e01dc33682bd043d136600b837703d609c477a9063028e431c8e7802b24c6476a250c3df21690e9e197832105410e96351860d08f50e8e00b860f119d0af600b86ef00ad0a7e009901284cb1c04906412b8256099469b844d1a61099622884531d2904ae75c8d3d089e3a7a05cc8070f760af41858380802f0a7c2d6801702cd009626185b6803f0d045fe401784ca005c05c893d074e0e8c26c857d0b0215fc00f85ab125e031c63284c708fe153434d85fd134d007e2be8143002e0d4c05c893d02560e9400f83a7004a12b477e84a101c2034c01f893689b3005c05c893d025613644a8911911b1136605c893d025617942ef85d7074a0e9c2f48d43095a167c2d589c110ba3b8426c89510f3e245a014c373005123f617f8f6c91e3168c62c48e9898623861b892d291a30dd412a8f1689b3254400b80b9127a1e4c26c8c0f0b66217477088d10256330c46cd2091241234609585e50bbe175c1d283a70bd2350c25384ad099e16ac2a685fd11e2369c75a899e89b3005c05c893d188e270c8e043478b4613620c3ce07196900de3e885b0802f02e400b816080530bfc7c04017868e005c0a181870b2e3bf405c8037127a311c2cf84af134616d200bc3470286061c2cb8efd06aa17942eb83a50052007c00b80250f261a843c380cd0732056c2d5812509fa302446885e50bae1a844de89af12ba19e473143478286061c2cb8efd006e02e446c85ab0a9a0d1a46cc4c7006d23362c0922891970e641cb81e08fc7442442f479f98b2251201bc03712250ea6387828384e20bfc7db403782560e9492e83a30f3e345c33683a7006e45f414180b9127a25143c9894b0b020d343f189c0850704ac1d283a709461e7c366828307460e9c2af847918be054c2f285d70d3e1e041d440379252232c01b80b9127a177c2eb88d90cb2313a465c79f006e0a0c00f87c085070e9c1d1847b0506120201bc0370f3e04ac1d28017074600940648d52806f1e7c0c38c450b3e0e9c1d192870cda00dc3c980b9127a233425f88e111952336466890511d1232e3768c4e806f02e449e879f0f260e9c1d189571356269c2d18581069a00dc47e92870cda223a3cfc017004a03341cc88cb0f3e244c68f80b3125d1e7e05c8bff1279099605c8160830f04ac1d2868f0ede02e43cc84cf0996061c2fe876f134e255c2f285d70d4a267433e890a830f1e7c0c382650f3e061c37a8397121a10a4470490d807e0782485c6fb184d24162c0834d111f1ecc3be479f82563bba2e6c3370f3d12c61f783fb19b904ae095829f927a02e62e180b8825704ac2e6829f0afe24344c7429f853e04ae48284b10b46173409586a9111e1e4c623890a853f241425885a3053e16d2486c90509621aa42d1836b1f0a1e3a485ce07256a1e3a482c5cd17fd23ae27e82a0896304ac48285cd13761b8437486df074a0e8c25889ab0866242c04283a31cb239342db845310c61f3c07888ea89630e941d184b11cae39341f58e50921712e4475429f82561aa442e8ee1053d2416373812a9207168c3c448f1899e26aa447c6c50255173609583a70746173444786df250d173609585cd0dce257a2e6c5cd0d520e9c1d189b10b46223c478858318d616d4184885f0fb2053c0528bc891e3223c4d885a30b9a1aa41d383a31216160463585b50612217c771877d0cda3d92447c4cb025517361d383a3095e3d9409586930cda12bc4af86a90b9a27242c086c5256d17364a585cd11763b8c2c0877d069a244a2e6c5a302561aa43c783710d8a245a14fc78f06d60dc43628968850717942eb8c370d4108ee2e181608257251414185df0bca1b2c09585d7074a0e9c2e685a90b1a0a7c252866d0476029c77e876f0d3e319462145cd91960a0c09586a9074e0e8c49e84c3111e1734943866d11bb4b042db488f8986168c46e83a3074e166c23d80a5250e19b4632888f1226222c3fc8ddf11cb0c4c184820091bb0e9c1d18c5f18c2310a447c3a7074647cc94345cd874e0e8c62f8c611361) (q (ReplayFast.packedGroup 6 0x169c70a4017802e019a34fc017170d1a3e00b927a8cd7005c95c465d802e4a22318c0171f95189e00b8edc8c03005c33545fd802e3e422fbc01724bd17c600b92488bdb005c8db45e9802e46422b7c0171a29150600b88a48a47005c64c44ff802e2162245c0171f1511ae00b8d9e88c3005c7cd4411802e22b21e8c017119d0b0600b82c0879f005c7ed43b3802e1afa1d2c01722510e5600b87208673005c79a42b7802e3f3a15ac0171f810a6e00b8f8c8513005c2f6402b802e00aa079c04900ea10341f287bf078d018e0738fb4805b16042d18a390b660c2494b400981e600b40318641001200fc83b81d883cf16042d1888e82fb012c70840f381e6018c3208009007e078403980f30012018c016817d214a29120bec3cf0f5903ce0048063005a1dbc07985770ada2bec0be86e9094505f62e1862681e705f41998c050a520cb431e928d05c23cbc3b782890c7a30140408333065a4a3429482e11e5e190414d817301e6079c306803f0aca15cc0f090a50a19079e3b781e685370ccc6028529065a18f494682e11e5e05cc079876f0c1605f40f3c1e70513096412d879a83cf0cdc1968f410dfa2ed20bec333180a14a4196863d251a0b8479786c5176903ae07b9096805b00b40318009187605f496f882b17a604cc0758b8082fb1dc42b685731baa4b7a075c1b9183d00b60318641001200fc0ee8063007e15dc2b685650ede15cc042829b056a1bcc37d826106720adc06a806f214a37d47a4847d005a2e4c0448bef08a2274459c8ae501d6293a016c29b056a0adc0048063067201bc8528df51802187c36685f7175221dc7a985650aee1bec379847d007e0ccc19282a1072a00b40be828903cd0e562b2857311d6141a15bc29b056e0ad219cc6fb13fe012485e82b78ada1bec37492a8856b002401f829900c50a6e0318009112600fc14cc64103b10a263b885650ede15cc39686110a0d04a67fc850680c704a403186f71125018e09480090ee61dc40318289176a0a2e00b926d23010a263b7877100120a2c8ee85650ae649c400b803f0ee61dc4144428b802e00fc3b98771064a0ccc94c8289a4da17b431881d68473180c34e41e7807e079c5f18bf305162eaa0f3cfab05120a345d841cb8c06083a0c9c03f17c22e5c0fc8c2680c704a40e0800900c6072c19b8325007e064c10e87730aee1dc42b2876f066615cc11c8ddd0bb24a640f3423984721714031800923960ccc19682df10561a3a11cc0630012472c199832d05be20ac2bb856d0ede1e643709254839701c40c985770aca15cc2b78bb50bd21bb423e8c110a1a070407b85fd0245018e00481930aee15b41968565066615cc0e5856f208a2ed42f486ed08fa304428681c105ba018c2a180752149072e004832d0666072c03181c105b9072e0e5806f01260114024918e839715b42b9853d0012064c2bb856503963d2411c85c502c1072e19b8325007e00240c9821d008a072c0494239840e22e2107c6ed0d3d072e00e82070ee615dc3b885650ede15cc0e581e7802e47742828607182217b4326869f10e21e620e5c0090aee0c942b683332532377425641938aee15b4196833300860704049807500e201bc16e81930396054c88e8160839730ec5e981311771064e2b6904500c6412a094cc23007e002409481dd170a0a6c0c98c050a56320a0c9cc3d170a064c19c87551879064e5c28c6900c200fc5f58c570a82180409a8bbd032643945cd4193807e2fac3b7819315f631da0c9cc291f722c2a094c009032606e401f8beb187a300c7cc8013008a01245de8c5708221f843f581cb0252280464a8fcd00da01946348ba51042320a0e5cc03065a0ccc15682df200220ac6344193807e2fac0048c3d064a0cb41998bd7032609fc15182a10a06315c0dc860100820b74601806902fa1f843f58fcd10de32541088c68832700fc5f58009187a064c144828719262ef427e8c82832700240dc8bd7187a0cb43b7833305ba300c1578b11161e320c1cc85c316122e745864039953619dc54e4009807200220bdc093008a056a01cc3970b8a1d4a004c03f053200242fb85f112262f843e48bee8013002411c890b03960a6401c817b055a00fc0c981e710ee21d47a98f9f072e0ad41078bf4856b00fc108874f0a223f1c5f3820f80660eca0f3c61f0ede1924366879b072a4bb20c9c299047223640e5817b0c3e0f4401f876f032621dc32486cd0f360e540ed4193841e079c14c823902f6187c0b6819310d9083e0e580390e7226a20f3c7330071065e7d2837e832708e446c890b039600e40bd82b5056e0f44174803f0ece1dbc39c8b4303b60e54596834306fe204c40a8ee303262b9c129826116022d040f486ad16be202a0c9c1e70ce22bbc405403980120a640e58239121600fc3b7803918562fc460383950c3e017c0cd87eb0f3621d43668ba88073002414c81cb007e1dbc30d819300be066c01c87eb17c2022443a83950da62dec3cd86f317dd064e11c817b841e300201cc61b03361fac43a876f17521b3436986e5183500261e88299039608e4485803f0ece2dbc5be8b6b17162da45ad861f0da617dc5d4852310ee21d45bc8f530fd622042458b6300f600e405283a5000201a40be886516ce20ac5c7800902f6065a004c345001205b40c982b704d611843a086b888c3) (ReplayFast.packedGroup 6 0x1b2c2e18915129a25043598e6491b31e5449148ad8f2a057a38ac17502e20d5c10e81928b9f1c6c38a85ce82ef05dc0b883590541228e3ec885f17050aa638782a883170c040c5489385462f6c15047cd8e6e1f32436ceb51265219679392ba8ea31cf43b0435d82d2231a15cc5ab1eb50aa60818ee4847f1cf46da41698326224c0b4811302bd05a6449817702e205a41ae8729055108163b088a3070905a610281930bc200542f58023057225944c1823f02d2032448380af1a4215143a889bf0e7a349a11fc8d905d223ac10282b91306259411f88170f6a224c0c98173002a00740bb817100460d6c74482a9019a1c3c3b087650e7a19044df81db09ba024c799854b02cd0ae6102891d11d60d0c70288170f6a205477188d9112608141748173002a00740bb817105720d6c154870f22921d843b285810e7a190408481db012624cc2a588ac857323ac1a18e05102e1f4c40a8ee30fb20d9c46c82e9032605cc00a801d02e2008c0b480c910ca41246b588ff10da024c47c81db0116459c32082b9197d219600a8023019223cc57b88650cda21ec4ac48f586b64b1a476c0090f7d22b62c585e102e617ac0b8911f225e1d340334893840a23640c98306840b064c49188d90602081243acd731a0a07e46c142058326057c43a82e90bb217ac10282b50e5a0ad40ba817702e2243c48c89470e2e0e14617881506763b8c0ab88931f2d08160c981671eee21d416382c9129a0cb45d989330a8a081470142b9857222b246cc8d911d7064c49148d985fa49b48fd8015003a024c2168e3e919f167460548ad8702228c3b148a79c8e37841468d7c911f04c46b942b385720acc7154881869a19dc25e882483270e340c944d58e2e25c2107c4d51d19064e107819311021c5c48c4881832617642f588810ede1cb4617420f91021dbc4a34193914e2204192876f0bce17640bb8171060a0a8c150820f0e1e040c089888f0326259481788f2914f0c148fd48a5883e10a4285488187222202449cd2503f237c2447c01500460322440c17502ee0cec43ac015003a008c0a180c900ad21c60ba817706a6402494f833a90df179c2ec817502e2476434e822485cf0d4c00a817502e2008c13182e720111dfe00e802702491b0e34e90088d7f3d6445345fd902a17363ec8ee30d7d15f60a4815e891700247ad447b9e66054c7c744798a7214ec39781191da90f46129857c856b050c3b783631e190a5e0a1876f06c60a5c15a8f0c87473e64171429782860a5a160c9ad13162ecc4dc42b586ee099a14bc37306aa3c320c6c37703d609340a1835f067609dc13c83a301760304015418b833e3db208ac0b3016228f2046c11506a20cc40468f4e822b04541ba81eb06a23c347798297031a0dd4046829703d604540c585ad056a418c20880c11a1d0ad610d82a70c161e0433086df13ea1a7211dc24d07a2091a0c5c297011a062c11d821b222108ee8e9818b852e0dd408a8ef306a23c340f5818b031b1f740c6804d0d3d062e14b837503d60d4408a808d20c6086c153860b031602fc06286890bfa10442458b2925a9062e046829704360a9c305870f0cda0ad40528375022a3bcc1348ef503d60d4477c90630d3a176c3308411047603040c5804f191a1be416081090b7a170c2e2911f0a0e1d3423c877f145628cc51182f51fb911e65688ad5157e2a745638739097611ea160c9cb0efe27aa15ac297014a0dd40f583511df2045478690630f261e5c36183b30212116420880c1018a32ac76d8a1913a61c3c336877e852f07ac77f42938212283a11dc45900f22342046c1eb022a0d441ba808d0526431c19d408d83d602340bf87dc811b012c08a837520c607ac20883510cda19840538ef9011a11dc306902910e902361ba81150cda029c0f583511e1a012c83184110dbe02342e2886f0f31023611d81eb06ea0ad434c9029048e180c08a866d014e3bcc14b821b009632340d0809307ce37f42de85df000a0234727423b82a608ea15ac375022a19b40538ef306a23c34025869e822b0d44199803f05420dd419b8115043a054c8e782a30b9a182c081870f00121dcc3b8876f09fa140c086841110e21e642e282b511da40bc4a342b585121b94315842e822b0d44199803f0542040c151870f0ee60cdc2bb87710ede0dd415a815d0b8617143cb913f111e0454281810d1eca22040c982c1025628ea160d02f14cd0ad61a88333007e0a841518773066e15dc3b885650ede0dd4959815302fa033c1268247056a0b0430884790dce1e62447c351066600fc93a488182fa104443ac2b5048d21c601f83370b9a087436f84108033006400780ca90df05fc0f591631dfe3a9434b878119561a7a255c5ab07a612aa436c58b076e3cb42a585710a0d21962c380b11ba5216634d8e0a83e707cc81847d1897e16da077c7d101dd208606388828f930d0c76b83828f5b0d8c2ce811106191d9e1e992a0874707ac1238f0b074608723aac1eb0176037486544038a26100a10cc34117b2007a09fc66d03cd017e3ec8ee31de23bec3bd40338066017c09f819a8417082c10c833a85670acc1578e2e8ea73f5c80747418132012c00b47338e5246d48e9472180de4292372c6610c6a0a2223dc2ad023a3d746e243bb8776030c23d46bf912e451c052866d10f51ae67768bd080cf)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x21be464886f124a252441c839b0a960e643cb894310e624b41db8e4e90e70e6c1cf84bb0d3d21be3ca89249073057447744f587360e7c874858709e91d6e33684ea803f0bf400f4741a0f645f237dc3b701d61c3c0a987790cda402a372c07500451b0e3368fbe8d3f19d441c466b86a23f12318c2610306194c0f046198c5e129a0cbc36b0ed6079419f81968c0307ac18f8277043e244c026802287c7165c0b4850c83e710fc1b188ff0f5a050c2ca876f0af6245416081f309c2009c0c991c3230a0f8c01145f184c205fc8ae43478b0a0d1a2f6c4c91e3517ae2c9902f1186040c4598fff21a517a603d8ef68bcf163c3c345e18f7e30422ecc2530d4d175e1bb8259060643e22b7c37304b22efc87d819f065e1cbc90082488acf15fc1a3456584aa0e5c046429385262c5a2a0c675118d148e2d484c9216513fe2619114825b198409644d98c16198c0134015802a1d0226ac0150dc9063600a818c879f005426c43b3802a175a00bc015002d0e9600a869e872b005430c4389802a19aa1aec0150c610ce600a860085cf00542f842c9802a2c92160c0150bd90ad600a85e8853700542b74289802a1502112c0150a45064e00a84fe82ef00541e74175802a0eca0b9c015074905c600a839482d3005419c40c9802a21ca015c0150535009e00a828880470054015401d841e15c47994015802a05842b3817102ea0d741af821d2012005400e85e70dda430c8fd401d802a007415a88df071a354200ac9330ace0d7400a802302ba0b9a011c923004600542b3835d20e20d7c11290090cda251c0138eed121d009e9158fa30b0a1352011c0150ace0d740ba81710fba19b43498023060205a41828922804705d42b3835d1dfe008c8428176802b159c1ae85d902e6005401385eb02e2064c2f382c903ae0b04396811702be0d4c1c4900910de03242b285e0858305cc0b885670592075c1ae81930bce41c416042c98ace0d740c985e720e20b2437d82c1860a0b022f3c5670bce17641af80c70d851bee2ec85eb0e5a159c0c982c906ba00540138023019641c408b858d05820d4c1c490090192178623b875a8327159c1ae817502e2064a164c56706ba17842ec817302ea05c40ec8659085a109420c842b0592064e0c9821d06be057a164c5d90ace05c41ae85e702ea0b2437d91d90d3a37da37dc5d90bd61cb42b3835d002a009c06392c8859317842ec856706ba179c2f5817702a641c4160808d1a8624e2160c8d3003a23dc160899111a600744ca88f70ace05d40b886fb23c23bfc3ee898b0cda0b22160c2c11329064e2b3817502e2427c0c949398bce178461c48c78b0a1f222b3c8c704b6159a495c5a3126d243e1c291a505ee25e2463c39912661e6a37dd07111ee25544c888d31a9a26522b3c6fb04be24cc3cd82610df508960638693044915962b285671e191bee1cc8d51118e099c00a80230dd2243c37d80cd127217ac2ec85e70bc2350c5d646fb84ce1bec37986e9126641d44a085eb0bb2179c2f08d430b2216ec495896712da37fc84c896a9257251c87887ef125525068388922927b1c5c6fc493789864b42112c17502e20d7c1124933803a231a497c18322c524a60d080df049516662cc878685031cdc1408eb4904b382c33688249243077c02381d8923b0b54167833a923309dc87749178f7e3012031c3f100c5245626f8f5a9227095c78544eb86c613aa10bc217041241f2486c5bf084e1532451c8a32241242e6c2812f19ad241e2d68d96841f164c107420b807e082a1ddc59b07751cce2ca87328f630fd43d8490585da4b0a47ec6dd1e31019e2a280668bbf0dcc47e40eb8b16177a025c04b01d523fe2cc92bc88c318147fd43298652118247cc03f17c10a161a2828482a30d2c0a848f385de3522475c76b16d9172e0a285ca8a8316ac2a048d986d24332300c5230c0122b61a2921c85d70cf417548718c062d3a436c2f519fd04e617a813890af09d48d04461866e11823bfc3b721a11d4e13c870c8e2b1374347c5470ecd167e3b7923088bf1384283440b83d62d5a1c5c45f0b650de63b7885685b302c442342c9814a031c42388f6858344944b74169928e24ac48e8bd10b0a41b440a41638b0a48aa064c8710325007600e876f01920d840b48f0d02c60e644384169871a05a2064c01500460b0406482b502d20e2c0c942c7813e0422160c169003a1c541c582b502c105a60b3801d8f22236445682b502d20ddc00e894d0e72247214bc3d30ea500764a6837705fa0e144098ee1004e007409185eb0bc21d341b2886d1ef6167c102c5c3205905a646c82c90e1e0bf40b4872f040905a646c837b115a0ad417e894106f2179c2f086cb0286163c3b7817302d20b8c3bf8545129a169c90b89150d662eb435f892b09763a0a0b4c5a902d2152c2a2904482d322b415a88d906f60de4163902d11b20dec45682b505920de42f385e10d9605a43c088d906f622b41b1817502e2089480485c5018e07444a082c109763fc20b4c8ad052e05a2164c8d906f622b415a83630286163c3b787870cda23ac133869b0b76170c1bc891505920b641748385125620643db894109761b5c359894c85b3179c2f085d902e617ac171877f0bbe102c03342c98bce17842ec85eb0e960b2416c85df1ce2102e34780f308164a12475c5e70bc2) (ReplayFast.packedGroup 6 0x222c462864b1572161444992790f91192e1bd857d0c9523260528e89150d192e4498ab9145616143e4866d1bf21c3c49e864b150d23164458ac511260d0c1c188151dc6364c55c489386d229d2445c89311920d1c3cb8a2b118a222a46ac6470ec5231656289e51a9a23142b28a60918b4494543488b868e28ac46a89e50b9a222c462838794ea2b145648aaf0d660e1a46ac3470f2e27945158ac523c22ae2469c08b24412326449815e918f022c8cd48c589a6152c1be4893868e057455248739b3613840c94865978203347f1905690b33b8c3b4922b1f461554142440b84ae102a429c36d0e21213e06383a0909b0edc2a69090904b130c25c8b46868f0d1c0b34821818e258a1a3cac9068e2b0a1ffc1a102d10d1e426816113ca0ffc4108ac703d609542d18ac5068e130c42e885f1dc23b8c412830906921e34543808d05fe20fa412cd93104a2ae2410cac70b0220d21a3c5810b460d1c2da84af098612fc5a38821167920d653a88e915890ffe426816113ca098c427840b158e168c55c834710ba3b841ff8cc3152d0ffe13183ff1069213e0b0884d0b46279453a83711c022ae42b3885d1dc21e34397883f06aa27941b9883505fe09c416380291eda30940d982a0909b2b0c0b085a3158e298441a85810b66446442f8a971dc60bfc1388fb70e1e233241fc739152d20e6336820e906b2b1c54385810b5d20ce7a8850a8c0305dc300480186b205fc13888928e830cfc2a945af8f66207a23fc59d0d36382421f80c71efe140c23f459f856e432a2aec15d0f3113d60f5825310b112ae0858f3288ab312c5f44141898e0df209fc13f029205040b043ff85fe02321d0c43f1c190e7e233857a873b131c7df401589ba12ac21f8f33002a3e3a1c0c3d30f1e1e34354872f0e810c5605e80c300450c3e302860309d504fe09f894f07fe0c3c49a85810b461dac1d0839f10020c5451c872f0b0216cc431883707010e6e2cb84dd09e90e061cd839d11924934493831989ba17aa187c13f126a253c1ff85a30ed623bc4a4851512360bec2cf892d06320e04081830e863312e4464430f8afe0e6c1d0839f0b5e217442f855d100a20f4187831908aa1f5414848118f7e10fc26587710012083c0b98547076e443a3bfce170a8517ae2a3900e8a2f233c2ce91b509d514560898733119d13d62a38508870315fc1cd839f0702233a09fc13f11dd08662c08865103d04fe1ff84f5027e05040b3413f823a04642d0839b073e0d54464891f0b2e04fc0ad8515125a15fc25c82190b6602cc42f8517122220f40b481ed08aa19b412f82228a2b165c1aa813f02b60e6c1ce85150b6e218c28b883702d249342218e0d124d145625784bf0efe249a09fc37b0b42029410c892d018e02f406189110bd612bc28a84bf1292249c1a6843f1f7e04fc4a745eb86e60e841ce85b710ba2124181924b0e5e0b841718277034a008a28bc3a1073a2174424924b0e5e0c0c881421987360e7c2bf84b9043113d61ff839d0742168428b8f2510c216cc2c084f512920e741d085a10a2e3c9443085150b6d052e39b814a8a2b24943c988c90986250a27ac3ff0b420e741d085171bce214a1ffc14112750e060528219989a115a0a0c141129d052e17d876082830e0449288390702249410c814b02821cdc2d283a1073a14544278837129223243c98943124e13041ff41418282162427a4219843224d227ac76b07420e741cf85a50e6e213210cc54504310ff61f08092843308641c08833131a0e040a5898707fa12d446a43fd870223541c0814b130e022c408421982ba21cc27a83fd029617ac10c883f106a1e544d2483f8f2a239a41ac58707360e7c058883508ad17ae27a83fd029623ec46288c70bd60e6c1cf858508aa20d641f883507fd13d61fe814b09ea234c25a87971341234e1fe814b09ea1e5c47143fd87fa21ce3cb894287fb0ff4419c14b001221ca1fec15d0f2a052c1cd839d133626d448086470552236c41984c107f9231e33a85eb8f2a2422154cee30fb23bc415488c287030e042f5892c90e721cc3df45eb829600242de837b118e24d42f5894e840b169c10248c7887e44e47014873828a051c1cd839d18c631441f083c3004521be0a188ec902317141cd839d1021206e004857a902333b475390e31d2910061e380ea870310044a18791129e052c493894906d60d0c17e8381103220dc46484b507ff0e6c1ce808b07fd1f56336870f09d51a7e17e8b770faa459a27ac4b30976235a200c14b124e12cc1cd839d1192022c3238b770802204440d421987360e7c34f414b899a08642a5894902962324496894f10de0e743c8894305fa12ec5d9893507a6394473c81d1039e10da0a5c14b0ede163443788ef129e050c21f8bb31c0624d20a5c219119225244a784f5125a21bc1b5858f06820e0c40988151dc21f6475a814b126913d643784f509761e444a14851877e447a0a5c3b71fce3d7c0818781233a052a37dc1d1039e10e22f5c36b07420e742d2873710a23ad210cc54b0432253a1bec3b70bd61c3c7c392cb0cda2f0c7c7421984321f344374219926a21bc1b58343043216242c282fd0702205477184dd10de0d0c477892d0df63cca10cc86f06d60d0c10c82fd07022054771877b0e1e3b9440f88ef0226246a10cc2fd06d60d0c10c82a906f9)) (q (ReplayFast.packedGroup 6 0x403a4b5c009257d1fa60a287e89047208c11049698cc632122f1c17f138a3bfa13ec5e304fa0e3485549679e5e3f7c29f496580321f024afc181012525760f780230892253a4acc60f044604b434e4957a2461b2a4aacfe500ee0f8429f460f8446183c10e49498e1616ac807894900120cea385c5730e160cea4a8c57722fa00224a7c023110a028a1fec76707fa4a824a6c11f056e24724a5c0c124de328a4a4c70b0a7214f41f08f3a86bb194c1ae4947896e23824a2c8e7032515862b08dd892870f4c89b4941821a3cca49ec4dd0a7201fc81648e9957a29cc4748ac09277182432c4939887e132c2514935809a3f521dfc3bf085d24ce024901a91cf05148d840bf91ce02fc011493183de088a496c02b0a2d249e111822100a20ada492c0771e71248e7eb8542923f0f84442491b907e3c2a488c2fd05ea244248ac121023e008a489c17f04c21f72488c2fb16111a6688f8ff907351a2634c8689004d239e473802281a31d243a380d0921f07ac129821c8c7f1d2431f40ef81de16da484c3d90c9e10ba480cafb0de2088a47dccef0f62314c74748f786d60dc457948ef897e12e459d48ed818e23ae3df83a10011239e15b90c891b307ac12988d891c7011446748df907e13aa46dc4e30e1923661af9154918f494c95048a7a196008a442c0bb1109104e03a8412912707ac12b821c906b05dc49783388f8b087411086030f8920ce2678380904b16b4235480f91e2130c7c2461388ae030c3ca846b81f20582155c3a71d460a9a137c17f1dfe08843c089c481f3030c07c879308ad03e622b815d13ca2b0c07c84c3158903e622b80c313ca209407c82ab04dd0e1e13b819284df0574561826f09d6233c0528387009a184c0c780c7041216dc42e88631dc21f3c07680d5106a1764449438782ba0e5c1c343a58d8e00aa1c3ca8705f638f471f854d084e325a155c0c308ae03e4412815d1586474c137c781119e09bc2328397150e0bec453426f919e0e5c3c08e37054e0aac30783a50cda203a07cc457072e0e641c381530186231c3c089631fea03e40cf81d703b2309486b90fa81f3231c4f280c308ae05740a9838706ea0e641cb878112c63fd41ab85030e3e1c942ce826f02861dbc07c833b08d607c40d1816903ae023c883883284df12bc860826e918f115c1cc838702a6057406189e51586236413783a1118d2366275866d240e05a44948ac50d522372449cc9b15910e1e0a9845702ba27944498ac30742231c2db88630f6e0e1a463c4c3097e2cf2449c45702ba27945618835957215fc41a483389b6153472a459f8216167c0b448258732115a407c463158a29d463a8ac884df09bc4128b5288af030c0b3879108ad20368cf8d1688af115c0af473586c63824063869b0b8a31e222bcaa502ce115c061843f099216a44f28b7710321edc0f98387076e152c7c78fbf0f02054c2854731887e1dbc704869b1f25115e56289e502ce2a9422b8ab90e622abc266854b05fa0e1440a883d0976395473e82530df629841d580b30cf2002a398c2fd070a20643e788370f6e1012339d1d30e523a2408985c31065135e1bb836302861dbc0f58bcd067609dc0c985d8880b12ec32391990116231c229840488af2b1455c89e5154a115c44984d688af2a940b380c313ca2b2453a86b31262224c25d8b771026206477087b70f161b5c1c3866d099a19cc05284568ce713ac46785c30a0604aa22bc7350e6212ec5bb8813102a2064770883d0f9e1edc62c80f1118e203433985590a9e203c22b882720d51c0e222802a856b10fc38182b49193133c60248858182008a41ac835159112ae27084aa910702cc33c8200907f1a5c34380269073243490546738c8a19cc36d480d8d5a19bc36b47fd96661ce458e47c986ee426a3c7cb550e722c8a34fcbc11fa919c617988aa8b9f4a44529435d84c2486a1a3c83f159109be2618b44832f123421a40f585ea36ea061cac713ca222c1378a61032e463440a87d91ad628ac1a385a9111603d413785cf14c2065c8c688151dc619c456291c90d8a030c336835c8187148c0a1843f0992163443d8fbf0186002433dc8731c2d0d7629180dd01be050c264858d1f4630743878a8720be0d74439803f1c2d19c61bd86cd0f35173e4f2888b04de29846ff8ab884df0d1c44580f504de173c83843b98772345a325c7711ee1173e06381430b1a16a426485cf172a0b042fec7711229173e7bf8755175a037c0b4426f91160d1c07a837b0bfa09bc0af44d79f8628aa137c9e515721b14268819706860e0c40c87cf06be095c2c287c90cda244c37e80a511a6195c557419786d62b2207ac88b068e192c46d85cf14ea135c1bd8a61032e03d40af4197887e220c052883911b103d60f289e51ed620543fc88130ffa3b8421f85a906d2135c1a18885014a1f2c46c81fb0d5219c433d816b04662b24557878f0f1623ac917808b0d3e0bf42a7855b0e62203461080f5032e24f4137488583ca3dac40a83690b1a1fbc744866d10b22a1a2e7c8db0c96222c1a38a750b9e2b14515889314c23dac40a87f903ca19dc44288591191236e325888b11b60dec700815e91b7222c2fec37b0f35173e2fe8f6a827f04fc2e748d7827e40fa462c13f23d11ebe09f87ae901f04fc407480d827e20323d3c13f0f4d1ea609f87a88c97) (ReplayFast.packedGroup 6 0x13749128bcd088a0ffc06f8e17032612640b4920511a21cb44a689188e5b3cec8ca854287ff1d5422c87450d9200ac1ff85168de316ac4a4870b0e1203ec341c74d07be14ea328c4dd0252403a31dc76f0ca114fe2d5853f0a76231c168863b0aea45da328c5951c0518fe29f88c70e5e1aa44814637907e088a2f8c3d31aee26744cd456d8dbe45fa2b5c5d51e2102fe0c0916c8097012c05f806f1aa2097c1a985ad225a05847dd8fe501c208742afc0a1007e489205fc04b1aa20e346aa825f06a616b405f855f0a4a151c32b90928a4b16ac318912d0012149419c455f89ba012c2af854712f5157e025889f0b5a05842cb8d511aaa02fc16385ab0abe1e4c89684dd00121dfc397856a867315b43a38749067115b682582e107be265a05fd12d017e23b40b040bfa25a13741c6825f06a616ac05f854712f60f4c29c876705a645ac1bc8798817f05842cb85ab225a137400484db0a5602fc3bf800913561e622afce0102c114ae2d589a50a5601e403b8979130a35ec49d452b934a263c80286371309149603b80d322fe247437681de844f05fc1d38efe817f44b4004816100ee252c070894d014226344c2917a809716b402582270a4a151c0478091017e12ac0b0452592d6089a234c4dd2282247c0494227809635441c68d5504be0d4c2d682270a4a0d7404780910cae44b40b089930b2e056c0b4810b124e07b44ae86df0d1a192c328802703660f6431f435d8f2613741c6825f06a611a40b08597179a024c0d2916f05ba0d74171832f078e034490886830a1a054c1114525844e012c6a883530b5a1494047809102c2264c4754525844e012c26e8d511aaa0d4c2d684db08d214ac89681610b2e2f3404981a500ea0b8c3a48525133d14ae26e8161179a0ff2234c579259e3b9c0b04227809635446aa85ad044e1e4c23485470a5605845e6809300e601d41ae85ab179a0f1c2cb84dd0a861cbc2af850d022615ae2b585a30ada4a3c3c6456d91762304771884313622bfc2db456b91de16dc42f8ee31369157e8f58ffb0c9a17c2295c5ad1aa23554025822708d2151c12f80710a563e643e0818104421b7c37884a688d31e4c1c6825f06a644b4234808f0cae24042af856b0ada0584396896706ba07640bf898702a6257a4c3c15b0736221490890ee8e5b023c8c18f391e763d8c0ad911f06760ef4104872d03b1240626e84690122023c1fe84cf201e0f4c0b09005230626847f48fd888d31e4c26e8469012601c40398075123e05841ae853f0abe0f1c283850502263fea234cbcd02c1089e0258d510b5a2bd423485ab0a8e136c89685950ede137412f857b0a8e137448084450302010c0248045044e0882234cd510b5a3554234804a92bf05a40f680a2925b165426e911f0a0a03dc3c08926923f01c403a8e7092033e640498075133511a626e846900860ff40388093201e0f4c81b89830fee462420f8c31223d11a61a9846917aa023c048816111d7165c2cf815a88d30e3412f898300ea0f7c1e9898712bd012e6a885ad0096097c4fa846911d5012e6a8838d1aaa097c1a985ad009624b43c989010a8e247a480c6310012020c651846912021bc437a832f0442077c0c081a7034a0ce44a691f8810715e44c981a5010524b626e825f06a624b42a387990b2a26bc4b78767201e193c20e8121023e15e43a3883f124e447a4d7c25f0a8e328c2bc914c925b136c6518799135e24b24d5c5950e8e1d2441f893b0f0e41f40f7802a925b3f4c2ca800909ba26ac70183df088e1114618892d019526be00789928af304844c9404b9aa2355412f85ad0096151c2bc891f8cae25ba396cf2f09ba06b403e85391e7a157c2ee8f390e5a14222bcc25f095b151c26e83d312de403c4c1864f083a40dc3fb8445259600ac3cc404b9aa2355412f85ad001226b43c98631135e0f1c48f84af0dea1b9c2d582c703be3cbc8c484ad0af205842db885f1dc6012c85a872f136b26c44d9ca7b21e629aa4d8d26115c62b548798a8e80970d4c025807d1e72056a48fcd5104be328c6aa89ad0c6226bc1e3879309ba16b44d881610b2e054c28685ab058e48447fd90ef123e412a4d8cd5104be328c6aa89ad135e3f4c31883c70b5a097c651863100120b1c0258eeb1c363cbc4c2404b80961e4c26e838d06a6141c286852b2422461c19d8209119526be12f800f0302232c94d81d6935b35446aa825f0b5a44b426d89a509ba1e642ca89ab8b56129c4c29123231526a619781ef05c21d1c01349a78d96009c3fb874720f5262e271898a855705fc15549a59e5e26324d1c415082e4ac24d0c4a70d760d74112499f92ae129a4cec5ab132a129c7eb85430e92255a4cdc5ab094e3f5c81b8542932f09e419c499587a63baa4c9c161110a054c4c8c11f123125ce0c08973205608824c7cf3d1275263649d862f03bd260e2d584a7094a41ec222898293171d1c3a9495f87c20f7c797895f0b5612a4223857910e2196414481d912e6082c13d802292bf0f844af498784be261c3e0895e930f1984365495f92be088249dc1df1276075a4c2c1df03ae18246ee4227844e14324c1c6330d9504a60948508930314fc27188b692ff139415b870a92f7227c3b3493592c624d410f497980f201bc0ef4973830207624b8c5d11ae925be0ef896d8b560f4c26e8e71035a))) (q (q (ReplayFast.packedGroup 6 0x19e405988e4895b12b433c80b307ff1aa41ff44558afe168c2da885f0fb21d444708a5508aa28823a8ca6517ca28ba058c751016202cc51a47519f3a273208ac11513aa02d44fb47478b2a214237fc2b7129d00562a38014842f00fc10b42b38e5e0aca233c57108cd0b6e81a82da8d7f050c91246bb8eea222a335c3730cd50b3e16792348c7f011441245d9881a438a2b1c1eb0bb1062e1bb818a811b0954046447986de11e2233c56308cd18de17a8750879f0d641e7463187d221f207dd0df01f618cc14b461786d20dac53e46018e1e1d6c142438b8b020d0c1c545f186d20dac581459f869a19f40f345798b56248a2afc1690a2d14fe3d590490cfa156458d452b8166234a292c0b513e512b633c86d6894b0cfc45541878b46061a239c4cf21bd0ffe42f910d10c50ec62d586bf0c7d0e8e5098a170d6627e21aec33721c10ce60c78051009a233a19bc04311c50b6e7f984d4835307646ed81de813f07ac0d440838c024822025c547205901166a883ff009613746a8804504c60d4c2d5809f0106151c38a84cf07a6403c48f90050dbe1b8436086bd0c2e45fc2178027132a03243a38f390a11020e131917302fe0c148a9809307c201cc8c381d88097012c0228d510f2627b416d80830a8e1374807872f15c6276216dcd0f1c022852041c0451aa20b6c2d680828663276c87989ea810705841cb837304c60d4c04191730a49020e5e68597001244b43df83970b560dcc1a9835d0c62020c19c815b0242167a16dcd51008a1e4c02589d913d616044b085b313da217c5718ee30e7227ec8798a0284fb18bc29c4223a23227720f7c17f191a454c0ec80730cba02ec2f141a5982a3b220c1c57f128d04b63598bc481831dcc23940bf93d2276447089ec808b16b402280bf109e058205fc96b008b354412f83530b5a01141b98303018202fc09681a700f23d5c8bf88ed057a192c41f8798825b04b403780e111da0af42af8160825b107493781d703be00fc0c1864f004e1e64222827d16a23f4c91240bf8182354412f8353001202fc03c80e111da0af405085ad244a058205fc0c11aa2097c1a9804506060dcc2d6812d00de3eec05f8fe50c1e1d2413e8798825b00240608d5104be011418183730b5a075c0ef81831e2a0b7c17183310762058405092248183354412f8353008a0c0c1b985ad018204b4048808f225a264c0d281a7036608741108337129a088c4d441a584be0d4c1818373011e264c048841d034a060c1e981ef0e920b7c2878277114d07be2d5841d04fa009c0f78958834b076411087c50c9e20fa05fc50f05c602fc7cc412d8182354412f8353008a0c0c1b985ad025a069c0d281b307461f0416d882287471f0411082238d2e1e62096c5ad09b603046a8804506060dcc0968183008e107414482230e920e8a20ec7472419088e6a885ad018216ac26d825f06a61b2c330866703de088c25283e10f8104b626d825f06a60c0c0ec812d0e923c5437c84ac825b143c1718579043903066a880450b5a030420e812c85b70874110832f13521e0441f82db11b510760d281a704be0d4c1b983d30a561e6407d8427083a14fc2bc892c8a57097c181854712dd04b62d684db008a03040d38d5106a604b437c8659095b180c7f987991c361e1a096c0090b5a011406081a5034e354412f835306060dcc465818303020af44a689a90e8a0cec013827712ba0582060cd5104be011418185ad03ae077c0c18181025a030213ec27d0e8e009c41f893084fb48342878636825b0c0c12f81df0c9e075c0c183530b560f4c07d84270f32269c0f78445025a088c04b863a81f70f4c2d5899521be3f5c6bb8956818335441b985ad1e2a0b7c28782e304ee15e409088a6808b011406088eb1aa2097c0228fbb00de3f9477f835311da03840508d5522fe21c415e85ab0b5a136c07d88c7200903ee07080a11aa20d4c47682bd22fe006c1ef84ad04fa1a72060c0fb018112b601f85ab22fe0af441f8783244d03ee4758044818301146aa8d5104be16b426d852a808b35546a8825f0b5a12b40608f2f0d7606cc0e0915b00e646ac2e8804501221bfc2d584a723121fdc85a84290aee1afa022c0731aa20d4c2d68093008601140b088cf1045030625680c11aaa35442d6808f0122097c1a9838d225a05842f884290856076401f817f12fe403c3b388ef01f60cec10488cf0f3117c61e988b907a6023c4ca89830be210b479c8f3b124e076249ac30f0cb103062d684db095a03048e5899a818335442d684ad1aaa0f841ef825f02c2024c0608972895b35446aa89ad04be16b42564927a17e056a48cca1b096e285a480cd5d01ce333a477c08f08523ce41fe48ed81a63f9410e48eb913e1c52463c63b16c91d161b9864a8c0316ac24c8944835306a430082bd0675063612a874503520632396d2611b211c2e12a81eb06a624d2378c0771e75012e6a8804b07ff16b412a8397011a44b41ba81eb06a605843aa83ff0e161e641bc84dd0a8e1c5480782d30de11c2e1e985ab06ea09540f58353099e1b1492e917d08b223444a8857101be0cec3008f3b0e5a1c243bf43ff8eaa09541cb808d0b560dd40f5835300120cec1ff87990d8a116446880df0c021c2c9128bcd092e064c902872c8c0309e40d5860087ff0d4c1ba81eb00120cec3aa85ab0b3a) (ReplayFast.packedGroup 6 0x16b405d82c7010a471c0b840bba2e226ca04fcaf5008a098c07c857f0b4616cc42e8ee117760ea41ba81eb013e2a74093821910b629fc3548e89179a4314208409f83d60dd4131885d1dc20d540a1874510b61aa446881ab02ee258c4c4821f0176027a1d4c57f0b4603e42d9885f1dc62174770841d0e6e45c453d89b3075200b2198c57f0b4616cc42f8ee324ae01141984553811a276a198c0f90afe168c2d9885d1dc22eec4ee857f0b4616cc42f8ee310ba3b841989171011a276229fc25f04dd14ce1848eb48a5b340442e4521953e04743a782f509331cf41cb8dba883b2eec8b88a6c85871cf454f42a5823a1cdc54f4171a2e22952076c73715c501361b58ac0808b16b40b3853f008a0b0c026837501da168c6878143157a297c4f1893709862afc2db876f0b3a21747708259196a2a54181819f039210742998e5502e214b429084990bad053652f834b029a040c39482a485870b0c29fc0ed15810b0e3c992610b46343c16185b28a1f28a46248a8489b31f8c2db42c390be3b8c07680450f26297c1618abe87c7411c35241c9860615ba0c4c5a306d6154a0c2ca650cfa2b42076c3e309b20f8c022857f0b5a217c431883d0f9e1edc28784b91aa2061453480ed15a5061628784b910c61edc3e7885f107a0f8c2bf85ad031203b4026804507c6143c687814306ea168c25c885d1dc215fc2d681870606067c12c856f083a072408f87990b3a06120c4c04d008a0f8c42f8d0f02860dd42d18ee310ba3b842bf875b0ede167488c81891535143e42f8ee30fb2217477080450afe01344b0927f13da16d492b814304460dd43b7859d03130964181819f0ade107408f81858a6605c40c9833703ae06240c2833882e3067c90986a702e21cb428745338b560c0c12c853f090e124c2bd85330bad14fe0cf86a70a7e143a076c0b30cf2116c07686d70876035435487f68e5b1d240cf86a70496479c1949081024214b429b860d085e06a229fc19f0b56092c8f384851f1105c627586c702e2009c187831687c70f8c2d6853f02cd16d64ef896113ae27b41b587408a7f217c77180450a7e12e43c992568a7f343c02688610fa6217c771885d1dc21e4c29f459f919e1d1c066453f808a15fc3b392570b4614fc88c84ac8a7f168c12e83750a560bfc138856f033e062c895811f02421cbc011890303e247b2295c5a30afe14ac3d58a8d05f60c0c0cf825d0ade046409d9167010a469c55a452b94ce207c52b40b5939602d44eb43e387c6258425c85b689b30f8c2db85a3096e2b4a256ca590f562a72250c03f013d0f8e2bf85b2811b0bfc04643a3993a207a0eecbe5016a409201bc03711a501360268a73009a077456089e3101e2af20eecd5103ba1e4c93041dd809a0774560439b898631045cc41dd83ba01341b88ecd11d20e8a0eecd51009a343c0ee8793157d077656081dd0b4616cc42f8ee305872334141c70f223243cc54a8283150907760228a5e81630c145e5404d809a12e44f681dd009a12e4058859f13d5077602684b9008a275a026c0b1009a0b0c1cd81dd01660f8c5828679160a15fc2d685b72226217c46e80d5107a1aa422d843b0fed0f8e2bf853e87370b0c0268045016235444f78ad915b6478433a8a350b6e217c77190f31f422b5c387830509ba165c089839b22850b0e058804d07c60b0c25090f115a91286161804514d10f8e16183e3143a310482443e3808a27da161c0450afe168c47085b510be3b8c3ad404d809a011405882c3188212b2161c0b1008a01342d18a550f5629ea026cd0f009a0114058857f0b6e217442f88631dc23b8c3e781dd0ece168c1b88ae310660b0c87880b311a62ad2161c72f14ce43cc52b84dd0b2e3a24089900f24e5077602280b112c2275c3d589ea809b16dc42f8ee3008a02c42bf876706e231ac354857f016201142db885f1dc61f143b38ae30e5e343c43187cf009a151c396852b030f061c52c404d9aa20dcc1aa81430b56011426e85970a8e030400486bf088e07d4335864b067609dc026877f088e050c2cb80c109ba42d425083e10906009c01183c507c613648ee83990df9013613b859709ba35441aa804502420b3c161802302d2056c911804d009e0f8c8ee81dc8f8b343c2db885f1dc6354402280b10afe208c57187390f8a27ac82489f09047287482489f68f8b050c2db885f1dc601142cb85470182002435f844703ea19ac1984783816649f23b3cad5209229a23adcad120922992256cb0720922b721ffcad5103e2a3a1d8c6750cf2299a058cd510f2602c41d88a0b0b6e3544256839907fd12b62d580450abe12b21ffc0b10762282c2d684db008a04540678d1e81630ec450585b710c61f3c05880450afe2acc05f8a650116471a058c3b1141616b426d80450afe354447083ff073202c21ffc57f11c201142af83ff017d157e3b786bf088e16540a180c107be0f84015855e8163033c0588d1e88ab3fcc6ee43b19aa21e4c1d884b7097227a21d8c57f07a61d6c05f8045076229e41ffc57f0b4616d42d583ff14a90ec62bf875b0b4616d443187cf10ba3b8402283d30ede0dc44708ae318d61cbc35480bf08aa29940a1859d016603b406a90df0a8e0ec23adc75b097224621ffc67901660ffc46e475b8b6e01141e985ab095b15fc43187b713da2b4c2568a688ea3)) (q (ReplayFast.packedGroup 6 0x4b43c985dd0b024aec42e8ee1083a11c2096c12d0b5a0a6c3cc456f85fe09c41a881431d12044c7db80bd1b4a00fc0d7866b0bbe07d42ed905a853705c40b0412d8b5a15bc3cc8511024e431401285ad053604b22b7ca9b005a2b4a096c471005a04b42c18a2288e3175c54f429b9d120c540898e8923a61ca41cc83970d0a11c423b829b0a1615344d1856e8bc736640b045dd953a175e08e82f50ba70e6479f45b581da2b5201bc44b006d0116022882482e705cc3f740459a1e15fc02245b1873238f21eec5810b0628c21cdca6b1aa20e6c2d6802502c21e4c53d83dd1c0229521eec58106a229f42d191190b6629b442f827105fe3b8c08987268737009468783dd1b320e6a2bfc14309710e6e53d89d914f20e6c52a43dd8b5a058482f81430ede0d442d6872923a623fc28a8e8902261a141c684711bae11dc05e85f71df2142c013854d07ba15be327808f0865159e2ee91de8a7f10fc1ce452d83b2248491d450d8ae2164c426850c8a571cdc3fe45218e7a2812287c4cb044a24e2284c5771e5112e63df8009002b131c00a8714844b1b0421f85fd044a05cc1e08f64896f380401244ad8e6e28e224ec0431ff9126638b87611132226c4248ee32389110e1a4876915e110f642c88148823174c6ab4405a55633b21ffc053078d01fe03f812487a318cc01343a98d2e1c94275428b804e0a2c92243a78f4e224438e43a58fe21c721c3c8f30f190de61a590ec867311040154331890211f41e1844300450be61b1859d20ca0ce2178c7371a9245c211dc32f04ea08ea173c2691ef107a621e86ad0cde07a432f426f897609ba15fc5e909510aae2c5850880bf0d3c02f428382fe3bfc2f18bdb074d09be63a854f1b95098e2668549226508262af806683131dbc3818f7c829b0d8434b86050f0d02fe24a82e6816f2f340b48ec50045023624e91d70249009601b8025158100b62d1836f0e8606242a88a38804b009405b85ad0f41009601b8045004a2ae401b85a3005a15440c48a94805b4aec2968a94804b00b405b808d029a00dc55e8037017e00944f140bf806e21843da885d1dc223c453989e3098601140b88a850e6e0bec42d87630d5219041818259125202fc0cf81a8829b09bc046c02d016e00dc1048abd011a160c514408d94524aec42e885f1dc21f64478850f14e602340a64209806e011455c402da4c200b205bc0371582343c10480b7008a00dc07c87931546098c0b88999023a2a52131c2f91509082601b80b70b022afa0c4cbbb023a098a05bc045006e02dc5a592bb10d21eec0c48b77166106263c98208816f082414180b704120aac1418037008a062419f869115d10aae1418037008a02dc58c833d03110a0e01b87931545082601b8ac1005b00b401b8045041109be02280f8841302dc5ce8b48805b00b401b8ac0805b343c01b804501f24aec42f8ee315462afc39b82830059077633e834d03b907fe17882be83170c048b74187823a1cf442940bf860638fc05f8e3c82e309c41808e36827304744ee40f584d621b205dc617245902de39b8bb6813f02cc33c86db03fe2d6407840379aa2027c0b88037008a343c07c8af5060a02dc3a78127153e047439e80f4816f0c1481d4037808a343c07c89ed017605c42bf84b90b4216c443087b50fa6217c41e87f9151e061c5698a69153e02cc33c86370272002c0ff8037016d061e1b9857f097216842d8885f0ff22b4c53480b3068a19e444188dd20b2444c0f186a914fa035412c824c82e3343c02280f9017627b43c9857f0b4212e42d8885f1dc61d9a05dc0451a1e03e40c380bb15ea0d5412f8305055614fa05dc0451a1e03e44f6817101761d3c0938a8f153e0bec08e849881771dbc07c81870afe16842d988630f6e20dc3e7835504be0c0c5478ad305f602ec53e818d11b20e1c1e840bb89721ac42028e3f1c7a2adc207841b121a10a471d8e391c82331c05d8c5482e315fc0b841878afe061c0c581270a41062e1aa82ff22a1061e3c981718b4216cc42f8ee307fd02fe207841b0852243471d8e39198e062c720409f9a1e0cc405f809f0412011407c856710ba3b845dd885f0ff212e42bf8171030e09bc54d4171808a03e42b3885d1dc2217c3fc917102e2168c1d4417182e229e4137c7511d6908261988045017e027c07c856710ba3b8443087b50972050c104841d06ea07ac42d83790d52236479b88d10326068c13d883f074a13aa104c76f01f20d540a18373041207ac12a818d06f21d1413b885b0d52234403c81ab110a246a104d17117761dbc1aa814314f21cdc42d825f06061abc355820914d609bc155c1530555082617d87610ec61c6438986410c8e235c71f8e3d1c9229c47158429247a41f40f0820916410cc63c9809e817f01142bf80f9013e0cc42d185b30f2621747708bbb13d2277425b80bf0753216c35482590392067c494829f049634fc7f188ce8663011407c85a30afe16cc42e8ee117761e4c3b781430afe27a44ee84b706e602fc0f5818d06f209dc5e68192858f114465442638e863dd204fc5ad013e1e620c5c79d0177410c5d1409f8afe011407c85a30b6621747708bbb066212e404f84ad10c21f4c42f8ee30176097429582ff04e244ac0cf818b0e5e1e24354824b1fc63a2205dc57f0b4616cc42e8ee10972218c3e7885f1dc6) (q (ReplayFast.packedGroup 6 0x79c33688210cda1dd42d180250a7e275c29989e0841f083c6a88183025a00940a18037097203e448289eb13d2277417c81f305f61cdc2b4821913c212f445088d48433009421f84c7027d083e6a88183004a00dc31f84f5026e241450141ab805a080a0c1c183035600940a1820f10221aea107c219030506ae0c18025028635444f681ab069216042d092bb10be3b8c3be866d041e24dc569420f806e00944108a68835712e435d4183830635443c98ad4830727b46a8818309862b4a0c1c183004a050c101803704b214443a78511153e049c08e823e8307083c56985b710c21ed43e98863106e144401b82fb0806035c55b4173887e07cc2b4813f84b20c0c0cf81d703b210b423d413786ee0d7c0a181eb0c963dfc0638255043a183c01f80510fd20942078c5110b4600dc12c81c90606067c0eb81d900e203c4216809281e309640e48303033e075c72a829f1f3210ac0ec40ef86be050c07740ab83d60ddc3258175015503be3aa86c50157095c0f583770c9619440d584a102ee087a054c5ab2152037c49c84cb0b3610fc4a888e707be15ec18a84e302e5021e17d82f0806f00dc53e808714f601141cd40379a1e050c0128037040501162c085a30b5d00de01b80ab06e216042564037828600941018037015202ac01284b7008a35443c98a8d14ce07941b8876b0b6a15548b882fb117623041788843050a1f44336853f156902ae0a18045151e00940438ad50432080a054c143004a080c02289db0cbe021e1118037830603bc01b834b15a2021c51780451516228c31f8ac514ca00542d98550810f16042c9844b15a629e41b885a3127e050c25c8045158a2a2c95d83490716217c4318861178a28e40f38aa71dc61f3c3e986b70d6a1cfc33683550ef614fc38d813f15661e9c25f808b10fe03c433f80a5015602a40ad808702061ebc08d8136869703bc569818314f200dc21f83710b461364517858309fe29940f291150b6602bc1a584af0d862aca27fcad3095a18fa26cc76f01de2b4c53c8037087e11fc335804514ca2a2c0f283710ed645c417d84ad11760bc42aa8600806f00dc077c4d90b4603bc31f81830cde203c27f8a548cdf03bc10744d981de18fc0128183159229a42bf84c31466160c26c40ef804a060c077880f0736130c2db88690f7602ec53788610f6a2414536873705f623543378a7081df03bc0c3c12d151d03be53e80250306130c2db88690f7602ec55584c30b6e21843da87d310c620dc42e8807030e0bec54f8403060603bc55b4183830607f609689da830725844f489d913da316445d87d90306278c0fe89e5224215fc4e541fd8cbe25844f489d913da3164460884311761fe40c189e306e21dac45192bb139616dc2aa84af097a10fc23f89e113ae3efc17d834503ca1e9433681fd05e1083e10780248cdf0c0c077c4c70b61035e12c8303033e38f441c8e3e810f021c06b80ee8807022c8b3864708062352335c6bf01f1197e10c89ea8bef28dc57044738d8a11ca2e7c5f70b9d197603881248ca3095c78b45fd8e6e1cf458f4037806e2af22fbc7370e7a291a1c5c2f706d20e2a2f1c503119d0db647b8afd06da2c7a2eec3431db1089626582248663164c198404584fe01122edc35f1dcd175e2cb86988b97151c32844ff93b213fc51045b3945e27a456984bf0b4644522a8cab5156e24ac559453393d222044f54519a4b6398a16dcd9b05b63f5a286c66d0a7d12067c784810f024b2a238c115142d11b61b4836b147d0b0e39b82c288c708943e542518582064c128428b8f06499c52f423b8d8a45f2096c5ad02ce04b413f8565008904b60968024844716b461a412d825a3542107c57f01f104b6687905f028604b411d827f008a09741ba8351041e09c417f8ff71d12044c7db80bd1b4a46bc3878723177e0a2c48a81cd08c6132c70c866d08e1083e1078d0f153e15fc07c81270bad083e09685810b4616cc42f8ee310ba3b84687823b0446044c74485ad196a29641a6922903ce1c3c336857f0e9e03e42868737041e2a4c2a684bf0a1611b475f4203897203e2096c23b0f26172c4f5905f028609fc0228a6704ba0dd41a88ad50b4604b413882ff1fee176c56387371d12044c7db80a51b4a46bc391819f177e05e40ba828b049204647f6809303c614fc33685dd0aa214644258f250ff222f429982028bbb168c2d984ad10be0c2468845db84761e4c13f80450b9627ac09682ff04e2417c74480bd122a2efa096cad5025a2a7465a88c10226210c8dd87d11569172e56a8a671462168c88b89ea825b04b4563423b847600921a5c34b204a42ba13ac4e1128108ee2d6816104fe01140b3837506a20e5c1cc87991d1202f482f811323a61ca447f85151c6e1a1423b850b0cba09d411d854d07ba25e22b7c5ab087e2512284c3f11d5911c62c087b31f410ca64808e54848f092c123862b065110760d982a287bb193c32a80268537043401141f183e24322076cc5d196d01160228d5101da0e6a0fac5cb094d04b654e802d15a903b601285ad0bc60a6c17f8271004a04b43c983510a2216b40fa83dd257616d442f8bc701da28ca0fac2ff04e20dcc2c9835102863a24089856f1f6e142405e8da5007e19ac6b88dd703ea083c2ed854d20b600a42ef81b500fa1bf4092846d01fa141a14dc511024e) (ReplayFast.packedGroup 6 0x27c6cb873514ba0dac8c688131dc2365c00485a9087e07cc53891570cd5027e55a809f152609a46cb409fa34a204c770837b177615fc22b408381060dac1e740838106027c1458a26813f2a4c39c82f306d6278455684bb16ee204c40a88171dc220f43da90a30f1a1e2c53885590a9e1aa4252845b014a02cc467920714ba094c49481688107365c2c7800906f608241bb819f0516289c0a1836313c22ab417e83851766205440c84570ff21f3c3db818b0106297419f809e810723640418562813f12ec441809f03c641e20c5c37713c20bf41c288170f6a205441e88131dc20dec5d984570976067c1b5818b15060cf41c1872f0aba1e2c2ac854f0d521294904845b016629721c1c2051b2d0a2e1b5828b13c108264f0836b1b2e2ddc4098ee106f62ecc22b8383144e29c435982090f15009613f80250b220d6c0a1800906f6115c2d381130a8a13741cf42098e5e08221c1c36b05170d040a4828b07050aa61548eb508ad0a2e40a87d9144e43a455640b5851602d44f143cf956a150455642f78b4a15a2134c009068627845bb88150fb21fe4771826914ba35ac33b8a2705ee29c41bb83cf115a2a0a1e7c14304e20d6c7b38e8885ef3b8c33b922b0aaa1fe41a1836903ca416422180a51d122a0a134cb77102a3b8c5088aad100a1f641348a7105ee36642e68a2685ef0da454185fd183a19fc513426984a607ac1bb800904d22a0c1e784c51de909a61a182f723ca289c0a18f7f06be031c081833b043a09a491944418c2203247be8441078d0aee1cb8e40825b1ce41b7876b05de09ac7708807025a202c3c582bb09420e640f190f48b630e5c2d842e78c6e0b9c436467f89924902337c16706961e4c12b465f81660eca2bcc3991c7d08f6197823c8a1349a4284857919d117962ea85e48c97373c6f5463f8ace416a300ce690da239aa2fed125150504de2c6843f026d11c612d8e18866b07dc19a84708bef18bc880402b805616ca200c5b3080116de31190ac8b6b1e0c2fb80af149116ce07580531dc90a8618282a08b5f162c70145ad86be2d32296c52d1c85168e14690ea894b19b4367875f09d510f61b481e5087a12922d0c30112e915e61f78cf28a130fec284414d8b1e0532258c57911f61ec42584281954a0a04555444f9cee3a042278d2e8b07152c78345818c22179a2bcc8fb0af20fdc1f48cea8af3338c1f88e928ad30bf439b855d86d6207224cc2fb0931091e0e082468aa3013c873452b8a5617f4599453386f62ecc22b44998b4a1cdc24c452189921634406887a89ff4a0c82885ec89b308b42bd43b18b1a345a076c0ed1b710cd608a80af14a10af61d88a5f0cee2afa0c2c1851579015e0a2839900ae064a04bc11d1535015e053866d0286003c02b8235209a025a11ac057057a0cd419180a70cda08d2261c333007e0a8218fc717010d0a4e18f9178804b009414944bf804a46f225ec025248512de0128aea895b00948c944a1804a29da23dc02515f1102e0128b0c880b00945584403804a28b21d9c02515750e6e0128a9887170094544434b804a2b2a195c02513cd0a660128a6284af00945664251804a2b3a0c0c54b0a1502ae055920904a60a14128835f053102ae1298563013206040a1835f0656095c49780aa8657060415bc55d0f3506060c0829986a6057a142c6c5241106062b1809904a607ac0c092a304af19b434680a70155060612992090ac6067c0f580990032480c7ea91f7076606046ce860303b509460f592191e1508fe3018d9c845b1dc43b98026844701d41f24219a16a1b9c2bc420f922e3c1a101c49709e507f61db89531f7d00e601c8a58834b06943878867182a3b2a0f3c6791545072620281c91d6e0fdc74e41c987f64ab20d5c5970b95061e6638e3d01d234720c1c0e71ab105ce1af82b7110a087209fce610eba38fa09bc5a90af504260128108825b0bbc11640f194d243c456040458e6e148201bc14b1132226c770880520721e32016cee10391009668785ad02ce00dc01280f102e601140968a8f005a29fc28880f1006e04fc01240f18b5a365c0788045025a009401b8183030e168c5458a81126e295c31f802d026e29fa078c045025a060c0c38a8d004a050c10180250f5a04b401b84f505f201140168d51151629fc26185b710ba3b840784187808a061a0c1c04503f902a621f908a808b241c02280a881af1bd40d440a9806e035c01280a91aa2035c3c9818301f2241454e8d51006e035c012812d027f1b14265843f04ba102c1aa83750b360c0c0cf91051252092406e832f02d22efc0ad829f10e648e409f832a82e703e4054c1430d8a02a206bc0d7008b01140c140d7830600940a180d702e606ac54d4173804a050c25c8037004a354406b80f9026e2b440c18737006e00946a881e7025a0be410784af097e05cc559420f85f600dc2db88610f6a0964181819f05321d8a06bc0d703ce00940a184b9006e354401284c3030603e43a785b710c21ed43e98863106e217477082fb0e6e3ad40a584030ec62d74387864104b2131c7d440d7804a050c25c8037004a35440f384c30b6e21843da87d310c620dc07c8137041e086417d840301ae154210cc0370306354426185b710ba3b8401280f9025a04dc17c87ad01e1083e17d840301ae29720f3cd510306009401b820f0692))))) (q (q (q (ReplayFast.packedGroup 6 0x4b3a159c0e3197210b42a688f917be1782071c2b30112109c071808b0655038e07182b38b8603546f283250c9e0acc2108de3006a01841a5832b01ce12ec6a582d1079a20b479583ae85a323e45ef86250c4218a46f98def1b9a09141c987a10d960b44334824e856703546f286570649038e2e0808881ab170c80b80e308ea0acc6a584150dc2035220ac46f08ea37cc31784150df207546f887591bc111be0718089202e365420a846e8567038c04490171b2a10542378415202e36540ea8de102621c846b940d59bde37cc6ca80d5091607540e082b305c63734125823108f5122e0448cb901ce0caa23ac4150a521532237ccb906da04bc6f1845b89f635ca071c6f5091a352c80b8d95082a136c195843f01c6075403a8de10887429444740e391f22f7c65c80e31a1611bc2799044880f190c39d876287ff36e473d85131d150fee3cb832a87f319e41fbc455057a1b6a1fac34f069a287a1f9c39f07e638c40dc8e5487e73a9c1cf8e550d9a0fd40368eb70c3a0fcc81b82ad20820f321fac06d1d6e18740ccc22903321fcc41783cc87e7073c7b443f18c0e37721e8c70107a1032631980c887df0af44f443ed8b0a17721f5c58b16e10f9e1f38648875b0f9c1d643af87ce0eba1e6c3e707990f2e1f383ca803f0fe400f43e9896a007a1c4c4c1003d0db61fb801e86a30fd400f433587e6007a192c3f1003d0c861f7801e86230fb400f42d787d6007a16ac3e9003d0b261fd801e857b191c00f4115822a0cd2082c62902090a861a882a081e708b407942b58b2a116a032c0650b6d08fe36e823e849b4abc1b642178ce60bca107c325098506be02983c709e2122a0cec22d0c4d041603681050339061630383fe82af48ec0ed412d896e390a05fc36f0e723b848a2812c8107020c2a7855b0ef604b445440a383d60d4c1ba833a8117022c00f4081857a061201fc0bf1e5e11d4221803f00aa13b41078407035e18f404081b50c2a0cac2d480a3096212a42b88663004e09e4223802302ae06b416b83890416063a0abc2790c2a01543a98fc90a06063c86a82d50415028e05f8157231618540ab80a308860cac2d480550b1600fc276820f081211d40d881b5092a0ad416481a482af028c02a803f09da083c330853e8147110c19585a90c2a01542c5803f09da083c20480bf1e5e11d40d8863d010206d412686690cce448c7be84e10046028c0d2803f042e41f40ab80ce849b009c26f909c817f11d4221803f00aa13b410784070c2a093405f832a849b00fc30a805509da083c203844308ea12cc1888409036a0cac2d4824d04362192126c47520ba110c19585a90c2a01542c5803f09da06bc23a84b3036218f4040802309c215ec3318027049a0c749498857031e057c08585da849b3cdc1268bf70642215a188c4ed010211dc0f8832b004616a418884e709aa2eb2259c443065600fc30a8055036a13b40d7820f088611d42598407017f162c2d480be8967101c258c6fd13d23f84259860088eb00fc02a84ed096211d401f805509da083c20481b10c2a18f407980ed007e015427684b1098a13b40408023185a028426e90688963110c2c5832a81db03b425844b39fc21b4c36a8e6c830738f40c18cc68887110c01f805509da083c20481b1035e38fa221c03f00aa13b410784070812185431e80f3035e0ca4221803f00aa13b41078407081206c430a863d01e606bc65190d91b0111d62788e16888700fc02a84ed041e10240d886150c7a03cc04084750132008c7ea815902d213fa076c44301d911d604080550132008c01f84ed041e10240d886150c7a03cc23a84b309ff110c07684c581fa385a259c099076e421219ac33515d90ea66af83a9195a340a258c90b01d9116e38f8e2088734a7466741c9839210e400f44558966007a226c4e10dca3f5a16dc2db0582366a221c131026632c221bc451216110ce6ee86190cb1101680d8581078d0f3e02289e48753039c0728ca4873f10dc284801e870f113c694844d1a550e0e21984b1003d0c368b4801e85e7042419542a986b6452c0b9428b8d722842068c51d0aae146a05bc3a9179a165c0a180f90cd613742af80c10b56111c48a854301a202da134c1691719093e1c683910675053e14c838b05f6043a02fc5930b120d3c3ec8ee300be053c8a385711edd020e1b78386806f0bec39b85a5006d007e00f8082844f1344253401f880a007c3cb8ab2803f09a455a801f144e093c44b80a51de2040c8f28a8313c2353452e830504be089a134c7950809093e202879504d21f7c45a87d71dc2101455a801f144e451c336834f11861e5c5418ab3049e21542e28a5d087e21ec2b285a90f2e2acc55b8a711b4e1f2c8b886b321461154557878b1526151417f886684d31f7c45a8405003e289c3ca8f051569093e5598aad1b262ad2104d203241d062e2cd824f1fea0c3200fc01f154205742024083803e2a82012c4dd2589007e55b801f004a27846ff8aad087e020c51380090f9a19aa00fc01f14b9020e00f802513c20dac2c487b914b900960c58ab4803f062c55a80831506007c51387cd0049007e1b58d9706f6007c40988151dc20aa20f1c3011001020e0c58ab506d64284513922d102a3b8c0418ab31c02487c556418b8106365c3c88ab2813f132429090c109fe2eb2041d0710106) (ReplayFast.packedGroup 6 0x39840d68351091a3952002cd1d000a35f20bdc7c102f505960e4819709b5053600c8ddc80db301410440639a3a38f40728d5880830264314806d0332038201ac38907d22af200cc33f00320b2c30185c50b863ae200cc6530032170c30286030621006619f85c5067e09fc01a82cb0c12181c30186050ca619542f78089076205343cd8e951d7a01046fd87e7104e03ac285816502ba04ac00c8005195640a4031414d8c06181c19f83b10c120b2c044830f029a033c74a82311a6d0cfe30186050ca60c4213fc6030c0a194c13f83118f321e841ab91d084ff00d416585c51cf908c622981bf83f2297a0b2c0410769041674a8ced06223a9a01ac1d103aa0b2c303865502ca393460c8e55199a306c19f90171b5a04bc6bf8035093608c201ac16503a20b2c30381d50caa395460c8e4d067e182400086051cba333480b8dad025e35fc2f78603037e38b427b8c1b020a356c72c827f006a396a118c495001905961cb865302ca17040e881d50c0e194c32a82310b8a05963d1830f02c90cfe66683111ca10bbe38b83a28597195432982cb05de0cd655e83e913d10bbe3018607095e194c16583b106950bb61b685c319e90b462e18e628597195416584550712278a165c65507120cac25786070c060ec2163c49f070501e603c81d685670b246c6812f1b8d0abe63882c91901007e00f82af06da0d4466c401f9ce6335400f8e7e855f33441648e74853b0df4598429185fa09ac923428f99ea0c9475742879d3e007c76341e794b6079c553428386da3a7a13fc089200e010466f406180c21e3a137c44f086e0e1a135c341067e287a123ceb91d564a346e142379a763b1c2288eb6846733b41638cf48463393c72a836d199d08265e7882b0bbd07ee15e87628323022c09d418b8e2e0bc20bcc4cb01b212e20a8cc3502ce053e0a7839906960bcc195810f0715053e0b384a109d60d8c0a186c70ede0e641ba80a30e0a24bc1608bed004d02fe1cd82f307160944041866f072e095c3b7890508d60dbc13582f5028602fc401814f0e1e08c428b810302a60824147829902f20a4c051414f85e60e2c1cd80830cde095c17a824721d5020e39c87170692020a087c3970532043c12b8677029e1c5c737414f8532043c12b8677068a1c3c3bc88b10ff6053c0529059046d053e14c810f04ae19dc137827f1a4602bc20183550316053a087c26f05320d5c2cc815104fe10fc790850317ee21d4087828700010546128826f06ae166414c834504fe029411b81e5095a1acc21f815118b222ec45f87f90ffe1edc0fd823302f2064418b81d70c821b642578389084a4a2a0a8c43f04a21dac2a785a50c2618ec0a18c0d02a2100a137c2990766197c33c8d23046e09bc1284237873208dc17d8e42846f12841cc8299068a09fc33b867904ae0ecc1ab85990e1e091c8f78236848f09441cd816106de02fc1778739113223cc252878a846f0dd40cf8265062e075c3028043048e01bc29f809284630ab4093873902321c3c36682f307161e8438888090a2e22f44928f3921461e2c03e8399237e1282104c2f307160bb41358143068a02fc401888905221c3c275866d09721c541fb83b284072f0c14141f18b8a0e7a0ecc4d30a960edc255842f039201d4048831500463e3c05081f081b34a7c06c41bd8f0215820d6ce611c9e0b5c729416b82a603b2082c2030bd1038e23b86ed039103566b18d610642359a035cee51eba0aaa031c5a900c6414486e40638b52403486d8fbc80c31cf439b8b2a80b70fc45d6403582d6188c032865b0fda1fd446285268063196c03286230462221a000c0011bd1001e2d3829c8003038c00084291972103c6f2841b1bc603546f5800701c600042148cb901aa37ac20d8ba31bc5001e30e8006800b054c10440018b8600c46f180e30002379420b8cb9006a03546f585f500b6001443b405b80b600046f280d51bd600c46f185f50112038c24f8dcf1bde186c1f3405b8062378c07180011bca105c65c803501aa37ac2fa80891a9608dc02d40059e560e3a000c0311bc6022406a83c90706018400280d51bd61874071832b00c6041443b8f2b079a368c68588f917be0004035806d0c623e546ca8dcd1bda112c91b901f06be083448e8126820b03546f5861d0bea038c1f3864b079a01ac0368d951b9a06f41228de1035a3422031c61d0bea20b44178f2b10f20f9c25d83ac80c3151c071403181c6108c65c80311bc204d422d403181c6108c65c84091bca022406a8deb09f613e46b98df1006204bc2f98d95197201846f5861d03b6018c63382cb1a960e4c6f740e381aa37ac47c8bdf01c632e419a801f059237946f1808909d212242418f7281c704140718de10a8a430a082ce1301aa37ac04483510642378c6f284f91af237c43ab8df281c703546f580e301120d4481140e381aa37ac0828de305ae038c6f241058dde365417480d5088601cc0ec40e385d2035403a84431b2a3d3431e81d881ab03546f280e3197210b408282af01120b546f180490a8a42f400242af8b8204160718cb903aa038c65c842d01aa37941598de305aa02246f081051ae604c46ca80710f823e640b080110b2e09a2082c0e3197210b42a685ab0a2203546f288f917be0704168800d1b9a36542438485055e352c6f7823102090b460718cb9085a)) (q (ReplayFast.packedGroup 6 0x1f406e823d1d0a336c48a809107d1020e01b816700f2018c14c834d09960ecc1cc90f10942058406b80be80fb09948ee831680f3095c000c16700020582031c16700a205840028001006e0d4c08483991c0203bc2508303071609441d982570e2e0bec1788585243e03e445787d30f6a01e403e84cf0cae018c4bc856c80fb49bc17d825d217a1904006848d041101e60848167071600dc02882fb02c2000412b8717060600141b98761027604f4397811902060b8410c8991065e0f844428597219609a2031c5ab21be0f4c32b89792009014601b86cd0cde059c084838b0736020c128403782c202ac0b340058732018c03c8127072e001404280ed02a6014401b4079800a02141818079010e01460028085015a0554028843880f30c0c0028085006e01e402881551b0101e61818005010a021a028c00500c60d5403c87c702b500de2e9800502ba018c09984bd060615e2002c15d00c60004061800500a204bc084825705320e2c1a68717006e0942028c063016e0254002815d010a0c0c1cc82f3018e037c69f807d00a1037e1aa8ee6818f02540ae82f306060014031808b010a00041aa814302b2054c06382f306060a7c045808501be039c07481350306133c26386a3025903a61818d7f175e109c46581df031e067c208891c81bf356409a8d44818f0a7c44a8fe3033e10fc263923903ad02de1cc808b0ba604d46b680b709fa109c6d9875d1b6102560ae80630212049c25e80950ba500161cb800502ba022c26780ab80021e6204ac2fb05ea102a006c1e10306061c4bc821b1c323f92002c25f02ba0bcc042800d026604bc0c380a5018e0012006c25f00c6003409380b7026a174a006c25f0002018c0428095026a02dc06f800d1efe02ac44a40df8216054c6168ca2816f36b46b680e902a6341a04ac25f0002018c0428183030e031c05588951b55018e03185470115018e0ae81090732022c03180850606025405b8051033e25b2028c1d703be014487b40b786060e64056c0851b0102560318095011605741cc8109000206ac1b983550286054c26e8715201e45ac16987490c1e08b419d4095810a0e641cb8079010f054c6c04079810a457a031c0850732018c03c815322bd01e60ae808b021200040d5406382ba022c084800100f2018c8d184e50bae403a031c39900c501e604589250e2901a60748d2080c70214928400d9a8a039c6bf40018ede050c3ca806307320034114837502a21e040008697014607ac06f80dd00d2221413d88df0582068c12440698b3a09a2000c79505e60bbc1cc879505e60be40008397001a08a40a887810cda018c3c9834b0b3a0d5472385ff00d201bc0bd80791c5614b4212842b083238e42d8822f1c7501e612281c1235210a409f40698f2a003411481510f020e641cb8e4705e60be4000879303ae232c0d1838b126a0a346be8153030e109c71f400d8f2a1e4c1a582f3001a1e0408787950f260d2c031847f05e60ecc25d8399001a1e040a782ef0b62124c72286b304a100362ce83550f0e021c034879505e61e4c17783970d0e018c23f83990b3a0d54006815b1fca119403c400d8b3a1dbc0a18153030e12442438bd50af6140400684df07ba0592034c79505e60bbc031847f003649bc1cc876f00de03847f28173012a028446781cd03661afc3358103185a0e5c00282bb1c5636ac0b680690c3e12fc08d819b07661fb405687a8810f018c93783990f2a0bcc1cb8087217a01bc7f283a105de347432f8298810f0e5c031801b24de0e643ca879305e616743b78143010e3f8c3b682ef119e061c2488487091a1afc335857b001a30b426f874b07fd021e1cc814309720aba031c3990f2a1e4c031814f05e60e2c1a58229031a13ac3878251010e11fc1d984bb0d660bec722846b04a216743b781431fe618ec06080b7090a0f441cd87391cbd06363ca879300c60d2c179810f87160e64087406380c61e5423f866d0f260d2c179876f05de09441d984bb031a31d444685a5016e0e6a0c6c79505e616743b78143094216c422c80a3031a121424787da859723640d0802280c71e5417982f90cda1e4c1cc8001059615fc177830f072e43ac1468005014a018c5908bd5085210ac09f430f8f2a0bcc1c542ef85f60e2a165c79505e60be41cc80010cda0abc1c582fb072e1e5417987930b460e5c00280a500c62c845ea84291c7d0abe3ca82f30c260e2c17c866d0002094417d890507360c0c8758e3f051a15346be815307410a5622a833484ff051c12ac1450045087674383211cf5082e00c8f1484070abc5bf4107820e0fec4f44107869e278c33a8d93116616e4105821d020e278c1a786751b2622c43fd837913ae080c89289da843b278c1a78d9311523b844ee836f22b1082e4f1834f1b2622a4770827f041627945dd89dc84171acc35489e3069e364c45985b90cea161c0a4832b12ee211c93f89d9020602941a9845912c607ac12a83751892015c10e89db1dca0a54105427f8d66278c1a78d93116616e433a8107820e276212ec2fb05dd041e0a4897724fe041c2a942318442275a101c25f060a080a07ac36701e9035e12e86c5099e067c181892901ad08264658cd319b20b5c7838cd08083233c3998911060e38ec0208e2a835b3f6445b4199a01e0a5c272819312aa233c3cd41979c9e) (ReplayFast.packedGroup 6 0x5ac75f87571d6d05e6317906e82cf031c04381651266014206ac0c7010e0354095818300a208dc02483c70c22059c0c38321030103560bc80d50316074c06380871ca9062e06a8179018e021c0b28049078e18440b3ce55018e021c0e78fea81ab05e44f180c7010e059c0b28049030e039485e80d4830f34d41908d3a82cf00d40bc80c7010e304437b816682f3031c0438105073e3c1c0c380350dee05e20c3c9e3018e021c0458cec83073044783814d018e021c11981831d4e34dc0448ebb1d7207e42fd8621030e088437b81bb041638c475f81d100660ac473e41878116275a0c1c28f064a114469a418188a23aba0bcc5190442297a0bbc0d71e2905d6022814d12710416082817519c20b546744175820a0c941b68e90828f260495040a98202051c12a80a8828f00ec0a38f08804b04040124173820200b4105827c82db13740ac416b9d7a3b241a88ea081e702dc099863901e5009603c80248137033c04d87dc82cf394c72a82d51c9d05960b28e951d220c8474e416582ca3a9c16b8eb682cb0b541a88eac80030bb4000416183b2000202dc05b000105761f5800082b317240004007800e0002035c06b0001027e04f800082ab0aac000402b805600020a8c5b30001053e200800082973ef4000413f8b5e000209bc137000104f6290800082770604000413584c60002099c205000104b62918000823717b4000410f91ea0002033c067000103ae075800082173b94000410990f60002080c5a7000103a62a5800081bf152400040dd8f22000206bc7970001030e3ca8000817f134c000408389a2000203ec4c9000101e62de8000808b16ec00040418b22000201fc58f000100ee2c68000805f0b44000401f800213242c6869507710036000802f06be07ac0a1819f003e01048ca87710e120cec1218241001a171c113400d800200bc0d0819f003e0034020919500763ce427181a323d6094c46c8829008a05cc01f80ea808b00bc0cf8041232a068c8f58fd8807700041af81eb258e221401d92050a6e090c12082268083003400f802f0342067c020804500f2068c1af883480f300041af92c7110a13943b886bf201e119a022c0010b4e3ce4816404180021514006c001003e00bc129819f006e0d7c8418079112606d40d881b30b86049c22b8911008a0104464800c80f300bc00f9083033e049c0d0803706be221403e8083060e01e2041c19f024e068c0d9916302ee139c13d9095020101f603e81a304a605dc8b181b5125e00040ba85bf0df901f6273827b0e1a13f40804079a12a03b202ec00107a6256a02cc4cd0001007e01781a104a6067c46c803706be07ac0a18911060e01e400f85710ae60cec12086ff09ca016200fc001006e094c017819f0346068446c801f0e9e1514000802f033e00dc46c82530342068c00f91950e9e169c8f5805d0a763f64091405d805e067c3a780370a6e01f43cd401f80020c1c488801f024e169c05685390106171402e4083807e176483081e080bb0f4c02e401f800216440a180590b4e14f42a1854901260024016857b03c210fc28f8583003d01e6017819f006e0c1c48881a303420d7c0f5832706660b3c03c87e90eaa0b2a03cc00104a60d7c963888504f61d34102805880bb024c016801e80b3016422b402f810600dc183805d005e02fc03c8657056d01e60418037060e017405f8253005e0d7c0f580c3130a092477486ed00f1031e2e2800081870004041808700ba00dc18380ed04a6075c7bf8f070b222614125845f234502ae00085910286385c4144079a12a3c2a02ec087005e020c46c805d00f2460c03880f70356024a03cc05d11b213741fe405d800207ac12988d90b22050c02e841300f20cb4055867b049502ae00085a90b22236420981eb00f20cb43aa8143093e1254226857a80bb020c01b8307006e020c020c911015500be000802f010601741298037015a01f48c180c309d603dc19b8071012617143c8819907a63fa4020824a8187460c07b87810a2d02b62a2800080fb0174000855f166d017601b83071222115c12980598e9e392409382a51b5500be00085c3000202b40418037060e244427a835f0f2208a4055851100fa236412981d7016e019c316820b0e9a47ac15a8fd90bce017409191a308ca01640c18e3b079620c43fa87c30426330468d802f045502de59b80008157115c093874f07fd01f6000807d073e133405540ad8002020c01b83070f2202b483080be815b020c01b8307015a18bc05f40ad800202b40418037060e0d7c05b88d904a61d541eb82630046049c3a7816b1e1620fc3c0913a808b011409c8dba817f094c0ef40b78002152c056c001010600dc183891109ea1e4405580ad126a007c2e08e8707de022c66b40ad800202ac18389110c5e171400f40ab80020d7c5e68404812b1704000408389ae0ddc04182b6810f170c0004035806a0a544f140838d8a194203ec435061901e65c8824880c73d1400040518002170c0f88000806f0574000c001065500b600c8658800b3bdc00790e6800301440b3810900f20e2c128871705f60004235818b0b4a12640a584a1023200b444c400182120e2c03c871700c6059c01b82fb00a20e6400081790765000601b8167073201e4031829902c20014181800106e6020c08490f109421b140cf91050f92))) (q (q (ReplayFast.packedGroup 6 0x27940428037180a00944f1800f000201fc0cb86e1000a0afc095857102a605620cbc083032e072203fc9e304c2275c33e8a0717662872012c045010e0214041812f03920f040048143026e08940d784e11b3601fc0128d88825f020c370812e830316d40c089e280df0b9403741918d360e720b1c0c71d6d04e602c91fe8263141409d84e123c500c636880308163011440d40398c26058c08e8a9f018600dc08e8a2302722a748928a7f0072040c098889d0e1e02c406b8096816335340588a5880732a748928a7f12ee40bc336870f07320c144be80d70071058e1cc81270e9e36d20a4c29d166904f60438cec82673804092c0d702bd0486022808307a6250c86f90050242227a083d26f095103fe06f914c8093012403740fd8122023c01140ef89ba02b404582bd006a05cc67940d38ee2139c09b40c582a20352037c0c700dd0266270815880df021c0b24043818a003c1e480c50132010c4b280d4808703140698099018a00dc84a83c901061f040378fd70086021c0ae40c581320f240418045201a01bc85e8049020d02661e48083018a03bc01d8045127210fc80686dd08fa0264112406593c646b44eb867d00c903be07783c90106068a077c0c50c0e4994069c3c9001e0352062c3c90106021c1cf407780ee034c09280fd06f644e40af88950292037456a80c513da096c6ff80871582307c09b40d386f6037403b913915aa27b45bb88151dc612e45608dff0b0a058c534881f0cda034c4898a8e818b049c5348a3301de2252051c0871cf902660a1805702bd013656080a30106013491688170fa6205477188131dc2278c06b82fb01ba2afc04c881f01f2153c7bd872f026604641c081908147035c551409995460cf417b8ac080af026401b80a3246e032c027813d014600dc91b80d716a2033c06180990196013c38580ff018a234402b81eb2052180c1ca8397010e093c16780ec81ff011485c82390705031611f82c6814700dc05180ff035201bc24e8fe50d9203120d4c0ff093e028c23b81a3810e0416218810481ff028c21f8037008a04b43e5807b06ea015c07f849d02fa068c04380c303960e441cc83970cca3fdc3e48f3b01d9068e0518477025a00dc022843f0f9603fc24e813d810e072207fc37500f6083410a8f470189028e21f8037008a016c09e804f01461f2c01b813d00b6013c0518fe500de127c043839f0a7e0fc2051c0571312064c05180ff026d03161ba8353018a034c3449205032506865068220833b08ec44f419b818e39520ccc971033a1a8a0cbcf0703b504561488114831f01142bd418d809e38920c5c08f073d061e2fc8e230e95060e2c4858514a1060629289ce81cb395469080e51ab905ee22e8abe82f33c1c0b5c5190461059e022850e82a304142a8839e81cf03940738ca8829b2f0404d80ca825f10fc02282bf0259041e3e08062812f025c562410180ea081c60281a881b70114251409588a206fa000c0c71d720004147406580ca031c04a8325010e3ae2032c001018e019475540958002031c6788065810e0a3a01ec9ed13d6041c4e54001818e00f4043800080b700ec03e8d16807b000c04a803d005e00ec03e843f1a3201947638e030bd2016a032c07d02023462017c095005e00f66478c5b0c0e0e52017c0c7005e00f474c8087050500f60228095000600f409f8003000a01e42bd84e91d8d00f67838095092e125406d8c05000a3b1c27c84fb1c4e35a47688e351da6363c032886b0079036e2228495092e02541ef80ad1d8e3c1c30390e70512013c01581510e023f2478986f70442328c28c89d6805f02546728cfd20c21bdc0174095812a021c67a4095859205340b580ad180a059c78384fb00f213e427480951b1604bc16483c9000631ec71980891d86091c70b803d0c6a35943f08ec10fd6036a0b3c00302cd05ae16480c71d71059e04a8c7b020105361648641050e025474c410189d204da070c0871d65029e0638ebe8143087473e406b828a13848474047820201e426e857b014201dc48a8441002e01aa016c98b004d009603d85e907ca0acc2e88045035d00060008eb8802718ac016400f818e003c0228167029a021c00981050dc61bb401689710f023cc2009c00f02ce180c376804500f2031c85c86a10d3a0d84061843300de05ec0af400f808a01e406380870cda00240bc800f0f020094023807512660f9482889710de6159c0538013032e366a023c025180a003c3c08179008a01e406380870406072478384ef258a1bcc0ed4025801e1e04305817900f2031c043803504060724371901b004a030406b86a50b5a057a01ac04500f2021c23440138af645040ac84470535003e0bc80c7010e003c2e8860d039201d407583e4801f004c37986df01ba05e403c80c7010e003c03a80471bb600d2023c14f180900d604380c700f205e400980dd0dbe1bcc0078933029e031c043807501ba01e41f285f7006a366c2824035a2e61f0401a400f83923c1c80d8f510dd6053c008800f1b3630141f285f701c200d6449831d0ca1004e0bc8045018e021c02381c90dc6406c0a790910026003c82884a9006a30b46c44047806a031c03a8079010e00240b582e50a6e2e7c1fe87c1008e060c35181810a5e0c8c48791348307030c1ae815e83031a746ce896882d705e406380870bb2) (ReplayFast.packedGroup 6 0x38040b08051076e29a453e81c9087a023c3368315066101d617e802e808700bc0218047802214ca021c0dd15a900be06e80d71552011c099804704c2010c008861301ae01d403f8371063e01dc4fe8b13005e290203bc04500ea011c13080870002195c041817f014a1a7c03b809d01361b7c25440a580ea035c02380110c26010c03f9171117609840bf908d149216141ac88bd10123b8c1b88221052619b43be877706161c3c43682a30602290a03bc0870002195c041807680ff01d40238261010e035c0008657010628245268b31224a0b6458a866d02fe053487f40779782032a03ac0d71556011c1af82610086004430980d722e20dc418f88bb117a2a8c5408ee310121ed42c2817f00ea19b410f90ff03da42142d082e7152101d602382610022184c06b80010cae1df43bb830b0e1e21b40f78301152100be00886130b4a000432b834f0fca0b643eb866d1dc24064017404781ae296c06b80471556011403a80430452004430980d7227203740418aa9063e43c45408aa31d1210fc231404780ea010c06b9139010e03740008657010603540238a4b21e229241d080c517823ff2023c0750086021c06e80d70002020c03b8047166901de03a80af00860794008861301ba035c000917111761f643fc8d6b0fca08042868b2e80eb035c4ef404381ae277c03a804301ae296c12d8011010e035c142874f0a56399a021c0010cae01d412d86c500fe010c02280010cae021c0fb808310ca035c03b91b31661010e02280010cae01fc36280d7239210fc49c868b0d020f54013802502be010c0c940778022184c39b808701ba061c733407581ae29ba023d0f10291004600886e904b6021c0908000802301d406b913901ba000432b8083008e004409280ab202a1bc444f819d124a01fc02e8577016e042c33680e102fe0aa43878ef305d20d94071807706863c047d1407781c600440008047010602ac0ce857701ae44e406e8125124a02dc378889f0cae01fc02e80e11de60d9480a807502fe0aa4174810f014a0c6439783ab0cda10ec08c84b9153a01dc2a7817b107602e44224077808a049406e8011008e02ac000865701c601dc54e9015113e01fc02e80e100ea249405b817f05520ba418c872f07a61374043855d061611e2071c0110002011c04180ab033a035c89c80dd024a249405b889f0cae01fc02e810b0e1e043c05283ab0cda10ec25c80e71552161407140e781ae44e425c8aa281c7035c3bb88b11082117455140ab808a049426e8011008e021c00080230096084405540c9810e3502008c0470022038c04380010cae017409086c10191038e03a90028023000400884e5023e1a3a008c19f008e01d40c980870002195c0418011012207247b081da8193011406b913900f200041de84dd09b101d604380010cae020c1ed818a808f011c2398000808f049404380010cae020c1e98139008e017409080750d7a052c1df80c9088e03f448a81ac81c3011430680d7227201e406e8001076e13741f140d581ba035c29a83f504d6292a000c0d70001034e1e78038818b0114112910a809f0114027908f01950006000815e81830e6413081150301001603c8004817b016407d40b780f2172a054c0ad01e5025601d80a8810b00ec2b7407f810611c203dc0df12110076074801c80eb016414b406b885e059200cc01902ed017606f805c80cb03a413a405580f20302028c0e90955011e02c80fe808702fc1dd404181d23cca018c079224d00be04186fc804b05140694023815a02da007c0410b59001607481fc8003021c0a1800502ce00140128047001e0f0c60285d9025e000474481090de61a4c0ab4001808a020c0128047000a003c2ec8ced180a33141e18009017a038c0358023000201ec657803119ee1ba4667400f801e10fc031879f00a1003e041817502c900160238043010600940028571005e014400781650dee394a007c0450106003c111820700ea11c431a8107012501460228043010633a40e486e1057d00be00280470082020c007802507563c1c27884ef00a203540ad85d9005e0d7c6768ca9012a32f2028c04324ca17442f2860700a2088c75680e10eae3ac2028ccf919f61d5c6794005808e003c012805100ca3c1c1d580410106003c07c800901ba00dc0a180d5180a176470b8005005e076c6768caf01ce01fa028c08302b2044c0a9812b009a2a12023c0450082020c00480dd028600d426e881b10de003c028816d0392041407581530dee011c02a405190de1374028806582a6013c0ae405190de00d4041800f09ba009403280510466278a028c041010601440a180091c2e33b40738cae80cb011474480350082020c437800f0286137440d800901ba006437b8185029e04a402a8da1008f385c6514025804a050c004804700821ef2023c045010a022c0128047015a020c0a1804109ba206c06e800f018a07241f08447092a05a4258815d04c20f1403289ea818b01140428025015a003c04580470286010426e881b01ba006437b814f00aa054c0c6850680ab011426e80ad00823a24230893d088e05a40ae850700aa05aa023c083015a0144082864d0dc21bdc376804702a205e2023c0ad016e13746d080830012050c1e18047094d00960428143010e00940b380510dda020c0624025808a020c04380dd0116)) (q (ReplayFast.packedGroup 6 0x15f451282810ec60c4c1848371000d003600a8005005a15f45128001057a085c22b8a8105f62aac140873706260c241b881fb000f29bc44d800d0ff2012c52d400582be007c03a8013007e005400384571766001456040078286001c03a40138286007c03a80150026001e00380168027007c03a80e905fa004c05f83b700a5004e00f801505fa0e1440b87b500ea0074275870f0eca190406384eb028603a4009804500a5007622b801505fa007c1c288190f6e01d4074866d0f021b6c0128757003a05c43a780a6803b007c17e838510321edc33686db00ea03a400a8781004a1d5c5d988170f6a101c1b181431026201c54780f5153e031c73e8053003a3afc1de800d06ee0b147fb803c804b031c75e401d8146066c0e881b7039e070c00e81631c6201c404481f70c8a00ca00fc57d003e050c17e8079002a0d8c0308025067a00ac036802f06d60bdc61080f9020602b426e8467016100ae00a8061004a0cf42be801f005e0dac8f882f7102603e44038715063204643b7857d003e050c03c84dd031e0184012872f0e2200c402a84470e9200ac48a40618afa007c10b851502e203a4093874f00c201f46e4407580ea01b417e804d00e2075406380a2810702fc07483b7008206f4285405b8e9e14ac0438ebe80a739f437d8e5480a30edc05f80e909010016427853f07420edc002878102a604ea00bc037002a0bf4007c01700a20cdc00780530269014601b80150106037c35f87150a2a111c006891500b5005e01b808300b21afc38a8319088e005c2cf400580b214fc02883a101d20c541eb8005025901c6063813c809b01d415e808702c5005e84a8113022205a400b82cd00e2013204ac087018e34da046c2fb0049022e0bf82a0810b11240c740838ede005202dc89f00b5000e01a8cba8003000c00080ee810300040cc407f8002068203ec001012d01ee072800280d301a400140778002079a030c00100c101d61c4800280db022c001406b80020202031c32900050116022818880bf0114432405b800202f2026c3a90005012e4418002808f01140f940438166000a01fc4bb000500f600086a080770004351403180022a6a017c00115a500b60008aa6804b0004545401f800228ba00ec00104cd00260a1801c8007000c00489de8007000c01b80c30079007677a800c8013021c00489e5176627b2009cff10c6a0fca004c0450012137400983df0a721d244ee401380260dec00ac0010f35004e1bd815f008a0dec009876f09ba01e40a183630af6005438191d0802b000426e8663006241fc016401380122772008c04509ba02b4341804a80130dec00484570022004c15682fd20e2000426e80ad13d21454183800d004a1a3c44f80bc802700044eb89e90006278c1b382fd174e20643db83f906f6002422b8011055a41c428a8307008a00043b7803f09ba050c2bd83630006278c02c8055088e0c64347856b202a1a8406691d10bc609ba008c001000627a44f1828b13d50026008800106ce27a400980150e7a000c08e82eb05fa278c43681ff061605bc13681950ce2204c40b81e90f6a18dc0048762802b000400182fd13d20fb44f140138002000c08e873d06ce0bf44f489e305d60fb4000811d0e7a0d9c17e89e900260dfc4098817100e21243da886d03fe034431b876304da084c32283a480270d9c185886d0023202440b8ede801319141d34005800223f47f7806a80070004043800906f627a43cd800500061a540084003808a1dbc03e843f0076016c001813f0e623df4275809e8007000463880030da21b54643801319010046000800906f61e6c3b78011227204da008c001008a00241bd80870f361a6c3c08785000a1dbc03e843f0aea137c16d80110a023d446a7401180c605f42854005800201f421f83a1003e14fc1db8191000a1e0415a850b02fa0b6a003c3b7017e1dbc7af807b0672001a004c01113be021c00489e513da1cdc2d280371396030c06389eb224a276c00e805f00da22ec3c486a9025900260438397002a031c1cc8037018627ac4e5801d03c6002406c87be802b005417d89da802b00044f484dd002a009600082bd02e63a1a00ec0e9028100464ef80d3002200740968087028d0076069807d07a60f8400484dd05720e6411a4011a02a00441e983e10a62002404a4011a02a04b408d889f234602142728025001222dc2f54001805e0044000808723710046023804d0022184c04383010e9e049c54f811d25290006023804d005e004430980870002195c130801d0086030406780830e1e0bf4696830100ed010e21f8074803b1bcc12d8261008e0134021800114fa27b40788113003901d612d8047008600bc03a807f0e1e2b0430b85851bf1020e12d8261008600bc0c18df9062611b42f8836903ba2b7203fc07f00ea09840088613010e000432b80830182033c696408380fe013403a82610022021c0898e89054e02340e280ec80ff013403a825b008e00bc008861301ae0ba418081c3070a09344098817100e1ed403b835b02260b9c54f407781ae096c12680110e9e0984021802f0c26060c06080cf1ba6173c06440758de60e740004047808e00ba026c02f00860d0c008861305ee00bc021808700ea04944f68a8f00ee01342c28dff103e29a445a800d0f7602ea03bc043005e021c00086570106) (q (ReplayFast.packedGroup 4 0x48c011400d8002030c00580030002001c006846100b9002e003800b0c7e003e0618000801b030c7fc400b800603a400080070e9e0dcc38080c304e21cac17f81c7179e19746128021028a138404c8065006e022c1078081009e002605a806b1a79001e0008007000a0024014800301d20dcc1cb839901860b8413c91dd1f05002600180e9000200141b9865d184a0084270827701320c0c01b804123ee0ef4206841f05be069c0dc819f03660e44061822d00fe006c0fa40078632000e00381cf0372002c004800305c5002601a8001000e09648b981d30bca0022005c001006a0012004c06f05ca046c93b4007800200d40028035197600041818101000e2f3c1718087018e0064026808d0141001e03981c10092024a002c03905860d1a000c57d000a28940168015000e2aac0048001057a085c54082fb05020dc40238a6e8013020c0a98050800f0014551800d002a15f451280070a2a2a0417d800e800f00140168aa3007e00542be8a25000e05c4063805a800f115c0028aab0b4a2a8c006802d007e00543b7857d144a2a0417d89051522001c320800b001229bc17887d518e9002e074802d154600fc52d80770086002c45d885b0d52016402f80948017010c016803f107a002c1d5805900a5001e0028a8105f6115c5558737005a) (ReplayFast.packedGroup 3 0x20e6406380870006333c001800100c6015c0348e548007001c001800101d2001409d88a502aa4244085840d084a0e5c0d2870701b50016001808f000e001461280f71e7203ac4c583bd081a004c0334005800603a403c808f012209fc0008007018e00dc1c68399072e0e440028009022e04c40108277076e0ef484282e105ba02a403d831b24790016002801101d61754054400984e210745e74007801a000c00580df000e1c04000800f0e5600dc0098021021a09cc03291f7011600ec004401389ba01e4047809104fe03f40098027045a0212009c3d90e92)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31834 : (runProg 6 (evenMask 217) (s31834,get4 s31834 0) p31834).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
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
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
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
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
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
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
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
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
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
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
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
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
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
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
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
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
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
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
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
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h15 h24 h44 h60 h64 h72 h76 h79 h80 h84 h103 h106 h124 h127 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s31834 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3559,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1119 u24 24),(R Z4839 u72 72),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1841,(R Z6424 u44 44),Z1841,Z1841⟩,⟨(R u49 Z2532 49),Z7520,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u65 Z130 65),Z3818,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1309,(R (R Z5236 u15 15) u79 79),Z1309,Z1309⟩,⟨Z1976,(R Z6630 u44 44),Z1976,Z1976⟩,⟨Z2763,Z7707,Z2763,Z2763⟩⟩,⟨⟨Z455,Z4155,Z455,Z455⟩,⟨(R u84 Z1441 84),(R Z5550 u127 127),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u106 Z2180 106),(R Z6889 u24 24),(R u106 Z2180 106),(R u106 Z2180 106)⟩,(R u113 Z2921 113)⟩,⟨⟨(R u84 Z921 84),Z4492,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z6004 u44 44),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u45 Z2332 45),(R (R Z7231 u24 24) u44 44),(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R u128 Z3195 128)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3632,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1144,(R (R Z5059 u15 15) u79 79),Z1144,Z1144⟩,⟨Z1858,(R Z6470 u24 24),Z1858,Z1858⟩,⟨(R u49 Z2587 49),(R Z7548 u44 44),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3863,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1354,(R (R Z5258 u15 15) u79 79),Z1354,Z1354⟩,⟨(R u103 Z2023 103),Z6704,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2783,(R Z7751 u44 44),Z2783,Z2783⟩⟩,⟨⟨Z558,(R (R Z4208 u15 15) u79 79),Z558,Z558⟩,⟨(R u93 Z1486 93),Z5675,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2219,(R (R Z6975 u24 24) u44 44),Z2219,Z2219⟩,Z2979⟩,⟨⟨(R u84 Z968 84),Z4575,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6124 u24 24),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u45 Z2383 45),Z7314,(R u45 Z2383 45),(R u45 Z2383 45)⟩,(R u128 (R (R Z3315 u124 124) u127 127) 128)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3675,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1191,Z5116,Z1191,Z1191⟩,⟨(R u109 Z1905 109),Z6516,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2628,(R Z7637 u24 24),Z2628,Z2628⟩⟩,⟨⟨Z290,Z3885,Z290,Z290⟩,⟨Z1385,(R (R (R Z5284 u15 15) u79 79) u127 127),Z1385,Z1385⟩,⟨Z2049,Z6807,Z2049,Z2049⟩,⟨(R u103 Z2819 103),Z7808,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4238 u15 15) u79 79),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1503 29),(R Z5785 u127 127),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2240,(R Z7020 u44 44),Z2240,Z2240⟩,Z3012⟩,⟨⟨(R u84 Z1025 84),(R Z4692 u127 127),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R u106 Z1755 106),Z6224,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u80 Z2479 80),(R Z7370 u44 44),(R u80 Z2479 80),(R u80 Z2479 80)⟩,Z3357⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3760,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u84 Z1240 84),(R (R Z5216 u15 15) u79 79),(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨Z1951,Z6572,Z1951,Z1951⟩,⟨(R u113 Z2708 113),(R (R Z7667 u24 24) u44 44),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),(R Z4032 u72 72),(R (R Z347 u72 72) u79 79),(R (R Z347 u72 72) u79 79)⟩,⟨Z1409,Z5455,Z1409,Z1409⟩,⟨(R u109 (R u106 Z2116 106) 109),(R Z6841 u44 44),(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,(R u128 Z2871 128)⟩,⟨⟨(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80),Z4352,(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80)⟩,⟨(R u93 Z1535 93),Z5956,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2314 109),(R Z7138 u44 44),(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩,⟨⟨(R u84 Z1041 84),(R (R (R Z4774 u15 15) u72 72) u79 79),(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨(R u103 Z1809 103),(R Z6356 u24 24),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2514 113),(R Z7501 u24 24),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3575,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1127,(R (R Z4858 u72 72) u127 127),Z1127,Z1127⟩,⟨Z1846,Z6440,Z1846,Z1846⟩,⟨(R u113 Z2552 113),Z7531,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u12 Z152 12),Z3826,(R u12 Z152 12),(R u12 Z152 12)⟩,⟨Z1322,(R (R Z5242 u15 15) u79 79),Z1322,Z1322⟩,⟨(R u103 Z2008 103),(R Z6644 u44 44),(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨Z2770,(R Z7715 u44 44),Z2770,Z2770⟩⟩,⟨⟨Z491,Z4183,Z491,Z491⟩,⟨(R u29 Z1468 29),Z5587,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u106 Z2185 106),Z6946,(R u106 Z2185 106),(R u106 Z2185 106)⟩,(R u113 Z2934 113)⟩,⟨⟨(R u84 Z925 84),Z4516,(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R u80 Z1638 80),Z6012,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u45 Z2339 45),(R Z7265 u44 44),(R u45 Z2339 45),(R u45 Z2339 45)⟩,(R Z3232 u64 64)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3641,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1148,(R (R Z5064 u15 15) u79 79),Z1148,Z1148⟩,⟨Z1862,(R Z6478 u24 24),Z1862,Z1862⟩,⟨(R u49 Z2591 49),Z7559,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z250,Z3873,Z250,Z250⟩,⟨Z1358,(R (R Z5266 u15 15) u79 79),Z1358,Z1358⟩,⟨(R u103 Z2027 103),(R Z6724 u44 44),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2787,Z7770,Z2787,Z2787⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4216 u15 15) u79 79),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1490 93),(R Z5701 u127 127),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2223,Z6982,Z2223,Z2223⟩,(R u106 Z2991 106)⟩,⟨⟨Z979,(R Z4587 u127 127),Z979,Z979⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6172,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z7325 u44 44),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3319⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3716,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1196,Z5139,Z1196,Z1196⟩,⟨(R u109 Z1917 109),Z6534,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R Z2651 u20 20),(R Z7641 u24 24),(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨(R Z294 u72 72),(R (R (R Z3983 u15 15) u72 72) u79 79),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1393,(R (R (R Z5302 u15 15) u79 79) u127 127),Z1393,Z1393⟩,⟨(R u103 Z2058 103),(R Z6819 u24 24),(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u103 Z2832 103),(R Z7820 u44 44),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z671,(R (R Z4247 u15 15) u79 79),Z671,Z671⟩,⟨(R u29 Z1507 29),Z5805,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2273,Z7082,Z2273,Z2273⟩,Z3045⟩,⟨⟨(R u84 Z1029 84),(R Z4732 u127 127),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1765,(R Z6248 u24 24),Z1765,Z1765⟩,⟨(R u49 Z2491 49),(R Z7381 u44 44),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3382⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3764,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1254,(R (R (R Z5221 u15 15) u79 79) u127 127),Z1254,Z1254⟩,⟨Z1961,Z6580,Z1961,Z1961⟩,⟨(R u113 Z2720 113),(R Z7673 u24 24),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z366,(R Z4044 u72 72),Z366,Z366⟩,⟨Z1413,Z5475,Z1413,Z1413⟩,⟨(R u106 Z2164 106),(R Z6849 u44 44),(R u106 Z2164 106),(R u106 Z2164 106)⟩,(R u128 Z2875 128)⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),Z4380,(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R u29 Z1555 29),Z5976,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2318 109),Z7158,(R u109 Z2318 109),(R u109 Z2318 109)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R u29 Z1057 29),(R (R (R Z4780 u15 15) u72 72) u79 79),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1819,(R Z6374 u44 44),Z1819,Z1819⟩,⟨(R u113 Z2518 113),(R (R Z7505 u24 24) u44 44),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3496⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3613,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1134,(R Z4864 u72 72),Z1134,Z1134⟩,⟨Z1850,(R Z6454 u24 24),Z1850,Z1850⟩,⟨(R u113 Z2556 113),Z7536,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u84 Z183 84),Z3842,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1330,(R (R Z5247 u15 15) u79 79),Z1330,Z1330⟩,⟨(R u103 Z2012 103),Z6660,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨Z2775,(R Z7734 u44 44),Z2775,Z2775⟩⟩,⟨⟨(R u106 Z503 106),(R (R Z4195 u15 15) u79 79),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R u29 Z1473 29),(R Z5597 u127 127),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2189,Z6950,Z2189,Z2189⟩,(R u60 Z2947 60)⟩,⟨⟨Z936,Z4538,Z936,Z936⟩,⟨(R u128 (R u80 Z1648 80) 128),Z6046,(R u128 (R u80 Z1648 80) 128),(R u128 (R u80 Z1648 80) 128)⟩,⟨(R u109 Z2359 109),Z7285,(R u109 Z2359 109),(R u109 Z2359 109)⟩,(R u128 Z3304 128)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3651,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1167,(R (R Z5071 u15 15) u79 79),Z1167,Z1167⟩,⟨Z1866,(R Z6486 u24 24),Z1866,Z1866⟩,⟨(R u113 Z2605 113),(R Z7605 u44 44),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z262,Z3877,Z262,Z262⟩,⟨Z1369,(R (R Z5272 u15 15) u79 79),Z1369,Z1369⟩,⟨Z2041,(R Z6757 u44 44),Z2041,Z2041⟩,⟨Z2794,(R Z7779 u44 44),Z2794,Z2794⟩⟩,⟨⟨(R u12 Z568 12),(R (R Z4229 u15 15) u79 79),(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u93 Z1494 93),(R Z5724 u127 127),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2230,(R Z6994 u44 44),Z2230,Z2230⟩,(R u60 Z3000 60)⟩,⟨⟨(R u84 Z1017 84),Z4604,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1735,Z6192,Z1735,Z1735⟩,⟨(R (R Z2457 u16 16) u44 44),(R Z7337 u24 24),(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,Z3328⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3722,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1200,(R Z5164 u127 127),Z1200,Z1200⟩,⟨Z1940,(R Z6542 u44 44),Z1940,Z1940⟩,⟨Z2666,(R Z7652 u24 24),Z2666,Z2666⟩⟩,⟨⟨Z298,(R Z4000 u72 72),Z298,Z298⟩,⟨Z1401,(R (R Z5308 u15 15) u79 79),Z1401,Z1401⟩,⟨(R u103 Z2064 103),Z6829,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨Z2843,Z7833,Z2843,Z2843⟩⟩,⟨⟨Z696,(R (R (R Z4252 u15 15) u79 79) u127 127),Z696,Z696⟩,⟨(R u93 Z1527 93),(R Z5810 u127 127),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2298 45),(R Z7088 u44 44),(R u45 Z2298 45),(R u45 Z2298 45)⟩,(R Z3049 u124 124)⟩,⟨⟨(R u84 Z1033 84),(R Z4758 u72 72),(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨(R Z1791 u39 39),Z6260,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2506 113),Z7491,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3399⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3773,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u93 Z1281 93),(R (R Z5225 u15 15) u79 79),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1966,(R Z6602 u44 44),Z1966,Z1966⟩,⟨Z2743,(R Z7680 u24 24),Z2743,Z2743⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R (R Z4124 u15 15) u79 79),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R u12 Z1419 12),Z5501,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u106 Z2171 106),Z6858,(R u106 Z2171 106),(R u106 Z2171 106)⟩,(R u128 Z2880 128)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4434,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1568 29),Z5988,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2322 109),Z7202,(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u93 Z1082 93),(R Z4801 u72 72),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1825,Z6388,Z1825,Z1825⟩,⟨(R u49 Z2523 49),(R Z7509 u24 24),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3503⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3617,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1139,(R Z4896 u72 72),Z1139,Z1139⟩,⟨Z1854,(R Z6462 u24 24),Z1854,Z1854⟩,⟨Z2575,Z7543,Z2575,Z2575⟩⟩,⟨⟨(R u65 Z221 65),Z3858,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1347,(R (R Z5253 u15 15) u79 79),Z1347,Z1347⟩,⟨(R u103 Z2019 103),Z6678,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2779,Z7743,Z2779,Z2779⟩⟩,⟨⟨Z512,(R (R Z4202 u15 15) u79 79),Z512,Z512⟩,⟨(R u29 Z1478 29),Z5619,(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R Z2212 u44 44),Z6957,(R Z2212 u44 44),(R Z2212 u44 44)⟩,(R u60 Z2961 60)⟩,⟨⟨(R Z959 u20 20),Z4554,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u128 (R u80 Z1652 80) 128),Z6060,(R u128 (R u80 Z1652 80) 128),(R u128 (R u80 Z1652 80) 128)⟩,⟨(R u109 Z2363 109),Z7310,(R u109 Z2363 109),(R u109 Z2363 109)⟩,(R u128 (R (R Z3311 u124 124) u127 127) 128)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3658,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1181,Z5092,Z1181,Z1181⟩,⟨Z1870,Z6504,Z1870,Z1870⟩,⟨(R u113 Z2615 113),(R Z7633 u24 24),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z270,Z3881,Z270,Z270⟩,⟨Z1380,(R (R Z5279 u15 15) u79 79),Z1380,Z1380⟩,⟨Z2045,(R Z6794 u24 24),Z2045,Z2045⟩,⟨Z2809,(R Z7798 u44 44),Z2809,Z2809⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u44 44),(R (R Z4234 u15 15) u79 79),(R (R (R u12 Z588 12) u16 16) u44 44),(R (R (R u12 Z588 12) u16 16) u44 44)⟩,⟨(R u93 Z1498 93),Z5759,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨Z2236,Z7010,Z2236,Z2236⟩,(R u60 Z3006 60)⟩,⟨⟨(R u84 Z1021 84),(R Z4618 u127 127),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1750,(R Z6208 u44 44),Z1750,Z1750⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),(R Z7346 u44 44),(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,Z3337⟩⟩,⟨⟨⟨Z88,Z3737,Z88,Z88⟩,⟨(R u84 Z1232 84),(R (R Z5210 u15 15) u79 79),(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨Z1947,Z6550,Z1947,Z1947⟩,⟨(R Z2675 u124 124),(R Z7662 u24 24),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R Z321 u15 15),(R Z4012 u72 72),(R Z321 u15 15),(R Z321 u15 15)⟩,⟨Z1405,Z5427,Z1405,Z1405⟩,⟨Z2073,Z6833,Z2073,Z2073⟩,⟨(R (R Z2865 u24 24) u64 64),Z7846,(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R u80 Z712 80),Z4334,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u93 Z1531 93),(R Z5865 u127 127),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2303 45),(R Z7107 u24 24),(R u45 Z2303 45),(R u45 Z2303 45)⟩,(R u60 Z3056 60)⟩,⟨⟨(R u84 Z1037 84),(R (R (R Z4770 u15 15) u72 72) u79 79),(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨Z1799,Z6274,Z1799,Z1799⟩,⟨(R u113 Z2510 113),Z7495,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3452⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3799,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u93 Z1293 93),(R (R Z5231 u15 15) u79 79),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1971,Z6610,Z1971,Z1971⟩,⟨Z2750,Z7697,Z2750,Z2750⟩⟩,⟨⟨(R u65 Z440 65),Z4150,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u60 Z1426 60),Z5527,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u106 Z2176 106),(R Z6866 u44 44),(R u106 Z2176 106),(R u106 Z2176 106)⟩,Z2885⟩,⟨⟨Z883,(R Z4466 u127 127),Z883,Z883⟩,⟨(R (R Z1604 u79 79) u127 127),Z5996,(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨(R u109 Z2326 109),Z7207,(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R Z3180 u64 64)⟩,⟨⟨Z1114,(R Z4817 u72 72),Z1114,Z1114⟩,⟨Z1834,(R Z6404 u24 24),Z1834,Z1834⟩,⟨(R u49 Z2528 49),Z7514,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3563,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1120,(R Z4847 u72 72),Z1120,Z1120⟩,⟨(R Z1843 u44 44),Z6428,(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u113 Z2549 113),Z7522,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z139,Z3821,Z139,Z139⟩,⟨Z1310,(R (R Z5237 u15 15) u79 79),Z1310,Z1310⟩,⟨(R u103 Z2004 103),(R Z6632 u44 44),(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨Z2764,Z7708,Z2764,Z2764⟩⟩,⟨⟨Z459,Z4156,Z459,Z459⟩,⟨(R u84 Z1444 84),(R Z5558 u127 127),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u106 Z2182 106),Z6890,(R u106 Z2182 106),(R u106 Z2182 106)⟩,(R u113 Z2927 113)⟩,⟨⟨(R u84 Z922 84),Z4506,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z6006,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u45 Z2333 45),(R Z7233 u24 24),(R u45 Z2333 45),(R u45 Z2333 45)⟩,(R u128 Z3198 128)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3633,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1145,(R (R Z5061 u15 15) u79 79),Z1145,Z1145⟩,⟨Z1859,(R Z6472 u24 24),Z1859,Z1859⟩,⟨(R u49 Z2588 49),(R Z7549 u44 44),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z244,Z3864,Z244,Z244⟩,⟨Z1355,(R (R Z5259 u15 15) u79 79),Z1355,Z1355⟩,⟨(R u103 Z2024 103),(R Z6719 u24 24),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨Z2784,Z7760,Z2784,Z2784⟩⟩,⟨⟨(R (R Z559 u76 76) u79 79),(R (R Z4210 u15 15) u79 79),(R (R Z559 u76 76) u79 79),(R (R Z559 u76 76) u79 79)⟩,⟨(R u93 Z1487 93),Z5694,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2220,(R Z6977 u24 24),Z2220,Z2220⟩,(R u106 Z2982 106)⟩,⟨⟨(R u84 Z969 84),Z4576,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6128,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u45 Z2385 45),Z7316,(R u45 Z2385 45),(R u45 Z2385 45)⟩,(R u128 (R Z3316 u124 124) 128)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3677,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1192,Z5127,Z1192,Z1192⟩,⟨(R u109 Z1906 109),Z6520,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u60 Z2633 60),(R Z7638 u24 24),(R u60 Z2633 60),(R u60 Z2633 60)⟩⟩,⟨⟨Z291,Z3886,Z291,Z291⟩,⟨Z1389,(R (R Z5298 u15 15) u79 79),Z1389,Z1389⟩,⟨Z2050,Z6809,Z2050,Z2050⟩,⟨Z2820,Z7809,Z2820,Z2820⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4239 u15 15) u79 79),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1504 29),(R Z5788 u127 127),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2241,Z7029,Z2241,Z2241⟩,Z3018⟩,⟨⟨(R u84 Z1026 84),Z4694,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨(R u106 Z1756 106),Z6228,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u128 (R u80 Z2480 80) 128),Z7372,(R u128 (R u80 Z2480 80) 128),(R u128 (R u80 Z2480 80) 128)⟩,Z3359⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3761,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1242,(R (R Z5217 u15 15) u79 79),Z1242,Z1242⟩,⟨Z1954,(R Z6574 u44 44),Z1954,Z1954⟩,⟨(R u113 Z2713 113),(R (R Z7668 u24 24) u44 44),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z354,(R Z4035 u72 72),Z354,Z354⟩,⟨Z1410,Z5462,Z1410,Z1410⟩,⟨(R u109 Z2121 109),Z6842,(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z2872⟩,⟨⟨(R u80 (R (R Z826 u76 76) u79 79) 80),Z4356,(R u80 (R (R Z826 u76 76) u79 79) 80),(R u80 (R (R Z826 u76 76) u79 79) 80)⟩,⟨(R u93 Z1536 93),Z5960,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2315 109),(R Z7145 u44 44),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R (R u60 (R Z3077 u44 44) 60) u64 64)⟩,⟨⟨Z1042,(R (R (R Z4775 u15 15) u72 72) u79 79),Z1042,Z1042⟩,⟨(R u103 Z1810 103),Z6360,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u113 Z2515 113),(R Z7502 u24 24),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3589,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1128,(R Z4859 u72 72),Z1128,Z1128⟩,⟨Z1847,Z6444,Z1847,Z1847⟩,⟨(R u113 Z2553 113),(R Z7532 u44 44),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u12 Z159 12),Z3827,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨Z1323,(R (R Z5243 u15 15) u79 79),Z1323,Z1323⟩,⟨(R u103 Z2009 103),(R Z6648 u44 44),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z2772,(R Z7716 u44 44),Z2772,Z2772⟩⟩,⟨⟨(R u106 Z492 106),Z4184,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R u29 Z1469 29),Z5592,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u106 Z2186 106),(R Z6947 u24 24),(R u106 Z2186 106),(R u106 Z2186 106)⟩,(R u113 Z2939 113)⟩,⟨⟨Z926,Z4518,Z926,Z926⟩,⟨(R u80 Z1640 80),Z6016,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u109 (R u106 Z2356 106) 109),Z7267,(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,(R Z3233 u64 64)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3642,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1160,(R (R Z5067 u15 15) u79 79),Z1160,Z1160⟩,⟨Z1863,(R Z6480 u24 24),Z1863,Z1863⟩,⟨(R u113 Z2602 113),(R Z7567 u24 24),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z259,Z3874,Z259,Z259⟩,⟨Z1359,(R (R (R Z5267 u15 15) u79 79) u127 127),Z1359,Z1359⟩,⟨(R u103 Z2028 103),(R Z6736 u24 24),(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨Z2789,Z7771,Z2789,Z2789⟩⟩,⟨⟨(R (R Z563 u76 76) u79 79),(R (R Z4218 u15 15) u79 79),(R (R Z563 u76 76) u79 79),(R (R Z563 u76 76) u79 79)⟩,⟨(R u93 Z1491 93),(R Z5704 u127 127),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2224,Z6984,Z2224,Z2224⟩,(R u106 Z2992 106)⟩,⟨⟨Z980,(R Z4588 u127 127),Z980,Z980⟩,⟨Z1712,Z6180,Z1712,Z1712⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z7332 u24 24),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3320⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3718,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1197,Z5146,Z1197,Z1197⟩,⟨Z1924,Z6536,Z1924,Z1924⟩,⟨Z2660,(R Z7643 u24 24),Z2660,Z2660⟩⟩,⟨⟨(R Z295 u72 72),(R (R (R Z3984 u15 15) u72 72) u79 79),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1394,(R (R Z5303 u15 15) u79 79),Z1394,Z1394⟩,⟨(R u103 Z2059 103),(R Z6820 u24 24),(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R Z2835 u127 127),(R Z7821 u44 44),(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R Z692 u16 16),(R (R Z4248 u15 15) u79 79),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1508 29),(R Z5806 u127 127),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u106 Z2279 106),(R Z7083 u24 24),(R u106 Z2279 106),(R u106 Z2279 106)⟩,(R (R Z3046 u124 124) u127 127)⟩,⟨⟨(R u84 Z1030 84),(R (R (R Z4751 u15 15) u72 72) u79 79),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R Z1787 u39 39),Z6252,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u49 Z2494 49),Z7390,(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3385⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3765,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u29 Z1255 29),(R (R Z5222 u15 15) u79 79),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1962,Z6582,Z1962,Z1962⟩,⟨Z2731,(R Z7674 u24 24),Z2731,Z2731⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R (R Z4048 u72 72) u127 127),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1414,Z5476,Z1414,Z1414⟩,⟨(R u106 Z2165 106),Z6850,(R u106 Z2165 106),(R u106 Z2165 106)⟩,Z2876⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4386,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1557 29),Z5980,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2319 109),Z7165,(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨(R u93 Z1070 93),(R (R (R Z4782 u15 15) u72 72) u79 79),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1821,Z6380,Z1821,Z1821⟩,⟨(R u113 Z2519 113),(R Z7506 u24 24),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3614,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1135,(R Z4872 u72 72),Z1135,Z1135⟩,⟨Z1851,(R Z6456 u24 24),Z1851,Z1851⟩,⟨(R u113 Z2557 113),Z7537,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3847,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1341,(R (R Z5248 u15 15) u79 79),Z1341,Z1341⟩,⟨(R u103 Z2013 103),Z6664,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2776,Z7735,Z2776,Z2776⟩⟩,⟨⟨(R u106 Z504 106),(R (R Z4196 u15 15) u79 79),(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R u29 Z1474 29),Z5599,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2209,(R Z6952 u44 44),Z2209,Z2209⟩,(R u60 Z2950 60)⟩,⟨⟨Z953,Z4540,Z953,Z953⟩,⟨(R u80 Z1649 80),Z6048,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u109 (R u106 Z2360 106) 109),Z7307,(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,(R u128 Z3305 128)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3653,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1170 u24 24),(R (R (R Z5072 u15 15) u79 79) u127 127),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1867,(R Z6488 u24 24),Z1867,Z1867⟩,⟨(R u113 Z2612 113),Z7607,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z263,Z3878,Z263,Z263⟩,⟨Z1370,(R (R Z5273 u15 15) u79 79),Z1370,Z1370⟩,⟨Z2042,Z6766,Z2042,Z2042⟩,⟨Z2796,(R Z7780 u44 44),Z2796,Z2796⟩⟩,⟨⟨(R u12 Z573 12),(R (R Z4230 u15 15) u79 79),(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u93 Z1495 93),(R Z5742 u127 127),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2231,Z7001,Z2231,Z2231⟩,(R u60 Z3003 60)⟩,⟨⟨(R u84 Z1018 84),Z4608,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R Z1736 u42 42),Z6194,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),(R Z7340 u24 24),(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,Z3331⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3724,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z1228 84),(R Z5182 u127 127),(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z1943,(R Z6544 u44 44),Z1943,Z1943⟩,⟨(R u84 Z2667 84),(R (R Z7653 u24 24) u44 44),(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨(R Z299 u72 72),(R Z4006 u72 72),(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1402,(R (R (R Z5309 u15 15) u79 79) u127 127),Z1402,Z1402⟩,⟨Z2067,Z6830,Z2067,Z2067⟩,⟨Z2846,Z7834,Z2846,Z2846⟩⟩,⟨⟨(R u80 Z708 80),Z4318,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u93 Z1528 93),Z5853,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2299 45),Z7089,(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R (R Z3050 u124 124) u127 127)⟩,⟨⟨(R u84 Z1034 84),(R Z4763 u72 72),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨(R u103 Z1796 103),(R Z6268 u44 44),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2507 113),Z7492,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3434⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3774,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u93 Z1286 93),(R (R Z5226 u15 15) u79 79),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1967,(R Z6604 u44 44),Z1967,Z1967⟩,⟨Z2746,Z7689,Z2746,Z2746⟩⟩,⟨⟨Z406,Z4130,Z406,Z406⟩,⟨(R u60 Z1420 60),Z5521,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u106 Z2173 106),(R Z6863 u44 44),(R u106 Z2173 106),(R u106 Z2173 106)⟩,(R u128 Z2881 128)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4436,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1580 93),Z5990,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2323 109),(R Z7203 u24 24),(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u93 Z1083 93),(R Z4802 u72 72),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1828,Z6392,Z1828,Z1828⟩,⟨(R u49 Z2524 49),(R Z7510 u24 24),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3618,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1140,(R (R Z4900 u72 72) u127 127),Z1140,Z1140⟩,⟨Z1855,(R Z6464 u24 24),Z1855,Z1855⟩,⟨(R u49 Z2576 49),Z7544,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3859,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1348,(R (R Z5254 u15 15) u79 79),Z1348,Z1348⟩,⟨(R u103 Z2020 103),Z6682,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨Z2780,Z7746,Z2780,Z2780⟩⟩,⟨⟨(R u12 Z516 12),(R (R Z4203 u15 15) u79 79),(R u12 Z516 12),(R u12 Z516 12)⟩,⟨(R u29 Z1483 29),Z5653,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R Z2213 u44 44),Z6960,(R Z2213 u44 44),(R Z2213 u44 44)⟩,Z2964⟩,⟨⟨(R Z960 u20 20),Z4555,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6080,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u109 Z2364 109),Z7311,(R u109 Z2364 109),(R u109 Z2364 109)⟩,(R u128 (R (R Z3312 u124 124) u127 127) 128)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3671,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1184,Z5093,Z1184,Z1184⟩,⟨Z1871,(R Z6508 u44 44),Z1871,Z1871⟩,⟨(R u113 Z2616 113),(R Z7634 u24 24),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z281,Z3882,Z281,Z281⟩,⟨Z1382,(R (R Z5280 u15 15) u79 79),Z1382,Z1382⟩,⟨Z2046,Z6798,Z2046,Z2046⟩,⟨(R Z2810 u39 39),(R Z7799 u44 44),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u44 44),(R (R Z4235 u15 15) u79 79),(R (R (R u12 Z590 12) u16 16) u44 44),(R (R (R u12 Z590 12) u16 16) u44 44)⟩,⟨(R u93 Z1499 93),(R Z5760 u127 127),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2237,(R Z7016 u44 44),Z2237,Z2237⟩,(R u60 Z3007 60)⟩,⟨⟨(R u84 Z1022 84),(R Z4620 u127 127),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1751,Z6210,Z1751,Z1751⟩,⟨(R u128 (R u80 Z2471 80) 128),Z7351,(R u128 (R u80 Z2471 80) 128),(R u128 (R u80 Z2471 80) 128)⟩,Z3339⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3756,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u84 Z1234 84),(R (R Z5211 u15 15) u79 79),(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨Z1948,Z6552,Z1948,Z1948⟩,⟨(R u49 Z2682 49),(R Z7663 u24 24),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z323 u39 39),(R Z4015 u72 72),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1406,Z5429,Z1406,Z1406⟩,⟨(R Z2082 u72 72),Z6836,(R Z2082 u72 72),(R Z2082 u72 72)⟩,(R (R Z2866 u24 24) u64 64)⟩,⟨⟨Z722,Z4336,Z722,Z722⟩,⟨(R u93 Z1532 93),Z5874,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2305 45),(R Z7110 u24 24),(R u45 Z2305 45),(R u45 Z2305 45)⟩,(R u60 Z3061 60)⟩,⟨⟨(R u84 Z1038 84),(R (R (R Z4771 u15 15) u72 72) u79 79),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1800,Z6284,Z1800,Z1800⟩,⟨(R u113 Z2511 113),Z7497,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3455⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3800,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u93 Z1299 93),(R (R Z5233 u15 15) u79 79),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z1972,Z6612,Z1972,Z1972⟩,⟨Z2752,(R Z7698 u44 44),Z2752,Z2752⟩⟩,⟨⟨(R u65 Z446 65),Z4151,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u60 (R u12 Z1429 12) 60),(R Z5531 u127 127),(R u60 (R u12 Z1429 12) 60),(R u60 (R u12 Z1429 12) 60)⟩,⟨(R u106 Z2177 106),(R Z6867 u44 44),(R u106 Z2177 106),(R u106 Z2177 106)⟩,(R u128 Z2886 128)⟩,⟨⟨(R Z906 u20 20),(R Z4468 u127 127),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1606,Z5998,Z1606,Z1606⟩,⟨(R u109 Z2328 109),(R Z7208 u44 44),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R Z3181 u64 64)⟩,⟨⟨(R Z1116 u24 24),(R Z4826 u72 72),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1837,Z6408,Z1837,Z1837⟩,⟨(R u49 Z2529 49),(R Z7515 u44 44),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3564,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1121 u24 24),(R (R Z4848 u72 72) u127 127),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R Z1844 u44 44),Z6430,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u113 Z2550 113),Z7523,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z141,Z3823,Z141,Z141⟩,⟨Z1316,(R (R Z5238 u15 15) u79 79),Z1316,Z1316⟩,⟨(R u103 Z2006 103),(R Z6634 u44 44),(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨Z2768,Z7709,Z2768,Z2768⟩⟩,⟨⟨(R u12 Z460 12),Z4176,(R u12 Z460 12),(R u12 Z460 12)⟩,⟨(R u84 Z1450 84),Z5582,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u106 Z2183 106),(R Z6905 u24 24),(R u106 Z2183 106),(R u106 Z2183 106)⟩,(R u113 Z2928 113)⟩,⟨⟨(R u84 Z923 84),(R Z4512 u127 127),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z6008,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u45 Z2337 45),(R Z7241 u44 44),(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R u128 Z3199 128)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3635,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1146,(R (R Z5062 u15 15) u79 79),Z1146,Z1146⟩,⟨Z1860,(R Z6474 u24 24),Z1860,Z1860⟩,⟨(R u49 Z2589 49),(R Z7550 u44 44),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z247,Z3866,Z247,Z247⟩,⟨Z1356,(R (R Z5262 u15 15) u79 79),Z1356,Z1356⟩,⟨(R u103 Z2025 103),Z6720,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨Z2785,Z7761,Z2785,Z2785⟩⟩,⟨⟨(R (R Z560 u76 76) u79 79),(R (R Z4211 u15 15) u79 79),(R (R Z560 u76 76) u79 79),(R (R Z560 u76 76) u79 79)⟩,⟨(R u93 Z1488 93),(R Z5697 u127 127),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2221,(R Z6979 u24 24),Z2221,Z2221⟩,(R u106 Z2989 106)⟩,⟨⟨(R u84 Z970 84),Z4583,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6148,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u45 Z2394 45),Z7318,(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3317⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3679,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1193,Z5132,Z1193,Z1193⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6524,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u60 Z2639 60),(R Z7639 u24 24),(R u60 Z2639 60),(R u60 Z2639 60)⟩⟩,⟨⟨Z292,(R Z3979 u72 72),Z292,Z292⟩,⟨Z1390,(R (R Z5299 u15 15) u79 79),Z1390,Z1390⟩,⟨(R Z2052 u39 39),(R Z6811 u44 44),(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u103 Z2823 103),Z7810,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4240 u15 15) u79 79),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1505 29),Z5802,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u106 Z2269 106),(R Z7041 u24 24),(R u106 Z2269 106),(R u106 Z2269 106)⟩,Z3025⟩,⟨⟨(R u84 Z1027 84),Z4696,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R u106 Z1758 106),Z6244,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u128 (R u80 Z2481 80) 128),Z7375,(R u128 (R u80 Z2481 80) 128),(R u128 (R u80 Z2481 80) 128)⟩,Z3373⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3762,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u84 Z1245 84),(R (R Z5218 u15 15) u79 79),(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨Z1956,(R Z6576 u44 44),Z1956,Z1956⟩,⟨(R u113 Z2714 113),(R (R Z7669 u24 24) u44 44),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z357,(R Z4036 u72 72),Z357,Z357⟩,⟨Z1411,Z5464,Z1411,Z1411⟩,⟨(R u109 Z2122 109),Z6843,(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z2873⟩,⟨⟨(R u80 (R (R Z827 u72 72) u79 79) 80),Z4362,(R u80 (R (R Z827 u72 72) u79 79) 80),(R u80 (R (R Z827 u72 72) u79 79) 80)⟩,⟨Z1553,Z5964,Z1553,Z1553⟩,⟨(R u109 Z2316 109),Z7147,(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩,⟨⟨(R u29 Z1044 29),(R (R (R Z4778 u15 15) u72 72) u79 79),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1815,Z6362,Z1815,Z1815⟩,⟨(R u113 Z2516 113),(R Z7503 u24 24),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3591,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1131,(R Z4862 u72 72),Z1131,Z1131⟩,⟨Z1848,(R Z6450 u24 24),Z1848,Z1848⟩,⟨(R u113 Z2554 113),Z7533,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z164 u20 20),Z3829,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1327,(R (R Z5245 u15 15) u79 79),Z1327,Z1327⟩,⟨(R u103 Z2010 103),Z6654,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2773,Z7725,Z2773,Z2773⟩⟩,⟨⟨(R u106 Z495 106),(R Z4188 u127 127),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R u29 Z1470 29),Z5593,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u106 Z2187 106),Z6948,(R u106 Z2187 106),(R u106 Z2187 106)⟩,Z2942⟩,⟨⟨Z927,Z4519,Z927,Z927⟩,⟨(R u128 (R u80 Z1642 80) 128),Z6020,(R u128 (R u80 Z1642 80) 128),(R u128 (R u80 Z1642 80) 128)⟩,⟨(R u109 Z2357 109),(R Z7272 u44 44),(R u109 Z2357 109),(R u109 Z2357 109)⟩,(R Z3234 u64 64)⟩⟩,⟨⟨⟨Z35,Z3644,Z35,Z35⟩,⟨Z1161,(R (R Z5068 u15 15) u79 79),Z1161,Z1161⟩,⟨Z1864,(R Z6482 u24 24),Z1864,Z1864⟩,⟨(R u113 Z2603 113),(R Z7570 u24 24),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z260,Z3875,Z260,Z260⟩,⟨Z1360,(R (R Z5268 u15 15) u79 79),Z1360,Z1360⟩,⟨(R u103 Z2029 103),Z6737,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2791,(R Z7776 u44 44),Z2791,Z2791⟩⟩,⟨⟨(R Z564 u79 79),(R (R Z4219 u15 15) u79 79),(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u93 Z1492 93),(R Z5716 u127 127),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2225,(R Z6985 u44 44),Z2225,Z2225⟩,(R Z2994 u124 124)⟩,⟨⟨Z988,Z4598,Z988,Z988⟩,⟨(R Z1733 u42 42),(R Z6186 u24 24),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨Z2435,(R Z7335 u24 24),Z2435,Z2435⟩,Z3325⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3719,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1198,(R Z5147 u127 127),Z1198,Z1198⟩,⟨Z1936,Z6538,Z1936,Z1936⟩,⟨(R u84 Z2661 84),(R Z7644 u24 24),(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨(R Z296 u72 72),(R Z3992 u72 72),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1396,(R (R Z5305 u15 15) u79 79),Z1396,Z1396⟩,⟨(R u103 Z2061 103),(R Z6821 u24 24),(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z2840,(R Z7825 u44 44),Z2840,Z2840⟩⟩,⟨⟨(R Z694 u16 16),(R (R (R Z4250 u15 15) u79 79) u127 127),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1509 29),Z5807,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R (R Z2293 u76 76) u124 124),Z7084,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,(R (R Z3047 u124 124) u127 127)⟩,⟨⟨(R u84 Z1031 84),(R Z4754 u72 72),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R Z1788 u39 39),Z6254,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2497 49),(R Z7489 u24 24),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3393⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3767,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u29 Z1267 29),(R (R Z5223 u15 15) u79 79),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z1963,Z6592,Z1963,Z1963⟩,⟨Z2734,(R Z7678 u24 24),Z2734,Z2734⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R (R Z4122 u15 15) u79 79),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R u12 Z1416 12),(R Z5480 u127 127),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u106 Z2166 106),(R Z6856 u44 44),(R u106 Z2166 106),(R u106 Z2166 106)⟩,(R u128 Z2877 128)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4414,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1564 29),(R Z5982 u24 24),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2320 109),(R Z7176 u24 24),(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R u45 (R u29 Z3125 29) 45)⟩,⟨⟨(R u93 Z1076 93),(R (R (R (R Z4783 u15 15) u72 72) u79 79) u127 127),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1822,Z6382,Z1822,Z1822⟩,⟨(R u113 Z2521 113),(R Z7507 u24 24),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3615,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1137,(R Z4874 u72 72),Z1137,Z1137⟩,⟨Z1852,(R Z6458 u24 24),Z1852,Z1852⟩,⟨(R u113 Z2558 113),(R Z7539 u44 44),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z194,Z3854,Z194,Z194⟩,⟨Z1342,(R (R Z5249 u15 15) u79 79),Z1342,Z1342⟩,⟨(R u103 Z2015 103),Z6668,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2777,(R Z7741 u44 44),Z2777,Z2777⟩⟩,⟨⟨(R u106 Z505 106),(R (R Z4198 u15 15) u79 79),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R u29 Z1475 29),(R Z5607 u127 127),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R Z2210 u44 44),Z6953,(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z2953⟩,⟨⟨Z954,Z4546,Z954,Z954⟩,⟨(R u128 Z1650 128),(R Z6054 u24 24),(R u128 Z1650 128),(R u128 Z1650 128)⟩,⟨(R u109 (R u106 Z2361 106) 109),(R Z7308 u24 24),(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,(R u128 Z3306 128)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3654,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1172 u24 24),Z5088,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1868,Z6496,Z1868,Z1868⟩,⟨(R u113 Z2613 113),Z7618,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z267,Z3879,Z267,Z267⟩,⟨Z1375,(R (R Z5275 u15 15) u79 79),Z1375,Z1375⟩,⟨Z2043,Z6770,Z2043,Z2043⟩,⟨Z2802,Z7789,Z2802,Z2802⟩⟩,⟨⟨(R u12 Z579 12),(R (R Z4231 u15 15) u79 79),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u93 Z1496 93),(R Z5752 u127 127),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2233,(R Z7002 u44 44),Z2233,Z2233⟩,(R u60 Z3004 60)⟩,⟨⟨(R u84 Z1019 84),Z4615,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R Z1737 u42 42),Z6196,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z7341 u24 24),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3333⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3733,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1229,(R (R Z5208 u15 15) u79 79),Z1229,Z1229⟩,⟨Z1945,Z6546,Z1945,Z1945⟩,⟨(R u84 Z2670 84),(R (R Z7660 u24 24) u44 44),(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨Z300,(R Z4007 u72 72),Z300,Z300⟩,⟨Z1403,(R (R (R Z5312 u15 15) u79 79) u127 127),Z1403,Z1403⟩,⟨Z2068,Z6831,Z2068,Z2068⟩,⟨Z2852,Z7835,Z2852,Z2852⟩⟩,⟨⟨(R u80 Z710 80),Z4326,(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u93 Z1529 93),(R Z5859 u127 127),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2301 45),Z7092,(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R Z3051 u127 127)⟩,⟨⟨(R u84 Z1035 84),(R (R Z4767 u72 72) u127 127),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R u103 Z1797 103),Z6270,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2508 113),Z7493,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3437⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3793,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u93 Z1287 93),(R (R Z5229 u15 15) u79 79),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1968,Z6606,Z1968,Z1968⟩,⟨Z2748,Z7691,Z2748,Z2748⟩⟩,⟨⟨(R u1 Z408 1),Z4138,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u60 (R u12 Z1423 12) 60),Z5523,(R u60 (R u12 Z1423 12) 60),(R u60 (R u12 Z1423 12) 60)⟩,⟨(R u106 Z2174 106),(R Z6864 u44 44),(R u106 Z2174 106),(R u106 Z2174 106)⟩,(R u128 Z2883 128)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4452,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1581 93),Z5992,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2324 109),Z7204,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3158⟩,⟨⟨Z1091,(R Z4803 u72 72),Z1091,Z1091⟩,⟨Z1830,Z6396,Z1830,Z1830⟩,⟨(R u49 Z2525 49),Z7512,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3506⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3619,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1142,(R (R Z4903 u72 72) u127 127),Z1142,Z1142⟩,⟨Z1856,(R (R Z6466 u24 24) u44 44),Z1856,Z1856⟩,⟨(R u49 Z2578 49),(R Z7546 u44 44),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3860,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1350,(R (R Z5256 u15 15) u79 79),Z1350,Z1350⟩,⟨(R u103 Z2021 103),Z6684,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2781,(R Z7748 u44 44),Z2781,Z2781⟩⟩,⟨⟨(R u12 Z522 12),(R (R Z4206 u15 15) u79 79),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u93 Z1484 93),Z5657,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R Z2214 u44 44),(R Z6971 u24 24),(R Z2214 u44 44),(R Z2214 u44 44)⟩,(R Z2971 u42 42)⟩,⟨⟨Z962,Z4556,Z962,Z962⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6082,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u109 Z2365 109),Z7312,(R u109 Z2365 109),(R u109 Z2365 109)⟩,(R u128 (R (R Z3313 u124 124) u127 127) 128)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3672,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1186,(R Z5101 u127 127),Z1186,Z1186⟩,⟨(R u45 Z1879 45),Z6512,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u113 Z2617 113),(R Z7635 u24 24),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z282,Z3883,Z282,Z282⟩,⟨Z1383,(R (R Z5281 u15 15) u79 79),Z1383,Z1383⟩,⟨Z2047,(R Z6799 u44 44),Z2047,Z2047⟩,⟨(R u103 Z2816 103),(R Z7800 u44 44),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u44 44),(R (R Z4236 u15 15) u79 79),(R (R (R u12 Z591 12) u16 16) u44 44),(R (R (R u12 Z591 12) u16 16) u44 44)⟩,⟨(R u29 Z1501 29),Z5775,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2238,(R Z7017 u44 44),Z2238,Z2238⟩,(R u60 Z3009 60)⟩,⟨⟨(R u84 Z1023 84),Z4680,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R u106 Z1752 106),Z6212,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u128 (R u80 Z2477 80) 128),Z7354,(R u128 (R u80 Z2477 80) 128),(R u128 (R u80 Z2477 80) 128)⟩,Z3351⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3758,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1236,(R (R Z5212 u15 15) u79 79),Z1236,Z1236⟩,⟨Z1949,Z6560,Z1949,Z1949⟩,⟨(R u49 Z2694 49),(R Z7664 u24 24),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u103 Z342 103),(R Z4016 u72 72),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1407,(R Z5430 u127 127),Z1407,Z1407⟩,⟨(R u109 (R u106 Z2110 106) 109),Z6839,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,Z2867⟩,⟨⟨(R u80 Z819 80),Z4348,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u93 Z1533 93),Z5935,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2312 45),(R (R Z7111 u24 24) u44 44),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u60 Z3067 60)⟩,⟨⟨(R u84 Z1039 84),(R (R (R Z4772 u15 15) u72 72) u79 79),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1801,Z6288,Z1801,Z1801⟩,⟨(R u113 Z2512 113),Z7498,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3801,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1304,(R (R (R Z5234 u15 15) u79 79) u127 127),Z1304,Z1304⟩,⟨Z1974,Z6620,Z1974,Z1974⟩,⟨Z2754,(R Z7705 u44 44),Z2754,Z2754⟩⟩,⟨⟨(R u65 Z447 65),Z4152,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u60 (R u12 Z1432 12) 60),(R Z5541 u127 127),(R u60 (R u12 Z1432 12) 60),(R u60 (R u12 Z1432 12) 60)⟩,⟨(R u106 Z2178 106),Z6869,(R u106 Z2178 106),(R u106 Z2178 106)⟩,Z2889⟩,⟨⟨(R Z907 u20 20),Z4474,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R (R Z1627 u16 16) u24 24),Z6000,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨Z2329,(R Z7227 u24 24),Z2329,Z2329⟩,(R Z3182 u64 64)⟩,⟨⟨(R Z1117 u24 24),(R Z4827 u72 72),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R Z1839 u44 44),Z6412,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u49 Z2530 49),Z7516,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3572,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1124,(R Z4857 u72 72),Z1124,Z1124⟩,⟨Z1845,Z6436,Z1845,Z1845⟩,⟨(R u113 Z2551 113),(R Z7524 u44 44),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u12 Z146 12),Z3825,(R u12 Z146 12),(R u12 Z146 12)⟩,⟨Z1321,(R (R Z5241 u15 15) u79 79),Z1321,Z1321⟩,⟨(R u103 Z2007 103),(R Z6638 u44 44),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2769,(R Z7712 u44 44),Z2769,Z2769⟩⟩,⟨⟨(R u12 Z471 12),Z4182,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R (R Z1462 u76 76) u124 124),(R Z5586 u127 127),(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R u106 Z2184 106),(R Z6920 u24 24),(R u106 Z2184 106),(R u106 Z2184 106)⟩,(R u113 Z2933 113)⟩,⟨⟨(R u84 Z924 84),Z4515,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z6010,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u45 Z2338 45),Z7254,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3209⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3639,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1147,(R (R Z5063 u15 15) u79 79),Z1147,Z1147⟩,⟨Z1861,(R Z6476 u24 24),Z1861,Z1861⟩,⟨(R u49 Z2590 49),Z7552,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z249,Z3868,Z249,Z249⟩,⟨Z1357,(R (R Z5264 u15 15) u79 79),Z1357,Z1357⟩,⟨(R u103 Z2026 103),Z6723,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨Z2786,(R Z7769 u44 44),Z2786,Z2786⟩⟩,⟨⟨(R (R Z561 u76 76) u79 79),(R (R Z4215 u15 15) u79 79),(R (R Z561 u76 76) u79 79),(R (R Z561 u76 76) u79 79)⟩,⟨(R u93 Z1489 93),Z5698,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2222,(R Z6980 u24 24),Z2222,Z2222⟩,Z2990⟩,⟨⟨(R u84 Z971 84),Z4584,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6150,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u109 Z2409 109),Z7323,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3318⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3691,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1195,(R Z5137 u127 127),Z1195,Z1195⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6528,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u60 Z2645 60),(R Z7640 u24 24),(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨Z293,(R (R (R Z3982 u15 15) u72 72) u79 79),Z293,Z293⟩,⟨Z1392,(R (R Z5301 u15 15) u79 79),Z1392,Z1392⟩,⟨(R u103 Z2057 103),(R Z6818 u24 24),(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u103 Z2829 103),(R Z7818 u44 44),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4246 u15 15) u79 79),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1506 29),Z5803,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u106 Z2270 106),Z7054,(R u106 Z2270 106),(R u106 Z2270 106)⟩,Z3041⟩,⟨⟨(R u84 Z1028 84),(R Z4720 u127 127),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1761,(R Z6246 u24 24),Z1761,Z1761⟩,⟨(R u49 Z2490 49),(R Z7377 u44 44),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3375⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3763,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1251 u72 72),(R (R Z5220 u15 15) u79 79),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z1957,Z6578,Z1957,Z1957⟩,⟨(R u113 Z2719 113),(R (R Z7671 u24 24) u44 44),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z360,(R Z4043 u72 72),Z360,Z360⟩,⟨Z1412,(R Z5472 u127 127),Z1412,Z1412⟩,⟨(R u109 Z2128 109),Z6848,(R u109 Z2128 109),(R u109 Z2128 109)⟩,(R u128 Z2874 128)⟩,⟨⟨(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80),Z4378,(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80)⟩,⟨(R u29 Z1554 29),Z5968,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2317 109),(R Z7152 u44 44),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3105⟩,⟨⟨(R u29 Z1051 29),(R (R (R Z4779 u15 15) u72 72) u79 79),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1818,Z6368,Z1818,Z1818⟩,⟨(R u113 Z2517 113),(R Z7504 u24 24),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3594,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1133,(R Z4863 u72 72),Z1133,Z1133⟩,⟨Z1849,(R Z6452 u24 24),Z1849,Z1849⟩,⟨(R u113 Z2555 113),Z7535,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u84 Z177 84),Z3830,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1328,(R (R (R Z5246 u15 15) u79 79) u127 127),Z1328,Z1328⟩,⟨(R u103 Z2011 103),Z6656,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨Z2774,Z7733,Z2774,Z2774⟩⟩,⟨⟨Z502,(R (R Z4194 u15 15) u79 79),Z502,Z502⟩,⟨(R u29 Z1471 29),Z5596,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u106 Z2188 106),Z6949,(R u106 Z2188 106),(R u106 Z2188 106)⟩,Z2946⟩,⟨⟨Z934,Z4520,Z934,Z934⟩,⟨(R u80 Z1646 80),Z6024,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u109 Z2358 109),Z7278,(R u109 Z2358 109),(R u109 Z2358 109)⟩,(R Z3235 u64 64)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3649,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1165,(R (R Z5069 u15 15) u79 79),Z1165,Z1165⟩,⟨Z1865,(R Z6484 u24 24),Z1865,Z1865⟩,⟨(R u113 Z2604 113),(R Z7576 u24 24),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z261,Z3876,Z261,Z261⟩,⟨Z1368,(R (R Z5271 u15 15) u79 79),Z1368,Z1368⟩,⟨Z2030,(R Z6741 u44 44),Z2030,Z2030⟩,⟨Z2792,(R Z7777 u44 44),Z2792,Z2792⟩⟩,⟨⟨(R u12 Z567 12),(R (R Z4220 u15 15) u79 79),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u93 Z1493 93),Z5723,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2229,Z6987,Z2229,Z2229⟩,Z2999⟩,⟨⟨(R u84 Z1016 84),Z4600,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R Z1734 u42 42),(R Z6188 u24 24),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R (R Z2456 u44 44) u64 64),(R (R Z7336 u24 24) u44 44),(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,Z3327⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3721,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1199,Z5148,Z1199,Z1199⟩,⟨Z1937,Z6540,Z1937,Z1937⟩,⟨(R u84 Z2664 84),(R (R Z7645 u24 24) u44 44),(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨(R Z297 u72 72),(R Z3998 u72 72),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1400,(R (R (R Z5306 u15 15) u79 79) u127 127),Z1400,Z1400⟩,⟨(R u103 Z2062 103),(R (R Z6822 u24 24) u44 44),(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨Z2841,(R Z7830 u44 44),Z2841,Z2841⟩⟩,⟨⟨(R Z695 u16 16),(R (R (R Z4251 u15 15) u79 79) u127 127),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1510 29),Z5809,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2297 45),Z7086,(R u45 Z2297 45),(R u45 Z2297 45)⟩,(R (R Z3048 u124 124) u127 127)⟩,⟨⟨(R u84 Z1032 84),(R Z4757 u72 72),(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1789,Z6256,Z1789,Z1789⟩,⟨(R u49 Z2505 49),Z7490,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3395⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3771,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1278,(R (R Z5224 u15 15) u79 79),Z1278,Z1278⟩,⟨Z1965,Z6596,Z1965,Z1965⟩,⟨Z2737,(R Z7679 u24 24),Z2737,Z2737⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R (R Z4123 u15 15) u79 79),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R u60 Z1417 60),Z5499,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u106 Z2170 106),Z6857,(R u106 Z2170 106),(R u106 Z2170 106)⟩,Z2878⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4426,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1566 29),(R Z5984 u24 24),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2321 109),(R Z7181 u44 44),(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R u93 Z1077 93),(R Z4799 u72 72),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1824,Z6384,Z1824,Z1824⟩,⟨Z2522,(R Z7508 u24 24),Z2522,Z2522⟩,Z3501⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3616,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1138,(R (R Z4875 u72 72) u127 127),Z1138,Z1138⟩,⟨Z1853,(R Z6460 u24 24),Z1853,Z1853⟩,⟨Z2574,Z7540,Z2574,Z2574⟩⟩,⟨⟨(R u1 Z195 1),Z3856,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1343,(R (R Z5252 u15 15) u79 79),Z1343,Z1343⟩,⟨(R u103 Z2016 103),Z6674,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2778,Z7742,Z2778,Z2778⟩⟩,⟨⟨(R Z506 u76 76),(R (R Z4200 u15 15) u79 79),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u29 Z1477 29),Z5612,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R Z2211 u44 44),Z6955,(R Z2211 u44 44),(R Z2211 u44 44)⟩,(R u60 Z2959 60)⟩,⟨⟨(R Z958 u20 20),Z4548,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u128 (R u80 Z1651 80) 128),(R Z6056 u24 24),(R u128 (R u80 Z1651 80) 128),(R u128 (R u80 Z1651 80) 128)⟩,⟨(R u109 (R u106 Z2362 106) 109),Z7309,(R u109 (R u106 Z2362 106) 109),(R u109 (R u106 Z2362 106) 109)⟩,(R u128 Z3310 128)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3656,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1180,Z5091,Z1180,Z1180⟩,⟨Z1869,Z6500,Z1869,Z1869⟩,⟨(R u113 Z2614 113),Z7625,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z269,Z3880,Z269,Z269⟩,⟨Z1378,(R (R (R Z5276 u15 15) u79 79) u127 127),Z1378,Z1378⟩,⟨Z2044,(R Z6772 u44 44),Z2044,Z2044⟩,⟨Z2805,(R Z7797 u44 44),Z2805,Z2805⟩⟩,⟨⟨(R (R (R u12 Z587 12) u16 16) u44 44),(R (R Z4232 u15 15) u79 79),(R (R (R u12 Z587 12) u16 16) u44 44),(R (R (R u12 Z587 12) u16 16) u44 44)⟩,⟨(R u93 Z1497 93),Z5757,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2235,(R Z7009 u44 44),Z2235,Z2235⟩,(R u60 Z3005 60)⟩,⟨⟨(R u84 Z1020 84),Z4616,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u106 Z1749 106),Z6200,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),Z7345,(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,Z3335⟩⟩,⟨⟨⟨Z87,Z3735,Z87,Z87⟩,⟨Z1231,(R (R Z5209 u15 15) u79 79),Z1231,Z1231⟩,⟨Z1946,Z6548,Z1946,Z1946⟩,⟨(R u84 Z2673 84),(R Z7661 u24 24),(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨Z306,(R Z4011 u72 72),Z306,Z306⟩,⟨Z1404,Z5418,Z1404,Z1404⟩,⟨Z2070,(R Z6832 u44 44),Z2070,Z2070⟩,⟨(R (R Z2864 u24 24) u64 64),Z7844,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R u80 Z711 80),Z4332,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u93 Z1530 93),Z5864,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2302 45),Z7093,(R u45 Z2302 45),(R u45 Z2302 45)⟩,(R u60 Z3054 60)⟩,⟨⟨(R u84 Z1036 84),(R (R (R Z4769 u15 15) u72 72) u79 79),(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨(R u103 Z1798 103),Z6272,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2509 113),(R Z7494 u44 44),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3451⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3794,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u93 Z1292 93),(R (R Z5230 u15 15) u79 79),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1969,Z6608,Z1969,Z1969⟩,⟨Z2749,Z7692,Z2749,Z2749⟩⟩,⟨⟨(R u65 Z434 65),Z4146,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u12 Z1425 12),Z5526,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u106 Z2175 106),(R Z6865 u44 44),(R u106 Z2175 106),(R u106 Z2175 106)⟩,(R u128 Z2884 128)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4456,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1590 93),Z5994,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2325 109),Z7206,(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R Z3179 u64 64)⟩,⟨⟨Z1095,(R (R Z4812 u72 72) u127 127),Z1095,Z1095⟩,⟨Z1831,(R Z6402 u24 24),Z1831,Z1831⟩,⟨(R u49 Z2526 49),Z7513,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3527⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3620,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1143,(R (R Z5058 u15 15) u79 79),Z1143,Z1143⟩,⟨Z1857,(R (R Z6468 u24 24) u44 44),Z1857,Z1857⟩,⟨(R u49 Z2579 49),(R Z7547 u44 44),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3861,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1353,(R (R (R Z5257 u15 15) u79 79) u127 127),Z1353,Z1353⟩,⟨(R u103 Z2022 103),Z6692,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2782,(R Z7749 u44 44),Z2782,Z2782⟩⟩,⟨⟨Z554,(R (R Z4207 u15 15) u79 79),Z554,Z554⟩,⟨(R u93 Z1485 93),(R Z5662 u127 127),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2217,(R Z6974 u24 24),Z2217,Z2217⟩,(R u106 Z2978 106)⟩,⟨⟨(R u84 Z967 84),Z4568,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6122 u24 24),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2382,(R Z7313 u44 44),Z2382,Z2382⟩,(R u128 (R Z3314 u127 127) 128)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3674,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1190,(R Z5114 u127 127),Z1190,Z1190⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6514,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2626,(R (R Z7636 u24 24) u44 44),Z2626,Z2626⟩⟩,⟨⟨Z283,Z3884,Z283,Z283⟩,⟨Z1384,(R (R Z5283 u15 15) u79 79),Z1384,Z1384⟩,⟨Z2048,(R Z6806 u24 24),Z2048,Z2048⟩,⟨Z2817,(R Z7801 u44 44),Z2817,Z2817⟩⟩,⟨⟨Z618,(R (R Z4237 u15 15) u79 79),Z618,Z618⟩,⟨(R u29 Z1502 29),Z5784,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2239,(R Z7019 u44 44),Z2239,Z2239⟩,Z3011⟩,⟨⟨(R u84 Z1024 84),Z4686,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R u106 Z1753 106),Z6214,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u128 Z2478 128),(R Z7363 u44 44),(R u128 Z2478 128),(R u128 Z2478 128)⟩,Z3352⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3759,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u84 Z1238 84),(R (R Z5213 u15 15) u79 79),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z1950,Z6564,Z1950,Z1950⟩,⟨Z2705,(R Z7665 u24 24),Z2705,Z2705⟩⟩,⟨⟨(R u103 Z345 103),(R Z4030 u72 72),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1408,Z5434,Z1408,Z1408⟩,⟨(R u109 (R u106 Z2115 106) 109),Z6840,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,(R u128 Z2868 128)⟩,⟨⟨(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80),Z4350,(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80)⟩,⟨(R u93 Z1534 93),Z5938,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2313 109),Z7120,(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R (R u60 Z3074 60) u64 64)⟩,⟨⟨(R u84 Z1040 84),(R (R (R Z4773 u15 15) u72 72) u79 79),(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨(R u103 Z1808 103),(R Z6354 u24 24),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2513 113),Z7499,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3458⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3810,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1307,(R (R Z5235 u15 15) u79 79),Z1307,Z1307⟩,⟨Z1975,Z6624,Z1975,Z1975⟩,⟨Z2757,Z7706,Z2757,Z2757⟩⟩,⟨⟨(R u65 Z452 65),Z4154,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1440,Z5542,Z1440,Z1440⟩,⟨(R u106 Z2179 106),Z6876,(R u106 Z2179 106),(R u106 Z2179 106)⟩,Z2893⟩,⟨⟨(R u84 Z920 84),Z4476,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R (R Z1628 u24 24) u64 64),(R Z6002 u44 44),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u45 Z2331 45),(R Z7230 u24 24),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3183⟩,⟨⟨(R Z1118 u24 24),(R Z4829 u72 72),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R Z1840 u44 44),Z6416,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u49 Z2531 49),Z7517,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3540⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31834 ok31834)
