import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def s38772 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457325) (lf 127555160834096) (lf 57349)) (node (lf 303139) (lf 900827140743299136) (lf 303139) (lf 303139)) (node (lf 12819226783) (lf 1130537656016338952) (lf 12819226783) (lf 12819226783)) (node (lf 6510338079) (lf 1130534364192292972) (lf 6510338079) (lf 6510338079))) (node (node (lf 13356032135) (lf 3490145) (lf 1153012775078117412) (lf 13356032135)) (node (lf 11745452171) (lf 7084369463003828371480) (lf 11745452171) (lf 11745452171)) (node (lf 57730333745221) (lf 1130512368053829652) (lf 57730333745221) (lf 57730333745221)) (node (lf 15638241477) (lf 8560172030501967134728) (lf 15638241477) (lf 15638241477))) (node (node (lf 1225023082331209736) (lf 864774695835664408) (lf 1153030368069730352) (lf 1225023082331209736)) (node (lf 4362477613) (lf 7895981169550786134046) (lf 4362477613) (lf 4362477613)) (node (lf 130856783577230) (lf 747687708499165220) (lf 130856783577230) (lf 130856783577230)) (node (lf 7315726385) (lf 82472901722126) (lf 7315726385) (lf 7315726385))) (node (node (lf 118209782210711) (lf 783720904101576748) (lf 1153052360986968152) (lf 118209782210711)) (node (lf 31339772813337) (lf 8265006131814288850990) (lf 31339772813337) (lf 31339772813337)) (node (lf 119311441649815) (lf 138003205521464) (lf 119311441649815) (lf 119311441649815)) (node (lf 210014640652350) (lf 10066788374) (lf 210014640652350) (lf 210014640652350)))) (node (node (node (lf 1597575) (lf 3506491) (lf 108864805060676) (lf 1597575)) (node (lf 11611185285) (lf 963880277192015939) (lf 11611185285) (lf 11611185285)) (node (lf 140750441906352) (lf 972862741059141644) (lf 140750441906352) (lf 140750441906352)) (node (lf 123710025179345) (lf 78074452492296) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 1138699) (lf 3408241) (lf 9002893903664964468772) (lf 1138699)) (node (lf 130304007577771) (lf 6641539521041959993372) (lf 130304007577771) (lf 130304007577771)) (node (lf 128107132035271) (lf 85222217941014) (lf 128107132035271) (lf 128107132035271)) (node (lf 7449927719) (lf 8707836055084459556872) (lf 7449927719) (lf 7449927719))) (node (node (lf 29139004465157) (lf 783715955829489692) (lf 1153052358302613552) (lf 29139004465157)) (node (lf 16308920467) (lf 7379562407478526738462) (lf 16308920467) (lf 16308920467)) (node (lf 16309215443) (lf 1130537657895387172) (lf 16309215443) (lf 16309215443)) (node (lf 2007157) (lf 17181032462) (lf 2007157) (lf 2007157))) (node (node (lf 48929945329673) (lf 963864884029186092) (lf 48929945329673) (lf 48929945329673)) (node (lf 1548467) (lf 8265096207105371308084) (lf 1548467) (lf 1548467)) (node (lf 48934106603545) (lf 972885282054144068) (lf 48934106603545) (lf 48934106603545)) (node (lf 3416479) (lf 9002749780780306956310) (lf 3416479) (lf 3416479)))) (node (node (node (lf 4630683653) (lf 3211591) (lf 118761215164496) (lf 4630683653)) (node (lf 88859811120685952352403462) (lf 7379400274593406222360) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 15369674949) (lf 1130494775464869902) (lf 15369674949) (lf 15369674949)) (node (lf 827427) (lf 7674521149379438624776) (lf 827427) (lf 827427))) (node (node (lf 10537246853) (lf 3375485) (lf 9076861023945032040484) (lf 10537246853)) (node (lf 26941189349415) (lf 6715398554930970476572) (lf 26941189349415) (lf 26941189349415)) (node (lf 8560262138234951729288) (lf 11141341222) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1621353597059760200) (lf 1153003977374351372) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 117110136348821) (lf 963859940924637212) (lf 7969885260326791331908) (lf 117110136348821)) (node (lf 103915996881045) (lf 6715425585324827770924) (lf 103915996881045) (lf 103915996881045)) (node (lf 134704470319301) (lf 1130533259983028262) (lf 134704470319301) (lf 134704470319301)) (node (lf 7986667575) (lf 1153029266276384782) (lf 7986667575) (lf 7986667575))) (node (node (lf 237595) (lf 1008901984982138926) (lf 237595) (lf 237595)) (node (lf 4362575925) (lf 8265105225299742343240) (lf 4362575925) (lf 4362575925)) (node (lf 119311441666201) (lf 1130531063107223622) (lf 119311441666201) (lf 119311441666201)) (node (lf 3277077) (lf 1153040261929697302) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4764803079) (lf 3359063) (lf 134156257230956) (lf 4764803079)) (node (lf 15637717129) (lf 7084324427007554584600) (lf 15637717129) (lf 15637717129)) (node (lf 14430036103) (lf 1130538755930636302) (lf 14430036103) (lf 14430036103)) (node (lf 1925283) (lf 17180983304) (lf 1925283) (lf 1925283))) (node (node (lf 11745353871) (lf 734172511369134104) (lf 936845484885475376) (lf 11745353871)) (node (lf 131403519221903) (lf 7379562406379015110684) (lf 131403519221903) (lf 131403519221903)) (node (lf 129756332327052) (lf 14496784472) (lf 129756332327052) (lf 129756332327052)) (node (lf 15906676909) (lf 1153011673955860492) (lf 15906676909) (lf 15906676909))) (node (node (lf 84023517438318590189256710) (lf 878301993499017246) (lf 8560226107782356140102) (lf 84023517438318590189256710)) (node (lf 65424633258007) (lf 8265096202707324796972) (lf 65424633258007) (lf 65424633258007)) (node (lf 1761367) (lf 1130531061630828592) (lf 1761367) (lf 1761367)) (node (lf 16443580633) (lf 127553281785876) (lf 16443580633) (lf 16443580633))) (node (node (lf 8117414155484147122316) (lf 1008905279020490804) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1564735) (lf 1130500272620437512) (lf 1564735) (lf 1564735)) (node (lf 1810587) (lf 140751448268880) (lf 1810587) (lf 1810587)) (node (lf 3490079) (lf 96768163708966) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 548871) (lf 3391797) (lf 135251742343216) (lf 548871)) (node (lf 1351843) (lf 963875879145439267) (lf 1351843) (lf 1351843)) (node (lf 11806208975238779568176) (lf 698136016963354636) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15101321431) (lf 1130538762373087342) (lf 15101321431) (lf 15101321431))) (node (node (lf 4899020807) (lf 3195235) (lf 882795691481956388) (lf 4899020807)) (node (lf 24741897609229) (lf 8264961083723387158552) (lf 24741897609229) (lf 24741897609229)) (node (lf 48933703852041) (lf 1130531059751780372) (lf 48933703852041) (lf 48933703852041)) (node (lf 15906676901) (lf 1153029265873731592) (lf 15906676901) (lf 15906676901))) (node (node (lf 14161191059) (lf 900827138058944536) (lf 8781587024572645507120) (lf 14161191059)) (node (lf 11879702701) (lf 7084333437505344225310) (lf 11879702701) (lf 11879702701)) (node (lf 6510223433) (lf 90170355810340) (lf 6510223433) (lf 6510223433)) (node (lf 1657385143260282928) (lf 91268994875406) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 7896026205551489900690) (lf 810742495423397932) (lf 1153052362329145452) (lf 7896026205551489900690)) (node (lf 1405154423445291032) (lf 8265105211006091182126) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 135804116164759) (lf 134150821412920) (lf 135804116164759) (lf 135804116164759)) (node (lf 17248821441) (lf 118757322850326) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 1335443) (lf 3408193) (lf 130855037943876) (lf 1335443)) (node (lf 15369281669) (lf 963886879429279828) (lf 15369281669) (lf 15369281669)) (node (lf 680003) (lf 1130533258238197772) (lf 680003) (lf 680003)) (node (lf 141302345474265) (lf 81372987424776) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 11476787339) (lf 3195253) (lf 8560181053094384680996) (lf 11476787339)) (node (lf 130304007577765) (lf 7822131141761518780444) (lf 130304007577765) (lf 130304007577765)) (node (lf 128106595147913) (lf 936833944711200790) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040927463) (lf 1153049057083326472) (lf 16040927463) (lf 16040927463))) (node (node (lf 99516071190675) (lf 810733699330375708) (lf 1044942872669356088) (lf 99516071190675)) (node (lf 31339638579221) (lf 7822320294045380313118) (lf 31339638579221) (lf 31339638579221)) (node (lf 64327135158293) (lf 792724804284579878) (lf 64327135158293) (lf 64327135158293)) (node (lf 7852433461) (lf 7231862345302922264590) (lf 7852433461) (lf 7852433461))) (node (node (lf 10330573028832560988180) (lf 1008913530458210348) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1564851) (lf 7896071254737473241142) (lf 1564851) (lf 1564851)) (node (lf 53332287332425) (lf 1130533261996294212) (lf 53332287332425) (lf 53332287332425)) (node (lf 3547567) (lf 7305658333195195957270) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11074084997) (lf 3375433) (lf 135253889826896) (lf 11074084997)) (node (lf 15503646887) (lf 6346391613663047041048) (lf 15503646887) (lf 15503646887)) (node (lf 1630279) (lf 882790748645785614) (lf 1630279) (lf 1630279)) (node (lf 106994141370981130044981282) (lf 91268592222216) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 1171471) (lf 3473789) (lf 9076590809066900946982) (lf 1171471)) (node (lf 25841409253391) (lf 7895990175650529263644) (lf 25841409253391) (lf 25841409253391)) (node (lf 14832771269) (lf 16845766704) (lf 14832771269) (lf 14832771269)) (node (lf 1925227) (lf 9395699724) (lf 1925227) (lf 1925227))) (node (node (lf 7822230220957885309074) (lf 1008892084880957468) (lf 1153030369411907652) (lf 7822230220957885309074)) (node (lf 1098981675319574692) (lf 7896017206044386557996) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 134704738771141) (lf 1130538757541249062) (lf 134704738771141) (lf 134704738771141)) (node (lf 16577781975) (lf 1153055654555844622) (lf 16577781975) (lf 16577781975))) (node (node (lf 1269907) (lf 819754092724666420) (lf 1269907) (lf 1269907)) (node (lf 4094074925) (lf 698136016694919176) (lf 4094074925) (lf 4094074925)) (node (lf 119311307448473) (lf 1130538759688732742) (lf 119311307448473) (lf 119311307448473)) (node (lf 3408153) (lf 96768029491236) (lf 3408153) (lf 3408153)))) (node (node (node (lf 2617434119) (lf 3178841) (lf 17181818990) (lf 2617434119)) (node (lf 127554490237064) (lf 8264916047727113371672) (lf 127554490237064) (lf 127554490237064)) (node (lf 48933166964805) (lf 1130485979774369812) (lf 48933166964805) (lf 48933166964805)) (node (lf 1876069) (lf 7231916385199915925512) (lf 1876069) (lf 1876069))) (node (node (lf 5435940877) (lf 774702701744513048) (lf 1071953475719856176) (lf 5435940877)) (node (lf 8781505959783715651750) (lf 7822320292945868685340) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 16040730823) (lf 16846225512) (lf 16040730823) (lf 16040730823)) (node (lf 909415) (lf 8781442889593360089100) (lf 909415) (lf 909415))) (node (node (lf 118207768879251) (lf 900809546275553310) (lf 9002983994349209714758) (lf 118207768879251)) (node (lf 93696104730989123407855638) (lf 7379508373079091216430) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 65426781003799) (lf 1071953478740197424) (lf 65426781003799) (lf 65426781003799)) (node (lf 135256306680024) (lf 738671706507608084) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 10551960982613777399830) (lf 878307492667850806) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 532543) (lf 1130511267736879112) (lf 532543) (lf 532543)) (node (lf 2056403) (lf 1130533263338471512) (lf 2056403) (lf 2056403)) (node (lf 3260709) (lf 114360350015526) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1106053) (lf 3424567) (lf 13959299128) (lf 1106053)) (node (lf 1351717) (lf 1008911876090232867) (lf 1351717) (lf 1351717)) (node (lf 1441187618913452080) (lf 738675560435449868) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 14967038111) (lf 140754334679156) (lf 14967038111) (lf 14967038111))) (node (node (lf 10268778631) (lf 3342691) (lf 1062939679261130788) (lf 10268778631)) (node (lf 59926672416781) (lf 8265006119719660945432) (lf 59926672416781) (lf 59926672416781)) (node (lf 99135164195684672269221896) (lf 1130538756333289492) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 9003074085041038983332) (lf 8707754990291166740488) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 1220629) (lf 963853888912908312) (lf 8707836077074692112432) (lf 1220629)) (node (lf 105564995961004) (lf 8264925058224903012382) (lf 105564995961004) (lf 105564995961004)) (node (lf 1843409) (lf 891802896575283236) (lf 1843409) (lf 1843409)) (node (lf 7986913395) (lf 108861181181966) (lf 7986913395) (lf 7986913395))) (node (node (lf 1253401) (lf 878307491996762156) (lf 1253401) (lf 1253401)) (node (lf 499755) (lf 8264961099116549947444) (lf 499755) (lf 499755)) (node (lf 8191327264458147414166) (lf 17181139000) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3219847) (lf 6125057705276382412822) (lf 3219847) (lf 3219847)))) (node (node (node (lf 872488965) (lf 3522881) (lf 114362497499206) (lf 872488965)) (node (lf 8412526040113556504708) (lf 1008922871206674499) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1613893) (lf 140747891376140) (lf 1613893) (lf 1613893)) (node (lf 1013431976714764496) (lf 7305577260705321746440) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 1946263557) (lf 3162487) (lf 8707836070477622345764) (lf 1946263557)) (node (lf 130303739076749) (lf 6641602571436743295004) (lf 130303739076749) (lf 130303739076749)) (node (lf 128107668906181) (lf 1130534358420930582) (lf 128107668906181) (lf 128107668906181)) (node (lf 16577847527) (lf 1153056753664835592) (lf 16577847527) (lf 16577847527))) (node (node (lf 86321931657349) (lf 864780749122306076) (lf 1071971067906097208) (lf 86321931657349)) (node (lf 31339638464533) (lf 8265096195010743402526) (lf 31339638464533) (lf 31339638464533)) (node (lf 64327135043605) (lf 882796796832153638) (lf 64327135043605) (lf 64327135043605)) (node (lf 16443547861) (lf 8781388847497343172622) (lf 16443547861) (lf 16443547861))) (node (node (lf 119307280507017) (lf 864786790463569966) (lf 119307280507017) (lf 119307280507017)) (node (lf 1466539) (lf 8265105215404137693238) (lf 1466539) (lf 1466539)) (node (lf 12691760790363645214744) (lf 1130538759554515012) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3293449) (lf 9076590800270807924758) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13221601413) (lf 3244363) (lf 130856380121176) (lf 13221601413)) (node (lf 11879637157) (lf 7084261376612771282968) (lf 11879637157) (lf 11879637157)) (node (lf 12027664485213765386246) (lf 1130517865209397262) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1876163) (lf 108860778528776) (lf 1876163) (lf 1876163))) (node (node (lf 3154370575) (lf 3383707) (lf 140748628885542) (lf 3154370575)) (node (lf 91277957943850287122169894) (lf 7822230220953321111580) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14832771213) (lf 13154607172) (lf 14832771213) (lf 14832771213)) (node (lf 16040960235) (lf 118756651761676) (lf 16040960235) (lf 16040960235))) (node (node (lf 1237015) (lf 774706001822973982) (lf 1153035866970128452) (lf 1237015)) (node (lf 1499191) (lf 7896026213243641315372) (lf 1499191) (lf 1499191)) (node (lf 121510330671253) (lf 882802294390292528) (lf 121510330671253) (lf 121510330671253)) (node (lf 17249001717) (lf 90169885884436) (lf 17249001717) (lf 17249001717))) (node (node (lf 1279055281468424204) (lf 900818892459933748) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 499757) (lf 1130485978969063432) (lf 499757) (lf 499757)) (node (lf 14564270233) (lf 1044949473161969744) (lf 14564270233) (lf 14564270233)) (node (lf 3440925) (lf 114360215797796) (lf 3440925) (lf 3440925)))) (node (node (node (lf 10134560903) (lf 3440987) (lf 747687701855387684) (lf 10134560903)) (node (lf 3154485291) (lf 7379481339386699038744) (lf 3154485291) (lf 3154485291)) (node (lf 57729796874311) (lf 1130493676355878932) (lf 57729796874311) (lf 57729796874311)) (node (lf 7047258149) (lf 1153018270757289992) (lf 7047258149) (lf 7047258149))) (node (node (lf 3288440841) (lf 783709901133471768) (lf 7674728336952530599984) (lf 3288440841)) (node (lf 8781505959233624260750) (lf 8265096193911231774748) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16040730767) (lf 16846274670) (lf 16040730767) (lf 16040730767)) (node (lf 131407344877742) (lf 1153030365653811212) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 100615582834823) (lf 954849988058832926) (lf 8560262142076933308496) (lf 100615582834823)) (node (lf 135801968320663) (lf 7084369475098456277038) (lf 135801968320663) (lf 135801968320663)) (node (lf 103367511432038939215151126) (lf 1130538758212337712) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2056427) (lf 9002803822876323872788) (lf 2056427) (lf 2056427))) (node (node (lf 122606218043535) (lf 954863187500105782) (lf 122606218043535) (lf 122606218043535)) (node (lf 4228243487) (lf 1130517864806744072) (lf 4228243487) (lf 4228243487)) (node (lf 1843421) (lf 140751985139800) (lf 1843421) (lf 1843421)) (node (lf 3211559) (lf 134151559610406) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1597573) (lf 3277113) (lf 15972810808) (lf 1597573)) (node (lf 10773348923200854310916) (lf 954873083104755784) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1153027620231151792) (lf 137998104985612) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1585320401457315920) (lf 6493884492663606050824) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 110511187370117) (lf 3309929) (lf 140748494667812) (lf 110511187370117)) (node (lf 90673421184014633310388236) (lf 8265096191712208519192) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 119310502125765) (lf 16845553686) (lf 119310502125765) (lf 119310502125765)) (node (lf 7047274567) (lf 8560226073697495678984) (lf 7047274567) (lf 7047274567))) (node (node (lf 15944596496389) (lf 711654507528044572) (lf 8781713125362212110384) (lf 15944596496389)) (node (lf 12148170899) (lf 8264952079822667284510) (lf 12148170899) (lf 12148170899)) (node (lf 102158438002440724053245970) (lf 1044925283906158628) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16577880275) (lf 129751902421006) (lf 16577880275) (lf 16577880275))) (node (node (lf 31337759301641) (lf 954857684640038947) (lf 31337759301641) (lf 31337759301641)) (node (lf 516123) (lf 8265006135112823734324) (lf 516123) (lf 516123)) (node (lf 9076798001593970114710) (lf 1130512371275055172) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3293443) (lf 7969732112650693017622) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1409392645) (lf 3260741) (lf 130855172161606) (lf 1409392645)) (node (lf 10846928735012479320070) (lf 6346382606463792283672) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 11953940565910645915652) (lf 16845488142) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1153045214430691536) (lf 82472499068936) (lf 1153045214430691536) (lf 1153045214430691536))) (node (node (lf 95118293049483) (lf 3342711) (lf 9003056033251550101540) (lf 95118293049483)) (node (lf 8707709976289488486540) (lf 7822194192156302082076) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 128107132035209) (lf 140754333909014) (lf 128107132035209) (lf 128107132035209)) (node (lf 16577781927) (lf 1152999579327774732) (lf 16577781927) (lf 16577781927))) (node (node (lf 117108257235077) (lf 900805692213452828) (lf 140753326932024) (lf 117108257235077)) (node (lf 93089501971846011145191444) (lf 7084333445201925619756) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 12544308434414017740820) (lf 936839992360697894) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2023543) (lf 1153012773601722382) (lf 2023543) (lf 2023543))) (node (node (lf 118757524684948) (lf 954858789453594670) (lf 118757524684948) (lf 118757524684948)) (node (lf 2056363) (lf 7896161332227578953792) (lf 2056363) (lf 2056363)) (node (lf 14564384981) (lf 972886377069330459) (lf 14564384981) (lf 14564384981)) (node (lf 3408145) (lf 1153029266813255702) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1105927) (lf 3375445) (lf 130857453863016) (lf 1105927)) (node (lf 15637815463) (lf 8264852997332330070040) (lf 15637815463) (lf 15637815463)) (node (lf 14430052551) (lf 1062934733740933134) (lf 14430052551) (lf 14430052551)) (node (lf 1892547) (lf 129751499767816) (lf 1892547) (lf 1892547))) (node (node (lf 11745222795) (lf 3506559) (lf 1153040263003439142) (lf 11745222795)) (node (lf 97318524510351) (lf 7379517370382741323804) (lf 97318524510351) (lf 97318524510351)) (node (lf 15906414733) (lf 16845946950) (lf 15906414733) (lf 15906414733)) (node (lf 893035) (lf 135249326424076) (lf 893035) (lf 893035))) (node (node (lf 47832447000599) (lf 810737553727979550) (lf 1153040265016705092) (lf 47832447000599)) (node (lf 31339772698647) (lf 7896071249239915102252) (lf 31339772698647) (lf 31339772698647)) (node (lf 9003002018649834406036) (lf 936845489918836784) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 17249001689) (lf 107762072190996) (lf 17249001689) (lf 17249001689))) (node (node (lf 846763051944411276) (lf 954862082686738484) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12953559197) (lf 738675560167014408) (lf 12953559197) (lf 12953559197)) (node (lf 1558297153620230170) (lf 1130534362313244752) (lf 1558297153620230170) (lf 1558297153620230170)) (node (lf 3359007) (lf 130852890460196) (lf 3359007) (lf 3359007)))) (node (node (node (lf 11208351879) (lf 3375457) (lf 8560036937906308562980) (lf 11208351879)) (node (lf 90068884478223274941366282) (lf 7084360455804573614104) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 57729259986953) (lf 1130500273425743892) (lf 57729259986953) (lf 57729259986953)) (node (lf 7852564517) (lf 140746615619592) (lf 7852564517) (lf 7852564517))) (node (node (lf 1225005487863463944) (lf 810731500307120152) (lf 1153029268558086192) (lf 1225005487863463944)) (node (lf 3288719405) (lf 6715389548831227346974) (lf 3288719405) (lf 3288719405)) (node (lf 16040845455) (lf 16846340214) (lf 16040845455) (lf 16040845455)) (node (lf 7449944145) (lf 1153055654421626892) (lf 7449944145) (lf 7449944145))) (node (node (lf 118208171532435) (lf 1008895937332641822) (lf 9076843033735778336848) (lf 118208171532435)) (node (lf 1107986125593821334) (lf 8264961095818015064110) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 119311441748119) (lf 138001863180344) (lf 119311441748119) (lf 119311441748119)) (node (lf 25502318652) (lf 1153040261795479572) (lf 25502318652) (lf 25502318652))) (node (node (lf 999903581552459926) (lf 1008906383028650038) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12953575599) (lf 1130533257969762312) (lf 12953575599) (lf 12953575599)) (node (lf 1810589) (lf 1130537662458789992) (lf 1810589) (lf 1810589)) (node (lf 3244331) (lf 107763951239216) (lf 3244331) (lf 3244331)))))) (node (node (node (node (node (lf 155653) (lf 3359023) (lf 129754184122416) (lf 155653)) (node (lf 319523) (lf 954868685058244672) (lf 319523) (lf 319523)) (node (lf 864796144030826654) (lf 1130538755527983112) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 778327) (lf 1130537662727225452) (lf 778327) (lf 778327))) (node (node (lf 7305658333200028598407) (lf 3514795) (lf 792723698129174564) (lf 7305658333200028598407)) (node (lf 15772016811) (lf 7379517368183718068248) (lf 15772016811) (lf 15772016811)) (node (lf 48933166948361) (lf 936833944576983060) (lf 48933166948361) (lf 48933166948361)) (node (lf 15638241445) (lf 8707745983091911983112) (lf 15638241445) (lf 15638241445))) (node (node (lf 1543675923) (lf 878307490654584856) (lf 7969930285327948841008) (lf 1543675923)) (node (lf 4362477613) (lf 8264916051025648255006) (lf 4362477613) (lf 4362477613)) (node (lf 130856783495310) (lf 1130494776941264932) (lf 130856783495310) (lf 130856783495310)) (node (lf 7315529777) (lf 6051207674188580175886) (lf 7315529777) (lf 7315529777))) (node (node (lf 118209782145159) (lf 878297596391964716) (lf 1153055659521900632) (lf 118209782145159)) (node (lf 35737953558553) (lf 7822320302841473335342) (lf 35737953558553) (lf 35737953558553)) (node (lf 135804250415255) (lf 138004279394360) (lf 135804250415255) (lf 135804250415255)) (node (lf 210014640521278) (lf 107762206408726) (lf 210014640521278) (lf 210014640521278)))) (node (node (node (lf 1204363) (lf 3522875) (lf 114362363281476) (lf 1204363)) (node (lf 15369347237) (lf 963880284506996808) (lf 15369347237) (lf 15369347237)) (node (lf 565315) (lf 1130522263121756172) (lf 565315) (lf 565315)) (node (lf 141302345490649) (lf 6493893499862860808200) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 1006739467) (lf 3457393) (lf 9076680879959936892964) (lf 1006739467)) (node (lf 130303739125925) (lf 6715326497336932417564) (lf 130303739125925) (lf 130303739125925)) (node (lf 114912455614601) (lf 137998776074262) (lf 114912455614601) (lf 114912455614601)) (node (lf 7986798663) (lf 9002983960264349253640) (lf 7986798663) (lf 7986798663))) (node (node (lf 46732801187861) (lf 783712101566103580) (lf 1153055656837546032) (lf 46732801187861)) (node (lf 8929043885775664726162) (lf 7822284265248361283614) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 14430134419) (lf 1130538757407031332) (lf 14430134419) (lf 14430134419)) (node (lf 7852679253) (lf 6125057700878335901710) (lf 7852679253) (lf 7852679253))) (node (node (lf 48932092846101) (lf 1008900880973791267) (lf 48932092846101) (lf 48932092846101)) (node (lf 1548459) (lf 8265105214304626065460) (lf 1548459) (lf 1548459)) (node (lf 53332287348809) (lf 1130522266879852612) (lf 53332287348809) (lf 53332287348809)) (node (lf 3449251) (lf 9076536757075279380502) (lf 3449251) (lf 3449251)))) (node (node (node (lf 4630814725) (lf 3260743) (lf 127557308317776) (lf 4630814725)) (node (lf 12282355879) (lf 7822122132363240767512) (lf 12282355879) (lf 12282355879)) (node (lf 14295801989) (lf 792718756098211854) (lf 14295801989) (lf 14295801989)) (node (lf 942183) (lf 8559964864919107715080) (lf 942183) (lf 942183))) (node (node (lf 11610988677) (lf 3391869) (lf 1153051257985663012) (lf 11610988677)) (node (lf 26941189316623) (lf 7084333436405832597532) (lf 26941189316623) (lf 26941189316623)) (node (lf 8560262142083443769480) (lf 16845684774) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1908967) (lf 90169349013516) (lf 1908967) (lf 1908967))) (node (node (lf 117110136283269) (lf 963856087936163868) (lf 8560181070686570725444) (lf 117110136283269)) (node (lf 134702859460757) (lf 7084360466799689891884) (lf 134702859460757) (lf 134702859460757)) (node (lf 117112149942421) (lf 1071947981182058534) (lf 117112149942421) (lf 117112149942421)) (node (lf 13798700558169410289718) (lf 1153035863346249742) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 253979) (lf 1008901980485607470) (lf 253979) (lf 253979)) (node (lf 4362575917) (lf 8265105231896812109908) (lf 4362575917) (lf 4362575917)) (node (lf 14564384921) (lf 1130533262130511942) (lf 14564384921) (lf 14564384921)) (node (lf 3162391) (lf 1153055655092715542) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1543626759) (lf 3408215) (lf 135255768875116) (lf 1543626759)) (node (lf 15637815433) (lf 7379472332187444281368) (lf 15637815433) (lf 15637815433)) (node (lf 8486466154191170060422) (lf 140747891392526) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1990851) (lf 1153011673687425032) (lf 1990851) (lf 1990851))) (node (node (lf 783713206178758790) (lf 702645109250031640) (lf 972874282441310256) (lf 783713206178758790)) (node (lf 131403384938639) (lf 7822284264148849655836) (lf 131403384938639) (lf 131403384938639)) (node (lf 129757137731724) (lf 16846094424) (lf 129757137731724) (lf 129757137731724)) (node (lf 130307833233580) (lf 1153012773467504652) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 84023517546404981246148614) (lf 864780749256523806) (lf 1153035867104346182) (lf 84023517546404981246148614)) (node (lf 65424633159703) (lf 8265105209906579554348) (lf 65424633159703) (lf 65424633159703)) (node (lf 65426915254343) (lf 1062946276330831899) (lf 65426915254343) (lf 65426915254343)) (node (lf 17248887001) (lf 134150351650836) (lf 17248887001) (lf 17248887001))) (node (node (lf 1302559) (lf 1008913530995081268) (lf 1302559) (lf 1302559)) (node (lf 4362592311) (lf 85221278416904) (lf 4362592311) (lf 4362592311)) (node (lf 1827027) (lf 140754334384208) (lf 1827027) (lf 1827027)) (node (lf 3522847) (lf 11140530214) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 286739) (lf 3424565) (lf 17181311024) (lf 286739)) (node (lf 1368227) (lf 963875884313002048) (lf 1368227) (lf 1368227)) (node (lf 1441187619047702584) (lf 1130484879725854732) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1843423) (lf 140754334629998) (lf 1843423) (lf 1843423))) (node (node (lf 4899020805) (lf 3228003) (lf 891802890870915108) (lf 4899020805)) (node (lf 59926403964965) (lf 7379562404179991855128) (lf 59926403964965) (lf 59926403964965)) (node (lf 57729796874249) (lf 1130533258775068692) (lf 57729796874249) (lf 57729796874249)) (node (lf 16443547845) (lf 7674737322161552801800) (lf 16443547845) (lf 16443547845))) (node (node (lf 12013723795) (lf 954852741401444376) (lf 9002947953457562779696) (lf 12013723795)) (node (lf 106114751783085) (lf 7379481342685233922078) (lf 106114751783085) (lf 106114751783085)) (node (lf 663625) (lf 137999715598372) (lf 663625) (lf 663625)) (node (lf 1657385142991847472) (lf 96766553096206) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 7896026202252887867526) (lf 878300894926897196) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1405158271937331224) (lf 7084369478396991160372) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 135804653068487) (lf 138005084799032) (lf 135804653068487) (lf 135804653068487)) (node (lf 17248813248) (lf 127553416003606) (lf 17248813248) (lf 17248813248)))) (node (node (node (lf 1597587) (lf 3440961) (lf 134153572876356) (lf 1597587)) (node (lf 99517413499013) (lf 963886874261880899) (lf 99517413499013) (lf 99517413499013)) (node (lf 1614019) (lf 1071941932861472780) (lf 1614019) (lf 1614019)) (node (lf 141302345474257) (lf 6051198663690790535176) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 765696608578928779) (lf 3277173) (lf 8707755005684329529380) (lf 765696608578928779)) (node (lf 103915728511117) (lf 7895918118056491204636) (lf 103915728511117) (lf 103915728511117)) (node (lf 119311039013061) (lf 1130522263792844822) (lf 119311039013061) (lf 119311039013061)) (node (lf 16577798375) (lf 1153051256106614792) (lf 16577798375) (lf 16577798375))) (node (node (lf 117108257235091) (lf 819744752848519196) (lf 140750642249784) (lf 117108257235091)) (node (lf 64325255864371) (lf 7896107270340352737310) (lf 64325255864371) (lf 64325255864371)) (node (lf 64327403610181) (lf 1130500274633703462) (lf 64327403610181) (lf 64327403610181)) (node (lf 13724904574675183108148) (lf 7305649321597894688782) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 10330573028832560971784) (lf 810743601377476654) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 1564843) (lf 8265006136212335362102) (lf 1564843) (lf 1564843)) (node (lf 53332287332377) (lf 1071964473856475204) (lf 53332287332377) (lf 53332287332377)) (node (lf 3178761) (lf 7969741119849947774998) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13221568645) (lf 3424585) (lf 17181573200) (lf 13221568645)) (node (lf 100617059360903) (lf 6420178589958019465240) (lf 100617059360903) (lf 100617059360903)) (node (lf 56630687899719) (lf 1130511268139532302) (lf 56630687899719) (lf 56630687899719)) (node (lf 1892581) (lf 96766150443016) (lf 1892581) (lf 1892581))) (node (node (lf 2080497675) (lf 3506557) (lf 1153018272770555942) (lf 2080497675)) (node (lf 61026049810471) (lf 8264925057125391384604) (lf 61026049810471) (lf 61026049810471)) (node (lf 15906513093) (lf 458779) (lf 15906513093) (lf 15906513093)) (node (lf 7449976939) (lf 107761535320076) (lf 7449976939) (lf 7449976939))) (node (node (lf 7822230218758660702340) (lf 1008913529384468508) (lf 7969930296323065118788) (lf 7822230218758660702340)) (node (lf 1098981675319574676) (lf 8264952087519248678956) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 119311307415701) (lf 140748629696550) (lf 119311307415701) (lf 119311307415701)) (node (lf 16577781943) (lf 82473304375316) (lf 16577781943) (lf 16577781943))) (node (node (lf 1269899) (lf 864790095440904244) (lf 1269899) (lf 1269899)) (node (lf 4094074909) (lf 1130481580922486792) (lf 4094074909) (lf 4094074909)) (node (lf 14564368537) (lf 140754334302278) (lf 14564368537) (lf 14564368537)) (node (lf 3424537) (lf 11006312484) (lf 3424537) (lf 3424537)))) (node (node (node (lf 4764917767) (lf 3277145) (lf 135256305746036) (lf 4764917767)) (node (lf 127555161342088) (lf 6641611576436974796824) (lf 127555161342088) (lf 127555161342088)) (node (lf 57729259987013) (lf 9932333076) (lf 57729259987013) (lf 57729259987013)) (node (lf 7315726437) (lf 7674638242969750470664) (lf 7315726437) (lf 7315726437))) (node (node (lf 3288457225) (lf 774708756306296856) (lf 1107982273275691056) (lf 3288457225)) (node (lf 8781442908838841073806) (lf 7896107269240841109532) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14027382927) (lf 15838961772) (lf 14027382927) (lf 14027382927)) (node (lf 909359) (lf 9002803818478277361676) (lf 909359) (lf 909359))) (node (node (lf 87421443301511) (lf 900806791725080606) (lf 1153040265150922822) (lf 87421443301511)) (node (lf 93696104730988573316399126) (lf 7822230230848925761582) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 65426780905495) (lf 1130534360165761072) (lf 65426780905495) (lf 65426780905495)) (node (lf 140753999036632) (lf 6494001592850987663380) (lf 140753999036632) (lf 140753999036632))) (node (node (lf 10551960982613777399822) (lf 900819991971561526) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4228309039) (lf 891797947497889800) (lf 4228309039) (lf 4228309039)) (node (lf 1728667) (lf 1130534362850115672) (lf 1728667) (lf 1728667)) (node (lf 3309861) (lf 118758396592166) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1138821) (lf 3506487) (lf 14496235576) (lf 1138821)) (node (lf 29140078338053) (lf 1008911880586788928) (lf 29140078338053) (lf 29140078338053)) (node (lf 141300197744817) (lf 747682759690207244) (lf 141300197744817) (lf 141300197744817)) (node (lf 1826975) (lf 140754334695542) (lf 1826975) (lf 1826975))) (node (node (lf 110511187370119) (lf 3178857) (lf 1071946878650089508) (lf 110511187370119)) (node (lf 59926403915789) (lf 7822320290746845429784) (lf 59926403915789) (lf 59926403915789)) (node (lf 99135754527527676485877768) (lf 140747891441684) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1892455) (lf 9002902895471056437256) (lf 1892455) (lf 1892455))) (node (node (lf 15944596496403) (lf 1008889885857701912) (lf 1153040263674527792) (lf 15944596496403)) (node (lf 1466419) (lf 7084360459103108497438) (lf 1466419) (lf 1466419)) (node (lf 15101206729) (lf 1130512369127571492) (lf 15101206729) (lf 15101206729)) (node (lf 7852679251) (lf 114358739402766) (lf 7852679251) (lf 7852679251))) (node (node (lf 13745439023113) (lf 900814494413422636) (lf 13745439023113) (lf 13745439023113)) (node (lf 499739) (lf 7379562419573154644020) (lf 499739) (lf 499739)) (node (lf 9076798002144061571222) (lf 17181925432) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3227907) (lf 738672806019235862) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1409359877) (lf 3547567) (lf 118760544075846) (lf 1409359877)) (node (lf 1368103) (lf 1008922877850550356) (lf 1368103) (lf 1368103)) (node (lf 11953940565910847266882) (lf 140754333827084) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 1153045214564942040) (lf 8559955857719852957704) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 3020005381) (lf 3211639) (lf 8781623046772594769956) (lf 3020005381)) (node (lf 6936768500368374268044) (lf 6715389547731715719196) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 119310502109321) (lf 1130537656955863062) (lf 119310502109321) (lf 119310502109321)) (node (lf 16040911047) (lf 78074720927756) (lf 16040911047) (lf 16040911047))) (node (node (lf 99516339658901) (lf 864776894858919964) (lf 140751447654456) (lf 99516339658901)) (node (lf 64325255864357) (lf 8265105202209998159902) (lf 64325255864357) (lf 64325255864357)) (node (lf 12544308436063486623812) (lf 1130511269750145062) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 16443547829) (lf 9002749776382260445198) (lf 16443547829) (lf 16443547829))) (node (node (lf 119307280490633) (lf 878307492130979886) (lf 119307280490633) (lf 119307280490633)) (node (lf 1466523) (lf 7822320312737077985344) (lf 1466523) (lf 1466523)) (node (lf 12691792317210304249880) (lf 140754334285892) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3326217) (lf 1153018271696814102) (lf 3326217) (lf 3326217)))) (node (node (node (lf 11074183301) (lf 3293515) (lf 134154915053656) (lf 11074183301)) (node (lf 11208532105) (lf 7379409281792660979736) (lf 11208532105) (lf 11208532105)) (node (lf 12027736542807803314182) (lf 972862741193359374) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1876131) (lf 114358336749576) (lf 1876131) (lf 1876131))) (node (node (lf 25840603750407) (lf 3408255) (lf 1153029267886997542) (lf 25840603750407)) (node (lf 91277957880799342247591950) (lf 7896017197248293535772) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 15906513037) (lf 16845930564) (lf 15906513037) (lf 15906513037)) (node (lf 15906726059) (lf 127552744914956) (lf 15906726059) (lf 15906726059))) (node (node (lf 17044108140563) (lf 878296495940796446) (lf 8560262135479863541828) (lf 17044108140563)) (node (lf 31339772796967) (lf 8264961094718503436332) (lf 31339772796967) (lf 31339772796967)) (node (lf 134704470204565) (lf 1130511270421233712) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577896681) (lf 91269397528596) (lf 16577896681) (lf 16577896681))) (node (node (lf 10478020865789331144716) (lf 900818886352986164) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 499741) (lf 9127026696) (lf 499741) (lf 499741)) (node (lf 8265118743802991411352) (lf 1130531063778312272) (lf 8265118743802991411352) (lf 8265118743802991411352)) (node (lf 3473693) (lf 118758262374436) (lf 3473693) (lf 3473693)))) (node (node (node (lf 11208302727) (lf 3490139) (lf 7231871364596804927524) (lf 11208302727)) (node (lf 7181017131) (lf 7822203197156533583896) (lf 7181017131) (lf 7181017131)) (node (lf 44535120453641) (lf 747682760227078164) (lf 44535120453641) (lf 44535120453641)) (node (lf 7852630117) (lf 882780298319167496) (lf 7852630117) (lf 7852630117))) (node (node (lf 5435924489) (lf 783715955561054232) (lf 7969876242132420296752) (lf 5435924489)) (node (lf 1450033) (lf 8265105201110486532124) (lf 1450033) (lf 1450033)) (node (lf 16040845511) (lf 16375832692) (lf 16040845511) (lf 16040845511)) (node (lf 7449976937) (lf 1153035863212032012) (lf 7449976937) (lf 7449976937))) (node (node (lf 118207768879239) (lf 954870333990141982) (lf 1153040265822011472) (lf 118207768879239)) (node (lf 855784546461073558) (lf 7379517380278345973806) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 103367511432038389123694614) (lf 140749300785200) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 7852630077) (lf 1153018271562596372) (lf 7852630077) (lf 7852630077))) (node (node (lf 122608365592727) (lf 954863182198366262) (lf 122608365592727) (lf 122608365592727)) (node (lf 516143) (lf 1130522262853320712) (lf 516143) (lf 516143)) (node (lf 15101304989) (lf 140754334449752) (lf 15101304989) (lf 15101304989)) (node (lf 3260711) (lf 135251071254566) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1138823) (lf 3359035) (lf 16375513144) (lf 1138823)) (node (lf 10773348927598900822020) (lf 954873077803057219) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 140750441922748) (lf 1130511268005314572) (lf 140750441922748) (lf 140750441922748)) (node (lf 193520556818520) (lf 7674476113383164837896) (lf 193520556818520) (lf 193520556818520))) (node (node (lf 13490004101) (lf 3342697) (lf 7305793448880598712356) (lf 13490004101)) (node (lf 90673421238059478307651596) (lf 8265105198911463276568) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 128106595147973) (lf 738675561106538518) (lf 128106595147973) (lf 128106595147973)) (node (lf 7047274535) (lf 9076734907762302648328) (lf 7047274535) (lf 7047274535))) (node (node (lf 29139004497941) (lf 878288799225069596) (lf 9003074054247129382960) (lf 29139004497941)) (node (lf 16308936883) (lf 7084369466302363254814) (lf 16308936883) (lf 16308936883)) (node (lf 14430150867) (lf 1062939682415673380) (lf 14430150867) (lf 14430150867)) (node (lf 16577880243) (lf 130851414065166) (lf 16577880243) (lf 16577880243))) (node (node (lf 48929945346057) (lf 954857684640227372) (lf 48929945346057) (lf 48929945346057)) (node (lf 417835) (lf 7822320306140008218676) (lf 417835) (lf 417835)) (node (lf 1777753) (lf 936856485035114564) (lf 1777753) (lf 1777753)) (node (lf 3318163) (lf 8560027923010472411158) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2483134469) (lf 3293509) (lf 134153707094086) (lf 2483134469)) (node (lf 10847144912193109418018) (lf 6420169582758764707864) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 14295834821) (lf 738675560569667598) (lf 14295834821) (lf 14295834821)) (node (lf 843877) (lf 6124994647185017716744) (lf 843877) (lf 843877))) (node (node (lf 10537246859) (lf 3449251) (lf 9076843009546522525732) (lf 10537246859)) (node (lf 8707709974640019669132) (lf 7895981168451274506268) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8560262142083443769540) (lf 11006148635) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15503777959) (lf 81373255860236) (lf 15503777959) (lf 15503777959))) (node (node (lf 117110136316053) (lf 900827138327379996) (lf 140753461166136) (lf 117110136316053)) (node (lf 93091568025198314593337364) (lf 7822203208151649861676) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 119311307530437) (lf 1130517866820010022) (lf 119311307530437) (lf 119311307530437)) (node (lf 7986896983) (lf 792711603501269006) (lf 7986896983) (lf 7986896983))) (node (node (lf 972861642219094152) (lf 954870335063883822) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 2056347) (lf 8265096213702441074752) (lf 2056347) (lf 2056347)) (node (lf 119311441764505) (lf 972886381565771846) (lf 119311441764505) (lf 119311441764505)) (node (lf 3440913) (lf 1153030366324899862) (lf 3440913) (lf 3440913)))) (node (node (node (lf 1006706695) (lf 3391829) (lf 135255500439656) (lf 1006706695)) (node (lf 15637733513) (lf 6420241640352802766872) (lf 15637733513) (lf 15637733513)) (node (lf 13490512007) (lf 1071941932995690510) (lf 13490512007) (lf 13490512007)) (node (lf 1892515) (lf 130851011411976) (lf 1892515) (lf 1892515))) (node (node (lf 96217938911367) (lf 3539327) (lf 1153051258119880742) (lf 96217938911367)) (node (lf 97318524477583) (lf 7822239228152575868956) (lf 97318524477583) (lf 97318524477583)) (node (lf 15906611341) (lf 13959913552) (lf 15906611341) (lf 15906611341)) (node (lf 893029) (lf 17181016076) (lf 893029) (lf 893029))) (node (node (lf 30238650327059) (lf 810734798842003486) (lf 9076843027138708570180) (lf 30238650327059)) (node (lf 65424767508519) (lf 8265006130714777223212) (lf 65424767508519) (lf 65424767508519)) (node (lf 9002984002601856041108) (lf 1130517867491098672) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16577798361) (lf 108861583835156) (lf 16577798361) (lf 16577798361))) (node (node (lf 990878240020267148) (lf 963869287243235380) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12685058221) (lf 1130493675550572552) (lf 12685058221) (lf 12685058221)) (node (lf 1827037) (lf 1130537660848177232) (lf 1827037) (lf 1827037)) (node (lf 3408159) (lf 134151425392676) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13355835527) (lf 3408225) (lf 8707610890496253411364) (lf 13355835527)) (node (lf 11745468587) (lf 7379508360984463310872) (lf 11745468587) (lf 11745468587)) (node (lf 48933703852101) (lf 85222083723284) (lf 48933703852101) (lf 48933703852101)) (node (lf 6778560549) (lf 7305793433487435923464) (lf 6778560549) (lf 6778560549))) (node (node (lf 10035389090457404407816) (lf 819744752580083736) (lf 7969885249331675054128) (lf 10035389090457404407816)) (node (lf 4362477615) (lf 7084324430306089467934) (lf 4362477615) (lf 4362477615)) (node (lf 130856783577286) (lf 2097179) (lf 130856783577286) (lf 130856783577286)) (node (lf 7449944113) (lf 81373390077966) (lf 7449944113) (lf 7449944113))) (node (node (lf 118209782145171) (lf 1008893184392585246) (lf 1153049061915164752) (lf 118209782145171)) (node (lf 1107989974220062870) (lf 7379562416274619760686) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 122610110881991) (lf 138001997414456) (lf 122610110881991) (lf 122610110881991)) (node (lf 25502253116) (lf 90170020102166) (lf 25502253116) (lf 25502253116))) (node (node (lf 999903581552459918) (lf 1008906378532118582) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12953575583) (lf 1071941932593037320) (lf 12953575583) (lf 12953575583)) (node (lf 1826911) (lf 1130538761970434152) (lf 1826911) (lf 1826911)) (node (lf 3309867) (lf 108863462883376) (lf 3309867) (lf 3309867)))))) (node (node (node (node (node (lf 548869) (lf 3408175) (lf 130853695766576) (lf 548869)) (node (lf 352291) (lf 954868679756505152) (lf 352291) (lf 352291)) (node (lf 1581121) (lf 140747891343368) (lf 1581121) (lf 1581121)) (node (lf 6376054815) (lf 140754334613612) (lf 6376054815) (lf 6376054815))) (node (node (lf 1122313) (lf 3539297) (lf 8707655926492527198244) (lf 1122313)) (node (lf 8633859947400709554314) (lf 7822239225953552613400) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57729259970569) (lf 1130517865612050452) (lf 57729259970569) (lf 57729259970569)) (node (lf 16443613413) (lf 9002893888271801679880) (lf 16443613413) (lf 16443613413))) (node (node (lf 10134659219) (lf 900809545872900120) (lf 8560226095687728234544) (lf 10134659219)) (node (lf 401453) (lf 6641611579735509680158) (lf 401453) (lf 401453)) (node (lf 1712209) (lf 792723704772952100) (lf 1712209) (lf 1712209)) (node (lf 7047094321) (lf 1153003977508569102) (lf 7047094321) (lf 7047094321))) (node (node (lf 6715326495144419672198) (lf 810742494416699427) (lf 8781713156148537688168) (lf 6715326495144419672198)) (node (lf 35737953542169) (lf 8265042160611307880494) (lf 35737953542169) (lf 35737953542169)) (node (lf 135804116164807) (lf 138004547862584) (lf 135804116164807) (lf 135804116164807)) (node (lf 210014103650366) (lf 108861718052886) (lf 210014103650366) (lf 210014103650366)))) (node (node (node (lf 1335435) (lf 3350935) (lf 118760409858116) (lf 1335435)) (node (lf 12148056197) (lf 1008916274136809539) (lf 12148056197) (lf 12148056197)) (node (lf 581699) (lf 1130531059214909452) (lf 581699) (lf 581699)) (node (lf 141302345490641) (lf 7674485120582419595272) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 5033287691) (lf 3482023) (lf 1153029267752779812) (lf 5033287691)) (node (lf 103915728511141) (lf 7084261378811794538524) (lf 103915728511141) (lf 103915728511141)) (node (lf 128107668906183) (lf 1130511268676403222) (lf 128107668906183) (lf 128107668906183)) (node (lf 7986798631) (lf 1153040260990173192) (lf 7986798631) (lf 7986798631))) (node (node (lf 83418980840614172431630340) (lf 878297595318222876) (lf 1153056756349190192) (lf 83418980840614172431630340)) (node (lf 1482805) (lf 7896071241543333707806) (lf 1482805) (lf 1482805)) (node (lf 8929188018558074372242) (lf 140748495478820) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7852679221) (lf 6493992582353198022670) (lf 7852679221) (lf 7852679221))) (node (node (lf 48932092846089) (lf 1008900885470511148) (lf 48932092846089) (lf 48932092846089)) (node (lf 1548443) (lf 7379562420672666271798) (lf 1548443) (lf 1548443)) (node (lf 53332287348761) (lf 1044942876092203076) (lf 53332287348761) (lf 53332287348761)) (node (lf 3482023) (lf 1153011674626949142) (lf 3482023) (lf 3482023)))) (node (node (node (lf 9463472261) (lf 3293511) (lf 129756331606096) (lf 9463472261)) (node (lf 11745419399) (lf 7895909108658213191704) (lf 11745419399) (lf 11745419399)) (node (lf 15369543813) (lf 1130500273023090702) (lf 15369543813) (lf 15369543813)) (node (lf 843843) (lf 1153003977105915912) (lf 843843) (lf 843843))) (node (node (lf 11611119757) (lf 3416479) (lf 1153056755543883812) (lf 11611119757)) (node (lf 61026184060967) (lf 7379481341585722294300) (lf 61026184060967) (lf 61026184060967)) (node (lf 8560262142083443753096) (lf 11811553307) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1908965) (lf 91268860657676) (lf 1908965) (lf 1908965))) (node (node (lf 6641530511650192507012) (lf 963877533110681628) (lf 8707755023276515573828) (lf 6641530511650192507012)) (node (lf 134702322458773) (lf 7379508371979579588652) (lf 134702322458773) (lf 134702322458773)) (node (lf 134705007239381) (lf 1130534359494672422) (lf 134705007239381) (lf 134705007239381)) (node (lf 16577880279) (lf 1153040261392826382) (lf 16577880279) (lf 16577880279))) (node (node (lf 1286299) (lf 1008913530592428078) (lf 1286299) (lf 1286299)) (node (lf 4362575901) (lf 138003205521435) (lf 4362575901) (lf 4362575901)) (node (lf 15101272277) (lf 1130534361642156102) (lf 15101272277) (lf 15101272277)) (node (lf 3277079) (lf 1153056754604359702) (lf 3277079) (lf 3277079)))) (node (node (node (lf 2617368583) (lf 3424599) (lf 17181802604) (lf 2617368583)) (node (lf 96768164659336) (lf 7822194189957278826520) (lf 96768164659336) (lf 96768164659336)) (node (lf 1646665) (lf 140754333843470) (lf 1646665) (lf 1646665)) (node (lf 1990819) (lf 7305658325498614562824) (lf 1990819) (lf 1990819))) (node (node (lf 1006739465) (lf 734173610880778264) (lf 1044931877552980016) (lf 1006739465)) (node (lf 131404458745999) (lf 7896071240443822080028) (lf 131404458745999) (lf 131404458745999)) (node (lf 129757137633420) (lf 15570108443) (lf 129757137633420) (lf 129757137633420)) (node (lf 1957999) (lf 7674638245168773726220) (lf 1957999) (lf 1957999))) (node (node (lf 87421443301523) (lf 864777994370547742) (lf 8560262136579375169606) (lf 87421443301523)) (node (lf 93694038668630720082395158) (lf 6715425586424339398702) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 48934106488855) (lf 1062946279485440048) (lf 48934106488855) (lf 48934106488855)) (node (lf 140753999134952) (lf 135249863294996) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 10551816850382935736334) (lf 864791194952532022) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 4362592303) (lf 137997836550152) (lf 4362592303) (lf 4362592303)) (node (lf 2056415) (lf 1044953871208480856) (lf 2056415) (lf 2056415)) (node (lf 3178789) (lf 107763280150566) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 548883) (lf 3522869) (lf 13153894456) (lf 548883)) (node (lf 1400995) (lf 963875879145463872) (lf 1400995) (lf 1400995)) (node (lf 1441187619047702576) (lf 10403020812) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 15101321375) (lf 1130538762775740532) (lf 15101321375) (lf 15101321375))) (node (node (lf 4899151881) (lf 3260771) (lf 972867685371543588) (lf 4899151881)) (node (lf 26941055082509) (lf 7822284261949826400280) (lf 26941055082509) (lf 26941055082509)) (node (lf 57730333745161) (lf 1130534358286712852) (lf 57730333745161) (lf 57730333745161)) (node (lf 16443547813) (lf 7969885227341442498568) (lf 16443547813) (lf 16443547813))) (node (node (lf 14161207443) (lf 954846689523949592) (lf 1153035865627951152) (lf 14161207443)) (node (lf 12953460911) (lf 7822203200455068467230) (lf 12953460911) (lf 12953460911)) (node (lf 794705) (lf 882795697320525860) (lf 794705) (lf 794705)) (node (lf 1657384043480219696) (lf 9529917454) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 7896026205551489900678) (lf 819749701120606252) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1405158271937314840) (lf 7379517383576880857140) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 135804116066455) (lf 135250333057080) (lf 135804116066455) (lf 135804116066455)) (node (lf 3187075) (lf 135249997512726) (lf 3187075) (lf 3187075)))) (node (node (node (lf 7158066364012550996100) (lf 3473729) (lf 135253084520516) (lf 7158066364012550996100)) (node (lf 125906229502117) (lf 963886881576763476) (lf 125906229502117) (lf 125906229502117)) (node (lf 1630403) (lf 1130537656284774412) (lf 1630403) (lf 1630403)) (node (lf 141302345441489) (lf 666607515399782408) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 1155085) (lf 3309941) (lf 1153030367264423972) (lf 1155085)) (node (lf 130304812916909) (lf 8264852999531353325596) (lf 130304812916909) (lf 130304812916909)) (node (lf 128107132035269) (lf 1130531059885998102) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638257863) (lf 1153052355618258952) (lf 15638257863) (lf 15638257863))) (node (node (lf 99516339626131) (lf 819740898585133084) (lf 140750776483896) (lf 99516339626131)) (node (lf 64324987412517) (lf 8265042151815214858270) (lf 64324987412517) (lf 64324987412517)) (node (lf 48933972254741) (lf 91269867438118) (lf 48933972254741) (lf 48933972254741)) (node (lf 16443662549) (lf 7969732108252646506510) (lf 16443662549) (lf 16443662549))) (node (node (lf 84122774184073) (lf 819750800632234030) (lf 84122774184073) (lf 84122774184073)) (node (lf 1564827) (lf 8265042165009354391606) (lf 1564827) (lf 1564827)) (node (lf 48933972287513) (lf 1130534361507938372) (lf 48933972287513) (lf 48933972287513)) (node (lf 3211529) (lf 792716001547780118) (lf 3211529) (lf 3211529)))) (node (node (node (lf 10000375941) (lf 3457353) (lf 127557845188696) (lf 10000375941)) (node (lf 127005875364007) (lf 6641539518842936737816) (lf 127005875364007) (lf 127005875364007)) (node (lf 56630687883271) (lf 891797947900542990) (lf 56630687883271) (lf 56630687883271)) (node (lf 1925349) (lf 9127264264) (lf 1925349) (lf 1925349))) (node (node (lf 2080497671) (lf 3539325) (lf 1098969576328593446) (lf 2080497671)) (node (lf 61026049777679) (lf 7084360458003596869660) (lf 61026049777679) (lf 61026049777679)) (node (lf 14027366541) (lf 2056248) (lf 14027366541) (lf 14027366541)) (node (lf 7315742795) (lf 108861046964236) (lf 7315742795) (lf 7315742795))) (node (node (lf 7822230220957683957892) (lf 774706000279396382) (lf 8560226106682844512324) (lf 7822230220957683957892)) (node (lf 1098977826827436180) (lf 7084369473998944649260) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 134704738771093) (lf 140754334040102) (lf 134704738771093) (lf 134704738771093)) (node (lf 16577650871) (lf 6051207677487115059220) (lf 16577650871) (lf 16577650871))) (node (node (lf 1286173) (lf 864790088998453300) (lf 1286173) (lf 1286173)) (node (lf 499765) (lf 698139315229851656) (lf 499765) (lf 499765)) (node (lf 15101272265) (lf 972891879123910736) (lf 15101272265) (lf 15101272265)) (node (lf 3375389) (lf 107763145932836) (lf 3375389) (lf 3375389)))) (node (node (node (lf 4765048839) (lf 3359067) (lf 17181868148) (lf 4765048839)) (node (lf 127555161325704) (lf 6715398552731947221016) (lf 127555161325704) (lf 127555161325704)) (node (lf 40136939708425) (lf 10403086356) (lf 40136939708425) (lf 40136939708425)) (node (lf 7852597349) (lf 8781442887394336833544) (lf 7852597349) (lf 7852597349))) (node (node (lf 5435940873) (lf 774702703288090648) (lf 140749299974192) (lf 5435940873)) (node (lf 8781505959783715651726) (lf 8265042150715703230492) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 16040845521) (lf 16846258284) (lf 16040845521) (lf 16040845521)) (node (lf 16040943791) (lf 1153018271025725452) (lf 16040943791) (lf 16040943791))) (node (node (lf 100615985504407) (lf 900827138461597726) (lf 1153055658313941062) (lf 100615985504407)) (node (lf 100617327796375) (lf 7896017207143898185774) (lf 100617327796375) (lf 100617327796375)) (node (lf 103367511432038939215151174) (lf 1098975073886666779) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 140753864818904) (lf 747678905762365460) (lf 140753864818904) (lf 140753864818904))) (node (node (lf 86441664369572064459407374) (lf 900819985864613942) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 4228309023) (lf 1130512367248523272) (lf 4228309023) (lf 4228309023)) (node (lf 1126021967398977690) (lf 1130537661385048152) (lf 1126021967398977690) (lf 1126021967398977690)) (node (lf 3326245) (lf 129753513033766) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1204357) (lf 3178809) (lf 15570108472) (lf 1204357)) (node (lf 10773132750418740527108) (lf 1008911876090257472) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 141300197728433) (lf 1130494775330652172) (lf 141300197728433) (lf 141300197728433)) (node (lf 1843297) (lf 5239505895649074839560) (lf 1843297) (lf 1843297))) (node (node (lf 13490004103) (lf 3211625) (lf 1098968476816965668) (lf 13490004103)) (node (lf 90671650296583557193433100) (lf 7896107267041817853976) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 99135754527527676485861384) (lf 10066550806) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7449944167) (lf 1153030365385375752) (lf 7449944167) (lf 7449944167))) (node (node (lf 29139004465171) (lf 1008913529116033048) (lf 8707908134668730171440) (lf 29139004465171)) (node (lf 3691421747) (lf 7379508364282998194206) (lf 3691421747) (lf 3691421747)) (node (lf 1728595) (lf 972867689868099620) (lf 1728595) (lf 1728595)) (node (lf 16577896691) (lf 118756785979406) (lf 16577896691) (lf 16577896691))) (node (node (lf 31337759301653) (lf 900814488306475052) (lf 31337759301653) (lf 31337759301653)) (node (lf 516147) (lf 7822284277342989189172) (lf 516147) (lf 516147)) (node (lf 9076770979996205891734) (lf 891820483057057819) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3260675) (lf 7231862349700968775702) (lf 3260675) (lf 3260675)))) (node (node (node (lf 2483101701) (lf 3178821) (lf 127556637229126) (lf 2483101701)) (node (lf 30239724199943) (lf 1008923970718318659) (lf 30239724199943) (lf 30239724199943)) (node (lf 11953940559313576148996) (lf 1130485979371716622) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1153045214564942032) (lf 9002677715489687502856) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 3020136461) (lf 3252619) (lf 9076770951952484466724) (lf 3020136461)) (node (lf 8707709976289488486564) (lf 7084324429206577840156) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 128106595131529) (lf 1130538756467507222) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040911015) (lf 6493893502061884063756) (lf 16040911015) (lf 16040911015))) (node (node (lf 117108525703317) (lf 878307490923020316) (lf 1071984262045827128) (lf 117108525703317)) (node (lf 64325255864341) (lf 6641611587432091074604) (lf 64325255864341) (lf 64325255864341)) (node (lf 12544182333624451366932) (lf 891803996086911014) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 16443416757) (lf 9076536752677232869390) (lf 16443416757) (lf 16443416757))) (node (node (lf 84122707067016) (lf 900815593925050414) (lf 84122707067016) (lf 84122707067016)) (node (lf 2056371) (lf 7896107289032050409536) (lf 2056371) (lf 2056371)) (node (lf 123709622509781) (lf 936857584546742342) (lf 123709622509781) (lf 123709622509781)) (node (lf 3195149) (lf 7674728322658879438870) (lf 3195149) (lf 3195149)))) (node (node (node (lf 13221666949) (lf 3342667) (lf 135254426697816) (lf 13221666949)) (node (lf 15637733541) (lf 7822131139562495524888) (lf 15637733541) (lf 15637733541)) (node (lf 98531217821732469624815622) (lf 1130522263255973902) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1925351) (lf 118756383326216) (lf 1925351) (lf 1925351))) (node (node (lf 96217938911371) (lf 3441023) (lf 1153030367398641702) (lf 96217938911371)) (node (lf 91277957943850287122169870) (lf 8264952078723155656732) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 15906611397) (lf 13288128539) (lf 15906611397) (lf 15906611397)) (node (lf 1126030764565946538) (lf 129751768203276) (lf 1126030764565946538) (lf 1126030764565946538))) (node (node (lf 30238650343447) (lf 783713199668355102) (lf 8707836088069808390212) (lf 30238650343447)) (node (lf 31339772796951) (lf 7379562415175108132908) (lf 31339772796951) (lf 31339772796951)) (node (lf 9003002018649834406084) (lf 891809493645049904) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16577896665) (lf 96766955749396) (lf 16577896665) (lf 16577896665))) (node (node (lf 103914386137229) (lf 900827139937992756) (lf 103914386137229) (lf 103914386137229)) (node (lf 12953559221) (lf 10402988040) (lf 12953559221) (lf 12953559221)) (node (lf 778323) (lf 1130533262801600592) (lf 778323) (lf 778323)) (node (lf 3490077) (lf 127554355527716) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13355786375) (lf 3539291) (lf 7305658340891777351716) (lf 13355786375)) (node (lf 3154468875) (lf 7895990173451506008088) (lf 3154468875) (lf 3154468875)) (node (lf 57730333745223) (lf 1130494775867523092) (lf 57730333745223) (lf 57730333745223)) (node (lf 7315693605) (lf 936823494652919816) (lf 7315693605) (lf 7315693605))) (node (node (lf 5436219405) (lf 783709902542848024) (lf 8560172052492199690288) (lf 5436219405)) (node (lf 35737416622125) (lf 6420241643651337650206) (lf 35737416622125) (lf 35737416622125)) (node (lf 14966907023) (lf 16846323828) (lf 14966907023) (lf 14966907023)) (node (lf 7449976913) (lf 1153040261258608652) (lf 7449976913) (lf 7449976913))) (node (node (lf 118209782161559) (lf 963859941058854942) (lf 8707908152260916215888) (lf 118209782161559)) (node (lf 1107989974220161190) (lf 7822239238048180518958) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 119311441748167) (lf 140754334122032) (lf 119311441748167) (lf 119311441748167)) (node (lf 25502318700) (lf 1107966880112902164) (lf 25502318700) (lf 25502318700))) (node (node (lf 855771350710796430) (lf 963870386754863158) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 516127) (lf 1044920334828765192) (lf 516127) (lf 516127)) (node (lf 1810645) (lf 1130533264412213352) (lf 1810645) (lf 1810645)) (node (lf 3309863) (lf 17181229094) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1204359) (lf 3391803) (lf 16509747256) (lf 1204359)) (node (lf 88255274414894044026257412) (lf 954873085252239432) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1153027620231151792) (lf 1130512367516958732) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 193520556818512) (lf 9076428662987640897544) (lf 193520556818512) (lf 193520556818512))) (node (node (lf 13490135177) (lf 3285391) (lf 7969876235535350530084) (lf 13490135177)) (node (lf 90673421238059478307602444) (lf 6346391615862070296604) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 110514274869385) (lf 1130493676490096662) (lf 110514274869385) (lf 110514274869385)) (node (lf 7986864231) (lf 1153035862943596552) (lf 7986864231) (lf 7986864231))) (node (node (lf 46731190542357) (lf 774708756574732316) (lf 1153051258790969392) (lf 46731190542357)) (node (lf 12282388627) (lf 7379517371482252951582) (lf 12282388627) (lf 12282388627)) (node (lf 16309199059) (lf 1130533259848810532) (lf 16309199059) (lf 16309199059)) (node (lf 16309182643) (lf 134149948997646) (lf 16309182643) (lf 16309182643))) (node (node (lf 48932092846103) (lf 963864884028997667) (lf 48932092846103) (lf 48932092846103)) (node (lf 11584834534455200006170) (lf 7896107282434980642868) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 53332287348821) (lf 1130517868833275972) (lf 53332287348821) (lf 53332287348821)) (node (lf 3326211) (lf 8707601875600417259542) (lf 3326211) (lf 3326211)))) (node (node (node (lf 4630618117) (lf 3342661) (lf 135253218738246) (lf 4630618117)) (node (lf 10847144907794593103878) (lf 6715317487938654404632) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 15369576645) (lf 1130493675953225742) (lf 15369576645) (lf 15369576645)) (node (lf 942181) (lf 7231799291609604079624) (lf 942181) (lf 942181))) (node (node (lf 11610988683) (lf 3187075) (lf 1153049058962374692) (lf 11610988683)) (node (lf 8707709976289488437388) (lf 8264916049926136627228) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 7969930299079227113608) (lf 11007123492) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 9076870068535266164902) (lf 82472767504396) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 99516339626117) (lf 954852741669879836) (lf 140753863868472) (lf 99516339626117)) (node (lf 99517816152213) (lf 7895990184446622285868) (lf 99517816152213) (lf 99517816152213)) (node (lf 134704738771155) (lf 1130522264866586662) (lf 134704738771155) (lf 134704738771155)) (node (lf 7986896951) (lf 7674638246268285353998) (lf 7986896951) (lf 7986896951))) (node (node (lf 118757524684936) (lf 963865983540641827) (lf 118757524684936) (lf 118757524684936)) (node (lf 9224227824150015983770) (lf 8265105220901695832128) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 15101272279) (lf 1130522267014070342) (lf 15101272279) (lf 15101272279)) (node (lf 3457297) (lf 8560226081394077073430) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1543577607) (lf 3424597) (lf 17181769832) (lf 1543577607)) (node (lf 11879620745) (lf 6641602569237720039448) (lf 11879620745) (lf 11879620745)) (node (lf 118210990497927) (lf 1130534357884059662) (lf 118210990497927) (lf 118210990497927)) (node (lf 1990891) (lf 134149546344456) (lf 1990891) (lf 1990891))) (node (node (lf 10671480967) (lf 95668450910254) (lf 1153055656166457382) (lf 10671480967)) (node (lf 131403519221927) (lf 7896026204447548293148) (lf 131403519221927) (lf 131403519221927)) (node (lf 129757137731780) (lf 16846028880) (lf 129757137731780) (lf 129757137731780)) (node (lf 892973) (lf 738667308461096972) (lf 892973) (lf 892973))) (node (node (lf 47830836371475) (lf 819744752982736926) (lf 1153055658179723332) (lf 47830836371475)) (node (lf 65424767508503) (lf 7822320301741961707564) (lf 65424767508503) (lf 65424767508503)) (node (lf 9003002017000365523092) (lf 1130522265537675312) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17248985321) (lf 114359142055956) (lf 17248985321) (lf 17248985321))) (node (node (lf 990895282651873428) (lf 963869282075697204) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12685058205) (lf 747682759421771784) (lf 12685058205) (lf 12685058205)) (node (lf 1810643) (lf 1107999867945271376) (lf 1810643) (lf 1810643)) (node (lf 3440927) (lf 135250937036836) (lf 3440927) (lf 3440927)))) (node (node (node (lf 11208417415) (lf 3440993) (lf 9002758795676143108132) (lf 11208417415)) (node (lf 11611234443) (lf 7822230218754297856024) (lf 11611234443) (lf 11611234443)) (node (lf 57729796874309) (lf 137998641856532) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906709733) (lf 7674728314962298044424) (lf 15906709733) (lf 15906709733))) (node (node (lf 1225023082331226124) (lf 819738699561877528) (lf 8560181059691454447664) (lf 1225023082331226124)) (node (lf 4362477615) (lf 7379472335485979164702) (lf 4362477615) (lf 4362477615)) (node (lf 122059750949006) (lf 2097307) (lf 122059750949006) (lf 122059750949006)) (node (lf 7449747505) (lf 6051198666989325418510) (lf 7449747505) (lf 7449747505))) (node (node (lf 100615985488007) (lf 1008913529518686238) (lf 8781713142954398154832) (lf 100615985488007)) (node (lf 9076653868811560468630) (lf 7822284274044454305838) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122610110881943) (lf 114359611818040) (lf 122610110881943) (lf 122610110881943)) (node (lf 208914994790460) (lf 91269531746326) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 8191210140077751713934) (lf 900825489529700416) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12819292335) (lf 1130534357481406472) (lf 12819292335) (lf 12819292335)) (node (lf 6510338135) (lf 140754334580840) (lf 6510338135) (lf 6510338135)) (node (lf 3375405) (lf 114361021104176) (lf 3375405) (lf 3375405)))))) (node (node (node (node (node (lf 286727) (lf 3457327) (lf 134152230699056) (lf 286727)) (node (lf 417827) (lf 954870336271843392) (lf 417827) (lf 417827)) (node (lf 11806208975238779568176) (lf 140754333794312) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 778271) (lf 1130537662861443182) (lf 778271) (lf 778271))) (node (node (lf 1677795335) (lf 3162467) (lf 1153018272636338212) (lf 1677795335)) (node (lf 1417261) (lf 7896026202248525037592) (lf 1417261) (lf 1417261)) (node (lf 57730333810761) (lf 1130522263658627092) (lf 57730333810761) (lf 57730333810761)) (node (lf 15906676933) (lf 9076680864566774104072) (lf 15906676933) (lf 15906676933))) (node (node (lf 12013707411) (lf 900803493190197272) (lf 8707800048277673082928) (lf 12013707411)) (node (lf 532529) (lf 6715398556030482104350) (lf 532529) (lf 532529)) (node (lf 6510223433) (lf 1130500274499485732) (lf 6510223433) (lf 6510223433)) (node (lf 1657385143260479568) (lf 90169483231246) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 7895918115861830975622) (lf 810742501865848876) (lf 1153056760107286632) (lf 7895918115861830975622)) (node (lf 1405158271937331252) (lf 8265096203806836424750) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 118211661586583) (lf 138004682096696) (lf 118211661586583) (lf 118211661586583)) (node (lf 1720439936224313406) (lf 114359276273686) (lf 1720439936224313406) (lf 1720439936224313406)))) (node (node (node (lf 1597579) (lf 3375425) (lf 127556503011396) (lf 1597579)) (node (lf 15369412773) (lf 1008916280780783688) (lf 15369412773) (lf 15369412773)) (node (lf 614467) (lf 1062934733606715404) (lf 614467) (lf 614467)) (node (lf 123709890961617) (lf 1152999579059339272) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 9597722763) (lf 3178869) (lf 7969885242734605287460) (lf 9597722763)) (node (lf 97318390243469) (lf 7379409283991684235292) (lf 97318390243469) (lf 97318390243469)) (node (lf 119310502125705) (lf 1130512368188047382) (lf 119310502125705) (lf 119310502125705)) (node (lf 6912794663) (lf 9076842994153359736840) (lf 6912794663) (lf 6912794663))) (node (node (lf 86321931657363) (lf 810737553593761820) (lf 936856480001851448) (lf 86321931657363)) (node (lf 31339638579237) (lf 8265006123018195828766) (lf 31339638579237) (lf 31339638579237)) (node (lf 1744981) (lf 140754334023716) (lf 1744981) (lf 1744981)) (node (lf 7852564533) (lf 738668407972724750) (lf 7852564533) (lf 7852564533))) (node (node (lf 10330573011789929414664) (lf 1008900880973979692) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 2056381) (lf 7822284278442500816950) (lf 2056381) (lf 2056381)) (node (lf 48934106505241) (lf 1130531062973005892) (lf 48934106505241) (lf 48934106505241)) (node (lf 3514795) (lf 6494001593950499291158) (lf 3514795) (lf 3514795)))) (node (node (node (lf 10000343173) (lf 3342663) (lf 130855843250256) (lf 10000343173)) (node (lf 12282290311) (lf 8264843990133075312664) (lf 12282290311) (lf 12282290311)) (node (lf 8412670170696942895236) (lf 137998239203342) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 942147) (lf 90169080578056) (lf 942147) (lf 942147))) (node (node (lf 774704907278172292) (lf 3441021) (lf 792724797640802342) (lf 774704907278172292)) (node (lf 61026184060943) (lf 7822203199355556839452) (lf 61026184060943) (lf 61026184060943)) (node (lf 1486246156182241290) (lf 11812429872) (lf 1486246156182241290) (lf 1486246156182241290)) (node (lf 1908937) (lf 96766418878476) (lf 1908937) (lf 1908937))) (node (node (lf 7822122132367603810436) (lf 1008895937198424092) (lf 9002902928456405270596) (lf 7822122132367603810436)) (node (lf 846776247694688404) (lf 7822230229749414133804) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 121510599237781) (lf 1130537658029604902) (lf 121510599237781) (lf 121510599237781)) (node (lf 16577880247) (lf 1153052356020912142) (lf 16577880247) (lf 16577880247))) (node (node (lf 1302683) (lf 819754099167117364) (lf 1302683) (lf 1302683)) (node (lf 532541) (lf 698134917183275016) (lf 532541) (lf 532541)) (node (lf 14564368585) (lf 1130537660177088582) (lf 14564368585) (lf 14564368585)) (node (lf 3326231) (lf 91270471270436) (lf 3326231) (lf 3326231)))) (node (node (node (lf 4764852231) (lf 3490135) (lf 135255903092846) (lf 4764852231)) (node (lf 127555161342116) (lf 7895981166252251250712) (lf 127555161342116) (lf 127555161342116)) (node (lf 44535120453701) (lf 698140415546802196) (lf 44535120453701) (lf 44535120453701)) (node (lf 8929278100447367282850) (lf 1153012773199069192) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 3288457229) (lf 711652308504789016) (lf 1062946276330897456) (lf 3288457229)) (node (lf 7010555477762724118670) (lf 8265006121918684200988) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14966988999) (lf 15570526312) (lf 14966988999) (lf 14966988999)) (node (lf 909419) (lf 8707655913298387664908) (lf 909419) (lf 909419))) (node (node (lf 100615582834835) (lf 878307491057238046) (lf 8707836089169320017990) (lf 100615582834835)) (node (lf 93696104730989123407855654) (lf 7084360467899201519662) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 65426915254295) (lf 1130533260654116912) (lf 65426915254295) (lf 65426915254295)) (node (lf 140753999134936) (lf 17181081620) (lf 140753999134936) (lf 140753999134936))) (node (node (lf 10551960965571011592206) (lf 864791188510081078) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 4362592287) (lf 882790748243132424) (lf 4362592287) (lf 4362592287)) (node (lf 1826971) (lf 1130531064315183192) (lf 1826971) (lf 1826971)) (node (lf 3195173) (lf 108862791794726) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359031) (lf 13288128568) (lf 77978150488493595035746308)) (node (lf 1466531) (lf 963877535526600768) (lf 1466531) (lf 1466531)) (node (lf 1441187619047669808) (lf 16845471756) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1827031) (lf 140753864188020) (lf 1827031) (lf 1827031))) (node (node (lf 9740205143286557491204) (lf 3309923) (lf 1044925280483213348) (lf 9740205143286557491204)) (node (lf 59926672416805) (lf 7896071238244798824472) (lf 59926672416805) (lf 59926672416805)) (node (lf 99135754527527676485877828) (lf 1130537656821645332) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15369543845) (lf 8560181037701221892104) (lf 15369543845) (lf 15369543845))) (node (node (lf 7748434236364146507923) (lf 963859940656201752) (lf 8560262124484747264048) (lf 7748434236364146507923)) (node (lf 12953460909) (lf 7895990176750040891422) (lf 12953460909) (lf 12953460909)) (node (lf 1712329) (lf 1130511269615927332) (lf 1712329) (lf 1712329)) (node (lf 1990771) (lf 107761669537806) (lf 1990771) (lf 1990771))) (node (node (lf 7896026205551422750854) (lf 864785697394393132) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 516157) (lf 7896026217641687826484) (lf 516157) (lf 516157)) (node (lf 9076798002144061571270) (lf 138005219033144) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3195139) (lf 17181098006) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1089541) (lf 3506497) (lf 17181474884) (lf 1089541)) (node (lf 125906229436549) (lf 1008922875703066708) (lf 125906229436549) (lf 125906229436549)) (node (lf 1728707) (lf 1130538755796418572) (lf 1728707) (lf 1728707)) (node (lf 9445746397716005191888) (lf 7231790284410349322248) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 1946263563) (lf 3342709) (lf 8560262117887677497380) (lf 1946263563)) (node (lf 130304812884133) (lf 6420241642551826022428) (lf 130304812884133) (lf 130304812884133)) (node (lf 114912455598217) (lf 1130533258909286422) (lf 114912455598217) (lf 114912455598217)) (node (lf 15638257831) (lf 1153055654153191432) (lf 15638257831) (lf 15638257831))) (node (node (lf 117108525670547) (lf 878301993364799516) (lf 1044949469739221048) (lf 117108525670547)) (node (lf 64324987412501) (lf 7896161313535881281566) (lf 64324987412501) (lf 64324987412501)) (node (lf 64327403610133) (lf 137999849816102) (lf 64327403610133) (lf 64327403610133)) (node (lf 16443662517) (lf 8560027918612425900046) (lf 16443662517) (lf 16443662517))) (node (node (lf 119307280507029) (lf 864786796906020910) (lf 119307280507029) (lf 119307280507029)) (node (lf 2056383) (lf 8265096208204882935862) (lf 2056383) (lf 2056383)) (node (lf 53332287234073) (lf 1130537660042870852) (lf 53332287234073) (lf 53332287234073)) (node (lf 3260681) (lf 8707655918795945803798) (lf 3260681) (lf 3260681)))) (node (node (node (lf 11074117765) (lf 3539273) (lf 129756868477016) (lf 11074117765)) (node (lf 8486322024707295297670) (lf 6715326495137909162008) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12027736550504451858498) (lf 936833944174329870) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 1990885) (lf 107761266884616) (lf 1990885) (lf 1990885))) (node (node (lf 3154239495) (lf 3359103) (lf 1107976775717552166) (lf 3154239495)) (node (lf 91276186993368266130636814) (lf 7379508363183486566428) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 15906611409) (lf 13153894427) (lf 15906611409) (lf 15906611409)) (node (lf 7315742763) (lf 114358605185036) (lf 7315742763) (lf 7315742763))) (node (node (lf 7822230220957885309060) (lf 774708756708950046) (lf 9076734940747651481668) (lf 7822230220957885309060)) (node (lf 1098981675319459988) (lf 7822239236948668891180) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 134705007206597) (lf 138000520904752) (lf 134705007206597) (lf 134705007206597)) (node (lf 1112522164304265398) (lf 675621311724306452) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1279055281468424212) (lf 878307492533633076) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 4094009373) (lf 1130484879457419272) (lf 4094009373) (lf 4094009373)) (node (lf 15101272217) (lf 1130522267685158992) (lf 15101272217) (lf 15101272217)) (node (lf 3391773) (lf 108862657576996) (lf 3391773) (lf 3391773)))) (node (node (node (lf 9597689991) (lf 3391835) (lf 17181884534) (lf 9597689991)) (node (lf 1400875) (lf 7084333434206809341976) (lf 1400875) (lf 1400875)) (node (lf 48933703852103) (lf 16845537300) (lf 48933703852103) (lf 48933703852103)) (node (lf 7047258181) (lf 9002803816279254106120) (lf 7047258181) (lf 7047258181))) (node (node (lf 5436219407) (lf 878296495538143256) (lf 7305793455477668479024) (lf 5436219407)) (node (lf 8781505959783715618958) (lf 7896161312436369653788) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14966988943) (lf 15973179502) (lf 14966988943) (lf 14966988943)) (node (lf 16040911023) (lf 1071933684510556172) (lf 16040911023) (lf 16040911023))) (node (node (lf 118208171548823) (lf 954852741804097566) (lf 1153056757825585222) (lf 118208171548823)) (node (lf 135801968418967) (lf 8264952088618760306734) (lf 135801968418967) (lf 135801968418967)) (node (lf 103366625961301253300994070) (lf 1130537658700693552) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 2056435) (lf 7305703368091958116372) (lf 2056435) (lf 2056435))) (node (node (lf 105014031999119) (lf 900827140072210486) (lf 105014031999119) (lf 105014031999119)) (node (lf 516151) (lf 936833943771676680) (lf 516151) (lf 516151)) (node (lf 15101305045) (lf 1130538760896692312) (lf 15101305045) (lf 15101305045)) (node (lf 3162407) (lf 130853024677926) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1335429) (lf 3211577) (lf 15838576696) (lf 1335429)) (node (lf 10773348927599370608674) (lf 1008913531800387648) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 106115624304816) (lf 792718755963994124) (lf 106115624304816) (lf 106115624304816)) (node (lf 1585320401457315920) (lf 76974940848136) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 10268778629) (lf 3260777) (lf 1107975676205924388) (lf 10268778629)) (node (lf 90673421238059478307651620) (lf 8265042148516679974936) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 114912455614661) (lf 10403102742) (lf 114912455614661) (lf 114912455614661)) (node (lf 7986815079) (lf 7969930263337716285448) (lf 7986815079) (lf 7986815079))) (node (node (lf 46731190509587) (lf 734173611149213724) (lf 8781695110963702595632) (lf 46731190509587)) (node (lf 12282405043) (lf 7896017198347805163550) (lf 12282405043) (lf 12282405043)) (node (lf 5839167571) (lf 1130522264732368932) (lf 5839167571) (lf 5839167571)) (node (lf 16443662547) (lf 127552879132686) (lf 16443662547) (lf 16443662547))) (node (node (lf 48929945346069) (lf 900827139401121836) (lf 48929945346069) (lf 48929945346069)) (node (lf 516139) (lf 7896071253637961613364) (lf 516139) (lf 516139)) (node (lf 9076798002144061472918) (lf 891820488761327684) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3285391) (lf 7305649325995941199894) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4630585349) (lf 3195205) (lf 129755660517446) (lf 4630585349)) (node (lf 56628540203047) (lf 5829873772398985314328) (lf 56628540203047) (lf 56628540203047)) (node (lf 97926681115941660810297348) (lf 10403037198) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1153045214564909264) (lf 1153002877594271752) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 9887652997285959254020) (lf 3277175) (lf 1153040262869221412) (lf 9887652997285959254020)) (node (lf 8707655931444491223180) (lf 7379472334386467536924) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 128107668971721) (lf 140747891458070) (lf 128107668971721) (lf 128107668971721)) (node (lf 16577781959) (lf 7674485122781442850828) (lf 16577781959) (lf 16577781959))) (node (node (lf 99516071190661) (lf 900809546141335580) (lf 140753058463800) (lf 99516071190661)) (node (lf 64324987297813) (lf 6715398563727063498796) (lf 64324987297813) (lf 64324987297813)) (node (lf 12544308436063486623764) (lf 1130512369261789222) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 1103514964915290292) (lf 1153011674090078222) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 972861642219094152) (lf 900827139535339566) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1400987) (lf 8265042170506912530496) (lf 1400987) (lf 1400987)) (node (lf 119311441764553) (lf 1130517868967493702) (lf 119311441764553) (lf 119311441764553)) (node (lf 3375377) (lf 8560172038198548529174) (lf 3375377) (lf 3375377)))) (node (node (node (lf 13221798021) (lf 3277139) (lf 17181638744) (lf 13221798021)) (node (lf 11879637129) (lf 7895918115857467949080) (lf 11879637129) (lf 11879637129)) (node (lf 12027736550504384708614) (lf 1130531059349127182) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1990887) (lf 127552476479496) (lf 1990887) (lf 1990887))) (node (node (lf 10671480971) (lf 3473791) (lf 1153035864956862502) (lf 10671480971)) (node (lf 91277957943850287122137102) (lf 7084369465202851627036) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14832672909) (lf 13288824902) (lf 14832672909) (lf 14832672909)) (node (lf 1941613) (lf 134149814779916) (lf 1941613) (lf 1941613))) (node (node (lf 47830836387863) (lf 783715955963707422) (lf 9002983993249698086980) (lf 47830836387863)) (node (lf 34638441930791) (lf 7822284272944942678060) (lf 34638441930791) (lf 34638441930791)) (node (lf 8117540287063797563540) (lf 1130512369932877872) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 17249001705) (lf 9932570644) (lf 17249001705) (lf 17249001705))) (node (node (lf 121506572181645) (lf 954862087988478004) (lf 121506572181645) (lf 121506572181645)) (node (lf 12953559213) (lf 16845438984) (lf 12953559213) (lf 12953559213)) (node (lf 778267) (lf 1071971070926241872) (lf 778267) (lf 778267)) (node (lf 3522845) (lf 129753378816036) (lf 3522845) (lf 3522845)))) (node (node (node (lf 10134610055) (lf 3318163) (lf 7969741127546529169444) (lf 10134610055)) (node (lf 7181033515) (lf 8264925054926368129048) (lf 7181033515) (lf 7181033515)) (node (lf 48933166964745) (lf 792714901499109396) (lf 48933166964745) (lf 48933166964745)) (node (lf 7852564549) (lf 1044909887320424456) (lf 7852564549) (lf 7852564549))) (node (node (lf 5436219401) (lf 810737553325326360) (lf 8707746005082144538672) (lf 5436219401)) (node (lf 3288719405) (lf 6641602572536254922782) (lf 3288719405) (lf 3288719405)) (node (lf 16040648847) (lf 16510050422) (lf 16040648847) (lf 16040648847)) (node (lf 7449976881) (lf 1153051256375050252) (lf 7449976881) (lf 7449976881))) (node (node (lf 100615985488019) (lf 963857187447791646) (lf 8781695128555888640080) (lf 100615985488019)) (node (lf 1107989974220161174) (lf 7896026214343152943150) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 135804250415315) (lf 107762541953080) (lf 135804250415315) (lf 135804250415315)) (node (lf 208914994790460) (lf 1153035863748902932) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 999886538786652302) (lf 963877534855512118) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12953575607) (lf 1130531058946473992) (lf 12953575607) (lf 12953575607)) (node (lf 14832803997) (lf 1130534363923857512) (lf 14832803997) (lf 14832803997)) (node (lf 3326247) (lf 11811618864) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1335431) (lf 3473723) (lf 2097208) (lf 1335431)) (node (lf 12148121765) (lf 963880282359513160) (lf 12148121765) (lf 12148121765)) (node (lf 140750441922736) (lf 936833944040112140) (lf 140750441922736) (lf 140750441922736)) (node (lf 193520556769360) (lf 1152998479547695112) (lf 193520556769360) (lf 193520556769360))) (node (node (lf 900803497552822404) (lf 3375473) (lf 8560172045895129923620) (lf 900803497552822404)) (node (lf 97318390292645) (lf 6420178592157042720796) (lf 97318390292645) (lf 97318390292645)) (node (lf 119311039013063) (lf 1130494776001740822) (lf 119311039013063) (lf 119311039013063)) (node (lf 7449927751) (lf 8560262102494514708488) (lf 7449927751) (lf 7449927751))) (node (node (lf 46732801155093) (lf 878296495806578716) (lf 9003083061446384140336) (lf 46732801155093)) (node (lf 16308953267) (lf 8264961087021922041886) (lf 16308953267) (lf 16308953267)) (node (lf 14295916691) (lf 1130534359360454692) (lf 14295916691) (lf 14295916691)) (node (lf 9224480056519836713138) (lf 135249460641806) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 31337759285257) (lf 963864889196724268) (lf 31337759285257) (lf 31337759285257)) (node (lf 1564861) (lf 8265042163909842763828) (lf 1564861) (lf 1564861)) (node (lf 48934106603593) (lf 972885277557686299) (lf 48934106603593) (lf 48934106603593)) (node (lf 3350935) (lf 8781388851895389683734) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2483200005) (lf 3162439) (lf 17181491270) (lf 2483200005)) (node (lf 10847144912192639614982) (lf 7084252369413516525592) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 13490495621) (lf 747682759824424974) (lf 13490495621) (lf 13490495621)) (node (lf 827459) (lf 7305586267904576503816) (lf 827459) (lf 827459))) (node (node (lf 95118293049477) (lf 3219847) (lf 9003074047650059616292) (lf 95118293049477)) (node (lf 1433647) (lf 6641611578635998052380) (lf 1433647) (lf 1433647)) (node (lf 8560226109437932765320) (lf 16845668388) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1908841) (lf 6051207673089068548108) (lf 1908841) (lf 1908841))) (node (node (lf 117108525670533) (lf 954848888547205148) (lf 7674737355146901635140) (lf 117108525670533)) (node (lf 134702322573461) (lf 8264925065921484406828) (lf 134702322573461) (lf 134702322573461)) (node (lf 119311307530389) (lf 1130531060959739942) (lf 119311307530389) (lf 119311307530389)) (node (lf 7986798647) (lf 1071934784022183950) (lf 7986798647) (lf 7986798647))) (node (node (lf 118757524668552) (lf 963865988708352046) (lf 118757524668552) (lf 118757524668552)) (node (lf 1548349) (lf 8265096218100487585864) (lf 1548349) (lf 1548349)) (node (lf 14564384969) (lf 1044943975603830854) (lf 14564384969) (lf 14564384969)) (node (lf 3522833) (lf 1153035863883120662) (lf 3522833) (lf 3522833)))) (node (node (node (lf 2617319431) (lf 3539285) (lf 130857722298476) (lf 2617319431)) (node (lf 15637815461) (lf 6715389545532692463640) (lf 15637815461) (lf 15637815461)) (node (lf 15503909063) (lf 1130537656418992142) (lf 15503909063) (lf 15503909063)) (node (lf 1925315) (lf 135249057988616) (lf 1925315) (lf 1925315))) (node (node (lf 11745222791) (lf 98966985793588) (lf 891809487940681776) (lf 11745222791)) (node (lf 131404458762415) (lf 8264961085922410414108) (lf 131404458762415) (lf 131404458762415)) (node (lf 120960239304844) (lf 14496235547) (lf 120960239304844) (lf 120960239304844)) (node (lf 15906726061) (lf 7305649320498383061004) (lf 15906726061) (lf 15906726061))) (node (node (lf 47832447049751) (lf 819741998096760862) (lf 7969930297422576746566) (lf 47832447049751)) (node (lf 65424633258023) (lf 8265042159511796252716) (lf 65424633258023) (lf 65424633258023)) (node (lf 9003002018649834291348) (lf 1044931880975925296) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 17248985305) (lf 118757188632596) (lf 17248985305) (lf 17248985305))) (node (node (lf 990895282651873420) (lf 1008905283517022260) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12684992669) (lf 1130494775062216712) (lf 12684992669) (lf 12684992669)) (node (lf 2056413) (lf 1130538760359821392) (lf 2056413) (lf 2056413)) (node (lf 3473695) (lf 17181212708) (lf 3473695) (lf 3473695)))) (node (node (node (lf 13355901063) (lf 3473761) (lf 9076545771971115532324) (lf 13355901063)) (node (lf 15772000427) (lf 8264952076524132401176) (lf 15772000427) (lf 15772000427)) (node (lf 44535120437257) (lf 1130511268542185492) (lf 44535120437257) (lf 44535120437257)) (node (lf 16443580645) (lf 7969876220142187741192) (lf 16443580645) (lf 16443580645))) (node (node (lf 1225023082331226120) (lf 864780748853870616) (lf 8707755012281399296048) (lf 1225023082331226120)) (node (lf 401455) (lf 7822194193255813709854) (lf 401455) (lf 401455)) (node (lf 130855843971214) (lf 2097403) (lf 130855843971214) (lf 130855843971214)) (node (lf 7315726417) (lf 6493920524759159963662) (lf 7315726417) (lf 7315726417))) (node (node (lf 118208171532423) (lf 783720896249823267) (lf 1153055658985029712) (lf 118208171532423)) (node (lf 35737953558581) (lf 7896071250339426730030) (lf 35737953558581) (lf 35737953558581)) (node (lf 135804250415303) (lf 138002668585016) (lf 135804250415303) (lf 135804250415303)) (node (lf 210014640652382) (lf 96767089967126) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 1335331) (lf 900825483422752832) (lf 1335331) (lf 1335331)) (node (lf 12819292319) (lf 1098963530357309448) (lf 12819292319) (lf 12819292319)) (node (lf 794719) (lf 1071986461069115419) (lf 794719) (lf 794719)) (node (lf 3391789) (lf 118759067680816) (lf 3391789) (lf 3391789)))))))
set_option maxRecDepth 524288 in
private def p38772 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x22fc3d652a5a37e224a951c83f117a1eaa950c48b08e22fb294fc27b05cd4a766c58331191d4a6e2999299918e217645d885ca52f10ac25992958096111a949c6670ede1c642f648c387ca10223d0c8c30f424a4643d861a886b108c21a528f884a113a946c8bd107d4a2e1008218a51301c404f5287879a1dda93fc76f24fd4a16211866f08fa10d2941c2a107794a063058630a4ff1c5c2f6527d866219c401f821aa4f719bc24086c0a4f30e2493bc7ef117a2052936c27b0152038a767cecf01ea039c7894ecf9d6603bc7675267820a051a919c16f0c2207f28e2c3ff23893fee7fd861aa45b17d421d84dea453070c1f6815503d140e61f2926ca02318747fdc40d1e372204441882e8f23071c0fc442184f60c2c17641cf8f461f720a7c1c10c3614bc0e74149829200540a7441f88420e7c20f478f801e1e443c74f0f8c3a225e3c287cba34a21e23cbc30b23ed021e45d87ca800f017402f806100b6022404380f12072225c7888f851ff63f9c16d87970d26001a40cc6710431001e12c9035000e00041288fcf1032403a3cbc05904b240d410580070002093c807825106e23f3c81e86710d2e1e5a44bc0f300ba016c44b8f8709d63c0244bc0f300c2016c44b8f0f1e2648cc8234f0f912e016c27584e91e35225e81c80f101e6021c044805f00b6001c0008f0f1ffa3c4c7f482db04b2410c128869520223f4440cc6710f2f1b0444a88970f221e5c3f3881904320e2c143840506213c3e02f805b245a3c3c933825909d63c5a787d039010e022402f805b24ee499c34a86bf085a016435d922b06e213ac61c8c371e1a3c7c787846309ce15842c08587245217b293bd22d2072021c044805f00b6499c16d8c3718721aec34a86bf085a01647868f0f08c6139c2b085810b1a161c2f68f1f245349dc1c584050ed618ac3c54f0f892e48a4787454f8afe118a2a0c5410a9e17b293bc81510321e343cb88b1112e1d0c31e86c090d70024000886aa4eb1cd43b45273885a12843568462a4e30c5c1ba526f80aa052a936c3c7081949ae92d8816a49322f44495247913a206281cc0f100ba017c02d805906a240e49248f011efa3dfc16d922aa0730d4407880f30112017c030805b00b2001c00090311e223fec7f382db0416093c34986b50d5e094481c90351f9e19c491486c1248e22543c887e704320a4c2659036a49303cc02f805b24923fa4933c4eb1e1149261a880f101e6016c02c922b24923ff416d8f12a49301641a8922b0d7610b4078805f00b6499c924849708c6183c2c384eb187230dc934c4c90bd9499e1a880592456022402d922d05ba0b6c12c8f1b24523c5a916c0f101e6018402d922ca4cb10ac10480570059498e28d85eca4c317d42f648ada4be1b023cdc79b1159316e62e8c5b0bd9497e92d8894a4bb21dc41d525b917e1f9a92cc52d1525495e08383bca4ab04143f6c053068a052a3cfc79f0fd902ae0e580aa90d719bc360920d086d219644e886a8fb321943ec52538be2144426f5251844200b2927c4eb09d20bb23d4c7e30c3a1ea4442523da47a1f62926c6e505d9492e43c861ca4933c3c7fc82db1fc9491e810922b1fc94916105824ea48704140c2524184f60c24176523f87be077291ec8d110f148ee09f812f005948e60958139005948de070827b05d907762fb81dca46b17d42ab523389e213dc818523190ce1872917c3d7061e105a916cffd1e1613ac7fd41fb8c26071c07081faa43b071490e522b84161aec12752298d2a483a913c5d12319486e0e2921aa44b049441c87c1913a1f02406c7a91019488e45f883690c3234443052218f9e21ea90fc8c50ffd219e8d8887a90cb234446047a38f462192409c8671106204a90ec5f924370f640ef5219861a106290bc83b10ee1faa90ac3d723dd484e36384c4a32f17e48cb521184f64792907c009000219bc21a86c1241b20dc45f8894a4170fa41f98b7aa4131b443715207861a105a467c8cf0e11481640588bb118d480e13d82e8a4031e9c46551ff815a1b5c8f751fd8e16233e46788d1113d228e1fa8b1c8f4b1e9445151fb879e475a8fcd1a5118147de1eb8416a3eb0df41d882f0a3e703040ef51f1841a083c1de51ef84f60ae28f6d1cf081547ae41487cf918a1f3a8f4d1cf0811479e1ed827b0612087c8f284d30569479610f83db0565478e08681f89013231440451e1885e17b28efc5170ae146ce8d9870ca3bb0c1c20651db82221c842ac51d98dba0a6a8ebc6dd0ef5475618b91d384f60f6c1de51d18382073a8e7d1b1105147361ee81330821472e1ed821f057547260ef81db07ba052a8e3c13b037d47160e3816d03f1470e3458446a3831f948dfc8bd0fdd46f646d840910631ea441848878f1a221c32448d78f0a235c403c8a5100d200e4688802a377041401651b9838e07ea8dbc51b0ab146d6384877b236722848d8c8c5118546be0e1830707ce10340f591ad904e46ae46887d8a35323643f0c8830fc1469e3db91a591a2233a8d1c0ad0571468620b83a106e9467e1ea8416a33b0f6c15a519b881a466646788d1104d465e0e280c507be077a3d3c7a70fa946560e080b503a203f48c9c7cf118a1ee20eec1c5026a0772208c1c503b9103e208838f081d46460e083c5039d463e0e1860107ce07a28c6c09d037d462e1c183e3081d) (ReplayFast.packedGroup 6 0x1e5400747938f26003a3ccc799001d1e763ce800ea78719743715361838a4d82962c5f325894c8e03f9322a6a701b49a9437b885a0dea9b3c47726cd093e105824ea5ff082497f42198cea0862957c42f255d4aee03692baa467071c919479787f21e5a087c1c9021d1c7e3b7871e850b083414241d9838a07620edc1c503b507860e281e08463082411846d58ee21b52231c42d08c50c8e10783228a4b10bc29241f7838e07da0fec1c703f907d60e381f4a7830f4c3bc53958d6e4e52054c20d015148ae040922aa67b0ec41d58374889f1a64212933d089d4efe0b2802ca6cb12049b253bd8d7e1da215ec7150e9d08fe34d8203276208fa15bc2b707460af2998c48126614eee34b93b126554926253842d0afe0dea3f7c6990fde492498051d587fa47523eac7d5073a220c410483f864a052a3fbc8250fed1fbe10184250fde20fc11f845506a215840c553b98bf2138a3e3c7110ad60d8c3e353b7880a0e329dac69925c94d96020927b241a4cc23e3c1630e864d943e353b3a5824ec695286c0a75f19bc34c92e6a60b17e498253ad90f6216e462885aa663108c3379330a757082c13453a1884a4e829d4c1090bd94bee2a892fa886f108c21b5371840608fa9a7c2030d364dc2054c6d301510a8610182a1059a4d3a95fc699257d4b5603e820b06e24b529d3c69908a54e9601981a1011d4e8e06c802ca743159422a533984064ce29cfc69b26a14e7633693009137226c3d9539ba54e023a9ccc7f70c922094448532180fe4c8229fc53f0bd94e5e27a85eca72b10b403f858d08c54c5e0349316a6fb17d42ac444780aa111c2a885ec9e1f017c9be48b387d222262ff8f0e80171a743658743116622e445f882511121f1c324800b02c54e4e1fb8376a723067c19a938ca71f19dc298872aa71b0d6c93c92c08f8b0d8c2b587c526a512c634084b0915f1fdc3958825115d12c62a584b09037234440d839ca7171b14333535184064d429a0c56526814e2641287c6a70f1ecc412884708a310942285341884a1a9c9a0938586b24d4a9c1c1b32703011c04f537f8d8e027a9a5c06d26964d4a9bec6a525821c443a193650fed157e3a683788ab7156c2ee855ea6df01b49b7537b80da4b049a5d34b0fed4de61eb82b2a6ef1d342ca53758856111a9a0d34108a94d862fb81da906f20dc45f806d26c122f61fb83730742105a3e1c8bd0f854dce1ae87428c83190431d937186b208fa9b7d34926824b029b6c061269b4d3404752c184064b020fcc1f925bd4c86356842d094a4c829b5c6590cb600b29b4c42506c64ca49a99341a68221122a7c4d70bd90b6621686ab094a153a150c69f08a502a616c82a101520a129b3c06126914d9641288b8907722fc44486488f371e6c41d5363914e22c645e88b0a6c3210495d535f8006058a9aec20300be4b0635292c0a6b7108c01b8436896310ac25853598f9e1f6a9abc28307794a9e9538836a6ab00dc94a44b180aa12c29a9c2030d4e08fa258c4b1088d4d46161823ca69f21149a0823ca69b1ecc9a5c825108e4aea9a4c4250d46158c22a534791321b029a2c359066a4c6693c9318a687488c420534190ee1fd23c6c78d10694cfe32e86f08afb19ac36045798afa15e42f6533d8d824cee9468892a6730b1411e5295884619dc29584368b2f10b424e92948b2b16542f18596a66f16ec99ac51b0b254cce38a868b0ccd4cc62968436a65f1a2c2a49296a38710ac8e1532d80ba058c001808ea6570d8c98c53298d4615ac22a5327a602018444c808f0f6321dc3d8437b8d6e01d4231437986f20ea41bd527d840249f298cc20326314c960c58015013d4c8e331865726431604231531f802a00440c2531d8022061a98dc203047a4ac404753198d3601a411f53178406040c0ca8359047e1f160b187f3069f22743e24143844a050c1a6c34f07420d3298ac1c30bfe0fd43c191a903d14c4e30784590b1d4c460b786110b2506360c68f570342404a0c6c19f034a3d7a0c4c18d003a0622987d06d1fbe0cdc7b3530d9c52397419b8e46a6170f9c3008ffaa6134c247af9013032a3e22984d3091eae06747a553098346065c7c05307820a0512982c02301764722981c8c91003229440053018d321b0297fc68f04614bf61498b46a5f7150c2f652f98d6a4bde36886f0a5eb029c06352f381ae00b2127c3ff0802093a978c3fd06e54bbe332802ca5db04140c352db8c96193437848d791ae0b5244dc82511351ffe96d87fea5d71a1c90452e98d3601b4973c6c125cb1e344494219840200ec1498218a5c704140a552e182820d2a96fc0a701c54b7630785eca20f441c88486f322094b6e46288d2a3c7071c8f185eca5b304bc96552d784164b5635c824e88430fe421052d38bb613ea31cc30f083d07e630981f88c6f18e42ed8636a5a3236c411c39d1066208a967c369259b2354408c8bb10214b2e2fb841083f710040fd52c98a5e29f20efc1c503bd4b1e1fc86f0a58b183431848a9917e22a2961c20d04fa00b2960c35b047d4afe3d5878d8f1a20fc22952bd803e199a95dc6a708a7109422942df85be1bc295cc42500da115295bc7e91157227445552b5862e0ef2959c20b0d6a199a958d1bf0f554abe08685790a494ab630584fca55701bc9364e1d81ea03dc70e52a98a764a5a3f3c7e7254f)) (q (ReplayFast.packedGroup 6 0x4dc2848c7f5237e211444992bb213641fe33786c09ef7136c9e687c5013a11947bd907ba15241e49a58f9f86a24f1a7bdcfd11ef6136437f90909ef711947bd907500ce1a64229928d112615f426c907a9ef74da47bd4f6989b23da27bdc46509b23da41ad8f7b11261b042be866d218242fc3a890c29ef73f4494692bb0dfe42aa7b4c065047e4dc433587f52156211495d44dba79a1f1404a809d08ca129c24e84da9a2b423c34d8f6889b73f447ea8fc700ca3dec84e8f3106a2062c0c4810d0c26345c68a85ed09b642c27bdc69b00ca3f34798936506a2062c0828f509e6b1d448524f318cde08fa787d0810ea241fa3e2c7c504b63c3c3e24f258cda1b02781c03d2509234633b84368f8b23443e293d927092a563828fd091a32a5479788d10f8a3f447818f231e4a4f7a77ec54b26e92a569f087c511a23f4454a93f31f9d2a567cb8f9b1f223e4c03382a125764d2c3538f9f108e4f4c35887f7047a0afc37f92f71f391f167e88a950f8a3c8c039919504b64f223e2c8d1152a3c0c7e88f7b1e624f649e784b11dfa040c7958f27032a1f1479a4f31a7923cbc792c07527963cc254ad33304b64ccc03991951e4a3f4454a93b38096027a999cfd12666098c0778fc8a6d31a6c35390a8a6673f449b48fd111a23dec03a90b327c601d485993cb08c6429c325932f252e152c9e293eb032a3d42853cf9b0df23e7a7bdcfd1266601d485993b29e4b3dec85388d127ca3f449fa825b1e5e095c3828f24a7eb3c0c79193df9e564f9c7934f358eb63cd27bdd3df214e4f9446893f50366064412d8fcf00ce3dec7a88fcb1f8e040c1ac92bb10860d3c0b1856b0eb63f729fad3f51e1f3f4412b8f0ea7eb3f3c7bd93f39f964f9c7e353f187b210429f7c3fb03e94f7e85393e511a23f4495693df0a1a2f029f6c3ff03e94f9e1ac934a9e631be47984f69a1123da484793652119429e03a93cb2166429a9f2cfd127da4f949f38fd0a7db3f449f693ef03664cca9f7d3f127de4f3402286810b964dd29f8d3ed26d23f429f7c8d103714fb69e680451fa201d485984630c964dd42e593b2a7d73f2c7ea8fc71ea24d147ed50b18dfe42c29f4c5f903b54f9e7e784671f994f9603a90b327c73f3423e8fd48f1b3afc7cd8f971f2a1a64033803d0f1a4a129f0c0752796429a7d1cf9b1f263e547d18f910cde019445250a7a14e3f429efcfcf1fa615947bd53dd8d0e138a9edc55323854f6603a90b29a23344468985eca3eb0ff48fa53d78aa61da29eac61303ed4f369e68fd0a7a70d641ad8fa2a7a31e643fa53cf9e56119c79453cd9e0e03a476148d180e2234400a809726352a5654a90a908fa426a9cfc065273d4f2e3598462a7933cbc2388f2aa78f062430984fca78b423c238908b08c61acc37c909291a323447e553b39faa121c7e9538584c6096c9c24a9588e2119c84f48d180e2234454a826304b642cc9c2cf071f9e3f1c7e4932580ce4c9285ad0b525752a560388a950362027a787cfd50e0a3f2254ac8d100e23f449c28f0f1fa63c1c7ea931b1f9e019c34c810508a63d4494681a311262a5444685631fb63f743a88fde9e1f4e140c881ad1fa63c1c7ea8fcf1ea2019c34c93651f9a1434787538580e2118c35990a7a14e3f529a0c105263523469a0938511a14e76362875b0ec21c7c33353918bc613f29c6c3fd06e94e163b18fdea6833f44038934104ce46549b4cfd508e23f3a9a0c07104c63f542388fcf08c61acc853c6f91fb123460388fd111a2429c85993339fa611bc7e750a784ce465485348d180e2098c12b90a7272a23442438fd4a65346c48fd53278c1a46e28e4c5f303b5429e8e490a708e242ba992d2bb0d4e0b0c85ac8470fee08f283bc60b0a01003e3e0800e91a33cb48579077216a019446892c0a637061c0c583ff23e7184c8dc51d98eba107a468c69b00ca1fd442288d1214e11c422951c9890e11bc85451958d76118a859c6ad08c53c3e34c845310864a3443288930b664c04293866926e9234623186b30df242ca223c42b088d231603b9324917f017c98d48bb88f24c9a45bc1c5239122d61e79194914b1a6c9d942a18d3e0a8244ec05f27191f1603687c4912301b49a0488f87a24762446c4752739222e1ad8f0e9107017c9c8464180d21902440c42b266521de036936890eb1094994487380da4e1240cc201103107960e181e483d7070c0f548338bf247ca10bc201042d0876100821c842b080410a421b8402086a0e8c1c103a1074e0e081d28867108c2194439884610e20f6c1c303d907a60e181e883cf070c0f342418406090211cc203047111562128454847b080c11e423b840608ea22bc42508ad1f8e41987e28faf20cc3eb47bf90661efa428c88310a1209644188808f3b20943ce47b3904a1eca40ec87710391e6643b8798908b21dc422484d914a21323dec8a50f79212e45d884a901722ec4054821918a20823fcc8c50ff1214e4688852901f23444074519913a1462438c89d116d207e45a881e8f2b22d43ca47b5917e1ed2324c8910c9121be447864890db22343244857911619222ecc8750bb1215643885d890a721b42ec485190e61762410c86f0bb1146642b8518898f2154263481f90a2131a40ec853098d0e76410839c8ff7207c1ce47f9903a0e7213cc7fb04f11e563fc8278801f) (q (ReplayFast.packedGroup 6 0xbaaa4fc60f02d2170c2c95361826a4d82a40c3dd290152761218378a937516c3bd5499826a155aa4bc243292b4cf417454938d0608c2a48c5f32399523e46a8782a91b46643c15077819241da903c3f9240d522e3c49432a9131444318548787aa106aa36d46d118d5216375948387ea181c3c2548182660762a1dc11128754cfe32b933ea8ff09c49fb547d8e321492a3dc2f9286d4936064924ca8f3206c3fe8296a8ef0f64a1552cb87b24b2aa3ac6eb0f0151ce13882f9053551c60428268a8df1ca4902546d90ba14daa35c24b25e151a63cc886ea8cf0fa43c1546587ee105aa31c3cd0e521de2a30c6eb0f09517e18b834aa8bb1a1c9ba545b90a2232a8f4c14d037d217e8f48778901b203442f54598e7205441bc5457881251568e7877aa8a7204c1b452cd86d24b343c154518be650caa27c13b0ab148161e692050ef151362f98410a897147c08754498fae217aa23c091037951168d98774a8870f4c36b877aa88304cc1a5543f843e0d22a1ec51b0b2150ee390834aa87304ec1a554378dd6233aa1ac09104d950ce3058632a863232c4128616919f233c3c2542f8c1a4712a16c6dd23f64c0c14b54178e820c54a0b542b87ee106aa14c3f50f0646a40f554278dae0ae2a12c11b23a14816902833aa8470ec415a54218a361552a0fc141082147e68fc8778a83b214446c541b90ba14caa0cc6090b7a18caa0bd2d10f0d50561fc82ec8a7b14f42f654138e821e0aa08c7892819503e09181d2a81b17142f78632a8170544a04c73906ed501e12182e69f5317cc90d4e658be6077a71fc7bd0fbd38ee7d48e3f00da01ac71d4e3f9f5239940348e3e9f53017402f80611f514a8e02f84770d4e023c9518454a80b19ec85d53d989524f62a01d3330666430aa00c0432666485c94a53ff8d02111a8ddc07723754e96353823c9e9b01e47a6539b800e023a3fdc2d5100e1fea998c037034a4e6c94a52a780664e94953933091a314c446853fd806e22ea9fdc69b0d814fe634d927aa7ef206c3fe829aa7eb13a427153f3903623043bb53eb890a41fa9f2c33104294eee34793baa7c71f9c10d483f8cf620fa9f0c61123714f7e431856c9dfb126477e53db8cda4f3e019819f11754f3633890baa7930fdc8cf53c7806e023a9e2c581093246529ddc05726e94e8690684348af715ec2ba85ec8f831f0410d53478f624d1a9c2c193011d4da627785eca69f01549ed53438cf242ea99cc6a126714cce199867904354b9e33d8434a4d7086c861d26b07111f063e08124a1831a8411e50bf83624a2285ec453268610d285dc03b051a4a2a85cc0410662086a858c06906b24dc2857c06d0d3619bc23592e6a157217442a5095808611ac84a821aa1533e7c44a50a7862e0ff41bb50a38bb6164a850c3db23dd427e0b4810ea13b0fe48cf509ba6a24a9493d5095a4b6225498050938a364b72847c0430cf6423c1989091907a1e7c10d508f8a5a10da845c4db0fc94226198927d24d60e3283dc3d7082e0eac15c5079a5a21e0283ac69b115b49f433888aca0e7183c2804fa38c1e163a7cfd25b04353e7630987908f831f043f44f9b86b23cc27ccc1331f2f0f747cac5f908213e4e34d907e907f010c21b821b0a4e20fa7bdc05f27493da6353806d058a42d27a6c2e31e6b1ad49224f33805a05dc071454787fe0dda29fc5470a7d1f163e2928e9e5f01ac9d04f2d8c36208443d4f2b820a49ba794c317068d3c9e14186669e471a549b24839836620e2781c5e709f9041e0838f0304b63f52781cfd10e0a041c12b8fc8883b0fec20e4edf8aaa052a543c5f927e120e629381468f8b219442145b38f9e4642219c069269d0af633793ba820f1f1436382670f8a119415e810720f2423c9f390a920f2423c1ac809d08ca129c24e90af213e0674543863b0d4a42ec85e8751217214ac2d98839086516ce9238865071616cc76ec4051d7f18543c54a87a11e41e41ac8f2f00c64dc43f89223217a3b745438ebf21753b760a883791d7f1d4485c86771a2b14ac2194107857a1f1423281071e463c9c034869b269e0d643fa8845047e1194336866f1e663ca4997849d1e5a4e847954107857a1f147e881071f8d2a1e0ce835d150d041e75f8edf211219bc6858d090d36018c04e809b08ca1b0411f93bb112a224c1a89097244646fc9468f03047a4aec76e82cd2116424c2538d150d6e13cc0834edf8d36018c04e8465269e0d643fa91bf108a224c95d8edf1e6a129c798909a9dbf05440ce927b1dbe0de48518a878ace2a1a79acf3121393b7e360866d0cde3cd48504ebf88ca12742598ebf2116423443b92bb212e4a34449888d212a1d4484c4ebf8d36018c9a783590fea211495d8f6901d23b7a15ec2bd1e0d1e3644984dba51a4aea15ec7c508ca3f4426d8f9b1f223e4c34d82bd1f2e4aec94688930f1a3afc83f8f949d7f11942be84d91f391e362328f9725764a34449934b27a63e6c3c684b31f3222347d087511f490af67cd8f910d36019464d8c9d013a026c23284a7093a3e647d18f950d6e3cc49b2927b06a23d3444a9223214e3c0c2798ebf020f041c7bd82bd0bd93dee38c874e857b075c2fa8146820f008c08481070bda075c06385f50556052415e834889b71f1404e846509b63dec83d8f9f20ea41cc03393ae9f3f4da403290911f3e) (ReplayFast.packedGroup 6 0x53f65e394fb99d6179c26984faa9f3134c26c8d9aa9ef00dc26c8d50a9eb19bc21a54f3848a0b9a6afcd5f090a3542a78d2310ef553be433877aa9db143c27e4a7d8a5e0cd453e479b8f364e3a16dc2db0a05538e2e686309e0701bc78154058caa1b8a977c55329c51f0633c83370f8149963f3927ca4bb47049454de588da114a41bc83725cd36fe0e481cb041602040164dbb8c0e07aa65ec3d30ef531668d6840a824b2004416400f801e0492615c47711212f760cd856525452f1e4c18cc7181a039c0788c3700de2f524c1cbc717ba260c25c8cc7181a30ac07384f1186d260e4c18bc717ba132c1d283b718b20acc1108d1b0446082497786df0cce10b41308cc7075a105c92e8307140131664c18bc717ba132c66381c9075a072c62c82090d1201241308231005a10b48cf925d14020c044cb4c5993062f742658cd1198e2f1c5ee89830996303465e83b7075a039c62c4cbd997a33445f1c04317c5316661b8c4309e213ac174825b18b130ae6158ce69b4336846df846b090236ea6d0cd971b4a11d46d04dbf9bca36fa92ecc5919a137962348de4983f11c423e8d9697f705d45fd477d823e1df25eec3b7074a2f741598983183e42ee32986610dc5307e5e385e109be07240e5842b009600b2604c3b7075a072c0e380e309ee0ba25fac44929c12f9e33e920897bb07242f081cb29e12f1e6048bdd178e331c60f8bf497bb2f744c183b7074a19f45f386d104aa0acc3714cef99de368423f8dcc99df120c2448d9a97ff35dc0d28da097f71d341bb4be7978e331c60f8be697df0cc453d4beb875a0ecc16c932106ed2f9e5f786fd17f52f765e385e117ba137a5f1d405242e4b9a5eec1cb039249941324bc79812339c5ee83b719de0e945e382b3179208240e481cb085a49425eec3a5076e2f1c1598cef075a09541748c42978f260c66384cb29da2f1a5ecccd108da335a5e6c3a5075a105a5e4c5e70a052f1e6638cef130619f45e386e30d92072c0e486610cbe00b45e4875d18092f265f38bfb076e0eb45e68bd917920bb41638bdc97b313ac5f5869f04aa2ffc33b803d08462f6410090bb0fca1fac443925d0e4610e25eecbff074a0ecc12a8bd917c60d24146833316692f365f38bff0cee2fec1db83a5075a17841d985eb17ba0ba41628c4317920194a798053179a15741a594ef17c553ce5ee8bd92176470499c54ef8a620cd45b54cef93061b446778d651812339aa63c053298d33be6048ce70d52260c36883a5076e0acc12a83b7075a1bc427882e69813260c6048cef29de132ca74c4e929e6121423c94e8a9e72fac2358be6a79b4f34242848b1b354f365f7847d17cd33be6638c2b8df633ba604ccc7279a03c466394eb181230aaa77c5e103960724a7794f1a4ca137aa77c6bf04d9307e07b80f1183d53b60788c0ca9d71bec66354e18bce13ea9e6ccc7279a1bec5fd53cda79a2f9c66394e10e0a2fbaa70c4e917d613c49d7806717914f365e38cc70392072c9328bd9279a1bec92d8bfb112a072c0e4926517b219c498094e0a9d313a46cb54e780aa4c1aa72c06108a9538e1a2814ca9c32fac38284e917dd537e36892b2a9bb08241058266a9af07240e38581030d4fd633786711aa2015c682536b8d2e1b02977c1c90396198c9774dd780c235a60d2808e9acb19f43714d4386660d6c4e34d1b8392072c9b54c278f3e1922608cc270431260e6638ceb1306304468d8bd49a53470410c4d1b8bc2012c2724c5999ae11ac6734c1181e23044604cc5901d6302262cc0f709e2307a61fc4850869309e3f587b12735305e2758dd6872318041c84c1380be4ce2608c6f719dd260e2f081cb0392316460b8c13074a0edc15c81c9075a17840e584e5085600b410582e9188630fc4c18d1b1822309a68dc28d0522346a61fcc3f058e0b0c6a14c3f8bce17842f58c3f058a316a621c1cb038e038a60bcc13074a0edc15c81c9075a17840e581c71aca305c6b48d0505261394215802d04160ba46948983059a038c6214c13874a0edc15c81c90bc2072c6098d65182e535c682829309c61394215802d041634a49fa82191aaa1f94353806d237e08f40e3894f09e2034462154d7839217840e58c58982707242f081cb1826316693284e498270eb41d283b70572535ca6e82e718b2537c608cc1318123044161828f1305537e1d683a5076e0ae4a6b94dd05ce316414882ff130553762f094db89e2138aa6cc3e70815316661385e109c613c40738c58a7eb17849fa54d7839217840e5820b005a10ac27249838392072c4c1898100595356217842d0b21534e308874d0302164aa68c7710bd9533e106820b05cd53362fb80a70bda0e9c0ef54cb82f205fc01654c98bfe070441054c7868a5282a62c42b09b9530e1ff861103021e42a60c3ff02da07d20fbc61102de07daa5fc61102de1e42a5ec3ff02fa07d2a5dd4af2442186aa5cd4af296f488430e54b5818207821c8c1eb053b48f430d4299853a0e4414c54b3a34a46ac1fa948303d61b940648502a963146c30784590b6e4c4c2c88739262b054498a54af879e02d40e854ada29a3a642369160a957091c1bc477d8e521df494c94a98a2e168429b54a785f21bac88c54a5837a1d641bc54a382660d3232ec6850dc6197439b54a18d1a08c2177c60f08c2140a175c2ef0756)))) (q (q (ReplayFast.packedGroup 6 0x184c6da42b18d120ac26dfc42d1b7d46560409194a5c3015c97f528587ea46ac8d29284a57b0feca5f52858c0e42f40f4873902a2164a931c41103be029c91d5259862e4b8290bc607118223348d591a5106207aca4182c7207142f61fa8782a1730f4c3e791b123a250ec9e050b5823a42461e991d09e07090c9784ddd8c06504a280c5110a0137461e18301080d373630391ab234a07a41ae87829b6b100407081fc9b5717fc30d4da5a7ba137a611c5fd0c3530866118c210bd936860c093ec9b3717c4288862e86bf46943c287810bae0d7c40d4d9783d638fc07f400f814600e40074d7d8c0a055c0f448b5860a22d26bbc6010c3a222443c86e52356108406481ea91470fbc4514d5f8c3635663e587829aab0ff4a034d518e6a513a69cc16d07fe0dca69ac3b10742087c15a4d1b87b6346a698c3db043e346ea11943e9a3314442714d0d83a234163eb88cd0ef533be03c92d6992f325c2804ce780aa4beca2e4ce187a6074264bd2df00f613ea641c353059d0ac602782b10461313e2f684c90a01312626a85ec98771a14a6f4c17806e19bc45d86990cde4c0401b88951126488c94684370b425392604c03517ff19c445d483fa446496c41f4bf5a7b2183c34085970bea498a5ecc681093602049ba90b3179317d48494a9580e204140d6818a906f10ec262479f86b208fa083c077031d0226044810717a912966688ce108d2335a083cc4f19d607240e584a51306134c26c8107041600b4216825b1529041e62781cb038a12944c180c7050e33ac26c8c4d020e11940e3879f25be302415f8c17086a30ea3cfc4a51306313c6758c4d020e119426c8bf503960714063828709a620dc21a879e894b0254083cbc7189e129467585e70bd6134c62684d917b2346c03a807300de01c42c8810717fe36843548bc897ff072c0e280c7050e33ac6268bf5086a31225eccceb189e136462684d317b22a542168dbf04cd2a5667581cb038a031c1438c4d094a36845fa8a951a32369421ac67b08692f666278ceb0396071406386df09a62f646418bff29c1320e2528ceb189e134c62684d90396071406386df17b2096c0e483a50bce0eb42f083b30bd6071c04f8cfd0eba1d5c2aa83490b1e0dd40a6818f03712f6612d83b70bce0eb403a8c0905ce1bc4280483d8cf6010c5ec44a5907a12946278075094e346c60fc4630b86027a5f7c155192d20f60448bd517de33ac627883d1906260c26c8cc7183e260c6758c4d1529307e60f8db508d6366a641cf03107b20f46754bef97de339a627c011008a260a626c1c503960ac40634c499b2e34c49928c48952b07140e580c7050e31343378435152931363828d9a9877365c5f58d30982f179c2f085eb1a2234045f5c06d17d510d6021843497eb34146a8804318990a8603682a097b3234419b9090906f366c0778c488f3f3f440778c3a894b02245ea44a1808619ec945408999d620dc044879f09422f642f384a500f2140a5eccbff094b260c26c84d309491286675879f011202145ec8bff17ce12844c14bd98112538467588370112132c5ec4089978e10b40448dbf010a07240e58bf500f600b4104826497eb33ac21680891b7e1e7c35683b7075a0b9c97b85e7182e140241bcceb106e20f62698bc6906f20f441b8cd6907b02242168dbf107a30246278cc6907b331c03d8c4e906f2f1c675883d19d62f1c2698bf5178e11246638ceb0f3e19f42f386d10dc6134c1588c8309fa33bc07b8d39106e53e2677c1cb038e0b8c03c80e2989f03dc6274c8381ee3f42629c02125792ffe1db83ad0da21aa43788bff09e253ca5ffc5e717fe1bc2626cceb038a072c06382870562341433d8435886a485c9454bff81be13f2250c2b104c9022666380111306022425094fa97df1d8c67e44a199d61e7c00884a113052fae35390b4894b1294236847f1b6912966cb84731b350226042808904663132250c67d0da2030c37140898f3e00444c1804f009a01441db83a50bce0eb42f083b30bd6022466084a5094249cc275924f24561d341a38beb0b26155c0ba8c8318a634346bb8bff17dd320e0088983009a31b2629cc8301d6314a641c1a124b11296044879f0022260c027804d00a2129407b8c82995319ec85c4c839b36320c7e88d7d211e3732252c011074a0ecc16c9321094a0d1c5f580f719063f446ee8ca91afa0cc41ae8b8c989b00444c1804f04c902263cf80111306013c0268051189a11fc67584d319060224046847f08ca42cc2b08cef1fa20b64990867b1bba32a40818d7d21720d7462dc7e50f86058a626c0111306014407b80eb189a366a3cfc08519d62f1c3cf84d91abe34d424293cd29d2316a69ac79f178e33ac26c8da508fe134c6e8479f8f3e339a62dc6fb1b5531362758c48982f134c675479f989a1e7c6638c5b01d6305a62dc4f709d23564627c0eb189d305ea7585e70bc217ac60b8c5a989b1c14663479f978e33aca7e8d550f3e20f601b84d919a11e7e67581c50396313438284d3018e34d414382b1107a1e7c7e84d35a9ea53e2626cceb0022313491194f50e0a53e2626cc4d10824e9c66b4c4d8396071c030805f00b634d462682e301c535566aa806119d653dc67581c5039642f426980c709b2356414382b11aa24a14682883d0f3f1e7c40c50bd80a235449fa86992179) (q (ReplayFast.packedGroup 6 0x580e18783fb233d580623286c0abf30c5ca0383db2b361cbcafc55ff84da099cafec07325ad3cd60398f34abf71baca9291a9a352520aafcd59d0cce1d2c1248374ab0b1014ac255f78a5e1de2afac78b203d57ce3018dbeab0b465cac255f18b5a06aaaf7c0bf056557b60a891df8b42477aaf5c74d2bd306041bb55e782aa0da2af2c1510f21578e8f283b1068d57863039228a77303149dc55dfa7221642ac2c3072b09571e18b959b23aa1dbcae355d187c60e0c2055585ab0a527c1f495d310521e2ca4f83c7203e5534ae855dd96662f245985585862e0fa41e3840d105246c4ac255dbabaa062aaecc78b29f9575e1848ff6abab0c640828346aba7103c20683c52ba3291c1c18adeab9f0f1c3bc55cd85e2094417655cb878a0f0c55e55c981ba46e2abdd57b0f01571e18b91d507fa1dc412655c58b8605bc0dc55c38c1e4652ae0c73502760d32adfc7392b7b1b943c355bb82ca0372adcc0b51d8d56de112834cab6b04448e855b1826e0d1aaccc06f00ee06daa4fcf99293d560e39c85c30ecd527ead883172b320c1ca4f83c704863c0c69c815102ea56cc1f3840d104e20a48d587cf03d21814ac155b39606538455655b1ab320c1ca4f83c707d21e2c2068827105246943e795671bba560cac3901f1b9a5602ad7d4e115bd56b6a8488daab5742f4ad4d1a903d1502e85e940b03d1569e2ee84e4ab4b1f3c18095a0ab470a54108834cab07560c57955a190521032acfc20f2a695666183878b29fa527aacac3e92b294936a41924d1b75561e0b78db4aadf33f467f91d49a1b02b46865551a4023382850d1b10f9e33843bd80ad0dae4282a8dccc723a9527e3c583072a360c1c1e383db07d21034414949f2a9a562c565554da3621f3c8e893c102221c84aa6549f860e0f1c1f4840d105246c43c5949f2902402c15395372945527e1f48307078e103441391ab2a4a20a48d891a50f165664a9b94072aa2561c58f86eb203e527c1ad8780aaa30f1c1f4840d105246c4a9b956f0f9e083c1d483192aa20fa42068827234a2b7c4a58ddd15e60374919559d8ee209fc1de559b87b608b43998348ab330f9417d83c7081a20a48d883172b0b56143bc55258c0e5492acbc35f05a1565646088cd1b9a54229dec73927794efe0b593beab27223c5815591967e5384565558f8dba09c414b558d900e0b5aac3c3db2b0e562e0999589818a0762ac3d529060e0f1c206882923621f3ca9b9551155a03445655551aaa24742a4fc3e505ae527c81c422b87b60ef41a3822b258556163909406ab0752bc5b15581960652bc556557f967e52bc5655567aace2d4a979c1652895037606e92f2aafb0c4c40d557b87360b2c1b3557987e207aaabbc7db2aeb46c43bd53a381be4e8a8e9c1c90632474aab9c3d32ae355ac8e8554181b65502ab7c22b026e0d32ab6d0d71f7e0d6489954b5827a52d2a82c0d107e25412ab5d201278155a640087d2aacf52bc56f5565825a04f40165563a3d61032ab0c16d1b69557e8d6840caabb46b40f5555b813a05440dd555987ca0f9c5885557a9961e42a27c5bf289d55561199270aaa702b4670555182225532aa7c26f0779553610f834caa9741a482e86f320c955261d883a3076e3c9aaa3c245012a09a2aa2ca9b02be2962aa1c3b107460d22aa0c0d5005954fe3c891e3031554f65448bb102ae2c7aa9dc31b0e3d1e6e3cd8040aa732d4c1c18a68aa6f1c843bc5535863200b2a99c3db23a647c418d8666aa3317d4a8c4d0587a23414a5755318276545aa97c12d00593c9e8f88f2707793ba617d8301167d39b68848e6d01e63ba2a94c3e52a5154b639087769d9f3b3c7638ffd01d23c2aa95d26d25be4792a94c3e316f1549e05391e4aa4b03440f55523877a47c413f8666aa433164914551fa35a101aa8ec5f92096134c0ef47198e32199aa8dc3112015546621d84dcaa2f10ec2e4855aaa2b0bec81c52638bee498aa89c27f0da9544628784e0aa1f171ca74550d84f60c24a7f550b87c647b2a84c8310815541e8e09370a9331724a4c55058c0a07aaa81c50f2459540628784e2a9ff0f7c06282b8a9fb0c2480554fb82a206e29eec3dd27b953e60af860503d107861ed8141018a0782a7bc13b0ab553ce2e3814129d153ae18b824306e953a621d855aa9c347ec90094ae849b199c3a5824d06e9535e36e9064a99b1b1c3b6474b8e8e1d2c333549f9006209a2a3c3170a8d51ee1ee8410a8c3087c136544f88b21652a20c3f328f550b61e9942ca1371a6c84d4c1788d6305aa1fc1c5299935a602f8d689baf11dc6eb4c1180763042953c481254d425633d9094a877120479853af88d64eba982c0132609496639a92589b7f0fcca304bd99b7e2f62a14c66d26d537960308de48efb0f343be54258a46527aa11c6072851507e1ee9440a8270f2ca12539b80624e6aa03c3db287d3dee2468f7aa7cb00fc9f2535180ca4d4228cc4290a3109e610282788f2b08143ca481f884e207a263c427098d2076213881ca68b06549a250bd8c0e42f26eec3ef1bb914063058500a7eb182c6cd4d198be23462973c04325cd31360278c4ca7db1ac497b53a580da4e929aac07f29ad234624193548083010446853dd8bee507a77ec0551df94f1603f93c490eb01ac43a53cd87f64c9a419c1c510654bfe1ec81dc9b6b) (ReplayFast.packedGroup 6 0x55fc17f956916b60f14b1e5643a39e1032b20c3112c7f1e2c805563d87ca1034b1dd1cf278158e65c0963516b5582e17b8271016a582ab15c3fb2371588e28581008b1358ac390808b05fe588c55e858907a209c41f986dd0eee2304464880310021e9416a9637911e58be0748708ac47588cb15962f2c6b02d4b19c27105fe5832b17c721011629a49e088cb0f4e58bab18c611030207f2b17d0b50e6a2d82b15c721011655fab14c613238947ce06491f2a7270c5c9c956238e42022cb1192bd2afe58acb14562d8f4e2362b15c72107a255a4a9b962715e558a604587212c4655fc95e8abd16c64f04b13c8c12c4b4694af956238e42022cabf96218116587eb0b95b2ac1b52bcb05c7d31002223aab5d617160555a6ab594ae990755a414a48078fb61f7c3fc8807190556bead78b52a18b02d4862557f959655acabf560987d607043ea55f98bd2177c2ab55d5a3d6102aac2c27b06120ad20b5c16b27a954ee1e29533823a4742a68d1ad2a49461e8c38a76a9470fec20d51cb8d6a1bc283cd0792bc1428635a959d0de1343630383f5062e0dd4add87758e720544ad545898dd62b2a045c08b0b120fe4ac283fd1756100459383ab07520f6c10f8309280e0d1c15a87210dae428454895e10fb646c43ba45898b1256146868b8101160ea41ed821f280e0d1c39090a11522472c12b878b2c2e1bac80f8e61164e41a40cc86b51f1e01f412751cbab0a34345c0878b05fe402a850c133294655ac5734589ab0a34345c0808b07c20eb41d583a907b642841ff8bab043e0d1c3c586eb203e3fd4afe90690f020d64837933f0d621bc44698f8f0c261d3c368954d0b12472c57381d729a1528e088813321222b9a850d5851a1a58645c04d0d81160fec1878d0d232e2b2c61dd617155908b629087450e5e54ea045d6090116090cac295d517565754ac295f9164e181c1fa960b2c12285c045827b07b61e2c67e960d05da1b9435a86ed2b52520ca99815511a6193c1168a9121420ad45738c3b2945583659380c903d61f6c850960cac135614aea808b2c1658248d48b26ac13022c13d96092c170c2404555a987ea181cad49482abfb3fd41ad901eabf307ec0455533aa664acaaf1c5c30b29576e2358e8aa3530fd48d450a187a64282aeac797011556ee18b8372aae3184ca95c79100ee46e2a93c8c1234a3772936c10f1e7b178c3c84eb581ba07d2711ce231d6a03cc79e4e198bb6140a69ace231c3203a47354d0d843e0f6c1e98d0d280e0d1c39081112ae134361e983b11a6a479436b8d0c9e2f49b496f82b89e2b116438ac60f09f5022eac2808b07b63c5438a8247082e2e045098a171e2e2c9ca9580d1186e57e278bc3db2b0a105c5098a17038e57e278ac21f0e2a0f6c20b8b811e2a09b4357924500f201f40fa8b2701a20bfc7854f1587b6105c5d5821f0e2a2e045098a1700e63c545488f17164e54ac06881551e0257540c24f179f3a549c10f83db2baa582c3088f172371549e10f83db008e0114af14f17a9964b0ca934f158e2a01ccafe825b24560f6c20b8bab1702025c04e8bb72bb62c9ca9580d11e223c7c78b8f0d06ba11d478081b11e291c561ed84171426285c10f826504ce56ec5d5831706ea0dcca0383470d56575403887150cfe011c016866703965672addc3db082e56ec5c0561d808a027aaedca13142e026aaddc21f04ce1b1c5db82ff0a163fdc7f08ffd06b640243a98d312a86134c8f2558d81a23c220f0c5f703c11c2e285870aa327004c0714bff97fe2de28c3d5fb14b145be29285eca18b33848c980f8a0f31f8446c90bc9f8b42f41b18fe29d632de45c48b111cb718141fa8ddd02be56a25ffd617163d0d4e3758e491cb60d4c1ad8bff1cbe38843ab93ed09e2395c72c86ff1ca53aa619e83bc984f142c07f4bff87d60d6c16490788d93232c3d390b48137184c3c895bb2371022e1799585061e2e0404d823301162c9c1f8958c845701e403e8f008117026c12b82592b0a0c3c5c08a17043e0f6c0e38c270f161bac0458317048e09241a3959d02521bc4705822a811756145c086eb0f16064450a8a11050e0c945d5922b2c3a1b243b585c30ba22ef45db8741011643148c38bff22dd309e0e3809b04ae0964ac2830f1702087c1ed878b0dd6309c18b82492b3a1bc48344c2797021bac5488a1514220f6c1438325175648acb0e876b0d9202345db85bf177a1d040ac8fc500fa576a364cea91d5a398c74a8eb10ce21ad437886990e7a085c3648c26ac3b4b5467781f4ac370664752409bab0a0c3c5c0809b2c332c9cb0bc3f12bf558562e181bcab170f6cac5409bab0a0c3c5098a17038e57e4ac2830f1702087c1798bab0dd6026c04282690d7e1b1c5db850b011a1c2c548889f11424694aa68ddd15ce2ef4b09c1332b89026e187878b2b0a2e043758bab07d6087c179809b2c25583e469878081371e2cac2821f07b6407c7fa83590c263e3c8dc95d50192026cb07561384d239e473386bf0d8e0d6c5db87810a1647f2b08c6c704d1583eac280ff0f725534b06d19715cd026e5098a170a162edc04d80dcac1701c40c5554d87a65532b04c0e105cd563606895250dd656343ef422b87b60ef41158137258546a613d82e72406032437291a91b75581e1168d1a8f93216c3e4560587f6105aa99c76f2a65))) (q (ReplayFast.packedGroup 6 0x565ead68784ab270f4418286dd111e4c0e9818776ab1f1a24371557b8e821e1aab8c3170e661cbc12653578ee24d5aab5c6030f091bb637686ef0ccd55a61da8bc8aaab146c2db95398bea10ec2aa5537a34a54dc3729482aa6f0fb40e191ab234a36ec1b080c9103609bc176552f82fa05dc01654d18bea39b2711cdbb0fb61f848d888d90ef61bdca41436187de181c85e836103d134d669a8e2301ca03b477254b58bf20f74a5a54718a4617b2a0fd53916b53bfe1ae81a6914f0f0c20642cfa356200c0f282cf02a208cc1b942d5a7ba0f740e285f91f3220cc982952f28f5033e77f83f3019e0b54453878b07f60f7420b82f328e20f4430991b901ae0324a958271011607142fc921d106651ec056812d283e5344016952d8412083c1a454d18ca2196432f91e10de21b8c36e86eb1c01507e045875d298e54dc46088c910061ef4a0f5471a7ba0fec1ee81c5011626a44d285f91f3220cc982947b025a55c40164eff914e0b543c583fb019e27144e083dd0c2646e42fc88331dfe51eaa34c721022252a2a0fc2cf01f208cca38540b87fe57aa7b5c1c50bf2478271fc7350bee3daa453c2d501161e2c44f940b1c7e0fdc1e8827105ee1b7437588a69c7f2ffc1e8827105ee1b7437582951c7d502e045889f05aa1e2c58883d10dba502c18b83f7230e38faa05c08b113e1b741e880cf1f3255dc5888a772bc22de28c3c60707ea46ac8d2940aa23b134c64b436b868e1a341a542d585aa022c188836b20153dbe1ff83749dff04b406e48078dd6201c96d91209dd301fc0c548078dba1bac88e920922411d963b2952486d73ba41b58b808e17534411a441986920ef4108826f052d0b5604580cf07ba528c44f82d507a2106417b82710e161b743758807114f229c71fc8c10ef5229e1f991a510060a543c082d117fe1ce4aaa48078dd609c41e883a907ee0d2458f8211052a1ff4ac7470b819e0f74a5182d50e1610641f991870116201c44f44198116033c1ee94a3113e0f4416a870b162229dc30386dd1c7e106477f88a69ed705047364eff862e343412883489c7f0fdc453cb792aee48a216ac0cf07ba528c045889f114e2c4417b827107e60f4436e86eb2a5a2304464880310021e9416a962f2b25229e453808b019e0f74a51889f0e4238fc403c41b29460fcc1fb952501a209c417b81c303220f445ff8155100e3c347c0807725be490c0ec4e3f87a2181c1fa86dd0eee23048d591a52bc207a485e8b791907054439c9392914f033c1ee94a3114e29dc1f99186914f3e64067489faad62cfa3b2c7e107391c4e056921c8e17507c1d494868c93099c13680732489162671f80f886d70bec17b8b5a819f022c0678abd15960bdcb2080cf01160d4e565833d957a1b741e8827105ee587c1f986eb07f60cf416a957510090cf637583d104e20bdc064833d234a0a54af98adf2c622bca19ec6dd0ffa227cb1b429587e6200cacb4237826e56da067c0cf080a022c7749640846b0fa420640cf8116033cb1c4215846e08d4a34411980ee0612089c3eb234a203cabd881a819f55a41ea85890116033c18b83490696084408883f705fe0f4cb0f91d10f9a1f4c8d28801022602d4138829482270fcc37595f30f02568c5b140cfaad258d40458c832ad20bfc1ea81c10b120c944d389a314d22d4c1e983eb2c3e0fec38586eb019e044c1898319067a0d3408891d10f9a1f5c8d2881b119a36fc3c0811904ee1dec2fd873d0e7e00bc02680550dae1b6c8dc888709c21f9427882151fb10cf618c831307d60f4c0e0822504ba094419e811911a623543e7881123a254cc5b085f51cda2d8c3a0815906d2067c1a94119934a26a46df85fb2b91044e4d289a9069242e411288d32be636fc5b185fb23721e4406b94ca819f071c04583d30b12033c1a6834902220ed418c91d10f9a4694af98b631792051c008804704ca09b43579244819f071c0458b5307d60f4c53489a3134e07042c482250eca0c4c1da8319067a033c8e88ce12a66046408980af16c217d445388d311aa46c43fc88110f461dec9e082770db639b45b186030e8205641b4836b034608dc11a85710f3a1c4c3244e6d8b7246da453d5f317922d8a067c6eb038e2d4c1f583d3134a268c4d389a903821f343eb91a510362334af9878104ee1dec5b1873d0e7e1b6c5e480dd10762d84420811d1dfe033c16484571ed648ac7b747658dd60fac1e9808b1346269c192834b2172044446991d12be636fc3c087d716c617ec39c873d0e7e23343bd93c10db61b6444388a70e56149c0a392670046007408481fd018e164c2cc85bf09ee13ac04f8e6c8e170fec0458a6907aa10640458b5307d60f4c37595b50636572c1a6811123a21f343e991a50f4a57cc3c08b630e721d9c3b285bf0d7e1c2c5af55cb84ba097c3b687650e721e0446987cf2a662d842e385b916be1d3c04686b11d5956d61a490b904be234c3b287390f01568e39c95e8aaff014497a556981165642641c08b2c720f540e085890116564417f8c8301165644b1083fb257a16244d489a516c60f4caf988d30f9e56d41a682250135320e1e7827119060c4c1f9881b016a0f3c3e687fd2b6a568a641c0b5079e0d241a58211190656d22c4c5892ad22b9c56583e50116572c7748abd0e421b7420691cf0eed55a62c487210116) (q (ReplayFast.packedGroup 6 0x7d427b84f1225a44cc285934b21a209641288257226e42646048e78a143044419b85cb213209740dd436daca20cf4045901f06da2dbc53b838517010db61ff8351038e1bac83486130f2246e427b84f1207e412c285934b1fea0db4850439b87360c4ca6056598442030c15b56578c961bc2b28c33d2c730c3c1fd91f6ac6f0564967561f863a0ddab04c5b9266910662128418abd30474b3855cb811646bc58c55b388ee1a9c45f556782463aea8fac2672ace09aa8d7c3e90c0e46bc20680c9104e46ac8d281e9217a520c0a887390dca47d2ad7c263037d0a2e14592d0a4330fe490c55958d5a199aa37c3f307de2de29e8c24323e9106603693d127490cf620c833d28dd5256363826aa8df2ab4a37949515be022c56a83cd1cb62bccad7878b15ce33fc67e95952cad56be556946f292a2b7c55e83050dba022c56a830d07f202246649658a92b2af4182860707ea47acb1c91ab234a07a485e81510e7252728f5c3fd04860c348f587e111b242f4a4187390dca52528f5c30d07ea181c06781e9019205448f58d54a8df587c5654419867a5384581841916a6022c5a5831507da181c72d8b630c1e56bc8d591a51b9a07a4af090bd28de0544ae58739266e2d82ad7c08b16960f4c3e688c123a259849e0811116c217d4ad1c7211cd9106619e94e1160610641f3840501162d2c1e983072b231034414878b21070d9c80f4419867a5384ac88b5b061a2c0c0458b4b07a610643e683f52106388e67080e71c455646a70833d113d505e58c837f163d47ae1d88f028833587cad9959108320c34888c3fd2cf13ebe0b6949c8e7f0e041c28baa86cf0f4cb344353863a3c0a19ec33d06a62af4b3a83cd2b6e2b9c36e95e886a759d41a983670e7d22f628f851d06450d9e1b384192b5e05440b7831506fe4b3cb1b473f87a61064ad7967506fe597c8f5965c86a70d4c0b6836787a656dcb3a8419046a20a43e791b123a24f0419a8db50622568a1a9d5b7083259d4b2e87cf1052103c1c295ca867b0d9c39f808b06a659d4a0b833d15961b74182830d0486468445e87510eb21d5c3a68a4704ce09ac57992e100921df41188af10d12156c8739111260e06747d75417a9c21cfa8d0c243061a0fec8d04353acfe505c1a9556780925282a60c37504660b42a0bc3670e7e52bc3e98801016a564417b89a384e2223a39fcabd03f61cfa45ec16d11791cfe0458b4b167e1cfcb2e87cd0fae469446695f328c62d8c16b8b608e7f1bac8e294c10bf613e46df960920310d9e04581fb2ace2af45a98b4b1346269c59f81c107960c541f5836716c6184495e8a692cba59f408d87cd0fa2044ca3796511eae206c40587390e7e1cf45b0872704ee0ce444385b90a361f942c9928b005e4c1a1b3c6eb07d60c541e581c12be6180c3a088d311aa4694a0b87cf23622044b3b827504ee33848e893c106ce582e05881152ccd58268d29676aacf07ec045956716de58d456a556783f6559c1a983152c125642ab3cb7915be582cab352cf87de1d049678ddcacff0c3420f567dab960e04ad7567b84960b9a841c8c128c61f341e6808b29c259dc8e88ce127821dec5b080ad066e1b5ca0f92e1210559563909654acf346ac8d2918707624932b3bc3d301161f3446094af23a24f0419a8b4aaad309ec8ff88d30fb6493216bc1c72ad10b4e16b839705a555a6ab4940aaceb022c56a94e11695509e1379426ace70f4c0e087db0fc246c43bd93c10dae0cbc15c826f0739509ea13877aace32e8c5e48ba0acdf1bd43bd566d8dae1382b35c7210ecd59a63e791b123a20cd49e056678e4a1c9c10a566587de0d941b381510e721d045de86110e2f170c98893370ece1dac38b963b8cfe1cdaa94cb81170e58eca9484070e42209c41491a50f9e37748e88b890bea04447365663866e4f02b30c3cb02464742a37c12328dd597e1f1840aa3ff0f4c3e791b123fd49361fa924cacbb504ca578a68acb7011c0a25659879a54dc72d88c115e6595ea318bc915e153e61f694f8a3ff33848ff877aacab172c3b3416582ca0c8ab29c6ab0e9d51d61f99474aca329a408d9204ac1309c41e89609295d58ee5c0952915962e04b1d8406ac9f1cc4333564d885e10ac2aa564b809e01341a3564981da392ab17c11d1c5157ae1a58053069156c60138019018d560611295b0a93f181c1fa81e89b770fd46e640cf87ea36ea045c0cf03f6022aa0fc5f509c91066a708b5a8117507c06783fd2bd6022c1219581078e1e2c67f8cfd2b6e0c5c686949f046a2c0c1ee88290dba4d5c90f9065045e1062ac0cd0d164d527eb178b03164e56041e8949eac5f58bc8c3963987a21f3441394af046a2b9ab17cb5b078e0f9c2069187104d57aea0f80cf27930c349e4549fa3d608d2a0fd49f2c72507c58f8b2714b20e0cafa541fac72527c045878b2c5e407ca0f95eb1755507e045941f2c8f0fb41e88dcd2c8b23048eb563d881646b4af05639819e0f5490356318c1e4782a4fcf990116527cb1880cf061a467ab1bcaf329c22d8ab18c0cf01160fe4a4fd49f16b65384573562fab6e58fab10c0e109f957ae5a986dd078e0bccaf4d4550469577e14080bb0155572e53494e1148d572630795deab6f0c1c1828b5aab6b05640aa8b32ab5b10ec91a55a38f1643b2117c6850dc504f609e822f0699) (ReplayFast.packedGroup 6 0x199a8c9c06f2326027aaf7c243267a3552af4c07d2489579e97082310d121372af2c0352b6556d61ac8f8e820f572c0834119ab960462aa2d5b52a89577611095eeabb317dc2ab55d3817e04c40ec436f88ca4d2a085c36f0215392e7638e4b01ca3c2aae5c023003a038a38cd1e10e3217b2adbcc53004e038aac4c4f709e212eaab4c3230779555e19983311ee1042e085871b0645551e06f82eaa81f0f2ca0741db8bf204c40ed51bda37a3772a92c6132bc951de39a9438a8df1844aab541787be56229fbc3d707f20c2cab453f387f63e72385c3ef0e15365e0688d96a7330fcca9250d1823643428d7c61126690a261e4828906660c9c9f951398e9a061a61dc3c10675201e8d79139100e1014045901f060e57641f483c7081a209c41491a5236207eca0b8dcd217a2e445a98c3b0e720e1436e8a892caa1dda949c60f250948ee108833883b703040ed51afa272090c4038307235e0f1c0fd95caa35f201c89c8405060e090c1e091af2c7e0c241f483c1081a20a48d881fb23ae2c0a904c203273208ea89eceb10e6d44e64038405060e58fc40382ab080a465c188511d878e1dea758c7450a42163a5ffc5f7212505ae06e816b00592eae35b929296b7047ca544a1784e20f243fc441d87b2107244fc3150702579a403c2ab100e227c8cb8b270116285c5d58e5b177a2d6c0e2964716b61b745cc8d9322722f245dd865d178f1ca489e4a17964e585c5c087750742285a3bac3fd04860fd43038f030eea0dd250bc5f9203e2d6c36e90651426285c0458b992a3a077c208850b01760ac45db8fdf0d8e0cccaa3906d2476197244fc63905560f6490c82ab113e1b74a3b946f17fe2f1c758860f20ca4874904911c978f2f1c18a889f060a0f4436e827119f64fdaa3bd47705552f1e0458bc6aaeb1b741e89574a41348243689656a7ef1c4c9fb4807a32e574cadb81fb16b62e041888806aba70f64a51433d84420cf2a8fc37f2a3d568e3729508ab2f0d9c3ed55919f9655eeb3191d0aa53046c0a28f54a84f009400f80e2a26722f41de436987020da238ec6d7056d0cf606182b285a71c74291832285570cf41559133284e0b4a711c3f52c790b4e184808b0f1658fc80f95292af60fd4ac182d306fe373457387cd07a6388aac1c30904860ff48d4557b860e2c9aa94c30717315426184824307fa480aa67c3e92b2d3bce77980f501ee387aa60c40101c2533a169c08b17222b7c5d5830705a54dfe9bf82649de73bcc0788e9ca84f07ec155524da356469492652058e52047c902513385561e5c19e50838dca1dfa61dd463175d25f6184827b01c2355241bc5c7106d1c2e301957a855725f41558acb078a10140458b6f0f1630ec89642ab855625f4aac808b05f6420c56a8b19078a1c2a841c97d05f60aacaac83c121061c2c5565083aab20f0417d84052b2130ee841882892fb0aac045897d178f2c64b0b8b6e92fb0aac19e897d17022f1c56583cb16223ac4508860f170e16e428d92850f9a2304a3a4bc78e2e0cf24bed1332c3230ec18783d7079607041f98bff14220c544be941319c247440568bc72ce654945988a590b96530446991b1284e1fe2a60c6eb05fe2cc41f98ddd1b7e1e0459985fb0e72577428d858f0ee235ac22f86f092fb070404587cd0fae46ac8d2881b119a54946ee826f27821dec4bc897d16622ccc39086d70dd617d42dc860f0a3639b415c8781018602f439c85930b1e4c1c03f9238a267586438bc3d7061e5192155d65105561c5c89954758bea44de8e893c10222568a899c08b16de2e045bc837f15960f1450883072a511c5eb28878b0e2d434608f8af08e2f1c5c155946f038e44cc17d946f0116434456a8adf2a2a0dfc41388291b2646948d89136a1a30f142068827105246948d890d127821bacaf987210f02560c5d150d1878a103441491b10f9e209c8d2966128ea172c2e190d0a8eb4694a3a913ba7821ce4b35513385f6574c41391a5105246c467f808b22662b5456f9137a8c637745788bc915e544ce8d287cf19fe022c1e2908314fe4744af995e88e2f0aacb28878b0e2d2846b30920128c51cfe30896088e2f022c5738bab28de071c375873f142237746df8781177a17ec39c816f0e2d28460458b99062a0f2c0e08a151422234c46a87cf23621fe41b3881119c247449e0827504ee582cb32473f97322eac18a8ae7152233fc08d873f1ece58dc0a48bc9177944b61f491dca1a357cc5e14e7987a639e2850c3852baa504a156c221012e09b2155c2ab055939e646988db06ce5422169c3cb21da0b4c11a436d8b861d343b542d386ce20a2156d6512c7e0c1c17f8b808557594419e878b06a20b4c1b682ab054a0ab476d8fdf20ca08643f291bf1cf241a4aa586eb0dd2096411d8ff49cf30ffc1a88613237213dc278903f20964d4c37f8ff504b24172169d6510f160bcc045816d05a62b2c5b78b8107960fa420688290f9e46c41b3966123a24f048508b8685a705b4b2882f307fe022c73c8b9920721bac41381f5234a200c06495f305a62e8c119855e9cf359441f9816d0f160bcc73c86eb21a22b9c81c8827105246948d886132be61e04a318af30e724cdc57850d187961bac0b682f306ce234c41495f30f0208d439c8bbd06f2170c12c876a9cf305b40c896510f160ffc1a886eb2276))))) (q (q (q (ReplayFast.packedGroup 6 0x17842f5822500aa012c0dd8c930ab229f236ac465071a30cc5ec86d498670e3423284e709d61aac00884e908c616146274c31871a13ac2668757186630c475c8bf51c3e389c771825901d63bb2713c4cd0eb61d5c77a96ff08ca0e349ca8ec1033a30c43a98ef9186608cc1ac86d5005e015ca018ee08dab139c9ca86c50ea61aac3ad93750996132497d8e6d24e6007c27486d4871b1334b7f87530eb61d5c71390ad04c2098c265838d1df23bc47708eed1dee3b8c1998679051e085c3f291bf05fe4e921c6c465215a012c265826104c61d5c3ad87532dfe389c88090dd2196420486d833304321fa492380e71e7201bc04f8191060e0e32880d0ad00961194b7f875b0eae5c4c88057159e8a067478257138322415c0ce92891f1d440685682610eae440401d8fdea20342b413187570ea65bfc880906d20160ccc99987e9248e1f948df903f071a0bec9d2510184c21d5c7ef50ada20242b2b88cf4509e2460293cc6430e5544063ab875b20ae11dc81f50ad8eae3982755d27926a5389e266825b04aa096485697110996389c73081a520ad389e7138eab08ee444c0788ef49d5744040788ef09c4f39c470f8eab0076500c1a880e71c4e3d3437b8eacae23460c757847722d9458eb88916322d611cc8b9516388ee12248b157119d4a3a742378e94ae1f5c3c75281a31c6d5c3e0d2819f1ef142b673190b708ee42b2b74d6e922c6452423d916aae1b120cb85c0eb22255c268a4848322d55c1e7a284831e815c16b828e891d4a11ec74e5705ae0a12242419150ae0b456423f9172ae0700d4a0156fdadfa3a942369158adfb11a423b8e88add35ba48ac846722e55ba6224846f2df91c66b7490b68dab17d49be8e6d0bc617a428e87190daa0ec41d583730e9d5c06037809eadff1d5c80f52b98d4e4ae2b7ed15108d2458a895d12b22ba42947dc90d3033a0d641998388adf71cac32190b0a56f4adc10d56f980860872b7bd1b11979558eab19190adeb1674611548d87d2180ca468234ade717c4a0c56f1873e0e849ca919506e55bbe300861d0f9642f2b05c3d92c1535662ff8d58addb17d42aa56eb88da06648b593951f815ba68568469214951be1fd946eadcf05541f6829ca36f17bc2da91b690cf185c43393c0adcb004c00880990f0d59b643d87cf2362338465e80ad2cd94d66a0993591af958de18a9636914f0c0c45356e38bfe0f1c30e887910f646948d894670ef21ce43908768a8730c5ca1c56e187ae5192b6fc3c706061b74a2a88a6adbb520c3e5861ea5a309c49688dbea8db518c394946cadb70f2c8e854998bee5262a79c73529e5375e01a8dd6a60b071498252f382564bca92cc3dd24b10ede1db80890dae0e9415c47ef80da1fba6bbc3f51aed0d7e1f7835ea9370f1ca4d54b38c0e52ca799c0771e654e76361939c8f8f01b43e356d992ea169447256c5ad8a2ecc2d58a8aad8b16bc2d48a8cac0f0f14b62467f8cfe581a90bc3e5242d225e2ff88970c355b5e2c096b4adab49c49ca95ba9cff39fc23e8e9eada74d3c1a356d187a21de2b67c3cf03a14dde0ba9376ac5b58b48c856cd873e0ddaa77d4ef0c3528b65168a230b3a2872b65ca2313de396c4b656c98d6e1d3ab63c5d10b86118a516c5a30b5228b2b62d5d503a1427e094909ead8715241a556c187ce35f2b5fc07d25d9468e85c8ce10762468ab5ec2c7019d5aee5b88e5b16fd55e606895789c3734d407580e701de386ab5cc60f0b21385607b80f51c295ade2f18502ad6b01fc23156b380360044063523da47a1872b58c6bb0ccd5abe5a68e5b16b159de30087cd0f9e46ac43d81eb01de1872b35d1871181392e725966b1c4203c47595649ac9259dc71080f71e255a5e8a09696ad5b17fc80856ab878a4042b4bce7f2d2e3a7ab54c64b08c535666ac861cad4f0ea41cf8348ad4b187c78d840ead4704240a3569984125a62b50c563089d5a7e216969d8bca13ea8a5c48522955a6e9dd82a709c145068a0915308da4592b4cc20d05695a5e2358e8ca28311e42429140ad2b4e543b44235878e08d2b49c061275d5a4636b8088a13f148c84f568fad1e2ad417d8aaead1f0c0417b8ac2ad1b1a049ba4225844a01541a6568bad162a342d28bb8ad1716ac2ce8a8ead130fa4b21568790ce1de2b42c3f707f248aab41c5ff07d20f1c7fd4d5f8bfe357a8b7c319076a0c6c8b7568187ba567c1a5834904125592b3ec5f909b94eae10493aaace70824b3947a98c021ea40f3567986020bec4c0509f8632427ab3bd64901d603bc729454580260044071453d8a8a14f2a91c3db2a4559d67ff90410e0a4132b39c20b04c9457e8af917108f23a5ab38cfcb0526405ab35c0eb01ce385a91ed23d03d1592678596491ff90a76300829d03d159a6034879eacbb595cb2e566788c6195c29245c182de17042c8566580ee01e4add553587ba07148f895350779597657d82f71611590e1e396432b9d595e18082fb15e9595630e923d03d559463509316ac9f209430f56478b5e02342848490ac7b17f42b6561987a22ce2aa2c01d00220532396c72d2c9d1ffea3987ff1b7d20160a48f548f0f172c91c81be8e3b0f4c3e791b119c21dec056871c85a31bac30381c3062a0fbc17c8a1704e2234c3ed88050f0e07a41b182d0aa7b5514a9e560b8bee077aadbd4272b6e) (ReplayFast.packedGroup 6 0x39146b88e630eaa3572731c69b1e4a35bc3b893f91aa615f44408d670d62132c6b586f91ab5391634d8f251ade1b042be866f1ace354c713932f099635746ad936f0df2355c3598d6a9c6f224c12e825304c235cc6744e278ee21dbc104842b0d1e199a68ac6731a29378616184f718ad35ce3b8876f041235cc2168de10d1e199c35987010df61c1470fce01099637626f0c42d0ee21dbc1048de10cce1a4c359907f1c0b1bec6d64de18d121a346f0869b0e0235026f0c7011e4a380a6b9c3b9075e37846b98e0f1c0a0afc1738e1f0e0a13c469d4e1f9e4a2fac6cc8dc727f236f43af8dca9c0b383c7028d7b1a5e1c146bf84f1264a311a707c6990d3634da702c7711c0a1ac43784e059e4a38147078db11c1a4fe46f78e138ebe384a707c35b27f619bc9a58d989c0b34dc6498d329ae71dc43b7820908561a3c33386930d6235cc3808d41099637c63828d3a9ae737c46b987010e0a38149b78dc3099636da702d0630996377a6b9cd8f26d619ac3828d729be31c047928df10e0a352a6f8d32f1c06132c3828dda9bc337846f1c6fb1b89378637d87011c02324c6d684cb0e0a37626b9cd85099635fa6a5cde90996373a692cdc11b4e11b45fb4cb7851e4a2a649c66f08d64c02632c3d903b1318e29586770e5530ce2b186a30e8530c6035856b08ad1e6e19a879a980b424c8ca4a7d9b563c6cb2f49838dd62222454c50d01a21c6240ac3e70c02404238dc3d10dba53c238cc6012ca91b5630094f08c5f0f5c8ff458b905220bc2c2c7cf236220940a7c14f27810e9608e909124425bd21c6c60d07f61e42112c757071a089412d8ff4844b1d5c3ad82250b165c14b7e838d074a161412c90d90906399a2c5d6fd2e123a522c2c757044a0e343ad96fd2e0a0e942758e6109065c2cb8343a5a1a63a248a4825909d643e40758f40871b1d5c112902f0eae1d6c3a996ff044a0e341d2846508d216149ca903e8b0b1d5c3ad87532dfe08941c683a50906162c2c282611cc1162e3ab875b0ea65bfc112838d074a11a4241916d22fe3f0c75784eb06b201a40ce82631e92448c16182390fe6491c183838a8b0b1d5c3ad87532dfe08941c683a508d214ac2c287191f760ccc2c545858eae1d6c3a996ff044a0e341d2852b0cee120c2c2804306664ccc2c587e50fd23efc72291bf115613ac131872b1e0a3ecc32193508b0b1d5c3ad87532dfe08941c682331a4e3e946928fd11cc60d64275826327b23cdc84384e90e9a0b0c1758bc916e90e962329159230645cc1d296fd1d4a45ac01b96eb272a13ac7e0970706b25c34a01825f216d0e961308263216e444c02193330fca46fc1d2939522d61a9c036935126725c421d2d3330fca46fc7e0887306b201a48b59403047213ac1619714871b119428297052dd20984131825b27b24e542b0838d074a45648c190b722263f04021835900d24ccc3f291bf267208e48c082c309ee3d121d2c47b22ba42948958fb9102a0d64034819d0f864d7ca01438da1a611ec86c4225adfe1d4c3ad8757071a1b541d2871b044a436412d82591d4a03dc88942258e3611942378489115216144c193950c5e0674112498384c2095473348a9a2c6096c86a4225844a096c6a58bf4844b12242328e671cc646545ec8333044a01546198e37037646dc964471ba1ae096c12c9163221a2f640288ef2874b0e343ab83a52095162e0ce8640874b1d5c3ad90570eae0e94237903e874b1b541c687530eb61d5c2c283a50b1637846f88d2509120984602458b8eae1d6c3a9838d0daa16141d28465272a18bcb7f8bf50b163a948b990b703324eec12f85272226190419a8f790a864ffc27986fd2301162e3ab875b0ea60e3436a8585074a11949ca862f2dfe1aac0ce871b09123f449dd825f0a4e443432083351eee162c231807b01d63d0a38dc6d517ea1d5c3ad8753071a16141d28465272a18bcb7f8e9d1cc64eec12f85271ce2190419a8e370a861c6a2c5c58b25f51c6e5fa93ff09e61bf4756464186b20e2440a871b237e19022c2d18322fe383c2448bf51d5d0e96b7f87570eb60e3436a8465272a18bc1ac86c5066619e42c283a517ea260c9ba85270e360e240ce961a8e37205c40a88a9237e5bea317cfbf1f8232dc2448bf51c89161635587530d8a119436a823304225bfc31783590b0918be112834d2d4e0d24b6a93750a860ecc38d85f50bda162c3a74585adfe0ccc23293950daa0e34362875b0eae16149ec898326ea4fd43178a7d186230cc97d83b3075a0dca619d70f0376141c53f4c318a0e184c58c8ba302ae06f453f4a7da2e63a740ce97028c5f2e3c5c885070b4645ca2c2d6ff06661b541c684650d8a1d4c3ad87570e9a16142c5862f17ea260c9ba92fb26f9260e01780552e1e500a317c5e11bc218bc2838b908dab0e3421584652dfe1b143a986ab0eb61d5c1d3876f0ee237cc7088de30cce12242378209041654b46038dcb1a4e35349ec939506661d3465c8359138d0e3621586c50d561d5c266838d09d630c436a83af074e1dbc1dc877118ca13a43338e0b0412082c26582bb1a4e35341788e0505260b344c046d598620e342758465272a1334b7f87530eb61d5c36a8e0f196e37c4631819d14fa2f646a58c33180a098c03a898298670d6401880eb280635cc12f8d2494fb37c465b819d1c1e)) (q (ReplayFast.packedGroup 6 0x4cb4a46838a8f8f2dcc5bb85650f8e1d646f3847917e51f1e6fe8479180d128e083826b0d8608241da83af06e6041c135868309461dc43b785e50bd2389c333842d0b3230d43b087630d8e1f1c62f8d151b9627dc2368ca51af236bc2b5888a93ef2f945e8835b0ad627da68acc031b9211b46d84c5f97be34dc2368d32988b34bc6518d7b10ee363a61ac42d0d561b1c3e3c5e50bd210b42cc83b5075e0dcc4f78a230e82363c6a4835919691aae3558bf31b7a11b46d146ab8d562fa423b8d988d5711a42418bec89471dc43b785e50d561d3c333875b29a9041e3b883bb0bca177c104825304ba041c2518d150f8e30d4622842d0d6e2eac71386891bc613a462f4df180ca426a6f1ce451b4611f46e74c5f9be212046a987011b51311661a83b5075e0dcc3b785e50bd216443a786b1188a378c6ab4c4588ea37c261ad249188a389c1da83af06e61d643a48c351ae93116623846b188930d63b7874f0eb21ac461a47c79a2a128c083846504ba094c13083a7075e381462f87c71a56399c6e58e718c5a105c3c54e6788d6334a3e3c5e50bd2166402483a7076a1a3c9dd932f0a4e152c1a58231282e1f1c6c78d49196a2e3e64893451c191f1e1d383b50696383c1d783731cc634bc6518d7b18fa362c1b1856b02061f1c5c7811b15b9398e7078e63193e34dc63a8d4706ba15ac19a8b8e9cc70d6c7318cb318d2329c33683350e2222bc9a94e6388661fcc4388e630ad6371c9a28c809cc70d6c98b8b8f0e861c946474c5f9c1e119462e8c5f1b7a4eec6bd8d37194e37242b3931727ae3202722c481090e3672705cce3090e3372702c4a304ba38147054e378d1e3bf2705ccdd0e0a3322702c4a304ba13a466486fb19e134560838465009242fc68a4de189d2367268acde1020e119468a9395085a128c12e82610ee21dbc10487690d1a199c3598e05090237c2702ce051aa5378668a84a304ba389c3598de11be3357437d8dea9bc30ee412e8d151c4e1acc083846500921a3c2cb9395094609841d384871be2132c26682b91bc137c66ad86fb1bb1378693a82309a2b09740838d15094535ce3a4858e9897312c66c4d1588ca012485f8d149a5734ac238847d1b3134ae6db846b1b39345662e8cd918bf11d42388d5d0e02352a62ecc5d08d611d46d14c5d9b7a12046cc4c4b88ea338a623c7591b9531163ac8db29883132c26682b8986b1bec70544a384c233a2083c261020e30d42518dc0986b041c1308e3704a6136c69f44a3820e098471b91bf1b06094c69f825d1ac2128c656876f186a315c161806526a208e4960869306a2317c6fd4c3584c2094c12e81071ac210b471b91bf1b0634fc3b883bb0bca177c10484f71bee1a84162823b186a0d6c5d58dfa986b37dc6b086890dee37d2251c06910e60d6499c8dc1047237846fb41079c6e4a348df825d04a60ebc1da8c451ae62254911810706e6128c34d939f188230d403490b12672311c6c38d811e5e13dc6bd4c358ede17942f48ca3186a32ac6258cb518ba329c2c8806d0e9e4ce43588cb098bb1dc41dd85e50bbe082421686b71756389c344868d194a32bc68a8cb2989732ac1ad936f18b931069cf869b1882328c61a8c4b196a0d6c9a98c5d8476329c16284f71961312e92492bb194d310634d90b12656363c92492bb1af5128e1298cc2820f094c12e8e37188a35cc44a9223020e1a4c34d84a31c1d041e129825d1c6e31148df876f020e31049cf937106a2312c62e8c618d6e317e2c6874e98bb4a348df933926e20d443b78c5d0e9e1ac495d8dc498bb158422a8cd8989738dc8df93391896311c6c384f709b635ea625ce37237e4ce494692c118c2382427b92bb1b91310608382531c6e4a3462084531a6d3106129825d1c6e31146b988952446128c3598c4089470ed41d7825309460dd421680490ee21dbc2ef85e90412389c3338d330d1a089c6a3804118ea2a540d681050b023b7a251c42d0ee20eec2f285df04121adc9248bab1c4e34f4344868d1a66350468a8d46820f0984129825d1c6e31146b98895244646fc3b8876f077617942ef82090002041c251842d0d6e49242c693951756389c3a7868d06a2312c69e8d33252a351a625d39f04760b1462e8c5518964a5462f4c5dab1233c2251c253058d041e1298107058f33640368cc2820f094c12e8e37188a041c25182c698831bec6a244a389d637c427584a3118b1c146bf44a386b61c146ef42c7820e094c12e8e37188a46fc661939f18c20d6c6234107876a0ebc129837504ba38dc62291bf0772041c17384a3058e4e7c1628c5d0d66389c9078c4a858f31041638d450d66389c9078d32894708ec5b98c41094603bc69d410784a638dc8df81070476330a083c2531986094c12e8e37188a0b141da83af06ea129c2f48107093a4c4c27b8a951bd636b49b28c8c820f098412982bf076a0ebc1ba84a7085a01243b8876f04121da43468667085a117c462809b020d31168df8d2b1a9e1a6c7228d7106b64b049a9823b00ca355c7318c44894f129c2c081b11189398e27b86eb1ad539166a78e45112a488c9468771077617942ef82091cc6357495d8d57085a1adc5d58e270d121a346a98d671a2a35ba731d28d24924aec6ab4e458d3608247224e3784ba094c1308209112638dc6b08d2b1a9e1a6c722cf251ade) (q (ReplayFast.packedGroup 6 0x3514335805f114a119424693bb10ee38dc2a48c8d1106381a35ec4310de61be443a8dd526ba133424b87f518524eec3d880310d4a37a471b85491916220c70146a5891a35a215ec107057a35e471386bd1af61ab4359826b0d4a360a35ec2bd1af2389c35e86c31b051af615e8d791c4e041c5f28d2f00be1afc23c826b0d2616646c293b50af90af669782bd1af61af46c1810717ca017c9d746bd820e2f9415e8d7b08da34bc12f8d4f13ee1aa435e49f79a9e34bc25186bd9ed2361a251c7710de20afc5f542bd8ee21dbc104842d057a360c3419594857b34bc104802f020e2f9402f82bd1b1e10b435f826b09461acc352cd870de616646c244a38cde1a940838be50846017c10187710ede082433386890d1a36146c593eb0e222254449883b237e1b2c11e8d87057e1bc215ec42d0ee21dbc1dd85e50bbe4e542c686b7175611943a786690d8a0d4411f8d82805f041c3b783af076a0dcc251825f005e2f946978d831946017c34d82bd1b1e1af44fb8d7920fe22645e887b11af6322435b819b0e9e15fc6c04bd18d36017c4498899237e4a343d8935308aa056464449f79c4e1ac46c3825f1b061be43e3cd7f0de6132c6c246bd890a11e46bc8d7b0d6e389a15ec107005e2f94697805f1946128c12f8d83074e0ed499587f5237e1ec444982bd0d7a1194246848508f236046bc8d7b1c6e4b84b6193ba8d7b50a46c594c718fa00cc9c242bd8946097c0178d8305520af437f8d84857b128c12f802f1b0634bc651932b0fe2488c0838be505520a9c6c28c19057a1f1c23c86bd1af51f1e39c8c450d7b2f443798d86857b00c43358c3e805f128c12f81070ee21dbc10487c70e720af40178d3f195a017c9ae81990fe21fd43d889f71b4e108c01b808f1a4a11fc2168dd3113a0c946128c4704461af43334c478d4a080ca5082311bf219a434487111bea20ec36584e91bed30960278c2501ca13ac62b49f784be34fc0cc87391c4e1af4970832511391af612f82a7184a03940798c571ba613ac27886bc805f128c4fb802e986b1bcc6a049f78de6166467648759a7634cc2658d40805f1f1c25182bd076a0ebc1b986970b3200bc6a08c9f1a8a19ac37f805d033230d4360889311324a343d88875191227da61ac48508f227de5e88d36805f166434b805f258246fc449802f196232bc2be86ff090a11e45e88ca68b331dc44fb402f80be4b048df88930fea1ec434b8199113a0c942cc88a5011e4e6c2be8669005e08c415482a7185116660cc889d064a017c96087f50f623224232848b091a11e443b859917a236b49dd8e370a9232349a28e0697a31acc7138de08b331ce42f285e90b3236649dd85270a96152473148779b7a368c6f586b31c4d0af612f810717ee2f7c5e8869b057a2e3c5fe86b317da21dc2b58c4708ea2fca5c7c7710de62fe44fbc2a92b1d0af699591bf1126041c3b8876f0412389c5f482bd192611f45f68bf1085a199c3448bf90de613a45fe47c78946097c1da83af06e6041c3b787c713ee2fdc5ef8bd118061a6c21986b7237e389c3a7889317d215fc93d8bf293ef10b43b8876f077617942ef820913ee34fc64f8d4900ba066435b8bab1c4e1d3c3468d330afe351c6448d3d18be1eb24fbc05f186a1a4c35b8dfb196a10cc0cc87f5237e1ec44498c891b6227dc232848d277637bc2a58549171d322624293c6986b017c21687710ede082471386670cd21a3461a8c891bfa1d3c2bf8d149bfb1e7c65a4d158d36017c3cf86c1194a32cc6558c5f1129322661a876f195a37ec6d38df903321d3c01b808f0afe1eb46f38c5fa446234261ac76f186a37ec6d3874f090615fc6f34c358ede12342428db11b4615fc3a747c78946097c1da83af06e6041c3b787c71c4e30d468a8c5f1a4a1aac3a78e0f0ac2322465cc479090a3662644c107188e2fb261ace3b197230d45fb8bdf1f362fa261accb9191230d265cc76f195a32d46538ca51c1e1d3c2b084552676324a644c3590332322443984331b8132263b787f30fea0d3c3d8932d011e158401b874f1b6130d669f8c9f1a6e34cc0cc866f27f91f1e0838e3b0946097c34987c71a7e2f7c64f8d371a9211e43588d45186a1eac3d8928d11323cbc7928d3d0eaa351a61ac19908f24e6c0478c15006e34cc617c6f9099a34ea3e3c693020e38ec251825f0f8e1ac46fd8c03196a372423c843303321fd48df87b1112627de9cd808f1e4a30bc0198e0d054e531c64847c78d26041c71d84a304be0ed41d783730d7a1f1c1ac8bd1195a329c23c93b513ed1f1e349825f020e17942f493710fe61fd41a787b1108a1f1c2b08591191237046538bed262e0664640932d08ca121461a8d989913041c22a8465188e11e46568d25262e4eec2a58c88988f11940838bf717a211ac98b8be9179e30d62a593ba8f8f1a4c9b891bf11261fcc923864b04be041c3b88c4713ee1f1c15f83090dc630d465c8bf717fa1bcc5fc4c358d26041c61a8bf70afa2fe261ac64b0d26066445f8c350711311e34981071b82311c7928dcb0ea2371a623cbed091a311c6de47c78d264dc48df88930fea1ec43f99247069e097c17981070f8e27da65cc107033211e41c48d25064a4b8261ac325005e08c24fbcbd1195a11e47928cb90ea232ca3e3c7c708ca4f9a3e3c7c70dd62ff46fb819908f2) (ReplayFast.packedGroup 6 0x95434782c50a991a3e6e986838e023752162c7010df613a47004107820e00bc1288255058a1bfc07b8d60857b0af466c42c5820e00bc12882c50d1203dc6b342c5858a0af40178251041212dc3828d56896f1dc43b7842d2d610b1615e802f04aa1dc43b782091b8237d421686bb0d12199a083c2bd005e094412a81070ee21dbc1048bf717c22fb421686bb0cce1a243808bf8857b041c15e802f04aa2fdc1288be1058a1a0c449928d0d3212dc5f4920f274d1a0e64984b717d1190e2c1866a858b00bc12a8107057a2fdc2248251074e0ed4232846b254211d45f48bf117e64eec2a4854b06960b1215ec2bd0a9b00bc12a8ce887774e1c04742bd805e09443b8876f0d3211e415e842b0d1e4acc1dd857d08a6153437d8e1e8a9b359c2658d5a88a71c1437c8d6a857b11e42298d79057a324a229c061275e190c6d78453032206940cf81991b4631fc652854d24a9114e3218daf005e09446a984790d32018422988470f66023c9cd87010066306c6d48c7f068a0ac2335c76f0d720dc43a7464388f21a64030878c8b332fc42438bf2896f1c143808bf109962fe2162d2e107720e9c62042bd806e2254150d22329e900be150802f19d10a8636182090d06010412f82a1057a041c3b8876f1c4e199c1628d99006e12dc35587631b9512de6ab84b70eae372a25bcd37075e0ed41ba8dc926ba0d6c3fa89ef0f6235a46de80f7096e36da162c5e5075e0ed42f4859908da190c1ba82c50d8e27bc1ad87411a9a288c3b1858e858b35246b883b9075e1b1c25182e91c120b144db46438b3211b42ef85e90eae1d4c3ad86c70aaa28746f9852b1c2116662cc8db10eae36ca2cccd3326ba1fd442293671b461d8c6d942a1805e0af4083820917ee1a0c3618e2717d201041508c030eae301a150cbed17be0d6c9a584310d561d8c60340418ee21dbc2169594805f0af401781070d7e09ac150804117be2fa48578bed0b3201945e58b8f09ee2ff22ccc107215e2fb434d876f0b32224c8df92c126e2300c1a88c608b33041c8578bed00fe19bc34d93f917e616042cc8c03114a11945c793cb17f91666b00939480830a8408386bf04d6010403093af08f21a6432183bb88f201849da40418542041c35f826b057a00bc10480411a66366402f83bb26ba46fc449866b091636742748dad0de61662335c69b0c8715f42ccc5991b510eee6cc876f1b6219ac2c686b7272a19a43a7846506a208fa020c1070d7e09ac33784850082488c44a86c127f61a5470785991a8a350427486ff1a75010601782bd0d7a220c242866f26b6149c02087b111321b049fd86431a8e22ec3cd8c74808300bc15e86bd110612141dd86b10d4a351c0208c748d4b1214337876f00be08fc6448351033e309464085832d910eee3378037090a4d6c293802f057a1af4441820900a6041445d805f0d4a08fc64483510322052c1138cd90ee20eec2f285df085a3ba45d585811bdd22ee08280530ee20eec2f285df041234dc6a38d49085a23449ca8bab1a7a1744113814a9107121433783af076a1ce434b83750d8222544499223237e4d7469b8d4700fe23440208d3d18ea160408281af03151af6242866f006e1af434b8877a7421b0235ec68d090a19bc3b8876f077617942ef82090d7a10b43338bab0d261b0444a889924461ec49ad86b10a4e0d1439b46bd890a19bc01b8d371b924fec44c87b10d4a1d546de46b19a92324402f819f191119ae3b883bb0bca177c6d88d99085a2eaa150c2bd020e1afc13586bd10ee0a84605802f17a204143588883117619ac33685991c0522ee0188479117606440d287ef01ca01dc62a4c0b97a2154c60c4883910619ac3368c2d09b2380a441c2bd020e1afc13586bd10ee0a845e886b108f24ba2358ce271a7a220c0188c15054e531c6a3888d11264a349b38d490d6230bc6a248839a7a069444188bb055219b4a638d4697a32f4463a80330b32220a5e8cc2508f201847138bd1269a11e40198c87190a4dbc64886b10df232325e8cc25181613345e84c1988f201842248e270d261a3c35f81070ede4eec39b84c3064a087c1a284cd09962f444418c19184b06940cf8c869833023c45f87af057e491c4fbd3b70621220e69e8d41034a19ac45d42a18d7a21dc23c80610542220c6a3875f1a99220e71386930f1b4b9479242a190ee1af471381070d7e09ac15e802f11061ac43aa8e270d260e9c1da82a106964b84154878d13ed302e23c936c97a300c40198c0a93ef381c9ed8c8c8f1b11e43c688af8de6380a150c4791c4e1a4c08281af0a964eec25588af1bb2376c150866d18a201dc3f748af88f2136c4498f250df2381a441c6bd10ee11e47138693057a220c7098e0d0f1b1e34792488388f24dea43bc6bd020e1afc13582bd17be220c43b875f180d21de0368e27020e300433689f72776149c2a58bcf066a21dc60192c10e2222ba4fbc06d08ca12ac4528bf118061be43588bfc9107041c7138bf308ea4dbc60188778d6221da02bc05725dd1af671381070d7e09ac35e8bed0d6621de5c78bfc8d7b041c35f826b057a389c21885990d7a34dc6e1805f0cd61bcc6e286b11b922294232848d277621dc2a585491902220c6e346bd9c4e1a3c2158771077617942ef820917561acc35e88759c121bcc83146bd9c4e1acc21886bd1c02)))) (q (q (ReplayFast.packedGroup 6 0x10ac622842d204131166058469090210b460390348c6717cc3194c33a5820d6c93b83869817302c603904c985b1e2c82b4c0b981610ac2359024981710b48194a33a75a14d248ac03526651a8e3518c309073450423b848d0906450a33bc46908ea3a02315c42d085e3e8a314c4811d1d1896812903308da39522f3c42f0bfe0fbc30e8879234a37743c189450e72170c98844a38c020fb491e4439a7ce4072155c5f1007a0aac21c85110bce128c2e686218a224a02251c2ab127617cc251842d19b2311494044a38556197c32c842d085e182c2f6969d09fa1bc417184a31985179e1558439085e33fc31b85cd127617cc252455d8be25312252c60b0bd910e60e2893b0a26179c2f094e2855710b421582aa807b10b4215855d007a0aae15586250872129466b84670c4118962168cd908d6301c6744439887210bc312862b0c4618a42f6462b885a301c5c74625885e189431585ec88730aac216903f188e11a431090568557302c216842b19a640bc8108cd108de3114812403d885600f421690210aba3154603902708ea10e430f887b0f9e424423c8e4f204a119415591b1197a4f043908677201a06c47c193451fca0cd4088825704a63fe438e834d0522262a33bc0210032027a21cc9e3007a10ac21690210aba301c8138475204a11e472781cd064a2844519867708723d6233bc02b003206cc0a244398236172c48a42ab807a10ac21690210aba3154603902708ea409423c8e4f08ca008467087cf0fae21ec46693830c3e4f047ac89e3066a403201ec55d18aa301c2328021107211b4234846b209a395c80a803d015a33849c187cf0fae3d8443d88cd0c3e4f0419a89e2807b157441c846b18aa301c2328469209a11b472b901500420064769803d270642fc04f8f611f160644081843910f6187c1554439985a0d9c91291b1185a4f0433b843890731574232842d180e40d481f84851ca21204819842d0eb21d7c81e900f20761c4433781cd085a20e47e782531fce10b40108019270642fc7ad93451f0920e6216802b0032010c19993330fd222ac9c7872b10723d6a603c42d1866315c81f875d044a1d8c81d903d2066403c38884831ca209847e78333180d315e619846d08d2315c82b8e61044a1d84837906d203e098412d8fdf1fea57f4021935323824cca62bcc3308d211b4112875d0ec63954829905520261a8c130825b1fa63fac021806d06b6541c9994c33885a10ac81790210eba08943b1902b205a409480687110d4611dc727825b1fca01b41ad8c3326e131562ae842d0856311c62a876318ae4084237902498af11ec233903298ab10b42158c55204211c48134c5588ce11f481a4c47885a10ac8178467207d30ce3f98871186530be24295da855707341554c25985e424260dc205040e1fe2454c3f11151157660d8c470aba28cc50889e28c43188466d8cdd188a412a2aecc250ab9311e2ae85c7085610bc91a8627188d306e60d86d30aba10ac43d87cf2362338465e80ad0dae5442623c5f52c991306216842b0d8e02742604c0b988e302c21586250c56334c66891e098a304448484c478856408a612c51318493116314862323c130fe3e8885d0a69306e2828c3f188a143460d4c458a0a309260dca330bea306a61fc55d142230fc28689e2987f173461f4c4187d2102a61fc505085610b4614c6c7097530962f88c1a93c7022c4f1455d9852289c2868c29144e1574369c5ff0c3915762ae842b10f61f3c8d886d321224f0408887210ab628746168c24985f480465e4c2d8f9e46c48488531278130a62f885111835189e39081112ae515762cd855c8c4318b467e86208abb15746148c2d12da071c3108626985b18042888a269853306c2f886278bfe289a2aecc2d0a0a30a46178621144e186c433855d10f617d43e78a1d0a624242310c62d0c42189c67f91e0985f14142f0855d144e18b467e455d885610bc30d886710f61c843e79091022214c42ae8a1c985330a4616c42b183617c4513966d0c3530a66148a270c5a302a614c50507a610ac30f886710f221ec39091ab0f9e46c48488ce1197a044405686d7283e2874508953313aa24242e18a23185225b4a7c89ef062e0d2c1ed83d5132e2804148930a98530f4c282861f10f61f3c21591b1197a1b5c67080ad283e2874a9989090b86288c27285db10f246948e28ddd13dd30962159024983710aca6284df0dae30660568c15aaa232f2605c42b205d1b4e8d887cf08564f048488721022214bc2ad8a1c85db1b4436982ec980f19e402192b718c52fde02e80350332023a5f8c60d0c652f861e891d697a30f64931462f861618ba5c7cb8f209a410423890328a5b14b47c28567207914b62b285631f1914ae2968f590a563d8a296c52f0a5a40aa5e5c675196d2eae2e5855a971f18c48218475206118c6243846f206917be2f78630886f010c21b4a959e5e328a468c3d323da32f245dc6f31b89220e94a920d24f51e6e03393a68f1b0d442b08a948d7b01849d346b791264a34358c6991bc91aae0308033033e023a352c77105ba472a347ccb917da11ac5f4454d99b211e45eb42c59b82369c2338dd2857b36f46f384711a9500be01782bc820f01740cc8c88805f082401784b70d12041c1288255058a35846b38d5b0de613a46b542c5841200bc25b8689020e) (q (ReplayFast.packedGroup 6 0x21ec8d886f70ef5242614d842d1211247e6d58f1b0ab9242630d861f0bf6141427d45b38b6621ea347c3c10d1d23be00c890312ce0084507468f870a102a331c0190cbf1e2c603455d878a310200cc019232e00643cb855c8ca30bfc1f994368abb0aac4a5850d083a2492217c5ff1b7d10761f98982879f0fe41859202850b3fcc83382cd1e3d006601e82ab1296006448f8d9d0a0a31fa015c3cf2a65009e2cd8c0b121100666ce82ab0aba00643478f6b1296143c4cb860f0ba6302a010c3f51af900666ce85f727ba071434791e107b200ac331801928560c8c010942b0a1e183c60396ca80430f640e2868f0cbe009c1fd841d077a0c3414240199b3a143c00c8c0b1b3a0aac65640198aba0064010809f0bee071434791e127ba367490d842f0ca208c405685fb0a0a0aac4a5859b04da0bcc4cb861f10fe1ef438d88ef011a0402217c763085610bc3ae85548cb33b347e78293206d157632c92ff19723674282868f0556252c7b585fb0982184c3078a2d0aba187c43d91b128c6262a4a2c3f325a119666ce86592b6232e428282ab12960a6c21680210856009c2608c6309ca302c2ed8e190b36170c07191c50bfe185c43c91a5007a25123b2c1c307ea1d9265ccdfb2cfe0fe41868de709821d8c65c4dfb87f20c346f3803d0cbe19443718d9d085a10ac48f83050dba445487b90ff08d6143c49d4d9d8cbe194421582e5053610b49694d2587b25192347c29b085a5a74155868f181632b64a589978a0a143c4cb8c7f8bfe1c6a347c5e50bbe1a3c3b18cac8d1f31fc2ef842b0d1e196427295b10bbe486c2698cec8d1f31fc287842b0bbe1b5c27295b1074e0084347938308211a3e215842d0d1e1b744cb4c7f85365a7a4b0c3b912c12876238848b1cf5280628b811f28d926ee1ff879092e70aac4a54909943a16ac48449538bfe1dfa48dc3ef1111233e1f388a68cb3197c32886e28abb26ec4b944ed87ca10321cbc30f28c10b9637184dc85c71f3caa9429b8cb2197c37884ed1bf61944216829b0c16157427e82e505c60b843718dfd2352246a14dc6590cbe1bc42768dfb18fe166c372894b0a1a17fc69296dd085617e426f80ad2cfa1b5c6fe8a0112a62284182921f119e0e5c1c7829a9a4b187c43c91a52906246a500c42b2cfa37f436b8953060a1c224b0c02f056924be9fd92a5047513b628884ec8d1f1a3c69244ed925e196432f86f109da31fc37285050a1e07ec4a5859b0c3e21e45008c07234a07ec4a5842d0bfe1e141f794b312c24f246ce4a01885a52cc4b6492f92961414372850f0f16301c4598a008bcf179c4974e05805e0ee41d3830b056926ee45489ba9bfb10ac2fc80c509bd37ee21686132c4137de1ec92069beb0c2c6234c7f8dca197c32c86f11bea37dc32f8651085631fa6fbc1fb181625b4a4188d32362465c5f089969beb197c32c86f11816318c155850f1bea252c6fb8df98a1a412a6fbc7970f1537d632f8651085656c437184e09be717dcb264de787b2105a07fc30701fd3796b6091ad29b1374e6e989089bc32754a318a1c9bb346b481c4dd38b4a288a6e6c0d11e0137161838dc49b970f1440a4dc5878e2052603c42b180e40ba492c03d1249246e01e891a9b8311e473e4db39e36102a6cbc3f11b2d35fe39a85cb29ed317e09a85cb1afd3116216842f0b86184462f49e3acc2512429b49c58e523d8a4a5c94b079a278a4d4c5cb1889252e01e894b0bf236cc4d483050ca2201c32f842b0dc6139436e80ad200633b47b585fb0f161ffc18689c49b6700f48cb894a898317442604da782aa3d2a295c52b1ebd367618683f90ca2006412184170f2e0e8411883750eae099a6c1c27105f250b26bfc42b085e57626b8c3d528bd35ae2368e569acf090ca4e875b04d1217e1e3885e9a9b473ca3145c18c2217026a5c3c72ba1350618b8cdb87ee0dca603c42d207e301c235905c995b33fc67e91e0944f302c3288663085610bc6228cad064a289c5008cdb007a24d4a4c8a070e6e1ca48364cdb85561e2c513c4c1144d3346829901306663f4a513ccad064a0aac6058651085a198c5138cb925fe287439b87292036414c5169377257a27bc4b688a31b9a2304a314cb99816318a656cc0b0982318c60584c11f32275263fc50f18fe59f24c5cf99232e1c6c4c54945925e37744a24c4599b631146058cd0988b13041558c0b085610bc513803d195a24ec6228cb9143a34fe43d91b128c53456286861c99b73e6401e8c0b098224ea65cca23145a308a656cc0b085a4ddc65684c113dd32b665682ab181613045134cad981632e4656837f19a313044ea4cad8bfe0f1c6564cb98bfe0f1c202803d055632e4ae7872119a2597c41391a528ce1ce466bc78b0ecd33461e3803d19721dec36b85ff07c6302c21584c1127604ccae2896d1b9a21e430e85052cf932e646088cd1062310465c83e3234a10b421785ff1b9a519c39c858f2622176c8e6891a997346948d5842d26ee24bc09985ff28ce571439c89610b2a32de0a8918e995b597c41391a50c57519c39c862a994f17fca3347cb8f96185a651c5f918ad18862f88620991b0c2c90a4c7fa32e1b8a631c03d127531861fd93e098bf05bc2c84c57807a24d262ac41707560aca623c3f9253d311609a95d89817302c6238475188a10ac6039026988f) (ReplayFast.packedGroup 6 0xbc1c4826889430dfcb2f4389808233fc3e3894b0ce212844f58ce30ea20e246a48d2f18ea1a5c93e81a324b6422444a84050d821e2c28886828713333425089eb1296338c637869b0ce249f40d1833126ca1fa492d9247112a0e249fd835b090e11d43a88dc91bbe36c426584e910e912864a587710f3e360469e8cab08661fc492d927d190e4d3c6d184a1050e08bc36e8de88f3f330c4a58ccd193219c40ce835900d210cca1d879f0fe21fcc243925b248e49f41c584050f16334c9a7851119091f1e020802f0bca177c2f4893b0f8e342c68b8d03115e26dc4f58c9d06b201a4a1d879f1a1e121c23a8fd11a2213a42658d1f0de63472457c02f1a16340c68b88af193a06741ac9318915f00bc6908d17076a0e9c1a486bf0bca177c2f489eb0ab231c42978b9b08ea1da49ca8d108f8f010435f8cff0f8e22bc4f589b713661da49ca89e91a8e14bc63a49b38bbe17a41da89eb0ab226dc01783a706921afc5cd9695136527ae02381ad251127a6020869b19fe1f1c457893b13664fec44a889324b646fc10d821700760f4436e8001047a08fca3982710dd60d7c3fe49b3805e0ed41d383490772177c2f48c5d090e11d40258db71b8e4a2426581ad1b86156464084cd0a5e307415d92fc915f1afc6c0889d0ed24e546de90951b46012c9448191035a321c84484050c421e2a3e3c041136633343e3893b198659a464c47c79c1614142748ce3090222bc6c387c71af122be4578d451a66132c61a48af915e32c465284cb0de632ba457c69b033a0d6485887f3248e0e244f78333099622bc70349cf9bd2121c6ea49b38082312c66c8ccd19c6330c4488c98808333a44f48263008122766c083331bd9222e4e78ccc8fcf371c1998d7a808333a467f89e9008209643f3875d18011f9e5ef802f17b62f943b8876f074e0ebc1da872106660d243f3875718051f9e00c873906b60dd44e389b2808333a467f876319d227a467f8259005e1f9c68b8041140e222c6904041805e340c68583b9075e0ed4244848308ee3f446878d1309d613a43408757008230f41788d1f06ea348c166835b1359222e0178d0300be342c2f285df0bd24cc46878681111634449b787571a45222e0178d031a160ebc1da875700820dd4691835b13d51f9e67489e919fe096401a888b140e1d5c511889d1bde363c3f38d48913b00d4507875714460ed41d78375005e0e9c1a4889d1b0234f4199835b1719227601783b5074e0d2466681a5142e0ccc44e4a239b1637b46a38e0d1ad24ac49ae4a179a8e0ccca0089d11a661a040204a0f99c6333401a8a0f1b8e34dc3f3d3330fce35a2507c03500c2375c3d687ab24b64a3499993490eae3832503cce90eba33fa445c88b19c611dc66c488b99d227a467f82590eae1b143b786ad0ee2314c85985610eba33346618cf5111633e24f7cd79066636ba4f4cce919fe0ebc1d384170bca177c4f494890f1527a63b18cfe93ab0e0c71149cf866633d24dbc02f136e342c690833518e126de94e8333066e31f24d9c6c3271526a60178d23066232424b9c02f04d925b637d87011bd6380424084cb1b59259e34b9364929700bc65f432d865a285c414493b805e19c43368d208b331664245848d1b9d0b1669582c4926b35846ad84711aad249667886fb19d11a0e69d84871a79114e17984530d0524262ef84de92074cec44648ef80fa0dda331c0190be6182c06b8663075e0e9c3c8883323761042331c0190a2217cc0e2860b0bda198c06080dd021304248f1839f0821198e2f981c509c6137c67391c88cbf0f9c1e281d10f9e59dcad0462b870a37922f3c4e319ce137a260d515235a4e6225dc3070a1a4042216c01905720ad40539250876f00641fe827b062e47548e981cb076e592c01696652cf500f6b45803c8557006434494de8537005498e403d97762ef42d08a908033006443c82ab1296009e2ff8d14803310b4013803d0556252c8d28ca70e7246ac25d918f02a2578c1f480190bfe1e1414d84c114465b2c2b386eb136e429c88889d505e60f047fd44c18982009a25dc29b0032009c260896c85370aac3314019803200f44d48026803325cc14d842d0c2613ec2828027238a07ec00c85ff007a0fa401389250bce0becb554019804e289c2cd80270556252c00c8dab10f221ec8d291b10ba2197c0138c451bc2288c8e68ddd0bb647144f7442b862e461a01ec019004e00f450785c3144d00f600c803d0976281c215896707ea0aac4a5829b1cb616744f48391053a357c06480d102a21ce49e889b2885700640138c45141e0aac4a5859d1b5621e48d2842a8977317c013442b9bba58a44f4403d8032315a013c973007a24242cd8c0b11de009c215893a804f24242cd862b1be623bc48480270b3610ae363842d085612ec28296e28c571c8447795cf1182232c8d288250bfe23bc484859b181610b4215861d0a0a18ac6148dd291df24242cd803d0032240c49a85a50b56283c5038e3f1be617fc4e78721079a1de446088cb23562094477861c9323143418396a492130064516890910f246ac4778ca3132123be14d842d0a0a23bc27d4991945a00644848879234a17fc01e8935038a185438d8dbf0f1626444d98c0719fe58c2603c0190536283c6ee950913d123be307861311dd28b61f48997878e5a0c4c5cdab112e))) (q (ReplayFast.packedGroup 6 0xd1c1628cc3197e3334637869b24fa0cc492d8b93112a3c94b4442c5805e0ed41d3834705e6177c65f8ccd082231bc1988acf061e43145a240818102010435f82c5124a3322162c2db0ee2472a040c25707120b1467f804100b202043af89b708a6190c2274453805e0ed41d38347036a326453d8bd7032631ba227c02f089e35ec6898dc71b9232043cf9428889f24ec0179301112a224c92d928d0d7a2f6c5f2927d179d0e2667f8059005e0e9c1da8257071210de3af8348871333fc020805905b60e243af8081005e336465f8cd3111642521c4c081075e0ed402a854b26ea192c1c4926f003a0414922875906ed0e26017819119b232fc6048bd6858b33fc020805901020b1412b854c858b0e2416d8cff0082016404086bf0ee210dc31685c5126a0b148e592970d0e114a21bc3a7075e105c3c58cfe87131924020435599b211c466e42db99fe010402c80810bca0d5416e82da86ab33fc02c8355071233fc020805901025a721c4c3a7075e39c21aac0410486016467f80811e9a016467f83a70bca0ebc73884fc81031afc3af83b5232a15fc1d786bb2dae0ddc9158081041612dc1aa86870d7e00bc1dc83af2d8e16f415e826d249e027c022890886ab00bc34896c70b7a0af49d9826c857b0c343c54059886e0e2410580410d7e016425b868b0ed210dc1c4820b00b212dc345802f076a0e9c1a48687232a0af42f285e9272a0d543a6922b1b6a561458a8b45250a0dc61e8964486ab082c25b868b0517222c4a5405980320a2c21b82bd0712082c02086bf005e1dc43b785e50bbe17a41aa8d110d32158c22783250cd61ae433388810cd226dc980805511264a3479794e508aa32745ed805900ce4b541b88105035a30f4aa092428cd717a401785e50bbe34442b18d0b0ede1da4345934f0e6e31c429381a30f8a16c2227c38905160d542f4802f0bca177c6888563008210dc15e86bf074e0ed422787390b1e2e74b698768889f00641c4828b06aa17a401785e50bbe34442b18041057a082c3b8876f1a461ae43338669089d158e01785610ac61594691866b19390d5600c8041071210dc15e820b005e1dc43b783a70bca0ed42f4867106aa1a2c9a78667068e1a4c35c86c10b1e225492d8685173a086c124803f171a1d046484685803201043388389057a1dbc3b8820b086e0d543458667269e1ae414585992d4235ec1988c808b3326a46c74355803201041c4843704161afc3b8876f06aa1a1c33386b90ed10d56020867107120a2c15e86bf06aa36146e18e030d324c0419988951126496c946876904363cbc0008caf08aa15843354355808219c41c4828b086e0af41aa87e7136e1a6498080551126226494687b11e5e33341998dd71966300403e81ad013d0d5601783b5074e0d24020867107120af436e8217168a496c4b088950d4a4c0445d428b886e0af41c48041005e17942ef85e91a2e3604338828b1b7a4c0444a925b24fa321c9a78ded113a4ccc10b803500762fcc610825709b235741478de8851701040178d171b022f1421b82bd0712082c35f83a7076a12dc8ca86870d1637a41a48ded113a1dcc3b4874d0e724e549158b8d195636d4ac283ef06aa2c545a2828b217910de15e8389008200bc21b8d171b02368c2cc86850f5a225434b939519562fdc5f982571aba1bec6f584e90e0a373a34bc02f1a2e19c49b58dee8d0b00bc34b8d168b3300bc68b86710f8e36f221bc2bd0712010467f85991296334c21b8d7b0d3219c460b930126ca2f9444a889318fa1a0c9468a94886f19c4a008437107e305c6e386970d0920fe3388bed0f8f4c0444a8697a4464b9a21bc43719b11a1644a936b0ea2372221bd08f280219c43b78699212a4c0419288951126488c94684371e5e149c3e38c8f0e6e095c34286968f8f3264341c105035a011c41f4599857a0e24020802f0b32343c3418d070df61c1468f84e91fa11a0e017820b096e095c5ed8037005e1a9468f86950de6220c68e86851a4116661c4820b096e0af402085990d061a946698043280219a43e386851c0e1a5443b47c799e21bcc67646839af2010c3528d870d2a1bcc4418d850d0a362a2ccc38900821dc42cc8d4f0d061bec8e58d868d07353c1dc83af249e2312324c6bf12e5166602086bf005e09b40208389041612dc33491950d760af467f85990c92010c3e3821b24b6225493d869510ea1ccc34148759ade381c38284e91bb51f1e02082bd0712082c25b85990c92465435d8cff064a33d4341d08f0d0a00643b885e50bd21d4439685930d061a5c02392e28d2f322c3808c788d0717a42f28593035a31ba324cdaf1aa61c043e34599a802334a15ec38900820af46f18c5d09d21664246848117d2095c4b68d528b3331746f184e91b4612145f9825712da357215ec0410712082c32482bd096e1a1c6f4859904ae1c046ae45998b3213a434142bd8d7e0af437987011bd61a946ae464988ea121c3248db70996370c45d86a50e02355a324c487091a082c35f84b70d0e1a5c43a86490b32095c3808d5a8c9302048ca86bb005e0ed41dc83af09d219245fe48759c0213a44e74697841612dc3438081232a1aec246802f076a1afc1dc83af0de62fe44e786498096095c92786970c911f1e34586851b511e7e92f927c8d2f2fec04f46838de637aa1c4c0410d7e) (q (ReplayFast.packedGroup 6 0x253c1078774835f253c1048981284e034478c8f111e0e34a49a940d38166082c00b801f04120d4447581af013e264c134808d1cb2391c72482190fca46fc9a98e512166530c069939505b238e40ce8e5481a7253c1058e49041e0dd472f83fd25822604a1380d31c4106be059820b041e06bc1ba83e107fe0ff44a795fb130106be05980e3035e08be4c084650cc2196c105820906a21b1c37886eb20be3f647f790590cea1a6c49a86c0835f0c3436394dc81c71ce44c783070e9a52344cf40b38416083c1a880e3035e0dd41b990bb041202cc0568017003e08bc04f93950cb21b7410582091fae3fb472c93530fe21fd492d87b12666375c830904f0ec24eaa117c22f06510a361488fd7051a400a148c29305223f22194c6dd0a1e4112117c0b5015a141407984e1087608bc36e850d1cb2251c2598620845f005c01485f9116d06be056820b002e007c10483f707fe0ff4a13831104ca537476784b9013d038e05a820b041e34e45fc891701c606bcadd92f107ee24842608930835f02d4105820f1a72245c10481af068e0d240d6967304d208bc3a98374845f0fdc1fe8310835f082c1cf8d0c81c72fe405a820b041e34e448b892701c606bc0a881ad02ea2504302822f06ea1ce448b83f52b5508be0d781510792245c0e183e107fa07a4a1389210fb6034413887f906523bea0d7c3c9122e082c107820925e2509c49080d104e23c1c193876481c72fe400b802901c606d40de85cb0299038e0598bf9016a249c0d78209041609a4b39820f1a72245c330815102ea250430280e305262ff472e822f1cb12ff635f891701ca03cc0f387df0f4a0bcc38640e3816a245c00f8209004a391c0728f0703ce038c8d5830d104e233c49841af8412082c1078d390322007c0128333066a3f1c7238f5101ca03cc7838fd101c613ac15f8f031f9e06bcad98fd297f32fe40569361038a082c1078191016600a4332820906a2500c65f85f917fa077c723839f01ca03cc1b98f071fa205d4292936897fb082c10785f927d2077c0d6839f06e52fe605694810ca619949b087370cc208247ed82930dc641825f9c3f707b247c25f6c8e1016a23aa1b4c31506d12fa604b822104c92f7e69a8e1b1c2a38940788eb68c5f18bc43d4bdb8cee39ea5ebc60f08b253b25e8cc5903d12f3e1f382fb2abe55e25e2c5090c3d2eee0ab85a505392e763728888971b572427f81510dca56a254ac2f511852a462df9312944f182c288863493df0f642f98e6513de1042511c6130c5b46e4a95862c942f148c0bc8592941f008c00e8786940f169461149ef871a195c9e649eb878e515420649e9878a02d4ad296ce93c717fc3d09462939f1164b5c46198b3a145c30c93ad0a6d0aae13d82e723de0aac15949c984f602e406c80aa93671f3c8d8913693531564a73855492e746ac8c7496d89361da24a5c3e912770f048504935912a224c92d91bf251600049b849258f9e46c484891db0ef124261f48d5e918b048c4f142af806a017c92e937085470a8c15783bc91770d741ac90c8915f3ec41ad8fa681270264049802c914b1d340ba95e28caf029c02680188cab46e41cf81de849b195418b86570c96093244ec27b24060e7c15a4541a4fe150439b489ba0923c7c0768e5e9117207413c48839182232c8d587a703d6003e848800f19c120fe303883e91031f34460887490ef10fc06084de8cc7144496281c50c1617c42e685bd0b9e010433185ed264e13f49ea810d07fe3ba243acce1197a02b436b8d18907f0fd441dd1ab234a033c3c280c90dca140240bc5170bfa15ba1dac3b5074e00bc1a387368fcf023c44d9428803300648dd47c780322f423e2c01928dd1e7e00c96e48f0f0064b4047738032548a3a5c0192b3d1cb600c87868ddb0064a9a46bd8032559235dc0190e591ae600c952e82d700640b546a580324efa34bc0192ae11a4e00c86ec85ab006416a468580323ad204dc019013519ae00c93a281bb006406e466980325502333c0191e4d192600c95488c870064ae3462d8032498a2b1c01929bd093600c824c8a9b00643a544b78032532a253c0192471114e00c8f32889f00649ce438980324b0a1c3c0190ccd00b600c802c86ab1a6c02f8671006a0d549b88387011e0e0485493fa870f19c49a343558d3619c49d842c580ea12742318bc90b2d09ce33692791e49016608281af0b023ba403f92ed07fe4f1493880588103020472884691c9d02062418477204101662a581af1e55010602c8cff0eb209cc16280410102016467f83b5075e0dd401783a70ebe0d2449d83550c5a1e2c6618cbf199a33e467a84f1080a080c34d888b06b61c44678838713921b9c41d881686ab330c3af83b5075e0dd46668cf506aa337403d848b17ae129c9c18c99268a31ba139c0410102016435f8cff005e099c3af8759005e09cc2028cc3197e333461c8cf911160194619427385e61d7c49d802f076a0e9c1a483af0eb20dd46618cbf199a30e467c8cf504061a6c445806506b61c449608b8b13921fc411a925b107620a4999821704e6487c01d888e858b020402c804119fe0b140178cc3197e333461c867100ca22941c442c58082020435f802f058a09a21c4c75919f10b6e2ff94ee858b010404086bf005e099c0378085019201040408059005e0e9c1da82f32706) (ReplayFast.packedGroup 6 0xd243c3834d07aa031c0d68ec31d8a027c33c84650dc63b54071828f1d8e098c1888ed3057e1a6c4974001847e22540008f9e8427082c10782e506e6084c1948085000e261c16794c31a720bc419689ab05ee03e43dc921f130e268c4d5432d84260b940038329010a261c0fd82ce85e3007c01480c926350b3e10789590eea256410789ab071609c41f882f701f20b3c3db42e584260ca404280b30e42001c10483f707fe0ff4b5389cb12b20e2c4d58987060216249cc4213865202cc3908007002e00a41048025064a084c04e82f1018e17e4172832d06f60e7c435814b087650821bdc20b041e1d341ba432d8416005c014820f0b6e052c435839f06ea160c1b942e58412001c05982f10652084c3908017004a031c2fc809d064a082c00f8029041e143c172832d06f6052c0f1843b0aaa061c26e85e325e20de49f68c9685cb009400b850f018e17e4330865309660b921bdc017004a031c2fc81c5064a00a41048cd10c420cb40ea814b087615542f491f107fe12e2196c025002e031c2fc81c50416007c0148665041e26dc435839f06e6061c30985ed29d21492178cec306663b22109c32901661c841058017003e083c104809f1a72084c85f817519a2106400f820b041e0ca400b809f1a720bc406480b3042642fc0ba832d07fa0dd439c942285e3083c10580b30652005c00f809f1a72084c85f8175065a08243908cd1041a082c1fe82f10dca0b9c186832904c60bcc10783750e72007c32d8463002e027c69c8085000e1dd44b489630c620fa43c091a702010cb6104872119a2509c1bd832d01a210664b489750b4618844bc432d936a26fc2d186211381084e105820f0652005c00f809f1a7202cc32d81ff04120dcc97883f7284e0dec19680d1019626044d7855f0602118c4df84a90666084c7f18f81201e057420c44a9841212a2196c2090166082c10792f106e60fdc1f0894f12c6255cb2e832d066612a61888fc8865b3f2c665832d1ba10dee78683331e0d0ca605980070412082c13282f304d2083c1a886c706520c4415f83fd1e060dd49ca87390e9a1d6c1bd86670cb212a47248feb08ee3f9a32cd013201e11dc72644a9841212a47288fcf20660694b8144a984124d4c3f8925b09523f4c48a8e548953020423b846f099a394a1bdc20b04123b0c7628ec91da2385c76681a52bc90ca61058017041e0824012835107ee0dd41b987570eb64e54a1583d9018e3b0c7628ec91da2385c7668333034a3aaa059c20b041202cc1fb83fd06f619641a88007095202cc1fb83ff07fa509c1cf865b0ca6082c00b801f0cca009404f876511d60de40dc855f0ea64d3c2318329126a031c0998736926b3b147648ed11d9a3af47698ecb09022242475c659002e007c04f819106a2001c05983ff07fa0e7c32d820f041206b40ba834708c60d0c4358ec91d763b3476183311d5521ae00b80251f2a031a1a1d427041608247f18fc71e120d0c7a947658416005c3aa90bf06f1196605983f707fa1b1c18894dc89735b644bc43298416005c00f8025013e07740d680c71d7a3b147598ed11d9601a4194943b1d8e098c769437b862209921a1c331071502ce25480070416005c106820f004a0d441ba83730166031c6078c0d077a3b241048ec3002e1d543a98ed127563b4c1638ebb068606b498342c7866249f40d190c28167082c107837306ea001c3298017041a007c332802506a207143a687550ea653749d582f3058e1bb41de873709721964059837a8cb3082c104846508761d9432c8fe31f8e3d4c7f5908f1fc91d9680a904d1faa409c8478f6086f70214105820f06e605441ba8739002e007c04f837b1a72199c5c7850502021edc3de91ab105a08d4a4f89628ccf27f4a468a1e8cb31a6c2938465087619644358f308cb340347e688ad1eb112e6293820b002e007c0ea81ad0aa63b147688ed3013e3b2c34d846510d650ea163c20b002e007c10485df074e32fc6618ce9082219c434d81ad013e119411f920f058e127466944a9800e005c106801f041e08240128ed719e6406c67a8fdb018e02cc3c384a9200e12e41de81d51ec60cc44c38301139512e61058ff107fe0ff4a1383291e3912a60128017003e001c76b80c70f0e33d4059901b062208247ed8cf519e61984329820d041e0ff41de86e303aa41847b183310dba261a1c5c95901a226aa194d679058626ba117c98711d6046c48e40b3838a2fca003c0070166198432982090dc659c2003c0b3000e260411783ff129e509c0688f0c845f001c10580b31fc608247e586610ca6083c1a8837506e60ca43f291bf26a6403c9ca86e3045d0ca601d928b103219e480a87532035001e10480b31f96082c7f186610ca6083c1a882bf07fa3c0c1ba80070fe2496c10c86e3202d001e9a9823b0472403c34d8007272a40542548e4c816742ec05941af86e6034e89c8374816702cc105820f01a634e44a781af06ea0fdc1fe898f098226020d7c20b01a608240d7809d2c2106be059820b041e034c69c894f0e9a267c3028739041206bc7e38fed04321fa492383291302509cac6432984163304661820f1a72253c0c8865b0ca60834332835107fa3c0c333838b02a20efc1f381e923561f8441388d92b7a0ba416cc2f3081906be10780b306a2082c0698d39003e196c3a68463035e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x182ca0840b38a560b341a18653002e007c014866501660f640a280d30b8a173439b809f06fa4dd425c808d002e00940638029028a23dc4708bed2ace242a069c2cd0f12034c3068d9a81a70b341a180d30a56005c01282cd01660f6406380290686051400f8209030a4c2447b8bed1d863aec1988ec881670b343c48343002e083400f8029041e50ac292822f028a14c42ef85e1077a0fec0c29309016514c6292948b059908be1668789045d14961a1801700521714292814b289914ae1668789045e0b343c483d7041a08242928637061e5a6426982b28a4b00a41a18017028a0b343c48653003e199410485c50b9a1cdc1be9375013e12e4046930f11ed144e08d893c830f082c00f8029041e061c7b7818a897308247278e29261a397429889d686fb005c014814b0ca6199439b890513a2286408f89c48103020431242cd83de18841a18017003e17343b1809f275507be0f7822f8c1617cca0c81c50686005c0148665281a052c2928411074e17b20f7c1ef0c6e0df40148343002e051432986650e6e08bc16684b90a264dd20f7c0290686005c0a2865b0ca6007c33285c50b7a173439b822f08c6027c9ba82cd03e607bc7b1872913a10b3650182cd13ad12e60f9852a845f0d0c117890a895317c427144199fbe407c11fc331047d101e3e791b106ce56421dac20b0412001c8058ff71fc23f243ae8757200e350c804438b8416083c9c6437d8c1650321bdc6dd129d0d7e36e891c86af1b7437591888687173c31042cf8d9e09e2069c20b003e00a410783f701a60b3a059c0b311f50cb63e791b110e90ca68d887cf079a0d9cabd909885e3082c00b801f04124dfca6e42e587ea4d62167c20b041e336a166c94b12790b2e3a083688303082c10783ff03021d341be42c987d20b0e1659462847f0cccab9422f91ee284447041f3823a047c49341ef841207bc08f81f31eb611b47ac41f39c6238bc715846b1c661d8471683331c6907be493808d2c5d06be04695f0822705d42af40b38166083410480e3035e044c493822f13960f8c0f791f11a162344b0386d7015a0a4c15d898683df07cc08980e3045e272c1f18927078a23dc0d78029002e0514105840113563d5c7f1811d13ae08fc0f78f0d05860b24166840706be209a11fd3091f0216e40ac89da83e7038c08988f7035e00a400f81f2845f038c08988f7035e00a4059820d003e083c66683bd07f607ce0c2895902aa3e02089c23f022606bc014801701c60514059820d041e08bc1de81f302363d5a0f9c31503e6481449e41f3ac6e2504117851b0b7207cc9be42c58b1e164439c8151259907ce2dc851b07c2196c329801f00521c843a8875d275607cc16285570bb60b3c2c9893107f606120f9c01f005216542c781f303090b3e1e6877905972334418868e845f194c33285e90bca31f44db804102360ed43a8875f1b0257e4b1b81a112822f9424e858e822706bc014801701c605140598209045e23fc1f1811323e231f468589b7066e364c42f875d05830bcca6e4113845e23fc1f188e10796070418a81af0052005c0718145047e0b3c20088f3022605440f782e5104e203c40d83650cc2196c16482c105963cec16f8f3e85cb0bf4461411391e60f2c0e0831504120b9417887392dfe044caff882705e6230a178c3cb03820c5410482f11eea044c84b88c12cc50bc63a08363121e3d3c091873f12150b9610582091eda41c40918337121643343a8875f219e46bc3a0890e859f23fc1f188e10796082c472860729b22f4441391a51f8908fe0d7901e845f06bc11783f911e6198432d92c70dd64062117c029002e038c0a280b30ca619948f885e9136e0ed402085c72b5906be014801701c60514059801f041206bc0c2818b04260fec8f8823f059e0cc44db822f06b616643a88d26859f23dc49381a3023a275c2dc8ce2847f00a400b814518dd084e109838106fe23fa109c8f70706272a0d7c029002e038c0a280b30416083410781af04260ef411f88f70706272c1fd8da712b108fe0148017028a3d2c1c0837f11fe0fec1fc83590685084e63a835918d106be07180b3041a083c10481af047e0d64167838106fe0cc447f8c9d04250b3e05980e3035e08fc1ad83590cb6199447b89270706068c08e89cb13ae0fec7c491f10b721d3c65a423f84160834107822f11ee0e0c0ca89cb193e084a117c20b041a083c104838106fe0cc447f8d0304270fec1de41af81c6082c10481af06b20d740ca88f7066a0cc4787907c835f038c059820b041a083c1048213193e3e441de833107c223dc4ac8927034604747d581af13ad084e071820904260e041bf83350662238447f8fa127a61d4c3a894dd24320c3c4798d83045d084e1ab80e311ee256449381a3023a275c7c481af91ee16e42e289db1776277a059c017003e00a40e381c501c605140598185035e084c47b8bef12b1084e014801f038e02cc0c2820b0412084c6968d09194231ec1b183371b1a36243a88d908427082c10482130662326c1ac8d00842731cc1ac8c66835f00a40598017038a038c0a288fb1256271c08d8c6c81670eb40e380b281c7005c014820f04120d241a38735028d02ce105801f0052083c0d740018ce200049fd40078cc2194c1058017003e083c104802506a2001c059872106520b941ba83730426) (ReplayFast.packedGroup 6 0xb342028209030a20a43c58328830b39e43c283c5081610341b3887b0dfa18720c0c7cf10f6281a0aec1850a4e0b3407189df0426102443c887b235646943e791b12322573c08887210302276c2fe815d11ee5b044ac83ff0416083ca33873906e905762fe88df03fe0644367895907ce07ac8c7806302ba003a204c2130a4e19ec2c587212ae61024ae7467b8416005c0148111028a464436787cd022625648d591a513b6463c61186598ace42f22c5c2130cb21f348d5818113b6281c2c588f68303060428d85b91cda1d344ac85db196e164a32cc2130a4e0f148c886590813237c10581ff118246ac20481910d9e044c4ac89db07ce18040f5918f00c605744414409918246ac46688f7140e276c0c08959081206548c746598cf623dc503947513b5084e1e28405138e0f8c32c8213060e590c20695630e4220a441781110f9e46c4412867ba8ea162c4ed465987c60f14b2f88d12c0e20a441786d7015a20942fa941f087626cc4e889db0c63168c611458b9846168ca8b89d0830b038c318865913ae162c0c288f723220e943e789db105221ec6a581f3138e18040c089588b170f142c589590d9e271c1f1867b060e558a33dc58b12b21b3c4e383e3060e590c29796828b170f141f386010b16477232cc029002e053450886590cf51b3e105820f1a7119ee0c2890b232224ec3e783e707c621ec4b789f1140e060451446599422082c107865906ce0dfc3ed887b13e2044c69c8a2912de308c2d1918f0b36556c50c465994220f14105820f0cb25364b2f896f1a7227c232cc3c50412101c4144631859a038c4ef8a11145d0b3616680e28c4f0f6c160453787ce5b7a204c3c510621f5ca6c909111ca046c4ac434da6ea1372166c405059a082416083db08121c841a6811121221f3c41483b50469102620282cd05820f6c1da96888583083c10483490c4e0d1a0f6c4590081038e18380e3128e009e0138885106208d2071c1ed080a19843298017004a0b3407183db0dc6031c68c41ed860e0b0449581ed081224f41f1820f0412590c4f587210e52249c1a483db06bd102639c83e3078e101410495c1059a249c4a3837f060e102441391a5194d07b6160892b080a08240f695c10b960b3429b872119ad14de49384b986fe0e2e1e3950b0ef107b60f68721071618c4179968887170b04495820b06e757f483741ed927a0b04495820f041207b41b9892706921d9c1ed859b0b9e0ed4b41894686e70dfc5e341ed880a07b4166878a83db0b0449583e3078e1984329820f04120d24b5383db076a3b744a385cf09721da437186bf06be447483188c111922334a5f91ab234a1e94418891729061c3420486070dca14141ae907703d90b061e384050416083c0898d391282245c1f382c1128e14dc1c542c18416044c4a0820f1a72245c30283e7078e0dcc0a8829d0582168c49b43738416083c1b992f1073e248432c92170dae4472160c3e703d246ac413840d0d8e0b0232cc20b041e4bc41bc89210e72523417982f52d32247229bc20b022625041078d39122e181410482cd07b657041a38349127a044439085170ef2230446391ab234a217485e85370ace07a21c5c20b041e34e448b860507150ed617982f08717082c1078d39122e0ed446091a5217a1ce41c58dbf124112e649589412a4e0ed61af911c85e30b44329820b002e007c1078209004a0bc40c894dd2ce61b1c25c83b5064a57049ba86590f0e5a9c1a681ad27060dcc33383ad0eae5bfc1129087224643e4a0091128ccf005c01280c7125656e44c64659841608243ae87532196421c876912521f20d6c33d804324d50ed616894dd09720ed231bc75d201518c63ae94dc85230a3476a82911d860a3c763462585860e5490245e1862a48122ccc601245116261e295d52a75155619688288a5717fc3c2451384e21bac14a41f38b56186a0c2c1f3030a242a0f9c1f30a26275a25cc307060a263a109c213138e27941c288fa85a3083c10484b9073e0b441a491d929b90eb61d6852b115e3eb2295c3631176431a1d6d0eb11763ec2168c52b05a20eb405994dd0c0e1b1c2aa82f9130e0f348fc8dbe8aab12e41fc8981138226d4298c3d10dba141ca78452b875a12e41fc86610cb602cc37894dd0d7e1b1c2988981138214ac4da4531a9ba1bac890875d223d14ae28386dd288914962d796e685a30b4425c83f907ee0fec4ac895d0bfe255c4a786610cb6194c37186f10a4a1bac36e8dfe875b12e41fc83fb0cc2196c32992c70dc60eb44a7852b12ad0eb625c82d107f218041d689811b7e23643f09398875b198432986e30cb612e496382d107f20eb44d5852b8dba529a1d6c3d10c02070c25c83f907ee1ca41d689b913e20c544a243ad8cc2194c371865b09724b1c1fc83f7075a1b74a5389ac875b18040e184b907f20ebc1d6852517c223048d28ddd179226fa168c0b309720fe41fb83fb134a25e44fc89c105a2277a292c315079a251225cc4b9074e105a25cc4b9082e0efc1ea83d90a4a261ca6e841f123a082c10782090f121d5c4d28375131a0fbc2ff840711a621ec3c286f50c39149636e84b9811247c41ec83d5002e0094a6e80c70cc235941048ed5202e107c7eb828d0eba261c199906086fb083410783d72d325a441de4185830a23da117c5f1144d061609188e081a7)) (q (ReplayFast.packedGroup 6 0x4d147b246878d362244456874e84cb012c037869b0ce233dc67c84f7093a419c04f86f520c6407434384d504ca415424388ad2cd21d3e7b281ad1f1909969549396808733dc67c8265207a1d3c72f8043205a2fd43f9905a906b1c14824428f851e418a40bd05b00cb13a437d90668087010c03290488087010c78f8265207a1bf427b906680cb010c78f826509d640f2021c04300ca03bc824406581ce3b640328265207a13a483393390fe2496c5e584d320c51e6e82484eb0f351fce132903d0fb31bec382874720cd1f0627b8f1e8f3703ac78f474f84ca40f40758f1f09d603dc824474789d24122341c4cd01ce3b6221cc4e920cd0996108843905e608cc132443988721d1c353806d0d0640b4021846708d2412482a901d0e9e1fc492d878da6661d84835474fa6724d4483384f11e3d1a0e3a386810872119402593750a4e1a0c824846f20aa42fc99784b11f1a40748358f65007e040c0ca87c08d0701b426584cd20c63b6410c80e70fca3c7c8df9339096b13c483344398d4e01b43a78e5f096a412421c902d099613348318ed904321f948df82ff047910e63a3874f1cbe112421c868320391d3e07b90490e9e1d960788ed88e9f133481684db106a4b9a3a3c2f3042208cc13344b5896a1c1482d44b58e8e3b6426d87e5106a4b9c81684b509b2418c33a8bcb051e407401f82171eca0ccc9a7906a8e8f1c1482d906f0eba136c83587e526851a0e3418f65107a423c835876120a91a0e353806d0d061fc442093710f1a4ae221cd03d08723e323a1c58120a91cfe7b2868311291cde32b8f648e0f1d1c18f83768a3b147493046978ece08943b6467fa6ea132429d85ec83170054008818a8cfb040c1ae819502c506060c094128cef1ae46da4197878a209c41491ab0f9e463c0cb91d08c93167440b42a3805e0a8a31ec5f910ed18ae1e0862a8b1b0f54a51458388ee19da2b3c47d185d13e61c0963688ab184450b4437802a283a21ac3f724e10f3e238879a84830eac12043b9874e25821dac6df2a250a261498288842b080c10a43b3aa5654fa1cdc39507350dce1e5957a86c70ff434b42eb876645ba173c2a92d350b7e2e58d5085b319f433f42c187da227a120c3b90c9108ee28d85b7139d08760208bc883ff36cc30d40f5876a03d40ff83d705e6083410482b3018a0bcc106820907ae0acc05696990dae305417f892083ff1d9407ac3b5060e07fc105820d04120bcc07a889d2d320adc1cf83df015a0b9c4988ce10f9a038427c84f72966258a07ac6d70416083410482f3043a0acc1cf83df05d224c4372871d197a228446587a719c203d438386bf29b9087605680c5182a24c20ffc2bf076a082c106820905e60f3c43583d7188e381402082b308ca136427b820b041207fc5f58d03086a34ca0ffcd13086a3662014c3e5080a0afc17e8029041a33fc67e820f077a402c1048fdf080a196c329866506221dcc1ef815d03fe038a014c0010dd6000e1058ff5043a41bc014815106c60de40014029a03e0874837800104163fd435082091fbe0f841ad823b0fe21fcc92d887100060ffc1fe8957135e527c01491ab0ac2044c413874311e6229c347863d042d000e10e906f135a27940018028843b00041058ff50d42196c33282c106a21d3c120821d2b69090600086e50cc2194cb7f824120ba552c38686fb29fa1b8a160c00105821cfc38642c180520b043a689ac85830f1c000820b1fea1a8437283e1057e10041fe800320de08747c7824106b2257485e942311b6032441882d905d5090600086e507c20e7cb7f905d2a961be4379951d11a2038a10ec5610b06163482b903f00da4e943fa884508aa089423a905c8007082c39c837307fa10041e3800104163fd435083e112ba000ca4f91ab104e4772001c60f0e7215841048fdf04163fd40a8806904821fc43f987f524b60d3c43888450e8630c431e8711207e41b422c800311f658241048fdf0ca6005c4f89375058640bcb6f96f8800705442b086530cca064499b81630e6e000c19296df043900a61058ff50cb6007c0148665058210041fe818f0e9e3e3c837836313ea25740ab85670ad623ec82b96c7207d0b061e3800104163fd435082091fbe26fc37382c1060e5232160c8dd04161ce43a0873b135a48241ff83790cea19e44ab81510eee1f64a4f400185be41a410482df1fb20e7c106800108260b4415982872d3213642699029208e142c21a400185be0e7c3c580b300020b341608930800302cc2f98411064a08247ec820b1fde083c80c83490eba1d7c3a8905920a2419c1ad800108ca12049a7902885bf0e7c107820911860b7c3c580b3086e1882461c6610cb64b1a16fc6610cb60b7c1048fdf073e196c00b820d003e0bc414382b32d321364269902f209610d4232847f08f6119c7309057183e40fa45dc9311396005c014952911fd0df61be82d0915f0f9ca8f94f891070dfc18a8c3a90eb0f141f386011b961034074955c90d70fe4185837c8ca317fc328480f878a558a3d2c3c109751d9618382ff135d1d4e1f496ac8e7f0ff44f2470d8dd626ba33dc50d1305162e375892088131bacad443298b3a0a72109c0e3126107fe1e99563066e590a0aec15d139506164c782090e3a21ec0c28a0b140e18c447f89fd013a59ca0c2c1cd0c4e057407183e90bfe) (q (ReplayFast.packedGroup 6 0x3e340768f1f00ee086a02bc679006a375c19993e2807f015c7f98085028e00fc03c889a828f1324266803b095610ec02b8ff3010a00cc02a803f003a01f40de88b7028d015e01d846500664074100835520123f741048057042e3b6415394c720d619b4b348f8d0cae133427740578d3600ec23280330f561ec48df889908663c947c6906b020a531c8cb8056842f00c423280f31ad241242559054807f00fc804820189ea1d9201fc03f207a082c01d803319ee085c83386b505ba40741009055095641240768f1f01e63b6432b81f9049e4b7a10bc03f207a085c82a82012039085e01d84ab046508060d28c0904a23f7201fc03b092e412402e803f203901663829008807f00ec24b90490932415467b81a50e0a402412882dd1fba48ac01a8351280641ac343868b0ac61354279927e807700cc02a934f20d619b480e803b1cbe00fc7ee80352666496c44a805928ba418c3799067042e4c0437f8200842f11e424582018e8e40f202cc03f1fba4074019934f20d600ec72f80352666496c44a87e911560ccc293854b04e6123482a403f80664d3c35f93bb0a961da201dc03f0076094c7ee403b80b2415401f901d00664d3c835866d19ee33e410085510076496c44a888d180a40f201dc033269e41ac1999333042e00ec76c825709b20a3c804420180660154a2e9063007e095c380900880b300fc01980550a96095ca2e8201201100fe019934f20d640743368ff3047a152c9dd8fdd00b259a41aa8f8d1cbe06b401f4059806608f42a593bb1fba3fcc80e934f20d60aa472f8479006a40f499980590fca3e348df843285533fcc019823d0a9640740d9803f1f1a10cc3f8925b055100fe02a93750ca60414038803f00590aa6019823d0366152c9dd8fdd00aa517483182191db2027c26682c6847b1afc019934f0ed100fe02a930524cd00ce01f903d0aea08f47c684e7203a18ec804803320b63d94154906b279e4d140c98e5e855315d401f903d203a0aa4019905b1eca4cbc2a48e5f277611e435592651fb915d601f903d203a0aa4019905b1eca11942598e5f00c21d3a11ec23d09cf0aa4019905b0ce219b47ee868320d508f680e803320b63d9401f903d05524f3c72f804b217d00fe80e82a90c764024019905b1eca33dc67c8499007e3f7412893bb1fe6152429d906b268a3e34b6b86b324c2419c27382338df2412201fc2a90932407431d90090066416c7b2803f1cbe012c997906b217e3e349a2819384ae3fca02ec6f920cd00fe02e901d0066416c0c98ff3007e0d520c9d01d1eca0214019905b24fa1fac3d882a9093233dc67c93c52b8646547c6857517ee19fc44d84e9189d017680e82a90c764024019905b1eca1a6434d8695207a3fcc833849904a24f148ca825705ba3f747c685611cbe48ac93e805d0326040c1a88c5a807f00cc82d805f08f2122c81e90490996418c01f8293099a3b6201fc03320b63d9401f823310321f948df823d09d213ac14242c780ea4124238903c855340743d7903d0066416c82a870f1cbe123431d90091eca0aa47ee8355115a0b1c7f9869506a2419c16e922a855300cc82d90550e1e397c246863b20123d941288ff30d363dec3d888990afa418c15484cb20921be497590668f5f3d9482a870f1cbe00cc82d848d00c240743a7d2bf0d551c3e82a870f1fba1d3c31d90090066416c7b282571fe641d480e474f8066416c23a8487207a412426584e920c61bcc833470f8c76097480446a1a5763fca341c549277518ee31d8f1f0066416c25ac70520921bec25a467f891613ac824463b8066416c0738ed909eb1364100c70120c503be5e491948067080480480331e3e03bc341904881df0804804803301de3c7a277d04901da3c7a100c20104c6397a100c033010a226c0d0cf1f099a039476c40339eca068403b806f00f601e47c68e5f207a3fcc0198bdd040106860d08201a0aa1d8c83741a199f233dc1008fdd09b6068481e425f84be402226dc49b21662f249dd41a184023f741308e5f04aa3fcc7b281a10066017c23b934c84033d941008ff304b2402426d9049099a3b6412d80f11cbd136e7b282011fe6096480480f704b6397a100c0432012098c72f8201207a126c85984f709d6158483390490d42407427a931709121d0c7c64201808640241318e5f007e08043408cf719f21094353821b209213342568ed909e2419c26d936d08ee415480e84cb20c619d414982190d960abc3f2888706b21c3c7c684ef0cfe110c957926889b7067c80e421b80864024132905b04c6397c80e821b08ca11cc244903d20aa42cc27b84b10b0215848338f652ca23e3210dc26520b6010c80482631cbe40743a7803500be023c3d687ab24b64ccc835821b1eca4d3c24d84da8437099482d8043201240741318e5f006a017c3a7808f0f5e491c3d6925b06624f9410d82870c7622fc15f89f689b7136c81e44f5808640241318e5f006a017c3a7808f0f5a496c999906b0f564a348df8cf719f2158495c903d09364d3c27b84f51eca419c19886a1043642c433a8f8d20c6161c624474f834a067c82a84b11ec909961328ed909b21a1e37f906284cb09940798e5e84cb1a6c338806f04ca40f423886870966415404e901d112222b47c68f65020a1fba343c04b013e40743439055265e42fc9c1906b1f1a) (ReplayFast.packedGroup 6 0x47c43788041061e1b8c2f285df0416005c10480252a02143c06384fb2cfa127424d826880b31984329805919d60c3c3714059838e016c02c405d83f6253a02dc30d03c6015c330865b0ca61994adb805b01a230dc61c91f080b7016c4e0850d0c021c6c187898080b7198432d86f10a010166187837a80af1994329866107f6196c1fc95b71186104c18786e300ae255c1ab894e80af015ca6b898080af03443758f468093516485e40438a3616d42c9403f8a3616e4307845f1ae500ee1229546806f036c06a802d0d720d4a01ac26b0092099a019c66d2cd100c6019905b006240b401a84851cbe11f4824846b207a13a4833803b1fba097401b403ba03a00d4018902d0066416c23e904908d640f401d848120aa121472f8043036206cc7c68f6524fa1f948df90b11fe6095c01f90088087407401a8465006240b4019905b08fa4124235903d0076121472f80750902415401f900904ae3fcc9c1809f1eca005493e87e5237e42c47c6858109d64c6a01fc03320b600c4816803508fa41242358065207900de37d9008806b00c4816803320b600d472f803700ae00cc0188035008600fc25f90491cbe416c02c805f00b901660198043006200d401f84bf098a397c80e902d20b6041c7c68581006e41240768f1f011e03cc0c8819f1db2061c39b403f806a397c018902d0066416c33780590f561ec494688990d6200fa02cc0351cbe010c019905b006240b402c849f09d6116422d90551e3e016c9538c891eca06440cd93411f190166018902d006a397c019805920b5017e02d87c0808700d472f803320b600c4816804300b35a4c81e405785421eb2021c043209200d472f803320b603b478f84f700b9010e80e8031205a00d472f803320b6010c44988990d6e46fc81e87b1020e3e3427484eb1e3e016c6448059034a1d0c8ca4043806240b4019905b0cde4c0401fc6c1207a00ee019905b0d2a10e201ac03320b600ec81e8699006a3fcc018902d04a63f7480e803f192622b439f403f9f1a01ac019905b00624ebc816403b80764024019905b106a00ec8048033102d00ee0c98035806a3f7412e9009007640f401f93251e3d00fe019905b006a3f7412e84b5201100ee01a8fdd04ba402401987d920b500d6019905b00ae22540188f93205900ce01d8e5f006600d47f9403ba03a00cc7f9805f006240b401b803f00761fd43d888451ad2023c82a81991f1a4c84075403f807e3f74018902d08da11fc81e904909d6018201dc0331fe6017c0218085007640f402c84e91135010e01d903d007e3f740198ff309ee419c609825e807700fc7ee820900663fcc02f8031205a00dc43993a526a63e3415f83510086211c3d9803b011e3d940c88053020a03dc06e811881ef00fc7ee806180c23c7a021c0330d4100fe01f80430f5a015e911805681d74aec81e40599fe6419c14290c080af00c4973902c808700cc7f98031205a00fc01b8d6917ee41547c69321207a00cc7f9908b0f1900fe0198ff300be00c4816803708da120c23f903d20aa412499084eb1f1a1d841ac906b26661f948df823909d20a12019c031205a096c12c8e5f201200cc236847f0f3640f2019c031205a096c72f8037203a09547ee80330f5a496c999906b0eba41ba019c0331eca00c4816825b1cbe407412c900904aa3f7410580eb17ee3c7c7c6865717c63b62019c031205a096c72f901d04b2402412a8fdd19521fac3d880eb1e3e00ec81e84eb006500ee23686aa8067412472f80f704b24022018c0311cbe00cc82d803b04b63fca01dc03320b600c472f803584c6098480480431fb900ce0198fdd0062397c01d84af209200d481e803f11264a341e78f1f04ca3fcc12b8058807f00cc7ee86710076119401a9301207900ce01d80311cbe00cc01f906b0aa6531c1a29197013a052201fc03b08ca00d481e86990062397c2599055007e3e344818f2e807f00c472f803f04a63fca01fc0311cbe00ec0198105035a00fc835866d00e2119401a87ef207900fe2a987ec806b00c472f8cf719f22fd424e803b20b500c667b8cf9007e416c01a8fdd00ae3e34018903d00fe136a018c033007e416c01a8fdd203a33dc02b8f8d04aa3fcc08284b120aa06941048cf908ee051c78f80770cae3b64018939b25461eac2b091bf26a60d440c781f125f64eec25680f32091051e01a8fdd007e416c030c0eb04bd015e019803f20b612c482a80351fba407402b903d185609547f94057806600fc82d84b1006a3f740428151037a415480e81a50d02015467b8cf90936136c5ec934f26ea00747f9906b0a4e190419292e1232e051201ac033007e416c25890550d02015467b8cf900ae40f424d93750aa2150c0308f8d03364e5c01a40618d5a2f24b5a4035806a068482440358066015401f905b19f2015c81e8bd91fe6017c24d934f20d600d425890550912023c3d6925b2666407202bc033007e416c258905508ee0184224803500ae3e34296819b0775015e0a38ff3006600fc82d84b120aa021480e805720d64d3c25690491136082c12c86571c3a40220a3c033007e416c258905508ee00d4340805519ee33e45ee86a71f1a051c82484cd095a132c76c937520c64bec33a8219052630443f282af032246fc1a880e5274a3c7c15f81f10231051e01a8033007e416c258905517ba)))) (q (q (ReplayFast.packedGroup 6 0x17cc2e29432868b114c3018607128607bc4bb421788a6129c10b85fb0c0650445154217842e129c1a285cf01a625c41fa8789038210a4213882110a2234c465913b0f05085e25383450f1217c410b4345894e070422982af01a628ac50d890d085a180c2568971071a05441a244ad8c060b561fa82d51af9129e07f8497892e281224fc9bb13cd125e2e286208923180c1a244538b7a18821a2c429084a0d1221cd6670bd910667cc93dd1219010e30480428397424c28d81cb039210640b9846128791066032802d0886155a1dbc5c50bdd0df61f482a086c7250c2d389388453181c0e18429084e214c20c87cd2a7507ae41f8880839f196416c40ff81fe1882080c74d04c903fe1db83430852109c07f88e70b7a070c4888605020220843ed41018846166c15789070a1616f448881011092109424880850c0a0f9c28885f129f254140f481eb11fa23d40a880c907fa3c0c28087071ace0c5cac180f50452579a080c60507ce20ea07fc59b076e0abc07f896b039e16f451040ff8b360c1c3058343055e142c046837d0202213c05687bf01fe0324288925304360d8c72943b78686188415784330be2071c30580410bda07c42cd8307055e17141db850b0872238c47a83c507ca113e2aa840c876f0edc50d44398b3614442f8808d020202b49298da52552394a219c5f1038e182c6da80e10a02086c37796b50b0e01042f6442d885a16b42d38a2a885b24342cf891088330f1c213842903862144465877907d220843ed882f0c8e18fc6be868f057a4d8c39543cf906215721ddc4230852518c394929a876f24e41ab8906870f09749ef437d88461094046849086f7181c4294101811a108c21281010922212c3dd4363809601d404f41cf8c0a0a340e796c086bf049c0a343598852109c301941d1bb90d5e2118429023a30fca9d4355862e502a1a9d5190dae3064916434584ba218c2b742d185a21dea178c4230852047461f90b485bb10a421287410ae50b660e18429084e17643f181e885ab1f743d1828c85a31b5ca8c42cd860e590a163d539127d0af61f386470c8a234c3ed8829217a07a49b994d8855f173431042a9838610a42138607171a208406487db019d0a9e22c8942854310a421385d910a2526c41888d9046a1bdc3c24293907e209a147d41b10a90a36214842502ae15ba142c611287909ce06d81fc84bf17dc0e2845904bd09962fb81c50b72146c989825f8082424a12ec4270852208212cc511255909561fe9496849f0f4ca78424d8b56518ca3688cb0baa20940f9423fa0260d747c4423d8612355211cc60d02ba1e42119c6c3043e467416c8d1b04fe1cbc02c422587ee0c34781949d04860ec439c908305d1042630985f901ba04241d783a70f2200642084109838a04242f6421d87861d4a10dc51109f908660458b9e842f173c5f842138c16144427d4037806e084c52081231525084e08d811f15d100de5678a7b023a2e6a000c001006d083e0008a22841b000433b420b8002195a049c00101250826000824c8403000431641f18002198a0f7c00113dd06c600083b6835b00042164019800200620d0c0010f8d064e00087c4831f00043cf418780021cb20c2c0010d7905ae00086ba82bb000435c4147800205aa083c0010d4903de000836281eb000434940ed80020b52075c0010d09026e000809a81c7000433540dd8002037206dc0010cd103560008642816700042a6408f800212da032c001094d017e000845280bb0004227405980020e1a016c0010059001e2ed879080070fcc46b4001800600048cb82f08003000c00382d100be0f5c14380ad2d321b5c07a8cc906fa21ac0008c150b15001e1098059000e0f14001820900ba1034414871d00060bc202ec00301ea0a1c17840599262016400186610ca6082402e893100060a1c07a862711750186aaa821c80bb263c37186dd051a305202cc06100b224c403080b30c4e0172030c0030412019410980611426258c30094e10a1a263c30e871d10f50196001820b04121b3c13382130d8e018450989e513fa5384112818501ea05bc1d640618006082c1048267041e0bc41838fc91fee18dc803940706660572003c0610006001c03283e3060e199a032c00305a20fbc4f240618006018403283f507e6258ca6089ae80cb000c1f091f680c30f84001828701ea332400180e3080a0a1c32d86530cca083c10480f50e3a3f2466388290ee6103c11f815c80bf000c106820926f20b4202dd229235a462a02cc0b329220b3202bc3c1115d01262ff801680530fcc33d4025a34a46ac303804903d1007e15e8806802f143438d400380ae005c001801f0f1602cc16686271261000e00b8057003e000c18480250e1a41a2012c6610cb61bc2001c20919fe33f432d86530cca083c071802900061dcc20c815c803f465c00bc0570622016c02f8059057e005c106801f004a07bc0018cff0dd9016602f80570622194c33086e305e601841e390650dba0162030d4d7131d017e02b831100be0af202cc9a50a1a016202fc05b002e007c01280b30f0e1d7c310405b80ae0c4402d805d859a017202dc05b00bb263ca70893080b70bcc07194e1134a14346e5805c80b3205402e405780ae0f5c1ec83d5082a194c33086e30412419436e835f0832261a02bc6610cb6194c02b830d00b2) (q (ReplayFast.packedGroup 6 0x337c66a835d0b02325216ac5ff0852109c79685c319bd064e07f85ff0852109c0f7838d1e5a0e646af87390726186c43d91b10ef21c8443f884d0846109417881932c8e25ac2df82d485e304441788423084a333c66f8cd50a961264b238a1a871b03fc2ff8423085210942138f2d0c3621fc426838d2c8e27fc2df84591b710e3621485ff084e3cb41c982db0732225c37b968281ff17fc2118429084a109c24889111e5a186c43f884d2c8e28841c689dd27ba03fa1c6c42307760e34515449183de25dc7cc89dd0776124451542f1884610a4519861a8353068400380d3146a06a448982f101a64bfc2dd8c2c8353034c0d484ab13c20e041dd89fb020228c2255c0d301150e2e069838506fe244c8e289fa835306a4069835884bf1ce413241a981a606a448985c3202506a606981a912f60e2c518825f023e125e04589e087174b2c06981a912f6044412f8a310716152c809438b8846403212fc607038610a421390ab092d06a606986110716044412f8a15257a0fec10089130f2228c40a884970f9206a212fc3e90716044430880d3078e102c414882b10b6021c24b8a31026a244c0d481510b72097ca1e4497884610a429a438b81a60e2c51883bb1f2e27820c9c6110846109463083fb18ca029c3c8819300a240942c0902087171844069838b040228521c5c51b0bee034c73685b90e42534c1c589fa870f082c3c842f19f32125a157c611040106860d0893301a625242ff80071286108c2148425084e3cb430d8399038621e443f88971abe24648d2884d0dca1ce495e88e32c8e24e41578dbf12450abe4a181c3123218442118425054e0384b5b858f1b2a12ac27f41a181a625242ff83871232001c4a18429084e2424796804d055e238c0d0838312520d5449642af8c2205bc8e28c9506ba24b20f7c601070d001e0f782af1232001c178962912590abe0f780d3055e2522178c60308521094178449794620eec4f041ef800e07bc2fe8387092e48fc97f81ef0bfa12444b28951078e12c2248c13503ba076c248449783de17f424b84af12e23e648cb81db13b2266c1e684b1094e2812258c429084e0c0479683991ff512be0f784970bfa465c7cc81db095e0eec4e684a712b512be21484270c360eec796888513120e6441888a6894f0fec04d449783de0abe0e182ae83df034c301849712f6070c2538a3103de12b67cc89e0894f034c24fd2ff06b1125e0698f9903b627841dd8a31026a0774248d361074202ec9798107005a0e7c2e58345ab3207d2147c40101b607d20f7c4230852109c394828e804b090c0124007800e238c06989130bfa10a421281ef0e7258f43d1887d01a6186c48941ef81a6244c0f780d3122617f42118429084a1d0447e8345121a0eec47c83dd09220544324886310b614d429981110e42517a248c31701a6244c1bb83ff070e239a1a2c0d3122617f492c88f9079a0d1448083e9085b262c7fd43878852109c0e18f2c868b034c489925911f20f342fe8429084e0fdc1a288e703860fd4428828d11b2232c43c87850ef61bd430b434587b2083a0f7c5fd08521094b1e81ef0f460e64a4742d59b7225b46cf4007870e055c003891902b224b41ff9524809b0f1c02640078ac20b542fe8387068a055c0ac8007085a108c2148427078e3cb402680ff199e337c0ca854b18d510b60a8896513ce0ffc7ce438d8876171c6cf4217871a49820d0c3c1070a0136214842703fe0e64796400787b2055c0a88007082217dc10b8970800f05440ab81a107b204fc026897103be0fec00341a182a2055c1ec81590bfa06849f7897112be17dc96c921b017600b430d8429084a21e4430963d0e7252aa0d0c151085a06849f98970885b054400e807b00f210b40a58d4113e510b621184252042152c8194387870e0b521c6c51f01b90e1e21284290bfa15bc3d1887d0c350b561a280d312920b5451843598f16201a16ac60301a60d6416a897a86c7180c1f7874102b20b741c0831528a50d6606993dd13c20d6450a84f913f60ffc1c283e9232e269c3018429084a374441388612a4a15ba1acc3d907f6083a100c3d907f608021a2c3450a4e15840698423085203fc045828d13c2216408f8534868b0abc293856101fd0b2e03a96a90b2d03fe0698423084a337c66a80ff199d0abe14688791845085e1fd800727e103fe24c85d281a708bc3c480d308a603fc1578429084a27fc506859f042e240430182cb12ca50bc4f382f187de1d042b687a3291d0b2e07f81c308a6283430180d3055e27fc2cf8429084e20841dd849103de0d6446989cd02a21ce44f38dbf214e26c210bc0ff08a6283410b893301a60abc4ff859f05e10a3621484270c06214a10bc0d308a603fc50682af13fe167c2118429042e0a34431885b0a690a3622980ff141a180c06982af13fe167c2148425051a15bc4b2815102b2183424f42178be6034c07f8111023e51ec4e641ef885210941c340d381fe125c10b878901a618340f7940d127d034e1c68217068a1e241578429084a034c4b5897112324f741ec92ff12b650ac473895f0b4e05641f782cb102615ba069c78906c6173ca28821701a624fa1b1c3f5071a085c1a287890c160d8c486842d11c50d8e22982af02ae07a43ee87a3051a166c3198362885b1714319438d8f12085c22989431456) (ReplayFast.packedGroup 6 0x140d48a15003e28c44a4813f001227841ee813303be244c2ed8056835300140698949027e007c51883fb18ca486c2ed91b92a5604440698005129200244f080d7030904fe0698005003e28c44a48007027e04440eb81a9142a075451a85a11226473400489e083ab0fec308838718c106a606980050352244c00280d3003e28c400385a1146a184402b41a981a600144a4813f03ae044400f8a31084610a48e689e10c2647144fd87290a722034441413f81a6001400f8a311292001c2cd85f9018202ec208947b07420e7c4f08009023e244c083926d0351015e0698005003e28c404589e10716189200fc0d3000a252400f805712f6001c2cd813f122607741d0839f26c24bcc0d4c1db017603b40838344827f0014069805712f6007c4a480070b3604fc51a85a7144a17dcad6843b0a1e147c26f863d01da037422d9390827f034c0028949003e17dc0e28e6d007e05ac3b88bc880af007c00280d3129217dc09f805701a6001400f89490bee0f9c045841113c20e9c1ef8385134e374441380d3000a25240e291ab2d822f2451a4057800a034c48980d3000a252497f8a15003e0714003859b27ba07749b0923f13c20e9c4d38301179228d402b89fb0372059c0a0c17101d904fe9f88a14803f034c002894903fa07540a089e1026a244c09f812f003e25ec06e820f03520ffc1008a34803f034c002801f2c2e270a00fc0d3000a25240fe814113c204d4489812f038a109400f89fb06c628d45e480ed08c2336200fc0d3000a25240fe81d501a6001400f946506b107f60698005129217dc0fe921b142908061b189fa83fb0fa40698005129205044f08111038a001c2cd820112f607f44e182a1146a146c30894d313f65454414880911061c84b7695550882010422342a181a600144a481351226001c2d39503144907f600280d3129204d4489813f025e036c20095df03fa28d40a089e106c627ec0ae81f483fb184404781fc8403001406989490282278409a8913000e166c347862b104e28d40e7c51b252504262879518800b001410089430bfa042448c850d039e187443c91a5085e37744919561125908060028109123214340e79587257a248c49983e5130504262868429084e070c300810883df146c5eb95ad041648b20e7c00511c617fc00385ab127e16944a1851b0b5e24e42cd81cf12321844a69892d07de0a9c989943d0e7205443c188d510220da44948735058d073e00280070b4a250c2d5893f0b5e52c449c416388c203b605d80c10059003623096b88013108c214872928c64a6429c4005800e003410085a30b3a16942ff9197039e0014162816301d9001610085a50b3a168c20c919708460fa40f78ccf000a10ec1508906800b108c667842519aa0fa400480051436266c180849b093a5234b218ce50fce2f4a150d1970846333c9708cbb026a10ec635899513a60cc419b830110bd07be1f485ff0541073e2ff8201039e16940f788e725fe05844b241cf8852109c0e1941d039d0b1690e93e9140a04d44804163817603042fc859b020e0b1450d816327e2049c04981bc858b4bfc0ee813513fe0e7c79e95ac857b1ca429c42018bfe109c214820112ee070c42988c1232e2f844d0420184022834154c3d907f6097e4198613009a46e2100c4050bfe0df4069878b19f5073e1fa81ce83df25dc2ce897082c728342ce8a0482c30f1c07fc3e90bfe12ea006c0ff038a00340ee83a71791003607f80070b3600342d48161257a05bca5f94c307c2584c0b1845913a627fc4f687290971058e2ff8429084a109c2ca87390f06234c66a882082c316a42cd8f990bfe0584214842713a625aca3181c328b505862ff816110f2230430e94630a0a256c22c82a882c310a421284270401003607f85ff0852109c0b0800d140a4af44b881c310a621e40d0400d832215842ff800d001210a421383e9078e097c4b881c305b207bc42988211172209c469938908161e0c1ae816284bf0fa42ff94c32c2627cc4ec837f081620bc41281a18a1218720b0c0ff0322158400385b110d21f0c4588a1b032215842ff800d0012068450283e9078e07bc4b8816102de325415041ef8852109c0e18821057906862ff8429084e4af40f740ff8bfe001c2cd8429084e03fc2d785ab0342286c12f81ef92e2070c1fa885310f207ba12fc5ab298627cc1f785af143617fc2118429084a109c0f7887910a6097c66a8ccf034a12745e941ef8bfe10a4213861d0a0a07bc41088d3055f1e143728f1483df10940f7425f8852109c66588528403214c0f7c45919a906862ff8429084e06840e183f51042234c10041a18bfe10a421381a1071e0e641f7885311821de439081ef2aaa25aa0f7d4c303de27b20d0c1a1055e4f7428d85ff12b625ac307845904ca1d344af8381062a0b120d0c5ff0342209c8d2820184be1e0a0d0d3dd034207bc4e9868f13fd07be30893dd0a3617dc0e281ef1cda10442ab8731074e15020f7c6110a3604bc09f81a9287e023c016845d050906a6308851b0bee07148dc83af0bd906864ad868f12c9064e13880028213214c92540ff8bfe465c076c01711d9013606b8108800f001c0d081a901fe064c16a804d03de239a026c2d50c22530c47e804d12020fec100952b121a0eec07688f8809b0fbc2ff8429084a109c7968d5f009a))) (q (ReplayFast.packedGroup 6 0x2b40618ce1182a1f5c36b88cd27821c841c38bb52a322ee45088b9705d70bac1ed860d038e0e342f696a306950e361ed838b805e0d221c3c08d2c45061628883d31a321b5c65e91b51196142c3d38bb5216a061206fc0df056b0b5412f4185a45a2ee206fc25f056a0e1c28881850c162c9441f88c1076e037a0c2c6d70dba4ee45ac40df8a22182c5dc94630ef62e5c1e894b516b20314a0b93b91392494c0c2945d01be116c10d4387964a585c5bf42b583e2097e15a825f06b10bc68d8911c841f0f7c10742b582c20ad412f919700922d6210ec30104390ad612f82b502c22a3a15ac25f05e207ec15a82f506f717fc28682a085eb00a45bf42b595ca0ad41e382fb2a2a5a0c3a988290b5616bc28291b115de0b4457542b583f62b2212fc37b05ea0bc41fd8b89056a0f6412f42b595362bcc0e083d301162e8ca0987cd0fae1e9c8d288cd0dd60bfca708dbf142232f45b185fb17861b5c18783d707e646943c0873910060fec0e383b924c2147c1c38bb107360e7413782b50572013c05e815d01d50e1e1a88295117a553a17ac2f506f707ec178428fa43a20cc96c80bb02ba0a3a17ac2f105ea00a453a42f585ea0dec8cb850d0bfe187443d87cf083a2b24a098b6c86f701241b4c50d06d10bd628683fb05ea379c024830f06d10bd617a837b0da60df6aa6887a86f753841b4c41d16790bd620e8ac885e30bc417a835886c70e0ca9043578c02005a17ac2f10bfe0d5c1b082f105ea0d5c2ff8a8f0a1a005c30e8b5910f209ec18491ab249a57841fe8ba886af17fc59283c707d212ea17ac3570c020bd41b0c3e706a90d5e5928a57161e545417d83e5105e27ac41286d71b5616ac2d78b2f02122caa1aac3c709750bd64548b7e85e30bc417a8b3306764fdc8cb8af286772d8ca708df715e50bd65c4961716650bc619d860105e20bd428680171aee299a17ac2f106760bd41a2c50d1aed0bd63008017061a0bd219dc2f10bfe0b6428683d7232e0c2c30e8aab066347fc43d42fd862e42e2178c2fd232e0bc217ec5ff066e0cecb0b8ac90a1a5bbc30e873910f221ec8d587cf293e0cc4a09815105f90b7630082dc8677585c53a433780522c3a198d3992bc22dda17ed39316d90bd62ff850d0c3a21e48d595e122222d42178c5ff05b20b7600b961716790b6600b8b0084734e4cb5f8434814f0ffc11c80a7264d0b563c4822e858f593c46542c587d20bf48cd8dbe857b100491b42ab8176041a153c3e92dbd0a861e9824f0ea61bdc459428d8aaa5452142d48504bb55d4469422987ea070c8d591a506c2206a100c317217207520fec02d071202aa0f6c3170ee9077609381b883af0c2c84e41d58fb6234c85e8c83293d06a62878352827f1cd4aaa4005819241ca000c0010bfe001421484272992034e43d8d1480c31cd46b8401f8e921d1402c400181a6000451880611226007c50a800506ae168451a813f07d2162449d838313c20d544fd400181a6007c50a80050bea0f140e08001104e20a414689b31469000606980611226001400f8a151296278439a813f046a352c0d482f313f6269c18b82f50286270c78180011aaa0a040ae41a981a601844898005003e28544a589e11a9627ec18b8735280d04fe06980611226007c50a8005045225ea030c0d3027e00140e08429084e214446c81a901a604fc2138429000a070442988270f9a007c50a83c507d20744205840d015a01840ea89e080c3034c030897b003e285409f80050382109c214885111b2519c39c837f1f5e27ea030c0d3003e285409f80050382109c214885111b2519c39c85d90fc6214c41383c507d21574030949f019e10344e1835d01920bccaf789fa827f034c303860312f628d4ac3816f0b86270c069801f142a001404589e105f6071c1e283e9081a20a43e7966114620a140f68bc880c30014069801f142a0f141f481c10852109c42988510bb2209c46c87e3081a5af43c2401f81a604fc51a8427085200140e0806110a61f3400f891304ba218c0eb81dd12f5075e1fa81d683bb034c1fd86130f2247140a882dd13f5075e213842901a600140e0806110a61f3404589e10796074405694af134e0f5c09f8a350bb21f8c9cc82d9019e53e44e18151019227ec1fc830b08421c1c155413f81a6109c21480050382018442987cd003e244c2ec87e310a2236409f8a310a364af42dd897b07ea4e6416c80cf295e270c0a880c9134e108430795bf0b25007e00280d30116007a030c0d30c0e25ec3018a35257a244c002808b13c2504c3e8880b02360f2c09f8a310a36071c2dc94d313f60e0418a833b0e42018209fc0d3000a108c214813f1226047404589e12cc21f4442e82bc827f0014069813f0f9a598424b413f81a600140e0813f12f60a3495e8a3483ab034c179830305fa269c90889c2839716ec004401fa8262782004c5f50395001e22c850f0e29001606980051292001c2cd8429084e007c518800912f6070c0ea8a350b3e16843028a251226214c460946313c204cc8c641d5800a034c003801f1462075448985ad144a00244bd81c30852109c30383f51042234c28782ae83ab034c002801f146200244bd8949027e2304a3184ac835336fc4e1413f838610a4213837a80af18440e2850f17ae17b431e852301b900260698005129204fc9f4811101a6) (q (ReplayFast.packedGroup 6 0x183c75887672c761daa04cc06b1d7e12c4078850f087e026425e40f1a32e01ac0b78ebf01863b6c258903f20ae05d40a884b5019212cc23b80f101e61ea42ff88a3154e5aac59044b59e420394259c0971cc112c60b98169096207f42758df88963030c76d80971cc203940798f2109d6412a257c1c928e112b6248859309ca148422e41b7809601540db44998a1a12621a7c055029901ae03586150f16143c6fc406b8082465c0a486150c1e1584256878b0a1a412c7b38cfd006e12bc7c784b1207e01ac837875b0aee41742f6846b099240ba035c06b0d46210c1a7867d203d12c667e80410ac215ec2bf84e909d6134401890691e423b6c34e80e701ca402c7308257203e4c5c7fa44af99fa01042c08579207e133c264902f08d611b482e8e61217e098cb2c44ada32e052430a878b0a1a415c7b396c5006e16a42d78a43060e0f4c3a941fd83fa02f401644ab84fe0ae224dc49b282d015e2fc805689430ae415b80530711126e0e285f9018a179a24cd04120463d744b39042892f0bcc36b87211a6112462ee90a288bb1b8436f805888b70fa434744478ea20d2a21ec02f1d5110d6a5685671b8244fa214c78b0ed9109e22f87490b2909ce2008272849b047c12644258a3605ac00f84412dd90f3e13d8309079d102e290871e879f0f7caee439b82ea429a114c3c1094102fe0b98228817302e405f43938e7a102a1c6d4630a1a48c21b4c3c70ea50cde0b9944685bf146c2fa82de860311842ca42d980ea1652114c169005907760b481dc830b0e042f0410d86ba128a06fd57f09b902fe05f802c801f003c0c280df021a0c145b141858602037c0868229066e0bcc1fc8de7030a17fc1b482d8866f037c08681fb04530bfc1828b3c821b0c0406f810d05fe1e5c5c4410d860208a48cb830101be0e34086833706d318041b4438d87ae0bccb02433785fe2c3a180c0df060e2ef41808b250c02037c19b8ae506d31434127861d0dee21e48d29482866f037c1829197066d0cee43d888506ce0f3a180c0df03f60c0219bc30716b10c0617f830716fd0bd61e581d085e321d432f42eb8c9e4f0a16ec6d72b4d037e06f800f8686003a06fc2dd080a037a16ec359004e037a149c3df2ba5076e3af81be828f1bac001410f81da4872083c0b90bba051c083810e81bf037c0ed829306760fe41eb830b2c0a379c59993f715e50a4e11481fb1bee143414942ab903a102a149c5ff05b2187443c887b235646943e791b1052652bc6709091197a4f044ce80af01621b6c36c96ef019e527ca4187110d3a033408182a5876e102a149c017157508a61fc83d7061658146f385ff045247fc0694229868a2aaa0edcbbd01be14340fd8b250c02005c30e8b5910f61f3c8cb8ae519c202bc05886010c3a21ec5ac82bf03b62e5c1b395d683b7180430e887b23624f0439087cf2122044412786d907a622145ac81c314120f6c85c945f06262ea41f684a30e32208c0318103076e09e20c7c7cf2345013630981db0bf201349ea82ab0ca9037e15280df0526063cb0b8b88831f037c14982dd01be0a1c1499197021a1c5c1e9860707ea1434b0b86d511121c64b77861d137a2ddc36d86d90dd2032c39e887904521e5420c40df801e037c5c486eb07e6022c5d183cd07f6071c3099629013646e4a958bb10026076c064831515e60704a708a110ff62d8c5e1826f07ae172c032818f088648d4020913281bf003c1fd809b03b6037c178960507ae0baa178c30f05d753841b442a585ea2ef214fc29f054a0ef2149c3371665043656488a91555037e57980291591031e063838c801f003c12f80df021a29d40fd8a57051b20fc413830704690436260951514ae20a419681f11489003e12f80df001e043414682a7078e0a4c1758393104d0bae1f482350d1e0c045a481ed16010a4e5a889d51601043612f80df001e04344be83e9232e0f1c183840d104e20a4196883f1555043612f80df05260bac12f800f0c1a071c2f88511086603846da94ed1dd204342f6876f01ea1b8421e84dc85d7037c12f82eb05270f1c8cb829307d20cb441491dc85270a4c55542eb84be003c0708500856b088c348429393aa2b72146c1fb001f003c06f825f051a0ad459e8b0f0526233a15ac2b52a2a209cb6f8392851b003c12f828d167a53840f88ac8851b003c06f825f051a07c41f282c3adbe2aea007c25f01be003c183919715920cb44148234801f037c12f828d001e097c06f851105861b5c9dc839a858754541788828801f037c12f828d04be037c28882fb07ca182c2f881f12a2a20a441691b10f7a573c88e87210dae346405680c3070e2baca8c8aef05860bac56940018002003a10ac0010429108e0008792884300043ce400b8002002a20cc00110ad102e000886e8777000443643b780021e621d3c0010f1d0e7613e815c8737130455542b587ce0f9458740df81be097c16a8a8e81bf0ad406f43998a7649821c9c83f16010e3e0468c26871b3464a2e925284371ca49434185860a2aea06fc0df15ca097c0c281eb1649061612f80df15ca0e3430681c70be2144421980e11b6a140410d845b29c22d640c280ad018602f460a802d0dae043426e854f087a1dbc07a41858a021b942889253030a12741798bde871b2b94a708b5916fe1bac17f860d0be2144419687b9030a) (ReplayFast.packedGroup 6 0xe7c1c48037053a3d5c0cc8e28811f019c1fd83d705a6105a034c07900de09aa004c0670f2e002200fc18d1c5239340d18e54801300248cb8067061e1b1c00f809d04d62f5c03c808f08b200fc4529244803f019c187800907ae03cca328067023202541eb830f00d20c3c36383a704ce088c1eb860f08b2513c4e784271d62007c291827f08ba06b208cc3d7061e01a4363826b00f251941d340f397ae0022038c5eb046501b63ed91ab0f9e46c443c814e80d3105ca3283fb023101960b791068013019c3cb8067061e01048cb83d700d20194037806d257a025cae592ab1e2e4b7c3078009067e479415986df28ba0534130801f01e613ac24c803080db0c3c1eb960523250196034806d012e02440fe80650eae5092032c06d00d2025c04881fd02d2008c033830f07ae01c4a3281b9074e019413393bb0082183c25784d12cea143482190231fd23ff46f88f1282df01cc8ba86fb22f901ce37b870122ed01c6034806d012e02440fe85230392019c18780411d9e41ec26792dc80db01a4033830f07ae01b43ae87570d86098403880c302dd01c615b82b308ba0ec4205406d80d2019c18783d700da030c04f807500e601c420b859504ce0f843a48745044601641da86e50c1e13f4131c505111101b6187806d1d9e41ec36f86e10996183c213801f095901b618783d700e2027c1108c5480d3019c1878041232e01a403692bd2b9615143078009011e1d743ab8077077e47a2047d2bd0a8a572c187946123d101b618783d700da1d743ab86c50d86098c02c845d04fe0ed4b2c82b909ee02f403b808f0b29098e290871f0752105a036c30f07ae09ac03c841728ca0fec08c83a680d3019c18783d700d2098c3ab806d018602f405f8595284a11840fe406d8d861b143ab875d056a0ed4a12805905de148438f831f03fa01b45f44263861e0ab420180bd017e06f2041c1c924ad01a6033830f0082465c1eb841d0eae5924282860f0806030c26884cd095e519463081fd00da118413180830bfe02040a880690c391076033830f04d60f5c20b964907c25a14282860f173a140a201c30f1c950efe10f954323c90e9e91592d70b290e7e58a89e316510e2653d89e315250db653985a914e10c06257814a80ef4b7c03b8300869b572c2a2814a867f0ae434482b285b30b4c20f806685a70c3c03342b5a67e1bc422e84aa8307092c0c1855e846717a416983bc81e71da434680f284070934525416f813e01c416c40f3a27a1da2036d22b0ec61d5c35795e90b2901ae24684811cf9019e035806700da3afc28691e7209502661e9833e80db05848cb806d0b36170c286861f10f61f3c20e8ac316fa42d4537406d8c2a019c0b08ebf0a1a01b467e8cff20ae412c28782332d8901b675f82031d7e058403696c520ad01b6033822d0c2a427c0b782b500da109c07996b901320ed407586e507c2222219fc8d30b0a2362191c1f3244242d2178c4af01c508ce3c5823308060db4089817504b606f2119c21f045a0f6c119874901e6117413f959d057602f406180bf288e1d2a119c7670ed61ccc361845d0ee608cc19f95ae81e71e2c00f873301e501b6230806d01e10ad6988852102de1654248878b0ece1dac39986ad08ba01641da84e908b202641a642638a36163c03f933480d718543c580670e6a555403542038a1e412a0fbc50d0ca106de2868dc481f30bec27640e796462c4cb308aa481b30c1c17840b78b7246bc2dc8749084901a643d87cf10f246aca4f8b2914a642d4553406780d2146c29391970ac216e475f806b08ca116498989cf0e9a02dc82b903f00ce210c43285b103224c7c06c93071ecd019e22892bb251e019c7fa869f1e423d3483440d9908621942d881a3203d02de28d85b926261d344e7845908ca00fc29385610b8205e40bf905703f640fc9228ff52576210c43285b1203e068c0d28f672cb63982035c04119fa2f22034c06b0b8601a2050c0a1016e11ac6b540b7a06a121472840a1a042409c23c8e4e80db030c22f845d01b20282034c06d00d6183c8cb842700d23ac42c8845d0a4603e406181b72b4d02662ee845d01860284ad394db016d01a603684271d7e01ac307919708b2010404c806901f25094257874508ba039c2688df881cf419476d80e71e4213acae584e127760c2415b40e781d2039c072904b20163984274826320d21bcc82e40f9829a06e2034c06b1d7e01b404c845900821184213860f2b0e03c422a84af0e9a1d1496b820309a2135c0fb80ad08ba1ce406484f7076a016436282b50d1a09a4042826705e603e43db91a5064614247df917321ae55b48a8917b00d250ea191c5ff24161e0a101c42708c203c422a874508ba116410184e109d607da101d1c326ea03ce362876c81e303740fe4099884e030c04c874508ba036482b81b71db63c8481784e101ce0394274900b1cc241a4131804720ba3c8c7b340a1814248ca06cc45d018613ac27b84e1016f0ed4222805881430e7c1d5822105750266061860f0922164c2568521088a117402c84e309d20ed2036d19700d605bc75f8169013205347b380bf017a3b6c01c817303fa0364050838902ea183c2588eb1064640fc67f8cfd050e15840788cef08063fd41de820300da1a9c1df84571082211c3da83a70fee02dc9d28115022e2e542ff82c481e3))))) (q (q (q (ReplayFast.packedGroup 6 0x527c39c81512726005c59b417b87ee10aa096c5ff07aa04b454f8323161a17d40bd8a070c36187458783890a0a07ba0bdc5ff06462c3443c887b23560bf4119817b08a22c1a096c5ff07aa0714286801715ea0ad40f09417018a11445868111025a2c1c19f83f7062e1c84acd83492b3a00bc151829f05b202cc25088ef2679060e30096e70c360ddc59b932910f504fe09f8119149618041b08a6e827f046424b81a3027e060c1f38996830718041d283db0305068e5848a9f07d20f142ff802703461bf4150413f8b4a16bc2d584f7032a2b24562813f158d13de5bf8b7b027e2df20c1c6011586060c17e9290874b1e841d244db85fa21ea24bc615232e05bcb2043a597c22ce20c1c6010c362214418887b23625b9c5b8818307ce0f1c88e95cf092e3fea1cec15f09450dde54f96e7158109f600b8a5a83b707142794183919e2cda09bc87910f646948d88ddd23f62cda08cc1190052058409b8b67257a2db42fe850d0c3a21e48d28ddd09b504de09b8f991586060c15a85fd0a1a076a0c1d4e11671046601481190a1a29ac27b83fb0bfe1c6c30e8b3510f621fc1eb9197056a1f3c4268abf0b4a0e94228824f10ce42446708b6b16ca1b5c3908111015a543ca0f8b690862023424a86f3061e0ed439c8182823313dc01483d5023217fc28682a91476538430e8a5b10f221ec15a91a505fa09f208cc2a907aa148415a85a51b5621ec42d8377061e04621bbc45115820ddc39a839d158d14860e386150a4216942d5825f0a5a13cca708b3a8a5b012455745218c2a14846d5887b0f9e52bc17e852d166e114412f452d90f61f3ca5785ff064613cc59d4521858e2aba27bc02902c22d9c53785ff0a1a148400785a50c3e21ec27b8ac32976553459c44f78a1a148400785a50c3e21ec8d8885b08a22dc41ee925916fa0e7427b45218bfe1434004871b167113de1ff85ff16725864a5d96d105b62b0c39086d707ba17e492c843728be2df408885170a6a10c427284f701d9000e37591f30005147600b8ab08a3309ac01a90be8a035b449e08ab089ff2d645dc86c923f500ae5a6802b174d0b8e286824f0c3a1b5c43d82e32b4d0b766708cbd015a0b721bed4e114c908de286871b14c1076e1be861c826f0feca4384a7026e08dc04b81da89ef5994a5e44f59bba2a021ddc3bb0832146440f8f2c89e72f24277c0410477143c0f7c1ef047509f66ee8a6c815709f405541a38bfe225ca67852b034658b2276c3e913d1139e6ee8ab289c70f8c1e284ba89c305bc18886152c7d136eb148b6489af172c39a947728721db43b3831b2ca50db6003836c89ab1cd4a6844d18dca001a267cb75027e2dca0ffc5fd07c60f1c1c181fe899317d411944c18b5e2f1225eca890e822a6a193d57d230d0a5e0b3961e851309c436e8297064e0a241b24297a8f20cac9818296896f12dc035c4bd00d6117225ec47b090e122474044b99d32457c23a8e8a896f39fc74b44b583164c1a259c01102890566301815882570c74095944a858342f446a881105810576221815c86cb0be4a3f41258786049213bc3e9237905d60ba9614842b1b14111826c840f0f4c18a81150e4a0cd439387f906ca09dc10a4205840a081c40d418d87a60f4451c4125a8e604940c644b194da1d0453a44ad8c1a5042255c729118912761e98924884f53e4375842689331bf482c445f9ffe40042408ff888bb45348b884831d31115eb4b883917b5115651f8a8d024629e2081c2ff060e29ba000c103000111462d283ef0e82357a222c5ff0f9a1f3c3eb91a510f62334a41966f0c3910fe1ea942a82b305643a091de887b1ca45ad437787b6071c1ff831728be57ac1a4959d2b360b640598376884f1f8446c870a83ff16940ff439d862e087c1a39469280d08f606d823c86970ec41d1834a86ef0e742a3436ba5c6587c0a540838106052a107c3ff041d08b61ed82fc84430c3c6f34209844e02ca0c1c2b9056e0ec413e822102ba0dda0bdcb7724522c3a09ec3f5177501663a683fd038a0f741048317045a429c0c1935700b205ec07b836b027a00b41a4828105b1065e1f38362832b0f1430083e7032e186c0ff81950539109628694b8883b52e428287cf0009102e5a7953b1565101e1f488a68807090c134419d87fa4ad20cbc3c50806065ca6c87cd033a25ca201d191078a065c0d194d8877f09c417b8146876f12bc01643b58bfe1f2c3bf43a783821f54a5742c78a1a0b1c5f0439f88b20d7a1c4ca4b0b5e2c2a1b6c36d0b5e16ac5c1435f8c1e52ca0cac1950b6507be2db81ee868304c41af433f8bfa18620b7c30702dd01ce3818072863f07145ff42d9868210f2169c76f0a390b2e2d08a00856b002400742ad893a0b2a11ec27b0479098e1fe94ea84130ff4104424b87a6101a119c3d31365072e1f38bd083630f6c0d841ad8b565b9a0c7c385078207fa002c8d30fb6520c06786e5000906361e18a9482df0bfc1828b3882d346e41d580aa829f0f1c0ff4119a362510c0c740f38ee2424a050c84d0929027e36886a90de1025606680cb076d023e1258df480cf1bec82340378c1e072a004c2d900ce1e5c8cb80670012170c2df808f05a60f5c20b83e107560ea4a3285b90ec61d7c2cd9407006e464c19e809f00ea183c17784fd0dca098a01bc14904da09ac9dd922b0142) (ReplayFast.packedGroup 6 0xb6418b935701ee35c41bb823905021ce43c3931528d5016e02c81d507ea0ca202cc60102be005c52f4039800a009c01594b5064a05ec71f83f50c0200e4286861d10f221ec8d291b129062f843728a65000e16a453140398c0217e401c861a800b0014007813d00550016013802b296a0c940bd8e3f00b218042fc805b000a2d3c1fa85ab03e600e6307839110f252cc064845908c200e202dc1550a1a128a01cd5df00820eda015c2d9005600e452882a7149100e616c802700563e5c08893dd07ba0714192817b007217fc1c5887b10b646c45f0828716022bec0ff94a915f21c841fe831704c64d5c104834880730b64192817b00b200e457d813715f20f1c1c18a7c80732f8446588cd104a20c42038b230bfe07ca015c2d900560124524402b804e52d416c832502f600ac0078a0710f221ec8d28861236200e46ee825e807317f41fc83dd038a0c5c92c935700720a1a015d4b50bf20b64192817b00b2012457c850d005500e607b8d7106ee10dc11c8281005a1ce4af6946a8057246c372860f000e010417884af2bbe0bbc016402780720b64015802700c6063402d85ff0132036453040998dba14dc38d853105b62a3c2828a8b06a60782013c02b00720b641c9802700b728fc29b8a38804f18040c1811109aa00145308a650542009c04c827c805700e401585ff00b60fd409e819505862b920cac13d032a060c27f8b5902221cd4298950f1769016e16c8039005617fc0d08b0115f62a742d283c70542009c38182da8057016c3008039064a05ec1fa802b000a2ad41e38363014707b4559402b8c020c940bd819503060c8c08884d500562d5c1fe83172cd62f82050c0a1212100e616c81ad0072018c2ff83d5002e299c51c8e5b0402297a031c5ff146e292452b818d0dba1c6c29882db0a0a294c2ce835314a900e6192817b05b206b41ea83930c020e7451c88e907ea0f4c0c1844502220b840e884d514c600e4532850700da16a408b8719049e2224433949f01461b6c36586e90e46018c152439d85b200141c942e187f20b821c9ca3729c229220d6c1ad07260fd45dd800e835b0e4c1ce832502f647ac0d687352aaa135408881831566149455b418387a6060a0d6c3a5157206b455943a58c020c8c5a781550b32128cad487db0dea5bda1cec393000b18045f080050e350b86170841687270f5416c839300b60e745808a9d09b6281a1cec5ff03410e4e16c805b0bfe0684580845115f106865f0871b0a62232c282882503e6281c5978aab06a62caa02dc2d90bfe012454e832315fe1cd42fa95550a3616e424e8afd10f60682015c601005607cc1c9819515b62ae4181805a87272e9c0aa95a92dce1b9400396c4805721e443d888523561f3c41885990056233c205402b80562b5a1c5c1f3140e2cba1c4c3e707da2a02170cbd705c2001a178c60f05e10dde18b838b03390db62e39538867f5a5c22b88390b0618a2193c47322c9078630a803d0b3a16941f481e085db377452f42df85da563a0cfcf67033e398216cc32503f605ea151ce5b150507560ea8a54850f2f8457f425f97c22be20f7c6c704d90786b6f8a6483ab396c54241cf88a22c6a002c505236200120c1c44523a105ee014806080db0f4c036413f95fe16a457e4137949216ac57f412d8f1633f2072c041006d0186030850d027e039408c8b050c02070c0969197157e187443d81371042145428b8b6b0b9617d424e41378232018458286010a1a039409b8b67232e2afc30e887b0f9e3384057824f0db20f4c09f8879235653e45b283f7050e070c1fa888b064d04fe15a80e4826f018408c81b7160903960308b3502320d5c58240a1839e1f32030c12d0232078409b806107aa0ad409f817b04020f4c72d83f50bfe2dd428684451afe1cd4a98861d049e222438c8ce108622dcc43f86f301ca168c050417b87a60fd40e185ff0b3a145cb7a8391112e357c16d8f2d10f61a7439d86cd014a306c36d82aa827f0ad472d83d5027e05ec0ea8ac7062e51da0bdd2ff03062dd209fce5b07ea167414e8d5f02a21ce49c98f99158104de03085ff07aa0ad4286861d10f221ec8d28ddd160e060c17e8a9e80c30a8c09f81ef0c020d5c59d850d0276187403082df026e003a09fc1ef027e180404c9483217a1a741fa83d312fe143422286e70c3a1c6436a8ce1212205ec36d8039022e097c04a8392827f04fc2ce800f0c021074a5741ef8c023e640f742a380922bd214fc50d0739097ea708b3683df005c55741e1823204b40f0816107b62c240f78b7d0e6a50e416f96ba83df0f6c15a80092dea5aec43d82fd2b162b0a0f0c1e104be07ba13ec6fd2905097e0b7802683df0d5c59c41e182322c241538af483ab396c56041a397c2141ca184183a39a177c09981c507aa0fdc18b8d25053e3ca209fc60129750006031800123a104b60968a6b02322c1409f813d16d904fe0968119160a18040048017166904b609f8119025a292c300827d0a1a0024b77861d02f612c2096c12d0346060c2d585af0b4a068c1ea8615056a097c0f084cf03aa0bf429641e18b5e05542cc95a90fb61b941b687350bea08ccaaa8ac48307180430d817b03c2060a0bdc17b10f1068e3008615034616942d5825f056a38fc00b8b3a83475b9c0d181e1827a0ad20d1c6010c3621e48d583f51abe)) (q (ReplayFast.packedGroup 6 0x1845b7405983220162031c0bd015500960e382168017002c012800f009313bc01b40258126018c012800b009206a43008d1500022d141e5860110f205540bd40998a0a187443d87cf23620332049c063004a002c001804903522bf2031c0010092002c00180250b9611940208037001e168c318887b00c617fc28383d3022e1b52031d1b10f9e17d457b8063093a0dcc049908c80c70d9c57b4025804a002c02484050006018c04c800f2962039204cc049004a002c97f800115620f34202800300c6068c55b850f0212026416841a38092009400592ff00022ac41e684050006018c30085a302f70b6c08bc6db0055033616e849c81331b5c0bd4093a5c20b72036c5fd0125002e024800300162bfc3008001168e009428688a90c3a0f3436a8b3b10f221ec36c806d1bee2ae2036cb4723620f343bc87cf133233848e880b1015e045419791ab03860fd406780991035002e0d5800b00da009445481a2801706ac024800b00db18041c6400b8c020004558806d07a626140e1850d0c3a1b5443d86d90f9e46c40058ce123a2140405880af022e14a479680cf098e033421041ad8a1a52da0d5c049000600940d5800115ee17fca3188c1234a36fc6fb8af48357000c024800115ee2a7428696610f9e21ec36941a39bee01820b1c1632439060e0148b0a804b17fc68a804902c200045a18183038a21e443d91b1004a13cca318b56804b01240b0800315f6585c59c80252d5d06862d1887f109a21e4430963d277a123a012c3f50049065639c86e505e609520c6cddd0e4247e20b3c0612cc22df2095c1670255061ea318ada8287234c3ed887b0286186a0c1c1870306000c000818d15f62d0c30083cb0a1a187443c887b23561f3c8e8966102222d5c0018afb293e172ca7d418da9c2061e0018183154a180400b8ab483070dec0008183030e2ac4183850d078220520c3c3c307ce180425d4183800617fc00b8a9c82f723040aa82da82cb2c542d18b1682bf1b5c084415b97c22d620aad1ab234a050e32c949e827f05340e493a882772b3ca578b44825b569c91a40ff8bea15642ad851f088609ca07bc16d02c9016ea0f92e10495004e2fe85a30d2e016c30b40038006184c0fd84e107f6129ca958013012e061a071c13908862eaa049c5a30345001e1e080f6800701340718003000e4af40fd85ff06f62d5c5be94af29720fcc3e685050a1246941578bb2800f000c071800703f60464049800f07f6184c3c881512c5203e45a783151bba4b3c1b388d281f317fc212409382320f2c5be8b570bfe0fcc13894af074e1f341898315234a2e9c3c1816d07fe5022003c00301c60f1400785fd000e04641f484ed01fe2cec5a780f905f605b41ff8827101e5aac7fd81f5234a0444284859b01ae329c0dd8b5d0e720a5c04940078006038c00084ed168e03fcab08b4e8007038c55c8003257a2b8c1f488a7104e469429586e5000e2ba4284821c8007038c2ff8ab9025a2b8c1fd81fb158e09c417b8002825b038c57785ff1572000456883e901fe229c56d8827234a55846df8ac681c7038c0fd8a110231038e09681fb01c64af40148ac281c707ec08c80e313c504de69f96f4825b07ec08c83e907821014b478d4d081904366ee8ad681ff37748cc822881ef0dfc13b40e38b3a003a06cc87910f646948d88be105d903568d28dbe80030c94000817a812b396c5d34063953a4bfc57d40018c2a001400095c10b961cd403191c704c210a2031c0052b82089c09d87350696050c1ea83f928ee0c6c18c80f501c65732000c0011f320012005c3d30f9e46c4afb91d0800303dc03186010002186c43c91ab000a002c1fa8d5f293e1ce40a890a71566057c00785c3047d002e03180010016003c300861b10f646c4286824f27820f4c339802a8017018c06c80f70002001415f856101aa03fc1ea86010c3621ec8d887cf10f246ac0028191278232f41e98ce1217219cc05880af062602545a783f51abe225c067949f0e46033400540958c02186c43d887903860fb414e83911836206c0ad8095059d0006031860101ee000455c859d0b522aec55b845906be21e468a4001864a00140c8860107a6143430e887910f646ac3e791b121224f042978999293e000406740ff8c2a1e2c5a6901f0a1a0434b7740f786ae018e0fd800500c6012409f8aff0b3a2c0428680d515f2134448d40d58e9a0e6a031c1fb00c602961638a9c80c70294a7083d307aa07ec57f894d0a1a187c43d87cf23620bf4670909100c61dec57c80af0a5219cc39186d907de225c37482ab2991029605285ff297502961e981fb01fe2bea04cc09504f1018e9e096d11539016e3909686800b0014192817b0c2a075c02d812d01a9016e192817b000a075c15a85fd00b20b648cb805b0712018c14f8a8080c717f41aa405b94a2293c2718a3680b30014192817b03ae18543c5956f0c2a0c940bd800503ae1e2c16c805b00b215840ab81891f1d016e002832502f6075c16c80590bfa16940e783e9078e10b202cc2b5000900e652b85a314a500ae0e1861b10f246ac43d83f5112e357c067949f18361b2c34e873b0ad2106479680a5103d009e77f81aa800b00ac3008005004e0d8411b4027804e00ac0028039001e52d416c806300b2016ca7983f50546168c14e4063864a05ec1fc83dd038a) (q (ReplayFast.packedGroup 6 0x2f205cc057017200a40a485ff0c3621ec8d888792356000c4f18a4315c600841e682db0ef22aa436b8721136e023c05ec0171571023e0e383fd04f60f5c64683bd018602f418e80db011e00b205cc003001602e41f480c1ab46225a05cc00b00ae000c4f1879715c502c618583d70662308a036c2b50026186c43d87cf28265984a5d8a6480530fa41e085ff0052000a02cc0030f2e002a02bc03902c202c402b805900da17fc00b919715ed02c6036805700b204f415a800f017217fc286861d016221e205cc357168501b60368057070a101430a95f4815f17fc30d8879234a46ac0e183f5019e527ca4190bd040a032c0a9869d0d960eea036c0af00d902c630785f9073e0d7c041c04108c212bc087406d80ae09342ff81c500da169415a800f09e605a2036c3cd0bfe0714001861b05b621ec36b91b10106543403684f302b501b62ff805700060f3416d86d70c36020ca86887910c213e409e80b1038a042402080e10c2636d4aef926105a6054428a856f0892140c07a84412b4e03041068ba500da2d32058c01715f5020e2ff861b10f6216c1e682db0dae015c12680590322000c00b8b57056a0f7c13d80c5282e0aec27c816700a600bc1fe8082815f37dc00140578006465c02b9197015e17fc083850d002e187452f887b01b20fbc8d8800f1ab2518c39c826514c902be0b08003232e015c28681070bfe465c11b8003015e02c405c8101001d02e62ff83cd002e53c430e81bb01d902c61ec828e815f041c2ff91970c3a21ec8d8801728c6299202bc1fb017100e60fd8002805324247fd8195112d004e15a800a800700e401481c70bfe000c009805709e602bc15a8ac9084a2cf2057c0390c2617fc0018013015e015c1fd80290232071c0c085a5019a143430f887f0f7a14b41e694f10dae04240208ac524c2147c05882f32cb203ac0be80f081630e1c1c780ad0192569c0fa806302b9015e01480390232015c15a8d1510f61f3ca09852c815f004c0018029007204640e380af09e602c40c085a5025a2b0a058cb7f12962b22057c01301c9015e0148039023206040d54013800600e43098119038e1854154801309e6003c27c85a50f16015c0b783111aea444c29f853d1ee6448c19a90ec80af00e415481c709e6003c0148119041e053c5b840138072000c15486150026003c15a816f062202bc02b878b1ae902be2ff8029015e07cc2608b82815f00a401c811910fe21f444287bd010e20c422d8b7d16f6047c0d7838f070203246d08b70802700e400182a9032217fc01481190b4a07541f4818e800717fc01c8613005204640e3810300060ad4079801311e228ec28681c10796187443d87cf23620bd4b6d80ad016202bc08a9503008229c4127877924c2168c36d86d90e421c9428a82dd1e5a10c41cc881f055606842268422802700e400980290bfe040c00182b501e60f5c08c83250b9603dcb0240038006296c2128a3a81e7040c01485ff00720464286861d10f246946ee80f32c522dd45088ac081e700a401c81191476045c5394013805200e408c8013026229ba009c10301ca00e40e384f3001e0464098861501ca00e4014878b02320f342ff8ac30a1a187412785cb10f61b5c3e7801301e5039601485ff00720464286861d10f61f3c07281318bfe073a081c039055200a401c81310a1a29bc0818368825f1374084844300820092096c385132103de2fa83d707f6071c30984a705a61e4409c80c3088603dc27295f9250502de5288181162502ce0598aa5045a2c6a059cb13026e2c8a030c601028500e605b8039056a17fc014801715e900e60e8850d016e17f4096803900c2292c0c085a509f22a7c30f8b0710f622148d8883108b62c241ec83f7079a005c3bd8af50dae0314a0b812f061e53fc15b84a1076209fc11180b280731584286842f03ee236436b88250c3e16940848038825b17f40e8850d016e04b4014861d00c2255454f887b049e07043e791b10db61b64b6d82f52782172c08880af0e421c942ad937d2a2e10c428a818303522082059c24701660dd20e8c0b703a20ad4005802900c2080c58641d1816e00a403081371619073e1f487a4816f22a40e782b5001e02dc28686010c3a21ec3e781d103b614b205bc00b0a1a180430e887b0f9e0744296860100c20fd43d281d507b217e4286861d10f2222437287190192183c1cf82ef008212bc05b41d580c229bc1268b7c83a3002c0309413084a296a0e7c50d1152018430083cd0daa18740ddc6db10f2055401541ab80c204dc56341a98342112c15541a3863e003a0b5caa307c612ea0a7c5fd07820e142d28a07282e03140a7887b110a04441ca8809236220c419c877b081e084436b82f3056d05a600b8b568263006c005412da47e002a083d197001503ce5378ac316f65b6c17a85c908760444056812c81db002c52440dd80162984a5d8a3e8173002c0008a5d06ae293204dc3eb040d006e04d81270682037400d80b881370a4c04d83a907be0764083841081bb184c0988127068203740b440b781da077a01fc1c70bea03cc01f851b0b7202dc0b589a8815302a4ab4417b87425b3208bc59d022d059e21e8ba6822f145c25540e582ce2b0a066c4f9158102fe2d285fd0c3622144188181027a116c55240ab817e5852012c613004901ae2cd806a8127) (ReplayFast.packedGroup 6 0xc00283d928560fdc6929629000e04cc18b8f29088e09441ba40078002585c58c4005ac52000c7cc800116322e6417d8dd92a09000e026800b0006004c014923f2cae00ac0038005160d00aea8a9625104d00a60008135080a0f34aac8b1105f648fc9b08b03062202b413886dd2b26049419a8c770511004e00580030686000420283cd064a55645988b110e520bec42f919716060c4414486dd1ada19746b1400b8016000c91f8405062205bc1e685cb0025001609a91c90b960012009c3e71ffe10340aa882680170d0c000800307ce002c5c387290599002e0018605079a2f3a002c12b028206e2001c3430002000c5938b1125fe2cc4b13946280070004403800317024bfc5c39463118246946ee90bd16f21ce41fb8297000a043a001c001093e034430291970006518c06a88c0801300041ac400582e2091c04894a4800700041df8b608003000c0fd802b06f600240058001000a000c0eb8029002600e458d402b8012002c00080050006075c02b8029002617f455283c702d5002630a800b0002001400181d70f16015c01480130bfa00241ed8e5b00c246c40db8ad707a632f426b86db012a167401540298006002c000827b03ae0f6c30a878b19fa33fc0ce40179c0a023a005c03d00b617fc0058059002e00a402b80030a1a538430e824f14ba21ec43f86d70f9e1ef44268ce1015a507c218843b027616bc04684950e021bcc186838f076a246c06487392bde2d0201ec05b0016016415a803d00b9016e2ff80590052015c00187970a39002e02c80170052000c005800907ae0c2cb02805b00ba4fdc2cd809902c9016e014805900160f5c001830b2c0a015c1a28aa080b300a400180590bfe01b41e980f900b60ad401e861b05b621ec8d893c10ce600ac0fd837b016d016603683d3002617f400580170052000c286837b29e2187436b86db10f221ec8d287cf236237748488ce12782016408880ad0e4204aca8b941f1726110c2d1802b047a2c4a036c02900ae0584566405b86f62d0a00bc029000617fc058805b014a01b400b850d015e2d1a02dc0b10bfe00a402d805d001652ec5a3832314b9016e05885ff005201b4191805b02c229e202dc0b10bfe186c43d87cf07a60b6c8d893c1005219cc43c91a50006004c6ee802b00b2558402d40b18bfe00a402b800315a2147415a859d145a1e5c56640a5805216ac2ce8013056a109452e406d86f62e5202dc05706f6039a02cc37b171500a6014805900da016c00782b50bfe02942fa823301a5029650885ff06fa06b4a09405b8b4616942ff859b007a016c05294e114c500f62d185a50bfe166c001803d014a0dec28680af151500f62b085ff000618541bd850d007a02be317861c80db17fc02c802900da0ad40078057015e16ac058823b0b5e005c55b40b180ae02f2057c057002e28e2036c5a50bfe015c00b8131147202bc51f4059801602bc014806d06f60f2c00985a30bfa166c00180590bea0264286861d10f221ec8d28155236212746ee8b210ef2178c1718543174a05b439080fe80b3004c2fe800b00ae000c02c850d06a2187443c887b02aa02ca04cc5f5002617f404c40a58bea026621d809906a501b601480130b46002c001806d0f2e015c052813115c102961e680130bfa14340af94f080db004c2ce800b00ae000c0988ae306160f5cb0283451551016e2d2859d084a299202cc0130b3a2e9c01cc3ef0e8214346ac402980da00a402c85ff0072186c43c887b234a1f3ca09805b00ba0294264800e814b52bc176405b8bfe186c43d87cf282621e48d2805706ce247c06e84f5056900e62ff806d0052016402b83cd0c3621ec8d887790e4200e4007851b0bea16e473696ed00aa05140e484f2807301b401485ff0c3621e48d2805900ae377451e813d00722a8a02cc0bf002617f4001800b04f6015c02c83f906160f5c30d8879234a49346ee96051545016600985fd00ae186c43c91a502620432014c06d005201641e585ff0c3621ec3e782f5015a017416d86d700b5017600180b105690166014806d000617fc30d8879015e01748888059014a0b5c007405d80520c340014059805201641e6806d015e17fc30d887b236202e409e80a50bea1de4390887910c246942ff800307fa015c12191a1044a1ce40a8810b12a615c4372851505d226a414185c700ba1462052c057014902e602b82c7147102be3cb800280b30164014c5ff018200a430d833b0bfe186c43d87cf282646c402b83cd0006037416d93c1056a1c9c01581fb016d00a601480c100ae17fc1e6806d0a4e28fc16d861b10f646c43bc87270e4a02e400780af29862a92060c06d017e002c06583e90182000a065c06d0b9617fc02b83cd0c2a186c43d91b10ef21e2c3908697299a2b8205fc013184621ec2e58367202502e602b800303f602fa036c003017217fc30d887910f622148d287cf1062032c1e5806d28260bd4b308ddd015a2a1400582db06ce1b5c2ae8c8d174d032e02b85ff0c3621ec8d88879234a02e40c38ddd019502e602b80030bfe186c43d88850f9e20c405c83cb28260bd4b6d9661015a033416d8367295e1b5c2ae8a65191a1152066c5ff0c3602e402c833b0016015c2ff861b10f602e403683cb2362000c1a882db278219cc01580b3aac202ca05cc5ff00ae02e4065c2b513c6)))) (q (q (ReplayFast.packedGroup 6 0xcc06581f116421444305804109362d5441f837080af091401640338066008402b8829065a028a02bc3c5225900ce09180df01e20c1c11a8827080a028c019804107d204443048511107e126c02b40df860e08d441391a5080a028c0198ddd001e048c41f80a30c12010452985110936037c57e412383e2028e20280088103020405780bf024603aa040c125029e01f202bd6df15f900860b08ae10102008455380a302c22b840408021154e0594575815f148250bc0788ddd11a646c4a31805682bf0584570808100422a9c0b28aeb0596015e2568ae88043059457580211cb603c2010c1e302ca2bac302816115c202043c483f502be290401081570fc223643c187391482058457083f702ca10fc20d841f1f1e0e8414d930706ea095c02b40a381462b3a0b0c16102cb114c040416195d6180c1e38081058a0a345628433154d057e1a1808082230a345958a5302be20a48d8811115fa1b7488e411194a6057c41488090f9e209c8d28307022257cc5854111861209ec1fe8a5300820444a8d8b1482230f1c1c29413154e0714a0b83df018a04441de82b3062648ea0afc30700825454203840f16162bf41c2830903622c52078c15f174a0b54078415f81e20c1c11a8827105220fc1968b1d03e22b620aed3f700f9022e04580b7078a01f2045c3c10796022a0adc0cd055201f20a1c073001d05061fb8069082d04f60be81fc827704ec0a0813d02863a320acd1150dea445a0a4c5f1094904761ec921880e701cc154800880e7530c013c0270012002c0a481c703f601c4279806301d601b409294e105fe0254187815280e32844057818501ed018e081807301c9009e005802700c60bfc04940278016009c0498063801601f40048063007f538406040278016052401f800b001203cc1f5807d029202fc1e983fb017a047485a87cd0fa21f5c8d28087119a2f8406086eb07ae0a543c0826f0e7201c40138a910231009e04685ad004d0556279806c82a713cc402406387ae36d4070827b061605e40bf8063067a00b20a7c11d017905262e18621257a00220a2cddd0dd647f20a1c14108e23a7a0a0c13b027a121c2378e8e827b122c2448326827712e48af848d08ee458209bc137086a159c50e4139834a3e2209bc435026e11fc2338e8e826f3a042399142826b146c291814a8267030408680dd09f2027a06fc6dd07a20f8c181838328ad023e30295051b2e1f6c04287cf18a206fa021c137011e037c04785bd008604cc55c82cb157504ce2e2808e81bf173c51c404382662ad40478043153a183409a88d311aa46c43d181370b9e16f42e28a3915762ae40ac8ab3223a0ffc36b80df237104de310808e826b010c54e808f03f62abcaf98453157504ce5588043153a023c051c7890b19010e0218a390686023a021c08f0146010c55a87892de5028e55d81570c0e0fd40218ab503d21f8446c961709ce47ac557404381462ac4303838507820f9c047862b0d1e072c55d882702a2469485e873900860b2455c40a38c0e0f1c162819701462aba089c11304ae05d2098d4e1015d04b60fd80cc81f7032407d4127a36632f2034c30d061e0b540858005082a1b74096810b0dba071415481070bf220cc9f88127020604c4005813300d2024c1458ced09e61972093c5f927e2000c0938069021e170c19b41338016040c09880690346183c180413187a21b74abb8020825b341403540df8a2217c406f8d188257192ca0241298182284404a407381f20614049405d80e6019437e8705230900f601e805c8003000425e41258002434208cc0010431045e000953c822b000452c410d800229a2085c001167d041e0008b108207000453b40ff80022f0a07cc00116f103de0008ade81e700045c840f180022eb2076c001166103ae0008a9881cf00045d740e580022e1a06ec00116c5036e0008bc081b3000457940d580022cb2069c0011559033e0008b1e819b000458c40cb80022eda060c001169502fe0008a7e817b00045d040b980022e8a05bc001173102ce0008a9a8163000454440af8002291a052c001152d027e0008b5281330004581409580022d82047c0011579022e0008ae681030004576407d80022b52036c00115e101ae0008aca80d300045c4406180022e0202ec001173d016e0008b8480b300045af4057833e407a01bc3d7061e58e491786390f2e0ea41d58037043e5a9cac0834700ae04a43ae943503f900de91783e1075e1e5c38b9639061e465c02c805b00021b9479a803705fe3fdc7f080012c2e2ab458f8b1906b60d9cb0740598002465cb1c87170c7248bc3cb83af061e016c02c826b292a1d8c04f81bf037a41ec105964909d213340408b852c2e2cb202dc00100b600de5888b791596024c72d8a11001e00dc5c3405b85fe1bac80240598d6a491403e9447036a172caa24057a3ca4b7c3ae8068809b000459995f3162100f60008aed14222efa01cc00117462c6472d8b9080670024001800f0057170c3104029896e01ac014845d08fe454a014c48b2295006e7fb8fe11efe400422f8033200d000e1a18002802700041e68b5316c2001e39480068007000c6fb8008800b000440340038686000c00280930017000404540058002000c002800b1f322e4400d8ddd04ba2d2a005c001011600045c884271631001ea938778800b) (q (ReplayFast.packedGroup 6 0x1aa033c03500ce05b40354067806a585c069405d81963fda01ac05d00d601a40708db5048646846aa817d02ee0a0401680050eae00d202ec07301b2180c6df88d3243e1bac17f8717008609c40c986dd111e03a4a2040258c26071c1dc965924c2009428f813d03e9013e09a92dc807b026401e80692c6a034a01dc32501320c1436e8d6321ce013c88d872906660cac0768fc90bea4b842728099079202b401d83f306c9013e04c86dd07921c843bb88c91002013c05694730075013e04c83050dba3b9c05a80b0807701a41928099060a02b401d805d1f921b7402782992942487c88d88a10e521c2407685052a32050202ec069020e02641e48325060a001436e911921ce0ccc88d875d23ea1d441218f4d20c646d4067874102822f5c0074045807601a40838099060a1b741e68325056201145f3826704da090c7a680cf236a05045eb809d001e13e408a404589a60c94158803b00d2041c04c8305221201143638140807701a408383f901320c1419280050dca00ec158812b05d6136426980450d8a1b1c3b182410282440c174825b025d011604c83051f920fe4056826d00ce0114199959304de50546f392f480771b9404c86dd01120c140568325007602cc970804f21ee528411894932236192c88a805d0e52143c07684f308c6037c87f40b38dba0c1487386e5079a0014842833322361ddcac9875d119209bc88a826d0f7a505437c808501f502c690e80d281370f3401b81150f2e041c17f86eb236a0504a818bd701da1df400740718f2e03e2019c033015e03ac50880be806700cc036c03f00f900ce038806d01ce02f4a0987cd235613e4af080ff00e603b2000c2d50166000405880331cb60452019c3fb0c2600cc3c8400185aa0fdc01980011f3a0452000c00107ae0442045d61700d1017e6fb810280030b54086805f0552045416a810d00660f4436e877b050a230408191a5217a1ce4a4e800080bf0b54098402380460054063403385aa02cc02f8189022a181404580af0bf2465c1ec921b021a02b41e886dd0065022e0e6817129c2043202fc2d501660fec0fd8613020646e402f82a9015e58d4b01810c80bf0aa40578103019202fc02f80ad2c6a04341eb82ff0c0657cc0a388d304de46c465e86d7061e0ae202fc2a9015e040cb1a810d01ae032417f83d30382054430195f30dd6051c46988d504ea1f3c8d88811281e074c65e93c101d6048404d86d7066a02c4045805f09e2030c7774171815e0454b0b8167a7ee040a0afc15f0233046406f814f21f5052e632960b02950186004803700c20bcc0b3830507f202648f5816f806e379c021919f0182027c5088e5b012a012406e416da3d6034a0b5c24302cd000e001800e824b09ac1369195277604947278e5701be39420b4ca1101c901861a181fb02ce00dc18382ff00c1059e17f83050215059650880e6824b049481380f1206904960928159204104be0b2812f012639a20b2ce6b02ba43c20b0ce4d2026066c7c0411d807e056a076c161164603b43c4811d0c722bfa08ec0ed02c22c8c3c4816507a21b74a708aa91f5217cc08e80ad0c6a2c342fd87fe82cb058459180ed0f12141420f82f300d20c3c3758aff07a21b748da416182ce05840b24167860e0fa44f541658dba2aa48cb8afe82c30c1c1e383e9089e03b20afd0f521fa036c8874119a1e604648774021892600820aec483004105662428020829f120401041418a16008209dc47f004104de23e8020825f1224010412d8b4e0082092c4790041048e23b8020823311d4010410988e20082078c46d0041037e235802081b711a401040d589160082066c4870041022e2fa812e80cf022c03340cb87a20a2205ccc4303f1007600e84b2812711ec010408d84f60f5c1fc83bc80cb0234010405d80ba01940ac80650df21bfc88c4067a26a44bc37e90e4804f024c0338026805300a42628020811702e404590e081731c1437d913080cf1c140334093a0021264821408b8df243a201fc0b9007e024c04583f307ae050205cc09300160fbc07940938116002c06580cd07f607340c883d301aa024c0398613017257cc46987cf23623384848877b015a020436b8109283e010422180252371035600580cb019a022c15f8069007e0f5c8ff88d300e60af405c86e52ad500fe005803e8197002c01f800b01160734b0b815d0125022e00580b701160f941f3812d0125022e00580b7060e0734045840d104e20a441691ab0f9e1ef4a9d80bd01960334b6080b9047613cc0108cc7071e0e1c06880b501260c2406040cb801602dc0e6808b060e02dc1f4840d00e607ec413800f2c4a024a052c4c30276008202dc4bf026e008202cc33f004100f604c83d11bee041c13882f90e2600f444780cf0a261ff201ec3d9007a09c40a0403d8dba0c141e88713111e2004464877a806751943ff8068804f3ff437c9004804300cc01380cb00b6008401e81eb065a2ed459088d30c0610cc6df8b7a807b00cc01380cb0b7a009c01986210195009e0138789045e009e06f80a500b600840058119023600f484894e10f9a01648d591a507ae009c08896e101aa01a416b95f301b5009e02d80f11bba578406d802701a90446b0b814081bf037c117878901bf00dc02c805b29c2008202dc11101be0aa406a96171bee016a088c2d501bf) (ReplayFast.packedGroup 6 0x2c00b963500250076004800b064a005400c8043003a01a40308005037e04140a6805300aa007c35f86c70eba1b0c0108017257a003cb5a80b30e5205140734021801201a415f803700c202042a2807a803f01a415f803704d200a428780592456005c05e401d801200dc0349617012e129c01e40158012002c192801500330f6497f802c802b002c19281410a0a1744363809d244e484c41b806a8017002c05180b7001a02fc01b80c100c2538400a815b07b2007c5f09465118203cc6dd8ff6801b0024005800d001e064400c806d003a009c17f8033004212d427c80cf1b6a03e2019c01d004e0c1417f8351002e00fc01a40218322006402e800d001601b40138043001e00ccab98c2528261c8438087030dee1f343e987d1234a2134043950f0c06019409680210efe15ac0d34027801a002c00c801d004e01b4021941329c21f348d28039009a00fe3cb80988073002c0c8805d1eaa005c1fd84b51f39009e034800b003201b4021800d001e504cb1287cc803b0064006800f001601b417280428033002c006800f03220aa400f8039022e062400c8f7f060a0bfc0998e5b00e1006600682a90072002c007811d09f2033a006c073032200340058043007e01740138a112ae603b4390851b0b724df41b6801d00ca4e045ea84f2801b07140e68027032200143c5801f001a006404c800b060a0474049804f019e0fdc3a6810101da197408f87291ee239bc023836a809f009c0c284f301d90066002878b003e009c0e28191001604742fc9417018a1e5c00c809b0dae0ee415b8053009d009e00480270e9a064402b805d0016018c0458bcd02a5018e1fb82f3082e0e841eb816b06e9015e0048039803e3492013c00900160644013804300ba00cc2dc80a0804f585c005819107b2009c1328df700c5009e0348739004e0b0420b83f901f1009e83c80f2803f0b5404580c2801b0aa404282d5001a000c0008065004e00e402b8069003e0254082829b0016052c061818906a2034403e4057801a000c1548d250312009c0068003012a000201cc027001a000c000808502a206640b0402785aa0034001800100ca003c15481cd004e055c005815b0596171c076402780ae0aa4006800300ee0a6c01c8351004e0b5400080650102002c03c8a8700fb4bb4105822b00fe3c241b78f1080f33194b0592e280ef00e41fb835105aa003400182a900f2015e692803985520b54006800300160004032800f0072062408b80011f020e042e38076804f021416a800d0006000403286c7072e171c00782a9039a009c0ad82cb01d9009e00680030002019418786c7001e18140ab80570192079c3f088d929061b94287802680ef00e416580e680af0034001800100ca021418781ef005e525410a81c500ee0fe492089c900ae023203bc2d5001a000c000800f02ae021403286c7072e171c154822107ee06246e68062801b465c16a800d0b8616fc03285b901d60aa400580bf0e52045403b8085021a00143af8763060a0a1436e80690206446c13683f905bd01de00685c305aa002c54382a900ee37dc1a640778b72003200cc4f30699003616a860f0bf2465c055800d17ae01940868019010613f200cd21d0bf2183c26984cd00821b74257816300f90036055921d01760f644198a87232e0b540428019012a0434006807709a6133428784eb0dba0222006d21d01762a1c1ec883300320aa40068df725bd01de1ec8833243a17e416a8085055217a429182f1021e01dc23080a50eae0012055d21d01760f644198085015502560428161033204e2049c15b007a00ea02bc057064203d202bc3cf00ad020603480d1007901ee78580692c2e00f2016d21d150e20cc05d810525c600b40b9800280f3002c03480c301a20fc415f82f31e020794ae585450fbe052c3de80ad017203f403c807b02823df41b78f84805700ac004811307ee105c1d08bfa80cf02b405a921d008500d6083801701f100960128093029e4412012d0f1019a43d200bc009006a0c3c0048035002e0b5c1548067006e000402e8c250dae0ffc012403583f60024154806729c2042c00b82d701ba180c00482a900ce36fc00588d301821f3ca098034802f005c0044035ac52000200bd62900e6002c1548081006a000400780cb29c2309484880950dae1f3400b91a52be60392065c2a9006a078c0058a110239031e86f8fad0aca15ac871875921d5030e154830f0079017602e8042817b01a401e80d1001622d409440b3816602f474280db1d2502f6091815d228d02ce8ab916901e23a8a058ce4f026e395a057c0b1015e04ec09b8e768163449c73a8159225d02be73980d5225102a67de813b1f6d022603e8e911d42036c741407d80fa4554091914480fb0574078916680d704141a7405d823600fa021c009002b005415f83f900d247dc021800b00fa0f2402e80d3002a0afc03483f900ce03dc36e95371cb6022446080d90436055202ec1fb002b02c406983fb0016019c00a803301ee002c03e80af070233342fa80730c260eca00ac0b101a6001402e841500d60bfc1fd81c7001601f4033803700861b7430984a72c56005406480b3199a405c17580a8816709c403380f707d6032c2eb814680bb01ac17f80b101a6019c07b83eb001601f405980af006e010c662805c816713e40a140b1ac2e))) (q (ReplayFast.packedGroup 5 0x94025805100364eec1348403049213ec97b8006804b51740168034801f003400f800f000a004401093bb00521d8c3ac802500620a6c0c490bf26ea100c134864d239613ea018c031007615ac818903501aa39440259701000500ee7c28f8b02123e1a008c01f004200148ca82ad2776004485982688023001401093bb003e0ab48ca80112d1a09a200bc017005100de01b80a902b203547da40158026005201cc0130032137201bce411c7a04dc721400183e2000201ac4a90001008e011800080670524000402d814e0002015c213000100a61178000804f494c00040258c460002010c5c50001007e2de8000803b182c000401b8c1a000200cc5110001005e3c48000802b18d400040138be20002006c5cf0001002e3108000801300240058e9b026e3a9a005c159027645e2004d15b1d0e03548a740079a320002002c5cd0001000e12c80018012002c0068003000201cc08a8607000a010c0e284f301d6518c46091a51b7e017a002c00d022a00240e681312c2e059c08640038012001400180070026104c03496171f3a007a009c00900160014003803700c200540159465001e05ec3a887570eb206f404e80132de2031c1999006802b005400280170b8617443b185cb024a00142e1800f0b961d7c2e88003000e018400581b300320eb412991951f92555c063401982ca002a00bc01500122f34005832500060734003803700c206f40dc809d012e010400b825b075a538404f40178ed24d3c8fa815f232a03bcae18491027d0056004800b000a001c01b80610ea21d5c3ac81bd0372011c253809d0282004c10895ff07f2481c1d18015002e1334265803b052205ba00bd0e10666442a00ac15f249e0094881401380160c947e492e104a6006a001c0070012010c00185c32c2a0774048810e800f00540a8800900c2002c19280190086001c2e58049001e004c0478049001e002c1e58009006e007c00b84a72c6a038c0c6809e80270124007800b07960024009801d002e07ec25380f9031a038a00ec00900d2172c01b80610016041c04c803b07f2019cb0686dd008a3b9413781272a06132c9278118802700240348061004e002a003c00b064a002400c804302a20184002801d082a004c0038021004f3fdcacb949e8043002401b806100160c9404c803b01da019c32e80450e523baa003c3cb03c64af40fd8035001e001c07240138086002401b8409003e4af4009800e803f00dc010401d80160c9400480190086054401b801d2c0a105c1fc801f0812008604c80672c65007e0218169001500760058325001200640218151006e01a400e85c3001e004c204803c8027) (q (ReplayFast.packedGroup 3 0x4abc134802f00650006002801f000e000c02d919500260084134826b005e0b9c000801d004e00e401196b3189a10e2000c1c5000a007c003800300b6465413582f304d200bc01b800d015e005c01380390066000415886d7002200241bc835d149e2a041fa89ea8023007c0108755086e51f2001c01100ea01bc0014011801a0014b0e8013000e137a007c0af033202c4729400780320084006801f000a003c012801b002a00449dd802d00a2012c0c58791080200ac00392f904d100b6010800d003e00140078025008200449ba801300360ecc20092db00550096007801b002a00440028021004900563b18014804b) (ReplayFast.packedGroup 1 0x1600640008763005100060038005003e0034010800300b646540048037001e0002004d3552646)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38772 : (runProg 6 (evenMask 217) (s38772,get4 s38772 0) p38772).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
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
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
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
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3919 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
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
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5926 := (m.poolC false [43] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [12] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 23] [12] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6233 := (m.poolC false [10, 15] [12] 0 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [12] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 27] [12] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 51] [12] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 53] [12] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6481 := (m.poolC false [23, 57] [12] 0 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [53, 54] [12] 0 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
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
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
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
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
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
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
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
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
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
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h16 h46 h56 h62 h63 h64 h80 h84 h92 h102 h103 h124 h126 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u101 := (R u109 (R u103 (R u102 Z1899 102) 103) 109)
  have good : Claims4 f s38772 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3531,(R (R Z7428 u16 16) u80 80),(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4516,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1593 93),Z6020,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u45 Z2386 45),Z6676,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R u65 Z130 65),Z3762,(R Z7500 u64 64),(R u65 Z130 65)⟩,⟨(R u93 Z1082 93),Z4991,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1832,Z6200,Z1832,Z1832⟩,⟨(R u113 Z2551 113),Z6842,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R (R u8 Z379 8) u16 16),Z4079,(R Z7659 u64 64),(R (R u8 Z379 8) u16 16)⟩,⟨(R u8 Z1215 8),Z5216,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u103 (R Z2027 u101 101) 103),Z6350,(R u103 (R Z2027 u101 101) 103),(R u103 (R Z2027 u101 101) 103)⟩,⟨(R u56 Z2853 56),(R (R Z7053 u16 16) u80 80),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨Z557,Z4314,(R Z7829 u64 64),Z557⟩,⟨Z1416,Z5537,Z1416,Z1416⟩,⟨Z2224,(R Z6508 u92 92),Z2224,Z2224⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R (R Z7296 u16 16) u80 80) u92 92),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3595,(R (R Z7444 u16 16) u80 80),(R u65 Z27 65)⟩,⟨(R u84 Z921 84),Z4567,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R (R Z1658 u80 80) u92 92),Z6074,(R (R Z1658 u80 80) u92 92),(R (R Z1658 u80 80) u92 92)⟩,⟨Z2466,(R (R Z6733 u16 16) u80 80),Z2466,Z2466⟩⟩,⟨⟨Z194,Z3827,Z7528,Z194⟩,⟨Z1125,Z5060,Z1125,Z1125⟩,⟨Z1850,(R Z6250 u92 92),Z1850,Z1850⟩,⟨(R u49 Z2588 49),Z6864,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z476,Z4134,(R Z7684 u64 64),Z476⟩,⟨(R u93 Z1299 93),Z5258,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2121 109),Z6392,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2946,(R (R (R Z7081 u16 16) u64 64) u80 80),Z2946,Z2946⟩⟩,⟨⟨Z580,Z4347,Z580,Z580⟩,⟨(R u93 Z1485 93),Z5633,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2246,Z6542,Z2246,Z2246⟩,⟨Z3331,Z7317,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3644,(R (R Z7461 u16 16) u80 80),(R u1 Z44 1)⟩,⟨Z962,Z4911,Z962,Z962⟩,⟨(R u102 Z1755 102),Z6120,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u49 Z2494 49),Z6771,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R u102 Z291 102),Z3873,Z7559,(R u102 Z291 102)⟩,⟨Z1149,Z5103,Z1149,Z1149⟩,⟨Z1868,(R (R Z6298 u16 16) u80 80),Z1868,Z1868⟩,⟨(R (R Z2652 u20 20) u60 60),(R Z6931 u64 64),(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z504,Z4166,Z7734,Z504⟩,⟨Z1350,Z5431,Z1350,Z1350⟩,⟨Z2170,Z6432,Z2170,Z2170⟩,⟨(R u63 Z3018 63),(R Z7136 u64 64),(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4402,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1501 29),Z5774,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2277,Z6580,Z2277,Z2277⟩,⟨Z3417,(R Z7382 u64 64),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3716,(R (R Z7480 u16 16) u80 80),(R u1 Z92 1)⟩,⟨(R u84 Z1031 84),Z4955,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R u103 Z1809 103),Z6164,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2517 113),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u103 Z346 103),Z4050,(R Z7635 u92 92),(R u103 Z346 103)⟩,⟨Z1184,Z5138,Z1184,Z1184⟩,⟨(R u102 (R Z1973 u101 101) 102),(R (R Z6322 u16 16) u80 80),(R u102 (R Z1973 u101 101) 102),(R u102 (R Z1973 u101 101) 102)⟩,⟨(R u102 Z2779 102),(R Z6958 u64 64),(R u102 Z2779 102),(R u102 Z2779 102)⟩⟩,⟨⟨Z534,Z4208,Z7770,Z534⟩,⟨Z1376,Z5489,Z1376,Z1376⟩,⟨Z2189,Z6472,Z2189,Z2189⟩,⟨(R u124 Z3092 124),(R (R Z7196 u16 16) u80 80),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨Z722,Z4451,Z722,Z722⟩,⟨Z1553,Z5984,Z1553,Z1553⟩,⟨(R u109 Z2317 109),(R Z6626 u64 64),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3465,(R (R Z7411 u16 16) u80 80),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3564,(R (R Z7432 u16 16) u80 80),(R u1 Z11 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4529,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1628 u64 64),Z6030,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u109 Z2409 109),Z6696,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R u8 Z148 8),Z3767,(R Z7512 u92 92),(R u8 Z148 8)⟩,⟨Z1101,Z4997,Z1101,Z1101⟩,⟨Z1836,Z6212,Z1836,Z1836⟩,⟨(R u113 Z2555 113),(R Z6847 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u65 Z441 65),Z4084,Z7663,(R u65 Z441 65)⟩,⟨(R u84 Z1228 84),Z5224,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R u8 Z2048 8),(R Z6358 u92 92),(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨(R (R u56 Z2864 56) u64 64),(R (R Z7069 u16 16) u80 80),(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩⟩,⟨⟨Z561,Z4319,(R Z7845 u64 64),Z561⟩,⟨(R (R Z1437 u20 20) u60 60),Z5572,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨Z2231,(R Z6522 u92 92),Z2231,Z2231⟩,⟨(R u124 Z3309 124),(R (R Z7300 u16 16) u80 80),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3615,(R (R Z7449 u16 16) u80 80),(R u65 Z31 65)⟩,⟨(R u84 Z925 84),Z4650,(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6084,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2473,(R (R Z6749 u16 16) u80 80),Z2473,Z2473⟩⟩,⟨⟨(R u65 Z232 65),Z3843,Z7533,(R u65 Z232 65)⟩,⟨Z1134,Z5066,Z1134,Z1134⟩,⟨Z1854,Z6262,Z1854,Z1854⟩,⟨(R u113 Z2602 113),(R Z6873 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z488,Z4139,(R Z7691 u92 92),Z488⟩,⟨Z1310,Z5270,Z1310,Z1310⟩,⟨Z2146,Z6402,Z2146,Z2146⟩,⟨(R u62 Z2965 62),Z7085,(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨(R Z588 u16 16),Z4352,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u93 Z1489 93),Z5657,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2253,Z6552,Z2253,Z2253⟩,⟨Z3339,Z7323,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3652,(R (R Z7466 u16 16) u80 80),(R u65 Z64 65)⟩,⟨(R u84 Z971 84),Z4922,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1765,Z6130,Z1765,Z1765⟩,⟨(R u49 Z2505 49),(R (R Z6780 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z300,Z3877,Z7576,Z300⟩,⟨Z1160,Z5109,Z1160,Z1160⟩,⟨(R u102 Z1961 102),(R (R Z6304 u16 16) u80 80),(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨Z2681,(R (R (R Z6935 u16 16) u80 80) u92 92),Z2681,Z2681⟩⟩,⟨⟨Z508,Z4171,(R Z7740 u64 64),Z508⟩,⟨(R Z1355 u92 92),Z5437,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨Z2176,Z6444,Z2176,Z2176⟩,⟨(R u124 Z3033 124),(R Z7171 u64 64),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4423,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1505 29),Z5958,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2283,Z6596,Z2283,Z2283⟩,⟨Z3433,(R (R Z7399 u16 16) u80 80),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3725,(R (R (R Z7485 u16 16) u64 64) u80 80),(R u1 Z102 1)⟩,⟨(R (R u84 Z1039 84) u92 92),Z4961,(R (R u84 Z1039 84) u92 92),(R (R u84 Z1039 84) u92 92)⟩,⟨Z1820,Z6172,Z1820,Z1820⟩,⟨Z2522,Z6819,Z2522,Z2522⟩⟩,⟨⟨(R u8 Z357 8),Z4061,(R Z7639 u92 92),(R u8 Z357 8)⟩,⟨Z1196,Z5150,Z1196,Z1196⟩,⟨(R u103 Z2009 103),(R (R Z6328 u16 16) u80 80),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u63 (R u56 Z2792 56) 63),Z6978,(R u63 (R u56 Z2792 56) 63),(R u63 (R u56 Z2792 56) 63)⟩⟩,⟨⟨Z542,Z4214,Z7779,Z542⟩,⟨Z1383,Z5511,Z1383,Z1383⟩,⟨Z2205,Z6478,Z2205,Z2205⟩,⟨(R u124 (R Z3102 u92 92) 124),(R Z7204 u92 92),(R u124 (R Z3102 u92 92) 124),(R u124 (R Z3102 u92 92) 124)⟩⟩,⟨⟨(R Z747 u16 16),Z4472,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5992,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u109 Z2323 109),Z6636,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3493,(R (R Z7415 u16 16) u80 80),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3575,(R (R (R Z7436 u16 16) u80 80) u92 92),(R u65 Z19 65)⟩,⟨Z883,Z4533,Z883,Z883⟩,⟨(R (R Z1632 u16 16) u64 64),Z6046,(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u109 Z2421 109),(R Z6708 u64 64),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R u84 Z175 84),Z3774,(R Z7517 u92 92),(R u84 Z175 84)⟩,⟨Z1111,Z5007,Z1111,Z1111⟩,⟨Z1840,Z6228,Z1840,Z1840⟩,⟨Z2574,Z6851,Z2574,Z2574⟩⟩,⟨⟨Z459,Z4099,Z7668,Z459⟩,⟨(R (R Z1251 u72 72) u120 120),Z5230,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨(R u103 (R u102 Z2058 102) 103),Z6366,(R u103 (R u102 Z2058 102) 103),(R u103 (R u102 Z2058 102) 103)⟩,⟨(R u49 Z2895 49),(R (R Z7073 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z565,Z4328,Z565,Z565⟩,⟨(R u29 Z1470 29),Z5593,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2237,(R (R Z6530 u64 64) u92 92),Z2237,Z2237⟩,⟨Z3320,Z7307,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3619,(R (R Z7453 u16 16) u80 80),(R u1 Z36 1)⟩,⟨Z934,Z4655,Z934,Z934⟩,⟨Z1712,(R Z6098 u64 64),Z1712,Z1712⟩,⟨(R Z2483 u80 80),Z6755,(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨(R u8 Z258 8),Z3850,Z7547,(R u8 Z258 8)⟩,⟨Z1140,Z5089,Z1140,Z1140⟩,⟨Z1858,Z6280,Z1858,Z1858⟩,⟨(R u113 Z2612 113),(R Z6883 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z496,Z4146,(R Z7708 u92 92),Z496⟩,⟨Z1321,Z5293,Z1321,Z1321⟩,⟨Z2156,Z6410,Z2156,Z2156⟩,⟨(R u124 Z2986 124),Z7091,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z600,Z4379,Z600,Z600⟩,⟨(R u93 Z1493 93),Z5693,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R Z2266 u60 60),Z6564,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3357,Z7341,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3665,(R (R Z7470 u16 16) u80 80),(R u65 Z68 65)⟩,⟨(R u84 Z1016 84),Z4926,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R Z1787 u39 39),Z6140,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2509 113),(R (R Z6784 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u8 Z308 8),Z3881,(R (R Z7587 u64 64) u92 92),(R u8 Z308 8)⟩,⟨Z1170,Z5120,Z1170,Z1170⟩,⟨(R u102 Z1965 102),(R (R Z6310 u16 16) u80 80),(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨(R u113 Z2708 113),(R (R Z6939 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z512,Z4195,(R Z7747 u64 64),Z512⟩,⟨Z1360,Z5448,Z1360,Z1360⟩,⟨Z2180,Z6454,Z2180,Z2180⟩,⟨(R u124 Z3079 124),(R (R Z7188 u16 16) u80 80),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R (R Z695 u16 16) u46 46),Z4430,(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,⟨(R u62 (R u29 Z1509 29) 62),Z5968,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u124 Z2288 124),Z6606,(R u124 Z2288 124),(R u124 Z2288 124)⟩,⟨Z3454,(R (R Z7403 u16 16) u80 80),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3737,(R Z7490 u92 92),(R u65 Z116 65)⟩,⟨(R u29 Z1044 29),Z4969,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1824,Z6180,Z1824,Z1824⟩,⟨(R u49 Z2526 49),(R Z6828 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u8 Z365 8),Z4065,Z7644,(R u8 Z365 8)⟩,⟨Z1200,Z5173,Z1200,Z1200⟩,⟨(R u103 Z2013 103),(R (R Z6336 u16 16) u80 80),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R (R Z2835 u120 120) u127 127),(R Z7008 u64 64),(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨Z546,Z4227,Z7797,Z546⟩,⟨Z1406,Z5521,Z1406,Z1406⟩,⟨Z2212,Z6488,Z2212,Z2212⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7235,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z768,Z4486,Z768,Z768⟩,⟨(R u29 Z1567 29),Z6000,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 (R u102 Z2357 102) 109),(R Z6650 u64 64),(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,⟨Z3500,(R (R Z7420 u16 16) u80 80),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3585,(R (R (R Z7440 u16 16) u80 80) u92 92),(R u65 Z23 65)⟩,⟨(R Z906 u20 20),Z4562,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R Z1654 u92 92),(R Z6060 u92 92),(R Z1654 u92 92),(R Z1654 u92 92)⟩,⟨(R (R Z2457 u16 16) u46 46),Z6719,(R (R Z2457 u16 16) u46 46),(R (R Z2457 u16 16) u46 46)⟩⟩,⟨⟨Z182,Z3799,(R (R Z7521 u64 64) u92 92),Z182⟩,⟨Z1118,Z5037,Z1118,Z1118⟩,⟨Z1846,(R (R Z6236 u16 16) u80 80),Z1846,Z1846⟩,⟨(R u49 Z2578 49),Z6857,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z470,Z4123,Z7678,Z470⟩,⟨(R u93 Z1286 93),Z5242,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2107,Z6378,Z2107,Z2107⟩,⟨(R u113 Z2933 113),(R (R Z7077 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z573,Z4341,Z573,Z573⟩,⟨(R u29 Z1475 29),Z5603,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2241,Z6536,Z2241,Z2241⟩,⟨Z3325,Z7313,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3637,(R (R Z7457 u16 16) u80 80),(R u1 Z40 1)⟩,⟨(R Z957 u20 20),Z4906,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R Z1737 u38 38),(R (R Z6112 u16 16) u80 80),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R Z2487 u80 80),(R (R Z6764 u16 16) u80 80),(R Z2487 u80 80),(R Z2487 u80 80)⟩⟩,⟨⟨Z281,Z3857,Z7554,Z281⟩,⟨Z1145,Z5095,Z1145,Z1145⟩,⟨Z1863,(R Z6292 u64 64),Z1863,Z1863⟩,⟨(R u113 Z2616 113),(R Z6900 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z500,Z4151,(R (R Z7726 u64 64) u92 92),Z500⟩,⟨Z1328,Z5420,Z1328,Z1328⟩,⟨(R Z2161 u46 46),Z6418,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z2999,(R Z7106 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R (R Z614 u80 80) u92 92),Z4394,(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨(R u93 Z1497 93),Z5732,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u124 Z2271 124),Z6573,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨Z3393,(R Z7361 u64 64),Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z88,Z3707,(R (R Z7475 u16 16) u80 80),Z88⟩,⟨(R u84 Z1022 84),Z4932,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u103 Z1796 103),Z6150,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2513 113),(R (R Z6788 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u103 Z342 103),Z3885,(R Z7617 u64 64),(R u103 Z342 103)⟩,⟨Z1177,Z5128,Z1177,Z1177⟩,⟨(R u102 Z1969 102),(R (R Z6316 u16 16) u80 80),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u62 (R u56 Z2736 56) 62),(R (R Z6944 u16 16) u80 80),(R u62 (R u56 Z2736 56) 62),(R u62 (R u56 Z2736 56) 62)⟩⟩,⟨⟨Z522,Z4202,(R Z7753 u64 64),Z522⟩,⟨Z1368,Z5458,Z1368,Z1368⟩,⟨Z2185,Z6462,Z2185,Z2185⟩,⟨(R u124 Z3084 124),(R (R Z7192 u16 16) u80 80),(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨(R Z718 u80 80),Z4443,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1529 93),Z5974,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R (R (R u45 Z2312 45) u46 46) u61 61),Z6616,(R (R (R u45 Z2312 45) u46 46) u61 61),(R (R (R u45 Z2312 45) u46 46) u61 61)⟩,⟨Z3460,(R (R Z7407 u16 16) u80 80),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3758,Z7495,(R u65 Z126 65)⟩,⟨Z1065,Z4980,Z1065,Z1065⟩,⟨Z1828,Z6188,Z1828,Z1828⟩,⟨(R u49 Z2531 49),(R (R Z6838 u64 64) u92 92),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R (R u8 Z374 8) u16 16),Z4071,(R Z7651 u64 64),(R (R u8 Z374 8) u16 16)⟩,⟨(R u56 Z1205 56),Z5210,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R u103 Z2023 103),(R (R Z6344 u16 16) u80 80),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u56 Z2846 56),(R Z7035 u64 64),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z551,Z4234,Z7806,Z551⟩,⟨(R Z1410 u92 92),Z5527,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨Z2219,(R Z6496 u92 92),Z2219,Z2219⟩,⟨(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64),(R Z7277 u64 64),(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨(R Z773 u80 80),Z4494,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1581 93),Z6012,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 (R u102 Z2364 102) 109),Z6664,(R u109 (R u102 Z2364 102) 109),(R u109 (R u102 Z2364 102) 109)⟩,⟨Z3521,(R (R Z7424 u16 16) u80 80),Z3521,Z3521⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3536,(R (R Z7429 u16 16) u80 80),(R u1 Z5 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4526,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1604 u127 127),Z6024,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u63 (R u45 Z2394 45) 63),Z6680,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩⟩,⟨⟨Z139,Z3763,(R Z7501 u92 92),Z139⟩,⟨(R u93 Z1083 93),Z4992,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1833,Z6202,Z1833,Z1833⟩,⟨(R u113 Z2552 113),Z6843,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u1 Z408 1),Z4080,Z7660,(R u1 Z408 1)⟩,⟨(R u56 Z1216 56),Z5217,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u103 (R Z2029 u101 101) 103),Z6352,(R u103 (R Z2029 u101 101) 103),(R u103 (R Z2029 u101 101) 103)⟩,⟨(R u56 Z2856 56),Z7054,(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨Z558,Z4316,(R Z7831 u64 64),Z558⟩,⟨Z1419,Z5544,Z1419,Z1419⟩,⟨Z2225,(R Z6512 u92 92),Z2225,Z2225⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R Z7297 u16 16) u80 80),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3596,(R (R Z7445 u16 16) u80 80),(R u65 Z28 65)⟩,⟨(R u84 Z922 84),Z4568,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6076,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2467,Z6736,Z2467,Z2467⟩⟩,⟨⟨(R u1 Z195 1),Z3829,Z7529,(R u1 Z195 1)⟩,⟨Z1128,Z5061,Z1128,Z1128⟩,⟨Z1851,(R Z6252 u92 92),Z1851,Z1851⟩,⟨(R u49 Z2589 49),Z6866,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z478,Z4135,(R Z7686 u64 64),Z478⟩,⟨Z1304,Z5261,Z1304,Z1304⟩,⟨(R u109 Z2122 109),Z6396,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u62 Z2952 62),Z7082,(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨Z581,Z4349,Z581,Z581⟩,⟨(R u93 Z1486 93),Z5638,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2247,Z6544,Z2247,Z2247⟩,⟨Z3333,Z7318,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3647,(R (R Z7462 u16 16) u80 80),(R u1 Z45 1)⟩,⟨(R u84 Z967 84),Z4914,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u102 Z1756 102),Z6122,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u49 Z2496 49),Z6773,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u102 Z292 102),Z3874,(R Z7560 u64 64),(R u102 Z292 102)⟩,⟨Z1154,Z5104,Z1154,Z1154⟩,⟨Z1869,(R (R Z6300 u16 16) u80 80),Z1869,Z1869⟩,⟨(R u124 (R u84 Z2663 84) 124),(R (R Z6932 u16 16) u80 80),(R u124 (R u84 Z2663 84) 124),(R u124 (R u84 Z2663 84) 124)⟩⟩,⟨⟨Z505,Z4167,Z7735,Z505⟩,⟨Z1352,Z5432,Z1352,Z1352⟩,⟨Z2171,Z6434,Z2171,Z2171⟩,⟨(R Z3023 u60 60),(R Z7151 u64 64),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4403,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1502 29),Z5838,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u124 Z2278 124),Z6584,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3422,(R Z7396 u64 64),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3718,(R (R Z7481 u16 16) u80 80),(R u1 Z99 1)⟩,⟨(R u84 Z1034 84),Z4956,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1815,(R Z6166 u64 64),Z1815,Z1815⟩,⟨(R u113 Z2518 113),(R Z6805 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z347 u72 72),Z4051,(R Z7636 u92 92),(R Z347 u72 72)⟩,⟨Z1193,Z5141,Z1193,Z1193⟩,⟨(R u102 (R Z1974 u101 101) 102),(R (R Z6324 u16 16) u80 80),(R u102 (R Z1974 u101 101) 102),(R u102 (R Z1974 u101 101) 102)⟩,⟨(R (R Z2782 u120 120) u126 126),(R Z6970 u64 64),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨Z536,Z4210,(R Z7775 u64 64),Z536⟩,⟨Z1380,Z5494,Z1380,Z1380⟩,⟨Z2197,Z6473,Z2197,Z2197⟩,⟨(R u124 Z3095 124),(R (R Z7199 u16 16) u80 80),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨Z724,Z4452,Z724,Z724⟩,⟨(R u29 Z1554 29),(R Z5986 u92 92),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2318 109),(R Z6628 u64 64),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3467,(R (R (R Z7412 u16 16) u80 80) u92 92),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3566,(R (R (R Z7433 u16 16) u64 64) u80 80),(R u1 Z15 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4530,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1629 u16 16) u64 64),Z6036,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z6700 u64 64),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨(R u8 Z154 8),Z3769,(R Z7513 u92 92),(R u8 Z154 8)⟩,⟨Z1102,Z5002,Z1102,Z1102⟩,⟨Z1837,Z6216,Z1837,Z1837⟩,⟨(R u113 Z2556 113),Z6848,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u65 Z446 65),Z4094,Z7664,(R u65 Z446 65)⟩,⟨Z1229,Z5225,Z1229,Z1229⟩,⟨(R u56 (R u8 Z2049 8) 56),(R Z6360 u92 92),(R u56 (R u8 Z2049 8) 56),(R u56 (R u8 Z2049 8) 56)⟩,⟨(R (R u56 Z2865 56) u64 64),(R (R Z7070 u16 16) u80 80),(R (R u56 Z2865 56) u64 64),(R (R u56 Z2865 56) u64 64)⟩⟩,⟨⟨Z562,Z4320,Z562,Z562⟩,⟨(R (R Z1438 u20 20) u60 60),Z5587,(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨Z2232,(R Z6524 u92 92),Z2232,Z2232⟩,⟨(R (R (R Z3314 u120 120) u126 126) u127 127),(R (R Z7301 u16 16) u80 80),(R (R (R Z3314 u120 120) u126 126) u127 127),(R (R (R Z3314 u120 120) u126 126) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3616,(R (R Z7450 u16 16) u80 80),(R u65 Z32 65)⟩,⟨Z926,Z4651,Z926,Z926⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6086,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2475,Z6750,Z2475,Z2475⟩⟩,⟨⟨(R Z244 u101 101),Z3847,Z7534,(R Z244 u101 101)⟩,⟨Z1135,Z5067,Z1135,Z1135⟩,⟨Z1855,Z6268,Z1855,Z1855⟩,⟨(R u113 Z2603 113),(R Z6877 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z489,Z4142,(R (R Z7696 u64 64) u92 92),Z489⟩,⟨Z1311,Z5271,Z1311,Z1311⟩,⟨Z2150,Z6404,Z2150,Z2150⟩,⟨(R Z2970 u60 60),Z7086,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R Z591 u16 16),Z4370,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u93 Z1490 93),Z5658,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2255,Z6554,Z2255,Z2255⟩,⟨Z3351,Z7325,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3654,(R (R (R Z7467 u16 16) u64 64) u80 80),(R u65 Z65 65)⟩,⟨Z979,Z4923,Z979,Z979⟩,⟨Z1773,Z6132,Z1773,Z1773⟩,⟨(R u113 Z2506 113),(R (R Z6781 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u8 Z302 8),Z3878,(R Z7577 u64 64),(R u8 Z302 8)⟩,⟨Z1161,Z5110,Z1161,Z1161⟩,⟨(R u102 Z1962 102),(R (R (R Z6305 u16 16) u80 80) u92 92),(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u49 Z2682 49),(R (R Z6936 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z509,Z4172,Z7741,Z509⟩,⟨(R Z1356 u92 92),Z5438,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨Z2177,(R Z6446 u64 64),Z2177,Z2177⟩,⟨(R u124 Z3034 124),(R (R Z7173 u16 16) u80 80),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4426,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1506 29),Z5960,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u124 Z2284 124),(R Z6600 u64 64),(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨Z3434,(R (R (R Z7400 u16 16) u80 80) u92 92),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3729,(R (R Z7486 u16 16) u80 80),(R u1 Z103 1)⟩,⟨(R (R u84 Z1040 84) u92 92),Z4966,(R (R u84 Z1040 84) u92 92),(R (R u84 Z1040 84) u92 92)⟩,⟨Z1821,(R (R Z6173 u16 16) u80 80),Z1821,Z1821⟩,⟨(R u49 Z2523 49),Z6821,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u8 Z359 8),Z4062,(R Z7641 u92 92),(R u8 Z359 8)⟩,⟨Z1197,Z5151,Z1197,Z1197⟩,⟨(R u103 Z2010 103),(R (R Z6330 u16 16) u80 80),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u63 (R u56 Z2796 56) 63),Z6979,(R u63 (R u56 Z2796 56) 63),(R u63 (R u56 Z2796 56) 63)⟩⟩,⟨⟨Z543,Z4215,(R Z7781 u64 64),Z543⟩,⟨Z1386,Z5514,Z1386,Z1386⟩,⟨Z2209,Z6480,Z2209,Z2209⟩,⟨(R u124 (R Z3103 u92 92) 124),Z7215,(R u124 (R Z3103 u92 92) 124),(R u124 (R Z3103 u92 92) 124)⟩⟩,⟨⟨(R Z748 u16 16),Z4474,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1564 29),Z5994,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2324 109),Z6640,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3495,(R (R Z7416 u16 16) u80 80),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3578,(R (R (R Z7437 u16 16) u80 80) u92 92),(R u65 Z20 65)⟩,⟨Z900,Z4534,Z900,Z900⟩,⟨Z1641,Z6050,Z1641,Z1641⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z6712 u64 64),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨Z176,Z3793,(R Z7518 u92 92),Z176⟩,⟨Z1114,Z5014,Z1114,Z1114⟩,⟨Z1843,(R Z6230 u64 64),Z1843,Z1843⟩,⟨Z2575,Z6853,Z2575,Z2575⟩⟩,⟨⟨Z460,Z4103,(R Z7672 u64 64),Z460⟩,⟨Z1254,Z5236,Z1254,Z1254⟩,⟨(R u102 Z2067 102),Z6368,(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨(R u49 Z2901 49),(R (R Z7074 u16 16) u80 80),(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨Z567,Z4330,Z567,Z567⟩,⟨(R u29 Z1471 29),Z5598,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2238,(R (R Z6532 u64 64) u92 92),Z2238,Z2238⟩,⟨Z3321,(R Z7309 u92 92),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3620,(R (R Z7454 u16 16) u80 80),(R u1 Z37 1)⟩,⟨Z936,Z4656,Z936,Z936⟩,⟨(R Z1733 u38 38),(R Z6100 u64 64),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R Z2484 u80 80),Z6758,(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨(R u8 Z259 8),Z3852,Z7548,(R u8 Z259 8)⟩,⟨Z1142,Z5090,Z1142,Z1142⟩,⟨Z1859,Z6284,Z1859,Z1859⟩,⟨(R u113 Z2613 113),(R (R Z6886 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z497,Z4147,(R (R Z7711 u64 64) u92 92),Z497⟩,⟨Z1322,Z5298,Z1322,Z1322⟩,⟨(R Z2157 u46 46),Z6412,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u124 Z2987 124),Z7092,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z606,Z4380,Z606,Z606⟩,⟨(R u93 Z1494 93),Z5710,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R Z2268 u60 60),(R Z6568 u64 64),(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨Z3359,(R Z7342 u64 64),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3668,(R (R Z7471 u16 16) u80 80),(R u65 Z69 65)⟩,⟨(R u84 Z1018 84),Z4927,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R Z1788 u39 39),Z6142,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2510 113),(R (R Z6785 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z317,Z3882,(R Z7596 u64 64),Z317⟩,⟨Z1171,Z5121,Z1171,Z1171⟩,⟨(R u102 Z1966 102),(R (R Z6312 u16 16) u80 80),(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R u113 Z2714 113),(R (R Z6940 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z513,Z4196,Z7748,Z513⟩,⟨Z1362,Z5449,Z1362,Z1362⟩,⟨Z2182,Z6456,Z2182,Z2182⟩,⟨(R u124 Z3080 124),(R (R Z7189 u16 16) u80 80),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R Z696 u46 46),Z4431,(R Z696 u46 46),(R Z696 u46 46)⟩,⟨(R u62 (R u29 Z1510 29) 62),(R (R Z5969 u16 16) u80 80),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨Z2290,Z6608,Z2290,Z2290⟩,⟨Z3455,(R (R Z7404 u16 16) u80 80),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3739,Z7491,(R u65 Z117 65)⟩,⟨(R u29 Z1051 29),Z4972,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1825,Z6182,Z1825,Z1825⟩,⟨(R u49 Z2527 49),(R Z6829 u92 92),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u8 Z366 8),Z4066,Z7645,(R u8 Z366 8)⟩,⟨Z1201,Z5178,Z1201,Z1201⟩,⟨(R u103 Z2020 103),(R (R Z6338 u16 16) u80 80),(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R u56 Z2841 56),(R Z7015 u64 64),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z547,Z4228,(R Z7802 u64 64),Z547⟩,⟨(R Z1407 u92 92),Z5522,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨Z2215,(R Z6490 u64 64),Z2215,Z2215⟩,⟨(R u62 Z3176 62),(R Z7237 u64 64),(R u62 Z3176 62),(R u62 Z3176 62)⟩⟩,⟨⟨Z769,Z4487,Z769,Z769⟩,⟨(R u63 (R u29 Z1568 29) 63),Z6004,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u109 Z2359 109),(R Z6652 u64 64),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3503,(R (R Z7421 u16 16) u80 80),Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3589,(R (R (R Z7441 u16 16) u80 80) u92 92),(R u65 Z24 65)⟩,⟨(R Z907 u20 20),Z4563,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R (R Z1655 u80 80) u92 92),Z6064,(R (R Z1655 u80 80) u92 92),(R (R Z1655 u80 80) u92 92)⟩,⟨(R (R (R Z2458 u16 16) u46 46) u64 64),Z6723,(R (R (R Z2458 u16 16) u46 46) u64 64),(R (R (R Z2458 u16 16) u46 46) u64 64)⟩⟩,⟨⟨(R u84 Z183 84),Z3800,Z7522,(R u84 Z183 84)⟩,⟨Z1119,Z5042,Z1119,Z1119⟩,⟨Z1847,Z6238,Z1847,Z1847⟩,⟨(R u49 Z2579 49),Z6861,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z471,Z4124,Z7679,Z471⟩,⟨(R u93 Z1287 93),Z5247,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2110 109),Z6382,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u113 Z2934 113),(R (R Z7078 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z574,Z4343,Z574,Z574⟩,⟨(R u29 Z1477 29),Z5610,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2242,Z6538,Z2242,Z2242⟩,⟨Z3326,Z7314,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3639,(R (R Z7458 u16 16) u80 80),(R u1 Z41 1)⟩,⟨(R Z958 u20 20),Z4907,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u102 Z1749 102),Z6114,(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨(R u49 Z2490 49),Z6766,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u102 Z282 102),Z3861,Z7555,(R u102 Z282 102)⟩,⟨Z1146,Z5096,Z1146,Z1146⟩,⟨Z1865,(R (R Z6293 u16 16) u80 80),Z1865,Z1865⟩,⟨(R u113 Z2617 113),(R (R Z6902 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z501,Z4152,(R (R Z7729 u64 64) u92 92),Z501⟩,⟨Z1330,Z5424,Z1330,Z1330⟩,⟨Z2164,Z6420,Z2164,Z2164⟩,⟨(R u63 Z3011 63),(R Z7107 u92 92),(R u63 Z3011 63),(R u63 Z3011 63)⟩⟩,⟨⟨(R Z615 u92 92),Z4396,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R u93 Z1498 93),Z5733,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨Z2272,Z6574,Z2272,Z2272⟩,⟨Z3394,(R Z7369 u64 64),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3708,(R (R Z7477 u16 16) u80 80),(R u1 Z89 1)⟩,⟨(R u84 Z1025 84),Z4952,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R u103 Z1798 103),Z6154,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2514 113),(R (R Z6789 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z343,Z3886,(R Z7626 u64 64),Z343⟩,⟨Z1180,Z5131,Z1180,Z1180⟩,⟨(R u102 Z1970 102),(R (R Z6318 u16 16) u80 80),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u62 (R u56 Z2745 56) 62),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u62 (R u56 Z2745 56) 62),(R u62 (R u56 Z2745 56) 62)⟩⟩,⟨⟨Z524,Z4203,Z7757,Z524⟩,⟨Z1369,Z5459,Z1369,Z1369⟩,⟨Z2186,Z6464,Z2186,Z2186⟩,⟨(R u124 Z3086 124),(R (R Z7193 u16 16) u80 80),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R Z719 u80 80),Z4446,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1531 93),Z5976,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2313 109),Z6620,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3462,(R (R Z7408 u16 16) u80 80),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3759,Z7496,(R u65 Z127 65)⟩,⟨(R u93 Z1070 93),Z4981,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1829,(R Z6190 u92 92),Z1829,Z1829⟩,⟨(R u49 Z2532 49),Z6839,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u8 Z376 8),Z4074,Z7653,(R u8 Z376 8)⟩,⟨(R u8 Z1209 8),Z5211,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u103 (R Z2024 u101 101) 103),(R (R (R Z6345 u16 16) u64 64) u80 80),(R u103 (R Z2024 u101 101) 103),(R u103 (R Z2024 u101 101) 103)⟩,⟨(R u56 Z2847 56),(R (R Z7038 u16 16) u80 80),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨Z554,Z4235,(R Z7807 u64 64),Z554⟩,⟨(R Z1411 u92 92),Z5532,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨Z2220,(R Z6500 u92 92),Z2220,Z2220⟩,⟨(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),(R (R Z7293 u16 16) u80 80),(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨(R Z774 u80 80),Z4495,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1582 93),Z6014,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2382,Z6668,Z2382,Z2382⟩,⟨Z3524,(R (R Z7425 u16 16) u80 80),Z3524,Z3524⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3538,(R (R Z7430 u16 16) u80 80),(R u1 Z7 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4527,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1606,(R Z6026 u64 64),Z1606,Z1606⟩,⟨(R u45 Z2395 45),(R Z6688 u64 64),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z141,Z3764,Z7507,Z141⟩,⟨Z1091,Z4995,Z1091,Z1091⟩,⟨Z1834,Z6204,Z1834,Z1834⟩,⟨(R u113 Z2553 113),Z6845,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u65 Z434 65),Z4082,Z7661,(R u65 Z434 65)⟩,⟨(R u56 (R u8 Z1217 8) 56),Z5222,(R u56 (R u8 Z1217 8) 56),(R u56 (R u8 Z1217 8) 56)⟩,⟨Z2030,Z6354,Z2030,Z2030⟩,⟨(R u56 Z2859 56),(R Z7067 u64 64),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨Z559,Z4317,Z7833,Z559⟩,⟨Z1425,Z5546,Z1425,Z1425⟩,⟨Z2229,(R Z6516 u92 92),Z2229,Z2229⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R Z7298 u16 16) u80 80),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3613,(R (R Z7446 u16 16) u80 80),(R u65 Z29 65)⟩,⟨(R u84 Z923 84),Z4571,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6080,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2469,Z6740,Z2469,Z2469⟩⟩,⟨⟨(R u1 Z207 1),Z3830,(R Z7530 u64 64),(R u1 Z207 1)⟩,⟨Z1132,Z5062,Z1132,Z1132⟩,⟨Z1852,Z6256,Z1852,Z1852⟩,⟨(R u49 Z2590 49),(R Z6868 u64 64),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z483,Z4136,(R Z7687 u64 64),Z483⟩,⟨Z1307,Z5262,Z1307,Z1307⟩,⟨Z2133,(R Z6398 u64 64),Z2133,Z2133⟩,⟨(R u62 Z2953 62),Z7083,(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨Z585,Z4350,Z585,Z585⟩,⟨(R u93 Z1487 93),Z5653,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2249,Z6546,Z2249,Z2249⟩,⟨Z3335,(R Z7319 u64 64),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3649,(R (R Z7463 u16 16) u80 80),(R u65 Z62 65)⟩,⟨(R u84 Z968 84),Z4915,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R u102 Z1757 102),Z6124,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u49 Z2497 49),(R Z6778 u64 64),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R u102 Z293 102),Z3875,(R Z7566 u64 64),(R u102 Z293 102)⟩,⟨Z1155,Z5105,Z1155,Z1155⟩,⟨Z1870,(R (R Z6301 u16 16) u80 80),Z1870,Z1870⟩,⟨(R u124 (R u84 Z2669 84) 124),(R (R Z6933 u16 16) u80 80),(R u124 (R u84 Z2669 84) 124),(R u124 (R u84 Z2669 84) 124)⟩⟩,⟨⟨Z506,Z4168,Z7736,Z506⟩,⟨Z1353,Z5433,Z1353,Z1353⟩,⟨Z2174,Z6436,Z2174,Z2174⟩,⟨(R u124 Z3028 124),(R Z7157 u64 64),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4404,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1503 29),Z5926,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u124 Z2280 124),Z6588,(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨Z3427,(R Z7397 u64 64),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3719,(R (R (R Z7482 u16 16) u64 64) u80 80),(R u1 Z100 1)⟩,⟨(R (R u84 Z1036 84) u92 92),Z4959,(R (R u84 Z1036 84) u92 92),(R (R u84 Z1036 84) u92 92)⟩,⟨Z1818,(R Z6168 u64 64),Z1818,Z1818⟩,⟨(R u113 Z2519 113),Z6809,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u8 Z354 8),Z4054,(R Z7637 u92 92),(R u8 Z354 8)⟩,⟨Z1194,Z5142,Z1194,Z1194⟩,⟨(R u102 (R Z1975 u101 101) 102),(R (R Z6325 u16 16) u80 80),(R u102 (R Z1975 u101 101) 102),(R u102 (R Z1975 u101 101) 102)⟩,⟨Z2787,Z6974,Z2787,Z2787⟩⟩,⟨⟨Z539,Z4211,Z7776,Z539⟩,⟨Z1381,Z5509,Z1381,Z1381⟩,⟨Z2198,Z6474,Z2198,Z2198⟩,⟨(R u124 (R Z3100 u92 92) 124),(R (R Z7200 u16 16) u80 80),(R u124 (R Z3100 u92 92) 124),(R u124 (R Z3100 u92 92) 124)⟩⟩,⟨⟨(R Z745 u16 16),Z4470,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1555 29),(R Z5988 u92 92),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2320 109),Z6630,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3488,(R (R Z7413 u16 16) u80 80),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3570,(R (R (R Z7434 u16 16) u80 80) u92 92),(R u1 Z16 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4531,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1630 u16 16) u64 64),(R (R Z6042 u16 16) u80 80),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u109 Z2412 109),Z6704,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R u8 Z159 8),Z3771,(R Z7515 u92 92),(R u8 Z159 8)⟩,⟨Z1107,Z5005,Z1107,Z1107⟩,⟨Z1838,Z6220,Z1838,Z1838⟩,⟨(R u113 Z2557 113),Z6849,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u65 Z447 65),Z4095,(R Z7666 u64 64),(R u65 Z447 65)⟩,⟨(R u84 Z1232 84),Z5228,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨(R u56 (R u8 Z2050 8) 56),Z6362,(R u56 (R u8 Z2050 8) 56),(R u56 (R u8 Z2050 8) 56)⟩,⟨(R (R u56 Z2866 56) u64 64),(R (R (R Z7071 u16 16) u80 80) u92 92),(R (R u56 Z2866 56) u64 64),(R (R u56 Z2866 56) u64 64)⟩⟩,⟨⟨Z563,Z4322,Z563,Z563⟩,⟨(R (R Z1439 u20 20) u60 60),Z5588,(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨Z2235,(R Z6526 u92 92),Z2235,Z2235⟩,⟨Z3318,(R (R Z7305 u16 16) u80 80),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3617,(R (R Z7451 u16 16) u80 80),(R u65 Z34 65)⟩,⟨Z927,Z4652,Z927,Z927⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6092,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2478,(R Z6753 u92 92),Z2478,Z2478⟩⟩,⟨⟨Z247,Z3848,(R Z7538 u64 64),Z247⟩,⟨Z1136,Z5068,Z1136,Z1136⟩,⟨Z1856,Z6272,Z1856,Z1856⟩,⟨(R u113 Z2604 113),(R Z6880 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z491,Z4143,(R (R Z7704 u64 64) u92 92),Z491⟩,⟨Z1316,Z5272,Z1316,Z1316⟩,⟨Z2151,(R Z6406 u92 92),Z2151,Z2151⟩,⟨(R u124 Z2975 124),Z7088,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z593,Z4374,Z593,Z593⟩,⟨(R u93 Z1491 93),Z5667,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2257,Z6556,Z2257,Z2257⟩,⟨Z3352,(R Z7332 u92 92),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3656,(R (R Z7468 u16 16) u80 80),(R u65 Z66 65)⟩,⟨Z980,Z4924,Z980,Z980⟩,⟨Z1785,Z6134,Z1785,Z1785⟩,⟨(R u113 Z2507 113),(R (R (R Z6782 u16 16) u80 80) u92 92),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u8 Z305 8),Z3879,(R Z7585 u92 92),(R u8 Z305 8)⟩,⟨Z1167,Z5116,Z1167,Z1167⟩,⟨(R u102 Z1963 102),(R (R (R Z6308 u16 16) u80 80) u92 92),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u49 Z2687 49),(R (R Z6937 u16 16) u80 80),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z510,Z4193,Z7742,Z510⟩,⟨(R Z1357 u92 92),Z5443,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨Z2178,(R Z6448 u64 64),Z2178,Z2178⟩,⟨(R u124 Z3035 124),Z7174,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z671,Z4427,Z671,Z671⟩,⟨(R u62 (R u29 Z1507 29) 62),Z5962,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u124 Z2285 124),Z6602,(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨Z3451,(R (R Z7401 u16 16) u80 80),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3733,(R (R (R Z7487 u16 16) u64 64) u80 80),(R u1 Z104 1)⟩,⟨(R (R u84 Z1041 84) u92 92),Z4967,(R (R u84 Z1041 84) u92 92),(R (R u84 Z1041 84) u92 92)⟩,⟨Z1822,(R (R Z6174 u16 16) u80 80),Z1822,Z1822⟩,⟨(R u49 Z2524 49),Z6825,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u8 Z360 8),Z4063,(R (R Z7642 u64 64) u92 92),(R u8 Z360 8)⟩,⟨Z1198,Z5152,Z1198,Z1198⟩,⟨(R u103 Z2011 103),(R (R Z6332 u16 16) u80 80),(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u103 Z2829 103),(R Z6981 u64 64),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z544,Z4216,(R Z7795 u64 64),Z544⟩,⟨Z1400,Z5515,Z1400,Z1400⟩,⟨Z2210,Z6481,Z2210,Z2210⟩,⟨(R u124 (R Z3104 u92 92) 124),(R Z7216 u92 92),(R u124 (R Z3104 u92 92) 124),(R u124 (R Z3104 u92 92) 124)⟩⟩,⟨⟨Z750,Z4475,Z750,Z750⟩,⟨(R u29 Z1565 29),Z5996,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 (R Z2328 u101 101) 109),Z6644,(R u109 (R Z2328 u101 101) 109),(R u109 (R Z2328 u101 101) 109)⟩,⟨Z3496,(R (R Z7418 u16 16) u80 80),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3581,(R (R (R Z7438 u16 16) u80 80) u92 92),(R u65 Z21 65)⟩,⟨(R Z904 u20 20),Z4535,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1647,Z6052,Z1647,Z1647⟩,⟨Z2435,Z6713,Z2435,Z2435⟩⟩,⟨⟨(R u84 Z177 84),Z3794,(R Z7519 u92 92),(R u84 Z177 84)⟩,⟨Z1116,Z5015,Z1116,Z1116⟩,⟨Z1844,(R (R Z6233 u16 16) u80 80),Z1844,Z1844⟩,⟨(R u49 Z2576 49),(R Z6855 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z465,Z4104,Z7673,Z465⟩,⟨(R u29 Z1255 29),Z5237,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2083,Z6374,Z2083,Z2083⟩,⟨(R u113 Z2921 113),(R (R Z7075 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z568,Z4331,Z568,Z568⟩,⟨(R u29 Z1473 29),Z5601,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2239,Z6533,Z2239,Z2239⟩,⟨Z3323,Z7310,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3632,(R (R Z7455 u16 16) u80 80),(R u1 Z38 1)⟩,⟨Z953,Z4675,Z953,Z953⟩,⟨(R Z1735 u38 38),Z6108,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R Z2485 u80 80),Z6761,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨(R u8 Z261 8),Z3854,Z7550,(R u8 Z261 8)⟩,⟨Z1143,Z5091,Z1143,Z1143⟩,⟨Z1860,Z6288,Z1860,Z1860⟩,⟨(R u113 Z2614 113),Z6889,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z498,Z4148,(R Z7719 u92 92),Z498⟩,⟨Z1323,Z5418,Z1323,Z1323⟩,⟨(R Z2158 u46 46),Z6414,(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u124 Z2988 124),Z7093,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R (R Z612 u80 80) u92 92),Z4382,(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨(R u93 Z1495 93),Z5711,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2269,Z6570,Z2269,Z2269⟩,⟨Z3373,Z7354,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3670,(R (R Z7472 u16 16) u80 80),(R u65 Z70 65)⟩,⟨(R u84 Z1019 84),Z4930,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1789,Z6144,Z1789,Z1789⟩,⟨(R u113 Z2511 113),(R (R Z6786 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z340,Z3883,(R Z7604 u64 64),Z340⟩,⟨Z1172,Z5122,Z1172,Z1172⟩,⟨(R u102 Z1967 102),(R (R Z6313 u16 16) u80 80),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R Z2731 u101 101),(R (R Z6941 u16 16) u80 80),(R Z2731 u101 101),(R Z2731 u101 101)⟩⟩,⟨⟨Z518,Z4197,Z7749,Z518⟩,⟨Z1363,Z5454,Z1363,Z1363⟩,⟨Z2183,Z6458,Z2183,Z2183⟩,⟨(R u124 Z3081 124),(R (R Z7190 u16 16) u80 80),(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩,⟨⟨Z714,Z4432,Z714,Z714⟩,⟨(R u93 Z1527 93),(R (R Z5970 u16 16) u80 80),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2302 45),Z6612,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3456,(R (R Z7405 u16 16) u80 80),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3741,Z7492,(R u65 Z118 65)⟩,⟨(R u29 Z1056 29),Z4973,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1826,Z6184,Z1826,Z1826⟩,⟨(R u49 Z2529 49),(R Z6831 u92 92),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u8 Z369 8),Z4067,Z7646,(R u8 Z369 8)⟩,⟨Z1203,Z5208,Z1203,Z1203⟩,⟨(R u103 Z2021 103),(R (R Z6340 u16 16) u80 80),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u56 Z2843 56),(R Z7021 u64 64),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z548,Z4230,Z7803,Z548⟩,⟨(R Z1408 u92 92),Z5525,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨Z2217,(R Z6492 u64 64),Z2217,Z2217⟩,⟨(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64),(R Z7246 u92 92),(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨(R Z771 u80 80),Z4490,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u63 (R u29 Z1569 29) 63),Z6006,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u109 (R u102 Z2360 102) 109),Z6656,(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩,⟨Z3505,(R (R (R Z7422 u16 16) u64 64) u80 80),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3591,(R (R (R Z7442 u16 16) u80 80) u92 92),(R u65 Z25 65)⟩,⟨Z908,Z4564,Z908,Z908⟩,⟨(R Z1656 u80 80),Z6068,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),Z6729,(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩⟩,⟨⟨(R u84 Z187 84),Z3823,Z7524,(R u84 Z187 84)⟩,⟨Z1121,Z5058,Z1121,Z1121⟩,⟨Z1848,Z6240,Z1848,Z1848⟩,⟨(R u49 Z2586 49),(R Z6862 u64 64),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z472,Z4130,(R Z7681 u64 64),Z472⟩,⟨(R u93 Z1292 93),Z5248,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2115 109),Z6384,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u113 Z2939 113),(R (R Z7079 u16 16) u80 80),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z575,Z4345,Z575,Z575⟩,⟨(R (R u29 Z1483 29) u61 61),Z5611,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨Z2243,Z6540,Z2243,Z2243⟩,⟨Z3327,Z7315,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3641,(R (R Z7459 u16 16) u80 80),(R u1 Z42 1)⟩,⟨(R Z959 u20 20),Z4909,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u102 Z1750 102),Z6116,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u49 Z2492 49),Z6769,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u102 Z283 102),Z3866,(R Z7556 u64 64),(R u102 Z283 102)⟩,⟨Z1147,Z5097,Z1147,Z1147⟩,⟨Z1866,(R (R Z6294 u16 16) u80 80),Z1866,Z1866⟩,⟨Z2626,(R (R Z6917 u16 16) u80 80),Z2626,Z2626⟩⟩,⟨⟨Z502,Z4162,(R (R Z7731 u64 64) u92 92),Z502⟩,⟨Z1341,Z5425,Z1341,Z1341⟩,⟨Z2165,Z6424,Z2165,Z2165⟩,⟨(R u63 Z3012 63),Z7110,(R u63 Z3012 63),(R u63 Z3012 63)⟩⟩,⟨⟨(R (R Z616 u80 80) u92 92),Z4397,(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨(R u93 Z1499 93),Z5738,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u124 Z2274 124),Z6576,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z3395,Z7371,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3710,(R (R (R Z7478 u16 16) u64 64) u80 80),(R u1 Z90 1)⟩,⟨(R u84 Z1027 84),Z4953,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1800,Z6156,Z1800,Z1800⟩,⟨(R u113 Z2515 113),(R (R Z6790 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u103 Z344 103),Z3919,(R Z7631 u64 64),(R u103 Z344 103)⟩,⟨Z1181,Z5132,Z1181,Z1181⟩,⟨(R u102 (R Z1971 u101 101) 102),(R (R Z6320 u16 16) u80 80),(R u102 (R Z1971 u101 101) 102),(R u102 (R Z1971 u101 101) 102)⟩,⟨(R u62 (R u56 Z2749 56) 62),(R Z6948 u92 92),(R u62 (R u56 Z2749 56) 62),(R u62 (R u56 Z2749 56) 62)⟩⟩,⟨⟨Z525,Z4206,(R Z7767 u64 64),Z525⟩,⟨Z1370,Z5466,Z1370,Z1370⟩,⟨Z2187,Z6468,Z2187,Z2187⟩,⟨(R u124 Z3089 124),(R (R Z7194 u16 16) u80 80),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R Z720 u80 80),Z4447,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1532 93),Z5978,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2314 109),Z6622,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3463,(R (R Z7409 u16 16) u80 80),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3760,Z7498,(R u65 Z128 65)⟩,⟨(R u93 Z1076 93),Z4984,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1830,(R Z6192 u92 92),Z1830,Z1830⟩,⟨(R u113 Z2549 113),Z6840,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R (R u8 Z377 8) u16 16),Z4075,Z7654,(R (R u8 Z377 8) u16 16)⟩,⟨(R u56 Z1210 56),Z5212,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R u103 (R Z2025 u101 101) 103),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u103 (R Z2025 u101 101) 103),(R u103 (R Z2025 u101 101) 103)⟩,⟨(R u56 Z2850 56),Z7039,(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨Z555,Z4236,Z7808,Z555⟩,⟨Z1412,Z5535,Z1412,Z1412⟩,⟨Z2222,(R Z6502 u92 92),Z2222,Z2222⟩,⟨(R u62 (R (R Z3183 u46 46) u61 61) 62),(R (R Z7294 u16 16) u80 80),(R u62 (R (R Z3183 u46 46) u61 61) 62),(R u62 (R (R Z3183 u46 46) u61 61) 62)⟩⟩,⟨⟨Z776,Z4514,Z776,Z776⟩,⟨(R u93 Z1590 93),Z6016,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2383 45),(R Z6672 u64 64),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3527,(R (R Z7426 u16 16) u80 80),Z3527,Z3527⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3540,(R (R Z7431 u16 16) u80 80),(R u1 Z10 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4528,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1627 u16 16),(R Z6028 u64 64),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u63 (R u45 Z2398 45) 63),Z6692,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩⟩,⟨⟨(R u8 Z146 8),Z3765,(R Z7511 u64 64),(R u8 Z146 8)⟩,⟨Z1095,Z4996,Z1095,Z1095⟩,⟨Z1835,Z6208,Z1835,Z1835⟩,⟨(R u113 Z2554 113),Z6846,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4083,Z7662,(R u65 Z440 65)⟩,⟨(R u56 (R u8 Z1221 8) 56),Z5223,(R u56 (R u8 Z1221 8) 56),(R u56 (R u8 Z1221 8) 56)⟩,⟨(R u56 Z2047 56),Z6356,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R (R u56 Z2861 56) u64 64),(R (R Z7068 u16 16) u80 80),(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨Z560,Z4318,(R Z7842 u64 64),Z560⟩,⟨(R (R Z1435 u20 20) u60 60),Z5567,(R (R Z1435 u20 20) u60 60),(R (R Z1435 u20 20) u60 60)⟩,⟨Z2230,(R Z6520 u92 92),Z2230,Z2230⟩,⟨(R u63 (R Z3237 u61 61) 63),(R (R Z7299 u16 16) u80 80),(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3614,(R (R Z7447 u16 16) u80 80),(R u65 Z30 65)⟩,⟨(R u84 Z924 84),Z4572,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6082,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2472,(R Z6747 u64 64),Z2472,Z2472⟩⟩,⟨⟨(R u65 Z221 65),Z3842,Z7532,(R u65 Z221 65)⟩,⟨Z1133,Z5063,Z1133,Z1133⟩,⟨Z1853,Z6260,Z1853,Z1853⟩,⟨(R u49 Z2591 49),Z6872,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z486,Z4138,(R Z7689 u92 92),Z486⟩,⟨Z1309,Z5263,Z1309,Z1309⟩,⟨Z2136,(R Z6400 u64 64),Z2136,Z2136⟩,⟨(R u62 Z2964 62),(R Z7084 u92 92),(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨(R Z587 u16 16),Z4351,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u93 Z1488 93),Z5656,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2251,Z6548,Z2251,Z2251⟩,⟨Z3337,Z7320,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3651,(R (R Z7464 u16 16) u80 80),(R u65 Z63 65)⟩,⟨(R u84 Z970 84),Z4916,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1762,(R Z6128 u92 92),Z1762,Z1762⟩,⟨(R u49 Z2502 49),(R (R Z6779 u16 16) u80 80),(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨(R Z294 u72 72),Z3876,(R Z7567 u92 92),(R Z294 u72 72)⟩,⟨Z1158,Z5108,Z1158,Z1158⟩,⟨(R (R Z1894 u38 38) u39 39),(R (R Z6302 u16 16) u80 80),(R (R Z1894 u38 38) u39 39),(R (R Z1894 u38 38) u39 39)⟩,⟨(R u124 (R u84 Z2674 84) 124),(R (R Z6934 u16 16) u80 80),(R u124 (R u84 Z2674 84) 124),(R u124 (R u84 Z2674 84) 124)⟩⟩,⟨⟨Z507,Z4170,Z7738,Z507⟩,⟨(R Z1354 u92 92),Z5436,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨Z2175,Z6440,Z2175,Z2175⟩,⟨(R u124 Z3029 124),(R Z7169 u64 64),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4422,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u62 (R u29 Z1504 29) 62),Z5954,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u124 Z2282 124),Z6592,(R u124 Z2282 124),(R u124 Z2282 124)⟩,⟨Z3430,(R (R Z7398 u16 16) u80 80),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3722,(R (R Z7484 u16 16) u80 80),(R u1 Z101 1)⟩,⟨(R (R u84 Z1037 84) u92 92),Z4960,(R (R u84 Z1037 84) u92 92),(R (R u84 Z1037 84) u92 92)⟩,⟨Z1819,Z6170,Z1819,Z1819⟩,⟨(R u113 Z2521 113),(R Z6817 u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u8 Z356 8),Z4055,(R Z7638 u92 92),(R u8 Z356 8)⟩,⟨Z1195,Z5143,Z1195,Z1195⟩,⟨(R u103 Z2008 103),(R (R Z6326 u16 16) u80 80),(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u63 (R u56 Z2789 56) 63),Z6977,(R u63 (R u56 Z2789 56) 63),(R u63 (R u56 Z2789 56) 63)⟩⟩,⟨⟨Z541,Z4212,Z7777,Z541⟩,⟨Z1382,Z5510,Z1382,Z1382⟩,⟨Z2199,Z6476,Z2199,Z2199⟩,⟨(R u124 (R Z3101 u92 92) 124),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u124 (R Z3101 u92 92) 124),(R u124 (R Z3101 u92 92) 124)⟩⟩,⟨⟨(R Z746 u16 16),Z4471,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1556 29),Z5990,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2321 109),Z6632,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3489,(R (R Z7414 u16 16) u80 80),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3572,(R (R (R Z7435 u16 16) u80 80) u92 92),(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4532,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1631 u16 16) u64 64),(R (R Z6044 u16 16) u80 80),(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z6706 u64 64),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨(R Z165 u20 20),Z3773,(R Z7516 u92 92),(R Z165 u20 20)⟩,⟨Z1108,Z5006,Z1108,Z1108⟩,⟨Z1839,Z6224,Z1839,Z1839⟩,⟨(R u113 Z2558 113),Z6850,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z455,Z4098,Z7667,Z455⟩,⟨(R u84 Z1238 84),Z5229,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R u103 (R u102 Z2057 102) 103),Z6364,(R u103 (R u102 Z2057 102) 103),(R u103 (R u102 Z2057 102) 103)⟩,⟨Z2893,(R (R Z7072 u16 16) u80 80),Z2893,Z2893⟩⟩,⟨⟨Z564,Z4326,Z564,Z564⟩,⟨(R u29 Z1468 29),Z5592,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2236,(R Z6528 u92 92),Z2236,Z2236⟩,⟨Z3319,(R (R (R Z7306 u16 16) u64 64) u80 80),Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z35,Z3618,(R (R (R Z7452 u16 16) u64 64) u80 80),Z35⟩,⟨Z929,Z4654,Z929,Z929⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6096,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2482,Z6754,Z2482,Z2482⟩⟩,⟨⟨(R u8 Z249 8),Z3849,Z7546,(R u8 Z249 8)⟩,⟨Z1139,Z5088,Z1139,Z1139⟩,⟨Z1857,Z6276,Z1857,Z1857⟩,⟨(R u113 Z2605 113),(R Z6882 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z492,Z4144,(R Z7706 u92 92),Z492⟩,⟨Z1317,Z5292,Z1317,Z1317⟩,⟨Z2152,(R Z6408 u92 92),Z2152,Z2152⟩,⟨(R u124 Z2976 124),Z7089,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z595,Z4378,Z595,Z595⟩,⟨(R u93 Z1492 93),Z5688,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2260,Z6560,Z2260,Z2260⟩,⟨Z3355,Z7338,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3660,(R (R Z7469 u16 16) u80 80),(R u65 Z67 65)⟩,⟨Z988,Z4925,Z988,Z988⟩,⟨(R Z1786 u39 39),Z6138,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2508 113),(R (R Z6783 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u8 Z306 8),Z3880,(R Z7586 u92 92),(R u8 Z306 8)⟩,⟨Z1169,Z5117,Z1169,Z1169⟩,⟨(R u102 Z1964 102),(R (R Z6309 u16 16) u80 80),(R u102 Z1964 102),(R u102 Z1964 102)⟩,⟨(R u49 Z2688 49),(R (R Z6938 u16 16) u80 80),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z511,Z4194,Z7746,Z511⟩,⟨(R Z1359 u92 92),Z5447,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨Z2179,(R Z6452 u92 92),Z2179,Z2179⟩,⟨(R Z3051 u127 127),(R Z7177 u92 92),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨(R (R Z694 u16 16) u46 46),Z4428,(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,⟨(R u29 Z1508 29),Z5964,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u124 Z2287 124),Z6604,(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨Z3452,(R (R Z7402 u16 16) u80 80),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3735,(R (R (R Z7488 u16 16) u64 64) u80 80),(R u65 Z115 65)⟩,⟨Z1042,Z4968,Z1042,Z1042⟩,⟨Z1823,(R (R Z6176 u16 16) u80 80),Z1823,Z1823⟩,⟨(R u49 Z2525 49),Z6826,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u8 Z363 8),Z4064,Z7643,(R u8 Z363 8)⟩,⟨Z1199,Z5172,Z1199,Z1199⟩,⟨(R u103 Z2012 103),(R (R Z6334 u16 16) u80 80),(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u103 Z2832 103),(R Z6988 u92 92),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z545,Z4226,(R Z7796 u64 64),Z545⟩,⟨Z1402,Z5516,Z1402,Z1402⟩,⟨Z2211,Z6484,Z2211,Z2211⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7229,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z767,Z4476,Z767,Z767⟩,⟨(R u63 (R u29 Z1566 29) 63),Z5998,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u109 Z2356 109),Z6648,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3498,(R (R Z7419 u16 16) u80 80),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3582,(R (R (R Z7439 u16 16) u80 80) u92 92),(R u65 Z22 65)⟩,⟨(R Z905 u20 20),Z4536,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R (R Z1653 u80 80) u92 92),Z6054,(R (R Z1653 u80 80) u92 92),(R (R Z1653 u80 80) u92 92)⟩,⟨(R (R Z2456 u46 46) u64 64),(R (R Z6716 u16 16) u80 80),(R (R Z2456 u46 46) u64 64),(R (R Z2456 u46 46) u64 64)⟩⟩,⟨⟨(R u84 Z181 84),Z3797,(R Z7520 u92 92),(R u84 Z181 84)⟩,⟨Z1117,Z5016,Z1117,Z1117⟩,⟨Z1845,(R (R Z6234 u16 16) u80 80),Z1845,Z1845⟩,⟨(R u49 Z2577 49),Z6856,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z466,Z4122,Z7674,Z466⟩,⟨(R u93 Z1281 93),Z5241,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u45 Z2084 45),Z6376,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u113 Z2927 113),(R (R Z7076 u16 16) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z569,Z4332,Z569,Z569⟩,⟨(R u29 Z1474 29),Z5602,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2240,Z6534,Z2240,Z2240⟩,⟨Z3324,Z7311,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3633,(R (R Z7456 u16 16) u80 80),(R u1 Z39 1)⟩,⟨Z954,Z4904,Z954,Z954⟩,⟨Z1736,(R (R Z6110 u16 16) u80 80),Z1736,Z1736⟩,⟨(R Z2486 u80 80),(R Z6763 u64 64),(R Z2486 u80 80),(R Z2486 u80 80)⟩⟩,⟨⟨(R Z272 u38 38),Z3855,(R Z7551 u64 64),(R Z272 u38 38)⟩,⟨Z1144,Z5092,Z1144,Z1144⟩,⟨Z1861,(R Z6290 u64 64),Z1861,Z1861⟩,⟨(R u113 Z2615 113),Z6893,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z499,Z4150,(R (R Z7722 u64 64) u92 92),Z499⟩,⟨Z1327,Z5419,Z1327,Z1327⟩,⟨(R Z2159 u46 46),Z6416,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R Z2997 u126 126),(R Z7094 u64 64),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R Z613 u80 80),Z4384,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1496 93),Z5712,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2270,Z6572,Z2270,Z2270⟩,⟨Z3392,Z7356,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3703,(R (R (R Z7473 u16 16) u64 64) u80 80),(R u65 Z71 65)⟩,⟨(R u84 Z1021 84),Z4931,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R Z1791 u39 39),Z6148,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2512 113),(R (R Z6787 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u103 Z341 103),Z3884,(R Z7611 u64 64),(R u103 Z341 103)⟩,⟨Z1173,Z5127,Z1173,Z1173⟩,⟨(R u102 Z1968 102),(R (R Z6314 u16 16) u80 80),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z2734,(R (R Z6943 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨Z519,Z4198,Z7751,Z519⟩,⟨Z1365,Z5457,Z1365,Z1365⟩,⟨Z2184,Z6460,Z2184,Z2184⟩,⟨(R u124 Z3083 124),(R (R (R Z7191 u16 16) u80 80) u92 92),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z715,Z4442,Z715,Z715⟩,⟨(R u93 Z1528 93),(R (R Z5972 u16 16) u80 80),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2305 45),Z6614,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3458,(R (R Z7406 u16 16) u80 80),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3756,Z7494,(R u65 Z125 65)⟩,⟨(R u29 Z1057 29),Z4974,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1827,Z6185,Z1827,Z1827⟩,⟨(R u49 Z2530 49),(R Z6833 u92 92),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u8 Z372 8),Z4070,Z7647,(R u8 Z372 8)⟩,⟨(R u8 Z1204 8),Z5209,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u103 Z2022 103),(R (R Z6342 u16 16) u80 80),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u56 Z2844 56),(R Z7030 u64 64),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨Z550,Z4231,Z7804,Z550⟩,⟨(R Z1409 u92 92),Z5526,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨Z2218,(R Z6494 u92 92),Z2218,Z2218⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),(R Z7271 u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩,⟨⟨(R Z772 u80 80),Z4492,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1580 93),Z6008,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2362 109),Z6660,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3506,(R (R (R Z7423 u16 16) u80 80) u92 92),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3594,(R (R (R (R Z7443 u16 16) u64 64) u80 80) u92 92),(R u65 Z26 65)⟩,⟨(R u84 Z920 84),Z4566,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R (R Z1657 u80 80) u92 92),Z6070,(R (R Z1657 u80 80) u92 92),(R (R Z1657 u80 80) u92 92)⟩,⟨(R (R (R Z2461 u16 16) u46 46) u64 64),(R Z6730 u64 64),(R (R (R Z2461 u16 16) u46 46) u64 64),(R (R (R Z2461 u16 16) u46 46) u64 64)⟩⟩,⟨⟨(R Z189 u72 72),Z3826,Z7525,(R Z189 u72 72)⟩,⟨Z1122,Z5059,Z1122,Z1122⟩,⟨Z1849,Z6244,Z1849,Z1849⟩,⟨(R u49 Z2587 49),Z6863,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z475,Z4132,Z7682,Z475⟩,⟨(R u93 Z1293 93),Z5253,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2116 109),Z6388,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2942,(R (R Z7080 u16 16) u80 80),Z2942,Z2942⟩⟩,⟨⟨Z579,Z4346,Z579,Z579⟩,⟨(R u93 Z1484 93),Z5612,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2244,Z6541,Z2244,Z2244⟩,⟨Z3328,Z7316,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3642,(R (R (R Z7460 u16 16) u64 64) u80 80),(R u1 Z43 1)⟩,⟨(R Z960 u20 20),Z4910,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u102 Z1751 102),Z6118,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u49 Z2493 49),Z6770,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z290,Z3868,Z7558,Z290⟩,⟨Z1148,Z5102,Z1148,Z1148⟩,⟨Z1867,(R (R Z6296 u16 16) u80 80),Z1867,Z1867⟩,⟨Z2628,Z6918,Z2628,Z2628⟩⟩,⟨⟨Z503,Z4163,Z7733,Z503⟩,⟨Z1343,Z5426,Z1343,Z1343⟩,⟨Z2166,Z6428,Z2166,Z2166⟩,⟨(R u63 Z3017 63),(R Z7124 u92 92),(R u63 Z3017 63),(R u63 Z3017 63)⟩⟩,⟨⟨(R (R Z617 u80 80) u92 92),Z4398,(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨Z1500,Z5769,Z1500,Z1500⟩,⟨(R u124 Z2276 124),Z6578,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z3399,(R Z7376 u64 64),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3715,(R (R Z7479 u16 16) u80 80),(R u1 Z91 1)⟩,⟨(R u84 Z1028 84),Z4954,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨(R u103 Z1808 103),Z6160,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2516 113),(R (R Z6791 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u103 Z345 103),Z3923,(R Z7634 u92 92),(R u103 Z345 103)⟩,⟨Z1183,Z5133,Z1183,Z1183⟩,⟨(R u102 (R Z1972 u101 101) 102),(R (R Z6321 u16 16) u80 80),(R u102 (R Z1972 u101 101) 102),(R u102 (R Z1972 u101 101) 102)⟩,⟨(R u102 Z2770 102),Z6950,(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨Z531,Z4207,Z7769,Z531⟩,⟨Z1375,Z5468,Z1375,Z1375⟩,⟨Z2188,Z6470,Z2188,Z2188⟩,⟨(R u124 Z3090 124),(R (R Z7195 u16 16) u80 80),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨(R Z721 u80 80),Z4450,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1534 93),Z5980,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2316 109),Z6624,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3464,(R (R (R Z7410 u16 16) u64 64) u80 80),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3761,Z7499,(R u65 Z129 65)⟩,⟨(R u93 Z1077 93),Z4986,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1831,Z6196,Z1831,Z1831⟩,⟨(R u113 Z2550 113),Z6841,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),Z4078,Z7655,(R (R u8 Z378 8) u16 16)⟩,⟨(R u56 (R u8 Z1211 8) 56),Z5215,(R u56 (R u8 Z1211 8) 56),(R u56 (R u8 Z1211 8) 56)⟩,⟨(R u103 (R Z2026 u101 101) 103),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u103 (R Z2026 u101 101) 103),(R u103 (R Z2026 u101 101) 103)⟩,⟨(R u56 Z2852 56),Z7041,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z556,Z4313,(R Z7816 u64 64),Z556⟩,⟨Z1414,Z5536,Z1414,Z1414⟩,⟨Z2223,(R Z6504 u92 92),Z2223,Z2223⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R Z7295 u16 16) u80 80),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z830,Z4515,Z830,Z830⟩,⟨(R u93 Z1591 93),Z6018,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u63 (R u45 Z2385 45) 63),Z6673,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3528,(R (R Z7427 u16 16) u80 80),Z3528,Z3528⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38772 ok38772)
