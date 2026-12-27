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
private def s31517 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506557) (lf 1044953874765250640) (lf 57349)) (node (lf 1302559) (lf 1008922874427998292) (lf 1302559) (lf 1302559)) (node (lf 12819226783) (lf 1044920335231418382) (lf 12819226783) (lf 12819226783)) (node (lf 15906676933) (lf 1044953869933412360) (lf 15906676933) (lf 15906676933))) (node (node (lf 1188989884648439812) (lf 864774695835664408) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 3154485291) (lf 7822194192156302082076) (lf 3154485291) (lf 3154485291)) (node (lf 128106595131529) (lf 13154607172) (lf 128106595131529) (lf 128106595131529)) (node (lf 1657384043480219696) (lf 108861718052886) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 11745239183) (lf 900814488306286627) (lf 11745239183) (lf 11745239183)) (node (lf 11879702701) (lf 7822203208151649861676) (lf 11879702701) (lf 11879702701)) (node (lf 121510330671253) (lf 1130512369932877872) (lf 121510330671253) (lf 121510330671253)) (node (lf 3514795) (lf 13153894456) (lf 3514795) (lf 3514795))) (node (node (lf 1237015) (lf 1008923970718318659) (lf 1237015) (lf 1237015)) (node (lf 35737953558553) (lf 8265105231896812109908) (lf 35737953558553) (lf 35737953558553)) (node (lf 794719) (lf 1130533262801600592) (lf 794719) (lf 794719)) (node (lf 3440961) (lf 972886382169604132) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1335443) (lf 89620802043934) (lf 1335443) (lf 1335443)) (node (lf 417827) (lf 7822131139562495524888) (lf 417827) (lf 417827)) (node (lf 565315) (lf 85222083723284) (lf 565315) (lf 565315)) (node (lf 6912794663) (lf 972867688861040652) (lf 6912794663) (lf 6912794663))) (node (node (lf 110511187435657) (lf 783715955829489692) (lf 110511187435657) (lf 110511187435657)) (node (lf 59926672416781) (lf 7896026204447548293148) (lf 59926672416781) (lf 59926672416781)) (node (lf 15906611341) (lf 16846323828) (lf 15906611341) (lf 15906611341)) (node (lf 7986667575) (lf 9076536757075279380502) (lf 7986667575) (lf 7986667575))) (node (node (lf 114908697043081) (lf 878307492130979886) (lf 114908697043081) (lf 114908697043081)) (node (lf 12148170899) (lf 8265042159511796252716) (lf 12148170899) (lf 12148170899)) (node (lf 119311441649815) (lf 108862053597240) (lf 119311441649815) (lf 119311441649815)) (node (lf 3277079) (lf 14497136710) (lf 3277079) (lf 3277079))) (node (node (lf 118207768879239) (lf 810733704497758236) (lf 118207768879239) (lf 118207768879239)) (node (lf 1548459) (lf 1130512367248523272) (lf 1548459) (lf 1548459)) (node (lf 23623114832) (lf 140754334580840) (lf 23623114832) (lf 23623114832)) (node (lf 3342663) (lf 118759067418672) (lf 3342663) (lf 3342663)))) (node (node (node (lf 11074084997) (lf 105562780491840) (lf 11074084997) (lf 11074084997)) (node (lf 15369281669) (lf 7895990173451506008088) (lf 15369281669) (lf 15369281669)) (node (lf 12027736542807803314182) (lf 10066550806) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1908937) (lf 8560027918612425900046) (lf 1908937) (lf 1908937))) (node (node (lf 1206988891270258692) (lf 1008895937198424092) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 1433647) (lf 7822194193255813709854) (lf 1433647) (lf 1433647)) (node (lf 130856783577230) (lf 1044925283906158628) (lf 130856783577230) (lf 130856783577230)) (node (lf 16443580633) (lf 1153052356557783062) (lf 16443580633) (lf 16443580633))) (node (node (lf 29139004465171) (lf 963869287243235380) (lf 29139004465171) (lf 29139004465171)) (node (lf 103915996881045) (lf 8265006131814288850990) (lf 103915996881045) (lf 103915996881045)) (node (lf 14564384969) (lf 1130512371275055172) (lf 14564384969) (lf 14564384969)) (node (lf 3195173) (lf 17181769832) (lf 3195173) (lf 3195173))) (node (node (lf 13745439023113) (lf 783720902826508332) (lf 13745439023113) (lf 13745439023113)) (node (lf 4362575917) (lf 747682759690207244) (lf 4362575917) (lf 4362575917)) (node (lf 942183) (lf 107761266884616) (lf 942183) (lf 942183)) (node (lf 3408225) (lf 1153051258790969392) (lf 3408225) (lf 3408225)))) (node (node (node (lf 2617434119) (lf 702645109250031640) (lf 2617434119) (lf 2617434119)) (node (lf 8486322024707295297670) (lf 8265096191712208519192) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535120437257) (lf 1130531059885998102) (lf 44535120437257) (lf 44535120437257)) (node (lf 909359) (lf 134150351650836) (lf 909359) (lf 909359))) (node (node (lf 11611119757) (lf 954870333990141982) (lf 11611119757) (lf 11611119757)) (node (lf 131404458762415) (lf 7379517371482252951582) (lf 131404458762415) (lf 131404458762415)) (node (lf 16309199059) (lf 118758397141030) (lf 16309199059) (lf 16309199059)) (node (lf 210014103650366) (lf 107763280150566) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 86321931657349) (lf 954868685058244672) (lf 86321931657349) (lf 86321931657349)) (node (lf 65424633258007) (lf 8265105214304626065460) (lf 65424633258007) (lf 65424633258007)) (node (lf 2056413) (lf 118760544624710) (lf 2056413) (lf 2056413)) (node (lf 3408175) (lf 9076545771971115532324) (lf 3408175) (lf 3408175))) (node (node (lf 253979) (lf 864790094165835828) (lf 253979) (lf 253979)) (node (lf 1564735) (lf 10403037198) (lf 1564735) (lf 1564735)) (node (lf 8929278100447367282850) (lf 118756383064072) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3178869) (lf 140753863868472) (lf 3178869) (lf 3178869))))) (node (node (node (node (lf 1106053) (lf 3408255) (lf 9076843033735778336848) (lf 1106053)) (node (lf 86441664369572064459407374) (lf 6641530511643681980440) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1441187619047702584) (lf 1098963530759962638) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15369543845) (lf 6051207673089068548108) (lf 15369543845) (lf 15369543845))) (node (node (lf 84122371432583) (lf 954852741401444376) (lf 84122371432583) (lf 84122371432583)) (node (lf 11745468587) (lf 6715398554930970476572) (lf 11745468587) (lf 11745468587)) (node (lf 7969930299079227113608) (lf 16845946950) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 2007157) (lf 130851950936086) (lf 2007157) (lf 2007157))) (node (node (lf 96217938911367) (lf 963864884028997667) (lf 96217938911367) (lf 96217938911367)) (node (lf 11879702673) (lf 7379508371979579588652) (lf 11879702673) (lf 11879702673)) (node (lf 9003002018649834406036) (lf 138003206242352) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3227913) (lf 15838576696) (lf 3227913) (lf 3227913))) (node (node (lf 30238650327059) (lf 774702708455473176) (lf 30238650327059) (lf 30238650327059)) (node (lf 1405158271937331224) (lf 1130484879457419272) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 778271) (lf 1130538760359821392) (lf 778271) (lf 778271)) (node (lf 3547567) (lf 1044953871812460580) (lf 3547567) (lf 3547567)))) (node (node (node (lf 872488965) (lf 94568939913260) (lf 872488965) (lf 872488965)) (node (lf 1466531) (lf 6641602569237720039448) (lf 1466531) (lf 1466531)) (node (lf 1614019) (lf 1130512368053829652) (lf 1614019) (lf 1614019)) (node (lf 15638257831) (lf 96766553096206) (lf 15638257831) (lf 15638257831))) (node (node (lf 1138699) (lf 819744752848519196) (lf 1138699) (lf 1138699)) (node (lf 90673421238059478307651596) (lf 7896071240443822080028) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 129757137731724) (lf 2097307) (lf 129757137731724) (lf 129757137731724)) (node (lf 16577781975) (lf 792716001547780118) (lf 16577781975) (lf 16577781975))) (node (node (lf 7674638247921714299016) (lf 900827139535339566) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 16308920467) (lf 6715425586424339398702) (lf 16308920467) (lf 16308920467)) (node (lf 135804116066455) (lf 14496784440) (lf 135804116066455) (lf 135804116066455)) (node (lf 3375389) (lf 17181491270) (lf 3375389) (lf 3375389))) (node (node (lf 118209782145171) (lf 954848892573876252) (lf 118209782145171) (lf 118209782145171)) (node (lf 1564843) (lf 1130531058946473992) (lf 1564843) (lf 1564843)) (node (lf 123709890961617) (lf 1099009161364930670) (lf 123709890961617) (lf 123709890961617)) (node (lf 3424597) (lf 1153029268558086192) (lf 3424597) (lf 3424597)))) (node (node (node (lf 13221601413) (lf 116559172468820) (lf 13221601413) (lf 13221601413)) (node (lf 8412526040113556504708) (lf 7896017195049270280216) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 118210990497927) (lf 1130493676490096662) (lf 118210990497927) (lf 118210990497927)) (node (lf 1126030764565946538) (lf 1071934784022183950) (lf 1126030764565946538) (lf 1126030764565946538))) (node (node (lf 95118293049483) (lf 783715955963707422) (lf 95118293049483) (lf 95118293049483)) (node (lf 26941189316623) (lf 6715398556030482104350) (lf 26941189316623) (lf 26941189316623)) (node (lf 184724396580936) (lf 1130538757407031332) (lf 184724396580936) (lf 184724396580936)) (node (lf 140753999036632) (lf 107763145932836) (lf 140753999036632) (lf 140753999036632))) (node (node (lf 46731190542357) (lf 864791194952532022) (lf 46731190542357) (lf 46731190542357)) (node (lf 1098981675319574692) (lf 8265105211006091182126) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 14564368585) (lf 138003206406212) (lf 14564368585) (lf 14564368585)) (node (lf 3326245) (lf 135255903092846) (lf 3326245) (lf 3326245))) (node (node (lf 1261038683667218452) (lf 900814493138354220) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 4094074909) (lf 882790748511567884) (lf 4094074909) (lf 4094074909)) (node (lf 1892581) (lf 127552476479496) (lf 1892581) (lf 1892581)) (node (lf 3539297) (lf 1153056756349190192) (lf 3539297) (lf 3539297)))) (node (node (node (lf 10134560903) (lf 774702701744513048) (lf 10134560903) (lf 10134560903)) (node (lf 11879637129) (lf 6641539521041959993372) (lf 11879637129) (lf 11879637129)) (node (lf 119310502125765) (lf 1130537656955863062) (lf 119310502125765) (lf 119310502125765)) (node (lf 7449976937) (lf 7305649324896429572116) (lf 7449976937) (lf 7449976937))) (node (node (lf 25840603750407) (lf 1008893184392585246) (lf 25840603750407) (lf 25840603750407)) (node (lf 131403384938639) (lf 7822284265248361283614) (lf 131403384938639) (lf 131403384938639)) (node (lf 16309182611) (lf 1130533259983028262) (lf 16309182611) (lf 16309182611)) (node (lf 3162371) (lf 130853024677926) (lf 3162371) (lf 3162371))) (node (node (lf 117108257235077) (lf 963877535526600768) (lf 117108257235077) (lf 117108257235077)) (node (lf 93696104730989123407855638) (lf 7896107283534492270646) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1826971) (lf 1130533262130511942) (lf 1826971) (lf 1826971)) (node (lf 3408183) (lf 1153018272636338212) (lf 3408183) (lf 3408183))) (node (node (lf 1269899) (lf 1008905282241953844) (lf 1269899) (lf 1269899)) (node (lf 532543) (lf 1130494775464869902) (lf 532543) (lf 532543)) (node (lf 7047258181) (lf 972885280778911752) (lf 7047258181) (lf 7047258181)) (node (lf 3162487) (lf 972891881875308612) (lf 3162487) (lf 3162487))))) (node (node (node (node (lf 1597573) (lf 98966985793588) (lf 1597573) (lf 1597573)) (node (lf 999886538786652302) (lf 7822122132363240767512) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 141300197744817) (lf 9932333076) (lf 141300197744817) (lf 141300197744817)) (node (lf 7986815079) (lf 108861046964236) (lf 7986815079) (lf 7986815079))) (node (node (lf 110511187370119) (lf 1008889885857439768) (lf 110511187370119) (lf 110511187370119)) (node (lf 15772016811) (lf 7895990175650529263644) (lf 15772016811) (lf 15772016811)) (node (lf 8560262142083443753096) (lf 1769627) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 13724904574675183108148) (lf 738672806019235862) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 6420178585566483398790) (lf 1008900880973979692) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 106114751766673) (lf 7822239236948668891180) (lf 106114751766673) (lf 106114751766673)) (node (lf 1761367) (lf 1130533260654116912) (lf 1761367) (lf 1761367)) (node (lf 3178765) (lf 2097208) (lf 3178765) (lf 3178765))) (node (node (lf 84023517546404981246148614) (lf 864774701003046936) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 499739) (lf 738675560167014408) (lf 499739) (lf 499739)) (node (lf 1827031) (lf 130856380489838) (lf 1827031) (lf 1827031)) (node (lf 3260741) (lf 9076861023945032040484) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1409392645) (lf 95668451541038) (lf 1409392645) (lf 1409392645)) (node (lf 10773348927599370608674) (lf 7822194189957278826520) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 11953940559313576148996) (lf 138003206012948) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16577781959) (lf 129751902421006) (lf 16577781959) (lf 16577781959))) (node (node (lf 9597722763) (lf 864780749122306076) (lf 9597722763) (lf 9597722763)) (node (lf 130304812884133) (lf 8265042150715703230492) (lf 130304812884133) (lf 130304812884133)) (node (lf 14027382927) (lf 792723704772952100) (lf 14027382927) (lf 14027382927)) (node (lf 17249001717) (lf 7674728322658879438870) (lf 17249001717) (lf 17249001717))) (node (node (lf 1204243) (lf 1008901980485607470) (lf 1204243) (lf 1204243)) (node (lf 64325255864371) (lf 8264952088618760306734) (lf 64325255864371) (lf 64325255864371)) (node (lf 9076770979996205891734) (lf 138004682096696) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3522845) (lf 135253889826896) (lf 3522845) (lf 3522845))) (node (node (lf 118209782145159) (lf 783713206245113886) (lf 118209782145159) (lf 118209782145159)) (node (lf 1466523) (lf 1130537656016338952) (lf 1466523) (lf 1466523)) (node (lf 9445746397716005191888) (lf 1130538762775740532) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3490135) (lf 8707800048277673082928) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1105927) (lf 117658684096598) (lf 1105927) (lf 1105927)) (node (lf 10847144907794593103878) (lf 7822239225953552613400) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1646665) (lf 137998776074262) (lf 1646665) (lf 1646665)) (node (lf 15906726061) (lf 90169885884436) (lf 15906726061) (lf 15906726061))) (node (node (lf 95117487743109) (lf 819741998096760862) (lf 95117487743109) (lf 95117487743109)) (node (lf 61026049810471) (lf 7895990176750040891422) (lf 61026049810471) (lf 61026049810471)) (node (lf 14027399313) (lf 91269867438118) (lf 14027399313) (lf 14027399313)) (node (lf 25502318700) (lf 127554355527716) (lf 25502318700) (lf 25502318700))) (node (node (lf 46732801187861) (lf 954863187500105782) (lf 46732801187861) (lf 46732801187861)) (node (lf 1098981675319459988) (lf 8264961099116549947444) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 15101272217) (lf 1071964473856475204) (lf 15101272217) (lf 15101272217)) (node (lf 3260711) (lf 17181884534) (lf 3260711) (lf 3260711))) (node (node (lf 119307280490633) (lf 810743600102408238) (lf 119307280490633) (lf 119307280490633)) (node (lf 499741) (lf 1044920335097200652) (lf 499741) (lf 499741)) (node (lf 1925351) (lf 7305658325498614562824) (lf 1925351) (lf 1925351)) (node (lf 3178857) (lf 118761215098936) (lf 3178857) (lf 3178857)))) (node (node (node (lf 11208351879) (lf 783709902542848024) (lf 11208351879) (lf 11208351879)) (node (lf 15637717129) (lf 7822131141761518780444) (lf 15637717129) (lf 15637717129)) (node (lf 128107132035271) (lf 16845668388) (lf 128107132035271) (lf 128107132035271)) (node (lf 7449944113) (lf 9076545763175022510100) (lf 7449944113) (lf 7449944113))) (node (node (lf 87420906365067) (lf 810742494416699427) (lf 87420906365067) (lf 87420906365067)) (node (lf 8781505959783715651726) (lf 8265042151815214858270) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1531287650685304900) (lf 1130537658029604902) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 3227907) (lf 107763951239216) (lf 3227907) (lf 3227907))) (node (node (lf 117110136348821) (lf 963880284506996808) (lf 117110136348821) (lf 117110136348821)) (node (lf 855784546461073558) (lf 7822320312737077985344) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 15101305045) (lf 1130537660177088582) (lf 15101305045) (lf 15101305045)) (node (lf 3211577) (lf 1044925280483213348) (lf 3211577) (lf 3211577))) (node (node (lf 1279055281468424212) (lf 1008906381753581622) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 4228243487) (lf 137998239203342) (lf 4228243487) (lf 4228243487)) (node (lf 7315693605) (lf 7674737322161552801800) (lf 7315693605) (lf 7315693605)) (node (lf 3449251) (lf 1044953873959944260) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1597575) (lf 107212585435160) (lf 1597575) (lf 1597575)) (node (lf 1335331) (lf 6641539518842936737816) (lf 1335331) (lf 1335331)) (node (lf 140750441922748) (lf 1130493676355878932) (lf 140750441922748) (lf 140750441922748)) (node (lf 7449927751) (lf 17181016076) (lf 7449927751) (lf 7449927751))) (node (node (lf 10268778629) (lf 711654507528044572) (lf 10268778629) (lf 10268778629)) (node (lf 24741897609229) (lf 7896017197248293535772) (lf 24741897609229) (lf 24741897609229)) (node (lf 15906513037) (lf 15838961772) (lf 15906513037) (lf 15906513037)) (node (lf 16443416757) (lf 8560027923010472411158) (lf 16443416757) (lf 16443416757))) (node (node (lf 97316511015049) (lf 819750800632234030) (lf 97316511015049) (lf 97316511015049)) (node (lf 3691421747) (lf 7822284272944942678060) (lf 3691421747) (lf 3691421747)) (node (lf 12617996332616565440534) (lf 1130538758212337712) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 3244303) (lf 127556503011396) (lf 3244303) (lf 3244303))) (node (node (lf 87421443301511) (lf 1008889889079164952) (lf 87421443301511) (lf 87421443301511)) (node (lf 417835) (lf 137997836550152) (lf 417835) (lf 417835)) (node (lf 193520556818512) (lf 1130533264412213352) (lf 193520556818512) (lf 193520556818512)) (node (lf 3211591) (lf 1153018272770555942) (lf 3211591) (lf 3211591)))) (node (node (node (lf 4630683653) (lf 98965710725172) (lf 4630683653) (lf 4630683653)) (node (lf 11611185285) (lf 6715398552731947221016) (lf 11611185285) (lf 11611185285)) (node (lf 13490495621) (lf 1130534358286712852) (lf 13490495621) (lf 13490495621)) (node (lf 1908841) (lf 738668407972724750) (lf 1908841) (lf 1908841))) (node (node (lf 24740957888523) (lf 954852741669879836) (lf 24740957888523) (lf 24740957888523)) (node (lf 8707655931444491223180) (lf 6641602572536254922782) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 16040648847) (lf 891802896575283236) (lf 16040648847) (lf 16040648847)) (node (lf 17249001689) (lf 8560226081394077073430) (lf 17249001689) (lf 17249001689))) (node (node (lf 14161207443) (lf 864790095440904244) (lf 14161207443) (lf 14161207443)) (node (lf 64325255864341) (lf 8264961095818015064110) (lf 64325255864341) (lf 64325255864341)) (node (lf 119311441764553) (lf 138005219033144) (lf 119311441764553) (lf 119311441764553)) (node (lf 3473695) (lf 16510550134) (lf 3473695) (lf 3473695))) (node (node (lf 7896026202252887867526) (lf 900806796556959774) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 2056347) (lf 698139315498287116) (lf 2056347) (lf 2056347)) (node (lf 1153045214564909264) (lf 7305586267904576503816) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3490139) (lf 8707908134668730171440) (lf 3490139) (lf 3490139)))) (node (node (node (lf 4764803079) (lf 123156242235488) (lf 4764803079) (lf 4764803079)) (node (lf 12282290311) (lf 7896071238244798824472) (lf 12282290311) (lf 12282290311)) (node (lf 57729796874311) (lf 936833944711200790) (lf 57729796874311) (lf 57729796874311)) (node (lf 909419) (lf 108861583835156) (lf 909419) (lf 909419))) (node (node (lf 11611021453) (lf 878307491057238046) (lf 11611021453) (lf 11611021453)) (node (lf 91277957943850287122169870) (lf 7822230222052832739358) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 15101206673) (lf 891803996086911014) (lf 15101206673) (lf 15101206673)) (node (lf 208914994790460) (lf 135250937036836) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 117108257235091) (lf 1008906383028650038) (lf 117108257235091) (lf 117108257235091)) (node (lf 31339772698647) (lf 8265006135112823734324) (lf 31339772698647) (lf 31339772698647)) (node (lf 778267) (lf 1130538759554515012) (lf 778267) (lf 778267)) (node (lf 3375405) (lf 972868789983297572) (lf 3375405) (lf 3375405))) (node (node (lf 972861642219094152) (lf 954858788178526254) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 12685058221) (lf 1130537656284774412) (lf 12685058221) (lf 12685058221)) (node (lf 1925315) (lf 8781442887394336833544) (lf 1925315) (lf 1925315)) (node (lf 3375473) (lf 1062977062656868408) (lf 3375473) (lf 3375473)))) (node (node (node (lf 13356032135) (lf 878300893584719896) (lf 13356032135) (lf 13356032135)) (node (lf 127554490237064) (lf 6641602571436743295004) (lf 127554490237064) (lf 127554490237064)) (node (lf 128106595147913) (lf 16845766704) (lf 128106595147913) (lf 128106595147913)) (node (lf 7315529777) (lf 972891878654083092) (lf 7315529777) (lf 7315529777))) (node (node (lf 96216999387271) (lf 819749701120606252) (lf 96216999387271) (lf 96216999387271)) (node (lf 35737416622125) (lf 6641611587432091074604) (lf 35737416622125) (lf 35737416622125)) (node (lf 117112149942421) (lf 138000520904752) (lf 117112149942421) (lf 117112149942421)) (node (lf 3350935) (lf 130853695766576) (lf 3350935) (lf 3350935))) (node (node (lf 7822230220957885309074) (lf 963886874261880899) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1107989974220062870) (lf 8265096213702441074752) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 14832803997) (lf 118761215713360) (lf 14832803997) (lf 14832803997)) (node (lf 3522875) (lf 140748494667812) (lf 3522875) (lf 3522875))) (node (node (lf 990878240020267148) (lf 1008911879311720512) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12953575599) (lf 936833944174329870) (lf 12953575599) (lf 12953575599)) (node (lf 15906709733) (lf 972891877848776712) (lf 15906709733) (lf 15906709733)) (node (lf 3391869) (lf 8560226107782356140102) (lf 3391869) (lf 3391869)))))) (node (node (node (node (node (lf 155653) (lf 3539325) (lf 140751985573968) (lf 155653)) (node (lf 10551816850382935736334) (lf 1008923973939626070) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1581121) (lf 1130531059349127182) (lf 1581121) (lf 1581121)) (node (lf 15906676901) (lf 140751984984072) (lf 15906676901) (lf 15906676901))) (node (node (lf 9740205143286557491204) (lf 878307490654584856) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 7181017131) (lf 7895981168451274506268) (lf 7181017131) (lf 7181017131)) (node (lf 119311039013001) (lf 16845930564) (lf 119311039013001) (lf 119311039013001)) (node (lf 7986913395) (lf 114359276273686) (lf 7986913395) (lf 7986913395))) (node (node (lf 96217938911371) (lf 900827139401121836) (lf 96217938911371) (lf 96217938911371)) (node (lf 106114751783085) (lf 7895990184446622285868) (lf 106114751783085) (lf 106114751783085)) (node (lf 134704470204565) (lf 936845489918836784) (lf 134704470204565) (lf 134704470204565)) (node (lf 3547567) (lf 13288128568) (lf 3547567) (lf 3547567))) (node (node (lf 30238650343447) (lf 1008923977362178134) (lf 30238650343447) (lf 30238650343447)) (node (lf 35737953542169) (lf 698134917183275016) (lf 35737953542169) (lf 35737953542169)) (node (lf 6510338079) (lf 1071971070926241872) (lf 6510338079) (lf 6510338079)) (node (lf 3473729) (lf 8560181053094384680996) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1597587) (lf 86871082819614) (lf 1597587) (lf 1597587)) (node (lf 1351843) (lf 7895918115857467949080) (lf 1351843) (lf 1351843)) (node (lf 581699) (lf 137998641856532) (lf 581699) (lf 581699)) (node (lf 16040927463) (lf 8560027917512914272268) (lf 16040927463) (lf 16040927463))) (node (node (lf 13490069641) (lf 878297595318222876) (lf 13490069641) (lf 13490069641)) (node (lf 59926403915789) (lf 8264961085922410414108) (lf 59926403915789) (lf 59926403915789)) (node (lf 129757137731780) (lf 16509747227) (lf 129757137731780) (lf 129757137731780)) (node (lf 13798700558169410289718) (lf 6494001593950499291158) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 114910844559497) (lf 900815587817930787) (lf 114910844559497) (lf 114910844559497)) (node (lf 16308936883) (lf 7896161321232462676012) (lf 16308936883) (lf 16308936883)) (node (lf 135804250415255) (lf 138001997414456) (lf 135804250415255) (lf 135804250415255)) (node (lf 3326231) (lf 127556637229126) (lf 3326231) (lf 3326231))) (node (node (lf 118209782161559) (lf 819740903752515612) (lf 118209782161559) (lf 118209782161559)) (node (lf 1548443) (lf 936833943771676680) (lf 1548443) (lf 1548443)) (node (lf 123710025179345) (lf 1071986461069115419) (lf 123710025179345) (lf 123710025179345)) (node (lf 3244363) (lf 1107982273275691056) (lf 3244363) (lf 3244363)))) (node (node (node (lf 13221568645) (lf 107215269789760) (lf 13221568645) (lf 13221568645)) (node (lf 99517413499013) (lf 8264925054926368129048) (lf 99517413499013) (lf 99517413499013)) (node (lf 98531217821732469624815622) (lf 10403102742) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7449976939) (lf 8781388847497343172622) (lf 7449976939) (lf 7449976939))) (node (node (lf 86321394720907) (lf 1008892084880957468) (lf 86321394720907) (lf 86321394720907)) (node (lf 26941189349415) (lf 7895981169550786134046) (lf 26941189349415) (lf 26941189349415)) (node (lf 130856783495310) (lf 1062939682415673380) (lf 130856783495310) (lf 130856783495310)) (node (lf 17248887001) (lf 91270471270436) (lf 17248887001) (lf 17248887001))) (node (node (lf 46731190509587) (lf 963869282075697204) (lf 46731190509587) (lf 46731190509587)) (node (lf 134702859460773) (lf 8265042160611307880494) (lf 134702859460773) (lf 134702859460773)) (node (lf 119311441666201) (lf 936856485035114564) (lf 119311441666201) (lf 119311441666201)) (node (lf 3227941) (lf 134156257230956) (lf 3227941) (lf 3227941))) (node (node (lf 31337759301653) (lf 810742500590780460) (lf 31337759301653) (lf 31337759301653)) (node (lf 4362575901) (lf 792718755963994124) (lf 4362575901) (lf 4362575901)) (node (lf 843843) (lf 108860778528776) (lf 843843) (lf 843843)) (node (lf 3440993) (lf 9003083061446384140336) (lf 3440993) (lf 3440993)))) (node (node (node (lf 4764917767) (lf 734173610880778264) (lf 4764917767) (lf 4764917767)) (node (lf 11879637157) (lf 8265105198911463276568) (lf 11879637157) (lf 11879637157)) (node (lf 57729259970569) (lf 1130533258909286422) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040943791) (lf 135249863294996) (lf 16040943791) (lf 16040943791))) (node (node (lf 6346382602072256233604) (lf 963857187447791646) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 131403519221903) (lf 7822239229252087496734) (lf 131403519221903) (lf 131403519221903)) (node (lf 14295916691) (lf 138003206160422) (lf 14295916691) (lf 14295916691)) (node (lf 1720439936224313406) (lf 108862791794726) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 99516339658901) (lf 954868679756505152) (lf 99516339658901) (lf 99516339658901)) (node (lf 65424633159703) (lf 7379562420672666271798) (lf 65424633159703) (lf 65424633159703)) (node (lf 1810587) (lf 138003206422598) (lf 1810587) (lf 1810587)) (node (lf 3457327) (lf 1153012775078117412) (lf 3457327) (lf 3457327))) (node (node (lf 1286299) (lf 900818891184865332) (lf 1286299) (lf 1286299)) (node (lf 4362592311) (lf 16845488142) (lf 4362592311) (lf 4362592311)) (node (lf 1876069) (lf 1044909887320424456) (lf 1876069) (lf 1876069)) (node (lf 3277173) (lf 7674737355146901635140) (lf 3277173) (lf 3277173))))) (node (node (node (node (lf 1138821) (lf 3441023) (lf 8781713142954398154832) (lf 1138821)) (node (lf 105014031999119) (lf 6715317487938654404632) (lf 105014031999119) (lf 105014031999119)) (node (lf 1441187619047702576) (lf 1130538755930636302) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 9003074085041038983332) (lf 90169349013516) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 9731907719) (lf 954846689523949592) (lf 9731907719) (lf 9731907719)) (node (lf 11611234443) (lf 7084333436405832597532) (lf 11611234443) (lf 11611234443)) (node (lf 8560226109437932765320) (lf 13959913552) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7852679253) (lf 135249997512726) (lf 7852679253) (lf 7852679253))) (node (node (lf 10671480967) (lf 963864889196724268) (lf 10671480967) (lf 10671480967)) (node (lf 106114751783057) (lf 8264952087519248678956) (lf 106114751783057) (lf 106114751783057)) (node (lf 9002984002601856041108) (lf 1044931880975925296) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3260681) (lf 15972810808) (lf 3260681) (lf 3260681))) (node (node (lf 47830836371475) (lf 783709907710230552) (lf 47830836371475) (lf 47830836371475)) (node (lf 1405158271937314840) (lf 1130485978969063432) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 15101321431) (lf 127557845606504) (lf 15101321431) (lf 15101321431)) (node (lf 3178821) (lf 1062968270321975332) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1409359877) (lf 94567664214060) (lf 1409359877) (lf 1409359877)) (node (lf 1351717) (lf 6715389545532692463640) (lf 1351717) (lf 1351717)) (node (lf 1630403) (lf 936833944576983060) (lf 1630403) (lf 1630403)) (node (lf 16577847527) (lf 9529917454) (lf 16577847527) (lf 16577847527))) (node (node (lf 1006739467) (lf 819740898585133084) (lf 1006739467) (lf 1006739467)) (node (lf 130303739125925) (lf 8265006121918684200988) (lf 130303739125925) (lf 130303739125925)) (node (lf 129757137633420) (lf 2097403) (lf 129757137633420) (lf 129757137633420)) (node (lf 16577781943) (lf 972874286601994262) (lf 16577781943) (lf 16577781943))) (node (node (lf 936845489248256140) (lf 954858789453594670) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 1482805) (lf 7084360467899201519662) (lf 1482805) (lf 1482805)) (node (lf 9076798002144061571270) (lf 16846094392) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3391773) (lf 14497218640) (lf 3391773) (lf 3391773))) (node (node (lf 100615985488007) (lf 963856091828633628) (lf 100615985488007) (lf 100615985488007)) (node (lf 1564827) (lf 1130533257969762312) (lf 1564827) (lf 1564827)) (node (lf 141302345474265) (lf 1130537662861443182) (lf 141302345474265) (lf 141302345474265)) (node (lf 3359063) (lf 1153030368069730352) (lf 3359063) (lf 3359063)))) (node (node (node (lf 11074183301) (lf 116557896908867) (lf 11074183301) (lf 11074183301)) (node (lf 1368103) (lf 8264952076524132401176) (lf 1368103) (lf 1368103)) (node (lf 15503909063) (lf 747682760361295894) (lf 15503909063) (lf 15503909063)) (node (lf 1941613) (lf 1153052356020912142) (lf 1941613) (lf 1941613))) (node (node (lf 10537246859) (lf 810737553727979550) (lf 10537246859) (lf 10537246859)) (node (lf 61026184060967) (lf 7084333437505344225310) (lf 61026184060967) (lf 61026184060967)) (node (lf 1712329) (lf 140754334023716) (lf 1712329) (lf 1712329)) (node (lf 140753864818904) (lf 108862657576996) (lf 140753864818904) (lf 140753864818904))) (node (node (lf 46732801155093) (lf 864791188510081078) (lf 46732801155093) (lf 46732801155093)) (node (lf 1098981675319574676) (lf 7084369478396991160372) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 119311307448473) (lf 1044942876092203076) (lf 119311307448473) (lf 119311307448473)) (node (lf 3162407) (lf 17181818990) (lf 3162407) (lf 3162407))) (node (node (lf 84122774184073) (lf 954857688666898476) (lf 84122774184073) (lf 84122774184073)) (node (lf 499765) (lf 891797947766325260) (lf 499765) (lf 499765)) (node (lf 1925349) (lf 130851011411976) (lf 1925349) (lf 1925349)) (node (lf 3195235) (lf 936856480001851448) (lf 3195235) (lf 3195235)))) (node (node (node (lf 11208302727) (lf 774708756306296856) (lf 11208302727) (lf 11208302727)) (node (lf 15637733513) (lf 6715326497336932417564) (lf 15637733513) (lf 15637733513)) (node (lf 128106595147973) (lf 1130538756467507222) (lf 128106595147973) (lf 128106595147973)) (node (lf 7449976913) (lf 972867689397911572) (lf 7449976913) (lf 7449976913))) (node (node (lf 9961448981879698046982) (lf 783720896249823267) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 7010555477762724118670) (lf 8265006123018195828766) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 8929188018558074372242) (lf 1071947981182058534) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 3187075) (lf 135251071254566) (lf 3187075) (lf 3187075))) (node (node (lf 117110136316053) (lf 1008911880586788928) (lf 117110136316053) (lf 117110136316053)) (node (lf 100617327796375) (lf 8265042165009354391606) (lf 100617327796375) (lf 100617327796375)) (node (lf 2056403) (lf 1071965573368102982) (lf 2056403) (lf 2056403)) (node (lf 3424567) (lf 882795691481956388) (lf 3424567) (lf 3424567))) (node (node (lf 1286173) (lf 900819990696493110) (lf 1286173) (lf 1286173)) (node (lf 4228309039) (lf 792718756098211854) (lf 4228309039) (lf 4228309039)) (node (lf 7047258149) (lf 8560172030501967134728) (lf 7047258149) (lf 7047258149)) (node (lf 3252619) (lf 8560226106682844512324) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1138823) (lf 123158389325859) (lf 1138823) (lf 1138823)) (node (lf 999903581552459926) (lf 8264843990133075312664) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 141300197728433) (lf 10403086356) (lf 141300197728433) (lf 141300197728433)) (node (lf 7047274567) (lf 127552744914956) (lf 7047274567) (lf 7047274567))) (node (node (lf 13490004103) (lf 1008889885857701912) (lf 13490004103) (lf 13490004103)) (node (lf 1417261) (lf 8264925057125391384604) (lf 1417261) (lf 1417261)) (node (lf 1486246156182241290) (lf 2056408) (lf 1486246156182241290) (lf 1486246156182241290)) (node (lf 16443662517) (lf 7231862349700968775702) (lf 16443662517) (lf 16443662517))) (node (node (lf 79724190736521) (lf 1008913530458210348) (lf 79724190736521) (lf 79724190736521)) (node (lf 12953460881) (lf 7896026213243641315372) (lf 12953460881) (lf 12953460881)) (node (lf 65426781003799) (lf 1071953478740197424) (lf 65426781003799) (lf 65426781003799)) (node (lf 3195149) (lf 108864805060676) (lf 3195149) (lf 3195149))) (node (node (lf 87421443301523) (lf 900803498022076440) (lf 87421443301523) (lf 87421443301523)) (node (lf 516147) (lf 1130493675550572552) (lf 516147) (lf 516147)) (node (lf 14967038111) (lf 138004682965102) (lf 14967038111) (lf 14967038111)) (node (lf 3293509) (lf 1153051257985663012) (lf 3293509) (lf 3293509)))) (node (node (node (lf 2483134469) (lf 95667175841838) (lf 2483134469) (lf 2483134469)) (node (lf 10773348923200854310916) (lf 7895981166252251250712) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 97926681115941660810297348) (lf 1044920335634071572) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16577781927) (lf 135249460641806) (lf 16577781927) (lf 16577781927))) (node (node (lf 11476787339) (lf 864776894858919964) (lf 11476787339) (lf 11476787339)) (node (lf 130303739076749) (lf 8265096193911231774748) (lf 130303739076749) (lf 130303739076749)) (node (lf 16040845521) (lf 90170355810340) (lf 16040845521) (lf 16040845521)) (node (lf 16577896681) (lf 8560172038198548529174) (lf 16577896681) (lf 16577896681))) (node (node (lf 1543675923) (lf 819754099167117364) (lf 1543675923) (lf 1543675923)) (node (lf 64324987412517) (lf 7084369475098456277038) (lf 64324987412517) (lf 64324987412517)) (node (lf 9076798002144061472918) (lf 134150821412920) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3359007) (lf 17181573200) (lf 3359007) (lf 3359007))) (node (node (lf 6715326495144419672198) (lf 810734804009386014) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 2056371) (lf 1130538755527983112) (lf 2056371) (lf 2056371)) (node (lf 1013431976714764496) (lf 140754334695542) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3359067) (lf 8781587024572645507120) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1006706695) (lf 117657408553027) (lf 1006706695) (lf 1006706695)) (node (lf 10847144912192639614982) (lf 7896026202248525037592) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 44535120453701) (lf 882790749182656534) (lf 44535120453701) (lf 44535120453701)) (node (lf 15906676909) (lf 96766955749396) (lf 15906676909) (lf 15906676909))) (node (node (lf 9731940485) (lf 878301993499017246) (lf 9731940485) (lf 9731940485)) (node (lf 61026049777679) (lf 8264925058224903012382) (lf 61026049777679) (lf 61026049777679)) (node (lf 15101206673) (lf 137999849816102) (lf 15101206673) (lf 15101206673)) (node (lf 208914994790460) (lf 129753378816036) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 83418980840614172431630340) (lf 954863182198366262) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1499191) (lf 7379562419573154644020) (lf 1499191) (lf 1499191)) (node (lf 14564270233) (lf 1130534361507938372) (lf 14564270233) (lf 14564270233)) (node (lf 3309863) (lf 747687701855387684) (lf 3309863) (lf 3309863))) (node (node (lf 84122707067016) (lf 819750799357165614) (lf 84122707067016) (lf 84122707067016)) (node (lf 12953559221) (lf 1130531059214909452) (lf 12953559221) (lf 12953559221)) (node (lf 1990887) (lf 7674638242969750470664) (lf 1990887) (lf 1990887)) (node (lf 3211625) (lf 1044949469739221048) (lf 3211625) (lf 3211625)))) (node (node (node (lf 13355835527) (lf 810731499300347928) (lf 13355835527) (lf 13355835527)) (node (lf 15637815433) (lf 7895918118056491204636) (lf 15637815433) (lf 15637815433)) (node (lf 114912455614601) (lf 11141341222) (lf 114912455614601) (lf 114912455614601)) (node (lf 7449747505) (lf 972874286467776532) (lf 7449747505) (lf 7449747505))) (node (node (lf 96216999387275) (lf 810742501865848876) (lf 96216999387275) (lf 96216999387275)) (node (lf 8781505959783715618958) (lf 7896161313535881281566) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1531270608053633044) (lf 1130538757541249062) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3260675) (lf 108863462883376) (lf 3260675) (lf 3260675))) (node (node (lf 117110136283269) (lf 1008916274136809507) (lf 117110136283269) (lf 117110136283269)) (node (lf 1107989974220161190) (lf 7896107289032050409536) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1843421) (lf 1130538759688732742) (lf 1843421) (lf 1843421)) (node (lf 3277113) (lf 1062939679261130788) (lf 3277113) (lf 3277113))) (node (node (lf 1279055281468424204) (lf 900825488254632000) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 516143) (lf 882790748645785614) (lf 516143) (lf 516143)) (node (lf 7852564549) (lf 972886380290555912) (lf 7852564549) (lf 7852564549)) (node (lf 3187075) (lf 140751985475652) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1204363) (lf 89620667826204) (lf 1204363) (lf 1204363)) (node (lf 303139) (lf 6715326495137909162008) (lf 303139) (lf 303139)) (node (lf 140750441922736) (lf 747682760227078164) (lf 140750441922736) (lf 140750441922736)) (node (lf 7449927719) (lf 6125057699778824273932) (lf 7449927719) (lf 7449927719))) (node (node (lf 110511187370117) (lf 878288799225069596) (lf 110511187370117) (lf 110511187370117)) (node (lf 59926403964941) (lf 8264952078723155656732) (lf 59926403964941) (lf 59926403964941)) (node (lf 15906611397) (lf 16846258284) (lf 15906611397) (lf 15906611397)) (node (lf 1103514964915290292) (lf 8707601875600417259542) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 114908697059465) (lf 864786790262095907) (lf 114908697059465) (lf 114908697059465)) (node (lf 3557187603) (lf 7896071249239915102252) (lf 3557187603) (lf 3557187603)) (node (lf 12618104422856248672278) (lf 140754334122032) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3293455) (lf 135253084520516) (lf 3293455) (lf 3293455))) (node (node (lf 100615985504407) (lf 711654512695427100) (lf 100615985504407) (lf 100615985504407)) (node (lf 11584834534455200006170) (lf 882790748243132424) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 193520556818512) (lf 1071984265065775208) (lf 193520556818512) (lf 193520556818512)) (node (lf 3227975) (lf 1098969576328593446) (lf 3227975) (lf 3227975)))) (node (node (node (lf 4630814725) (lf 100066498052150) (lf 4630814725) (lf 4630814725)) (node (lf 15369347237) (lf 7084333434206809341976) (lf 15369347237) (lf 15369347237)) (node (lf 14295801989) (lf 1130537656821645332) (lf 14295801989) (lf 14295801989)) (node (lf 1621353597059760200) (lf 7231862345302922264590) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 24740957888517) (lf 954848888547205148) (lf 24740957888517) (lf 24740957888517)) (node (lf 8707709976289488486540) (lf 6715389548831227346974) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 130856783577286) (lf 1130512369127571492) (lf 130856783577286) (lf 130856783577286)) (node (lf 16577798361) (lf 1153035863883120662) (lf 16577798361) (lf 16577798361))) (node (node (lf 7748434236364146507923) (lf 864790088998453300) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 64324987297813) (lf 7379562416274619760686) (lf 64324987297813) (lf 64324987297813)) (node (lf 14564384981) (lf 17181139000) (lf 14564384981) (lf 14564384981)) (node (lf 3490079) (lf 2097368) (lf 3490079) (lf 3490079))) (node (node (lf 7896026205551489900678) (lf 954849992085504030) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 9224227824150015983770) (lf 1130484879725854732) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1153045214430691536) (lf 7674521149379438624776) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 3539291) (lf 8781695110963702595632) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1543626759) (lf 123154966773827) (lf 1543626759) (lf 1543626759)) (node (lf 15503646887) (lf 8265006119719660945432) (lf 15503646887) (lf 15503646887)) (node (lf 44535120453641) (lf 118757658902550) (lf 44535120453641) (lf 44535120453641)) (node (lf 7449960495) (lf 114359142055956) (lf 7449960495) (lf 7449960495))) (node (node (lf 95118293049477) (lf 900827138461597726) (lf 95118293049477) (lf 95118293049477)) (node (lf 97318524510375) (lf 7896017198347805163550) (lf 97318524510375) (lf 97318524510375)) (node (lf 1728595) (lf 1130512369261789222) (lf 1728595) (lf 1728595)) (node (lf 210014640652382) (lf 17181212708) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 99516339626131) (lf 1008906378532118582) (lf 99516339626131) (lf 99516339626131)) (node (lf 65424767508519) (lf 7896107282434980642868) (lf 65424767508519) (lf 65424767508519)) (node (lf 1558297153620230170) (lf 140754334285892) (lf 1558297153620230170) (lf 1558297153620230170)) (node (lf 3391789) (lf 8560036937906308562980) (lf 3391789) (lf 3391789))) (node (node (lf 118757524684936) (lf 963865987433283630) (lf 118757524684936) (lf 118757524684936)) (node (lf 12685058205) (lf 140747891376140) (lf 12685058205) (lf 12685058205)) (node (lf 1925283) (lf 1153018270757289992) (lf 1925283) (lf 1925283)) (node (lf 3408241) (lf 1071984262045827128) (lf 3408241) (lf 3408241)))) (node (node (node (lf 7305658333200028598407) (lf 819744752580083736) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 127555161342088) (lf 6715389547731715719196) (lf 127555161342088) (lf 127555161342088)) (node (lf 119311039013061) (lf 1269816) (lf 119311039013061) (lf 119311039013061)) (node (lf 7047094321) (lf 90170020102166) (lf 7047094321) (lf 7047094321))) (node (node (lf 9731956871) (lf 864785690750451747) (lf 9731956871) (lf 9731956871)) (node (lf 3288719405) (lf 6715398563727063498796) (lf 3288719405) (lf 3288719405)) (node (lf 134704738771141) (lf 882802294390292528) (lf 134704738771141) (lf 134704738771141)) (node (lf 3416479) (lf 134152230699056) (lf 3416479) (lf 3416479))) (node (node (lf 7822230218758660702340) (lf 1008922875703066708) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 9076653868811560468630) (lf 8265105220901695832128) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1810589) (lf 138003206504528) (lf 1810589) (lf 1810589)) (node (lf 3350935) (lf 7305793448880598712356) (lf 3350935) (lf 3350935))) (node (node (lf 990895282651873428) (lf 954873081829687368) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12953575583) (lf 1130517865209397262) (lf 12953575583) (lf 12953575583)) (node (lf 15638241477) (lf 8560226073697495678984) (lf 15638241477) (lf 15638241477)) (node (lf 3416479) (lf 1153035867104346182) (lf 3416479) (lf 3416479)))))) (node (node (node (node (node (lf 548871) (lf 3359103) (lf 8707908152260916215888) (lf 548871)) (node (lf 10551960982613777399830) (lf 6346382606463792283672) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 11806208975238779568176) (lf 1071941932995690510) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 16443547845) (lf 9076842994153359736840) (lf 16443547845) (lf 16443547845))) (node (node (lf 1188989885655097350) (lf 900803493189935128) (lf 1188989885655097350) (lf 1188989885655097350)) (node (lf 7181033515) (lf 8264916049926136627228) (lf 7181033515) (lf 7181033515)) (node (lf 128107132035209) (lf 13288128539) (lf 128107132035209) (lf 128107132035209)) (node (lf 16577880275) (lf 14496743446) (lf 16577880275) (lf 16577880275))) (node (node (lf 10671480971) (lf 954857684640038947) (lf 10671480971) (lf 10671480971)) (node (lf 97318524526737) (lf 8264925065921484406828) (lf 97318524526737) (lf 97318524526737)) (node (lf 9003002018649834406084) (lf 1130517867491098672) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3178761) (lf 1769528) (lf 3178761) (lf 3178761))) (node (node (lf 47830836387863) (lf 702645114417414168) (lf 47830836387863) (lf 47830836387863)) (node (lf 1405158271937331252) (lf 698136016694919176) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 778327) (lf 1130534362313244752) (lf 778327) (lf 778327)) (node (lf 3506497) (lf 8707755005684329529380) (lf 3506497) (lf 3506497)))) (node (node (node (lf 7158066364012550996100) (lf 107212988088350) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1368227) (lf 8264852997332330070040) (lf 1368227) (lf 1368227)) (node (lf 614467) (lf 882790749048438804) (lf 614467) (lf 614467)) (node (lf 16577798375) (lf 6051207674188580175886) (lf 16577798375) (lf 16577798375))) (node (node (lf 13490135177) (lf 810737553593761820) (lf 13490135177) (lf 13490135177)) (node (lf 90671650296583557193433100) (lf 7379562406379015110684) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 120960239304844) (lf 16510050422) (lf 120960239304844) (lf 120960239304844)) (node (lf 16577880279) (lf 7305658333195195957270) (lf 16577880279) (lf 16577880279))) (node (node (lf 792713258540826760) (lf 900815593925050414) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 12282388627) (lf 8265096202707324796972) (lf 12282388627) (lf 12282388627)) (node (lf 118211661586583) (lf 114359611818040) (lf 118211661586583) (lf 118211661586583)) (node (lf 3408153) (lf 134153707094086) (lf 3408153) (lf 3408153))) (node (node (lf 100615985488019) (lf 864776900026302492) (lf 100615985488019) (lf 100615985488019)) (node (lf 2056381) (lf 1130517864806744072) (lf 2056381) (lf 2056381)) (node (lf 141302345490649) (lf 1130534364192292972) (lf 141302345490649) (lf 141302345490649)) (node (lf 3244369) (lf 140749299974192) (lf 3244369) (lf 3244369)))) (node (node (node (lf 10000375941) (lf 109962102702152) (lf 10000375941) (lf 10000375941)) (node (lf 125906229502117) (lf 7084360455804573614104) (lf 125906229502117) (lf 125906229502117)) (node (lf 14430052551) (lf 16845553686) (lf 14430052551) (lf 14430052551)) (node (lf 16040960235) (lf 9002749776382260445198) (lf 16040960235) (lf 16040960235))) (node (node (lf 95117487743115) (lf 1008913529384468508) (lf 95117487743115) (lf 95117487743115)) (node (lf 26941189349391) (lf 8264916051025648255006) (lf 26941189349391) (lf 26941189349391)) (node (lf 1712209) (lf 1071946881670430756) (lf 1712209) (lf 1712209)) (node (lf 140753999134936) (lf 96768029491236) (lf 140753999134936) (lf 140753999134936))) (node (node (lf 15944596496389) (lf 1008905283517022260) (lf 15944596496389) (lf 15944596496389)) (node (lf 134702322458773) (lf 7896161322331974303790) (lf 134702322458773) (lf 134702322458773)) (node (lf 14564384921) (lf 1130517868833275972) (lf 14564384921) (lf 14564384921)) (node (lf 3260709) (lf 135255768875116) (lf 3260709) (lf 3260709))) (node (node (lf 31337759301641) (lf 819749699845537836) (lf 31337759301641) (lf 31337759301641)) (node (lf 532541) (lf 85221546852364) (lf 532541) (lf 532541)) (node (lf 942147) (lf 114358336749576) (lf 942147) (lf 942147)) (node (lf 3490145) (lf 1153052358302613552) (lf 3490145) (lf 3490145)))) (node (node (node (lf 4765048839) (lf 711652308504789016) (lf 4765048839) (lf 4765048839)) (node (lf 11208532105) (lf 6346391615862070296604) (lf 11208532105) (lf 11208532105)) (node (lf 57729796874249) (lf 1071941933532561430) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040911023) (lf 17181081620) (lf 16040911023) (lf 16040911023))) (node (node (lf 1171471) (lf 963877533244899358) (lf 1171471) (lf 1171471)) (node (lf 96218744414351) (lf 8264961087021922041886) (lf 96218744414351) (lf 96218744414351)) (node (lf 16309215443) (lf 1044926383417786406) (lf 16309215443) (lf 16309215443)) (node (lf 17248821441) (lf 14496874534) (lf 17248821441) (lf 17248821441))) (node (node (lf 117108525703317) (lf 954870336271843392) (lf 117108525703317) (lf 117108525703317)) (node (lf 93694038668630720082395158) (lf 7822284278442500816950) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1827027) (lf 1044943975603830854) (lf 1827027) (lf 1827027)) (node (lf 3424565) (lf 7305703376888051138596) (lf 3424565) (lf 3424565))) (node (node (lf 1302683) (lf 954862086713409588) (lf 1302683) (lf 1302683)) (node (lf 4362592303) (lf 738675560569667598) (lf 4362592303) (lf 4362592303)) (node (lf 7315726437) (lf 7305793433487435923464) (lf 7315726437) (lf 7315726437)) (node (lf 3309941) (lf 8560181070686570725444) (lf 3309941) (lf 3309941))))) (node (node (node (node (lf 1204357) (lf 3506559) (lf 1153051260938453072) (lf 1204357)) (node (lf 122608365592727) (lf 7084252369413516525592) (lf 122608365592727) (lf 122608365592727)) (node (lf 1441187619047669808) (lf 698140415546802196) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1892455) (lf 96766418878476) (lf 1892455) (lf 1892455))) (node (node (lf 110510650499207) (lf 963859940656201752) (lf 110510650499207) (lf 110510650499207)) (node (lf 15772000427) (lf 7379481341585722294300) (lf 15772000427) (lf 15772000427)) (node (lf 8560262138234951729288) (lf 16846028880) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7852679221) (lf 17181098006) (lf 7852679221) (lf 7852679221))) (node (node (lf 11745222791) (lf 1008900880973791267) (lf 11745222791) (lf 11745222791)) (node (lf 12953460909) (lf 7084369473998944649260) (lf 12953460909) (lf 12953460909)) (node (lf 9003002017000365523092) (lf 1130531061630828592) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3293449) (lf 16375513144) (lf 3293449) (lf 3293449))) (node (node (lf 30238650327047) (lf 810731505474502680) (lf 30238650327047) (lf 30238650327047)) (node (lf 516157) (lf 10402988040) (lf 516157) (lf 516157)) (node (lf 1843423) (lf 138004280311912) (lf 1843423) (lf 1843423)) (node (lf 3195205) (lf 8707908128071660404772) (lf 3195205) (lf 3195205)))) (node (node (node (lf 2483101701) (lf 107213927612460) (lf 2483101701) (lf 2483101701)) (node (lf 29140078338053) (lf 7084324427007554584600) (lf 29140078338053) (lf 29140078338053)) (node (lf 1728707) (lf 1130517865612050452) (lf 1728707) (lf 1728707)) (node (lf 16040911047) (lf 107761669537806) (lf 16040911047) (lf 16040911047))) (node (node (lf 2885804043) (lf 878301993364799516) (lf 2885804043) (lf 2885804043)) (node (lf 97318390243469) (lf 7822320292945868685340) (lf 97318390243469) (lf 97318390243469)) (node (lf 14966988999) (lf 747687708499165220) (lf 14966988999) (lf 14966988999)) (node (lf 16577650871) (lf 9076590800270807924758) (lf 16577650871) (lf 16577650871))) (node (node (lf 936845489248256136) (lf 963865988708352046) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 31339638579237) (lf 7379508373079091216430) (lf 31339638579237) (lf 31339638579237)) (node (lf 8191327264458147414166) (lf 138004279394360) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3440925) (lf 127557308317776) (lf 3440925) (lf 3440925))) (node (node (lf 118208171532423) (lf 1008892088102420508) (lf 118208171532423) (lf 118208171532423)) (node (lf 2056383) (lf 1071941932593037320) (lf 2056383) (lf 2056383)) (node (lf 141302345474257) (lf 1130538762373087342) (lf 141302345474257) (lf 141302345474257)) (node (lf 3408215) (lf 972891880533131312) (lf 3408215) (lf 3408215)))) (node (node (node (lf 13221666949) (lf 116561319952468) (lf 13221666949) (lf 13221666949)) (node (lf 10846928735012479320070) (lf 7084369463003828371480) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 14430036103) (lf 1130494776001740822) (lf 14430036103) (lf 14430036103)) (node (lf 893029) (lf 82473304375316) (lf 893029) (lf 893029))) (node (node (lf 11610988683) (lf 810734798842003486) (lf 11610988683) (lf 11610988683)) (node (lf 61026184060943) (lf 7379481342685233922078) (lf 61026184060943) (lf 61026184060943)) (node (lf 1843409) (lf 792724804284579878) (lf 1843409) (lf 1843409)) (node (lf 2056435) (lf 114360215797796) (lf 2056435) (lf 2056435))) (node (node (lf 29139004465157) (lf 878307492667850806) (lf 29139004465157) (lf 29139004465157)) (node (lf 1098977826827436180) (lf 7379517383576880857140) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 14564368537) (lf 1130531062973005892) (lf 14564368537) (lf 14564368537)) (node (lf 3211559) (lf 135256305746036) (lf 3211559) (lf 3211559))) (node (node (lf 119307280507029) (lf 963864887921655852) (lf 119307280507029) (lf 119307280507029)) (node (lf 4094009373) (lf 936833944040112140) (lf 4094009373) (lf 4094009373)) (node (lf 1876163) (lf 135249057988616) (lf 1876163) (lf 1876163)) (node (lf 3228003) (lf 1044942872669356088) (lf 3228003) (lf 3228003)))) (node (node (node (lf 13355786375) (lf 878296495538143256) (lf 13355786375) (lf 13355786375)) (node (lf 11879620745) (lf 7084261378811794538524) (lf 11879620745) (lf 11879620745)) (node (lf 110514274869385) (lf 140754333909014) (lf 110514274869385) (lf 110514274869385)) (node (lf 7449976881) (lf 747678905762365460) (lf 7449976881) (lf 7449976881))) (node (node (lf 1215988393071165446) (lf 783720904101576748) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 8781505959783715651750) (lf 7822320294045380313118) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1744981) (lf 1130534359494672422) (lf 1744981) (lf 1744981)) (node (lf 3195139) (lf 17181229094) (lf 3195139) (lf 3195139))) (node (node (lf 99516339626117) (lf 1008911876090257472) (lf 99516339626117) (lf 99516339626117)) (node (lf 105015642742935) (lf 8265096208204882935862) (lf 105015642742935) (lf 105015642742935)) (node (lf 1728667) (lf 1130534361642156102) (lf 1728667) (lf 1728667)) (node (lf 3506487) (lf 891802890870915108) (lf 3506487) (lf 3506487))) (node (node (lf 33537050976269) (lf 954863186225037366) (lf 33537050976269) (lf 33537050976269)) (node (lf 4228309023) (lf 1130500273023090702) (lf 4228309023) (lf 4228309023)) (node (lf 7852630117) (lf 9076680864566774104072) (lf 7852630117) (lf 7852630117)) (node (lf 3277175) (lf 9076734940747651481668) (lf 3277175) (lf 3277175))))) (node (node (node (node (lf 1204359) (lf 89620399390744) (lf 1204359) (lf 1204359)) (node (lf 999903581552459918) (lf 6346391613663047041048) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 106115624304816) (lf 16845537300) (lf 106115624304816) (lf 106115624304816)) (node (lf 7047274535) (lf 129751768203276) (lf 7047274535) (lf 7047274535))) (node (node (lf 84122371432581) (lf 1008913529116033048) (lf 84122371432581) (lf 84122371432581)) (node (lf 26941055131661) (lf 7084360458003596869660) (lf 26941055131661) (lf 26941055131661)) (node (lf 15906513093) (lf 15570526312) (lf 15906513093) (lf 15906513093)) (node (lf 134706483601589) (lf 7305649325995941199894) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 97316511015053) (lf 810743593928343587) (lf 97316511015053) (lf 97316511015053)) (node (lf 864788446912544912) (lf 8264961094718503436332) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 65426780905495) (lf 1130534360165761072) (lf 65426780905495) (lf 65426780905495)) (node (lf 3244301) (lf 114362363281476) (lf 3244301) (lf 3244301))) (node (node (lf 100615582834835) (lf 954846693550620696) (lf 100615582834835) (lf 100615582834835)) (node (lf 516139) (lf 1130494775062216712) (lf 516139) (lf 516139)) (node (lf 1826975) (lf 138005219836022) (lf 1826975) (lf 1826975)) (node (lf 3342661) (lf 792724797640802342) (lf 3342661) (lf 3342661)))) (node (node (node (lf 4630618117) (lf 107214061830190) (lf 4630618117) (lf 4630618117)) (node (lf 10773348927598900822020) (lf 8264916047727113371672) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 11953940565910645915652) (lf 1130533258775068692) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15503777959) (lf 6125057700878335901710) (lf 15503777959) (lf 15503777959))) (node (node (lf 765696608578928779) (lf 878307490923020316) (lf 765696608578928779) (lf 765696608578928779)) (node (lf 6936768500368374268044) (lf 8265105201110486532124) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 16040730767) (lf 137999715598372) (lf 16040730767) (lf 16040730767)) (node (lf 16577896665) (lf 972886381230080022) (lf 16577896665) (lf 16577896665))) (node (node (lf 10134659219) (lf 819754092724666420) (lf 10134659219) (lf 10134659219)) (node (lf 31339638464533) (lf 7379517380278345973806) (lf 31339638464533) (lf 31339638464533)) (node (lf 9076798001593970114710) (lf 138005084799032) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3408159) (lf 15571026024) (lf 3408159) (lf 3408159))) (node (node (lf 7895918115861830975622) (lf 819742003264143390) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1400987) (lf 140754333794312) (lf 1400987) (lf 1400987)) (node (lf 1153045214564942040) (lf 6124994647185017716744) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3391835) (lf 1153035865627951152) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1543577607) (lf 117660831580246) (lf 1543577607) (lf 1543577607)) (node (lf 12282355879) (lf 8264961083723387158552) (lf 12282355879) (lf 12282355879)) (node (lf 57729259987013) (lf 1130511268676403222) (lf 57729259987013) (lf 57729259987013)) (node (lf 130307833233580) (lf 9932570644) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 95118293082253) (lf 864780749256523806) (lf 95118293082253) (lf 95118293082253)) (node (lf 91276186993368266130636814) (lf 7084360459103108497438) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 15101206729) (lf 882796796832153638) (lf 15101206729) (lf 15101206729)) (node (lf 25502318652) (lf 130852890460196) (lf 25502318652) (lf 25502318652))) (node (node (lf 86321931657363) (lf 963877534855512118) (lf 86321931657363) (lf 86321931657363)) (node (lf 31339772796967) (lf 7822284277342989189172) (lf 31339772796967) (lf 31339772796967)) (node (lf 8265118743802991411352) (lf 1098986071620747332) (lf 8265118743802991411352) (lf 8265118743802991411352)) (node (lf 3326247) (lf 7231871364596804927524) (lf 3326247) (lf 3326247))) (node (node (lf 972861642219094152) (lf 864786795630952494) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 12953559213) (lf 1062934733606715404) (lf 12953559213) (lf 12953559213)) (node (lf 1892547) (lf 972874285662470152) (lf 1892547) (lf 1892547)) (node (lf 3309929) (lf 1062963868517138488) (lf 3309929) (lf 3309929)))) (node (node (node (lf 11208417415) (lf 810737553325326360) (lf 11208417415) (lf 11208417415)) (node (lf 96768164659336) (lf 8264852999531353325596) (lf 96768164659336) (lf 96768164659336)) (node (lf 128107668906183) (lf 16845684774) (lf 128107668906183) (lf 128107668906183)) (node (lf 7315726417) (lf 1153018271562596372) (lf 7315726417) (lf 7315726417))) (node (node (lf 9731956875) (lf 878300894926897196) (lf 9731956875) (lf 9731956875)) (node (lf 8781505959233624260750) (lf 8265096195010743402526) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1531287650685304852) (lf 140748629696550) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 3293443) (lf 14496956464) (lf 3293443) (lf 3293443))) (node (node (lf 6641530511650192507012) (lf 1008916280780783688) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1107989974220161174) (lf 8265042170506912530496) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 15101304989) (lf 140750777180230) (lf 15101304989) (lf 15101304989)) (node (lf 3359035) (lf 1071946878650089508) (lf 3359035) (lf 3359035))) (node (node (lf 10478020865789331144716) (lf 954868683783176256) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 516127) (lf 1130511268139532302) (lf 516127) (lf 516127)) (node (lf 7852564517) (lf 8560181037701221892104) (lf 7852564517) (lf 7852564517)) (node (lf 3219847) (lf 9076843027138708570180) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1335435) (lf 85771571191836) (lf 1335435) (lf 1335435)) (node (lf 319523) (lf 7084261376612771282968) (lf 319523) (lf 319523)) (node (lf 140750441906352) (lf 1130494775867523092) (lf 140750441906352) (lf 140750441906352)) (node (lf 7986798663) (lf 7231862344203410636812) (lf 7986798663) (lf 7986798663))) (node (node (lf 13490004101) (lf 774708756574732316) (lf 13490004101) (lf 13490004101)) (node (lf 26941055082509) (lf 7084369465202851627036) (lf 26941055082509) (lf 26941055082509)) (node (lf 14832672909) (lf 15973179502) (lf 14832672909) (lf 14832672909)) (node (lf 2023543) (lf 8781388851895389683734) (lf 2023543) (lf 2023543))) (node (node (lf 114910844559503) (lf 864786796906020910) (lf 114910844559503) (lf 114910844559503)) (node (lf 7717953587) (lf 8265006130714777223212) (lf 7717953587) (lf 7717953587)) (node (lf 119311441748119) (lf 107762541953080) (lf 119311441748119) (lf 119311441748119)) (node (lf 3277077) (lf 17181474884) (lf 3277077) (lf 3277077))) (node (node (lf 118208171548823) (lf 774704907478728732) (lf 118208171548823) (lf 118208171548823)) (node (lf 1564861) (lf 1130511267736879112) (lf 1564861) (lf 1564861)) (node (lf 23623114846) (lf 1130534363923857512) (lf 23623114846) (lf 23623114846)) (node (lf 3260743) (lf 1107976775717552166) (lf 3260743) (lf 3260743)))) (node (node (node (lf 9463472261) (lf 100065222352950) (lf 9463472261) (lf 9463472261)) (node (lf 12148056197) (lf 7379481339386699038744) (lf 12148056197) (lf 12148056197)) (node (lf 8412670170696942895236) (lf 1130538756333289492) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1908967) (lf 7305649321597894688782) (lf 1908967) (lf 1908967))) (node (node (lf 9887652997285959254020) (lf 963859940924637212) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 8707709974640019669132) (lf 7084324430306089467934) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 122059750949006) (lf 118758262923300) (lf 122059750949006) (lf 122059750949006)) (node (lf 17248985321) (lf 1153049058022850582) (lf 17248985321) (lf 17248985321))) (node (node (lf 1220629) (lf 900827139937992756) (lf 1220629) (lf 1220629)) (node (lf 93091568025198314593337364) (lf 7822284274044454305838) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 119311441764505) (lf 17181925432) (lf 119311441764505) (lf 119311441764505)) (node (lf 3522847) (lf 129757942218856) (lf 3522847) (lf 3522847))) (node (node (lf 7896026205551422750854) (lf 963857191340261406) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1548349) (lf 10403020812) (lf 1548349) (lf 1548349)) (node (lf 843877) (lf 972859992011096072) (lf 843877) (lf 843877)) (node (lf 3318163) (lf 1153049059767681072) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2617368583) (lf 123158389719136) (lf 2617368583) (lf 2617368583)) (node (lf 100617059360903) (lf 7896107267041817853976) (lf 100617059360903) (lf 100617059360903)) (node (lf 57729259986953) (lf 138003206029334) (lf 57729259986953) (lf 57729259986953)) (node (lf 909415) (lf 14496727060) (lf 909415) (lf 909415))) (node (node (lf 10537246853) (lf 954852741804097566) (lf 10537246853) (lf 10537246853)) (node (lf 97318524477583) (lf 8264952079822667284510) (lf 97318524477583) (lf 97318524477583)) (node (lf 5839167571) (lf 936839992360697894) (lf 5839167571) (lf 5839167571)) (node (lf 210014640652350) (lf 96768163708966) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 117108525670547) (lf 900827140743299136) (lf 117108525670547) (lf 117108525670547)) (node (lf 65424767508503) (lf 8265042163909842763828) (lf 65424767508503) (lf 65424767508503)) (node (lf 1827037) (lf 936857584546742342) (lf 1827037) (lf 1827037)) (node (lf 3457325) (lf 8707610890496253411364) (lf 3457325) (lf 3457325))) (node (node (lf 118757524668552) (lf 1008901983707070510) (lf 118757524668552) (lf 118757524668552)) (node (lf 12684992669) (lf 698140415144149006) (lf 12684992669) (lf 12684992669)) (node (lf 1990851) (lf 882780298319167496) (lf 1990851) (lf 1990851)) (node (lf 3457393) (lf 1071986461069115448) (lf 3457393) (lf 3457393)))) (node (node (node (lf 1122313) (lf 819738699561877528) (lf 1122313) (lf 1122313)) (node (lf 127555161325704) (lf 7084324429206577840156) (lf 127555161325704) (lf 127555161325704)) (node (lf 128107668906181) (lf 2056248) (lf 128107668906181) (lf 128107668906181)) (node (lf 1657385143260479568) (lf 10066788374) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 96217938927759) (lf 864785697394393132) (lf 96217938927759) (lf 96217938927759)) (node (lf 4362477615) (lf 7084333445201925619756) (lf 4362477615) (lf 4362477615)) (node (lf 119311307415701) (lf 1130511270421233712) (lf 119311307415701) (lf 119311307415701)) (node (lf 3449251) (lf 135251742343216) (lf 3449251) (lf 3449251))) (node (node (lf 7822230220957683957892) (lf 1008922871206674499) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 35737953558581) (lf 8265096218100487585864) (lf 35737953558581) (lf 35737953558581)) (node (lf 1826911) (lf 1044949473161969744) (lf 1826911) (lf 1826911)) (node (lf 3375425) (lf 972885282657959972) (lf 3375425) (lf 3375425))) (node (node (lf 990895282651873420) (lf 963880281084444744) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12819292335) (lf 118757658837006) (lf 12819292335) (lf 12819292335)) (node (lf 15638241445) (lf 9076734907762302648328) (lf 15638241445) (lf 15638241445)) (node (lf 3441021) (lf 1044953874094161990) (lf 3441021) (lf 3441021)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3383707) (lf 8781695128555888640080) (lf 77978150488493595035746308)) (node (lf 10551960982613777399822) (lf 6420169582758764707864) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 11806208975238779568176) (lf 1130534357884059662) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 16443547813) (lf 1153051256106614792) (lf 16443547813) (lf 16443547813))) (node (node (lf 1188989885655097348) (lf 900827138058944536) (lf 1188989885655097348) (lf 1188989885655097348)) (node (lf 90068884478223274941366282) (lf 6641611578635998052380) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8560262142083443769540) (lf 13288824902) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 9224480056519836713138) (lf 127553416003606) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 11745222795) (lf 954857689941966892) (lf 11745222795) (lf 11745222795)) (node (lf 12953460911) (lf 7084360466799689891884) (lf 12953460911) (lf 12953460911)) (node (lf 8117540287063797563540) (lf 118759068229680) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 3211529) (lf 15570108472) (lf 3211529) (lf 3211529))) (node (node (lf 47832447000599) (lf 711652313672171544) (lf 47832447000599) (lf 47832447000599)) (node (lf 1405154423445291032) (lf 1130481580922486792) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 6376054815) (lf 1130537660848177232) (lf 6376054815) (lf 6376054815)) (node (lf 3522881) (lf 9002902910864219226148) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1089541) (lf 94567664025635) (lf 1089541) (lf 1089541)) (node (lf 1400995) (lf 6420241640352802766872) (lf 1400995) (lf 1400995)) (node (lf 680003) (lf 1130511268542185492) (lf 680003) (lf 680003)) (node (lf 15638257863) (lf 90169483231246) (lf 15638257863) (lf 15638257863))) (node (node (lf 7379382255801213173892) (lf 810733699330375708) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 90673421238059478307651620) (lf 7822284264148849655836) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 129756332327052) (lf 16846340214) (lf 129756332327052) (lf 129756332327052)) (node (lf 16577880247) (lf 972868789043773462) (lf 16577880247) (lf 16577880247))) (node (node (lf 936828446616682632) (lf 900815587818102830) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 16308953267) (lf 8265105209906579554348) (lf 16308953267) (lf 16308953267)) (node (lf 135804653068439) (lf 138002668585016) (lf 135804653068439) (lf 135804653068439)) (node (lf 3424537) (lf 135253218738246) (lf 3424537) (lf 3424537))) (node (node (lf 118208171532435) (lf 900805697045331996) (lf 118208171532435) (lf 118208171532435)) (node (lf 1564851) (lf 138003205914632) (lf 1564851) (lf 1564851)) (node (lf 141302345490641) (lf 1130537662727225452) (lf 141302345490641) (lf 141302345490641)) (node (lf 3391829) (lf 972885283463266352) (lf 3391829) (lf 3391829)))) (node (node (node (lf 11074117765) (lf 109964250185800) (lf 11074117765) (lf 11074117765)) (node (lf 125906229436549) (lf 7379508360984463310872) (lf 125906229436549) (lf 125906229436549)) (node (lf 13490512007) (lf 738675561106538518) (lf 13490512007) (lf 13490512007)) (node (lf 15906726059) (lf 792711603501269006) (lf 15906726059) (lf 15906726059))) (node (node (lf 9731940491) (lf 774708756708950046) (lf 9731940491) (lf 9731940491)) (node (lf 34637904994343) (lf 6641611579735509680158) (lf 34637904994343) (lf 34637904994343)) (node (lf 6510223433) (lf 1130537657895387172) (lf 6510223433) (lf 6510223433)) (node (lf 135256306680024) (lf 11006312484) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 29139004497941) (lf 1008905279020490804) (lf 29139004497941) (lf 29139004497941)) (node (lf 846776247694688404) (lf 8265096203806836424750) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 15101272277) (lf 118760410406980) (lf 15101272277) (lf 15101272277)) (node (lf 3309861) (lf 17181802604) (lf 3309861) (lf 3309861))) (node (node (lf 31337759285257) (lf 864785696119324716) (lf 31337759285257) (lf 31337759285257)) (node (lf 4094074925) (lf 137998104985612) (lf 4094074925) (lf 4094074925)) (node (lf 106994141370981130044981282) (lf 14496628744) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3514795) (lf 1153055656837546032) (lf 3514795) (lf 3514795)))) (node (node (node (lf 9597689991) (lf 878288798956634136) (lf 9597689991) (lf 9597689991)) (node (lf 15637733541) (lf 6420178592157042720796) (lf 15637733541) (lf 15637733541)) (node (lf 114912455614661) (lf 1130534358420930582) (lf 114912455614661) (lf 114912455614661)) (node (lf 131407344877742) (lf 6125057704176870785044) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 25840603750411) (lf 1008895937332641822) (lf 25840603750411) (lf 25840603750411)) (node (lf 105015105872015) (lf 7379562407478526738462) (lf 105015105872015) (lf 105015105872015)) (node (lf 14430134419) (lf 1130531060959739942) (lf 14430134419) (lf 14430134419)) (node (lf 17248813248) (lf 129753513033766) (lf 17248813248) (lf 17248813248))) (node (node (lf 99516071190661) (lf 963875879145463872) (lf 99516071190661) (lf 99516071190661)) (node (lf 93696104730989123407855654) (lf 8265006136212335362102) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 2056415) (lf 1130531063107223622) (lf 2056415) (lf 2056415)) (node (lf 3359031) (lf 8560081973902582349860) (lf 3359031) (lf 3359031))) (node (node (lf 1269907) (lf 963869285968166964) (lf 1269907) (lf 1269907)) (node (lf 4362592287) (lf 747682759824424974) (lf 4362592287) (lf 4362592287)) (node (lf 7852597349) (lf 7674728314962298044424) (lf 7852597349) (lf 7852597349)) (node (lf 3342709) (lf 1153030369411907652) (lf 3342709) (lf 3342709))))) (node (node (node (node (lf 1335429) (lf 3539327) (lf 8781713156148537688168) (lf 1335429)) (node (lf 855771350710796430) (lf 7379400274593406222360) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1441187618913452080) (lf 1130485979774369812) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 7449944167) (lf 107761535320076) (lf 7449944167) (lf 7449944167))) (node (node (lf 10268778631) (lf 963853888912908312) (lf 10268778631) (lf 10268778631)) (node (lf 11745452171) (lf 7822203199355556839452) (lf 11745452171) (lf 11745452171)) (node (lf 8560262142083443769480) (lf 1769499) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7852433461) (lf 6125057705276382412822) (lf 7852433461) (lf 7852433461))) (node (node (lf 11745353871) (lf 1008900885470511148) (lf 11745353871) (lf 11745353871)) (node (lf 11879686289) (lf 7379517379178834346028) (lf 11879686289) (lf 11879686289)) (node (lf 9003002018649834291348) (lf 1062946279485440048) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3326217) (lf 16509747256) (lf 3326217) (lf 3326217))) (node (node (lf 47832447049751) (lf 819738704729260056) (lf 47832447049751) (lf 47832447049751)) (node (lf 499755) (lf 16845438984) (lf 499755) (lf 499755)) (node (lf 15101321375) (lf 138004548747372) (lf 15101321375) (lf 15101321375)) (node (lf 3227973) (lf 9003074047650059616292) (lf 3227973) (lf 3227973)))) (node (node (node (lf 4630585349) (lf 95667175669795) (lf 4630585349) (lf 4630585349)) (node (lf 55528894341157) (lf 7379472332187444281368) (lf 55528894341157) (lf 55528894341157)) (node (lf 1613893) (lf 118757658886164) (lf 1613893) (lf 1613893)) (node (lf 16040911015) (lf 108861181181966) (lf 16040911015) (lf 16040911015))) (node (node (lf 5033287691) (lf 864776894657355804) (lf 5033287691) (lf 5033287691)) (node (lf 130304007577765) (lf 7896107269240841109532) (lf 130304007577765) (lf 130304007577765)) (node (lf 16040730823) (lf 1130494776941264932) (lf 16040730823) (lf 16040730823)) (node (lf 1112522164304265398) (lf 1153018271696814102) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 936845489248239752) (lf 1008901984982138926) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 31339638579221) (lf 7896017207143898185774) (lf 31339638579221) (lf 31339638579221)) (node (lf 9076798002144061571222) (lf 138004547862584) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3490077) (lf 129756331606096) (lf 3490077) (lf 3490077))) (node (node (lf 118209782210711) (lf 774706006990356510) (lf 118209782210711) (lf 118209782210711)) (node (lf 1466539) (lf 1130534357481406472) (lf 1466539) (lf 1466539)) (node (lf 141302345441489) (lf 140754334629998) (lf 141302345441489) (lf 141302345441489)) (node (lf 3424599) (lf 8560226095687728234544) (lf 3424599) (lf 3424599)))) (node (node (node (lf 13221798021) (lf 117657408552995) (lf 13221798021) (lf 13221798021)) (node (lf 10847144912193109418018) (lf 7379517368183718068248) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 8486466154191170060422) (lf 85222217941014) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 892973) (lf 675621311724306452) (lf 892973) (lf 892973))) (node (node (lf 86321394720901) (lf 819744752982736926) (lf 86321394720901) (lf 86321394720901)) (node (lf 25841409253391) (lf 7822203200455068467230) (lf 25841409253391) (lf 25841409253391)) (node (lf 1712273) (lf 1130500274633703462) (lf 1712273) (lf 1712273)) (node (lf 2056427) (lf 14496858148) (lf 2056427) (lf 2056427))) (node (node (lf 46731190509573) (lf 900827140072210486) (lf 46731190509573) (lf 46731190509573)) (node (lf 9002857884217955877012) (lf 7896026217641687826484) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 15101272265) (lf 1130533261996294212) (lf 15101272265) (lf 15101272265)) (node (lf 3227943) (lf 17181868148) (lf 3227943) (lf 3227943))) (node (node (lf 119307280507017) (lf 1008900884195442732) (lf 119307280507017) (lf 119307280507017)) (node (lf 499757) (lf 118757658820620) (lf 499757) (lf 499757)) (node (lf 1876131) (lf 17180983304) (lf 1876131) (lf 1876131)) (node (lf 3309923) (lf 118760543928376) (lf 3309923) (lf 3309923)))) (node (node (node (lf 10134610055) (lf 783715955561054232) (lf 10134610055) (lf 10134610055)) (node (lf 15637815461) (lf 7379409283991684235292) (lf 15637815461) (lf 15637815461)) (node (lf 119311039013063) (lf 11007123492) (lf 119311039013063) (lf 119311039013063)) (node (lf 7449944145) (lf 9002758786880050085908) (lf 7449944145) (lf 7449944145))) (node (node (lf 1215997189164187654) (lf 878297596391964716) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 8781442908838841073806) (lf 7896107270340352737310) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 64327135043605) (lf 1098969578946330662) (lf 64327135043605) (lf 64327135043605)) (node (lf 3219847) (lf 11811618864) (lf 3219847) (lf 3219847))) (node (node (lf 117108525670533) (lf 954873085252239432) (lf 117108525670533) (lf 117108525670533)) (node (lf 135801968320663) (lf 8265105215404137693238) (lf 135801968320663) (lf 135801968320663)) (node (lf 1126021967398977690) (lf 1098987171132375110) (lf 1126021967398977690) (lf 1126021967398977690)) (node (lf 3178809) (lf 118758262112292) (lf 3178809) (lf 3178809))) (node (node (lf 1279038238836817932) (lf 963870385479794742) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 516151) (lf 85221681070094) (lf 516151) (lf 516151)) (node (lf 7315693637) (lf 1153029265873731592) (lf 7315693637) (lf 7315693637)) (node (lf 3342711) (lf 1153035866970128452) (lf 3342711) (lf 3342711))))) (node (node (node (node (lf 1335431) (lf 83572547936280) (lf 1335431) (lf 1335431)) (node (lf 8191210140077751713934) (lf 6420178589958019465240) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1153027620231151792) (lf 738675560972320788) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 7986864231) (lf 135249326424076) (lf 7986864231) (lf 7986864231))) (node (node (lf 9731907717) (lf 734173611149213724) (lf 9731907717) (lf 9731907717)) (node (lf 59926672416811) (lf 7379508363183486566428) (lf 59926672416811) (lf 59926672416811)) (node (lf 14027366541) (lf 16846225512) (lf 14027366541) (lf 14027366541)) (node (lf 16443547829) (lf 972867689532129302) (lf 16443547829) (lf 16443547829))) (node (node (lf 114908697059469) (lf 810743601377476654) (lf 114908697059469) (lf 114908697059469)) (node (lf 1466419) (lf 7379562415175108132908) (lf 1466419) (lf 1466419)) (node (lf 12618104422856248672326) (lf 1130537658700693552) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3162383) (lf 14497120324) (lf 3162383) (lf 3162383))) (node (node (lf 118207768879251) (lf 963853892805378072) (lf 118207768879251) (lf 118207768879251)) (node (lf 516123) (lf 1130500272620437512) (lf 516123) (lf 516123)) (node (lf 1843297) (lf 17181925592) (lf 1843297) (lf 1843297)) (node (lf 3162439) (lf 9076590809066900946982) (lf 3162439) (lf 3162439)))) (node (node (node (lf 2483200005) (lf 98966986424372) (lf 2483200005) (lf 2483200005)) (node (lf 12148121765) (lf 6641611576436974796824) (lf 12148121765) (lf 12148121765)) (node (lf 14295834821) (lf 1071941933398343700) (lf 14295834821) (lf 14295834821)) (node (lf 9076870068535266164902) (lf 6493992582353198022670) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1155085) (lf 900827138327379996) (lf 1155085) (lf 1155085)) (node (lf 8707709976289488486564) (lf 6420241643651337650206) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14966907023) (lf 882795697320525860) (lf 14966907023) (lf 14966907023)) (node (lf 17249001705) (lf 972891878788300822) (lf 17249001705) (lf 17249001705))) (node (node (lf 14161191059) (lf 864790088797028387) (lf 14161191059) (lf 14161191059)) (node (lf 64325255864357) (lf 7896026214343152943150) (lf 64325255864357) (lf 64325255864357)) (node (lf 123709622509781) (lf 135250333057080) (lf 123709622509781) (lf 123709622509781)) (node (lf 3440927) (lf 16376332404) (lf 3440927) (lf 3440927))) (node (node (lf 7896026205551489900690) (lf 864777999537930270) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 2056363) (lf 698136016963354636) (lf 2056363) (lf 2056363)) (node (lf 1153045214564942032) (lf 7231799291609604079624) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3440987) (lf 140751985311792) (lf 3440987) (lf 3440987)))) (node (node (node (lf 2617319431) (lf 123154966773795) (lf 2617319431) (lf 2617319431)) (node (lf 11745419399) (lf 7822284261949826400280) (lf 11745419399) (lf 11745419399)) (node (lf 40136939708425) (lf 1130512368188047382) (lf 40136939708425) (lf 40136939708425)) (node (lf 1957999) (lf 107762072190996) (lf 1957999) (lf 1957999))) (node (node (lf 10537279629) (lf 864777994370547742) (lf 10537279629) (lf 10537279629)) (node (lf 91277957943850287122169894) (lf 7379508364282998194206) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14027399313) (lf 1130511269750145062) (lf 14027399313) (lf 14027399313)) (node (lf 25502253116) (lf 134151425392676) (lf 25502253116) (lf 25502253116))) (node (node (lf 99516071190675) (lf 1008906378532012067) (lf 99516071190675) (lf 99516071190675)) (node (lf 34638441930791) (lf 7896071253637961613364) (lf 34638441930791) (lf 34638441930791)) (node (lf 778323) (lf 1130537660042870852) (lf 778323) (lf 778323)) (node (lf 3309867) (lf 7305658340891777351716) (lf 3309867) (lf 3309867))) (node (node (lf 118757524684948) (lf 900815592649981998) (lf 118757524684948) (lf 118757524684948)) (node (lf 12953559197) (lf 1071941932861472780) (lf 12953559197) (lf 12953559197)) (node (lf 1892515) (lf 8560081958509419560968) (lf 1892515) (lf 1892515)) (node (lf 3285391) (lf 1071971067906097208) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13355901063) (lf 810731500307120152) (lf 13355901063) (lf 13355901063)) (node (lf 127555161342116) (lf 6420241642551826022428) (lf 127555161342116) (lf 127555161342116)) (node (lf 119310502125705) (lf 11812429872) (lf 119310502125705) (lf 119310502125705)) (node (lf 7315726385) (lf 1107966880112902164) (lf 7315726385) (lf 7315726385))) (node (node (lf 87420906365063) (lf 819749693805658147) (lf 87420906365063) (lf 87420906365063)) (node (lf 1450033) (lf 8265105202209998159902) (lf 1450033) (lf 1450033)) (node (lf 119311307530437) (lf 140754334040102) (lf 119311307530437) (lf 119311307530437)) (node (lf 3318163) (lf 129754184122416) (lf 3318163) (lf 3318163))) (node (node (lf 7822122132367603810436) (lf 963886879429279828) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1107986125593821334) (lf 7896161332227578953792) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1810645) (lf 140754334302278) (lf 1810645) (lf 1810645)) (node (lf 3391803) (lf 1107975676205924388) (lf 3391803) (lf 3391803))) (node (node (lf 846763051944411276) (lf 963875883037933632) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12953575607) (lf 891797947900542990) (lf 12953575607) (lf 12953575607)) (node (lf 6778560549) (lf 1153030365385375752) (lf 6778560549) (lf 6778560549)) (node (lf 3375485) (lf 972891882009526342) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 1597579) (lf 107212853870620) (lf 1597579) (lf 1597579)) (node (lf 352291) (lf 7379409281792660979736) (lf 352291) (lf 352291)) (node (lf 1597507) (lf 1130500273425743892) (lf 1597507) (lf 1597507)) (node (lf 7986798631) (lf 7305649320498383061004) (lf 7986798631) (lf 7986798631))) (node (node (lf 10268844169) (lf 878296495806578716) (lf 10268844169) (lf 10268844169)) (node (lf 59926672416805) (lf 7379517370382741323804) (lf 59926672416805) (lf 59926672416805)) (node (lf 15906414733) (lf 16846274670) (lf 15906414733) (lf 15906414733)) (node (lf 7986896983) (lf 9002749780780306956310) (lf 7986896983) (lf 7986896983))) (node (node (lf 97316510998665) (lf 864786790463569966) (lf 97316510998665) (lf 97316510998665)) (node (lf 12282405043) (lf 7896107278036934131756) (lf 12282405043) (lf 12282405043)) (node (lf 135804250415303) (lf 138001863180344) (lf 135804250415303) (lf 135804250415303)) (node (lf 3162391) (lf 114362497499206) (lf 3162391) (lf 3162391))) (node (node (lf 100615582834823) (lf 783712106733486108) (lf 100615582834823) (lf 100615582834823)) (node (lf 1548467) (lf 891797947497889800) (lf 1548467) (lf 1548467)) (node (lf 193520556818512) (lf 1130538761970434152) (lf 193520556818512) (lf 193520556818512)) (node (lf 3293511) (lf 1153052357631524902) (lf 3293511) (lf 3293511)))) (node (node (node (lf 10000343173) (lf 105564056191040) (lf 10000343173) (lf 10000343173)) (node (lf 15369412773) (lf 7822203197156533583896) (lf 15369412773) (lf 15369412773)) (node (lf 1630279) (lf 140747891441684) (lf 1630279) (lf 1630279)) (node (lf 1908965) (lf 972867688995258382) (lf 1908965) (lf 1908965))) (node (node (lf 1206988890263601156) (lf 963856087936163868) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 8707709976289488437388) (lf 7379472335485979164702) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 130855843971214) (lf 138003206144036) (lf 130855843971214) (lf 130855843971214)) (node (lf 17248985305) (lf 1153051257046138902) (lf 17248985305) (lf 17248985305))) (node (node (lf 15944596496403) (lf 954862087988478004) (lf 15944596496403) (lf 15944596496403)) (node (lf 99517816152213) (lf 7896071250339426730030) (lf 99517816152213) (lf 99517816152213)) (node (lf 15101272279) (lf 891820488761327684) (lf 15101272279) (lf 15101272279)) (node (lf 3178789) (lf 135255500439656) (lf 3178789) (lf 3178789))) (node (node (lf 1253401) (lf 1008893187614048286) (lf 1253401) (lf 1253401)) (node (lf 4362575925) (lf 738675560435449868) (lf 4362575925) (lf 4362575925)) (node (lf 827459) (lf 8559964864919107715080) (lf 827459) (lf 827459)) (node (lf 3375457) (lf 8781713125362212110384) (lf 3375457) (lf 3375457)))) (node (node (node (lf 4764852231) (lf 734172511369134104) (lf 4764852231) (lf 4764852231)) (node (lf 127005875364007) (lf 8265042148516679974936) (lf 127005875364007) (lf 127005875364007)) (node (lf 57729796874309) (lf 1044920335768289302) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449927727) (lf 127553281785876) (lf 7449927727) (lf 7449927727))) (node (node (lf 11610988677) (lf 954849988058832926) (lf 11610988677) (lf 11610988677)) (node (lf 131403519221927) (lf 7084369466302363254814) (lf 131403519221927) (lf 131403519221927)) (node (lf 14430150867) (lf 1130517866820010022) (lf 14430150867) (lf 14430150867)) (node (lf 210014640521278) (lf 11140530214) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 117110136283283) (lf 954868679756480547) (lf 117110136283283) (lf 117110136283283)) (node (lf 65424633258023) (lf 8265096207105371308084) (lf 65424633258023) (lf 65424633258023)) (node (lf 1810643) (lf 1130517868967493702) (lf 1810643) (lf 1810643)) (node (lf 3359023) (lf 9002758795676143108132) (lf 3359023) (lf 3359023))) (node (node (lf 237595) (lf 819754097892048948) (lf 237595) (lf 237595)) (node (lf 864795044384964764) (lf 1130485979371716622) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 1990819) (lf 936823494652919816) (lf 1990819) (lf 1990819)) (node (lf 3482023) (lf 140753461166136) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1188963496369373188) (lf 864780748853870616) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 1400875) (lf 7379472334386467536924) (lf 1400875) (lf 1400875)) (node (lf 119310502109321) (lf 13153894427) (lf 119310502109321) (lf 119310502109321)) (node (lf 1657385143260282928) (lf 107762206408726) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 10671497359) (lf 878307491996762156) (lf 10671497359) (lf 10671497359)) (node (lf 4362477613) (lf 7379481350381815316524) (lf 4362477613) (lf 4362477613)) (node (lf 134704738771093) (lf 891809493645049904) (lf 134704738771093) (lf 134704738771093)) (node (lf 3482023) (lf 17181311024) (lf 3482023) (lf 3482023))) (node (node (lf 7822230220957885309060) (lf 1008922877850550356) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 31339772813337) (lf 8265105225299742343240) (lf 31339772813337) (lf 31339772813337)) (node (lf 6510338135) (lf 1130531063778312272) (lf 6510338135) (lf 6510338135)) (node (lf 3408193) (lf 8560172045895129923620) (lf 3408193) (lf 3408193))) (node (node (lf 8117414155484147122316) (lf 1008916277358231624) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12819292319) (lf 138003205963790) (lf 12819292319) (lf 12819292319)) (node (lf 16443613413) (lf 1153035862943596552) (lf 16443613413) (lf 16443613413)) (node (lf 3473789) (lf 1153051260267364422) (lf 3473789) (lf 3473789)))))))
set_option maxRecDepth 524288 in
private def p31517 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1cd2881c29107751e36881878c88fb013423e5189843a1884129447d88fa10f2885c21d038a0d648858084a30f0b2412851858f3e45f412851838e1e46063bd87a1222945fe3ea863aa2bf0d6419c90cf22bd45f63de87528dd71bac3c5517b8bca18ea8bcd0e50fa143c616582508a6710ac23690f08a6314c42b28532a2ef14f48bac4df0a5d181630284fb21e540d62149034800701540c88003010545ce1b1915ea2e3187428a8442a2df452402c87d501061c363de870c86f318c4036844e86ef0ddc1d38378a1a3086c868515f843a457a8b6c1b9036e003407f80a6a2d71d3c38cc7eb0e3145a62ee85d322cf14842275165801a00240d95163801206d28b0c21d04a24424041515f8c2a0184129515d843a04cc0e1835904a606443a887218fae1c821a8c4d321a505ce11e8173069b0d441cf834ca2b707842c083f50dbe408c10251598b2211142955157833a164c297515582ca15e42845153878a0f3c58341bb9e0a071c72e41b7837600540db51519e9e3b6c19d8e64a29f0f9c2c190c2a29b397478281c31d09452e09a8174a077006c065903a8fbf1ffc3aec7df0eb94526309863aa28f0a0416c51458c12092227cc4f90add450e31791418c8a199a89fc0b101c544f60828024a2770ff41b851398bbe009289bc13503693f5e2e485cb0ccd3f567e98fd70cd23f5289ac60120d944ce30a8065226318ec897c6eb0fa108ce10d8033054608ca896c13502f544ae0b8834a9f6702c40884fb18b2215ba7d7cfb11f6619a47d7505383ca414c2b7512582ba4492894c22504c318cc13046ef87f21bba2ddc55d097516e62dd855d0b71449e407877987361e243bc47f186d2202c3b5c7f10ed544962bc840c842b100410a41fd83c607f2891c3f90ccd44862c785b2a23f1384343511d844e0a2c01250ff80b243fa88dc35b04a5446638286eb8dd61e5c2205117802e178288ac6210883108c220511385c2199a888c42300ca110a3f1c7d70fc5443e18f83baa21b089431785e0a217094c884d0310e09147609c851d09d5441e2c684bca20b02043a0c74122071fd43835101a0621f4287fc423088202043cb87f30e0943f62328459174143ee14482eaa1f334d419a8c3aa1ef13c487ac7fd0f531fc43d450f3885211fc878c043087943be2f086cd0d0a15ba876c39b0efa201c3ba47f987ca101a37dc7f90df643ae3e0859ca1d30f0c20450e7878a1b4a218c421086143963f98796a1c7158c25250e1843608ca86fc069014d4376033806d0979436e4cb898f031e261a86cc3cb0da5435e21085e908be10c286ac7150e85434e2c685b2a1a30cd42f580370469433e1c3876f8e961fcc3b750cd851202cc08850cb826a05da81bc3ff206d430e861859ca19315dc21b84a4a18f07841f68183040942ae1f290aaa18b167c861c40b21831f143e387848427079410946ef85120c0c178441d8a3605fe37e873682f305e4006817e883710741ce841a8ddb001c37786eca17f167c85ec6e1217740843df50b986064192393c7f10e4d42de2f58232a13310ac84c50b586ea14bc18f84df02f942ce28f844ea16315dc25450af863e0dca856c04d02f542ae1e2840aa153426c3b850a78fe61f423b9c7d70ee542962148223009e0092851c4df0add42862bb856e8fcb427431d46f78dee1f9284fcc07180a15ba84ec7d321371fd43a050998a4211bc2274749826a012c1a2817a8df31be43a440b583d202d284bc573099a129284ac2390049422e25884af05e11cce8458732a127195c1785091844a0982847c135036542361ee81faa117201c3df508982de0574012416982b205a401241fb8af207ea843c5770a0d42160b08024a1071ebc2cf42158b2a07940878214a0fb078c83e5081844a18d4130478f8f1e1c563f58714a023154c808507b83c641ea3c8c1530f221c763eb871ca0ff1fd43c647ab900e1eaa3d8c72b0f811d6e3fd875a8f5f40a43e046fd8dfa1eba3b6c7b10f8e1db283ec57b20f70f5c0fe5079860e105a83bc7930f7a1d1a83ac3d520bd1c062bd8700a0e70a2482b4005800a00042f484310c7641c63c687f50fa541be17e89d6a0db191432a47d9860e105233fc7d90cfd1d963b287f10ff941ae14482ec900b103c40047dd816e192c82f47d9900a201c3ec46ff8dfe1f72834c3cd208d419e81087f6a0cb0f5420a506381ba07f2830c22704520eea82fc2890575417681f8408a0b71dfc395c7fb0e55416681f8406a0af08dc1ec82b4a0ab042410a50538272084a828c42d0add211642388450049413e26e851aa09b037c12182bc8fb71f6c340504b827a1a2428450498c9e0aa2823c64f0dad411618f904385120f641dd41f183be07c2820c2ff139140fe814877ea07b0f6c0b1840ca07707f40fc83db02f540e60b581dca06f07940cd8212a06b181421e50338e7e40c63f9874a8f0f203c20387038e061e1a3b1c7df0ec51d7e403875ea05f04d4012502d83ca0852815c4df0a111f6e3ed90298ff61fe2813c77d204b201c3995023901a1cee3e3873aa043201c402501f816e0aea80ec415073e0dca80dc3d3082940661ec82b6a02f102c397c805100e1df2380c1e301c20f740fe440f8e021cba0fdc1e302ca07ea206c1e303f50e36207838d081940560ef83c303e1404e0f0858307ce0812808c0a503b9) (ReplayFast.packedGroup 6 0x39a633a8f8a86f33b3473491cb24060de485384a486f301b41bc904920aa0ddc7508e251c7247bc71a4ea186ee3a8476391ef1d85480e8ff92019d96114c76451ff80da41248fecec908be3b428fcc7190de138267048e991d2a3a4c375c61300be00d437590d6a3eb01b48f891aea3df0d6404f89ea9d433a647488e931d423a3c2f4805d0fe546be8d78ecc9cd339a476781d10c0a027c1a689e31d8e394419c8ed6a3c3180425450358a0640d28b7c06d209139a673480430bf63e1e21e854d1d9d39a67668e6900da477a76accb9197615ba734cecd1cd210fc8ef4e6b8b2a0842734cecd23c2010c8e58ecd04d239a422785c9087a39ac2a68e3e9cd306fc74a916f1f0647bc7ab81d10c0a39a48af8f869cd7010c8e5844f06f247c430685d70b9210f4134809f008610a47358025016a0a3c76a4e6b84d2027c09881590a9a0ddc7ac8e6b1c4202ac018805d23f247d48fdce9106c63dda76ac3771d8e3b0c8fb89d305a63b528fcc05d23ea47de1ac835b1d4147d610e883d238a1bd43a951cb80d2472c0068099216d3dfe7bf8f8308be3dea8dec05d237947ce30a8250a3e318b422751ef9ee211647b651eb836e165425e4f759ee211647b6844f0c5a19bc7ba432f852a0cbc1cd51e384e609ac8f54f7f88b2114c7bf51cb80d2472c8f1827304d641248f5ce271d963b0c762916d80be45b27c6cf8d2229478e8e580691d9a3b3c0e780a723c647ac8f6ced10cf63b128f5c06904d2047c71390b71d963b0c705805f026204d4211821d222a02ac728879900621bb28f1c069089e18b48d7d1af1da1472e8e591e31d9d47a631f86bb0d821a1c2f051e78aca12f28f2c3fd06e5478e3618edaa3973b3403491cb23c309dc82a91df9da2116476551cb80d209cc76884591d96113c31691af8cde3b528d4c0c30049468e4049185a05241a28bec58f205945c62ba81f8a2d703bc8b58250a2df3e0422c8f88a2db445431082c91f1b1e843aa82509ecf16342604f659eca11642298f671efe127c33c8f8c9ecb3d9433d8f82a2c31c7400350b7836a06e41ff85952059418e35e841aa0ab18d422750498c4e113a403c06f22d91fee02b91608feb11748b747f38c2a472a30cc61923091fb602b90ce8fd70f3c82447d780a646f23e7c35b23451f3602b91ae8f8f015c8c347c580ca45f23dec42322e11eee03291a88f73086c85b420383c2080a103c1e1040d1ede2bd90628463086c1184235843608d20f9c1df03e507d60ef81f483df077c0f74435884210d2104c1e1041108160f08204849b087412644438846110a128c21d04a1093e10e824e8f13100482a473d8f121cf2398c7890e611d5e3e387568ef71f1c3e2470f8ef61c3a37ac7bd0de91e7e3de879e8e371ef438d46f38ff61bca1cdc7fb07351dde40387768ecf201c3b347b58fae1fb2249c7eb09251e963f587a48e271fd438946e98fe61ba22e3c7cf0b8d1ece3e685c68ab71eec2ad47a38f6e156a3bbc7b30ab51d5e3dc855a8de71ed42ad44938f46124a1cdc77707350a1e3ab8286800f1bcc00346f18de2001a374c6e9000d1bd637a8006a333078c8cc519180be46428eec575224145a603b9168a31301948c4437988560de28a2c2232289447e366911e846717c4119451d885a147288ac065222942e61fc90b8a13301dc84c413b83ce04ea343c6cd0d0d07de0f181f683f3078c0fc41ff83c607fa124c223049119263678648889f10ac22744eb885a13aa108c1e50421085e0f28216841f079410751db87a21b528dbc631236d420603c9080a3b30ebc1d48372857f064c01242538c2a0874880825285730ae41d082bea3af04f40eb51d5815603ba8e9c10102554746308910122e5473e23b842b0a3e0de2853c55d09791d2e309874b214e4522822c3fd20891e5e195817a8eab1dec3aa474b843a108c3a5879704a6110c1a985110371473606b857b09511c8e341851506c61c8a1c5c40307151f2e309912e8e47064435187cb0e45472e0429101a20218ea8e4c5e90c2644c281dc57b2075471e3e087a78ff61e9a280c22504f113e628084f88867108421951c5843a094a8cac21d0c2a46528c2c21d23220b4c8c251c38c264462130c075044a0dbc13051c18c2611028dfc107004943c610e90f0a37b18548c351bba21201fa8b3c07722cd46e625b856ea36f10ac03b8529089d4576030915ca36b15dc28451a380ae468a8d9c3e9217f160485f51b187ee0dd28d7c1c70672433a8d6c5f309de1a42867c35b219e021238bc7f30e2d11f62fd847c8fcf1d54348877b0fcd11f627e847c8eeb201c3ba839aa30f08748c351ab81c205da8d4c3592311469e0e8803f014d469632080a6a30301948c09188a347187c04286830d461f2c3aa450f8d5a0dda285c50b0abe143a8d0c3391319467e0328085230346043aa519d8d5a14c221ec4290879466e07787190f3546662bc81f88e3f1fcc38f519786ba1a8a8cac35904a5460e8c18082810b087404251678c4e10ac23a9166a32717542eb8024a2fb108c1b19171231245f43cf50b38856189423a90b2a323186422047ef8b7a43fa3e5c77b0fdd1e4e3fa87cb0b8d1bde37b8792a2371a8c3f0c7e10fd31fcc3f44087843a015c042c61f223500060428001010d463e210802f086511f6214847ca31b188487f518b8e56)) (q (ReplayFast.packedGroup 6 0x14fc2da5225a24e1b8a911c30b24430fe4178521f8d421b7a90ec6e52433151c90c521b81fa45f290cc5710b69485e189841aa42b03f4178521381aa07f2908c3f504121b7c752c1810d3a0dd26e8c25505d536e62ba81fc9b6b3a946dc806500c636d26dccea51ba201846dc4ea580aa015c02c8ea4a41f17dc7b2520d839644da8b7c47922dd3dce7bf83371ee54826029807ea40f071c7b18741000140be037902ea403188412851fda20a3d928fcc5bd04a147d638680009c7f01c471f51ed87ba05f23aac4ef0ea947ae01787f4a3c7185431d51df81560934376c0eb03121bb28e8c7750eb20aa28e5c7750fee1b4a8d0c4630dd53e3e3048f8ea33717d419d807f0e8208d2219c5f7086546562c9902ca2ff011c094516b8e161dcc1c351318f5a145a721c4691c8543c62f390df8056071c3fa50a98bd63d92838c3f7203540d601780829f6300a47c9c05301013e46290846920a93e3e027843c9f1341c42184e939d2608d27c3c70d22fd3e160e080829f07013481a4f818bea3d923d2c61b21e11c263d287089eff0cdc2fa82349efb17dc2184f7b805243fa7bac31f06e93dce85483869d273a4c0a94f718c3609427b6c6e90e2202fa7b5c1cf21bd38de02e8e369ecb00cc14e90e09ec700e419a82349ec301841ac91c49c6f02ac71b4f5d80ca18542f4845522613d6e3d487a29d8700ec22a8ec304693a5e74b87d29eb30c7c1fe83749eaf0f6482f4f5581b2129a76bc19702753b461fc901a9d87426c3e991488f2b137c7d846f98f2a1be411a49fd93fa264c0c289b89d430f5420a83a905753a7689386dc8fcb43442f587e49d3716442604e998b2214aa74bd09b04693a562ca82129d271c743a24e2586b23892748c1631cd30f6c2bd840c8f2f18543754433807610cc11a84ed0f2d3916310806505963e3271fc2e90c5e424271dc3ff06e9105e1fb84169c73167437987c09c6b017c8c882cd2335389e09a90ac85230a442f04e1f83a2387a711c569097903b60768e2304d63b42711cecd0cf603b41348ec48f1f1a6428245ef8bde02ac01a82a1017e1e3c2184e218a0a05ea70fc4ed02ed387639590149c370e840fe479b80c246521bcc5e923a103b61bc864106f21144076879b1eb63dc48d78f8308ee3e22704c403197f165c373479b81da0de4228879b1c6a38e4030835904a6179c2f48e451c76181471f479b81da0de4761879b197e3dac2f4861508a218ec3e890e5222a3db423b8f6e997f016c228919506b21d4c3cf9115197e11dc7128f7a997f38947be479b88a211b423f8f6f00b646543a9879f222a3e02076c0ed1c4d1c663e88131a1ca4452076c37908a23b340768e991d1e18540988e95222a43943e887190f361bac749479b88a245ec24f8e9a8e331144704847f1d2d04c623b8e9681db0de40528451026203b43cd87191eae3d5402f91c88e333e1c02e8cbf0e32471265fc75320621e7c3e891151ef61bae2f4863a81db04c40768379014a1144375879b9f063d6c8c0871986a647aa375cecd0dd6127c33a8f728dd711443758f5700be184c22090e50fa245ec24f8f5c8dd73e1c228849f0dd60d6c38c87d10c7645ec2f38f911f1e1ac47c947199d9a439488a86751f091bae02e8253238a17943a98f850f3e4452098c0ed06f2024c052845108ee11b47668ed11d8601747be8e2506a606e40db81390b2a32fc65e856f094239a2076c379012602942288ecd1d221c643cd8e1b01da3d5c3758f5481db0874076813108423dea70dce1f1c36387488a85e921ca1f448a44131815601747c380ed1ef600d4098479b88a2029423f8f811eb203b471047199f063d6c71180ed80ba02ac88a91810f360d4c38c81b7040203b2748c37908ee3b3a712c5e904a504c6712878b20621ba48e2813106a606e273dcf630d623d821bcc37904d647b41bc4e4182be04ea71ec5e70c75389601a90d68eab17cc21943798eaa0de48b791e295df3894577818316d138960c3818515c11e7633d8ecc8eab1d5472091cb06f23b347128e350f3a38f2721c4fd08791d568fa837923963b343aa92071d951d5674a8e991d1e3a4402f8619222a46043108e9d0f4247dc315875504a20b0433a91411d351e7603691f11c850de63ce826b0f3a01ac82a83791d9a3dfc02180a704d23b3482a8f65025539468fc80ee8f3b3b348e5879d1d4209cc1bc8ecf1ca204ac9008ec5093e19e47694e519cf64804302847d069a3b1c7288f751dad3e1e30a86211f053dd60e191a09d433b343ce91de9c6f0b248b5479d9d9a472c767806d209247f4036904923e2113c3ce85c90c0a43cc27e8f751d42070c728479d9d3219bc74e43798f3a3e1c8e583791d9a48241358e4104d219ec71b52099c4a38d471ece3d235e38e23cececf1f0e0de48e5879d2411482e361841a8f3b07440df826b1d96017c73d8e511d8e3b0c0998359222a1e7439081910a2a1aec76c5209a41247b6766826923d948267658e7b240f3b1c8d78ec2a40b0f5c206520387f6083a8ffc3ff041d46be1ac91809c8719bc7214f8b864204ea7c3c06d23e241248d743799d9a0de48ff92011d990de61bc81d11d9d0de67c38f8b06f200f42fd854d08793e1e7c391df1d9947be192813a9f17472c0eb4f8786f200f4036844f0b923e1a750cec71da23b0c728915f1dad) (ReplayFast.packedGroup 6 0x31943eb8133038233ac0c8835321214c3e3388d90a61b014c02a8bfd21322f72985c02900023ec404081bf17fa015489c8bdca14b19c46b54e3597064c149799309005207a40f390a51c6a4bfc2f484b5095e2fdc7d8870720fe10c271acb83260a4bcc71a930983d2079c8528bc9175a2f5c01784af25de2f2a983c67b17994c162b181e903ce4bcc981d0a509494c0689c8c52a5e718e413e4e3580524bba5d6c67118ed2e462b484ba970731dc5c1867117592e160558e3497072e0c5cd8c77170a19ec5d14b85895e2e7c25a91c900be2e125c1cb8318ee079c0f490a5172242a4338909b175a1f4c0f481e7214a2e442f5914925e54bfe2578d3ea5f301348a552f7868a05f2979cb9f0cf612bc5d152f18c8a44328f4c223044a09da8c9c4d1025d44e60f381e50a4206d27b2c6110c75360e0f381e90bba44e2619c5f90ca9305e0f381e923252f6e0078011076215b432291e8817b31dc05e8c9897ab01540e0807e91df02ac05f40bd91de02f45c68563008612aa2f7cc8708aa325205ec0bd0cee2f445e786c317b502f65ea88ef182e4c046c180bd0cee12d460040bd80b2108c1508027015619dc2f78d4b009e01346608c33043608cc39f87430e8e1ba438a870d017a04fc03f45ef88ae17ba6c1c4af0cee35926bac463086130fe23284b91ac9305e2b184a9182e17c47b287470e1a2f544778027095e30fc8fe8fb100b212d45fb4c3f8be23d943a3870d004e35d402c845700fe30fc6a3804d185e071c6944c3f8ac6360c0e384ab009a1b0c61f4d838d8634ea6bacd610d8635d260bc1e70ac607a460b92f300fa09d23c6c4310f1a020260bcd8317aa0a84477802704ce4bdc5f280ab25e2305a97bc4b50cf23b3260bc053004e020460b9208a5e31c1c38980be9b07099c6594d138962360a65cc58325a1305e0e381c5182e32f4623804d22ce32dc22b8cb89a1f07a40f292f6998704fc37a4bd58cda3272477c56303d2079c97988ee977f10ac26148ef9a1e4bc41d183b50576079c1d5856303d212a42558429004a08941768d1325ea23bc6618bbf17a9330e14e82a119854bd697a82cd059233aa97ac5690ac615b45f382cb213d344e0f481e525e9343e97883a3076a0aec0f383ab0ac607a40f28d0f1786344c65882a3095212ac2148025044a0bb466688ef05a62fac97ac4cf02214bc61d183b50576079c2b181e925e2343c5e192f519620a8c25484ab08524be401252f583ce158c0f492f2a5e3079c2b181e925e24bce85284aaa5e30eac1d183b505764bd497f82eb25e2079c2b181e9177e4c0c9794bbf97822edc5df82c9053e23ba981c3a3076a0aec978930105424be2980c56309514bfe2b184b509514bf68848080a5f70f9c20452f187460ed415d81e703d24bc40128bd50446330c14e856309524be62678828a5e3158c97852f78236044297ac1e70ac607a411292f3804a4bc621484aaa5df184c87f52ed97ae19c45e148ef83ce07a447788ed00494bae216842b0a594ba682e86d6a5cf164c35681af0a5d4b96113822505d54b8e0d381ad00490bce1a282f2a5c310a425152df87fe164c0d78212a5bb0ffc0cd820ea5b7164c0ce8210a5b3164c0ce8212a5af0ffc0d5820ea5ab1ec42cf52d381ba07fa968c207259f1ccc2ce515ba04240941fa92a1040e195c07284c29ff3137c2c884450a724564296869d1fd706048ad4dfb9fd637ec22b8ff8a1eb09641bb46d98d1e1b6487a92c6a59b022c965c30902594b262c5853f0b654b1e26e84f4a58b0bec3308fbea587133c25242f38c0e0922177c2f307520bba960c591032e1514297519982ca466294dc3db25354afe12a8376a4c7498c36b52bd82ca141a95dc2552573476417652b78342076a95ac57520794ace40586dea5631cbc36f52af81ae07e27b3c0e51ecd4ab61fc82eca557139c09d47d987f21f62954c44d09794a9e372923ca54b0f4c20c5289a5121ff2951c66125430fd42c486e0a53f0c641b2529d87f20c2c20a529b82c607da921c13d24854a461fc9290a3a30a048e846858d0a13aa33fc2fb0cfd424e0729092a5331dd43ac82a68ed30e6c3b48364a52f0954176529582020bc2949c0d720f94a46185901aa51f0a0417d82a8a51b0c64347833ca10b027c0ed812503ba04d403780f321094a2e2a88350a5131ea427a528784ba44ea942c3e90dbd4a0e1fb8414a50315c493fc54706a149f608082eaa4f70f2c34786d4a4f3134c2db527789b215cc2d9527181a249c293ac237068d49ce33086e0a4e30314012526f81ea02d2936c30f046e09d2935c09f03b949a618f834aa4cf1294932c6010879498e3ab8800a4c305f40ee525fa0b21b5292ec69d03020dda92dc40724b340fc36b525781b204ba92ac57524790cf61e5833d0da9494e2ba840ca49b0f749265251a0421b82927c4e3027549362ba92128fb7023c0ed46d18fb61b42925c3d12493192c36b5247846e0d22922c4df0a59490e344834aa48305ac1a5523f80e2009233fc6610cfd48f62c685b48ddf0404377467f8cfe1b8291dc58f206d48e632790690fbe0a9a912c6a10632489291bc3f70831486e200921aa46b408c1034765828e07c219ec765067948ce1d782b6a46310541d482b683eb02dc0fa522f82e21032916d0670da948ae3ab880ca4531ea427852278b16))) (q (q (ReplayFast.packedGroup 6 0x2dc022804708ea30ba3ebc70720fe3df223ac62700120e8c2b483b108ea2f6c260834721660394840810103ca078c4d389b913c616241fa83c9040e1cd439581f28e83002404e804704e91c7e004809d008e01f43eb827500f600242289049013a011c0228049004e0ed41d183ab07621c7c25784b121164204356834721660dd45fe8cbd185e364469481a3059a0cd40e38a368e3f118497f8c2b1d9a459c2fb8c591a4a2f543a08f6283231cfc38f81908faf002404e80450092309466a87d7175a351a3ebc009013a011c0248cb7008a309403d8027076a0eac3eb92ff0962422c68e8bf321020cd4904835322d51f5e8b38c5300aa466c3608d5480f701f464c807b0fae127c99c8b8508c62e8c5cd8b82975b06fc0e09300970b1f5c03d8c99093e352c23084991af91f5e64a807b19322ef43eb802f17092e0e3388d508faf2eb45de8b83178612bc66e805717ee12bc25c8bf925fa1f5a5e1cbad177a2e0c03d8bc31a062f4624c8c9897872f4497a8bc300a60204382903123e64c7a5e8c0e5178719c45e84bad970601ec5de8c99175a1c1c83f8bc297ef12bc6814bad8c6a02040298bf709722eb45e84bf780a64c345fc4bd18ad2158c2b68d13213d2ef633d8c76970701ec64c8b83177a2f2e017849f19012ef633d92ef17792f0e3e38b84977b326424c8d5c9707326467f805917060204383907f0932127c68190d719f52ede64c8569093212ea5c2c499093e350a5c1c02f093e33ea03dc09d00f601c45c18b85263e33325c2c09d00f601c45c18c9922c24cf45c28bb700524bb25dbc615013a01440408705206247cc5db82cb21fe33fa5dbc61521fe35aa5c2c09d00a2342c5e88ce51b3600a48dd4b8380f612d404e807b00e245845c18b851aca2f44672802923192e168b0807b17062e1430990ff00524c1c5e14b85a2c233fc33d8d5c97072e0c6be845d1ab901ee8b0809d00a2326403d8d6519fe2fdc5e580ab26763ec438290310e2e46f466c80ef05820b348a18d6a80f70274028807b08ba184c7bd861308ba2edc88c8bbc8f8f17a4218407b813a014464c8d0b17a23004014919101021c14818807b18be01d467286210f8d01ee64c8d0b18022f4404e9191170a366c8b0807d030201ec31791d5058245028eacc992322014401480810e0a1c5c8ea533f84ae0baa99ed33d08ba46468c8845b1af94cf66b2933b88ca118c6ae84951a7d464622e8457092a352a5f2cbe52322331299ccd0b08c633ea5f5c61b0f4a09441698beaa2c3027403c807d04f52f365fc8c59179a33745de802901560b248b04bbd9f622ef299bc6450c5a199a841d0830dad4cd63d786d6a66733741648bf8a663132c25e50a5a14a3332997c44709111bde37b91aca65b068c0eb532b85ba130a994c1130232027298ac54f0b654c4e0338e22a1bb15a486e809ca607174432a52f78a064bda749c5f506763a4a8b0c0eb0e09441616481c506b24824884824c9b531d048684d8388ae1102687c1e703d2089403c802498f717dc01d910521c131be0e28000987f079c0f4931281d7087438b903104a2093407585c303121ba261bc589040d2e0e22d8c3e908b0f4436b4783a04e10222f7c75d0f0511ce0c28c5a817b45840a9409d970617bc051809d18ee0ed40f383a303d202f40128223056a4c5441440bda6062e0c2f78473017a125405280a3090a114463b8819177a320464a8c870bd2343c1d183ab04ca31cc20a8c7b00ca210c1c082528bdf02f45c19303092a0ed41d183ab0bde0ad411d8239046e19441118271182e360c2f0842b082a4c9c0f381e9108a24f44ae8c7b013e0e0c44345ef817a2e0c9818c7703ce07a42f782230c060104132827104920094215849503ce07a461b9327108930de1da83ab02362f84175901b264e31cc1648c368bdf02f49818495190231dc5c19303017a12545de8d0f076a0eac01a8c6f053a483c3a1871511de17ba687cc6f190200ec6d445ef97c2343c25a84b105da09ac2f74d8b9a8e362c22a8d60a64f17bc640532588b2117c69f5323804a10ac25e532183464bca36cc14b0db14c5698a8bbca63f33943388ceaa63b30041648ce4a63332b41648be4a6070ed41d19303056a02f498c931b8b9e176c32a53199706158c252931783ce07a4214804300494c5614e8c6ea627088c0208024a6230ed41d581e903ca044425c82eca61f10fc5c8530ba31a3352984c10102514c162fc906c8fdf0204383907f0fde10c2981c1e70ac607a498152ff9a8e11846bc52f38d5a0dd2859c3ab076242cc8b38374a377020488487a4a1ab015c8dd87a49b53483c83b8f7c97072e0c6d48c94a14b2f046758cd9170a2f9a5e4c029005e2f226d4cda9195138d66408457190d36a63618c909adf15a42614d219a420bf417d89c69a43270417f89d4986f2bfc17f8b3a981335bc6d4919118112f165e28d211a3a32cc02c85f723f92e7e86a80be85e7012c1794b83817a2e0c61b9305092a2e6e2578b9b08c6117497f4b9b973e11545cd4ba39746118c2328d4297472e8c22f8b9a986f31dc3388c9c970731dc5c1930525e64c240148e35186e4bbc8524c379c6a2e0c63b930525e64c240f481e7044610ac012804b076a0eac258908b26161c14818871f261e11bc3388c0500a61f5c675863520aa42642888c05186e) (ReplayFast.packedGroup 6 0x11d424f81e903c6038c14986ed0f3a16f423c89231a9503b6049807b811a341c04680ed013a0eac03583b500ce0bac1d8807b00da15a42b680690a5a32640f2931d08e211cc04789fc88e7312c1648bdc88e3362c24a847108b235821d8c06d0ad215b4034852d03ca276c4d8808f08e6262a03dc0ed013a01b464c8bad00da01ea076cb83011a32642b4856d093211d424f83b1182e01b4035806700d214b4076879d1b16188c6b7479d83d2078c0718293193211d437685bd124d0ec664c8b83093e11d424c83b10df210ac68782768df332640f481e301c60a4c23a808d1b161bb43ce8cc11a9616f62fb86f887632e0c64c81e903c6038c32884990b7a0ec45d68b908763023464c8b83093211d424f81e903c6038c32885bd04d6079c1d185690756158c1d8856d03ca029c65486bd0d6e14141a4852b06e605f40de81d68b7b09ac1da8569075601b498882eb0cce1302218c5f7007616f2046c08d08622e0c0368477182e113c5cd8545014d2e6e218808d00da10ac5c18d0f187e027464c8499173615a408984c1192a03649824b9b8c7209da38fc1831885120e1ba9080811b01445c6848319322e0c046871f013a127c63b8ba31736027464c8569097a040423a879c974707942b481e9097a4ca40884b9ba64a357422a8d428e3f4c4c046c08d173632641da83ab092a126404e806b00ce0bac5d1871f18ed2e8e0338be08e3f01ac9938c730592022c4eb448397363252046cb9b0ad21144218847f09062e0c0468d0b1aca2e8c38f8ce5097a15a49948be509751c7e5d181e903ca01948b68c0126521c7c0884ba380d6019c672916d18012e0e004803d013902365c1808d176d11d60f181e917450236046847501392ede64c81e303d243745d1c2b301c52e0e86e845108ea1e7437649279a7e33548b68bf28f3b078c0f480e30526248c2f486f90f39248e33d8d428fdf34fc3a08cd48faf15a42b1856d1daa32b43a0c06517051be601d8bbc8ddb32c467d803b17851866032861888eb15a423a45bd8eaa0cec37c4475822612f2238d3331a0510c60288b8c80fb00ec2fb90e080f715a403384c280a33264218805100f601f423a856908e201c42614475975a11c604e849f09321d0203ecc9900f6014403e8471175a4c145d1809c88e301445c88c990862014424a8e3480a311d403d8c99076a15a41d5842b1a1e11c404e807305d62f24260842b08ea343c03d805119c21b0c67a405180f631dc21584751a1e11c404e807700e632641d583b505d62f245e285bd00a22e6c62d91051a5116f65f38c0517ba43540e28bee88e310ac23a8d0f00fa079c0f4847100e60094111827488e3326421584751a1e01ec31383b507560bac8a0856917a21302218cc7708ea326403d83b503ce0eac0f48431178a16f42158d0f08e212c417584af25ea2494012805100ee12641d583b505d64bd4491892707620204383870520621c5c3eb8beb17822f9c62586ed06e22cd23ebc5690ac615b45eb8ceb213e477c6324431886216f63f78c8688632edc63b8475193210ac687849f0b7a10c45e58c810856343c0f481e7004a088c5dc802f01021c1481887a509721f5a5e5c05718e510c621584751a1e10c402b805317cd10c61d5842b08ea343c1da82eb18ee07a40f385bd004a2edc03d8c99093e10c45f98cd50592190449244318446326424f842b08ea343c63b802f01021c1c382907f20622ee47be8431263247e22decbb700f6326424f842b08ea343c63b83b50756014403b807305d62f2497a8bcd005e0204383870520fe40c42188bcb0b7a1af41288cf4979b314c66a8d511a3a186c8854bcb805e10c42de85f304a233ba5e4c62722811f5e66287d71aa12ee66568cd50faf00b43eb4bb788ea31dc3f7809d176e014400c8d5d1a1e01dc0398bcc976f027400c8c7708ea326403d807d076a0eac5db8bb90c4e343c03982eb0252275c8a092f4977302743f78c7700f632645d68bb8976f438c04e87ef18ee01ec64c846b1772188c5db4bb98ce635aa3f7c07b0fde00a40158bcb17922ee423e8bce979732645e587ee978b125424c8bc88fdf32645e28499261e2f1421f8c9900f617e42b486450caa126424f8293056603643f784bd17ca016463d930a97cb07a40f282e900e204423f7c0590fde32da5edc019222d1bb605586ec978b027421f807b19322eb49878c9900f610fc04e8bad00b20204382903118ee12545ed8bf700b2020438290e504ce2f94383909b087e2f147bf8c090d822f3c9078d4697ef10fc85292f524012f6e02c80810e0a40c404e8071193a1e946394bad876a0eac32286230cce2eb425a933e975b15a45d68666978732640f181e901c60a4c1598cb10bee2ef6218907721c12ede2b49141175b043425e4ba3856609d223ac47518ed1c7e1608b8288eb002404e84750e3e2eda5cdc6c319511c7e64c807b00121c7c04e4b838c423e323a0c74108ae11846ae47419a7e116c6a1447580fa11d412587408faf1f5c040471f8bf2191406f865488eb01ec004809d008e01241da83ab0e3e31cc23a908b210242cc5cd8009013a01146094475993201ec004809d016e0114023871f18e611d40248b831737351c65e8d290bee481a5c2c5f71ec526164c2898d029226824c2c151029626125c1c07b0012027438f8c731932)) (q (ReplayFast.packedGroup 6 0x4c4e82d8408883b161c20e531185120c0415b530f833239aa986c3c323e705240f8406b80ce01ac175424387b2090c8f9530b8022008c0bb530787f61062317c62f0ccd44e634e818122714c067c88e6aa5ff139435286931ac14bd626e841ca2570fd42c4912b25414bb6776835b1e214ba62a285309be311546f8520787ea481a969c31f06e14b36109806f20593b763fb9021179538a676e8e2905a63be2866d0cd1f660aea74ec3551d394b062c884baa57b00f4053527597ba0d8c76f52478b0e0fd45e5818f22550cfe19f83ba9d3b0fac1ad82cf1d39490e400840f17a148fe09e81d8a2c316541099161205948e63338f4aa46715140ed509f87b2427a903c28905d641ac0728657240e30da392c7a70e4948be186901aa047408c639521f87f6406a909c4510c75483613e827700d644a2903d023254148063738f10a3ff161463951f981c20ad28f9c0db0569478635681af06e9477e0c18368a3ab06041094d3f8af234fa8e4c589218d461e18f90d7208a1b348c351bf87c60e0420451bba5be298a8d5c77f2155466e1e286d4a3230bd413182f08dbb0f0c1e08a8486cf0d9c36e5187863e41141fe86cf04bd45be2a2819d03ad45ae2c88bf6a2cf1a640b5834ca2c3064c7c8515f8a9a07728aac23d0699196e1158348850b0a1432d82d8a28b019c03781d4a27b3474407513997ba44ae81182049d4b2f747528204a233157c25551178452350a859c3e92165424e9509093186d442e6548cab2089441640286eca1ff1a246be50dd8d9e0a341dd50d787b2091434b8348a1ab0d7c16b50b38fee200c852cbc51a390afe0cc82bea147193c14082a6a13f058c82ac0e103ed410e3448c58a077064c9274f91821644f21ccc6890a7a137c8aa436787320b441b34f8d87e2081a7bed0290dad3d9608691be9ec7079c19090429d870f4476181f09ad704246b54ed582da4b4a761c80523b5390e0ad816d004938ee82d840a9c6b066c5e14dd1830207626cdc3e507ce2b4a6c8d2e30425362e13081da998315046604d83808a46aa6bec237069935e6531818f144935be1d783a1069135ae08180249acb084c82981b896df29545b7818515c9358619186868def1bdc3aa4913921e244c2f04d4386420092612c5771a851e262bd83db184a1edc206878918f6146e0ad802489b7136c28d4291a0c20a441dd4d5587ca35526aed05b071935561f18b3899d70c8c1dd434f99d60d3a6a8c3bb20c20a342f04d4b8f06431a6a3d09b0461350e21b84a29a7f05c40ff4be78af22f9a694c4cb094d33be2a48cee9a4b0f8c82e4d1d8e061022689d0332389343e2a592bc9a1702dc683c4cb2191340e1ee80e1057533fe1ed8c2499f7063c2c3820499eb0c7c12a837299df10dc285425f8bc2337412f837299d70ebc15e4ce5867e0af2670c64f1f81337635386ab0bc1336618f8e3a99ab0f6c2064ccd846e09f2662c0e5098a3a6a660c4450a6119fe1f9867e997b0f4491c4cb780ae4412658c3c525d132762fb8ec2992b11548e44c7b801640ea5f2c69917c931ce1f992728beb179c7b240ed8bea03b2632c0591b051b661e586d898bf139c9604c5b81f24b325eac02b17a91d961e4876498b30f649234c5380ba461a143c21f050d124e21284929897070c8af4bdd8b122f725e5c3ef17952f262c68bc88f3b15cc3ce4c4380763df223ac04708e930fe03b91388eab00e43aa4c2f80d24832615c3dd242530962bc922e982f01347214c0980ee3e423dec0630f7930161fd917c9803416486c47b783c61eda3c4c1e50f112ff61eb81fa978716545e1456d8c0615b25fcc42b1a1d2fde03c905497e7013c8a24beb87ea40948108bea97df0fec96c4beb8b122f74102869d030214ba5f3c40d03fa02c48444be5863e44aa5f0c5890fee200c81290210e06081c95082cd21552f761fa86de97af0f44395902903e2490c8ed4bd182922f3e1e881f0979b095489d4bcb8b0a487a5e4c4cd09812f162c49025204208141ae86de978710040878216978316042ce4bbda3c212925dcc0d525352ede06b9198975b15fc2ce4ba3835e47fa2d8c573099a16c25cdc31f07b249d220ec41d04090d7e81086e10dba15641af8774817b02ac01880bc9723161c0c28204971b16545c1c0ff205927f62ce8927a1761b7a491c3fd1ba120d60cd83ff06e11fbe17682f1016248fa3ebc3d9046e48cc923479d899a12a227cc04d09f2499237cc57b03f91bb61e881f28adb011c159824888f3126c2b74473805a17ac3fa4433a0fe426c2194471a2de16442fd85330aee428a1d8c5770f2908d60348135039606e2076c33b0469023621b849080f70d64129405180a22e3403d808d013b019c994408d9932023403d80ed01162e0c0f385690ac607a404e8499093e16cc1d8842b1a1e009464583ab076a0bac6838bfd19c20b24263892e876335846a384531af103b603d8b831932079c2b481e90116027424c80a3264631dc5f083ab044a4b9449282c918e501ee5c18c9903ce07a4076809d0932127c03d8225004a10ac13586f880f72e0c0f481e301da027407182931932127c23a807b08a207941d88fb326220b043eb85bd0fdd0ec6076809d1706326423a807b08a2127c37681e9076a079c1d582eb07624c64418883500490ec603d845119322e0c076809d0932) (q (ReplayFast.packedGroup 6 0x43a2a2cc2cd186d515e5999247167d51562b384c0a8a71644296545180ee113aa27c0130012038a399c7330b3d513631a85e0a8972c349238b1aa8933a943fb544797ee3e3c13c50c58b024312a22c5c9089d249e493859ea88716045e083e9217951061d3839d069150fe09b8176a86f088ca1b543d885650ee2b384ba9a7f0f6c69f4e4189c6390234ac3230d293fa62318fe8894f3e3c15684a6a8730f0c0f95437844e0adaa1ad1b70d8d4ca61e29328a867016464a54318c96014276bc4e71dad50be2fd843ca85b0fa4991542b8b020fa41e290c293fb16044fe542987b6445c1a583490446390aa13c57b094550961e292faa8470604a0f450184461402a10c2232841447e06980249c830c847204ed786423b5a34ac695223d35461ec8d50a843089413a4ff79fee400422e8df88e671ccc102541f8b064b3c102541d80c201eaa0dc16702ae3e42a0cc44f0ba613aaa0bc06f00e24b4aa0ac3db03c6350e8308d4307753ba616682c91dd140fe81f838ca6470f14991919aa827035c37c54118b060f9ca07c59f0e66081a968c58307ce4b42a06cfa11baa071c739540b8afe145a849d021204a0a2418283fd212550262bc8c2aa80f03fc96d5405802a00240be540381fe4b72a00c0d9099e42c2965c09f25954f661ff8b8ca79b15340b481dc97070f4439590290dda1b5c05b93cc8dc716541fd8b8285af19842c481e106320fbc17d93d90502202439a87610dc608141b182d6a7ff095493e53fda0ce1b5a83bc31927b135e60cf825d06ed2dbe6bc8b6e970b41dc5c253cf8af207f200fd3cf003e17829b2c25523b2248a993c0752121044608893269af34d946bc53fb8af2141a5edc0db02c207da088c01b002a044200fcbdb003e04429fcc4b9096a121a9fbc24900960772086c10d05dd4fd60ef81e114e94f9e2bd816127cd4fce0ca939c8f0f1e1c5e551d58b2a47529f8c699248148961409224a7df063c3f853ed8fee41a26c8c5931b214fae01e81d2a0ab0f7482a539587aa0fe41819394a3970fec74a51758b2645d214cc3c705320cdc19691caa7d31ab40da42dd906a0b7496e53e781ba07e29f2c1af17854f8e598837d16714f861e286d6a7bf1a94272852aa7bb0b0c1b2530f9f224c3c01250ef8c6243ba9edd3bd0fed4f6614083c70735477e18c837f23bd3f863478fe0a2730ff412a83f50b122f3489c8372866740a4369875b07360ccc1534f7d8c9e0f3c7be53b3a0da19149d953d785020f3c3ad839b065a428a6aec3831aba1d9206fc23901bd4f5676393d3a71a07c29e8c14702ea394a9e7c01d002e04421b4c37f06d14f3632582b881bf037c15a53cb8fba1dfa9b7c3f526dd4f261938372a78f0c0412a83fd240d4f162ae84c0a7870c0412a83fd20d54d7e1f4935ea78313a434353bf9a3a1b82972c401021e4b928d2d1a504e94ef6812902121250cf6347814b06790236320854901194eee1ea830d25054ee62bb93a383e2476c09e93a2a723476c34e9390a76f4e2c402927aa757164c9d54d1d87a234729dac38326261d9268ec809101e4e3c68e46c98a8a1ab436451aba71e46aa9d9c5c90ccd4ec618683fb20c94ebe0c387f0a75b0c941ba53ab8a7645d29d4c6611f894e669cc877ca0f30fe483c53a78c4e17829d2c64104f54ae61fe8255060e4e9439d880d17ba4a8434e865725714e9618383f50b1230dc10280e503024e869d08922a7471a2481553a1875e2f329cbc3fd272d4e7e0cd92bea71f0f449c7539d864a2f32912c3eb0cc2161491247f187de1a843f88bcaa737097417542db85b647629ccd025186d4e5e81290211d4a0ebc849539585121f74404873521254e4e32584a6a7231a243625177834616448bb538f8e5640a40f8833923b54e3619d91daa7170f240a881f0a7131dfc9c3c3e308111f761e8872b20521f72849c3f5212533ee1f68cfa8fbb1bb43ee86d6a70b18943575383885a10a42825381808e01141a3537f8696012c1a4537d803e0044071537b8b120fd4102537987ea2f1261bc3f5186d4dde2bb84aaa6eb154c2485373860e41c29b8c7f7208d4dbe204902723914db61e987d8a6d716448285369821e12f29b3c28f019602d29b2c18703062bda9b1c65701ca0bba9b0c437210d091e0b6824706994d7e89e86e0a6bb0a3c05a535b844e089417647df8fbe1b4a91ad2a107ea162491a46978c061952349c31f0d2e1a4c12f51038d9e440a331c6630cca17829acc4df0a724d5e2bb84370a094d4e810935326ab195c950535387da07848129021186e0d84072877504fe0bc29a8c1ab034a00929a7c57720550d861f7858917ba0d841024ceb8d9a33aa76ac57b07b63b529a6c4e70add4d2e1e0840a8a3733fc1ed81e30af63a443db8c7b0a3633529a4c6611b494d1e344813d258d47861ff91e0a68b078c2bd905082e31a642bc81708cb71a2432d4ea58b120fd481290211d494d0e1a3860706954d061ff8372a67f0f6c0b6834d008e07da99ec07703714bd62c392f4a6771fdc36b417182e240aa99cc1810d3a46c2999c31f25e54356301906c8ebf0fcc3af90d4a2ab059c8aa532987d2102a993c06f03650d9e1f590210ece0d9c3ba42a585020a92815c53b205544fe024913ea64b164c10b5323a07e102a98fc315263b1b9c77f53198b2a40da8d8c31f2361) (ReplayFast.packedGroup 6 0x1b3411186c70c0e178431688079a1219c46c946ab84da0994126824f0d56301ca5685670ad6201c354852a900f114402086ab180e3e3c7b5852309fa201a603cc8308aa3222355c45100820eb41d986ab06e608d45fa81cf1ed606dc4038bed1807300c22c845f1a81300e6af84551a892fb62b383ad023640b2403d4a908a201041db83a5076618247c7860509da0d2c12480d90576192c24a8c0308b23624403949f17da337c6168d8706b61a0c8e283390fcd300e680867b1abd2fd65fa8c8908b2342433b949c8d571aac6494bf59ac611546a446ab8d562fc635c8d768d57115422c86ab295a2fa635c8d5a8d571aac31585c900820edc1d283b3046a1ae435a834b0492186c67e8d0517bf125424b82ba900f17942f394991b0e12546d3461b8ce236ba127c271192d09361388807049e09346b3424f900e09c4a5782650262339a126c80704e252bc8188d2d04ca339c1368d0d17be3184366824f18060b2402e8c53049a02143068353199e367a127c27104ca09b44038d0d085652bc8188d2d19ce1b3c1dc85670ac2088c25c8d9d0c360b2c1278be906b643bc6cf4be99b3a3434301866d1b312f7e03087bb06b21e946b3824d294e3672403d4af21ca40c41368265100e2fa45f8861517be31747b08d2a97bf46f430a8bf518a22f7c6038c6b06b646241278c57059612e46334c07a39e445462b4bf58c2a3d848b98d39239e44546914bf184ca31d25f4c26504da52bc40394a10fa641fc5f4860d0c2a2fd4a544be984ca09b4a57880720621b345f48c07237a47141a98bf1181638863188ccf8a521aba605d0e520621e948e283530d9a302c357862b222a35b2605c511088632225f8d4af20621e946058bf11a6212e40988d22981752bc81887a521ca02146058dad097244546b94c0797d20994a5790e5180e110466d4c0784ca09b4a57880729421f4c83f8bf50c5a301a5fac3b3075a09945fa83730856010436786cd0ac215ac11194ad0bc2335c303823f19e21d5460e8235039604d42908e2097eb473c6714be984e2099413694af100e40c43668be917ea18c48e78529236e52b4357835319c646f412782cb17fe4fe464f4bf584ca2fd25f4c26517d22fd6644806518e92fb666f80651abd2fa6132826d295e201c5f48bf517d9301e3388cec97eb12c4a5284b117ea19ec6934bf586b619ec6c44bed97d2099413694af100e40c463a91bd18160d6c5f84be987660eb4132837304da52bc4039031076e2fb41758ccf17d246f41658c070c5a52b40028bf497d32fa41668ced0c5a52b40028cd6999f2cd405189d297db0994a57903117da093c63a4bed84ca31d4132826d295e201c16583b3075a0dcc23b84b91b25201e8188ccf19f21854a588d1906b602148c4824f00ba3404a598bec88ef11dc29081cf100d52ce25c86611a2952c668490e5239e445468054af84da099413887d1295e343466786151c7a345c31d85e919fa181468454af8fa209b413282712942325aa56c6cf0d9a088c21486090bc1529e16484b91805528636786cd0446528421594a70c12178431686770ce219eca55cda5092a3612a53c42b0d9e1b3411194a70bc2183431686eb0ce2354aa53c6030c0e528c30a867719d1528e33b8e3d1b4d52861db83ad2942528ca5494a705820baca55867b096a337aa55ce3d0e8235c46b186bf1aed529ea5494a71a46334c33d8d27096a45b45f854a98c26185466d54a78d9e529c3158666a94f38f4a5394a91b6236546d9c6bf1b6552a61ad91e30bd246046a054a799b6525466b54a38d9e1b3411184290c12178430694a2a94b19ec66f54a38cee38f4a51867b2939528e3028da7092a19ec6c354a1a94219c46b654a18ce219dc6d294951aa6125433d8d84a93f34bc24a8d26a93b363c24a8d7aa937359c6a68457175152662f485e71aad525e14f90e0a92b17a422a9148a9270f5c0fb46f786721bda1c7cbc121824e1a16cc3e505fa102c1c782d8a9230f3c3279082a81f160ca07548f8b06420aa46c78529171dec2ce548982922f3ca43c7b1175952162c783fb0425365e35d86b71b2d3a763308e9ca9071adc35d8f3a8e9f314c47787150e9d520603380a6a8ff1adc78851118c424442a3ed029108951ee71d9014a5630fa42c292b1265142ee2c1859f21762f729e7c3d7279d249e2c08926a8f315dc2824d9187f63642600c3bf05fe193c600547783060fb4a0f434f87b208dc1a747af8b321ebc8ed54758f824e4e39590290dda211405b9392a3172f3c8c58204a8e71d948c58b90a75f0c649d75399a7320e32a38c2ff2695490618f9240a7830f1417f864f24b24d2a893c281224e31ca9add27b0d1e4a2281dc3c903e1343e2bc8d0e98f7078c63d4be582b240ea1dac3db17c903b601b80ec820f041c9ae432986524f021d1c3b500a2192c1d182ba8e9701943a552118b1248423f7d35b0fdd0d7e1f7835e81d7016c0755263878a498a8adc58922b51c8e03287229daf0f0c76b4be187ca2f8285ec581217a1672a37c52128a137a66f4845f1c0151b61e786d4a8d70f340f9519d83464672a34c72b2871519e1ce8374a66b4cd42ce546592e2253c92388daa8c718c435754618aa615142274ed7a62607ca0abc1571dad517e27d834aa8bb0f9c5c8545b80ea44da80fcbd70dda0ebc80f50e987ce))))) (q (q (q (ReplayFast.packedGroup 6 0x1b3c3668223085601ec69685fd274d01ee6698223000609345cc805700f634e4215863904f601fc316824f9a6219a41bc8d2e80ff17a430f824d1732108402b821d0d9e1b3411185e10c06181c6978d3523421a0c3e987d10f2640c432182511a620b04333407b88561b3c36683b90ace15848db85290c6243bc22886af0bc618fc1a982531a59000e12686cd075a0ecc1b8824f04de000c5cc8cd31a5a314430a807b1a7201fc29a8d1f0dd6110c69186310d5e147c69544438c2a015c3e887d52062439438691890886061c1c34535a95a18ac698826f1a5a19bc6938669092a34ba03fc46308ba347c6918631295901ee12680031732334c02b8c51049e09bc69683a5076645cc3a990310e1a1f4403d807f08a2118c22e8d2b1a3e348c6168bf328be3e3a03fc5f51a6a0bcc611802b1f0901ee127826f000634b4157807b0cea34ba03dc24f04de000c6968cd318a245cc3a6907f049a2e6415782ad1a5e2f1c03d853508ba01fc69145358d3a1c8c03fc68d0cd234c203dc0290bca35d2001c24f04de000c03d853519ce318402b8087038a1d4c38687211a9a00bc03f472184de339c04387530e1a07143908bf306561fb2390c26f19ce015c1568bd3005201fa29ac24f0a6a19a41bc8c9a8d57337c66b849519d114d6001824f00f60ecc1d683710c220de429a8ce9189a33b42f2867500aa0714390863b0fa21f54872870d0f7a0e1c355472188c61174355c68d19b514d61bc861100ae021481887d10a6a319c631917b0cea118c22e868d18ad0de636783788a6b015c04287530e1a071400081c50fda0cac02b80850ea61c341c3845108ca11741c485350d1a354c7c78c2d09f630e46258daa8d1b18b4a568c0a8a6b1a742b3856b0a6a35047c784ed09fa13ec34643899ac635246c9862d295901ee137824d17522e545c5861500f618945d7862d17421f1428a8389174d1896367866917560de6157869680f745cc81887d1049a1b3c3668223295a2e741bc949508be2e845d2842b0bc2180c5d58669095e2eba001c24f04de0ecc1d68371049a1b34001807b176618c4357851f174d01ee366807b19e618c4357851f19c501ee02b807b0c62367c635879b038a1d4c38683871ab200042288f8f1b2a13f427d87b4870f118c81a407b80ae10ac36786cd044652b42f085e3070e189403d86af0a3e1aaa03dc07b18d51aae02b807b18b918963668624870f1b341c386259b3e1abc28f8d8c870f1b342318d591a92147c3574003849e09bc1d983ad06e209343668387295a000c5a788072936186c35794a90a22189431bc45d08c63502312c24d07122e82001cdb50c6e000c5d48b951c4a2e72001c6370006189231bc6cd18c231ac62b8c5529521abc288844322f25252001c359038a000c3dd879b1acd000e36687510ea61c8438680030106144401786af1ab118966738c4d19b6335c0e285e923d50e1e126824f04de18341c38ce7172a313466d8cf308ba189438687d51c7a338c35a8cf08c4b071422e8000870f0934127826f070e18ac6cf8bb318d635cc22e879b038a47d43a943878c1a09346da824f04de0ecc1d683710c6e0e1c1ac8b8b18c2315c22e87cb0c490e26228824d17522e2c22a915d173a2e2427e8f8e870f18348e290310fa21d443b985c904de093436789550c4a0e2416083010caa0e1c3e78ba9175e19a45d543878c1a09341c38ba922f62eaa1c3c5c90c1a07143fd86ab070d25565f88d62871318348e290310fa21d4c38687510ee61c8413782f7049a0e2431247cf849a071422e838729360cac5f946ab8656009c12446259716318422e8e3d18da1ac46344389871211448d743898c4a19845d78d9d038a117400192b10711189659a86250d72363422e8ba68c4b368422e8bb4849f093413d863d04460ecc1d68371049a09ec2fe824f0d9e1b342b3856b295a178421585350d561b0436186410c4a201c5a78d7712aa115c62a8d1f1aae14543e7495597322e2c1ad851512a92d3e5d98d7308ae3562403cb9519b6115c66b472399a6314469187c51a711aae215861b0c8218962b3856b085614d41d983ad06e2253c4b886a11a7233cc1ac8c6a8c372e9c6b184571a91093e36786cd0ace189435785e10d764baa126c26504da093412786ab0e46186c5a78631295a2fa4257880697d3352422f8d7a969f186c1d983ad06e21b342b3856b0a5a1abc31588068c37473c5a794ad07660eb41b886b90d52186c68d4b4f97e211545f4461b8d9a1abc35c862b0c351c8e355824f049a11441368265074a0eb45f68bf50e46300c5a78d77187716bc603c4150dcd2d3e22a8c828e47159c2b5853500820e941d986091f1e181427684fd0696092482a87231a7233cc63587b5987a312c6d84723874a0ecc1a594a9075a0dc43468cd318a2348c6118d3506c614540998723169e051c550468da9521a346268cdb183a33c41ae851506722d3a346c35b0d1a31a46078c570bce0ce434187e723111a363cd87510f6a1a3428a8d71189630a2346c35b22ba2d3c351868d18752fb6127826d17da301a616c609182d301e646867b18f12fb6127826d095e31e43388c9e8d570934228826500820eb41d980690d5646dc1b98c07039e14847b5847723e206dc5f69454981712bc6a24c07849a114435591b70856093c13682710d9e) (ReplayFast.packedGroup 6 0xc13183890c06090411f8d2f1a9e34446d394a30fa61f5483f870d04a61d54637800109da30d40378c62871309bc002800304c6088c1b783798cf634021b7c6cf0d9a10aca26426f800a000c13386cf0d9a088c6b38d99085618d430185e0810f000c1338263010e001400182630d9e0ee42b38561044609bc33d86111a023464688842b0c0643ba137c0050006098c13386cd1a1a359c6cc86730856180c9788d9c810f19e433a8d0c80f70014001826304ce093436786cd04462ea45cb8ba1085618d42f086030cee2eaa002c24d00f6000c1338ba904c62e5c043836f0fa24394309826f173a00148e0436fa92a09bc5ce43458a460d12043c00304ce093403d8ba9087e098c1d283b308a2115487e8b9d174a2e9c7c784fb09fa0d2c043407b80f6093e0018267192d01ee00182630d9e1b34309845d00f610a4304910d049e45ec165836f0ce252aa1b7cd11092a3412165c67b0cde345203dc45d0596347c03d94948597016464a82cb1aae0dbc0df81c7038a35246138c5509fe1d221b7c45d0c26016422087a10e1e00021a2c6cd0c660dbc35742cb88ba184c02c861884df19ec33b8ba5092a2eaa129c5e908c6463a043cbf3076e0e945ef407b805e1f4c014d07f0f8d000e0148003192d01be0df912c805318f411185fd005209bc037807b049a1b3c36694ad0bc2094c6a0802f010e186c3618d76810f021c35b8d76810f336c02b8d7325fa021a129c567075a0ecc2b5825308ae365c1b982cb0c82253c1ad86a119ee25c4361852a859733cc68c83b7075a190403f82ed1b5a0b2c49442539a921b0c6ad406f800601ec1268223175217f431e94ad173a00a40378bb30d6e2ed2037cba1172a0d6c8c0842f0c361b0c5da40298d9e1b3421593a6800701ec001824d0c7209ec014806f172a2e747ae8ba104a601745c3862509722eba129c24d1eba2e8430a86cd04a61f448188085238a2ecc1a98e2084a709347ae8ba100ee17a430a8ba70a42094c5d987f308a218948f88bae84a7484c8db406f8052093431c827b00de016464a845d0c260d14127c45d00b21f2a037c029049a18e413d807b0006088c1278cd71a82015c037808720621f441bc84651a8a12bc6a9866904a50de630a8345a2f6094e1bc8d4e80df35043668d5900de14a431891b70bc61abc228835304a5093e126863904f617a4231824f20fe1f4c31d91e30c1e52a41bc8ced19d212bc33a8cde849f000c03d83450712118c2f4918f09da093c38687d50c76478c2e08cf107161bdc60e424f800601ec1a2838908c611ec127850319e21d5460e450388c617a4366805704a60e1c1a981c70c3e30a4291946288f717a4231918f09da000c03d83450712088c02581350716015c129838706a606fc0bd823f19121b3c1dc85670ac210ac99e90ef0a4236521c5c13500961b3c1dc85670ac2088c66d8cf3085646dc8778ce30aa608fc0bd438988c617a41d683b30d3a18441b9863b0fa61f4483f9031010e336c67880770eaa338c60e8521026a07340dc434588c617a401783450c223e2431d43458c0e118c2f486cf0d9a0ee42b3856104460e2421585e121de183431d87d30faa41fc386918f049e13b41a2869a871335cc35a8d62849f33cc61e8057038e0e1a037c6cf0772159c2b08d591a8210ac877402980f6093431c827b049e0e2423d838b000618ac09a8ce30d1a00a42f285e706f2369a014c02908ba478c3fa87d5037e1c343a58fb100de2ffa1c5c62b0a060e2a346c68d0bca179c5ec849f1b4d1a36127838908f6338c22e91328c57338c30f845d00b2460c0158c308717117402c843f295a18343048639049a1b347c7869b091e0cac11b8345092e135c3558ce30716187e0e38c308717020c3fd870b05821dcc1c5831488f7093c1c4845d00b211ec30f8cf10d7e33da30fd4ad0c1a18668978e3c88f70e2412794ad049a18e413d807b0006187c31586b5295a18341d283b308f60d2c5f982af0c321a32355c02900562eea346cdab21e230e230cc45d0d1a19a46d3447b88ba52b43068135039a13f47c7847b0d5636146c386190bce2fec037874a8d57117409887d11c7a19bc6d5461f849e0e2422e94ad0c1a01ec30f8db31b621a3638c8e3c8c3f11748cf4389849e093431c827b00f62e5430f83890d7e2ed21c4c065295a09345d885e70d1a3e3c27684fd17120ce41c48bb3010a1a0c3f3468d80ca114423d87f3174a2ecc337862b175d187e1268ba6871318ac1c44443809e4bda127d4ad049a18e413d824f174218b41c4c625175d093e126863904f601eca56842f06f2093c66d8d6900ae17943348d6d0c5635cc3f984511f1e0e2427e84fb18521f346b8424fa95a182421486cf0772159c2b0822321de18b41278dad0cd23d12127d4ad0c5a10bc1278da519da179402b87f308a23e3c1c48c2d09f630e43e68daa849f10bc334866f0d5636042338f8f1b1e30b427d8c350f9a369a03dc24d00f6347ca5684431a46189c316827b049e34b2221c07b1a3e52b4221863d1a59110e03d8d1f295a09345cc8cd300ae18e422e844304f514d60148080888718341bc8d2f0f9645ea03dccd300f6348c2218d2d049a2e6402b8c94888709345cc807b1a46115c669826f19f214d431184428a6b33e4669807f08873914698407f8d9e199c160874080f7)) (q (ReplayFast.packedGroup 6 0x3c5c2288f15086a40a442291db0d12017c78081cf1cfe312c7708339027a09a41328ef117060d3415088f480bf192c018813d016e10a42158f13083e006400880a70246046c7788e2d0542017c05585f304361bd40a0813f10f20d3c436421b843a086c27744ff886a00d4214842b1e26121c375861d1e3211746e08f15083e204c42e812302363bc4716805f0156027c44a85f309fe395c0188cc289ff121c214803508563c4c30e8f1908ba370478b885d013e10d405b81eb261613fc31945f38ea61d1c8de90a909df3b841328ec8886b00d4214842b1e26121c375861d1e3211746e08f150dda383c395812109dd00d624386eb0c3a184422b84551e5a372401a80b702421bb439584ee806b121c30884550dd618742288f3508ae372478380190022384c01a85f3234e3dac0538e5f1d0e06fc099843509df1f042d0885c886b13bc9c78791086917ce243861108aa1bac30e84cf1e5910d681484ef23b617cc21a4611890e114421586eb1e3e18747918f2908c6370c790842b0d721afc7938f031e4a1a0c30885e903d610ac37b8ecb04da09947798ee30e1610ac00c8011234e3dac72c8c4b1d011c2e21581210236384471b8e2e8def10ac011801100760cdc7bf87450fc646b43488e1f1cb11876215861d1e521b0c790461d8dee115c30e8f3b1b9e520c3608f511e9e3c44138826b1db63bb4976803b231240cc7bf461d8dee115ca4186bd0d86371c79b8f391e0a1874138826b1d9e3b9401d806506b6344c7bf46f788523c743618f168dd7121c21584290d561bac3618f1708a63c82375c42b08521bac78984591e311bae229845f1e451aae21584291e3a114c794467d88c637c2319c429085a15dc28684ab027a192c30cc619179d16a610f8221073514e617e90aa8a531bfc33e44878a52121c2d486330a72217437586ab12fe07ac2158023002210a424480a1112a05dc0a48e788dd718cc2d48539090e14a40f586ab0dd6396c2a9930a8dd725fc0a4855311291aae2d4853910ba134429445a38b46322c64686371e6514e629c85288c6714a42a486328d1b0c3c11b82b88c6710a421690870c3618ca2d4c4870b5214a421487c10e5640a43768845016e192c69446338aee4e0a312c42b08521904052848c8c1b04f45e7453989aa1892243c52907a2121c29c860d0a82153c2a98549130622544bf84dd0c6518de2d585a520a118ce8f981490c631cb43d484f28c1b121c30687c10a82187a306c4c508524e4a29cc529090e131421486310c661834a3a84c50856167430f857d0b0614e447084bd01fe2132319c4c50c4918364bf85770c1918c62948487098a0f442ec85d50b9a177421484ef0f8218c42a085530c3e217444a91f30e62200c422864b1eaa193c489461f8c3e1672318c54f090d18ae1f48408890f1314214842b0c82121a312c5730c19187e2bf85830afa131421588e5097a03fc42a45a98b02167a294c5290b5225ba30cc805108916a631287c10aee16a2294c61f12ea14a42148f1709de1f0430c44ef8e5640a45e784ef23b5189630f89750c3316842ce84c50c31187e2b984cd0c19186e344813d1d8516a6214842d0e5640a45e791db027a1a2428645a38b5e32a42d145298a52186430d88db03ca168c2d4461b8b0613344ba46198c1a15cc2d4c58112e914a630c84c50a52187c2d189750b3a1ebc30d87c10aee1cac4b784ef179d168e2d785a30b5232ac828461f898a158c30d89750b5e32a230dc429085a16743d787c10d121cac5e7813d09de14344b745298a521866214860d0ae625d4a3a859c8a5318644ba85af0a51186626283d1085216843d787bf0f821a24812872b20522f3c3768845027a02dc325937712de4edc8f9893d110e15144b8861911b633ec4a7831f06960f641e9890312ba0a848a7461987a213142d087c10e5610a481488450c961bb405b937712de47cc443854512e212ac2ae87bf204240dc5e5894e8c1b10a497084a50c0f192c2f2c0b70b834414422452988523c7201cc0390bee2e1421a408180a6119404045038b1e16d2241c3cf208d11ee1eb8be688833cd479584591e410e2e2f89496871315c42d9438787a24174422437980be470211ac3530a2208d2137c0592381094e3e890e50c263192127c0590056071c041424d849a116c22b8d44849b2e942298b9c848318dc5d084551739021e644845d171d00166b38d4d08a635fa001c3b7075a0ecc126800304ce098c0028451010e18d45fb94ad049e094c5d484611afe09046c6425388a22fdc31a83b7075a0ecc231845f174e09045d2424f88a22fdc31a83b7075a0ecc5ce8d4d08ca35146a48241a11651bc28f8482800b0014043406f80aa07141c340058446000c1b78603000a098c133806f1a1a34446828669095e3452037c22300060dbc301800504ce0904037824e848335fc03dc6771b0101be33b8671095e3692002c0050006098c133822300de181c1b783791acd01be03d800304c6099c126822300de021c31a836f295a178c12082530cea3534630802f00aa1e32129c079098a094c1378345071219d469643898cf233f468c8d17183e1a0c37b426f898a09ba129c42b026a0094129826f892250d2129c567075a14840e69137020a40b2043c005191101be0028003044601bc304836f191101be137808700f6) (ReplayFast.packedGroup 6 0xf543ec80110baa00642dc45a387f20c0c835442d9dd63d241698e32849b039401188a31dd238a2120c0d50569004601a805f10ba004444f824d098a090208ec3cd23e50046126805f002216ec08e934510ba132c21685910aaa168a2ecc3f5172116ee949857903c60474828824d0afa131402f885d292220b2008c5bb17fa004412684c5023a017c42e93450afa21342d087c1205249ec2f945cd87e6449a2ddc035103e0046189802300220fe43ec83a12529004690b824d098a017c42e80110c4a1b0c2d189030b0224a4327867e8023027c18985d50b9a0064008827d04f60924838909088530404177424d8bb21734214824d004610ac2dd46f787ae4a0a08ec023085650ec02f811d0b462174216c4c50996240c120c581292104762b38561023a1b0c3a2411d8bb2173432a811d0482008c2168d9d0cda3432216c0230cee19a468a424180461bda08ec8f511ca1584214811d048210b4255937d0ac241ec24c8c9a8483239426588f511ca047421485610c9612ac9be83a5003209048d3840c848310a421582410c9e240a47ac56700462efa472c023287923861db88e0915b11642328de490ab0fa4928484789ba052c9ad482587fe084a40cc05f10b91c6607e8ba2882f0f4c20b407f81fa01fa385d3fd254112ce05b812a886b0f9ca38442d8bb2173432a424d8caa128a011c5d50bb2199c25985cd085610a40118101214e129425180d90ca9008e32b842d0bb2175433384b30e1620941fa85890046217438c880d0e761dec1268553115a1662126c8190b422e44456854110a9008e38588250856008c00c8011085216342b984350aa2153c29f84bd0c96206442380a710aa06d4171818500a241441268c5691c3000c15b48d387ea42f23f3c0a1025907be09e80b703dd12ce26684b284830904a4d44b391c217542ec86670966195c26284cb042a21742d087bf11ca1874810821510ba10ac2c086e107de456c46993730fcd2396215915b11b5238642e84c50cae132c373861d23662572433c3cd054207ca3c7c003076e0e9418182b68e1710ac2ca93688dd70f5c3ec442d8cae17642ea8667085a1bac2ec85cd08521c2a375c2150b46236c950880920521c042418902885b17642ea86670b46195c3758215085610a426584890c6604040509331214e15f42c8842d004600640da805f10ba16743df9021229a4a84433442d80460044214842d26161e3c0ba48c5a8ba409c97d48b7927a49ec4b7461f8c3e168230ec4290c3a3c72451c0351145226e01a889a915b131c423489588ba379a443c3811cf921e686084088b37166c3d887648a5b10ac21685450b2614b2436c68f1cc113be2a684ee90bb217401a88c5102710a42bd80d72585201e06b8d3e8c4b154c31247fb830639323fac4cf025d1f9e18383f90b9a004412a841521720e7c12483730d6e09da3f1c28105f632f23e7c313243d1f361e992688f9715ec95747c7813e074a3e2c4571b911ef61e2925e8f770f2c82c927a8f6b02840ee47a1a0b607c23c8c3c5237d1dce18f876f87ee0dc230ec42b1e52187422a8f408e931ec42d04745995632a482845dd8b4617342ee8429085a13bc3a2832b0e9225743b78035116a343c4b2869b0d1e3d3a3b7c05f0dce1d2631287488ea33cdc78283371d9d1d263a2832b0b4617342ee874917fa25bc34d868f1e6d1d262d186ea8e8b168c31286eb0b461894748893c8e17132c38594268be73a44380949111e913be3a884ef0b461d22277c62500be168c214842d12ea00d427788b70be61d144b787558f8240a493d47519d2200d42d18625116d1d165d6897089df168c215919d09de18944a744ef89de017c2d1862512e913be2d1874509de0df43a4c625127913be2c083c509dd1d162c083c5080600d402f874523361a243a493870efa4084942869d0e971b9c3624749878a00d43a286d70c9616041f185a30852189445b816322de236c5e287bf0b3e1314a1347458fee200c381862b0e8a0f8c810842b085a16045e292850d3a14ac8ab855d207a226a3a2d021204a10ac8ce88ad02c61604942916f0d3a234c29887338302404a277d3870efa4084942869d09dd1cb62c092848e4715ec31b47218cce4d22243c573090d1c6695088248e1f0c0c83a470b8e02195237bcd991b4a19c468846eb806a22da355c3fb232914b60ce852c8c6f00d445a4633806a207a308c3f921f517ce0b293fa8b734eec84845b58aea16d22d6c08506b61dbc1c245ab8aba10322d1c5a30c3a3cd22d3c6e71e75168e2d1842908aa3c5a2d1c42b1e4115a68e384f289ff0c3c3eb44ef885610b474c44418b060fb4399421ba35e3c3a03fc4012059017e2b9803500be086c266844100fe13562a78487899a434a03fc05f116e15d403f842b191218dc869407f80be17642ea842b085a16342b7943b097a199c174807f18e9110602f821b085a32ac2dc854f116e15d420f44358ae64b8220fc58d0add086e0f188b709aa15a42b1931480bf10ac02f40358856121c01a805f80be107c10d8c91190e114c2d1441f8856322422a861d192d086e10d842d083e10d42d285ab0add10d6215861d0881107e21685a70b5a15ba10dc6ab0b463cea02fc42919063c7464086371e2d00d6214803508563c4c24386eb0c3a3c6427f85a10f821cac5e7845d1b82))) (q (q (ReplayFast.packedGroup 6 0x37425244f9899a47740f1858d0ae6153c29f8551000a13e42b7917d097a39ac09c83ff267923d6376884511cb02dc325879c91b70fd48129021186e1b840728657179122d626e857f0a310ece1d983a500060d1c34d48438ae649e240cc195033e10aa008c011205d11ee008847a8fe700446c847ef802250a23c9c0111aa11e2600891168ee30044a0d469380224f32331c0111a85189600894148c170044721460380224d42300c011261d0afe00882be8beb004498045f380221a4a2f0c0110cc5146e008851a8b5f00448b045ad80221e222b3c0111ec9147e0088f9088ef00446b5429180220a42239c011230d0e160088be686df00443f7434580224bc212fc01104bd0b2e0088cdc850700449714169802205a2137c01121110876008927083a7004484241cd8022447208cc0110bc100960088024810b185402b85eb005a02148e2811901060dfc74b91e2823317ac7c340858c2a17ac880407b80da11b422783b10a6501de09a81cd0a424cf403b913707fe302485784fd039a389a002cc9319561ae4042807b1086001464986391956000c13b83b3075a0dcc00183a50d7e0d2430181190b5e1b9c63a8c7118fa329c65084b50806087430a881906b61a0c64f8385126a19643c98770823331d435f83b3075a0dcc63e8ca10ace32340398465171e046423b91a7188a312c60a40859086001464986391956000c13b86bf0d72000c042840318ea31c463e8be3194e206402e85ac810b0bdc35f860300060ecc1d28349075a1ae41b98c7518e231f45f18ca71942087430a881900ba0d6c3418085169624d43a6932921361e4c3bf8f7f04620a0c3ad80330fd501ee0028c93108632ac03d800318ea31c463e8be30bd601743f981d280f7210c0028639000601ec13c41d38d72329a043c581266901ee42180050c72000c13b8067192604648d3800307660e941a38c7118fa305419a89e2800b0014421863900f60b2c63c407b8a3e1b3c317400584d201ec0028cab1086324c1b786bf1026074c1a2808683a7000c1d983a5068e074c6228a47171e070460a40878006021c6918cbb1ae235cc61488b50be9021e301800322921f4c3e8909b21ca09bc5c98b9921a22e2203dccab1926000c1d283b304d201ec35f834880f732ac4218c930a3e01ec35f836f000632246388c831032327203dc36f075a0ecc02684fd087a172403d90ad002a04d484886b906e901ee00181bf191231c42398b8e800b32ac4218c9306de00141348086800b182c28f8cab1086324c1b786390d9e18942d785470be6001431790f30c0201ea312c3a5075a10543738caa8c171894421456799121164646451f9956210c649836f0ace147c16f932a8bbb13749ad451f9956324c28f85dd1956210c649836f287517761d283ad1875147e4218255192632ac1b78e3f192632ac1d28567075a30ec25e436f874a0eb41d9863517ee51bc28f837521020dbc16f853f180d0dbe31c86bf07662fdc28f83ad0c6a51bc1ba908100f208941b7860b0c0218e400183b7075a518429f88db04fa422c1788101014e00f42ee460b80060edc1d6860b28c214fc46d827d05e2010c08080a691b70c1c37348b7879e4dc2319c6331a7110ce09a81cb007e10ca312c6390c4922d684e90d09107419c5ee485d86fa4e1a40cc81918f9210e64b8cab0d86324a40fc38126dd206619b8ca09027000c4098cb5198e0ce460c4813a1f20cdc19d8c228e5b4edc57646338006332419a8c3c8c4b000c13e461fa1da101a301c0030bd6179c6634005980600122f9cd0d1a0a116468042cb993e19c464b407b85ee0b2c03d45dd8ac2129227cc0110aea163408284f9075a0e9410987b7205e103227cc011099a15d40f1858d0ade13e406e8f91026f04dc829839d081913e62ba81e30952129427c91708bab0e0c46245bb895213e425242bb80220aec15b80b1212914b600883fd05120c7c8228f6303d20e8c9c08025282e4e6a277c3af07420d1a215c011018e447a02fc011019e46a201ac0110c064bc2011c00d22c5004600887bf00be2f0442e40118856008c01a805f10ba4084396869d204a14b4809818125d20fa400885810dc213bc2dd94650cc224a47ac9397127a0bdc1df90c28b771894011452d89de0044011862511b513be02f85d48023004401a84ef004500462f9863300461774011805f10ba14b4008861f0f7e1f0481090290aa616ec011852d116e25c481e8bcb0aba40dc4a74637851219fa01ac637102600d2391c31f1d4918de0088842806b004431b40239032004446c88830f7e409401187230069008e011842b098a207c25d403591b2004444187bf2042160401a88b503c6165ca488c730dce23fc49088e519564daa472c011004625a45e593c31299207e2c88595103d23661f488a3878a50ac44fcbc1217a1f04814866d0dad220e011842b1105226e5e090c10031220e2ce85a10afa131425d484d9c3a1f02416c289060a0bc23a2c3bf0e89207e008888311b217644b445f38b2a17ca3a2c383081119fe20092148c3b1ec45e045f3804610ac07f84c280ff164c03f45d5802216ee373861c849b1ec48f94019878618aa008c0110baa0c4402f885d004617cc2c080190b4616ec126889b1146408c61b45f38dc6175600887010c6516ee38080108b73160463940198022) (ReplayFast.packedGroup 6 0x22e21bdce610d1e0dea424c837103621240a3886c920f1ef49408837102a255440d4851844a005c0108229036a4d040dc46d98aea003c01087bd090e151c0bd840d07ba14fc36c88f3120e211c48546d98c9e1f2c41b88490db221425d2c14b10d913ae2c68575244e078c3de800f0042177c90c817b09d610341d2856e85a31ef41688888973b15cc2544b999db63c441abc33506ad23d63959029271e4f52446c22504524792409c64f11391fe604f94208fc7027c0ed47bd8aa2121a3b7c5510ae60d42202c225002e008411483f717321012105c20b10f51c7e5c193888d631cac81488f48c6740a439583cb271e4f4c7bc456b844a003c00b8223234a47a2295c85110360fd4a394405844a08a43b7437b92aa22e21b4c6a106d106be112822907fe06bc356837a87670fa41af436787ce0d7e1d9927a86af0cdc76142d3844a0b4416993b71272232c1f385890f42462c3578181030a24cc287894085a72294458889724f60efc1c183e70d1e50b49b793c105fa1fdc454889d21262282168c875276e217a167c14902962292106c1a30a1d082e38f8227044605dc1ab820d114a0d9c49c83e30416418465a83871dae192c05b82a3057a23ca105c2d1041a05dc1b3893907c622941e1887506ae00840078175044a100448b8e551dbe052449f852b041638ac16482cf05a610141af877c8a57453473e853b030e2502168c177041a21d41ab8021002e0b421b3c177041a21d41ab80210e3e089c00b822918fa0eec1fd82d18366232c0c18e7c841b15ac16883570042003c0bb81750e3e089c1148367077608340a38e54841b0c64106833d117108369d788bd06ce137c29d91b50a76137c1f085d70b9e005c01086890d621af4280820d00f6141c2ae86330a5e22c41fd81b2841b005c01085310a5608340d9463387961b541d9c8030e061d121b3c8130d7e34aa168c3570042003c0bb81750e3e088c1d9887f07c60b448308c23196a204c19d8d3d0f7a1af417b91e885a30ecc43f83e310be0f240ef831906ae0084007817702ea15ac319840110de0d9c0c0820b0fc61df43b3877506ca176c2eb82cf05860b4472391131c911f8e17e87f886cf21bc1e481df0632088c3f1888d0d3a51fc1b3920d0efa0bdc3fc488d8792077c18c8223111a39dc1b38f770fee4e32446c6a106c622347278151275622223f1c225044639b47a98151067622247cd86b10d7e3e748ba86a1111918ce43f83e310be0f2411288630b124bec3c1877d204249d22b5c3571e210ece1ab83b307f221bc2ed85d72246198478543b38042003c0bb81750e3e173c2ef90610ad6204c1d980050a924d821abc021001e05dc0ba871f002e088c1ab81b303721abc1fd90610fc62e9419a8813173a0d6c31986b119952e9643a88a5029224fc3fdc53b19251f8e010800f02ea3052357c6af06fe0df443f46af90ea0e0449c43578042003c0bb81750e3e0894113822906ae1abc1dd87e310ea0e0449c83fb0ff6232a3f1c021001e05d4726837f06fa21fc112822306b20d747338e71066e39bc35991e906262052357cc1d06b2303a1abc1770e3e089c114822306ae2e941ac86af06fe0df419a887f18921f8a357c71f02ee0d5c5d2835b06b2175c2ef8875114a0e040a48939127e0fec74290610a761abc6354ba5844a089c1148b9d10ea0e040e18939189a1f8a5cec225044e08a4111837f06fa0cd443f8caf0fc70fec1dd435782ee0894111835706b20d740e1887506720cd473d8f5e86af05dc38f8225044e08a41118357189a3a3c1dd833507c221d446588a502923a9c5ce893e86af05dc111835706fe0df419c833510be21fc74f91f70d661ac48f49079061a21bc3f18ba086af0d5c0bb8875119622940a4893f1d0a2e7643a853b0a8e25045c489448e3f003c00b802103ca078c0bb8175173a06cc5d28ba710ea1c7c4654ba78042005c0f28b9d036608941118ba719a232cc6278c2106c60cec69b8d330d6234ea5d3c22504462e9c19a8c4706b232b25d3cc1b06b230325d2c021173a003c0f1817702ea21ec4548933028e304a5cec3ab03ca2e720bbc00f004208a41118349068e1a640bb4b9d844a005c010822917392e86479886b028e22725cec37117334fa41b94b9785423b4c14e8ef685430a8c1508ec486d30c641b44239813208e413a4b958b22111499847838f0608125c9c31f250d166e2c1859a9087163c4214b8f880245f25c5c4cf09512e260c2941e970f195c85f4b8581fe39aa5a7c2f90ff1107634e841c95db163426685b692eb0f5c2ba8db912ea10324c1c595070b40b4966838492ff006c00a87ee92eb52144948c0492e30f1492c840a92df160437d927a92d31114a29403585120bac82f803505691e861e187a10031259639590292745142628492f90a09257608092ca92ab0fa44a7c3bf27691fa63959029179e412c36a46a387d227f2158c18525e90aae15582b107751a0e7bf86830e7e1fa4351494d86ba0d647cb493d9d5a0d6c75140918136024401249358d5a068c974478d805e118402b878c817f0a8405f49298162011400845d3a05a17461ce81fc84bf174418f85d30b92097a490d1bd22124822489c6450c5a0462481c7f7100240942078207017b2f3c05e86ec91b7162446d48ff8e521fdc47a48e59dae23941c340dd8872)) (q (ReplayFast.packedGroup 6 0x409481088c882ef0f640bb433b9036082442f822704460cec17b82fd06be2284175889707ce036482b82b9114a192c1c18cb08677082440d885f067622941c1833d071a22e43bf902927c2192ca0088128677082440d822704460cec1c6877f20524f84325881301b20f6415e433b90be0894114838102ee22a41ce83730d3a1ab495888bc8413082440d9483013e1402104c33b1152100c111820922ce153416886810d121d2a340c8a507270df41b8c3c51a4a1b52104c2090d120dc43a882f728590dc619d88a9044a4bb47a8420991720cec4548229044608241b888a506921b141ec855106be50ac460437186fa3f82104c40304120d6616886e684130cec45483e3078a176c2e7822904460d24a2083d906be3824460855106b21b1c32a863910264f847a287f70ffe200c96c902520421bfc381889725421a0420385890cae13141ae8f6704110cee1e28403044a083445e837111820e4c19d4371844a083445e8229106a225c1f39423044a08a41b8913b073a22843418be10c964f82341c225045244ec1bb88a10d3a4ac417b82f9286e22721c9c225041a22f4114822305a20f648b38347069222e409e868909ba4a2436a433b844a08a441a88970b0e0cea1afc2f700710cee1128229106a225c19d87f720422f7434e888d18e622821acc8a9117a3b7419dc81327c100e616b80390ff247a4357835f06760d621afc6b71dfd0d6616b80390ff21abca10822506b2072c1bb85cd10750d6616b80390ff247a4357942106b2212477a435985ae1abc0df83592906073c362433b8d7a3bfa01cc56b06be003c0108223072605d419d8edb1dfe39945d082cf053a0a7c2768e191e8e127c78e80391e210cee1af839323d21a0c19d48498d8647a23a8c6bd23d10cee16b869b0042003c0ba801704461af43618eef0b620bac0d98e55229a3b1c786833b10e91a0e16b8021001e05d42ed85d7044a088c1a991e90d7a1adc44683770b62199c4288e531df214447778ec51df63bf401b86170d050e4e1af82d70bb6173c112817723d20e7432a83931dde3bfc77b86b7215e193c424439382ee0e7416b8225044e49f42d8435f86be0f6ca09856a86bf15ac48583930ea221ac43793e110061c0ca3883e707ca0d7c431486f8446035c150c2a110dd1d461c1875123d121be705829f1c191d461118f110d861d421c9c8f32636193c17f8ef686bf0bac437433d86be0e4c19e490f86320cf2485c2d723d21af43598eff1e2216c4446869a920f3d0477f867b1e6523e62c190c691cf0f0c989930c919330dc9b192a090f71ac43bf42eb844a089c20082ea90db160437044eb850219843af42cf859e13ac44442cf859e21b449f43599f4a08941118eaf1f323da473a806106b20cd401b90cf1ee63f243598fc68d5f20fc17f88288d371abc34d484991fa21ac1c088f88d3724cc4a4838310f516c62d888ed05fe24722d8c2fb05fa23f216bc229044616c41ce82d70692418c8f445cd8b9a1a6c49e8ea88d370d8c4a68f948b9b3e8c4a68eac85af1a6c16b85cd041647a42c4864110920bec47983cb118f48b463948498b620fe4476892f124a1b461e7864f098e420a34dc5cd0b620fe42ed85d70416199c8f486390c821b44476892f0d362492368d1e90cc23f1435e8fc28d37131c32786d085af0b5c2d883f907ee0fec46588cf0b02232446385db0bae173c32a86670d3619843278da28b9b16c41fc83fb0bb6175c2e791230caa173446388e7119117362d882d707f20f8411185830b9a23cc47683cb18e6202481486d710524a4c42488128b9b176c2e786550bae16c489182d707f2173448b88e78c9e4b122e6c3cf0b0607842d883f907ee1a3c473892b12a20c642e648e78bb6173c32a85d70b62448c1fc83f711ce193c962891891cf160c0f085b107f20eb41d5869b09061fdc8108bcb076224b216bc20b0b620fe41fb83fb121e239c4ac892f05ae251234dc319079617322d8c5b1074a10522d8c5b1082a0ef41e983d70d3623cc8f4841b113a089411482230dca1adc487837311f20fbc424c58111ea20243e087f18dc21b66335859e8d37193c2d842eb81fa0baa2d8c05120c250841eb83d30bb608940078227044600748f4841b0b621af461980e302263bdc7848ed31dce3d0c1758e31066e0b2448b45b18bb630cc1118e151e12106c7698b970d7a23cc19b8f428ac7089c11483d5286e50c41dd456186fa0c643f844eb89d621d2295c57315d913ae0a8885e880b163490e420b85a20dec16887bd0b9e003c01085df04160f5c0ba84050a8e1a6c4248814880b0b4437284050b1e16c2202c2d10f7a101400782d104160f5c01087bd02ea005c0d9914d1029082e16886e50f7a003c1138017004208a491b852b09d605d436c85610ac60eec1fd81b3229a082a36cc52b254e0b42275c2d10dca13aa295c7bd001e00842a3852b02f6494a295c0210f7a0b443729237002e14fc0dc94850f7a20dc40a852b10410dee372921685a31ef4168883f250221fc49c85cf001e00842ef869b02f62e944b042d18f7a003c01082d106f605ec3e587bd0db20b421bdc2d10f7a0dec36cc6d910290dee16882d38aea49fa168c7bd0b9e003c01085df02ea241c34d82d110920dec452893f02924c34169872b24361dfc29c891686f70dec0a5886d828e) (q (ReplayFast.packedGroup 6 0x51bc3868e6304632f5474541ed9e720194793846b0c4e00b4a378e8b196e3c3a08dc0651e4e17dc08d838b1e8a1264098c78d1e61046e02b873f0e8e40c438687a51f263d2423080ed895e3cc2075c03b0592483c05580eb0e7d03062578f4880cb08ac03282f7049609d2032c1310462188403280c11e3600ec2298f311e723c3c076874d21363dfc3608f4c81db1e946298f49096a38ca060c2310c420194651823502363cc479c860508fa3d34731803701da1cfc3a190310e2a094462991c5058e0b0c71981131c2e0a7406081ed1e1e0d543bc8803054319e436b4235846217ec0988451008610f42768f391ed6181423e8e8b1e1e3d3473180370266070c749421b896a3d22098c23105ee08ac19b8dcd02623cc408d848504363c6c24a84971e8a0ae415089c8843708c419b8dcd087e08d410d4337805a4632118c2f70456092c13b4131826219ec79f41318862385c098873f0f16310c78d8481093e3d142f8838b053e3c3c01b82311cc60cdc7c18f4c886319ec79f8f510d7a04c47a6873f1f01046e31081210236385c719829d00661d3a11ac2351cc610c47a686c11e7108d6310806508661d343cc91c5046a444210dcf2704363a2a481c5211e7123ce73184330fa523864948e6289eb054427a44e189c2428246ec6c529061b2a2e8c211041e15742e841b9801a00240dc48cf861e495a465d4870ec923061f48581277d22f61828289124522e63018bc291530f0c86148a58d5a45da450c3c50e6a4094814877d0f7e4f8420586790b3d227632b84788557000c15540dd8af603722eac3bf0ba922361e993068cfb117c33e488986fe4eba2dec3fd0b79168e17d85a290f300344bf487587ee42ba1bcc45906f11e3e1d288e085330a8c14c474187a24e8a38fd2cd1ac91a6e17d93d68b5b3a442d641d38612074a308c3c7244917ce1e493d2894f0ff42f942af855e129a2dec30927fd168e1e790a28ac700cc8fe452787da477a291c4cf0762388c0f481e7089a10ac012843b21c511e62678e9a870f21e42ce417790ea05dc1ea82f7044e088c15a80e105ee0866113822307aa0ad405b94370c961704444881a82ef21d4113822305ee05dca1b82b920320f7410c883f05ee148a10cc0d905a222920bbc17710ea0e1c10c82fd1061086617e82f711120f64111822704820b4410c892e870f192c43a84790c9621d4113822305ee0ad41ee83d9116224e44228801081e1d9443f82f70ff220fa0bbc875044a089c11182f702ee0e1c41f80d9056a0e7493e45238446142e06c82b888f302dc07085c111610e1e1608875044a089c11182f70b46158c1ea86110f1e001415a8451093e12e41128223070e1d0465785bd19ad0e1e65d85bd1a8105de43a88a902ed0b3e325838682ef0b3c0f581770806089c11182f708f2192c4228801081e1bb405b82b507b206bc3b2881488f3089c0f5840305a2003c01082230572406405b8175035e1bb4398880323b61a243739150859f089c11182f706760f748fc4177844e088c17b824106760bdc11183c302ee22841e18223044e0bac38f889d119d05de17b8223044e09041758403044a003c00b8021045247a4a1080a3000a05dc34d81751246223489d82cf0226027435981b50a46142c26f82b90a4e11e2454c87511520bdc3fc48a98e02082616882090d06229610c885891434bec5c1877e84830f74120433d867a4bea43ac2f705ae21d244ec3fd27fd0b3661b82cd2541225e2ed85d722452226113822301b20ad243ac03911f921be0198b9f21c1218e4588939001e00849e8887e906b47c425e456387f20c0c2b14811878651ea3a5c3e921891cce330912a8c670cec45841af835e24e210cc1af06760fa42c082d10806088c10c877f0dce18ca10ccd1d0dc20f0c204840b271e1f04339859e835f0b3c27682d10676251443787330f7e1f0481290210e5640a480a919b027a1a240d789410afe086443a945d11960ffc1128229250a1a741b942198afe204410c81bf106a232c1f382072026016c0c580bc8e6721bc27688630e661a24761874b2335218e112800f004205d410688628e6721bc4448729204a218c0d7c1af09be14ec81586ad11961574399852e911321bc27683c3202a22743a5c811044a08643fb90250e9606fc41a820d119625041f38583040e404c02d818b12051d2e3fb9025100621d45d68941035e232c3a581c3202521be1e1840312660f8c44b869b111221bc205489da772218a44bc3c3270e21be3bf87850ef615dc4b28863975a2502167c33b10c621bc49f8897059e21d480a94890e5625043bf87c10f2216744998583035e232a44bd42b11130bdc3fc883690df4edc4378888906b0894114883491130b3c4449015129e1cac1f383e30f8223744a88bad035e25da437d3b7044a21bc9c7837d0f8225441068bad12ed21be9db83c3044a08a443792fb270e237441a895090df0f0c111886b91ea1dfa431c2d1067625149db897a90bf41a417f903e85a30b4419d484987ca4f02341c3d90d05204e1f393c08e970f0c381873125f62f3c431814711951bfe112822705ee16c493e86ae86bf13645ce42d188060b44111868307b21bfc344834d027a2f3c395877f06be4ca237fc40305a21a0c1ec835f28591a0e11482230d030d2430d83468a03193c1c3433d8efa) (ReplayFast.packedGroup 6 0x1660f68037005600cc02b848b092237347878f1b1e7e01bc7458521005e3cc40408e33010614d40df81c71c2e21444704057806e015c2378f3880af00ac78d80331b9a07b402b8f3e80ab16ac109405380a60ae201bc0331b9a07b479f802b1e36015401b8057a8663c9a02ac02b1e3600cc6e6802f03da3cfc014c0290e0d00de01b8f3100563c6c0198dcd005e07b479f80811c6612e40c840379e1e00ac78d80331b9a07b479f80550fa21f5412990311e4e1c340378e8b095e12c47198053006e240c5fb405580563c6c0f68f3f0bd2452431d8f27007707b479f860f018100ce0f68f3f00763c9c30980331dd600ac78d82651db23c3c02a94950fca23ca02ace8b00c607b479f802b192a3c6a01dc03b1dfa07b479f813100763bf40f680a8807708c4019c0331db209b477e803b1e4e01548b68e3280ab07b479f80331db209b40758efc807700cc76c826d1dfa07b411a8f3e806707b479f80330fa600ac3cb8f1a806741fc01940379dd63d242168f70806700ac6218f1a805b154c0ee402b805637340168f3f006609ac7754033805a3cfc0158dcd04e609c477e803b1db100b6019802b00ca3732015c02b005a3cfc23e8f38805b00dc0168eea806f1854019845100563c3c02a80851dfa3b6402c80571c2e0ab41798f4d1c7a1f448728451222a00dc79340598c2a00cc228802b0e0a1c3481887d50f3638f47458f4d026a0bcc380844280af015c2288534805b00b477e805580aa3c9c309803308a202fc7bd8e16805b0154793803308a2098c76c802d25dd0156019803788d23ce2019c02b009a3e0c7a685e71e1e00cc6e680371db200b47bf909b0fa601549328f450cd23d2402e91490cea016202ec45d08ca01660768f2680ab00ac27e8f38806f00ac7c186391f1e13f436340339e7200cc015804d09fa09a4932805d1df900ce0158f831e9a3c3c2f38eeb00aa13f47c78ed9006650740428e8b1b9a072c01b40338056015427e8f8f1db23bac7878f831e9a00cc6e6845d005a3c9c7bf80770e7e3a2c818879a80673bac015805509fa3c3c0e880371d161e6c3a6909b006500de026843d0b9e04d40348037004900ce015805503a23bac27e8f8f1db200ec77e804d24ca3d147878f831e9a08cc0198e17014e125c16140558c7200ac7c186c6806709b408f8ed91c2e00cc7bf4037809a31ec865402b806e3c9c02c80551d16046c787802b1dfa07b479f8e6303823d3486f8c4b046237320e0c059006e3c9c7878f3903da3cfc731860509f637347c7845d049e36a476c4059806e3c9c7878f3903da3cfc731845108fe373402c821a80ab015408dcf3903da3cfc2f585e71db2046c7a64055806e3c9c7878f3903da3cfc73181c11db243443a3870d00aa3d343028dcd08ba093a02acf0f03da3cfc73181c11db2434484d87d3006e3c9c02a8f3900563bf486f8e3d1b9a11640218f6b02463cc20e0c0371e4e3c3c0158efd03da3cfc73190df04da373201bcf0f1e7200ac77e81ed1e7e398c6528ca708d200dc76c82631f1e3bac27d84f71e9a312c745946f0c5a42847a484ad0cde3cc201bcf3908d23c3c0158efd03da3cfc73180371b9a010c3028f4d03823a2c625823184d23baa0e0cf6b28de048c3168f31032319bc7a4403780aa3c3c0f68f3f03223bac01b808483233c3c73181ed1e7e43443a3870d1e72302411840559e1e3ce40158efd03da3cfc73186130c2a183c7938eeb1e9211a41318c0917ee09a416f8ed91d1614446e6908121a201540e0813306a6064201bc1ed1e7e015c22e84651e4e3cc424a8f45006e0a8c24b8e16806f07b479f8e63006e092c3dc873f2062094425784b108590b0e0368f3108b23c9a10dd1c3049d046e27d8f8e805700ac71981ed1e7e03ae33d8f310ce2086a015c02b1db207b479f80eb017e385a075c5eb023502fe24f805d8cee3d12015c1ed1e7e398c05f80310056385c6e682651dd646f43a9879f00ba3c9c1bc84971e6102fe0758dcd04ca03ac6e681ed1e7e3bac8de874d0ea61c4c3cf805d1e4e0de47988495092e3d1470b80ab017d01760f68f3f0c123294653807b0c5a0172075c1ed1e7e398c07582c3058e3c9c2338130858f0b0c22892090e0a439402991c08587482438290e512423bac6528ca71f1e0a7c793867706f23d1424a8f30853f0ec45fb41ed9e721b0c7a840eb838e3c3a032c47f1e7100ee6528ca700ca3c9c0758dcd00763c6c23882c31e7d04c633d8f3081533cfc03ec4af00bb19c47a4403b80760174798403b807638cc0328f270ce612e47a4405d807638cc03284b11e4d00ee0758dcd0262385c01e805d059200ec0328f2700da07b4798867b1e7e0b1c14f807d0e7e1c5c07780a90cf23d147a881770bf21af4489832900490a7e149829f260a3d12163cf310ce63d220f6c1311c2e01740328f27095e3d243d2874d21360e2c24c8f44826317dc08dc29d015621ba075c0651e4e00b40f68f1b05863cfc313813108c23ce4798909909623a2c719811b01d6385a098c1ed1e3617dc016805700ca3c9c2b18e17023638cc25881308587019479382358ce219ec0768f4883db015c0328f2703da3cfc11a87a5237a3d2415cc4b91c6508d6016874d213642a41c58e17093e3d120f6c0651e4e11ac2fd862700ae07b471984b91e921e9479c8753182e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1df43bf90210e5647fc98688530762212a23dc58d1786043c9f281ab179247c412f447786ae00141f488db0efa10d43a2882b10720f6499487910a720bdc41e821b10650d661e28425084e07843ab88010daa0fa437987350f0a17142df8b910e8a0d643f0869088e71c0c00c44718842109c93d868f21ed11be45f817f10c10b0e161913088d74f6445544438b121dda219c351102d05fe2c382f502fe5172218c155036510b621384250b0a48ac5e5442b8842109c0a486312619104e18f91e08823309432585e521910eee16187ad0a310eb62108427029218c45e843a583c2109c212855b0e7a08121c5c7370dfa0bd2046c0a301190e16036802486f315d42d9435987ce17142e188090e6a1dfc5ee8205232e4bea1abc54f090d0d5605081268677109c212855b0eae498c381880d265219b4370433791b61df2194d2290f450bd62138423030a146216dc25507fa4d9416d82f485db0c7c9a180eb1ee90bae344902923350b761f482810782187a16bc3fd04aa0bb41d7913885a3409481082cc858f15e40f18445058d0b2e2bc81e30a76137c8ac82c7800a1e52161c425084e1bca15fc4cd220d0aee1fe92ba85730f4484142ada4f64d6c400855729150aa6039904885475104969429780be386c05a42838602248a139c58f0382084a137c39505360a5c71d81f2826f16542bd810d026e0eb41d282130022103209bc1e3026e15ba136c74917a109961e0874a84bf133425e42578f0a1dec3be902107d216043f8897084a714a43ff42518aa2140a01bc58d099a12ea007c00f006d093e0078982846b003c45c4233801e148a118c00f1251024600780908453003c40c4227801e097a112c00f0709088e00784f8843b003c4ba421b801e14b210cc00f0575017e007805e8417003c2154011801e0042104c00f08f507b600787f283a7003c3b841cf801e1a4a0e5c00f0c15070600786028367003c30041af801e0afa0c8c00f0be905de00784a682d3003c2f04131801e146a091c00f0b5d046e00785ac8233003c2b3410d801e147a084c00f08ed03b6007847281d7003c16540c1801e4c5a05fc00f050502a600781688107003c1374081801e087203ec00f03a500e60078118804b003c012402183ee07e41ce80178aba084a007c07d002e008401c8081001e089c111824105d616c201cc00f044e01f411180210482020c04080a9001e176c2e7803911fa195467040a98b2e020437340218152008403e40a980fa020441f4083802e01f40418575001e0894114822304160f6c95a834904ee15ac360808589b24482041c08112d6008600787010071005e03e8081001e08a4111801706b20f6c3a88348802f173c2ed800f00fa1c0432a8081002e008401c88d511fa193c7e085b10d5e1bfc3fc83fd10fe06cc4a481831d7d0206007870105ad01f6007807d04320b5a03ec633010201f41e1800f0446020c205877f1706003c01c4083801e05dc1498038810322c4040800f0bb6173c11180831162003c14981770d06218a041c8fd0caa193c5cb85c08103003c3fc883f001e1fe4104803880fb01f400782d707d2003c041407d801e01f4040808387ea0fcc46a92e51239020600783e120c901f61f0800f052605dc63c800f0676100c14985d70b9e177c114822302ee2e0c7628c770efe1e4c1c68357035d01761ed9412801f017400784cf061e0c242e785db0caa3d1c79985d70cd648e2037c0d70af6165407f85d280bb003c187800f061201bc02e800f0b9e176c32a807705a21b9a037c05d001e173c2ed865500ee18cc47e864f00de211203bc4cf239901be401870300ba0bdc03788fd215623b2037c5cf0bb6195402e83cf00de200c38187ff0eba0bdc05b82a9251e0e54205891c80df01743ce86e680cb4084951405d8626003a00fc133006200aa00ed021204a162402e8204801f0bdc111801f107e0f14007801d106e0fa44b8840b0c9e1dfc41488f50e02206a00ec22904460d24344942c801f089c1d2801d073a005c00782f7003e01940378625106e20a432783150b9e176c32a883f04523c244b8837d07060f9c41d881505ba2082037c8290c9e173c2ed8655107e0b443738f4680cb007c41f83c505ee088c18083dd07b220c419d883710d642aa00fc01f082610442ed85d70b9e0c1c18688310caa20a43278c990e42418200fc5db0bae173c11285df00ca0f4c20c889707ee0fec1fc883b1042007c418866103c23e7c7258fdf1d3a0f3c186882880cb0c1c18688311052082c42c84830fee018e81085b880bb49745ee405989be14dc2974057838a371a029c3c5103d00ee12b810c806f042408180250c064e72019c36d06d60eea017c13300b61ba2015c05b01563942014c1ed1e7e00ac78d802908c6373422f8f3108aa3c9c2578f4900663b64136802e80673c3c014802b1e3607b479f845f1e621154793803b1e72118c6e68037039e07447458e6321a21cfc8188f611dd609a40198efc806f3c3c014845100563c6c0f68f3f08be3cc422a8f270076118c6e6806d1e7200cc77e826902463bac8d380a71cc60034868873f20623d847458521096242da019c1ed1e7e00ac78d802908be3cc422a807d1e4d00be3388efc805300ac78d81ed1e7e00cc6e6802f005207b40158033006e015c2458f311b9a3cfc02c80530321) (ReplayFast.packedGroup 6 0x30dc072817f08f2216a163c17f2526216a0e4c427084a3d6c1d6416582fe164c1b8813d02ca25b45f783fb044a224c109897d03020eb439281c882cb0fa41b8813d0b2605fc1e284090efe1e043d38727075a25f40b288930392060429d82c724890eb6210842709e50dc60bf837112fa11c4734894683db164c21084230d560feca4980b1042607b40248f170a423c4a1b8c59302fe0dc4112896c86e3137c2bc817f205614ec34492e706e2256a1c4c23104250a5e748829686d3139c0d3815b1f150bd632b810108f10b0e0bf88c30b02109c21282f506d20b0c44c436984020e2217ac17f1186160417a8899002e22fc21384250d4638e4039836910c205ec1c088a7082622aa1b4c593033a40dc620835d115508262c182f4802f08241d68899002e0da498c88aa875b08240bf83ad118511f63df859c86d31614213842306d10a5e14b897c88df06540cf805e852f11c44a3420f81e21742104c01702fe15ec2378bb701ae40f43e593e702aa03dc10788e90b0a25f44a381e10411083e09e83ad08f903de0fe839d01e2083c0cc8297035d03c607b80f1004911f621388df26b62332237c017086615fc17a847d08dd0ca60b2832888fb0594411832983f64f9c194446f90963a44238883888d70fec09143ad83c20eb2219c17f10b50ca68cc839f01962f940d78025073a15348a2820e849f1004084820e8413108421384250d1e0ca200ec2550039005e00b886102fe224c2bf84270846082434e940b0dfa1f0c0bf859d112508260bf8893041205fc449857f0842109c21186a110fa093c445847110ee0f6c2198181116a1eb43d384f309e204f4344926888670c7c0bf889306ea0ffc17a8864849f05fc449857f076a21dc1e5824f11020fa4216c89f21850bd621384250587078471c424f82fe224c1da8877079615fc213842507ee093c43281e107ea1d5c1ab880d10021efc37082518db21b5a127c3d7049d08262bf84270846502c16186fd072e4aca00bc46b030a005c44c818711560ffc8ea4073878a01ca00bc511086615fc235842d030a061c00b82090842109c21283c51c7201cc1288c7f191e070c27e8c108413060446b894b07fe3a520bdc3bf070601ce2138425070e0e5c71c401787ae06140c08017081a15e417a88de802f06040c2807307ae05bc02288df03fa0fec00b4073830206141eb81870afe01cc90188df11a215e4892907b019600942ce842708461efc3d5940b0d3a43d2039c18100e608248e588de80e7060400a807300e211bc0bd877312a511be21084231e2613f4790446b8866108c213857f0a321bf43e1859c886710b40bf88c312fa16140bf843308fe23a2219c17f19fe251c2bc888912b60ffc42d87cb02de0574041820f25ae0a5c0e0408381ee020a112c3d707f60892216c17f085a230c0bf885b28260f6c4238946885b0eb4276851104a1101603694450a6509460bf84210846323c642825118fd0eb61ab87bf17590bd61fd801724090946234855482ff14ac37283bb02fe109c211896705ea22042c2825111ae48ec4a5836987de1a8428b86fd256509460bf81e10776259c2c28251084e1094379847108660b0c21688091276060434e894b18e63d6448f42f582fe0bd445983ad04a10d5e21384250b0a1dda17ac2510842109c1ab82f50f5a1e9c27942f5877605fc4b38585084e108c17a851911ae06040c3858f08dd0d5e2ba825102fe04f40a58cd512750b0e2138423058509460bf846b04a21b941ab858f043a486445d435788fa09441ab86e5084e108c20288df113233fc1eb8bfd119a48dc43288d1030e0fbc1b4876d0a31101637284810aa249541288405117512061fa847d04a20d5c372858d0716222c43085470b6911f63728251077622fc4bc85750a8e48f21abc3bb0b0a162445f821d11c509461dd847d04a215f42c2921d12f10946128847d06ae154420288df07ea1b940ef8427084a1bcc3ab880910024e4436f425188fa0d5c372857304a10d5e23e81df077610144bc888b0b0a120446f948503020d5a240c58508ff0fd41c5c38b172111f60bf846b88d6258a237c825129511ae2a38486886716141ab43bb8a7e121a1c4c81d11661b8c44c4357884e108c1dd433ba83215ba041c0f101061f2a02cc58b00b10b4e3ca84df03d2079c16981a1089a4912169c0a9004a10ec283417f86ae1dbc1ab82d30676134c2b992c902fe11bc44c84d30ae64b24219433b89a615cc96483e902fe163c421912107121ae4014846b03be10ac19d858512f111ae45f86a108d50e262a3838888df0d64237443391c616140ef83e906750d662c481e1084e10943bb83590e524c321b3c8db11fd0b4e1ab8573086605fc4308547111613642b992c9111e077c2108427084610942c287a30eae10b43d486fd101a21f427985190a2e47fc0a881810d3a21c47ac887682ff109c0bf87cb282604f41ed887705a6151c9ad888a85a705fc2ba843282ff0b4c2ba84d325920d9c4bc941302fe0e745c688de86cf01bc2ba84d32592504c1ed836702fe11c4466436791c60d9c4a1447b8d5a0b2a23bc87b0815097e2b981e50b1a2f0c0878bc904be1994a288525000a15ba1abc58d0f7a0d5c40b8573000a11dc41181e5044615bc40e847d10662f0c087847b0272097c292933c88fb0f0c1f482fd0816)) (q (ReplayFast.packedGroup 6 0x19b48d943978b720e46810847c871740846398361842a276a1acc87b0a710d1602d80e705e31cac1a240e985f242aa00fc84f05e20a4c00f89db0cc244ac95188090e56203439d8c3701d2039c1a2870113550d1600783d1179e07cc09980311ed90bc64e6801f13b60b4e9518f7d101109be1fa81e1204a40841b0877484870c7c5eb82d2815b00940e680b4803f007c17b80ad139a0f3c17f89f707f24ae44f79353116d03be18f9138815b007c12180ef13ce0f2c1ac89f7278e02b41be89ee81df0a1c4fb83c505ee090c0f180ed13de207c0778996848726ac1a289f707860bdc2c483f504de2734144824313ce3474370865705e21f749c7839d00324ef43be42f187ea1cd43bf8c37081203941be82f107fa27ba137c9ab068a27dc1e182f707ea078416790252042232412a89ef21660d84422826f0ee90d164d583f905ee0f449ca89cd059e4d4c9cb89ee859f1ca43fb88671089007e1a2801f13ce27dc1c58a0307ea0efc167438b87ea0efc12b840a803f007c50186e5060e3bfa00fc34513ce0f2c00f8359139a0e26327808686e305540eb435987f20a241818d03277a0d5e325933a859f0cdc205401f868a279c4d583c9058216241fa884f059e27dc408932926461dfc19c872b27323b5c00f8782859f26ac160884f272a0b3c4e64345868a0d5c50192b5132e0d644fb9329078a207c3be89ef07fa1c8a1acd2b5132e162414389cd079e193c36b87f72052409416990c713dd0d5e1a28357285627da1abc287139a120c3fb9029204a0b4c2bd89ef207a47244cb434593560d144e682c1109e0b3e00783cd0906193c3fb88010b82409420780bb26f630dc16781f0868b0b041fa884f050e27dc1e1840b0efa1dfc812872b26f630dc00f86ec859f04cc015401f801e007c80a428786063b42121c3d905120c0411b90570c0e4c42056c2c107ce0bfc4e693c713de02b44f3823704860f6498882cf1355090e17f89cd05ee0b049e389ef015a279c0778053132d03be1ee823726220a24121905702c60d341a383a706420c8c2ff9207068a0dba056c58907ce07841df831926be4bec3c186590efa06348128775186e02b4077871b050d0ca61ce8ea485a71cd44048bdd26724dea163c5770e810a5e2658410802f027c094400f801e005c213842503be160471c41ff81ca3a6a0f6c6990f9905fe35486a50071003e0bf800f12fa07fc44981ed12da10ac00b42258c962e2a007c17f03da25b400b85770786077c007877d0efe0d5c4b28980801f05fc0ff8893002e07b44b68955128e1a6411293290f220a5c17b895b12220c7c17c817312622f340078923051e0702161c59501fe133c260429782fe07fc449801703da25b44aa89470f22256c18f869918b108960bf81ff112607b44b6801706b223a20ffc17f0586005c0ef8427084a1d5c40681ff02fe0b0c2128427002e077c3bb877d0e5207b44b683c307d207cc204840b016e089414b8946844b05fc11288e903da25b4161801703be10942138757101a4a1434e837d273e256a112c17f03da25b4161801703be10942138757101a4a1434e855b0e7a1ddc3be83c307d20064112937b186e102c498835d01ca0bdc9b2895a858705fc2c4858511d22604a03885a844b005c0bf81ed12da0f0c1f481df084e10943bb87570ab61df4406873d0816516437041ed82fe0b0c449822517de23a42c48433002e077c213842503d90896219817f002e077c2138425130216140f6c1ed0eae1fdc4068c7320d20892161c43302fe1b8c474858907ea0b0c1c589808587005c0bf84330dc623a41fa858903da0e94394818103061d944ad89470d5a46c20f6c17f03da1b8c474429782fe0bdc17f82fd122241cc49842178a7a085a112c911217224c210bc57705a5082622284cb258106460aa819081bb15ec06e41ff98e624c206ec4d703c616445ca80dd0ade03d407d84e7004907b60f08427084a110a0e4c3fb0b260e24355417b87ba03540ff41658b2602fc10b401d803a1df207bc7cb01ae15ec9f3815501ed04de1eb83fb0f6e1654039902c8107192c4b8403d816207548a2803d0049017e0b181572536017c0d0808903a901ce0828136802f005c1618165052e020c0bd807304122192039c17b0b264b7c43e807311020fec11292cd111611c4098887680e70fbc2c084270846109471c89fd00e6323c642835d0a4231020bdc581084e109471c8545191d020e14b8581084e109410480831c724a4c0bd81ed104505ee09e81c9084231fc64784fd1095020e041847102f624ec1ed9413108105ee2138581084a38e41c88087072e42f4336942a8107020c0bd8962810715e4104829702f6235c2c9884101ae020c2e9417b884e10942c08e39072216743e090290daa1f24381839713fa17142e185bf02f61e4488d8690852f160414b888f10a64a4ca09896707b605ec4a142978412238c748894308e20ca44bc41c98842109c2b4859c82cb0b0c00b817f13020594449829702fe2ff429e85a682cb05fc0b281c9128e0dfc238895b08f625f20e4c16502fe0f6c0b892ff10b625f40e4896d07d20e049e0895b12221ab418f830f01aa415c34690d70c8e476412d8038839305fc94e893107e61b8c47481e10b120e940e181c882cb05fc0b288e90b120b1c4b69425078a1df49af90250cae) (ReplayFast.packedGroup 6 0x5742efc0f301f20092193c3fd03c60f7414480d5060a0c9c416452981e603e429445db886a29ea2e9c43514f1174614485bc8b9f0f0453244298cae10a22d8c5d7004916b6051812e8b270f542a0c311250514be22284c28a1f022c09644e7812e04a2270c3132035130e2c8915a891b0fcc50b446d83862132218c161086111768fb91fa868319e4287433f86820cfa224c3d90b59108636684e0880b023c00f43e188da1012141c28905050eae1fe8cf4844f0ff411342e187a223d215bc3d112c90ab61f3878284ef0f9ca0f421b87b2086a08dc1e3023508ee1e1838a8423202439a92a103ff30dc32b81fe841f051c8c540078e3a001a0e8c3d90125033e17b809281870f045a740bf8b260da40e880cf018603c405f821083a3164c1b481d1041e02fc07880cc83a30f6c0b681f6819b40b41d480b4815b0f2c8a940a7878a0e1a047c0cd2172023a049d02924961082047c2e1019a0c341ea9283015a023c066830d0a82024c05280a7274902b606693bb0e02023c0568067000a0394066830d07aa10541d483ab07c20fec7d983b120ae176c2e880df898e503a056c08f0e020014066830d07aa10541d483ab07f6037c1d880ad00e2420416f90cd199a499422e85da815b033418682ac811f2e5404740a7a1020c341ea82df0a821054247848d07522f7a047c0cd061a0f54941808f2102033418683d5082a0f842c884c30979023e00280cd061a0f542c884150e021aac1d383a90756037c1d8844904ee08dc1388f8f014e023c05684e7032e4aac0e8852f0d3a08ea053c0a702f2171c2268e591cae397c22a85da84ef09dc15a82b7093208642604449800a033418683d5082a0eac1d883a901be1c04156c27504f608dc35b86c30b9e317c930423b8bb617441fa84c7124d07360e682b4843319143118666842f071475b41bba23251e20bfc591042d04460dd8dc6812703342d8809307aa0c34088830d0c82112413b823b07aa16442228cc112d20ab49ef817f09ce0a342d582188b630f5418681110c8209ec03892830891044620a928307f60442298cfaf0a1e4014338900a8a1f19b433b9006898713142c88b870985122611b8d6f20ad112684091290a6110fe7398fa103863aaa170c2e108360332170c30d019906c612e81b10a1d0b7e84086c30d6e18a4993853084db10fc24440cd8bbe0b7c2d889f5197e16c438089a50ba64bfc06689f3098e09b479d85451321033610480cd02d10b7e2d889d5057b16041cb42458b3a1ec45e840cd85120f6414985e3048a194c15b85f1057a033476d8451195632a4195851105c20b7c3318eed08923ca48888d470f3117c61ec904c8ac70c7c35683fd0ac63dd41a5937f219516c62d885d28bd70f8c1f289d28bd3459486545df8b2e1b9c2e9869926b2177a27cc4f90e21179e5b88aa527162d4a2e9c5d30a7632fc79d45e18a763cea2efc00519520ec22e9ccbf0ba6151479d45db934e27ec9db89e288bb11742ed84550f89176e79184631b8511767898f1908ba37022ebc1e72699174e380859702f2171c3738e648b9f05e42e745d1933626cc9db89ba8b9f171c72e40ad815a033401245c7930a26a44ca814713c917167c792650579038682a81e30af603842dd45c3836206a401245bf87064d7a2dac3e90f7e42943e445b197821f04814919b28564f842d7c2f70c961a243eb45ad875e33922d5c6530ca200e22d3c3e90e890cfe001833e8ad737ec33e88951fc5112e37386ca855b112c35485308297052c15645698762341c002456789ca1a1a2b1c1a31eb114de35681a3257d06861df885c81b7068429b40c98192036a2afc28906020ad22adc4c70b3115560d087da8a6f065c0124371832e0dc229ac543004a024495b452d86fe243a0c8c19d032245ba117d13f0945036e06d8024845b08b411784ac8a530c94012452587fa4a5a291c3c5271e4bea239c7c10f924e3c23940558326055402a4521879207ca28fc64b2231146e33082810ebe1fda28cc24f0aca05548f7451787ba2f6a278cadb0d1e2bca265c6bf03b906ce064855f036606bc09d44ad899613c2210c72b203d01ce2ca93e70af601cc73584210ba50bb61ec81e5063e066c1ff92dd21ba074c17640e381c612b2283c83517910cde19b84348a074f0454144fd8d621dfc994402f88fe1dfa007c00f005d00ae007802a817b003c05e44fb801e1bc2003c00f000d13e600786e889ef003c3d944f1801e171a265c00f0de912d614581c0895f13dc85044ad8f3a499484b44a78d1e436224bc3ed030605248c544858d9a05a2240c003069111fe81493e0821304249b3447b87e641da238c3811a95110e3ee87c088670c7c5eb4327a0be0ad401a8327055510968d8945b10e9108e2008b8f0426064c08443618aea36e4206804504e70ffc13980b122f9087639a873707361dac9ee401f843a1604501842313ee007c4de836113560854212442b87b208dc18f868086c30d8421183ad13ed108e21184278dca14aa211c21d0b02280a1c5c3e905fa405c639421d884626ac10e83618e02273210ec01f137a0d845018423135608744fb83e928e20e2c3be44258d62276c3bf853888470d84501801f137a085435889db101231ca210c0cb035d095e17e82570a710eb61f493c086c3007c4de839706c10e961e882b90e96))) (q (q (ReplayFast.packedGroup 6 0x4f04513425787820bfc8a7423585fe29da0e4c43515f504c6098819902620af412b89d109962752098c257057a04c40e486e316550726371805d14762a2c2c08245167a15dc0e48afd01b208d20e4c3d1071104c615e89d10ad20af44c583d3026227040478701003e267c5d686310f8210cc4e9413189060f3c3fb88012042103c3bd8131133e07c45d6851b027a0b2400f413187a60724098801f1796274a2b4c2bd04ae2752098c5690261146e28d89d88afb2c6c5bb924320d10476586811d16c90936126859c8a3f1bb442280b70a3d132e1fd92a508d6059c8aa8099099515a61fd941725ad07f6241899c839315ec90281c903f914f63fd83b08a371604122425784ae03fc2ca851a8a6739040af81392369146e26784c10cae510a1f1c097025d0d5626b8410854b0f0417c82a485db0c3c27741d581b203fc267830f025503c62a280f102ce03c40ce809503a9066607f8595280e2e140c98199099e12f410584c106aa47c212bc25705da0f8c202857f13a20f1417e83e521850f8e12b82ed138621244e8406380c61df2176c51b080a0bb42bf83e9078a0f8c17e89d307222f2a28dc4030a03348418a8597263913962a6869927e2490436586c506464e12210c7c1019e430a1f1c57f21850e365e589ec85d71a8495842578806095c31d942a84af095c4e8838d138210141628bad13a61f0417584b4871b4f0424185eb1002104c3bd831d975a007a164c699269d0b162bf83e3078a0e041c3421d8aee0ada101c1e10306087410182c9058a1da201fd14b008a00fc092431b94aa1a8453142f3878e0fc414c42d584f609d431f86c327ed0a1617986c6845308a40ac820a81ef14f499640b986260c3c07b8b5901722c741e582f700de08549ec8aab16822d9c28d906881730c3c05c422da80210842d540b9861203dc5ac8aeb05ee0f2c58e8b4103c20fc414c920080c30fc4140864f03c20f2c83485c10172049c3fb87ff0e6a1d843ba875d0406451c16a8285063a0c6c2d180610cbe08b2199c577216244d425242a7832a4eb2093c3cb066503de07b82a7071a1b9c1828b310cc20f9406c83c505ee0e2c4b88f4b0afa192c7eb84cf01fe12f4a008f550a66049a1c6c2a7042a03dc585884916610a9e18782a6865b0f9c855877d0efe4094103834504090a9e18480f70db22b72141c4cf24de1bc409340f7861e0a9c141830907060bdc19680f714860e3451a432d865a2c148d58a84865b0e0c196838d8bf642aa196c2010b764f8a141c2a706120bdc037838d0efe40a493d872b065a2a145928bcf1aba04f41418a34865b212442f8a92854f0bdc187830909c90a66140864f054e0cb414c86dc89cb13941df8d9b08161dfc814927b2782035c0f18ac5164a2edc51a85690baa2c9a272c3bf1b36102c3bf93f509ca4e3c542869b152513966cd850109ca2c12280c50110922a4a38bc57b18550cc6925940081bb15ec06e42a7a5320cc43ef82a680e301c425f413b873e04ea38acde91bf11c4e00481748e1b027c09741578142464a078d2db02ae03c20c3c585030d0b36404873505991c1e06380a882b30c940ac924e8e0b2fcc13e45d78bae082a21cc1010b2210e2293cbdd10161dac293447b88f6202236ec2fb23a115be267812f0a1e082a051c0a309ae04a2272c6dd0c8a2b1221cc4790ade13940b441a581fe165426781a4846b03fc26785951716069626093370979041e07e8ba30b2a2f0c26784c10356069425e820b23e2041c2528439046910ee21d84a48b771b74a0185bb144a16148dd46ff8266053c01546f781ca22722ddc38b148503762c880d703c6133c06e85ba8db32cc458583c10c891aa636c80950d511bd61e2837d24b51bce18493a08de303ec01246e989a21f9a36ccb8d170a0ea40c98199035e020493746bf87d21e1a237c46f03b51abe18c837d27dd1aae0d192328d532e1407f81930332020409246a58cc20bf47e246938022076a141c09f22bd03e6182825527e603e414142398a9a1ed207cc0f901e608e40124691813e0c24092402d814200b2346c4d10aa64cba1aac4d106a91a1e0c0923e85170a2c9374221843e08843ba448d87ea1232341c3d10e151a061e883cf140919a60db8eae8a1f03ec287466794721a8452046638b1e487232ad3cb2849186e1e887e889df08dc82b84890c3613ba16ec2f906fa0c6416e4653a27a4a12328c37d141519162c4838a8c77262c17e8990817b04cc05e4633860a091a318c3ef0d4227f2128c5810e521cac39890210f82200c12892a08c4f202c37e904e8c4b0f4c91b4187830e1a8482744b587b207941ff831f24d24dfc1a490dd21ae0cfc07584b48c470bfc55b4347851e178a12cc31f046e0d1c9a38c5883970354187823720ae13bc14581cb011609649364621875e0e841a544b5896a336230fd0292086466a30ac3d90865184e11f80ea8c1f2cdc8638ad08c170c4c37b460787ae15020f7c237091207bc1a646058dc629ca301c3f517110b3e3be82cf2695091e07683b9043506c635683fd03c60f6c113831f25fe3d640d89103007206a40bb9343048e00941a4828f067d18061f384708bf73df43bf446d8786160c1f3859d070e11b4a0f45f987820efc4e145f796224c3453d45f587d251c22f8c25504f1178e1fe910e82df0a24120415d82de) (ReplayFast.packedGroup 6 0x12b22f5c32b04761bec2fb844084130fe41044441942a16044c386d105c6287a0f6c5eb0882058c2fd860315061c7409e81ed28ee2c4a2fdc5830c062a0c1228b22888317ac2fd832b04764ae422082c9027a1c6c38ec3d10b5d1106220871ba8ee29ea220c583048a2c440c188f9088244ac39a866b28f917ee2f585f78b06120c2fd94908413082420a45eb87a61bec2fb855b02c62b0c53285eb175917de37d855b0b02183456186311575156e37d858102c629941228ac10d3215dc9ac84df0a76186c55f87c10ab504762c1859d0f7e1f043e490250e561c0c47c811d086a17da08ec11d153903ce1f383ed149902d614780f3018e02d2171c101172908265ca82e30411120618f84810bc515262a49356835b116c7fe41a7a20605da0b2c0fd08024c940d681a702ca082c9ae46ff979628aa0e3ce65038e373a020c04122fd18de1e681f0893304b424c8124806b03f420081e5060a0a241ec863701b233ac01a44e78612139a37dc32b0def085411d443b8aee03ec07a820b08760092378c13d23151b762418ac08d97190413e46878c1a28b2333c63115bd063e2bf859d283e1f240c78703149a10d4515463b90124a8a30fd293003d183e2c1860d8df6120a2fdc4c5205208422e7c12d0256022410545bb8c9e1c2a2d7c25103e116ae2638f2a8a8708c40ed45418af601dc06b92668987430c45485ce891b1b9c65442f189062992176c09f0fee2004812840f040a1a1c5e7423b857a005a073c3f10b06507c65c859d00b6039c3e0902904750a6e002817e8527204c196423ba0d20bc20ecca710b0208ea0e4c591099e4aa2049c2fd05f62af200bc131002e2b1c04981d916560f540e4829b0a82491c59441c98392005c0ec8b2b01260f540988ac7165e10142a0831116520bb42638b2d01b2055a0ecc01705360a4c54383c303b204c456383e70b0624540e481bf06c7228480982070b5602f439587310efe1f04401840b0b3e19e4422429b802e27420ecc01702622b1c2c1948d0126101400b8131158e160c1498a87078603641f388a1040e0394809818103922cbc2a2840b05ee027c0ec8129027a131496a8bce85271c5c049c131002e2b1c2c181c915f2024c59589d10da2120c5968801252600b4207860d150d024e00b8af90262204c563405f81b2415a00bc1c90262005c02f83d30b020a4c14d8bb90b260c441b1809321d50d8e2a18a8915220bb4263848d15190bb62c0859f217611043df835d06c6130c8408ede85370a4c02f83d3080a0a6c121924713a50a6e202924707ea507c4fe81810d3a46c47488a888527160402f83d313622ee41888a6701261f042cf80d9098e055c566405f80be160c149829b07ea0f442d78251179e04f4176802d204a2bfc3df855a8b5f0a4c14d83f507a2160c83482510fee2f3c812813d05d90a6e1e9829b13810a4e7488a7702c7193c1e7808680bf2adc2c086d1090626c456688011d22154c3da840f0c1a299a00bc1c90262017c0b183e9002e0a4a210d42b074a033e33986790e15005e06785832856228417b820701b2133c0728016819f10140678bad063e187c3e042938262072402f816307d216044d88bb90842299a0b1cacb0b020f640b18bb915160a4c31d8b328527058c5dc8a8b0526246c0c6416387b210140478bad28ae1f04219909f1515033e20283e7175a033ca0f87c1031e40a4544919b02c643fa0c6c3ed0b061674a0f8cb90f82063439582f101561bb2210c3c507b210842ce44cb8dce237202fc60f039216bc1f383c50cce017c2dd8bad229e1f0481485fb27c1017e1f383c50b06151402f84cb0722523420583a50d2719cc95046679a4250aa2d7c5830b5d183e0988acb075a2ada2ddd3c1160516ae5d683e70b061efc3e090250e5616aa27cc4f911dd16ae8098207202a1bfca1c4543a48e2a22265ca77046a0f048a7448d814212345ca854302ce03d4349429b879e160c0f0859d0f821cac8148bd703e61b5c18b831f0536274c1f6839a891b150c3da40cf87b20f142c1859d229e033c3e040bd80b602f40f842ed840a06043e341898b0640949bc9013040e3b5c3d0818905d907be34481ee8393072451b8131158e12343018b2e891b07240988ac707ea15a44e881c9839204c42658a17091a262c2c1859d0ad227f42dd8666899716ac30785830b3a16ec26586dd0d9516ee2dd87be8dbb160c2ce87c128ee0f4c2658a890622024a307d29328ee183a365c6030809183e2c1859d0f7e40941fa89fd26f61a740c091b113a516ee1fb87228b5716041e985ab14ce091456785770b3a16041228acf0f7e1f048128433056e183c3188ac88b574a4c4d844cb8b0651dc2ce85ab15f646143e042ed806200aa0e4c1c90262285c51d83e70b76281c4c582ed099516ee0e4805d1315072609885bb0d96072436cc3e7114507262c185af07b20722365cacb14ce1a6e1f48581285642f433983a48393160c54581c90c7710cc87545af8df616ba176c0d905d917ae21987c08b7704c42dd85eb0b0616743e090290c764f8432fc64b00ed18ee1fa86030ad22cfa2fdc66d0cf246ca2f5c8d9159516ee2cb87011a424c7a2d7c48315f907262c1859d0f921c0c3e0902928ee2ccc0e483e7078a4f848cd85af218516ae5339477151115a646986f71971146e0f1853c8997)) (q (ReplayFast.packedGroup 6 0x23da003c05b02c6174c4789015287200c409981530156001a057c02703da02ba0c5cd0b287102be2d087c90e061f0439585770016058c26782dd06460efc80a9439016e12945f98ecd066a18aa013c027039e002c0b18329015e257c55380e7167902be2c1859d0f8240a4395816305924e2c8348b06804f0b040e7800b02c6009c19485830b3a1efc3e090250e5602bc5aa895f1632148481d80bb028207a2057c1cf02c6002c19485830b3a1f0439587bf204a009c160938b160e24dc31b82c528d5009e05a81cf001622bc5538a6d03c2160c2ce87bf204a40841fa88d3186e4dec5ee85690cb2016c34e8aa909ba0d8c0c58e39035e02bc249802709f506261e181a103121df20e7c21f039e0e3c12b432d85fa0cb21cdd139075e248a1c7c3c307ce160ca0f859d03021f0439591d703e1095e10f800b03f2095a0ecc3e9102205440ec8ace843f002c10f82dc8127024c311421f80160c8c10f8ac10c3a4e2a164c5830b3a1f0481482c8865329b418bcad5276e2ba2132d02905e1073e0e78163062e09942c0859d0f821cac194432f857a07a2194c4c70aa6179a132c4c503da160c1f381f91152167417b87c10e5609920fcc3e70b060efc8a7859d283e0e1c3e4818106fa1c0c0fc41ed80160fa485e867303d90c8e10f8a64862f058c0e784c5062e131c2a98b52862f002c12b83c305ba160c8a7859d05ee1f0439584b328710b760b1821f1571095e0b18a7904ae29a2132c4b30a41093e95181e8839f133c0e741f9846a1bcc2ed41cf8b2e1b9c79941af9af20ff4153802483374ddc5f982e083270f1c1f48265065e18aa04cd42b074a19cc460400b85ba06642ca82150a020fec23592cd001602640e7413b813e485c1898d8b05a900f61df8328804300340b0803d0041042681b819b062e15740b093eb03f101569f38055032604240d740558802093c109815500aa159409d42dd80e60b7218bd0370336146216ec421042a04c41e4832317de077c1c7819913b2272c4fa83f301d20a0416e877f073627b418b83ff26410c8e10a81310842077c1c7819913b2007c19189ca88430e3c0cc89a8871f08544b78130871b1d545d6436397962a721a3cbcb0e5e0682194c37d0d7d0c8e98c89ed08f60e32164c48314f908d617e8234854b15fc36841678202049204dc16701360772150cf7d0e690a3e19484328477408463941638656058c11d423fa48e27120b9c0e90bde0a920b5ca6517fa2af205ec7f7100240942078205204a078410382210179058e2cb811d02c6459c2a6869902d640e4138844a82d704748b3823f02d61a64310817307a60fe49f88323064205a408c919082c7058c748811c843f0bfc0f6418987ce062410f826e82c7058c1478215135e4a4455e869b14c90a3e2c18163051e26749488a7d078a50ac0778a7b0b6a42cc150859e851f160c1e88421051d033e067942a858b053c162428f82c60f442c182c10b3a1efc3e090250e5640a40f881f30daa04f40188689051e4a4447d8b19058b050c0f4428f904e271c0c687cd138907b62c083e9098507a69bd802b186d063e0f48346823b0474195823b01e60c1402fc28900bd03ce08e832b0476165c14380f3091a03b2079c32b04760474143840502ee1bec4c380f3132215fc4c788a119f505de08e832b04760a1c2cb86e72216165c195823b023a0a1c37386fb031e05dc2888185036e3a320c7c11d065608ec14386fb02ee15fc33383e9078a10b20bbc32b047604741448405060a017a0adc1e10b3a1efc81287c107ea42f44fe8c3726f616a432186170d3e144c27b8e39015e124a08ec1ed0b0605dc08e82c9058a1a1c1f38e6902b63b54195823b2782228451990131312063c0c080b5063e4a1c012417783da0b2408e8e69058a51dc0ad8ed507b6078c195823b06c60ff418f910302ee12041a4828f004a097430990ae86c7160c2ce87bf0f82409481484831626517458642c9823a07b416482c525263b5437d8363065608ec1fc83db03c61bec18f910302ee1f342408425051e1a743f78feb250d0d8e86d83f5283d0b2608e82c50c3e180c0f642c5823a07b476a832b0476160c2bd83f50b3a164465c87bf22b60394222844d26ce00142d841ed8df607b41628a1d075a2852162c6fb023a07b4734813d19fe0f6c0f1832b04760b242c0859d0f821e9c81484830dba2b0c55e82c5258e2aec34483fd063e0eac881861306910b2637d832b047606c40b18abd15760f141c0838e83db047494986fb02c626ba08ec1ed0df6047416484ad0d0211c4195823b0b020b041c48a33145a21a41f38362859304740f686fb065608ec22082c908e328344098a048593160c2fb8a2d074a50ac1c88692823b07b408e858105920fd430184710a062aa2238c60308da1c742be8b1b027a1a643688cef16e50b2637d81ed0b02183455e8a6504870f141d2942b0cf2021a08ec55b0b0607b4195823b07ea04742fb8a7d078a11c4104c0ef14f504762c1832b047611b438e8245027a0b2408e8b1907fa0c7ca24848283db1bec0f68209095a0f4c3408389146628149238243145512b650a868107110826195823b0df607b41e984410b0617ac502886907ea0f4438e8251027a08240f982c9145e00c451884c7259e050ca0782b9217e1ebc9bd80ab0c9a190c32e868b00b6) (q (ReplayFast.packedGroup 6 0x2c4cd40ab8122002c05589b88123001c0b180cf0626190404840cf800e00b45fe800b0a9a49ac09e84831002160420786d10c6e29ba065c43b0b9d01861338284805b00b403089cb000e4a4c01680611502001c016800b00c22b042c1890501ce16740c68b010f7e2c4418593968113160c2ce87bf204a0cba030c089005a01840658007019e160c93d87f7204231cc37589c08113022406540cf82c602244e1409189a20242065c061005a04cc0658007005a01840998583276e49ec3fb902118e64a840678a7682770e84910413382c629e40b188f10057160c1c892cf07a21c746398251186e4dec0a1814f00561bb2065c99d014b0f2409d4061805a002c003806102c62ae42c0927b0fee408463986eb156d0186005802d135e00b4003800b02c62ae453281510792077c93d85dd0fee2b0c810809515760c641f7858118e61dd443680a5156d00b6030802d0016183c4dd406183120564099802d02fa001c2a980610196007a030c0610bb905f600382d302f9062601681590312002c0c5800681970dc49f3907d019614d20c5c58124f61fdc8108c730dd626c20c4c00b02c626ca0bec6eb002d0566016813302b2120c3fb88010ef62eb4297801e82b300b4005816313364edc4d9413b82a216ba099c02d02c625bc2c080f78da2278a07ac54303b9028605085430f69037e3f1926b03021bc2067c30b253a195c1d080ce814b0c2c06f402d800e03d4052802d02c6151430592170626027c16a926b02760b7c142827c81eb00b40038163012a151490b8313013e0b543f1926b032e05f4022804b024a09f408082de812b151435581a30d5a083449a83f7265a028404a82a722d642d206fc65704fe033e0809220814b0f5c94e4089a526001a016c0072526183c0528089000e002c0b185810156033c0168553014204f40ed819502fa011424187f7100240843bd80df0b321774262812f18e60c2c56740df82ae31cc1858ad0814b002c0b18adb15b2029426e8483005a135c2a980a10fee1ff409e81db0f561ea42798181085e09b445a40898016058c04480a5019e120c3fe87a90da2155c2bf8a7315e613c427a40cf8e5a29ba055c5810da1029656d82a515ad02260168553014250140ed81350379018e044868c80b716040314007814a001c02d89c6814b001c02d816313c20f1c1c440938d3a195c17b82ba800f016c003800b135e024c2c181630bf2033c2cf409387ce058c2fc87bf0f9216d438189c508160bdc16893971381001e4098006812302943829374800f016c00381e30016058c4d98091137614f400f857f05fe120c9e086d10ffe0e544dc875d1a161faa048c68f24f60e4c4008803136a1dec3818bad01d2007c29b89b080c70fa41c34061827a404202dc007001f504c1d087cb02aa4f9c06b8bb7099e49bc14180910a81001e031800f000e002c030805b0b06024c4e394910da21314099409380b6002c003800f00c601840728101012602b4002808302fe512c1fa80df0155016e0058007001e018c0308abd00b626da030c163062e018458393b7163101860728061020227849db89f480c303d49db895f167a0bec03040f58b06005c9678f8c815b133c21d4093899e03d407d843b015210dc2a584e3210d018e00789a50016003c536858314fa001c072810115160fc41508206801f02b400780930b06001c07283e7040e40943be87350e56405409e87bf00c6058c4e1938b0342272c4e280f7063902b6049800f0b06001c07283e7040e409416740938016018c4d78063001e002c0564063801e001c031810107ce0f0c2c180e5040e40943be840b0e721d8c39a94110a46005c33982d8810706540ac4063801e0f0c003800b0202024c0418ab707ca018c20540838202002c1f4934b0efa1dfc810872b287202dc0c481d90aee020c5c541898b72005a007c00701ca058c00781890b060f9c10390250efa174c1df840b05fe26720c4c00b1336003e0078583000e03941f38207204a1df40b185d3077e102c080823482a74a8432b82d6801f002c53280070202003a099c41113e5001e0998007138e054c09980070312160c0b189e12922131426389f3276e10444fa41898266002c00389b682a704cc00389a48267062c09980070b060f0c0b1802713860e2c0c489c1138a054c17b839a82a7160c1e1838b07ce2044205814d02821df43bf815328d1062e0998007001626bc056c16313660bfc2c083e9015a51c440884c70efe05444dc872b031626ea099c00b000e266c409899c815b077c2cf87c10f921cac3819015032650e2055c2d31675009e2c1859d057a1efc812937b0f821cac1e6863728d602ec0994007804e02ac00385830b3a1f04814872b02c615dc05686ed016e49245c541338266054e81281e1015f0fd411081e8800f02ac003802702c62a5453e83c70b06120c267864f0da217dc38587f7154a2aa432b90211a0e0d8c0a984be8157001c013800b14da2af402dc5812922131c1aa8ae6801f299c07482650efd001e013800f015e13b42c181bf25a209dc2ce805b0f821f243958703086a001c1df81f9229e4054a1c82fd029a050405588eb09f1003e013800f015d054e2238228801f13b42c1859d0f921c0c3e0872b07ce507c0c092d1037e10d400381f903424054a1c814d015623bc388800f0de6) (ReplayFast.packedGroup 6 0x16743df87c120421cac3b28123043a007a091cbcb131d02962c080070032026402d83cb0b3a1f0481486d50d12029400f84df0aee14ec8159479009a05d40f3853c814b001c00c85810b3a1efc810809900b62f2c5058603014a29aa04cc099002e15fc02d859d0f7e40845e589a28033001c00c8123079216042ce87c10e56148405b80f3010e192c0cd40f3802603cc20241238032048c2c0859d0f8240a402d81fc824742e400940198b02048c00c859d08e616042ce87c10e561d944c84123800e15342c083cb0b2e16743e090290daa1b9c34488dc8133005c5d687c10a9a4e3c78240918126283200cc05b01262692003c013012216042ce87bf0f821f24810872b0e06048c1e480990eca14849c58bcb016e29440038087271e192c00c870f16c904c602d80891419024602d85810b3a1f0439581232076171c2c0859d02460244239800700b616042ce87c1024602641e4902900260d4c04391db0bda056c71a81968247016c4b789a881e70c0c1ea84431759033e1c186508133005c02d859d0f821cac2e3903a8123004c85c800680b703cc949805b0132024438b9153019d03ce052805b013202442c089b307ea180c85e8405003e32e432b8cc502c1016e079805b013103ce07983cb010e192c03b83cb010e193c0c540f38dd6004a052c21500250266009809902d603cc052857b01ae078c10a84cf02022ef45118479090a10e2079c0990af605ac08e9293002600d40528a19143a0d1c1f4819514364f0406680f2814b1b6404c816b023a4a4c52283cb0346064204cc1e30246026400f853d019225bc4ca40998246004c05281230132183c4c440998246004c04c80a5842a261a04cc1230132004c18183f9248e481c12a898e8133048c4c883e9013210149e089888133048c4c880c9068e263c049c3e9077e160400986a32186024c85e40278d12142200bc00702d61012009c01701321b8c01380130b020af409881b3133d02660138013057a005c09881e5013214f40528b3f12aa2a42052c1311196267c0bf8a8a8133009c15e8013037e160400b813101320b0c32b83cb0b7e05ea04cc9d512aa267a013c017002604dc0378581057a04c405289d48027004c00b86e3057a009c4c540138026160415e80170262052c4cf809913a9052e098816b058628ec32b817680270af400b801300de262a044c7c10f921cac38187650b4e052c5534027a762001a00bc08902d6009c15e8017142e16040d88a6703671d9439590ea8363009c15e8581011205ac50b801725262b2c052d48d0b4d009e04482bd004e005c05281b10365029626783f5004e2e2400b814b07962d14108872b20521d9436b865f151d009e0b581b5140e02940138191144e40a419841b582d64a4c36c8a3a836702b41fa801717122a449498b3f00b70efc1c1805a814b005c0b580a5147d06c61e881470b5d033e0678076834740a49248076815b14f40f383b9015a08ca0cbc19714da185456f41a1880a15fc4cd89bb175a0e341c887c113662f2c1ec84331369065e56a838d15d10656510838d143106462c190ea811316040448397136105ee00b8a3b02962cf2044c2bd01121014003898b003e005c0bd89d90a7a3fe40f189d7133e131c2cd417b8296005a044c82f002e180c4c5800707960e3412889d9211a267c3768bcf029a05040444161a922270a0aec8130659004e009800682471c0400340f3800e2852066c17b02ba0c9a064c0f31319004e09181550862033400980c88247145c09183a707ba07dc0d9840c819b16540b08155086204340664021a5b606440ce802083271cac290418d80d206d20c5c701138d06261cf946682ff00d409883bf070615fc161865726bd00d6037816b02ae04c401a817f0dc629120bfc16b02ae04c401a8a090afe0b0c32b83e9074a50ac436867908fe202201ac03502c5055e03781e502d61b8c26780ff0b2a0b0c25e862d071a055c5068a57045a28b4199864f0bc9055e1c682c30cae05ac0bf88c1178606043718a1102ae15dc083417f879615fc0b588c10716281a046c4d7011905f62bf859d0f921c0c46586030b4e29b20bbc8c1140d055e5068561141504ee09d92828143154c37480a102ad05ae003830f02d6001a0b7c09f099e233a0b5c0d9099e1c320acc30f0481054604f86aa829f0c148e94133899e1502073c0fb03910316182816e8157005c5984091837e05da031c0c5051500b60d8856280171fec0bf40078016160c0558063000e00b42bb80911392104421b854b098a167c3e0872b2052039a005c0ab000e00b40058091052e2afa055c163012200b400580070a9a018c228800502fe007c5d687c10156160426383d10286523a055d0290e5615dc55c81330c3617cc0558f6e82674e3c55c4063829e001c01680910a9a018c26785ab07a2058c584890104a21c7409981f3006205044048735049d053e005809102c62ae4003802d0a9a0d5400281330f822eb40bf8ac2826715dc39590290c3602ac1704007800e00b40488403001605ac099814f003e3fe414d414f8122001c0168bfd02c629e41e58403001605ac2c18087028719340ad4133805a15340038bfd0122133c03185ab14fd018e21b82391a0e018c38340e78a3e186a067c64b010d02ae5f9851e8123183c01680ab052e0244003802d17fa))))) (q (q (q (ReplayFast.packedGroup 6 0x5f60038b1c82f7001c5924177800e2a120bac007155505ae0038ab082cb001c54d4163800e2aca0b0c0071359056e003899882af001c5494153800e2d220a6c0071681052e0038972828b001c4ff4143800e2d72098c0071685048e0038b208207040c0e0411d838e3c42084c3e91dad041e18783e281f31b34367803881ef001c4fc89f106fa27a206fc29f1f1d033e04f84cf0259032606c87f4815f001c01d80af15d62d045bd858715562d641e4866118e60b4c3858809163a192c814927b28022de2057c215000e00ec9ec8b6715562d640ef80b9000e2d045bd86110d522c7201dc0070f7a0f140cc803b16c22b742c28813014a0e2c58580f9015500ee00387bd03320fa41e280b9019202bc68e93b72782033c08080df0b124a8436f865701e6018c416839d0caa1f741be8735013e00ec5b682050a9a02a46e840f3800e2c543508b2681bf001c57b834715c9033e00383e9017a16241c586df16921a8459c40c9800e0fa41e286e701922ad453a858507162a4c08093970efa22f4a388a8481930fa468e93b72782032408083fd02a6001c57b8ac50b0a1b8432b882c81930fa405e8589000e0f141c586df168e1a742a686c50d120bb48ed40bd800e2bdc8ff8ad2815f001c55a8a750d5e2a8a053c00715624edc5be40a5800e2d8456e924716a102662a880de810b15cc042409183c20bca047c09f119d008600387010bf2006400f854513d2273c01089bf03c20f9c0038019003e0bfc04787bb18020e64500408f800e0bfc1be829913e214dc4ee4089800e2c2c93d8b24810f1c54043900108c23fc2043c4651fd101fe00389f9139e0be44ee4071a10201c4848406b800e27a44fc89f106fa001c4f489f1251a2802015c007005627a200cce910f7a006202ac58f0845006600389e900321bac03f807300320154035407f80e6001c00c8109137e161c38089cf00fe1a243478a010a9a132a03fc0070c9e04244df90e70fee40849f993e725424a1432b869d02320b6a039c00713f101ae00389bf0d5e27c200cc7bd0031016e76e86d4803300647488035800e27a2015d27b1401006603980190f7a009e00389be8033009c00c908d08060c54690854d1de9009e3de80070b0e280401389dc80331ef400c4027a4f608ec3fb4019800e0f2c4fc89dd137e2ff42c38a010d1e231a00bc3111d41004e26781010b22039c2eb812a800f004c10a800702c60474009828700b6165c0b5808f07b21b9c00b84e50341005e0038163023a004c143805b0032005c2bf9247032240a436c8a9d07a2050c42240198026001c0b18289050e0f642cb86e7195232ac2f14007803200ac37180270b020f4401a824d0056006400380130586195ca218b550aee02b40838b570c622d2a01ac5810056009c00c816b000e004c01a8a4514920e9426382e3148d00ae0138019000e004c0358581005601fc1228ad9010e0ae426284c708222b5a043c64b0c9e026455c407f8056009c2c083d103be004c160871d04a2051409f86ed012611f2015c58100d6009c00c816b000e004c4398a1907ea0f440159395017a120c514406b804e001c2c0807f00d6090c56a407f800e00640b58a450db22862035c0270032001c23683f50c0615a45ab402780b6001c00c806b152a009c3718a68804f016c003801902d628243018027153101ae02d80070032004c1f486d928564f0453482f714f2133c08082c30b2a100406c82890cca12f427380a3025201ac0b2844e804f0fd42b48019804e160403f8019000e03cc4e1864f01ee342c2e0407f810e01fc0134087804e005c2bf8019000e27841d284c5098e10444f1407f800e03244f0846d0dee26ca00cc0270b02001c4f282450192009c2c0859d0f820f44043902923b6001c2f687bf2042004c00b8bcb02b6277c71a8018804f001c02d89a0803326cc003c013000e024400c8581004e077c1e4859d0f7e1f0439587650a424e2c05b8089061601fc1f78319217a1dd432b827f0cfe04c203fc16b1436055c03f8a52811316042ce87c10e564e2c3b2902902d602bc9c781571136295c1638a58804f160400c8091000e016c0098027011218c4053807f0149029e02d86048113016c3718a6a804f001c0b580910032048c2c083ef019e0dfc0538013080218c40a580fd264a016c1e5859d0f820224814857709be14ec01386d4814f016c0538a6c8297016c0538aa8819f016c0678a0c8247160402d8a9d07d2033e06780a68033024400381230296016ca3b860300322a820a5c12307ea160c0b5805b0026282c2ce90bd19720f2c3df85b50cae03941378a0d04fe488a091c58303c2004c16083c90b5e16740a681410f7e1f0404981928123001c00982c10b0202440ef83c90b3a1efc3e0872b0eca148481d938b016e05340a0809302461b8c098c16b144215dc11280868247004c16081df07921efc3e0872b0a4240ec0a6814101261d940b580af02ae1c642398a58815f11cc50e4093a04a02ba048c0070122024c371858100b6004c052c3cb010e167432587c120520bc404cc0d90e1d024e009800701220c2c2c0939708f9024604c8091015a001a048c09100b6024c55440918122001c04c85770026041c02d817c8123001c0b5805b012102662c0800702d6024c098859c80330fd42b44007800e006404c8581014a) (ReplayFast.packedGroup 6 0xc3c0e841e5911208b20d6cff7035a08f46f941d7816a316c10583e300490676080819c81f303e414841d587f20c2c20a83a10b79074e0ca826d110641a20d2cfb90cd63eea0cec4d302550666895817e82e315cc20f416da2560762086caa507662ab2085ceb51f9e07146f941058326050c1c181c681e34edc0ca852d0471030e29e8162813301bc035815b013200d40f292df04ae14f42968224817f0854128409980de026410a92df04a2095c09b816107f60f4480d82f7061a0644054c64f0185026610a80a901320582054ce6900e6094404c816106d205b4086817107b6104c12b806b02b61e441e2877d0efe40a436b864b0cc20bf4275857b172a1d7c0c8827f1b061714255409980d6056c209825700e60e041f481e511ce14f4112406b8a8a121c96d819d0a8a075c08281d3021602a4a03813d25be2fbc035406f8dc6026403780bf00ba05d205fc0990dc607540be83cf042a053402d90690fee4f64275822c813302fc1f293c1013201bc0ea8018818713ac3fb82ce817f08540ea83ad049d0266037821501324f04209828a813301bc07881d504da01bc19581d5017e016410a824f0dc6016c855877f0e562f44056817a805f00bc061406f81721b8c10a81d500b61b9c0cc806f034a3f04327809902ed0b0e26b85ac84a7094c422428f861e419212cc661254644ac91a8345101108fe7ea823f1fba19d47ed423f9faa08fc3378fd8847f19ac7ea423d88b238020d6c465035904ce76a8132845f08bc2b5867d115908be2b5822f08c2114c6fa422f9bd6116c7f241ef8e521b5418081ee830f04f430c411b87b20962081c3e90ca503fe0e482fd0489016e02d817d05fa093a079c24505f609b204cc1c102fa2554136405b85f60bfc0a6401d803a016c10a813080b74f6411983eb00b605ac09b81c705fa0264091864f0dea01740a1409980b61c040b5405b8dc64f6411983eb038e016c042d3c10245016e9ec8233038e0bf41e883eb0dce05bc0c9838111ce1afc11485e103f10156546924d15fd00762c784d301fe2e142b98085058612f426a862d28dd006602a8177003201741ed83c5003e16141c581910b1e0d8408d8186803301540bb801900ba26ba00cc05502ee01741e28589071601540bb801f248e006402d93290efa409481085d90dfe0074513405b8806348407789c480ab0f141f4840300aa016c04c89af01fa102c0778d208133016c1e280f30b0a0e2c04c8ab702fe161418f8bcd0756060434e928505aa20244058ac10dfa151c2b884db0c3502661e2858507160fa407e840b01de093c04c8103144d03f618f877d051e1dfa079cac3121216240ae80ef1605016e02d81fd06ce2b0a02dc05b07d2161407980fd03162aec04c8a2b02070614a2e912b0e6a19b4a3e40fd878a2f2c9238809101e05fc3958703179e46fc09e8a150aa249aa02dc01f047e26ba02ac3c5020603f400f85850716061c4e281911796016c40786890e0646fc4c4915500a903ce99492b10efe1ac40794187880634841758afa81fb03f40c381fd06b22c0a0c3c3c50b0a0e2c57d824f1796202439590290dda211405b864b06bd03f61e2921b01fa07f40c58bcb1012203c39587030dda46fc05b869104d9040e9ec81030806007c8ff8585250a1a741d5824f1a4213f2081c31f078a0fa4404880f0e5640a42198703179e476c1d08539081604f434482f7069a4f644e0823d179a040c491401d87ce0074994417785b205dc0c381770a7e01641178a81108e2a0a117c54702ed061e2a88a0480b30b4453e817700b229942c782d71012202c81486fd05b2154429f8547140a2a0c540818714f64f841ff864b205a4f6411742d9890e05da16bc05914ca05dc10a8a7723fe0eec54142d58b0a189c94242d194f201645328177055b1b944464209822603d202cc059140a1ef40bb405982ee016453e86e5242e267202cc20914f216241c183bf07ce05dc2ea8745055a2a0c3be818120422f7434e805907662a02104c589078a0e2c300820914ed0b3e1e786d68593085401342c7805641a45fe8160858b0c1c189842704a10af6266858d057e4cdc260422f899a15cc117879c8577172498141fb826e009c12b83ed03c200d41eb83cb0576056c38081fb0322089415e864f094d0af618c87f70eea0a043ec8250857704dc0138257006a14b4112852711121a74165801e85730d0429886730cf6403a053c0a702850a9e0b5868303d10a961e2925a800f001c18d42a1800e366a05cc00701710a6e0038b6e852f001c9fa428b800e3552142c00712ad0a0e0038a2484ef001c486426d800e28d2132c00710ad095e00389f084a3001c4ee424f800e2c12126c00715a509160038a428487001c2644241800e2e0211dc007167108e60038aa2846b001c5a84233800e2daa116c00716cd08a60038b7c844b001c5004221800e2bd210fc00714c108460038b6c841b001c5bc4207800e2d1a0fec007164d07e60038b7e83ef001c57b41f3800e2ad20f6c00716f507a60038af083bb001c53a41db800e2b920ecc00715b9073e0038aea8393001c52d41c7800e2dd20e0c007161506d60038a4a8367001c5af41b1800e2d820d1c00716b1068600388908337001c5314197800e29520cac0071425064e0038a5e8323001c4e7418b800e2c520bfc0071589)) (q (ReplayFast.packedGroup 6 0x740f4814b03aa0b4409840a78206029c2954103820a07a408180a708360b4c162410581c2007401840a7820a1b94070805517de029c02f810303f23b7483441058dca038402a810320d21fdc32785c103d20f44053805f054e19841379379058a0a54777410380d6048a053c6e502060fdc0709321114a0c7c05341038dca01ac09180e100aa07e483487f7204247fc09881d50061038608180e125260512081c42701c300640e3822315ce13342c6800501c22c5c46d88b6810b3bfc33b8f408033040c02a80190efe1ac40424019820a0f0c00c83e9010a102c837825f137104161e1801907d20414394877d0fee10d420590e913920bdc3768bcf23b602dc19c84ef13c5041646d8084820700640428103044626e2081c1eb000a02142c684cd11b603843be810880330eb400c801d010a040c55f830f01b21ac43bf8539033a2b32081c08506ce006604280550aea4a2c0818019003a021419b8a1e8207021402a8019249a15d451783510aa2021200cc1bf010a01542ba801d06a214fc00c81bf00be06dc5778886810b051400e81e907ce040c0b780848207041404c8105078a07e42c2810f02061a84086410f820a064c1c0810da7b2017a082c3e903260f140f4881f00be04140fc85d51722050c81280ef0efa14e4098410583d216241f483c5020a10249af877d0cae409461b80e508f104161e2819303d2207c02f85890806041418f9139071604c202ac055154a05ac08e8a6f021e0154552816b023a29bc0868aaf0282283c91d805f17962024814927b0275050602a8aa502d60474537810d155e211c09dc663155904760868aaf023a491c02f411d84020434557858700aa2a940b586e507ea04ec50785d9030a1cec40686df0d3a283c02a8aa507ee0434312841908363a341cf802322960dcc134811c821f0ab454b410d877605aa02ac9a7021a043c0b5805f003a0152086c10f00be0f140b5858b25be29bc2c4853f07162a3408684df17d61df49e38108821b043c02f92df078a29bc2c4838b151a04ec50783e90806043454b93c10c6629fa09dc7bd02d5043e1e2816b003a29bc923881f155e283c2c5855124ed04261f383c50a72509421a840b15fe29fc17b904109b2504c3e5805d03ae0e7c584813502aa0df41c18bcd149d01563de80198032287c4dc83ad157e01543bf85390ba22b3202ac05514de0eb455f830f0e561d940e88ad680ab49341d68abe803300141e283e70212043c09d81410a7210d4205874500aa0bdc0ae801916110576926821b152d05063be902528ba2abc9268813163d04ee1f38a0f249a4f04517410f803e264c1f38005078a51742ea90250efa102c17b904120de086c4f1410987ce4f04084801f0b0e264c4a7945d030a1cd48c5872b205204f437691db108a02dc344864b13920d3c4f1410987ce4f04084888514ba28bc2c3815d278e28f2084c3e72782253c084873528ba2c7c2158b5a82130f9c47283e7129e4f040848b1f04162d6a084c3c50e5607c40e19029108a0f9ca2e90250efa102c336912a80bf043c5b1813b13d6042402f89eb09a608ca09dc01d13d5043e213823282131dbc119405f95c2162452783e9021e0e0c5a683c502122bbc9bd90250efa102c17b838b086a2cd4587805f13d504261c18b4d0b1208cc2c5853f078a0fa49e0838b161e2cd41ec82372622157c32580b70b820422087cae10b12293c1f483c5118a10249af8b690efa40940ff410986f22a7a07ec2c5061e0534127806f10260932005c0fd048a0a84201832b0016081c9db868f02ae4c8c010857b1856016a005c0fd048a100c1958109001600ec1284109976e008207ec24d0542253c2ea815702a60ecc35682cb040d03b60fd803080d705bc01ec701006300c407e93b101da042412b80fd00620584039806b006a026400f803d017f0bf405f406b80e601ac404872b20520f0c8cd88450d12192c6be8c59027a07d422440ed806205840878073078601cc13f80ec821f03f401883fb021e48bc01a410f8062042412b815b111208f2084c0312632042403980fd006205840ad8955006a12d434486991d8605241124109a77603f60c8803102c203f4128827f234631ca07ec19101fa042401a9373075a01ca084c2c101fa0644018810f0212195c0a082c5027505060b0807305fe357471a815a821300c40c880fd021e193c0b0810900e64f843fb827f10a9042616082c504fe41a43fb90210db61a749b240fd82c2064401881df01fa00d412b8099003e184405f40fd84ae05840c883cd006203f41fd901b05ee02a416240fd80e617d407bc77d013240845e5801e81db0e2c05f406b979601aa03fd38b100a129a018c07f02c2009c07e825104ca01cc01880ed10260642076c07307a248043738ca901da095c859937903dd00c6039825107a2077c01a8813032203dc08490e90f421df40188141012503de9e380f684cb094416283f921723b4420a819107424f6c16340fd84ca009a03fc02702c2056c14883d1059e01cc4aa881f006a095c07e932905ee03bc128807f03a20b32167c2cf006a099416ac251058a3b42132c26505a30b4c12c42cf8b12083c3b294730302060c394801f04ae40841fb86ad06ea0e7c941927305890a461fa802685170f141e7817c80d701ac00f427f8b0a08f604c801e8417) (ReplayFast.packedGroup 6 0x52476186190d12192c32784ff02fd043603781bf015a0a6a084c06f01e206fc14d81830212052405682108213060c03780f1037e0a6c02c86190c96193c0c580d90f1e0e8c08483b10131042630c864f0316016432580d9050a3d5c168823a81e308e40c181dc813302640ca821f276e06d204cc09901e208d40b28bd1003a1ca40379025020f47240ec40f181e202660b1821103661d943949025111247241208099005d04167d48fab019a376a065cf1f1e2a032c79640fd9bfe03347fd409180de0072003c4270336001c0cb8091248e0a0a048c3fb0b2a02441094007a776001a071c5930039001e213826d020a1b8c141800703aa0b4c1224007884e041437182832526001c0e9401b803600340714091884e0414037831301fa06dc141907104da07540da824501e602447774105884e007207ec3d500de0c4c94181b681ef4b0c5de90f3025d02e695c81dc813709ec13e804f97ee013a047cf0b1b960714744407d8a8e153c932407b8d2a0d2ca1f8d60805f26ec11080b901ee2b0417f83e90c9e0a9404d8ad901ee2b040178acf011e29c4110837d07062b8c510809f0aa211bc03e402f8c9e0bfc1f4802f08fe01ec404855918e503de110924d14e2023c05c409b8442026c05cc37b15d1026e047805d14e1023e1f493c11582026c567828901720bdc4dd822101b2136482b8ad9129e023c51040b9878a0fa423b822081370d641104059861e016404d864f062605f204dc09b061e03f408186d70fee408402c831300de4a8c0e74059813603f403780b906560c3c1f293c104ee05fc12c80588137026c03783090499026e187809b07ce4f04184824e81370b1418780fd020603dc05c817d029a05d432780b520d21fdc4009021081e041408084cf17ba1c2c34e8657098212fc23c81ed179608b41fe90af1eb2067c0d7822722d6518404d410582ea47cc0e440fd80ba02e207bc30f062601bc07e80f7041903f618480fd05ee0c3c18980b919fe0414037810705a6073a083c06f06120a8417b830f062602e467f80fd27820416037827702fa05fc0bb82930b0e02b40fe410387a20f3c0bb40f782f6204c11040ed89be46d2032c30f00c90066231801881d3118400c40e188be006206fc45b0031034622c8018819b115c00c40cb88aa006205fc453003102de23280188167201c099403b880600ea058c0d1020d029e2bc80cc810f0c3c285408187d6080a03dc3cf0531017e26780ca802b0054389405583b20a0c4a781dc8017002c055404f9f1e0082019c0551fa100060008003009e2fe406f84670c1218d403d8263006604b400e40338006013c5fc80df0b1a15cc23484670b6500060008609009e000c5fc82e900660b94324863500be00e203cc2b90a6202040d2405f823204042748171003900060008033893e000c0278bf904c6037c1618003009e2fe413180df00be12dc23384690b660072000c0030c12013c1338bf904c6037c019846708d2114431a807b0001017e2b9849d01d1000625c823f057214c4043805f000100ce84080b70006013c5fc80df08ce11a422886090c6a01ec1318267014e038401984b9017e126c15c8531010e5034000c2430e120002019c04f17f24204053836b04c2000c06f846708d2098c03c8267004a02cc01980b117e60d0c36340b181620aac254857301d30b0c00e40e1809e18240018135002202cc019833f23da092205fc139237102de001804f17f210dc06f40a785ce0db484040879ba6375c3378dd8810314c433786751f7d01ce118811080cb02040e6405f9baa07147554055842e37e201ec0870922006201ac4e3070a479a018cef71e5e19ec79e402da42e0072015c48f035a0062013c1a303ca07b2010c48b045e006200ec01d006200840158073063e0f6c0f1803d0322009c344919b10061c0c016825107fa069a016c02b01d201ca013c02b00e600f41f4801d00420c7c01883db267e0d24115802704a200b405b86f8805b00ac03981730321009e00e802100620f6c18f834900060ed4112818f005a0ff43f7801f172606ac12e84dd0302009c20e90ae805700841fb801d006200ac09b802700aa01ac01a801f0cc244ac0c0933280ab00c409b802700560b4c0c8403582b600c409b8027030a161c288801d00420f6c1da822507ea4dec15887350e761a74814880d084a49a4344801d18e651b41288287032100860188021026e009c01582d30e020642015c2d50039008603983c50042095c015803502b6180401380f700e60f1412b8021005600d40ad8601004e0e041f780bf080d00d600e909f006100ae12b81910056056c0188e91003900ae039838100420f0417f86010d7e08f401340218b1200aa00ec03d003a01cc01a80310042056c1c183bf00aa017c00f88c50591017e00e803100e600840ad803500be0ecc112405f8a3600c202ac191003a01cc4248250805709fc013401d806204dc01380ed07ae00d494182c50796007495193cf101202dc3ad87010322193c947401d806204dc01380ed07ae4a0c162802b00ca1fda00cc019003a071c070805500be0d9c3588b7315ce20242c2825f18e62cea02fc019003a071c29f801d0032121c0e3401d803a1b94295801d828a00740f4810300be029c0c980e100aa16248e49247092e1cd40fc821d0451040e0708055028a))) (q (q (ReplayFast.packedGroup 6 0x1ab407385df26c9017601c8033001a007404f8091185e06340f3832500ba0ff4073405d8122003400e8039006618f431f827106e602cc35980c501ce03e43e583de8073009c0168033803a00cc94986e680671adc00e80590066018c3734033801a007404f86c30d6e009413886bd00ba01a401c80f300660fe43734039801a09c435b86c30d7a007404f805d004a01a401c810900e201ec0478619027a051c1a681c0811f003413886b70d861af400e809f00ba00940348109012219b40cc407b8c9e0a742e0407188ba3a3a01cc091003a076c0cb80df021200e2034c01d00b217340c581970c9e061c21f406387ee407202ec09100d206dc847834d01da026202bc6e70122007402c86a50015011e1458091003a01640be833d02fd00e600e8059085244aa019c091003a0164141819707a2481c9a993ed04d9004604881d90e6602aa006c0330022007402c8275001a00e415981668073007402c90d50d2e191c29280268067004400e805904ea0034373864100660acc07340338dce007402c812f024a12c424a80b08023007402c8275001a004486a86970c8e4ab400e9293004a016424c90d50836192c31c86bd0c821b0c0198253098a04bc24f80f500c603cc039808e8067007402c849925260244267856f025e127c2b680f500c60f4c83883210a6603cc339834b0bd200ca008c01d00b209d400682b30fe9003600e805904ea007402c80c9003a0164008920b00221b0c00680110d76024400e80591dfe3bb4788802900b60d6c1d5807104590046320801d001a01742fe8059099e04bc0968047018e03d408080fb0ade1e2407e841b07a6406c35b83a90d7a18f41a5807b0a66004401c8f8f0c92018c25c805701e503f600e805900b63bd2006c5fd003a0164124800d0add037e0c582fb0475037602c812c818b0d3461782a281671a9c9e4404181220102051c091020e08d203fc025041a01fc0d1408380b22f3429493a08103072408181ec80bf020c02f404183b20ecc01740278dce0104048801d00b2133c01380d9010200940a7812f009e241c79980ff04e219cc0848b9909de05b2040c01d01b2133c03b9055010203741db800302b10206048801d00b20a6c0db80df1d7619cc33d8ec11d7a086406282712611009e040817d00820724116828b003a01643278051014601dc01393b3029a016c9d440a3812200940859068804f007408080410392133c02c857b01ae028c5de8005016610e40134081851601040488081009e0bfc136881f02fd039e02d804e81bf024400e8059053619a2040c09100e3076c409818a809f007402c8efe8083007404f804f00821b9c040801d02de0164365827d17ee18a431f84cf0172039c32780df20da127c984807081cf02440bf818b248e07f206fce07201a037c7ff404f8082007402c82748083020400e8059009e09ec373801d099e19042fe801d02de01640738bf3049202e4154804081cf00740b781bf00b20cac4ae805b1bb63e647d28fb70fda1aec7e4404f8056099c000c0010a9a154c02740818a8a1b9c00e816f0102016c08a4081803a039c267859100b204041718005013e04a407e8080822b01647db410fa85e043602c80430219038e0a8801c817302e4071410d809204ba085c8030e061fdc81291bf2392073a075c28d01d6476203ec3830381015e085807d0066037c02b8de08207083442381a281fb12742eb40f1861a48c2071c0fd1fdd0336a2084e0819737040708dc88187032c06180e901c2378a065cfcb1bbe00647e940c39bba02dc7e640bf9d7203a4759407d9d6a3adc06f8dbc80b301642958059017e13642b9830f0186425c5de879d0a7e153c03e906d0576002422780368187016408a80c306120af2061c0590b1a136408a84bd023e02fc2b984a308d214fc2a386c3288d02fe2438058817302e405f80df1bdd02e66fb80e91fcd02c66e78f1d019a3ca2040cff3200603a47014073822601ca037c31320e1018e7d38fad01d23752029c0cb00a63c6405f8f2280a703840688f12807b105c0128eff0856016a01dc7650361009600e806f007605dc00e816f032a00940ee808102ea014c11c4025810205d41e2803d03ba00ac01283fd0c8a055a015c4cf0039009600e8059007605dc0b7803d0a1e018c058802503ba065405c801d007605dc040817503e600aca2e81650e6a2e6c0af87a70236058a05cc3250b864bca01ed3d9003900ee00e8059010205d437382ff1dfd00ae195808102ea07cc01d85d50329000601580010079020600e80b902ae020494881648103007405c8157042a07741fc8081020605dc02c80c2817302e40b28081023102e600e805907a610541d380e303ba0f4c04081770502040c05c823904de0472071c7cf003902060358195003a02e403781dd01e20204143873302ad020605c806b032a007403781dd00b208e40b2831907960dfc071815701023bba071c0b90472007410a81dd07da01ac0ca80f107f205941bf831900b2472439b876b06ca092c90340c3817208e43279353248e01443fb81f3094e030a05cc10d01c602e40ab40e3803a016408780e3023305dc086828105f6193c0ee83f10231047632787590fee168c32d86d282330a5c093863a821f41c40b2410d8dc60072054c2fb0151042603780f1037e04240868099005e) (ReplayFast.packedGroup 6 0x201ec52b000100ee84b80008073169400040358a8e0002019c53f000100c62c68000805f163c000402d899a0002015c6e50001009e2db8000804b15cc000401d8aa2000200bc4870001005600a806d002d00560008005090e005484b801702260072009c00109b200142c6857300b204040098506803b47c45e44017800215cc9618113057d005600084d90ae601642c68015057e044c04e84af01ed0056000858d00da0f8406084ae8023004400a8dfd01c2381200ac01901d24022008cff51bda02dc7f6400f8f3a0002006c54f0001002e2698000800f0afc000c0070016003400081bf003a4a4c00785930131003e00e80ad001d002e003800b0122073c01980168017009c007800d0002024400e83c50022002c1c58589015a0102008c3e9004e00340038001037e024400e80110082029c02a4011804e4f1c003400f801a001c048801d00b2003c2c480110806009c00b83c507ba03541c5800b20be424c1ab4011801e00340038001037e007400a801103da02040c280170e66029c0a64011802a003c000801d03aa0fd40088729204a40845c892a302a500460038015003a181c01281d5001e00340008011030a00ea008c00d00021d940084015801e16240038001037e024400e802705360fd4102873b101a0054951912b248e195c3778152802b003c1fa8091000206fc14d80270b12003400e8235041e4a4c012400f801a001c0008091003a07dc0ec8847111200bc0ed800f0b26073a007c091001a001c00081bf003a0fa4a048054801b001c00e805901b2415c1d4901b001a001c00e8059004e1b9c0e5803c801b4db401c8007801a007402c800f0c96133c03c8657000e01dc00a8001012204243278198801f0074267800702020164095801d099e0164003800f002a3b440134015801a007402c81d50dce241a007c01d01ae133c02c8051000e0404015800f05de515425f808d053d003e00e80d7005602b4069800f093e128415d84cf000e02d40808001037e0034836802d0bfe00d42a4850d002a113c029402b800e00ac00081bf003a01fc0ea8098801f0074267800e805b007408080dc801f003400e80590061001e003805b001d001e0168091007e09340228007004901161e7864f03c2000483485c10c321fdc05d813f012500fe01682fb003a016432786611dee4ecc77c402d805605f400e9293049e02440bf827704b20092015c40300020244013802b00b60bfc12a817f01de01f4023402b8806003e373804e8003003400e80590056003c0e4802d000209b417f86e71f8a3ef433784cf1f6900060198000805b000401680338e2e0072016c657001e00ac0e483c501220a0c2dd826c801f0004007801c80570004003d29300390006006801d00b2001c016802b0dce1b24000402b804a007404a806b003a0754048802b017a468c0bf402b803a016494183bd073e01bc03581d507ee00cc12790690c9e1fdc38590252042195c5ee921101421a74072806317ee00ac25f4033803a016416992a3101240a402f8088805b001c048801d0506005c1fb81d5048a0b4c147826c802f00941e8800d003a01643738f41010a013c338870a800f005c0168007004d00b6006801d00b2000604f827b04fa00ac0004017802e007402c806b0a8a003404f926b0aaa00b4019827d00c202d48944033803a15140068059013e49ac3f1827d0096036a016c00d003a016404f827a802f00940cb802d002e09b2016c3d101220a0c00e864f01521c2c17a8244802f0f440488283004e007400b864b0e16195c33086ef0489005e00e80d9002e009a006c01d006600b401f8045001a001c94980ad01310036022801d252600cc01f802d013200342bb80250122028c05282b70e69003601287650e62200c0128147009a00b400e8109001a099c12587650c3241a4394864b0ece021c0c5837f07da4a7a026c025007e00341338091003a07640a386190c96193c043817e807f00fc022c02d004d00fe0068267003a016420d86bd019900b600e8059005a41c4016800d04aa007402c86e7007a013c0e5805a805b003412a802d007e016c00e80591dfe1b0c77a403f8e0200b4006825504ce09ac01980250dce013c7888dcf01fe07145cc8010805b011401686b70d7a1b0c00e860b004a0034135803300b24a0c0888189027a00fc8a581790c3201cc026864b0375011600e860b004a003412a80330122068414182d1048900e600e8059048e009a019c01d0072040401c801d0c82011436186c10a9a00cc267810e8067007402c841b0066038c0068bf704d602e4082811700b61c0424480ae808b003401c826b003a0164104802b025d00e600e8059019d00ce00686290122007402c802700661b0c35e86b724d61f8c31f813500ea06f484883f90fb20e7c1d08567007201140b4836e8073003400e862900661b0c3f180752122016413581668067007490b8026801b0074006809704e2022c019863f0072009c1ea806500b24a4c04f841b21720a3c07886c30d7a0ea4a208219056a02640908113093e138c9e2850480730074048805901d6056401293bb0dce2e0c5cc8809007210ac9aa81d880731b9c00e8059278600f402b81a2806700740199217001a007401c8033012e016402e808306ee016c35d8fb680bb003400e80390066025c02c805d0352)) (q (ReplayFast.packedGroup 4 0xec025801b289e11d419d400183c600340198005000e00845fb827b05ee09e40018019003a030c015803b00960104000856d0c96003c008837706ba286c52683f512e1003e01980350d6a21e4342400b801a00cc00380350015001e007806d00ce001a007c01d000a0034019800f002a4af2007c025000a1292004c0c3038a032c6e24005805a00d400e8033001a004c00f802f004600247c780050092010c0dc8213080200dc007914304f1001601a801d00660034009801f000a002421e8025005e1c7c2008fd7006d007e009802f004600240068035003d008e3618026803f007c0218049005e3e3c13c85f104b612ec8a0800e803f499401f8044802700740098033003e003400480351f1e00f436186b9007200a401181b71ed610f42f882790b9618bc25d40298052011c28a8f1f1e4602dc6e180432902001a023ce811d0e0344741401380b2003401a810d24ca0134087800900f23f5c0098006801300cc01a800d17ee0f847c78009209209e2004c00d006a3e3c01983e117ee0024a178278805700ac01e4019808e02fc00c80b71d61002e005805901350136005810d0879009e0128026802703ec009404b804a00b425140479b7636dc0708dbe8003088c0004045973a000200dc01b000101060b88000807f09cc0004037806e) (q (ReplayFast.packedGroup 1 0x7401a800700422fdc001801900120002001cc3f22d2147413c800300810006005800d00660014003802117ee009401a827904f6000c15780010062) (ReplayFast.packedGroup 0 0x2e00b400086c300790006002800d0066)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31517 : (runProg 6 (evenMask 217) (s31517,get4 s31517 0) p31517).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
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
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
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
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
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
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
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
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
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
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3954 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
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
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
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
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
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
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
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
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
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
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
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
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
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
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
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
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6233 := (m.poolC false [10, 15] [12] 0 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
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
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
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
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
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
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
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
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [53, 54] [12] 0 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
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
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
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
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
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
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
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
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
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
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h8 h16 h44 h46 h56 h62 h63 h64 h80 h84 h92 h102 h103 h124 h126 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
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
  have good : Claims4 f s31517 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3878,(R Z7797 u44 44),(R u1 Z3 1)⟩,⟨Z724,(R Z4884 u8 8),Z724,Z724⟩,⟨(R u93 Z1593 93),Z6146,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2554 113),(R Z6863 u44 44),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R (R Z164 u8 8) u20 20),Z4079,(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨(R u29 Z1044 29),Z5095,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1860,(R (R Z6310 u16 16) u80 80),Z1860,Z1860⟩,⟨(R (R u56 Z2866 56) u64 64),(R (R Z7298 u16 16) u80 80),(R (R u56 Z2866 56) u64 64),(R (R u56 Z2866 56) u64 64)⟩⟩,⟨⟨(R u103 Z336 103),Z4329,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R u84 Z1228 84),Z5424,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z2180,Z6460,Z2180,Z2180⟩,⟨Z3337,(R (R (R Z7434 u16 16) u80 80) u92 92),Z3337,Z3337⟩⟩,⟨⟨Z512,Z4675,Z512,Z512⟩,⟨Z1419,Z5838,Z1419,Z1419⟩,⟨(R u63 (R u45 Z2385 45) 63),Z6612,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3616,(R Z7532 u44 44),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3982 u8 8),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4930,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6190 u92 92),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2591 49),(R Z6952 u44 44),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z185,Z4134,Z185,Z185⟩,⟨Z1111,Z5132,Z1111,Z1111⟩,⟨(R u102 Z1970 102),(R (R Z6340 u16 16) u80 80),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u63 Z3018 63),Z7318,(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨Z392,Z4380,Z392,Z392⟩,⟨(R u93 Z1286 93),Z5468,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2224,(R Z6498 u92 92),Z2224,Z2224⟩,⟨Z3427,(R (R (R Z7454 u16 16) u44 44) u80 80),Z3427,Z3427⟩⟩,⟨⟨Z547,(R Z4755 u8 8),Z547,Z547⟩,⟨(R u93 Z1486 93),Z5996,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),(R Z6672 u64 64),(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64)⟩,⟨Z3651,(R (R Z7636 u44 44) u92 92),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4007 u8 8),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z925 84),Z4973,(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R Z1788 u39 39),(R (R Z6233 u16 16) u80 80),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u124 (R u84 Z2674 84) 124),Z7089,(R u124 (R u84 Z2674 84) 124),(R u124 (R u84 Z2674 84) 124)⟩⟩,⟨⟨(R (R Z273 u8 8) u38 38),Z4170,(R (R Z273 u8 8) u38 38),(R (R Z273 u8 8) u38 38)⟩,⟨Z1148,Z5215,Z1148,Z1148⟩,⟨(R u103 (R Z2027 u101 101) 103),Z6378,(R u103 (R Z2027 u101 101) 103),(R u103 (R Z2027 u101 101) 103)⟩,⟨(R u124 Z3092 124),(R Z7394 u64 64),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨Z465,Z4446,Z465,Z465⟩,⟨Z1350,Z5537,Z1350,Z1350⟩,⟨(R u124 Z2276 124),Z6536,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z3489,(R (R (R Z7478 u16 16) u64 64) u80 80),Z3489,Z3489⟩⟩,⟨⟨Z567,(R Z4799 u8 8),Z567,Z567⟩,⟨(R u29 Z1502 29),Z6050,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2496 49),(R (R Z6783 u16 16) u80 80),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3759,(R Z7681 u64 64),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4051,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z988,Z5037,Z988,Z988⟩,⟨Z1831,Z6272,Z1831,Z1831⟩,⟨(R u63 (R u56 Z2796 56) 63),(R (R Z7199 u16 16) u80 80),(R u63 (R u56 Z2796 56) 63),(R u63 (R u56 Z2796 56) 63)⟩⟩,⟨⟨(R u102 Z293 102),Z4228,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1183,Z5248,Z1183,Z1183⟩,⟨(R u109 Z2115 109),(R Z6422 u44 44),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R Z7413 u16 16) u80 80),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z496,Z4526,Z496,Z496⟩,⟨Z1376,Z5638,Z1376,Z1376⟩,⟨(R u109 Z2316 109),(R Z6574 u44 44),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3538,Z7499,Z3538,Z3538⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4827 u8 8),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1553,(R (R Z6110 u16 16) u80 80),Z1553,Z1553⟩,⟨(R u113 Z2521 113),(R (R Z6832 u44 44) u92 92),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3842,(R (R Z7731 u64 64) u92 92),Z3842,Z3842⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3882,Z7806,(R u65 Z19 65)⟩,⟨Z750,Z4908,Z750,Z750⟩,⟨(R (R Z1629 u16 16) u64 64),Z6158,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2558 113),Z6918,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z172,Z4094,Z172,Z172⟩,⟨(R u93 Z1070 93),Z5103,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1866,(R (R Z6316 u16 16) u80 80),Z1866,Z1866⟩,⟨Z2946,(R (R Z7303 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨Z343,Z4345,Z343,Z343⟩,⟨(R u84 Z1233 84),Z5433,(R u84 Z1233 84),(R u84 Z1233 84)⟩,⟨Z2185,(R Z6468 u44 44),Z2185,Z2185⟩,⟨Z3353,(R (R (R Z7439 u16 16) u80 80) u92 92),Z3353,Z3353⟩⟩,⟨⟨Z524,(R Z4736 u8 8),Z524,Z524⟩,⟨(R (R Z1438 u20 20) u60 60),Z5964,(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨(R u63 (R u45 Z2398 45) 63),Z6624,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3620,(R Z7546 u44 44),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z3990 u8 8),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4953,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6200,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2605 113),(R (R Z7070 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z194,Z4142,Z194,Z194⟩,⟨Z1119,Z5142,Z1119,Z1119⟩,⟨(R u102 (R Z1974 u101 101) 102),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u102 (R Z1974 u101 101) 102),(R u102 (R Z1974 u101 101) 102)⟩,⟨(R u124 Z3033 124),(R Z7332 u92 92),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z402,Z4384,Z402,Z402⟩,⟨(R u93 Z1299 93),Z5509,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2235,(R (R Z6506 u44 44) u92 92),Z2235,Z2235⟩,⟨Z3451,(R (R (R Z7460 u16 16) u64 64) u80 80),Z3451,Z3451⟩⟩,⟨⟨Z554,(R Z4761 u8 8),Z554,Z554⟩,⟨(R u93 Z1490 93),Z6008,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2472,Z6690,Z2472,Z2472⟩,⟨Z3710,(R Z7651 u64 64),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4022 u8 8),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z934,Z4985,Z934,Z934⟩,⟨Z1800,Z6240,Z1800,Z1800⟩,⟨(R Z2731 u101 101),(R Z7124 u92 92),(R Z2731 u101 101),(R Z2731 u101 101)⟩⟩,⟨⟨Z281,Z4198,Z281,Z281⟩,⟨Z1154,Z5223,Z1154,Z1154⟩,⟨(R (R (R Z2052 u8 8) u38 38) u39 39),Z6396,(R (R (R Z2052 u8 8) u38 38) u39 39),(R (R (R Z2052 u8 8) u38 38) u39 39)⟩,⟨(R u124 (R Z3103 u92 92) 124),(R (R Z7401 u16 16) u80 80),(R u124 (R Z3103 u92 92) 124),(R u124 (R Z3103 u92 92) 124)⟩⟩,⟨⟨Z472,Z4470,Z472,Z472⟩,⟨(R Z1355 u92 92),Z5572,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u124 Z2282 124),(R Z6544 u44 44),(R u124 Z2282 124),(R u124 Z2282 124)⟩,⟨Z3496,(R (R Z7484 u16 16) u80 80),Z3496,Z3496⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),(R Z4803 u8 8),(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨(R u29 Z1506 29),Z6062,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2506 113),(R (R Z6787 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3764,(R Z7687 u64 64),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4061,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u84 Z1021 84),Z5060,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1846,Z6284,Z1846,Z1846⟩,⟨(R u56 Z2841 56),Z7206,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z317,Z4235,Z317,Z317⟩,⟨Z1193,Z5261,Z1193,Z1193⟩,⟨(R u109 Z2128 109),Z6432,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z3317,(R (R Z7419 u16 16) u80 80),Z3317,Z3317⟩⟩,⟨⟨Z500,Z4532,Z500,Z500⟩,⟨Z1383,Z5666,Z1383,Z1383⟩,⟨(R u109 Z2321 109),Z6584,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3574,(R Z7511 u64 64),Z3574,Z3574⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4833 u8 8),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u63 (R u29 Z1557 29) 63),Z6120,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u49 Z2525 49),(R Z6841 u44 44),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3850,(R Z7741 u44 44),Z3850,Z3850⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3923,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z772 u80 80),Z4914,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1641,(R (R Z6173 u16 16) u80 80),Z1641,Z1641⟩,⟨(R u49 Z2577 49),(R (R Z6937 u16 16) u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z176,Z4101,Z176,Z176⟩,⟨(R u93 Z1083 93),Z5109,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1870,(R (R (R Z6322 u16 16) u44 44) u80 80),Z1870,Z1870⟩,⟨(R Z2970 u60 60),(R Z7309 u92 92),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z347,Z4351,Z347,Z347⟩,⟨Z1241,Z5447,Z1241,Z1241⟩,⟨Z2189,Z6476,Z2189,Z2189⟩,⟨Z3372,(R (R (R (R Z7443 u16 16) u64 64) u80 80) u92 92),Z3372,Z3372⟩⟩,⟨⟨Z536,(R Z4740 u8 8),Z536,Z536⟩,⟨(R u29 Z1471 29),Z5974,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z6638 u44 44),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3637,Z7559,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z3994 u8 8),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z905 u20 20),Z4959,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R Z1735 u38 38),(R Z6208 u44 44),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u113 Z2615 113),(R (R Z7077 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u65 Z221 65),Z4146,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1139,Z5152,Z1139,Z1139⟩,⟨(R u103 Z2010 103),Z6354,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u124 Z3079 124),Z7354,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z406,Z4403,Z406,Z406⟩,⟨Z1311,Z5516,Z1311,Z1311⟩,⟨Z2239,(R Z6520 u92 92),Z2239,Z2239⟩,⟨Z3458,(R (R Z7466 u16 16) u80 80),Z3458,Z3458⟩⟩,⟨⟨Z558,(R Z4770 u8 8),Z558,Z558⟩,⟨(R u93 Z1494 93),Z6020,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2482,Z6704,Z2482,Z2482⟩,⟨Z3722,Z7662,Z3722,Z3722⟩⟩⟩,⟨⟨⟨Z88,(R Z4026 u8 8),Z88,Z88⟩,⟨(R Z959 u20 20),Z4995,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1818,(R Z6252 u92 92),Z1818,Z1818⟩,⟨(R u102 Z2770 102),(R (R Z7188 u16 16) u80 80),(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨Z285,Z4207,Z285,Z285⟩,⟨Z1161,Z5229,Z1161,Z1161⟩,⟨(R u103 Z2063 103),(R Z6406 u92 92),(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64),(R (R Z7405 u16 16) u80 80),(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨Z478,Z4486,Z478,Z478⟩,⟨(R Z1359 u92 92),Z5593,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u124 Z2287 124),Z6554,(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨Z3503,(R (R (R Z7488 u16 16) u64 64) u80 80),Z3503,Z3503⟩⟩,⟨⟨Z606,(R Z4813 u8 8),Z606,Z606⟩,⟨(R u62 (R u29 Z1510 29) 62),Z6078,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u113 Z2511 113),Z6809,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3793,(R (R Z7705 u44 44) u92 92),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4067,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u84 Z1031 84),Z5066,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1850,(R (R Z6296 u16 16) u80 80),Z1850,Z1850⟩,⟨(R u56 Z2847 56),Z7225,(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨Z328,Z4317,Z328,Z328⟩,⟨Z1198,Z5272,Z1198,Z1198⟩,⟨(R (R Z2157 u44 44) u46 46),Z6440,(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨Z3321,(R (R Z7424 u16 16) u80 80),Z3321,Z3321⟩⟩,⟨⟨Z504,Z4568,Z504,Z504⟩,⟨(R Z1407 u92 92),Z5710,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u109 Z2356 109),Z6592,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3582,(R Z7516 u92 92),Z3582,Z3582⟩⟩,⟨⟨(R (R Z694 u16 16) u46 46),(R Z4844 u8 8),(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,⟨(R u29 Z1567 29),(R Z6128 u92 92),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2529 49),Z6848,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3861,(R Z7748 u44 44),Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3976 u8 8),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z830,Z4924,Z830,Z830⟩,⟨(R (R Z1655 u80 80) u92 92),Z6180,(R (R Z1655 u80 80) u92 92),(R (R Z1655 u80 80) u92 92)⟩,⟨(R u49 Z2587 49),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u84 Z181 84),Z4123,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1101,Z5121,Z1101,Z1101⟩,⟨(R u102 Z1966 102),(R (R Z6330 u16 16) u80 80),(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R u124 Z2988 124),Z7314,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z385,Z4374,Z385,Z385⟩,⟨(R u29 Z1255 29),Z5457,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2211 u44 44),Z6488,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3385,(R (R Z7447 u16 16) u80 80),Z3385,Z3385⟩⟩,⟨⟨Z543,(R Z4746 u8 8),Z543,Z543⟩,⟨(R u29 Z1477 29),(R Z5988 u92 92),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R (R (R Z2456 u44 44) u46 46) u64 64),Z6656,(R (R (R Z2456 u44 44) u46 46) u64 64),(R (R (R Z2456 u44 44) u46 46) u64 64)⟩,⟨Z3644,(R Z7577 u64 64),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3999 u8 8),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z921 84),Z4967,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u102 Z1751 102),Z6220,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨Z2628,(R Z7084 u92 92),Z2628,Z2628⟩⟩,⟨⟨Z255,Z4162,Z255,Z255⟩,⟨Z1144,Z5209,Z1144,Z1144⟩,⟨(R u103 Z2022 103),Z6366,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u124 Z3084 124),Z7371,(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨(R u65 Z447 65),Z4426,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1323,Z5527,Z1323,Z1323⟩,⟨Z2270,(R Z6528 u92 92),Z2270,Z2270⟩,⟨Z3464,(R (R (R Z7472 u16 16) u44 44) u80 80),Z3464,Z3464⟩⟩,⟨⟨Z562,(R Z4774 u8 8),Z562,Z562⟩,⟨(R u93 Z1498 93),Z6034,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R Z2486 u80 80),Z6770,(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3739,Z7673,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4030 u8 8),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u84 Z970 84),Z5006,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1824,Z6262,Z1824,Z1824⟩,⟨(R u63 (R u56 Z2789 56) 63),(R (R Z7193 u16 16) u80 80),(R u63 (R u56 Z2789 56) 63),(R u63 (R u56 Z2789 56) 63)⟩⟩,⟨⟨(R u102 Z289 102),Z4212,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1172,Z5240,Z1172,Z1172⟩,⟨(R u102 Z2071 102),Z6414,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u62 (R (R Z3183 u46 46) u61 61) 62),(R (R Z7409 u16 16) u80 80),(R u62 (R (R Z3183 u46 46) u61 61) 62),(R u62 (R (R Z3183 u46 46) u61 61) 62)⟩⟩,⟨⟨Z489,Z4494,Z489,Z489⟩,⟨Z1368,Z5603,Z1368,Z1368⟩,⟨(R u45 Z2305 45),Z6564,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3527,(R Z7494 u44 44),Z3527,Z3527⟩⟩,⟨⟨(R Z615 u92 92),(R Z4819 u8 8),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R u93 Z1531 93),Z6092,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2516 113),Z6825,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3826,(R Z7718 u92 92),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4072,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R u84 Z1039 84) u92 92),Z5089,(R (R u84 Z1039 84) u92 92),(R (R u84 Z1039 84) u92 92)⟩,⟨Z1854,(R (R Z6304 u16 16) u80 80),Z1854,Z1854⟩,⟨(R u56 Z2856 56),(R Z7265 u44 44),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨Z332,Z4322,Z332,Z332⟩,⟨Z1203,Z5418,Z1203,Z1203⟩,⟨Z2171,(R Z6452 u92 92),Z2171,Z2171⟩,⟨Z3328,(R (R Z7430 u16 16) u80 80),Z3328,Z3328⟩⟩,⟨⟨Z508,Z4651,Z508,Z508⟩,⟨(R Z1411 u92 92),Z5733,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u109 Z2362 109),(R Z6602 u44 44),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3596,(R (R Z7521 u64 64) u92 92),Z3596,Z3596⟩⟩,⟨⟨(R Z719 u80 80),(R Z4854 u8 8),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1581 93),Z6138,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2549 113),(R Z6856 u44 44),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3874,Z7770,Z3874,Z3874⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3879,(R (R Z7802 u44 44) u64 64),(R u1 Z5 1)⟩,⟨(R Z745 u16 16),(R Z4889 u8 8),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1606,Z6148,Z1606,Z1606⟩,⟨(R u113 Z2555 113),(R (R Z6868 u44 44) u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z165 u20 20),Z4080,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u29 Z1051 29),Z5096,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1862,(R (R Z6312 u16 16) u80 80),Z1862,Z1862⟩,⟨(R u49 Z2895 49),(R (R Z7299 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z340,Z4332,Z340,Z340⟩,⟨Z1229,Z5425,Z1229,Z1229⟩,⟨Z2182,Z6462,Z2182,Z2182⟩,⟨Z3339,(R (R (R Z7435 u16 16) u80 80) u92 92),Z3339,Z3339⟩⟩,⟨⟨Z518,Z4676,Z518,Z518⟩,⟨Z1425,Z5954,Z1425,Z1425⟩,⟨(R u45 Z2386 45),Z6614,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3617,Z7533,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3983 u8 8),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4931,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6192 u92 92),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2602 113),Z6953,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u84 Z186 84),Z4136,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1114,Z5133,Z1114,Z1114⟩,⟨(R u102 (R Z1971 u101 101) 102),(R (R Z6341 u16 16) u80 80),(R u102 (R Z1971 u101 101) 102),(R u102 (R Z1971 u101 101) 102)⟩,⟨(R Z3023 u60 60),Z7320,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z398,Z4381,Z398,Z398⟩,⟨(R u93 Z1287 93),Z5488,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2225,(R Z6500 u92 92),Z2225,Z2225⟩,⟨Z3430,(R (R Z7455 u16 16) u80 80),Z3430,Z3430⟩⟩,⟨⟨Z548,(R Z4756 u8 8),Z548,Z548⟩,⟨(R u93 Z1487 93),Z5998,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2466,Z6673,Z2466,Z2466⟩,⟨Z3665,(R Z7641 u92 92),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4008 u8 8),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z926,Z4974,Z926,Z926⟩,⟨Z1789,(R (R Z6234 u16 16) u80 80),Z1789,Z1789⟩,⟨(R u49 Z2682 49),Z7091,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z275,Z4171,Z275,Z275⟩,⟨Z1149,Z5216,Z1149,Z1149⟩,⟨(R u103 (R Z2029 u101 101) 103),Z6382,(R u103 (R Z2029 u101 101) 103),(R u103 (R Z2029 u101 101) 103)⟩,⟨(R u124 Z3095 124),(R (R Z7398 u16 16) u80 80),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨Z466,Z4447,Z466,Z466⟩,⟨Z1351,Z5546,Z1351,Z1351⟩,⟨Z2277,Z6538,Z2277,Z2277⟩,⟨Z3491,(R (R Z7480 u16 16) u80 80),Z3491,Z3491⟩⟩,⟨⟨Z568,(R Z4800 u8 8),Z568,Z568⟩,⟨(R u29 Z1503 29),Z6054,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2497 49),(R (R Z6784 u16 16) u80 80),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3760,Z7682,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4054,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u84 Z1016 84),Z5042,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1834,Z6276,Z1834,Z1834⟩,⟨(R u103 Z2829 103),(R (R Z7200 u16 16) u80 80),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z294,Z4231,Z294,Z294⟩,⟨Z1184,Z5251,Z1184,Z1184⟩,⟨(R u109 Z2116 109),(R Z6424 u44 44),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u63 (R Z3237 u61 61) 63),(R (R Z7414 u16 16) u80 80),(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨Z497,Z4527,Z497,Z497⟩,⟨Z1380,Z5653,Z1380,Z1380⟩,⟨(R u109 Z2317 109),(R Z6576 u44 44),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3540,(R Z7500 u64 64),Z3540,Z3540⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4828 u8 8),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1554 29),(R (R Z6112 u16 16) u80 80),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2522,(R Z6833 u92 92),Z2522,Z2522⟩,⟨Z3847,Z7733,Z3847,Z3847⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3883,Z7808,(R u65 Z20 65)⟩,⟨Z767,Z4909,Z767,Z767⟩,⟨(R (R Z1630 u16 16) u64 64),Z6164,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨Z2574,(R (R Z6932 u16 16) u80 80),Z2574,Z2574⟩⟩,⟨⟨(R u84 Z173 84),Z4095,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R u93 Z1076 93),Z5104,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1867,(R (R Z6318 u16 16) u80 80),Z1867,Z1867⟩,⟨(R u62 Z2952 62),(R (R Z7305 u16 16) u80 80),(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨(R u103 Z344 103),Z4346,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1235,Z5438,Z1235,Z1235⟩,⟨Z2186,Z6470,Z2186,Z2186⟩,⟨Z3355,(R (R (R Z7440 u16 16) u80 80) u92 92),Z3355,Z3355⟩⟩,⟨⟨Z525,(R Z4737 u8 8),Z525,Z525⟩,⟨(R (R Z1439 u20 20) u60 60),Z5968,(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨(R u109 Z2409 109),(R Z6630 u44 44),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3632,(R Z7547 u44 44),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z3991 u8 8),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z883,Z4954,Z883,Z883⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6202,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2612 113),(R (R (R Z7071 u16 16) u80 80) u92 92),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u1 Z195 1),Z4143,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1128,Z5143,Z1128,Z1128⟩,⟨(R u102 (R Z1975 u101 101) 102),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u102 (R Z1975 u101 101) 102),(R u102 (R Z1975 u101 101) 102)⟩,⟨(R u124 Z3034 124),(R Z7336 u44 44),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R Z403 u80 80),Z4394,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1307,Z5510,Z1307,Z1307⟩,⟨Z2236,(R (R Z6508 u44 44) u92 92),Z2236,Z2236⟩,⟨Z3452,(R (R (R Z7461 u16 16) u44 44) u80 80),Z3452,Z3452⟩⟩,⟨⟨Z555,(R Z4762 u8 8),Z555,Z555⟩,⟨(R u93 Z1491 93),Z6012,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2473,Z6692,Z2473,Z2473⟩,⟨Z3716,(R Z7659 u64 64),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4023 u8 8),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z936,Z4986,Z936,Z936⟩,⟨(R u103 Z1808 103),Z6242,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2734,(R Z7169 u64 64),Z2734,Z2734⟩⟩,⟨⟨(R u102 Z282 102),Z4202,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1155,Z5224,Z1155,Z1155⟩,⟨(R u103 (R u102 Z2057 102) 103),(R Z6400 u64 64),(R u103 (R u102 Z2057 102) 103),(R u103 (R u102 Z2057 102) 103)⟩,⟨(R u124 (R Z3104 u92 92) 124),(R (R Z7402 u16 16) u80 80),(R u124 (R Z3104 u92 92) 124),(R u124 (R Z3104 u92 92) 124)⟩⟩,⟨⟨Z475,Z4471,Z475,Z475⟩,⟨(R Z1356 u92 92),Z5587,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨Z2283,Z6546,Z2283,Z2283⟩,⟨Z3498,(R (R (R Z7485 u16 16) u64 64) u80 80),Z3498,Z3498⟩⟩,⟨⟨Z593,(R Z4806 u8 8),Z593,Z593⟩,⟨(R u62 (R u29 Z1507 29) 62),Z6066,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u113 Z2507 113),(R (R Z6789 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3767,(R Z7689 u92 92),Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4062,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u84 Z1025 84),Z5061,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1847,Z6288,Z1847,Z1847⟩,⟨(R u56 Z2843 56),(R Z7208 u44 44),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R Z321 u8 8),Z4313,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1195,Z5263,Z1195,Z1195⟩,⟨Z2133,Z6434,Z2133,Z2133⟩,⟨Z3318,(R (R Z7421 u16 16) u80 80),Z3318,Z3318⟩⟩,⟨⟨Z501,Z4534,Z501,Z501⟩,⟨Z1400,Z5667,Z1400,Z1400⟩,⟨(R u109 Z2323 109),Z6586,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3575,(R Z7512 u92 92),Z3575,Z3575⟩⟩,⟨⟨Z671,(R Z4839 u8 8),Z671,Z671⟩,⟨(R u29 Z1564 29),Z6122,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2526 49),Z6842,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3854,Z7742,Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3954,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z773 u80 80),Z4916,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1647,(R (R Z6174 u16 16) u80 80),Z1647,Z1647⟩,⟨(R u49 Z2578 49),(R (R Z6940 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u84 Z177 84),Z4103,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1095,Z5110,Z1095,Z1095⟩,⟨(R (R Z1894 u38 38) u39 39),(R (R (R Z6324 u16 16) u44 44) u80 80),(R (R Z1894 u38 38) u39 39),(R (R Z1894 u38 38) u39 39)⟩,⟨(R u124 Z2976 124),Z7310,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z380,Z4352,Z380,Z380⟩,⟨(R u84 Z1244 84),Z5448,(R u84 Z1244 84),(R u84 Z1244 84)⟩,⟨Z2205,Z6478,Z2205,Z2205⟩,⟨Z3373,(R (R Z7444 u16 16) u80 80),Z3373,Z3373⟩⟩,⟨⟨Z539,(R Z4741 u8 8),Z539,Z539⟩,⟨(R u29 Z1473 29),Z5976,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2421 109),(R Z6640 u44 44),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3639,(R Z7560 u64 64),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3995 u8 8),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z906 u20 20),Z4960,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1736,Z6210,Z1736,Z1736⟩,⟨(R u113 Z2616 113),(R (R Z7080 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z232 65),Z4147,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1140,Z5173,Z1140,Z1140⟩,⟨(R u103 Z2011 103),(R Z6358 u92 92),(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u124 Z3080 124),Z7356,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R u1 Z408 1),Z4422,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1316,Z5521,Z1316,Z1316⟩,⟨Z2240,(R Z6522 u92 92),Z2240,Z2240⟩,⟨Z3460,(R (R (R Z7467 u16 16) u64 64) u80 80),Z3460,Z3460⟩⟩,⟨⟨Z559,(R Z4771 u8 8),Z559,Z559⟩,⟨(R u93 Z1495 93),Z6024,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R Z2483 u80 80),(R Z6712 u64 64),(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3733,Z7663,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4027 u8 8),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z960 u20 20),Z4996,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1819,Z6254,Z1819,Z1819⟩,⟨(R u102 Z2779 102),(R (R Z7190 u16 16) u80 80),(R u102 Z2779 102),(R u102 Z2779 102)⟩⟩,⟨⟨(R u102 Z286 102),Z4208,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1167,Z5230,Z1167,Z1167⟩,⟨(R u103 Z2065 103),(R Z6408 u92 92),(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R Z7406 u16 16) u80 80),(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩,⟨⟨Z483,Z4487,Z483,Z483⟩,⟨Z1360,Z5598,Z1360,Z1360⟩,⟨(R u124 Z2288 124),Z6556,(R u124 Z2288 124),(R u124 Z2288 124)⟩,⟨Z3505,(R Z7490 u92 92),Z3505,Z3505⟩⟩,⟨⟨(R (R Z612 u80 80) u92 92),(R Z4814 u8 8),(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨(R u93 Z1527 93),Z6080,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2512 113),Z6821,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3794,(R Z7706 u92 92),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4069,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u84 Z1034 84),Z5067,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1851,(R (R Z6298 u16 16) u80 80),Z1851,Z1851⟩,⟨(R u56 Z2850 56),(R Z7231 u44 44),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨Z329,Z4318,Z329,Z329⟩,⟨Z1199,Z5292,Z1199,Z1199⟩,⟨(R (R Z2158 u44 44) u46 46),Z6444,(R (R Z2158 u44 44) u46 46),(R (R Z2158 u44 44) u46 46)⟩,⟨Z3323,(R (R Z7425 u16 16) u80 80),Z3323,Z3323⟩⟩,⟨⟨Z505,Z4569,Z505,Z505⟩,⟨(R Z1408 u92 92),Z5711,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u109 (R u102 Z2357 102) 109),Z6596,(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,⟨Z3585,(R Z7517 u92 92),Z3585,Z3585⟩⟩,⟨⟨(R (R Z695 u16 16) u46 46),(R Z4849 u8 8),(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,⟨(R u63 (R u29 Z1568 29) 63),Z6130,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u49 Z2530 49),(R Z6849 u44 44),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3866,(R (R Z7753 u44 44) u64 64),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z3978 u8 8),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4925,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1657 u80 80) u92 92),Z6182,(R (R Z1657 u80 80) u92 92),(R (R Z1657 u80 80) u92 92)⟩,⟨(R u49 Z2588 49),Z6946,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z182,Z4124,Z182,Z182⟩,⟨Z1105,Z5122,Z1105,Z1105⟩,⟨(R u102 Z1967 102),(R (R Z6332 u16 16) u80 80),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R Z2997 u126 126),Z7315,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z386,Z4377,Z386,Z386⟩,⟨(R u29 Z1260 29),Z5458,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R Z2212 u44 44),(R Z6492 u64 64),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3388,(R (R Z7451 u16 16) u80 80),Z3388,Z3388⟩⟩,⟨⟨Z544,(R Z4751 u8 8),Z544,Z544⟩,⟨(R (R u29 Z1483 29) u61 61),Z5990,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R (R (R Z2457 u16 16) u44 44) u46 46),Z6658,(R (R (R Z2457 u16 16) u44 44) u46 46),(R (R (R Z2457 u16 16) u44 44) u46 46)⟩,⟨Z3645,(R Z7585 u92 92),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4002 u8 8),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z922 84),Z4968,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u102 Z1756 102),Z6224,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R (R Z2652 u20 20) u60 60),Z7085,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z264,Z4163,Z264,Z264⟩,⟨Z1145,Z5210,Z1145,Z1145⟩,⟨(R u103 (R Z2024 u101 101) 103),Z6368,(R u103 (R Z2024 u101 101) 103),(R u103 (R Z2024 u101 101) 103)⟩,⟨(R u124 Z3086 124),(R Z7376 u64 64),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨Z455,Z4427,Z455,Z455⟩,⟨Z1327,Z5532,Z1327,Z1327⟩,⟨(R u124 Z2271 124),(R (R Z6530 u64 64) u92 92),(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨Z3465,(R (R (R (R Z7473 u16 16) u44 44) u64 64) u80 80),Z3465,Z3465⟩⟩,⟨⟨Z563,(R Z4777 u8 8),Z563,Z563⟩,⟨(R u93 Z1499 93),Z6036,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R Z2487 u80 80),Z6771,(R Z2487 u80 80),(R Z2487 u80 80)⟩,⟨Z3741,Z7674,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4031 u8 8),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u84 Z971 84),Z5007,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1825,(R Z6266 u44 44),Z1825,Z1825⟩,⟨(R u56 Z2791 56),(R (R Z7194 u16 16) u80 80),(R u56 Z2791 56),(R u56 Z2791 56)⟩⟩,⟨⟨Z290,Z4216,Z290,Z290⟩,⟨Z1175,Z5241,Z1175,Z1175⟩,⟨Z2083,Z6416,Z2083,Z2083⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R (R Z7410 u16 16) u64 64) u80 80),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z491,Z4495,Z491,Z491⟩,⟨Z1369,Z5611,Z1369,Z1369⟩,⟨(R (R (R u45 Z2312 45) u46 46) u61 61),(R Z6568 u64 64),(R (R (R u45 Z2312 45) u46 46) u61 61),(R (R (R u45 Z2312 45) u46 46) u61 61)⟩,⟨Z3528,Z7495,Z3528,Z3528⟩⟩,⟨⟨(R (R Z616 u80 80) u92 92),(R Z4820 u8 8),(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨(R u93 Z1532 93),(R Z6098 u64 64),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2517 113),(R Z6828 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3827,(R Z7719 u92 92),Z3827,Z3827⟩⟩⟩,⟨⟨⟨Z139,Z4074,Z139,Z139⟩,⟨(R (R u84 Z1040 84) u92 92),Z5090,(R (R u84 Z1040 84) u92 92),(R (R u84 Z1040 84) u92 92)⟩,⟨Z1855,(R (R (R Z6306 u16 16) u80 80) u92 92),Z1855,Z1855⟩,⟨(R u56 Z2859 56),(R (R Z7293 u16 16) u80 80),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨(R u103 Z333 103),Z4325,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨(R u56 Z1205 56),Z5419,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z2176,Z6454,Z2176,Z2176⟩,⟨Z3331,(R (R Z7431 u16 16) u80 80),Z3331,Z3331⟩⟩,⟨⟨Z509,Z4654,Z509,Z509⟩,⟨Z1412,Z5738,Z1412,Z1412⟩,⟨(R u109 (R u102 Z2364 102) 109),(R Z6604 u44 44),(R u109 (R u102 Z2364 102) 109),(R u109 (R u102 Z2364 102) 109)⟩,⟨Z3613,Z7522,Z3613,Z3613⟩⟩,⟨⟨(R Z720 u80 80),(R Z4861 u8 8),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1582 93),Z6140,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2551 113),Z6857,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3875,(R Z7775 u64 64),Z3875,Z3875⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3880,Z7803,(R u1 Z11 1)⟩,⟨(R Z747 u16 16),Z4906,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1627 u16 16),Z6154,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2556 113),Z6872,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R (R Z166 u8 8) u20 20),Z4081,(R (R Z166 u8 8) u20 20),(R (R Z166 u8 8) u20 20)⟩,⟨(R u29 Z1057 29),Z5097,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1863,(R (R Z6313 u16 16) u80 80),Z1863,Z1863⟩,⟨(R u113 Z2933 113),(R (R (R Z7300 u16 16) u44 44) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u103 Z341 103),Z4341,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1230,Z5426,Z1230,Z1230⟩,⟨Z2183,Z6464,Z2183,Z2183⟩,⟨Z3351,(R (R (R (R Z7437 u16 16) u44 44) u80 80) u92 92),Z3351,Z3351⟩⟩,⟨⟨Z519,(R Z4733 u8 8),Z519,Z519⟩,⟨(R (R Z1435 u20 20) u60 60),Z5958,(R (R Z1435 u20 20) u60 60),(R (R Z1435 u20 20) u60 60)⟩,⟨(R u63 (R u45 Z2394 45) 63),Z6616,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3618,Z7534,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3984 u8 8),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4932,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6194,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2603 113),Z7054,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u84 Z187 84),Z4138,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1116,Z5138,Z1116,Z1116⟩,⟨(R u102 (R Z1972 u101 101) 102),(R (R Z6342 u16 16) u80 80),(R u102 (R Z1972 u101 101) 102),(R u102 (R Z1972 u101 101) 102)⟩,⟨(R u124 Z3028 124),Z7323,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R Z400 u80 80),Z4382,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R u93 Z1292 93),Z5489,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2230,(R Z6502 u92 92),Z2230,Z2230⟩,⟨Z3433,(R (R Z7458 u16 16) u80 80),Z3433,Z3433⟩⟩,⟨⟨Z550,(R Z4757 u8 8),Z550,Z550⟩,⟨(R u93 Z1488 93),Z6000,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2467,Z6676,Z2467,Z2467⟩,⟨Z3691,(R (R Z7642 u64 64) u92 92),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4010 u8 8),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z927,Z4980,Z927,Z927⟩,⟨(R u103 Z1796 103),(R (R Z6236 u16 16) u80 80),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2708 113),Z7092,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z276,Z4172,Z276,Z276⟩,⟨Z1151,Z5217,Z1151,Z1151⟩,⟨Z2030,Z6386,Z2030,Z2030⟩,⟨(R u124 (R Z3101 u92 92) 124),(R (R Z7399 u16 16) u80 80),(R u124 (R Z3101 u92 92) 124),(R u124 (R Z3101 u92 92) 124)⟩⟩,⟨⟨Z470,Z4450,Z470,Z470⟩,⟨Z1353,Z5566,Z1353,Z1353⟩,⟨(R u124 Z2278 124),Z6540,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3493,(R (R Z7481 u16 16) u80 80),Z3493,Z3493⟩⟩,⟨⟨Z573,(R Z4801 u8 8),Z573,Z573⟩,⟨(R u62 (R u29 Z1504 29) 62),(R Z6058 u92 92),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u49 Z2502 49),(R (R Z6785 u16 16) u80 80),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3762,(R Z7684 u64 64),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4055,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u84 Z1018 84),Z5058,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1837,Z6278,Z1837,Z1837⟩,⟨(R u103 Z2832 103),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z300,Z4232,Z300,Z300⟩,⟨Z1186,Z5253,Z1186,Z1186⟩,⟨(R u109 Z2121 109),Z6426,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u124 Z3309 124),(R (R (R Z7416 u16 16) u44 44) u80 80),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩,⟨⟨Z498,Z4528,Z498,Z498⟩,⟨Z1381,Z5656,Z1381,Z1381⟩,⟨(R u109 Z2318 109),Z6578,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3566,Z7503,Z3566,Z3566⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4831 u8 8),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1555 29),Z6114,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2523 49),Z6839,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3848,Z7735,Z3848,Z3848⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3885,(R Z7811 u64 64),(R u65 Z21 65)⟩,⟨Z769,Z4910,Z769,Z769⟩,⟨(R (R Z1631 u16 16) u64 64),Z6170,(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨Z2575,(R (R Z6934 u16 16) u80 80),Z2575,Z2575⟩⟩,⟨⟨Z174,Z4098,Z174,Z174⟩,⟨(R u93 Z1077 93),Z5105,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1868,(R (R Z6320 u16 16) u80 80),Z1868,Z1868⟩,⟨(R u62 Z2953 62),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨(R u103 Z345 103),Z4349,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u84 Z1238 84),Z5443,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z2187,Z6472,Z2187,Z2187⟩,⟨Z3357,(R (R (R Z7441 u16 16) u80 80) u92 92),Z3357,Z3357⟩⟩,⟨⟨Z529,(R Z4738 u8 8),Z529,Z529⟩,⟨(R u29 Z1468 29),(R (R Z5970 u16 16) u80 80),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z6632 u44 44),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3633,Z7552,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3992 u8 8),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z900,Z4955,Z900,Z900⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6204,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2613 113),(R (R Z7072 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u1 Z206 1),Z4144,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1133,Z5150,Z1133,Z1133⟩,⟨(R u103 Z2008 103),Z6350,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u124 Z3035 124),Z7341,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R Z404 u80 80),Z4398,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1309,Z5511,Z1309,Z1309⟩,⟨Z2237,(R Z6512 u92 92),Z2237,Z2237⟩,⟨Z3454,(R (R Z7462 u16 16) u80 80),Z3454,Z3454⟩⟩,⟨⟨Z556,(R Z4763 u8 8),Z556,Z556⟩,⟨(R u93 Z1492 93),Z6014,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2475,Z6696,Z2475,Z2475⟩,⟨Z3718,(R Z7660 u44 44),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4024 u8 8),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z957 u20 20),Z4991,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u103 Z1809 103),Z6244,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u62 (R u56 Z2745 56) 62),(R (R Z7173 u16 16) u80 80),(R u62 (R u56 Z2745 56) 62),(R u62 (R u56 Z2745 56) 62)⟩⟩,⟨⟨(R u102 Z283 102),Z4203,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨Z1158,Z5225,Z1158,Z1158⟩,⟨(R u103 (R u102 Z2058 102) 103),Z6402,(R u103 (R u102 Z2058 102) 103),(R u103 (R u102 Z2058 102) 103)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7403 u16 16) u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z476,Z4472,Z476,Z476⟩,⟨(R Z1357 u92 92),Z5588,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u124 Z2284 124),Z6548,(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨Z3500,(R (R Z7486 u16 16) u80 80),Z3500,Z3500⟩⟩,⟨⟨Z595,(R Z4807 u8 8),Z595,Z595⟩,⟨(R u29 Z1508 29),Z6070,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2509 113),(R (R Z6791 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3769,(R Z7691 u92 92),Z3769,Z3769⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4064,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u84 Z1027 84),Z5062,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1848,(R Z6292 u64 64),Z1848,Z1848⟩,⟨(R u56 Z2844 56),(R Z7216 u92 92),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),Z4314,(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,⟨Z1196,Z5270,Z1196,Z1196⟩,⟨Z2136,Z6436,Z2136,Z2136⟩,⟨Z3319,(R (R (R Z7422 u16 16) u64 64) u80 80),Z3319,Z3319⟩⟩,⟨⟨Z502,Z4535,Z502,Z502⟩,⟨Z1403,Z5688,Z1403,Z1403⟩,⟨(R u109 Z2324 109),Z6588,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3578,(R Z7513 u92 92),Z3578,Z3578⟩⟩,⟨⟨Z688,(R Z4842 u8 8),Z688,Z688⟩,⟨(R u29 Z1565 29),Z6124,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2527 49),Z6846,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3855,Z7746,Z3855,Z3855⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3974 u8 8),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z774 u80 80),Z4922,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R (R Z1653 u80 80) u92 92),(R (R Z6176 u16 16) u80 80),(R (R Z1653 u80 80) u92 92),(R (R Z1653 u80 80) u92 92)⟩,⟨(R u49 Z2579 49),(R (R Z6941 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z178,Z4104,Z178,Z178⟩,⟨Z1098,Z5116,Z1098,Z1098⟩,⟨(R u102 Z1962 102),(R (R Z6326 u16 16) u80 80),(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨Z2982,Z7311,Z2982,Z2982⟩⟩,⟨⟨Z382,Z4369,Z382,Z382⟩,⟨(R Z1251 u120 120),Z5449,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨Z2209,Z6480,Z2209,Z2209⟩,⟨Z3375,(R (R Z7445 u16 16) u80 80),Z3375,Z3375⟩⟩,⟨⟨Z541,(R Z4744 u8 8),Z541,Z541⟩,⟨(R u29 Z1474 29),Z5980,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z6648 u44 44),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3641,(R Z7567 u92 92),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3996 u8 8),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z907 u20 20),Z4961,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R Z1737 u38 38),Z6216,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2617 113),Z7082,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z244 u101 101),Z4148,(R Z244 u101 101),(R Z244 u101 101)⟩,⟨Z1142,Z5178,Z1142,Z1142⟩,⟨(R u103 Z2013 103),(R Z6360 u92 92),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u124 Z3081 124),(R Z7363 u44 44),(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩,⟨⟨(R u65 Z434 65),Z4423,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1321,Z5522,Z1321,Z1321⟩,⟨Z2241,(R Z6524 u92 92),Z2241,Z2241⟩,⟨Z3462,(R (R (R Z7468 u16 16) u44 44) u80 80),Z3462,Z3462⟩⟩,⟨⟨Z560,(R Z4772 u8 8),Z560,Z560⟩,⟨(R u93 Z1496 93),(R Z6028 u64 64),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R Z2484 u80 80),Z6766,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3735,(R Z7666 u64 64),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4028 u8 8),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u84 Z967 84),Z4997,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1821,Z6256,Z1821,Z1821⟩,⟨(R (R Z2782 u120 120) u126 126),(R (R (R Z7191 u16 16) u80 80) u92 92),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨Z287,Z4210,Z287,Z287⟩,⟨Z1169,Z5236,Z1169,Z1169⟩,⟨(R u102 Z2067 102),Z6410,(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64),(R (R Z7407 u16 16) u80 80),(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨Z486,Z4492,Z486,Z486⟩,⟨Z1362,Z5601,Z1362,Z1362⟩,⟨Z2290,Z6558,Z2290,Z2290⟩,⟨Z3506,Z7491,Z3506,Z3506⟩⟩,⟨⟨(R Z613 u80 80),(R Z4815 u8 8),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1528 93),Z6082,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2513 113),(R Z6822 u44 44),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3799,(R Z7707 u92 92),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4070,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R u84 Z1036 84) u92 92),Z5068,(R (R u84 Z1036 84) u92 92),(R (R u84 Z1036 84) u92 92)⟩,⟨Z1852,(R (R Z6300 u16 16) u80 80),Z1852,Z1852⟩,⟨(R u56 Z2852 56),(R Z7237 u64 64),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R u103 Z330 103),Z4320,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1200,Z5293,Z1200,Z1200⟩,⟨(R (R Z2159 u44 44) u46 46),(R Z6446 u64 64),(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨Z3325,(R (R (R Z7427 u16 16) u44 44) u80 80),Z3325,Z3325⟩⟩,⟨⟨Z506,Z4572,Z506,Z506⟩,⟨(R Z1409 u92 92),Z5712,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u109 Z2359 109),(R Z6598 u64 64),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3589,(R Z7518 u92 92),Z3589,Z3589⟩⟩,⟨⟨(R Z696 u46 46),(R Z4852 u8 8),(R Z696 u46 46),(R Z696 u46 46)⟩,⟨(R u63 (R u29 Z1569 29) 63),Z6132,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u49 Z2531 49),Z6850,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3868,Z7757,Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z3979 u8 8),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4926,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1658 u80 80) u92 92),Z6184,(R (R Z1658 u80 80) u92 92),(R (R Z1658 u80 80) u92 92)⟩,⟨(R u49 Z2589 49),Z6949,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u84 Z183 84),Z4130,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1107,Z5127,Z1107,Z1107⟩,⟨(R u102 Z1968 102),(R (R Z6334 u16 16) u80 80),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z2999,Z7316,Z2999,Z2999⟩⟩,⟨⟨Z389,Z4378,Z389,Z389⟩,⟨(R u29 Z1261 29),Z5459,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2219,(R Z6494 u92 92),Z2219,Z2219⟩,⟨Z3417,(R (R (R Z7452 u16 16) u64 64) u80 80),Z3417,Z3417⟩⟩,⟨⟨Z545,(R Z4753 u8 8),Z545,Z545⟩,⟨(R u93 Z1484 93),Z5992,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64),Z6660,(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64)⟩,⟨Z3647,(R Z7586 u92 92),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4003 u8 8),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z923 84),Z4969,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1762,Z6228,Z1762,Z1762⟩,⟨(R u124 (R u84 Z2663 84) 124),Z7086,(R u124 (R u84 Z2663 84) 124),(R u124 (R u84 Z2663 84) 124)⟩⟩,⟨⟨(R Z268 u8 8),Z4166,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1146,Z5211,Z1146,Z1146⟩,⟨(R u103 (R Z2025 u101 101) 103),(R Z6374 u44 44),(R u103 (R Z2025 u101 101) 103),(R u103 (R Z2025 u101 101) 103)⟩,⟨(R u124 Z3089 124),(R Z7387 u64 64),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z459,Z4432,Z459,Z459⟩,⟨Z1330,Z5535,Z1330,Z1330⟩,⟨Z2272,(R (R Z6532 u64 64) u92 92),Z2272,Z2272⟩,⟨Z3467,(R (R Z7474 u16 16) u80 80),Z3467,Z3467⟩⟩,⟨⟨Z564,(R Z4778 u8 8),Z564,Z564⟩,⟨Z1500,(R (R Z6042 u16 16) u80 80),Z1500,Z1500⟩,⟨(R u49 Z2490 49),(R Z6772 u44 44),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3756,(R Z7677 u64 64),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4032 u8 8),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z979,Z5015,Z979,Z979⟩,⟨Z1828,(R Z6268 u44 44),Z1828,Z1828⟩,⟨(R u63 (R u56 Z2792 56) 63),(R (R (R Z7195 u16 16) u44 44) u80 80),(R u63 (R u56 Z2792 56) 63),(R u63 (R u56 Z2792 56) 63)⟩⟩,⟨⟨(R u102 Z291 102),Z4226,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1180,Z5242,Z1180,Z1180⟩,⟨(R u45 Z2084 45),Z6418,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R Z7411 u16 16) u80 80),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z492,Z4516,Z492,Z492⟩,⟨Z1370,Z5612,Z1370,Z1370⟩,⟨(R u109 Z2313 109),Z6570,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3531,Z7496,Z3531,Z3531⟩⟩,⟨⟨(R (R Z617 u80 80) u92 92),(R Z4821 u8 8),(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨(R u93 Z1534 93),Z6106,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2518 113),(R Z6829 u92 92),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3829,(R Z7723 u92 92),Z3829,Z3829⟩⟩⟩,⟨⟨⟨Z141,Z4075,Z141,Z141⟩,⟨(R (R u84 Z1041 84) u92 92),Z5091,(R (R u84 Z1041 84) u92 92),(R (R u84 Z1041 84) u92 92)⟩,⟨Z1858,(R (R (R Z6308 u16 16) u80 80) u92 92),Z1858,Z1858⟩,⟨(R (R u56 Z2861 56) u64 64),(R (R (R Z7296 u16 16) u80 80) u92 92),(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨Z334,Z4326,Z334,Z334⟩,⟨(R u56 Z1210 56),Z5420,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z2177,Z6456,Z2177,Z2177⟩,⟨Z3333,(R (R Z7432 u16 16) u80 80),Z3333,Z3333⟩⟩,⟨⟨Z510,Z4655,Z510,Z510⟩,⟨Z1414,Z5769,Z1414,Z1414⟩,⟨Z2382,Z6606,Z2382,Z2382⟩,⟨Z3614,(R Z7524 u44 44),Z3614,Z3614⟩⟩,⟨⟨(R Z721 u80 80),(R Z4862 u8 8),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1590 93),(R Z6142 u44 44),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2552 113),Z6861,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3876,(R Z7776 u44 44),Z3876,Z3876⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3881,Z7804,(R u1 Z18 1)⟩,⟨(R Z748 u16 16),Z4907,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1628 u64 64),Z6156,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2557 113),(R Z6877 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R (R Z167 u8 8) u20 20),Z4084,(R (R Z167 u8 8) u20 20),(R (R Z167 u8 8) u20 20)⟩,⟨Z1065,Z5102,Z1065,Z1065⟩,⟨Z1865,(R (R Z6314 u16 16) u80 80),Z1865,Z1865⟩,⟨Z2942,(R (R Z7301 u16 16) u80 80),Z2942,Z2942⟩⟩,⟨⟨(R u103 Z342 103),Z4342,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u84 Z1232 84),Z5432,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨Z2184,(R Z6466 u44 44),Z2184,Z2184⟩,⟨Z3352,(R (R (R Z7438 u16 16) u80 80) u92 92),Z3352,Z3352⟩⟩,⟨⟨Z522,(R Z4734 u8 8),Z522,Z522⟩,⟨(R (R Z1437 u20 20) u60 60),Z5960,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R u45 Z2395 45),Z6620,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3619,Z7536,Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z35,(R Z3989 u8 8),Z35,Z35⟩,⟨(R u113 (R u65 Z875 65) 113),Z4952,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6196,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2604 113),(R (R Z7068 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z189,Z4139,Z189,Z189⟩,⟨Z1117,Z5141,Z1117,Z1117⟩,⟨(R u102 (R Z1973 u101 101) 102),(R (R Z6344 u16 16) u80 80),(R u102 (R Z1973 u101 101) 102),(R u102 (R Z1973 u101 101) 102)⟩,⟨(R u124 Z3029 124),(R Z7325 u44 44),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R Z401 u80 80),Z4383,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R u93 Z1293 93),Z5494,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2234,(R Z6504 u92 92),Z2234,Z2234⟩,⟨Z3434,(R (R Z7459 u16 16) u80 80),Z3434,Z3434⟩⟩,⟨⟨Z551,(R Z4758 u8 8),Z551,Z551⟩,⟨(R u93 Z1489 93),(R Z6004 u44 44),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2469,Z6680,Z2469,Z2469⟩,⟨Z3708,(R Z7645 u44 44),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4012 u8 8),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z929,Z4981,Z929,Z929⟩,⟨(R u103 Z1798 103),Z6238,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2714 113),(R Z7107 u92 92),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u102 Z277 102),Z4194,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1153,Z5222,Z1153,Z1153⟩,⟨(R u56 Z2047 56),Z6392,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u124 (R Z3102 u92 92) 124),(R (R (R Z7400 u16 16) u80 80) u92 92),(R u124 (R Z3102 u92 92) 124),(R u124 (R Z3102 u92 92) 124)⟩⟩,⟨⟨Z471,Z4451,Z471,Z471⟩,⟨(R Z1354 u92 92),Z5567,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u124 Z2280 124),(R Z6542 u44 44),(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨Z3495,(R (R (R Z7482 u16 16) u64 64) u80 80),Z3495,Z3495⟩⟩,⟨⟨Z579,(R Z4802 u8 8),Z579,Z579⟩,⟨(R u29 Z1505 29),(R Z6060 u92 92),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2505 49),(R (R (R Z6786 u16 16) u44 44) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3763,(R Z7686 u64 64),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4056,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u84 Z1019 84),Z5059,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1845,Z6280,Z1845,Z1845⟩,⟨(R (R Z2835 u120 120) u127 127),Z7202,(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨Z314,Z4234,Z314,Z314⟩,⟨Z1191,Z5258,Z1191,Z1191⟩,⟨(R u109 Z2122 109),Z6428,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R (R (R Z3314 u120 120) u126 126) u127 127),(R (R Z7418 u16 16) u80 80),(R (R (R Z3314 u120 120) u126 126) u127 127),(R (R (R Z3314 u120 120) u126 126) u127 127)⟩⟩,⟨⟨Z499,Z4531,Z499,Z499⟩,⟨Z1382,Z5658,Z1382,Z1382⟩,⟨(R u109 Z2320 109),Z6580,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3572,Z7506,Z3572,Z3572⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4832 u8 8),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1556 29),Z6118,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2524 49),Z6840,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3849,(R Z7740 u64 64),Z3849,Z3849⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3886,Z7833,(R u65 Z22 65)⟩,⟨(R Z771 u80 80),Z4911,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R (R Z1632 u16 16) u64 64),Z6172,(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u49 Z2576 49),(R (R Z6936 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u84 Z175 84),Z4099,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R u93 Z1082 93),Z5108,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1869,(R (R (R Z6321 u16 16) u44 44) u80 80),Z1869,Z1869⟩,⟨(R u62 Z2965 62),Z7307,(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨(R u103 Z346 103),Z4350,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u84 Z1239 84),Z5444,(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨Z2188,Z6474,Z2188,Z2188⟩,⟨Z3359,(R (R (R Z7442 u16 16) u80 80) u92 92),Z3359,Z3359⟩⟩,⟨⟨Z531,(R Z4739 u8 8),Z531,Z531⟩,⟨(R u29 Z1470 29),(R (R Z5972 u16 16) u80 80),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2412 109),(R Z6636 u44 44),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3635,Z7558,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3993 u8 8),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z901,Z4956,Z901,Z901⟩,⟨Z1712,(R Z6206 u44 44),Z1712,Z1712⟩,⟨(R u113 Z2614 113),(R (R Z7073 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u1 Z207 1),Z4145,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1134,Z5151,Z1134,Z1134⟩,⟨(R u103 Z2009 103),Z6352,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R Z3051 u127 127),(R Z7342 u64 64),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨(R Z405 u80 80),Z4402,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1310,Z5515,Z1310,Z1310⟩,⟨Z2238,(R Z6516 u92 92),Z2238,Z2238⟩,⟨Z3456,(R (R Z7463 u16 16) u80 80),Z3456,Z3456⟩⟩,⟨⟨Z557,(R Z4769 u8 8),Z557,Z557⟩,⟨(R u93 Z1493 93),Z6016,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2478,(R Z6700 u64 64),Z2478,Z2478⟩,⟨Z3719,Z7661,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4025 u8 8),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z958 u20 20),Z4992,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1815,(R Z6250 u92 92),Z1815,Z1815⟩,⟨(R u62 (R u56 Z2749 56) 62),(R Z7177 u92 92),(R u62 (R u56 Z2749 56) 62),(R u62 (R u56 Z2749 56) 62)⟩⟩,⟨⟨Z284,Z4206,Z284,Z284⟩,⟨Z1160,Z5228,Z1160,Z1160⟩,⟨(R u103 (R u102 Z2060 102) 103),Z6404,(R u103 (R u102 Z2060 102) 103),(R u103 (R u102 Z2060 102) 103)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R (R Z7404 u16 16) u44 44) u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z477,Z4476,Z477,Z477⟩,⟨Z1358,Z5592,Z1358,Z1358⟩,⟨(R u124 Z2285 124),Z6552,(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨Z3501,(R (R (R Z7487 u16 16) u64 64) u80 80),Z3501,Z3501⟩⟩,⟨⟨Z600,(R Z4808 u8 8),Z600,Z600⟩,⟨(R u62 (R u29 Z1509 29) 62),(R Z6074 u44 44),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u113 Z2510 113),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3773,(R (R Z7698 u44 44) u92 92),Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4066,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u84 Z1028 84),Z5063,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1849,(R (R Z6294 u16 16) u80 80),Z1849,Z1849⟩,⟨(R u56 Z2846 56),Z7224,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z4316,(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨Z1197,Z5271,Z1197,Z1197⟩,⟨Z2156,Z6438,Z2156,Z2156⟩,⟨Z3320,(R (R (R Z7423 u16 16) u80 80) u92 92),Z3320,Z3320⟩⟩,⟨⟨Z503,Z4564,Z503,Z503⟩,⟨Z1406,Z5693,Z1406,Z1406⟩,⟨(R u109 (R Z2328 u101 101) 109),Z6590,(R u109 (R Z2328 u101 101) 109),(R u109 (R Z2328 u101 101) 109)⟩,⟨Z3581,(R (R Z7515 u44 44) u92 92),Z3581,Z3581⟩⟩,⟨⟨(R (R Z693 u16 16) u46 46),(R Z4843 u8 8),(R (R Z693 u16 16) u46 46),(R (R Z693 u16 16) u46 46)⟩,⟨(R u63 (R u29 Z1566 29) 63),(R Z6126 u92 92),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u49 Z2528 49),(R Z6847 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3857,(R Z7747 u64 64),Z3857,Z3857⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3975 u8 8),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z776,Z4923,Z776,Z776⟩,⟨(R Z1654 u92 92),Z6178,(R Z1654 u92 92),(R Z1654 u92 92)⟩,⟨(R u49 Z2586 49),(R (R Z6944 u16 16) u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u84 Z179 84),Z4122,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1099,Z5117,Z1099,Z1099⟩,⟨(R u102 Z1963 102),(R (R Z6328 u16 16) u80 80),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u124 Z2987 124),(R Z7313 u44 44),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z383,Z4370,Z383,Z383⟩,⟨Z1254,Z5454,Z1254,Z1254⟩,⟨(R Z2210 u44 44),Z6484,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3382,(R (R (R Z7446 u16 16) u44 44) u80 80),Z3382,Z3382⟩⟩,⟨⟨Z542,(R Z4745 u8 8),Z542,Z542⟩,⟨(R u29 Z1475 29),Z5984,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2435,(R (R Z6652 u44 44) u64 64),Z2435,Z2435⟩,⟨Z3642,Z7576,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3998 u8 8),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z920 84),Z4966,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u102 Z1749 102),Z6218,(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨Z2626,Z7083,Z2626,Z2626⟩⟩,⟨⟨Z247,Z4152,Z247,Z247⟩,⟨Z1143,Z5208,Z1143,Z1143⟩,⟨(R u103 Z2021 103),Z6362,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u124 Z3083 124),(R Z7370 u44 44),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R u65 Z441 65),Z4425,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1322,Z5526,Z1322,Z1322⟩,⟨Z2269,(R Z6526 u92 92),Z2269,Z2269⟩,⟨Z3463,(R (R (R Z7471 u16 16) u44 44) u80 80),Z3463,Z3463⟩⟩,⟨⟨Z561,(R Z4773 u8 8),Z561,Z561⟩,⟨(R u93 Z1497 93),Z6030,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R Z2485 u80 80),Z6769,(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3737,(R (R Z7672 u44 44) u64 64),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4029 u8 8),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u84 Z968 84),Z5005,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1822,Z6260,Z1822,Z1822⟩,⟨Z2787,(R (R Z7192 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨(R u102 Z288 102),Z4211,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1170,Z5237,Z1170,Z1170⟩,⟨(R u102 Z2069 102),Z6412,(R u102 Z2069 102),(R u102 Z2069 102)⟩,⟨(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),(R (R Z7408 u16 16) u80 80),(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨Z488,Z4493,Z488,Z488⟩,⟨Z1365,Z5602,Z1365,Z1365⟩,⟨(R u45 Z2302 45),Z6560,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3524,Z7492,Z3524,Z3524⟩⟩,⟨⟨(R (R Z614 u80 80) u92 92),(R Z4816 u8 8),(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨(R u93 Z1529 93),Z6086,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2514 113),Z6823,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3823,(R Z7708 u92 92),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4071,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R u84 Z1037 84) u92 92),Z5088,(R (R u84 Z1037 84) u92 92),(R (R u84 Z1037 84) u92 92)⟩,⟨Z1853,(R (R Z6302 u16 16) u80 80),Z1853,Z1853⟩,⟨(R u56 Z2853 56),(R Z7246 u92 92),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨Z331,Z4321,Z331,Z331⟩,⟨Z1201,Z5298,Z1201,Z1201⟩,⟨Z2164,(R Z6448 u64 64),Z2164,Z2164⟩,⟨Z3326,(R (R Z7429 u16 16) u80 80),Z3326,Z3326⟩⟩,⟨⟨Z507,Z4650,Z507,Z507⟩,⟨(R Z1410 u92 92),Z5732,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u109 (R u102 Z2360 102) 109),(R Z6600 u64 64),(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩,⟨Z3591,(R Z7520 u92 92),Z3591,Z3591⟩⟩,⟨⟨(R Z718 u80 80),(R Z4853 u8 8),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1580 93),Z6134,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2532 49),(R Z6855 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3873,(R Z7769 u44 44),Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z3980 u8 8),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4927,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1659,Z6188,Z1659,Z1659⟩,⟨(R u49 Z2590 49),Z6950,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u84 Z184 84),Z4132,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1108,Z5128,Z1108,Z1108⟩,⟨(R u102 Z1969 102),(R (R Z6336 u16 16) u80 80),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u63 Z3011 63),Z7317,(R u63 Z3011 63),(R u63 Z3011 63)⟩⟩,⟨⟨Z391,Z4379,Z391,Z391⟩,⟨(R u93 Z1281 93),Z5467,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2223,(R Z6496 u92 92),Z2223,Z2223⟩,⟨Z3422,(R (R Z7453 u16 16) u80 80),Z3422,Z3422⟩⟩,⟨⟨Z546,(R Z4754 u8 8),Z546,Z546⟩,⟨(R u93 Z1485 93),Z5994,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),Z6668,(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩,⟨Z3649,(R Z7629 u64 64),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4006 u8 8),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z924 84),Z4972,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1765,(R Z6230 u64 64),Z1765,Z1765⟩,⟨(R u124 (R u84 Z2669 84) 124),(R Z7088 u44 44),(R u124 (R u84 Z2669 84) 124),(R u124 (R u84 Z2669 84) 124)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z4167,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1147,Z5212,Z1147,Z1147⟩,⟨(R u103 (R Z2026 u101 101) 103),(R Z6376 u44 44),(R u103 (R Z2026 u101 101) 103),(R u103 (R Z2026 u101 101) 103)⟩,⟨(R u124 Z3090 124),(R Z7391 u64 64),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨Z460,Z4442,Z460,Z460⟩,⟨Z1341,Z5536,Z1341,Z1341⟩,⟨(R u124 Z2274 124),Z6534,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z3488,(R (R Z7477 u16 16) u80 80),Z3488,Z3488⟩⟩,⟨⟨Z565,(R Z4779 u8 8),Z565,Z565⟩,⟨(R u29 Z1501 29),Z6046,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2493 49),Z6773,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3758,Z7678,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4050,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z980,Z5016,Z980,Z980⟩,⟨Z1830,Z6270,Z1830,Z1830⟩,⟨(R u56 Z2794 56),(R (R Z7196 u16 16) u80 80),(R u56 Z2794 56),(R u56 Z2794 56)⟩⟩,⟨⟨(R u102 Z292 102),Z4227,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1181,Z5247,Z1181,Z1181⟩,⟨(R u109 Z2110 109),Z6420,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R (R Z7412 u16 16) u80 80) u92 92),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z495,Z4525,Z495,Z495⟩,⟨Z1375,Z5633,Z1375,Z1375⟩,⟨(R u109 Z2314 109),Z6572,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3536,Z7498,Z3536,Z3536⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4826 u8 8),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R Z1552 u126 126),Z6108,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u113 Z2519 113),(R Z6831 u92 92),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3830,(R (R Z7729 u64 64) u92 92),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),Z4078,(R (R Z162 u8 8) u20 20),(R (R Z162 u8 8) u20 20)⟩,⟨Z1042,Z5092,Z1042,Z1042⟩,⟨Z1859,(R (R Z6309 u16 16) u80 80),Z1859,Z1859⟩,⟨(R (R u56 Z2864 56) u64 64),(R (R Z7297 u16 16) u80 80),(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩⟩,⟨⟨(R u103 Z335 103),Z4328,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨(R u56 Z1216 56),Z5421,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z2178,Z6458,Z2178,Z2178⟩,⟨Z3335,(R (R (R Z7433 u16 16) u64 64) u80 80),Z3335,Z3335⟩⟩,⟨⟨Z511,Z4656,Z511,Z511⟩,⟨Z1416,Z5774,Z1416,Z1416⟩,⟨(R u45 Z2383 45),Z6608,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3615,Z7525,Z3615,Z3615⟩⟩,⟨⟨Z722,(R Z4863 u8 8),Z722,Z722⟩,⟨(R u93 Z1591 93),(R Z6144 u44 44),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2553 113),(R Z6862 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3877,(R Z7790 u64 64),Z3877,Z3877⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31517 ok31517)
