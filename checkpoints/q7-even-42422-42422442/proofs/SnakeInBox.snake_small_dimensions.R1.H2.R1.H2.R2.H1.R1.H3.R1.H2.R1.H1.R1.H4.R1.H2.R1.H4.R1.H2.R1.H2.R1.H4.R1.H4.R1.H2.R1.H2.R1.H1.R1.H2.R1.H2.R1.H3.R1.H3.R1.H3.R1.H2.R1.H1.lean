import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1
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
private def s31316 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 3490065) (lf 1153055660595642472) (lf 548869)) (node (lf 88858040197222780681601030) (lf 864786790463569966) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 532541) (lf 6641611587432091074604) (lf 532541) (lf 532541)) (node (lf 1810587) (lf 114358739402766) (lf 1810587) (lf 1810587))) (node (node (lf 2751537157) (lf 3506497) (lf 2751537157) (lf 2751537157)) (node (lf 8633859947400709554314) (lf 774702701744472088) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1630279) (lf 7527172400960118521908) (lf 1630279) (lf 1630279)) (node (lf 1990891) (lf 127553416003606) (lf 1990891) (lf 1990891))) (node (node (lf 10134659219) (lf 3482023) (lf 10134659219) (lf 10134659219)) (node (lf 12148170899) (lf 6346436651858344083484) (lf 12148170899) (lf 12148170899)) (node (lf 59928551710789) (lf 16375513115) (lf 59928551710789) (lf 59928551710789)) (node (lf 7315693645) (lf 129755660517446) (lf 7315693645) (lf 7315693645))) (node (node (lf 119309428007063) (lf 1008892084880957468) (lf 119309428007063) (lf 119309428007063)) (node (lf 9076653869361651925158) (lf 1008900880973791262) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 65426915254295) (lf 7674737322161552801800) (lf 65426915254295) (lf 65426915254295)) (node (lf 16443654324) (lf 972886382975057990) (lf 16443654324) (lf 16443654324)))) (node (node (node (lf 1335443) (lf 3473693) (lf 1335443) (lf 1335443)) (node (lf 8486322024707295297670) (lf 878307492667850806) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 4362592303) (lf 8264961094718503436332) (lf 4362592303) (lf 4362592303)) (node (lf 6241755165) (lf 1153012773601722382) (lf 6241755165) (lf 6241755165))) (node (node (lf 1138699) (lf 3375437) (lf 1138699) (lf 1138699)) (node (lf 97318390243469) (lf 8264898033328603856920) (lf 97318390243469) (lf 97318390243469)) (node (lf 44535120453641) (lf 8265042165009354391606) (lf 44535120453641) (lf 44535120453641)) (node (lf 6778560549) (lf 127554355527716) (lf 6778560549) (lf 6778560549))) (node (node (lf 99516071190675) (lf 734172511369134104) (lf 99516071190675) (lf 99516071190675)) (node (lf 93091568025198314593337364) (lf 6715398554930970476572) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 130305886822541) (lf 6124958618387998687240) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040911023) (lf 17181638744) (lf 16040911023) (lf 16040911023))) (node (node (lf 1269899) (lf 107215269134366) (lf 1269899) (lf 1269899)) (node (lf 35737953542185) (lf 864791188308672542) (lf 35737953542185) (lf 35737953542185)) (node (lf 135804250415255) (lf 6789068428839538032652) (lf 135804250415255) (lf 135804250415255)) (node (lf 7986815065) (lf 7305793459875714990136) (lf 7986815065) (lf 7986815065)))) (node (node (node (lf 11074084997) (lf 3309863) (lf 11074084997) (lf 11074084997)) (node (lf 101716168335525) (lf 1008911876090257472) (lf 101716168335525) (lf 101716168335525)) (node (lf 175926223028280) (lf 7379508373079091216430) (lf 175926223028280) (lf 175926223028280)) (node (lf 1843297) (lf 1153035863346249742) (lf 1843297) (lf 1843297))) (node (node (lf 95118293049483) (lf 3359063) (lf 95118293049483) (lf 95118293049483)) (node (lf 11142328842320922066958) (lf 7379508360984463310872) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 119310502125765) (lf 918844280784126024) (lf 119310502125765) (lf 119310502125765)) (node (lf 6912794663) (lf 12349472824) (lf 6912794663) (lf 6912794663))) (node (node (lf 47832447049751) (lf 918841536568459288) (lf 47832447049751) (lf 47832447049751)) (node (lf 134702322458773) (lf 819740899725983772) (lf 134702322458773) (lf 134702322458773)) (node (lf 12322920488879004368910) (lf 114358336749576) (lf 12322920488879004368910) (lf 12322920488879004368910)) (node (lf 15906709681) (lf 972874287541846052) (lf 15906709681) (lf 15906709681))) (node (node (lf 10551960982613777399830) (lf 783718705078321192) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 106115288703145) (lf 1008918473160097822) (lf 106115288703145) (lf 106115288703145)) (node (lf 5973401673) (lf 17181016076) (lf 5973401673) (lf 5973401673)) (node (lf 17249001711) (lf 9003056044246666379320) (lf 17249001711) (lf 17249001711)))) (node (node (node (lf 4765048839) (lf 3522863) (lf 4765048839) (lf 4765048839)) (node (lf 128104984289417) (lf 117658683621460) (lf 128104984289417) (lf 128104984289417)) (node (lf 1630403) (lf 7527172397661583638574) (lf 1630403) (lf 1630403)) (node (lf 1013431976714764496) (lf 17181081620) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 9597698182) (lf 3473761) (lf 9597698182) (lf 9597698182)) (node (lf 97318524526761) (lf 7896125281440327368728) (lf 97318524526761) (lf 97318524526761)) (node (lf 119311039013001) (lf 1098956382188822542) (lf 119311039013001) (lf 119311039013001)) (node (lf 15638241449) (lf 129754720993336) (lf 15638241449) (lf 15638241449))) (node (node (lf 31337759301653) (lf 819740898585133084) (lf 31337759301653) (lf 31337759301653)) (node (lf 93696104730989123407855638) (lf 8265105201110486532124) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1728595) (lf 936845488643768328) (lf 1728595) (lf 1728595)) (node (lf 7852679219) (lf 1153049059096592422) (lf 7852679219) (lf 7852679219))) (node (node (lf 99517413531813) (lf 819749701120606252) (lf 99517413531813) (lf 99517413531813)) (node (lf 417835) (lf 7379508369780556333096) (lf 417835) (lf 417835)) (node (lf 123159866687688) (lf 9002902897670079692812) (lf 123159866687688) (lf 123159866687688)) (node (lf 3318163) (lf 1153049061109858372) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1106053) (lf 3293461) (lf 1106053) (lf 1106053)) (node (lf 100617059377319) (lf 1008901980485607470) (lf 100617059377319) (lf 100617059377319)) (node (lf 4094009373) (lf 7527055302971760164908) (lf 4094009373) (lf 4094009373)) (node (lf 1728715) (lf 130851414065166) (lf 1728715) (lf 1728715))) (node (node (lf 79791760605869319544422404) (lf 3195205) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 59926403915789) (lf 864774695634059288) (lf 59926403915789) (lf 59926403915789)) (node (lf 1035945575462789314) (lf 918833285667848244) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1990819) (lf 17181098006) (lf 1990819) (lf 1990819))) (node (node (lf 14161207443) (lf 3449251) (lf 14161207443) (lf 14161207443)) (node (lf 8929043885775664726162) (lf 7895963154052764991516) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 59928551661581) (lf 2097179) (lf 59928551661581) (lf 59928551661581)) (node (lf 15906726093) (lf 118761215164496) (lf 15906726093) (lf 15906726093))) (node (node (lf 119309428007049) (lf 94568939094046) (lf 119309428007049) (lf 119309428007049)) (node (lf 9076653868811560468630) (lf 900815587817930782) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 103366625961301253300994070) (lf 7969930263337716285448) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 2023543) (lf 1062963873080770640) (lf 2023543) (lf 2023543)))) (node (node (node (lf 872488965) (lf 3408159) (lf 872488965) (lf 872488965)) (node (lf 57727112241189) (lf 900825489529700416) (lf 57727112241189) (lf 57727112241189)) (node (lf 4228243487) (lf 7896071249239915102252) (lf 4228243487) (lf 4228243487)) (node (lf 14832738461) (lf 972874286065451022) (lf 14832738461) (lf 14832738461))) (node (node (lf 11476770955) (lf 3490125) (lf 11476770955) (lf 11476770955)) (node (lf 130303739076749) (lf 7527046284777389129752) (lf 130303739076749) (lf 130303739076749)) (node (lf 48933703852101) (lf 1008906378532257846) (lf 48933703852101) (lf 48933703852101)) (node (lf 16443613413) (lf 135250937036836) (lf 16443613413) (lf 16443613413))) (node (node (lf 99516071190661) (lf 83567380250648) (lf 99516071190661) (lf 99516071190661)) (node (lf 99517816152213) (lf 783712102706954268) (lf 99517816152213) (lf 99517816152213)) (node (lf 8707854109071898132620) (lf 1152999579059339272) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16040960233) (lf 17181769832) (lf 16040960233) (lf 16040960233))) (node (node (lf 10478164998020038606868) (lf 112161125400606) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 3825639465) (lf 963870381587218462) (lf 3825639465) (lf 3825639465)) (node (lf 8191327264458147414166) (lf 91268860657676) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 7852597305) (lf 9002893914660080746552) (lf 7852597305) (lf 7852597305)))) (node (node (node (lf 13221601413) (lf 3457321) (lf 13221601413) (lf 13221601413)) (node (lf 97318121824393) (lf 109962102210632) (lf 97318121824393) (lf 97318121824393)) (node (lf 141300197695665) (lf 8264952088618760306734) (lf 141300197695665) (lf 141300197695665)) (node (lf 1585320401457348696) (lf 7674521155976508391444) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 112711552966797) (lf 3490135) (lf 112711552966797) (lf 112711552966797)) (node (lf 97318524510351) (lf 7527091320773662916632) (lf 97318524510351) (lf 97318524510351)) (node (lf 128107132035271) (lf 963882476215369804) (lf 128107132035271) (lf 128107132035271)) (node (lf 16577847527) (lf 14496956504) (lf 16577847527) (lf 16577847527))) (node (node (lf 100615582834823) (lf 1008913529116033048) (lf 100615582834823) (lf 100615582834823)) (node (lf 9002839869819446395028) (lf 864776895999770652) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 663629) (lf 130851011411976) (lf 663629) (lf 663629)) (node (lf 17248886993) (lf 8560172045895129923620) (lf 17248886993) (lf 17248886993))) (node (node (lf 319523) (lf 864783498371137576) (lf 319523) (lf 319523)) (node (lf 864792845495992488) (lf 6715389554328785485864) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 5973385289) (lf 972874285931233292) (lf 5973385289) (lf 5973385289)) (node (lf 140753999085790) (lf 9076897063737167347768) (lf 140753999085790) (lf 140753999085790)))) (node (node (node (lf 13355786375) (lf 3408183) (lf 13355786375) (lf 13355786375)) (node (lf 8560081976655523119240) (lf 123158389325908) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 46734412161093) (lf 918829987132964910) (lf 46734412161093) (lf 46734412161093)) (node (lf 1153045214430691536) (lf 7674674278363839266836) (lf 1153045214430691536) (lf 1153045214430691536))) (node (node (lf 95667109314694) (lf 3195235) (lf 95667109314694) (lf 95667109314694)) (node (lf 11879702697) (lf 8265105198911463276568) (lf 11879702697) (lf 11879702697)) (node (lf 7969930299079227113608) (lf 1441819) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7449976939) (lf 17181376568) (lf 7449976939) (lf 7449976939))) (node (node (lf 31337759285257) (lf 878307490923020316) (lf 31337759285257) (lf 31337759285257)) (node (lf 135802102669491) (lf 864783491727163422) (lf 135802102669491) (lf 135802102669491)) (node (lf 46734814781461) (lf 1071953477465128968) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577880275) (lf 972878686393663544) (lf 16577880275) (lf 16577880275))) (node (node (lf 99517413499013) (lf 900814494413422636) (lf 99517413499013) (lf 99517413499013)) (node (lf 1548459) (lf 7379562412976084877352) (lf 1548459) (lf 1548459)) (node (lf 1008925627905540248) (lf 9003056020057410568204) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3514795) (lf 8560262136579375169606) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1597573) (lf 3375385) (lf 1597573) (lf 1597573)) (node (lf 127005875314855) (lf 918833290969448500) (lf 127005875314855) (lf 127005875314855)) (node (lf 12953559213) (lf 7084360466799689891884) (lf 12953559213) (lf 12953559213)) (node (lf 6510321749) (lf 6125057700878335901710) (lf 6510321749) (lf 6510321749))) (node (node (lf 110511187370117) (lf 3162439) (lf 110511187370117) (lf 110511187370117)) (node (lf 11068532865973856059404) (lf 963853888912605208) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1035945575395639430) (lf 1008905279020630068) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7852597349) (lf 1153040261929697302) (lf 7852597349) (lf 7852597349))) (node (node (lf 46731190542357) (lf 3375485) (lf 46731190542357) (lf 46731190542357)) (node (lf 29140480991253) (lf 6715389547731715719196) (lf 29140480991253) (lf 29140480991253)) (node (lf 100344827939109294114897932) (lf 127555161251944) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 15906480301) (lf 134154378182736) (lf 15906480301) (lf 15906480301))) (node (node (lf 7969822186296669536392) (lf 107214061027358) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 31339772813337) (lf 1008901980485435422) (lf 31339772813337) (lf 31339772813337)) (node (lf 103367511432038389123694614) (lf 1153040260990173192) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16577880247) (lf 1044953872617767000) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 1409392645) (lf 3522847) (lf 1409392645) (lf 1409392645)) (node (lf 31338833158153) (lf 918839882200670272) (lf 31338833158153) (lf 31338833158153)) (node (lf 12819292335) (lf 918828887621337132) (lf 12819292335) (lf 12819292335)) (node (lf 794719) (lf 140749300678670) (lf 794719) (lf 794719))) (node (node (lf 7453250302387237781643) (lf 3457359) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8707709976289488486540) (lf 7084333434206809341976) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 48933166948361) (lf 7896107289032050409536) (lf 48933166948361) (lf 48933166948361)) (node (lf 16443547813) (lf 108862791794726) (lf 16443547813) (lf 16443547813))) (node (node (lf 810733705035423890) (lf 878297595049787416) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 103916265447573) (lf 7084360458003596869660) (lf 103916265447573) (lf 103916265447573)) (node (lf 7449747527) (lf 7674521149379438624776) (lf 7449747527) (lf 7449747527)) (node (lf 17248936169) (lf 134156391448686) (lf 17248936169) (lf 17248936169))) (node (node (lf 121506572181645) (lf 5637693470) (lf 121506572181645) (lf 121506572181645)) (node (lf 4362543129) (lf 105558753935390) (lf 4362543129) (lf 4362543129)) (node (lf 9076798001593970114710) (lf 108861046964236) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1693418338862694456) (lf 9002902921859335503928) (lf 1693418338862694456) (lf 1693418338862694456)))) (node (node (node (lf 1105927) (lf 3391789) (lf 1105927) (lf 1105927)) (node (lf 128104447402121) (lf 963880284506996808) (lf 128104447402121) (lf 128104447402121)) (node (lf 1153027620231151792) (lf 819750795330633774) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 123710025179345) (lf 101165002326036) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 918828892453707914) (lf 3391835) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 131403519221903) (lf 7527136356769936703512) (lf 131403519221903) (lf 131403519221903)) (node (lf 128106595147913) (lf 10402988040) (lf 128106595147913) (lf 128106595147913)) (node (lf 16577781927) (lf 16376004724) (lf 16577781927) (lf 16577781927))) (node (node (lf 118209782145159) (lf 756694358065217564) (lf 118209782145159) (lf 118209782145159)) (node (lf 31339772796967) (lf 900805693018800156) (lf 31339772796967) (lf 31339772796967)) (node (lf 5436448841) (lf 6789140484234552836104) (lf 5436448841) (lf 5436448841)) (node (lf 1153052362330144976) (lf 9003056033251550101540) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 1400995) (lf 918826693899681832) (lf 1400995) (lf 1400995)) (node (lf 864792845361676440) (lf 8264916056523206393896) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 53332287234073) (lf 1098975075497836556) (lf 53332287234073) (lf 53332287234073)) (node (lf 135255903944894) (lf 7969885260326791331908) (lf 135255903944894) (lf 135255903944894)))) (node (node (node (lf 11208417415) (lf 3440955) (lf 11208417415) (lf 11208417415)) (node (lf 1400875) (lf 6346382606463792283672) (lf 1400875) (lf 1400875)) (node (lf 97926681115943859833552900) (lf 8265105211006091182126) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1925349) (lf 1153022669609173012) (lf 1925349) (lf 1925349))) (node (node (lf 5435924489) (lf 3211625) (lf 5435924489) (lf 5435924489)) (node (lf 12953460909) (lf 810733698323562524) (lf 12953460909) (lf 12953460909)) (node (lf 8560262142083443753096) (lf 13154607172) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15906726059) (lf 127556503011396) (lf 15906726059) (lf 15906726059))) (node (node (lf 10330573028832560988180) (lf 918823944650850332) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 101717107859607) (lf 1008898681950502942) (lf 101717107859607) (lf 101717107859607)) (node (lf 64327135043605) (lf 8560117987306438590472) (lf 64327135043605) (lf 64327135043605)) (node (lf 958579) (lf 1107986675215024184) (lf 958579) (lf 958579))) (node (node (lf 8412526040113757855906) (lf 94563637682220) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1564827) (lf 900812290088566824) (lf 1564827) (lf 1564827)) (node (lf 761883) (lf 6789077437138304417806) (lf 761883) (lf 761883)) (node (lf 3211529) (lf 1153051260938453072) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1597575) (lf 3522841) (lf 1597575) (lf 1597575)) (node (lf 6715398561535624495238) (lf 1008905283517022260) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12684992669) (lf 8264952087519248678956) (lf 12684992669) (lf 12684992669)) (node (lf 6241820749) (lf 9002749776382260445198) (lf 6241820749) (lf 6241820749))) (node (node (lf 900812293645844612) (lf 3342663) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 130304007577771) (lf 7084306412609045069848) (lf 130304007577771) (lf 130304007577771)) (node (lf 57729259987013) (lf 864791189650931766) (lf 57729259987013) (lf 57729259987013)) (node (lf 7315693637) (lf 107763145932836) (lf 7315693637) (lf 7315693637))) (node (node (lf 83418980732527781374738436) (lf 3473789) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 64325255864341) (lf 774704903452196892) (lf 64325255864341) (lf 64325255864341)) (node (lf 130305886871693) (lf 6789032397843495747592) (lf 130305886871693) (lf 130305886871693)) (node (lf 7449960495) (lf 129756868477016) (lf 7449960495) (lf 7449960495))) (node (node (lf 253979) (lf 100060054863902) (lf 253979) (lf 253979)) (node (lf 4362543159) (lf 918833285130780702) (lf 4362543159) (lf 4362543159)) (node (lf 122610110881991) (lf 6789041407241773760524) (lf 122610110881991) (lf 122610110881991)) (node (lf 1112522164304265398) (lf 140751985311832) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 4630683653) (lf 3309861) (lf 4630683653) (lf 4630683653)) (node (lf 10920940896786378440740) (lf 107215269298240) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 1441187619047702584) (lf 1008900880974118956) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 778271) (lf 1153030365788028942) (lf 778271) (lf 778271))) (node (node (lf 3020136461) (lf 3424597) (lf 3020136461) (lf 3020136461)) (node (lf 61026049810471) (lf 7895990173451506008088) (lf 61026049810471) (lf 61026049810471)) (node (lf 57729796874249) (lf 8265060184905422045248) (lf 57729796874249) (lf 57729796874249)) (node (lf 7047274567) (lf 129753513033766) (lf 7047274567) (lf 7047274567))) (node (node (lf 1237015) (lf 900803493190197272) (lf 1237015) (lf 1237015)) (node (lf 134702591025301) (lf 7896017197248293535772) (lf 134702591025301) (lf 134702591025301)) (node (lf 12322920488879407054918) (lf 11812274184) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 17248936113) (lf 17181868148) (lf 17248936113) (lf 17248936113))) (node (node (lf 990895282651873420) (lf 123151745310750) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 101717107974297) (lf 109956800512030) (lf 101717107974297) (lf 101717107974297)) (node (lf 5973401685) (lf 129751768203276) (lf 5973401685) (lf 5973401685)) (node (lf 208914994790460) (lf 8560262128882793775160) (lf 208914994790460) (lf 208914994790460)))) (node (node (node (lf 4764803079) (lf 3359023) (lf 4764803079) (lf 4764803079)) (node (lf 128105521160357) (lf 112155823800387) (lf 128105521160357) (lf 128105521160357)) (node (lf 581699) (lf 7527136368864564609070) (lf 581699) (lf 581699)) (node (lf 141302345474265) (lf 127553281785876) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 253967) (lf 3318163) (lf 253967) (lf 253967)) (node (lf 8781442908838841073806) (lf 900803493995544600) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 128107668906181) (lf 936833944040112140) (lf 128107668906181) (lf 128107668906181)) (node (lf 13282128667113555558440) (lf 108863999754296) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 963870386017198214) (lf 878297595318222876) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 30239992635415) (lf 7896125283639350624284) (lf 30239992635415) (lf 30239992635415)) (node (lf 14027432137) (lf 9002758780282980319240) (lf 14027432137) (lf 14027432137)) (node (lf 1153052362061512880) (lf 140749300875302) (lf 1153052362061512880) (lf 1153052362061512880))) (node (node (lf 55528894341157) (lf 1008913530189774888) (lf 55528894341157) (lf 55528894341157)) (node (lf 499739) (lf 783718699776720936) (lf 499739) (lf 499739)) (node (lf 123709622509769) (lf 8707691942095406694412) (lf 123709622509769) (lf 123709622509769)) (node (lf 17248821441) (lf 8560226106682844512324) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 1122313) (lf 3375425) (lf 1122313) (lf 1122313)) (node (lf 11611234443) (lf 7526974227183351070744) (lf 11611234443) (lf 11611234443)) (node (lf 918844288368394372) (lf 7527136372163099492404) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1925351) (lf 101165136543766) (lf 1925351) (lf 1925351))) (node (node (lf 149538950201352) (lf 3342701) (lf 149538950201352) (lf 149538950201352)) (node (lf 3691421747) (lf 918820090991067164) (lf 3691421747) (lf 3691421747)) (node (lf 13758980235) (lf 14496235547) (lf 13758980235) (lf 13758980235)) (node (lf 1071986469458493610) (lf 17181474884) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 101715094462613) (lf 107212853379100) (lf 101715094462613) (lf 101715094462613)) (node (lf 135801968418967) (lf 864785690750451742) (lf 135801968418967) (lf 135801968418967)) (node (lf 102762974726246480931749908) (lf 7674728314962298044424) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 7852433461) (lf 972885283463430212) (lf 7852433461) (lf 7852433461))) (node (node (lf 1368103) (lf 810743601377476654) (lf 1368103) (lf 1368103)) (node (lf 1548349) (lf 7896125290236420390952) (lf 1548349) (lf 1548349)) (node (lf 12765570287955020955674) (lf 11812323342) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 3375377) (lf 9076897081329353392216) (lf 3375377) (lf 3375377)))))) (node (node (node (node (node (lf 286739) (lf 3522833) (lf 1153056760107286632) (lf 286739)) (node (lf 88859811120685952419553314) (lf 878307492130979886) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 4094074925) (lf 6715398563727063498796) (lf 4094074925) (lf 4094074925)) (node (lf 1827027) (lf 118756785979406) (lf 1827027) (lf 1827027))) (node (node (lf 2751668233) (lf 3522881) (lf 2751668233) (lf 2751668233)) (node (lf 1417261) (lf 783709901133430808) (lf 1417261) (lf 1417261)) (node (lf 5839069255) (lf 900818887158333492) (lf 5839069255) (lf 5839069255)) (node (lf 1925315) (lf 130851950936086) (lf 1925315) (lf 1925315))) (node (node (lf 12013707411) (lf 3252619) (lf 12013707411) (lf 12013707411)) (node (lf 16308936883) (lf 7379454319987958022172) (lf 16308936883) (lf 16308936883)) (node (lf 59928820162629) (lf 16375832692) (lf 59928820162629) (lf 59928820162629)) (node (lf 7315693613) (lf 134153707094086) (lf 7315693613) (lf 7315693613))) (node (node (lf 101715094446217) (lf 1008913529384468508) (lf 101715094446217) (lf 101715094446217)) (node (lf 9076653869361651925142) (lf 810743593928343582) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 47834326425623) (lf 7969885227341442498568) (lf 47834326425623) (lf 47834326425623)) (node (lf 134706416615604) (lf 1044943977013116998) (lf 134706416615604) (lf 134706416615604)))) (node (node (node (lf 1597587) (lf 3490077) (lf 1597587) (lf 1597587)) (node (lf 1384489) (lf 100061195821110) (lf 1384489) (lf 1384489)) (node (lf 4362592287) (lf 7379562415175108132908) (lf 4362592287) (lf 4362592287)) (node (lf 761885) (lf 828759097989333006) (lf 761885) (lf 761885))) (node (node (lf 2885787659) (lf 3391821) (lf 2885787659) (lf 2885787659)) (node (lf 130304007577765) (lf 6420241640352802766872) (lf 130304007577765) (lf 130304007577765)) (node (lf 57730333745223) (lf 918834385179476022) (lf 57730333745223) (lf 57730333745223)) (node (lf 16443580645) (lf 129753378816036) (lf 16443580645) (lf 16443580645))) (node (node (lf 99516339626131) (lf 702645109250031640) (lf 99516339626131) (lf 99516339626131)) (node (lf 93091568025198314593222676) (lf 7084333436405832597532) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 8707854109071898132676) (lf 792711608869699592) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1958063) (lf 129757942218856) (lf 1958063) (lf 1958063))) (node (node (lf 1286173) (lf 109962102112286) (lf 1286173) (lf 1286173)) (node (lf 35737953542169) (lf 900819985864507422) (lf 35737953542169) (lf 35737953542169)) (node (lf 135804116164807) (lf 7231790286609372577804) (lf 135804116164807) (lf 135804116164807)) (node (lf 7986815033) (lf 7674728341350577111096) (lf 7986815033) (lf 7986815033)))) (node (node (node (lf 13221568645) (lf 3326247) (lf 13221568645) (lf 13221568645)) (node (lf 92919941079177) (lf 1008913531800387648) (lf 92919941079177) (lf 92919941079177)) (node (lf 175926223011896) (lf 7527082325669036064814) (lf 175926223011896) (lf 175926223011896)) (node (lf 53332690018385) (lf 9002983963562884136974) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 112710479093899) (lf 3408215) (lf 112710479093899) (lf 112710479093899)) (node (lf 11142328850567594852366) (lf 810731501447970840) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 128106595147973) (lf 8265060189303468556360) (lf 128106595147973) (lf 128106595147973)) (node (lf 16577798375) (lf 13154779204) (lf 16577798375) (lf 16577798375))) (node (node (lf 84023517546404981246148614) (lf 83568521404440) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 6936804533563976614036) (lf 8264961085922410414108) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1712209) (lf 118756383326216) (lf 1712209) (lf 1712209)) (node (lf 17248919761) (lf 1098975077108449316) (lf 17248919761) (lf 17248919761))) (node (node (lf 10551960982613777399822) (lf 878297596123529256) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 106115288703129) (lf 117653516222494) (lf 106115288703129) (lf 106115288703129)) (node (lf 5973401625) (lf 828759097855115276) (lf 5973401625) (lf 5973401625)) (node (lf 17249001695) (lf 9076843020541638803512) (lf 17249001695) (lf 17249001695)))) (node (node (node (lf 9597689991) (lf 3391797) (lf 9597689991) (lf 9597689991)) (node (lf 128105521160329) (lf 117653516222531) (lf 128105521160329) (lf 128105521160329)) (node (lf 1663171) (lf 900815588623450158) (lf 1663171) (lf 1663171)) (node (lf 1153045214564942040) (lf 7305649324896429572116) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 95667109314694) (lf 3490145) (lf 95667109314694) (lf 95667109314694)) (node (lf 106114751783085) (lf 8265060162915189489688) (lf 106114751783085) (lf 106114751783085)) (node (lf 128107132035209) (lf 140747018035214) (lf 128107132035209) (lf 128107132035209)) (node (lf 128108474212521) (lf 130854232637496) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 48929945346069) (lf 878301993364799516) (lf 48929945346069) (lf 48929945346069)) (node (lf 93696104703966975552176150) (lf 774711497837576222) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 5839167571) (lf 972874285662797832) (lf 5839167571) (lf 5839167571)) (node (lf 16577896691) (lf 882806693846089784) (lf 16577896691) (lf 16577896691))) (node (node (lf 125905692598437) (lf 864785697394393132) (lf 125905692598437) (lf 125905692598437)) (node (lf 11584834534455200006170) (lf 8264952085320225423400) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1008925627905540248) (lf 9002947933666353479692) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3350935) (lf 7969930297422576746566) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1138821) (lf 3162391) (lf 1138821) (lf 1138821)) (node (lf 96218610196615) (lf 1008913530592428078) (lf 96218610196615) (lf 96218610196615)) (node (lf 499757) (lf 783720898799976492) (lf 499757) (lf 499757)) (node (lf 1663131) (lf 134149948997646) (lf 1663131) (lf 1663131))) (node (node (lf 92919001325703) (lf 3227973) (lf 92919001325703) (lf 92919001325703)) (node (lf 11068316684945203691532) (lf 900803493189894168) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 963880284776317062) (lf 7896125296833490157620) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 8929278100447367282850) (lf 140749300744214) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 7748434236364146507923) (lf 3506553) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1482805) (lf 8264898035527627112476) (lf 1482805) (lf 1482805)) (node (lf 100344237589254090412032012) (lf 2097307) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15906726061) (lf 127557308317776) (lf 15906726061) (lf 15906726061))) (node (node (lf 828746454143238280) (lf 107213926793246) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1515577) (lf 918829986595848222) (lf 1515577) (lf 1515577)) (node (lf 103367511432038939215151126) (lf 8560226073697495678984) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7986798647) (lf 1071971072335528016) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 1409359877) (lf 3440927) (lf 1409359877) (lf 1409359877)) (node (lf 31338833174537) (lf 900825483422752832) (lf 31338833174537) (lf 31338833174537)) (node (lf 12953575607) (lf 8265006130714777223212) (lf 12953575607) (lf 12953575607)) (node (lf 123160135041180) (lf 1044931880103510030) (lf 123160135041180) (lf 123160135041180))) (node (node (lf 13624254603) (lf 3539277) (lf 13624254603) (lf 13624254603)) (node (lf 6936768500368374268044) (lf 7895981166252251250712) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 57729796874309) (lf 8265105215404137693238) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906676933) (lf 17181212708) (lf 15906676933) (lf 15906676933))) (node (node (lf 99516339626117) (lf 107212584501272) (lf 99516339626117) (lf 99516339626117)) (node (lf 134702322573477) (lf 7895990175650529263644) (lf 134702322573477) (lf 134702322573477)) (node (lf 8707854107422429315212) (lf 81372987424776) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 17248936173) (lf 130857722298476) (lf 17248936173) (lf 17248936173))) (node (node (lf 10478164998020038606860) (lf 112155286855710) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 3825639449) (lf 1008906378532012062) (lf 3825639449) (lf 3825639449)) (node (lf 9076798002144061571222) (lf 11812306956) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 7852466233) (lf 9076680890955053170744) (lf 7852466233) (lf 7852466233)))) (node (node (node (lf 11074183301) (lf 3506473) (lf 11074183301) (lf 11074183301)) (node (lf 128104984289447) (lf 109956800512067) (lf 128104984289447) (lf 128104984289447)) (node (lf 869299194305118384) (lf 7084369475098456277038) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1585320401457348688) (lf 1153003977911222292) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 774704907278172292) (lf 3539287) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 105015240155303) (lf 819738700702728216) (lf 105015240155303) (lf 105015240155303)) (node (lf 114912455614601) (lf 1008918473160163404) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040911047) (lf 15570698344) (lf 16040911047) (lf 16040911047))) (node (node (lf 118207768879239) (lf 89620666892316) (lf 118207768879239) (lf 118207768879239)) (node (lf 9002857884217955877012) (lf 7896071240443822080028) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6510223433) (lf 134149546344456) (lf 6510223433) (lf 6510223433)) (node (lf 17248886961) (lf 9076680879959936892964) (lf 17248886961) (lf 17248886961))) (node (node (lf 352291) (lf 878307491728326696) (lf 352291) (lf 352291)) (node (lf 864792845495992472) (lf 7084324435803647606824) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 48933972287513) (lf 1044931879969292300) (lf 48933972287513) (lf 48933972287513)) (node (lf 140753999085758) (lf 1153055657374416952) (lf 140753999085758) (lf 140753999085758)))) (node (node (node (lf 10134610055) (lf 3424567) (lf 10134610055) (lf 10134610055)) (node (lf 8560118005452542083208) (lf 1008923970718318659) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 97926681115943860034904130) (lf 7896125293534955274286) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 827459) (lf 7969822183543728963604) (lf 827459) (lf 827459))) (node (node (lf 1006739465) (lf 3309923) (lf 1006739465) (lf 1006739465)) (node (lf 12953460911) (lf 756690501989810204) (lf 12953460911) (lf 12953460911)) (node (lf 8560226109437932765320) (lf 1441947) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7315742763) (lf 108864805060676) (lf 7315742763) (lf 7315742763))) (node (node (lf 48929945329673) (lf 900809546141335580) (lf 48929945329673) (lf 48929945329673)) (node (lf 105015777091751) (lf 918826688060915742) (lf 105015777091751) (lf 105015777091751)) (node (lf 64327403610181) (lf 1098975075229401096) (lf 64327403610181) (lf 64327403610181)) (node (lf 16577880243) (lf 1044936280431722552) (lf 16577880243) (lf 16577880243))) (node (node (lf 125906229502117) (lf 900814488306475052) (lf 125906229502117) (lf 125906229502117)) (node (lf 1548443) (lf 7527136365566029725736) (lf 1548443) (lf 1548443)) (node (lf 123159866572952) (lf 9003074034455920082956) (lf 123159866572952) (lf 123159866572952)) (node (lf 3547567) (lf 9002983994349209714758) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1138823) (lf 3408153) (lf 1138823) (lf 1138823)) (node (lf 100617059360903) (lf 98966985932852) (lf 100617059360903) (lf 100617059360903)) (node (lf 12953559197) (lf 7379508371979579588652) (lf 12953559197) (lf 12953559197)) (node (lf 6510321741) (lf 792723703900438542) (lf 6510321741) (lf 6510321741))) (node (node (lf 110512261243017) (lf 3211591) (lf 110512261243017) (lf 110512261243017)) (node (lf 11068532865973856010252) (lf 1008889885857398808) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 1646665) (lf 8265105214304626065460) (lf 1646665) (lf 1646665)) (node (lf 7047258181) (lf 91270471270436) (lf 7047258181) (lf 7047258181))) (node (node (lf 46732801155093) (lf 3391869) (lf 46732801155093) (lf 46732801155093)) (node (lf 64324987412517) (lf 7084324429206577840156) (lf 64324987412517) (lf 64324987412517)) (node (lf 114912724082885) (lf 936856485035114564) (lf 114912724082885) (lf 114912724082885)) (node (lf 130307497500845) (lf 135253889826896) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 972878684850667656) (lf 98966985670686) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 3825655861) (lf 819754091852234782) (lf 3825655861) (lf 3825655861)) (node (lf 119311441748167) (lf 9003056017858387312648) (lf 119311441748167) (lf 119311441748167)) (node (lf 16577781975) (lf 1062968271127281752) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 2483134469) (lf 3178789) (lf 2483134469) (lf 2483134469)) (node (lf 57728185999397) (lf 918841539252813888) (lf 57728185999397) (lf 57728185999397)) (node (lf 1564855) (lf 7896125292435443646508) (lf 1564855) (lf 1564855)) (node (lf 6510338079) (lf 7674674275065304383502) (lf 6510338079) (lf 6510338079))) (node (node (lf 1155085) (lf 3539279) (lf 1155085) (lf 1155085)) (node (lf 8707709974640019669132) (lf 7379481339386699038744) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 57729259970569) (lf 8265042170506912530496) (lf 57729259970569) (lf 57729259970569)) (node (lf 15369543845) (lf 114360350015526) (lf 15369543845) (lf 15369543845))) (node (node (lf 810731505810817156) (lf 819744752580083736) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 134702859493557) (lf 7379508363183486566428) (lf 134702859493557) (lf 134702859493557)) (node (lf 5436399631) (lf 1153003977105915912) (lf 5436399631) (lf 5436399631)) (node (lf 16040927441) (lf 135255903092846) (lf 16040927441) (lf 16040927441))) (node (node (lf 846763051944411276) (lf 13086916638) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 3825541145) (lf 963875879145439262) (lf 3825541145) (lf 3825541145)) (node (lf 1777753) (lf 114358605185036) (lf 1777753) (lf 1777753)) (node (lf 13872483031964266987576) (lf 8707800052675719594040) (lf 13872483031964266987576) (lf 13872483031964266987576)))) (node (node (node (lf 1006706695) (lf 3440941) (lf 1006706695) (lf 1006706695)) (node (lf 101716705222821) (lf 1008916274136809539) (lf 101716705222821) (lf 101716705222821)) (node (lf 1153027620231119024) (lf 7896026214343152943150) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 141302345490649) (lf 107762072190996) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 918828892453707908) (lf 3440987) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 96218744414351) (lf 864774696976515096) (lf 96218744414351) (lf 96218744414351)) (node (lf 119311039013061) (lf 96767426232328) (lf 119311039013061) (lf 119311039013061)) (node (lf 15503777959) (lf 16510222454) (lf 15503777959) (lf 15503777959))) (node (node (lf 819738705199775878) (lf 878294296783290396) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 31339772698647) (lf 7896107269240841109532) (lf 31339772698647) (lf 31339772698647)) (node (lf 6510223437) (lf 9002749773083725561864) (lf 6510223437) (lf 6510223437)) (node (lf 1153052362330144944) (lf 9076870031144286797860) (lf 1153052362330144944) (lf 1153052362330144944))) (node (node (lf 1466531) (lf 918841537642201128) (lf 1466531) (lf 1466531)) (node (lf 516157) (lf 7084333443002902364200) (lf 516157) (lf 516157)) (node (lf 6510288921) (lf 140749300662284) (lf 6510288921) (lf 6510288921)) (node (lf 2105569) (lf 8560181070686570725444) (lf 2105569) (lf 2105569)))) (node (node (node (lf 13355901063) (lf 3473723) (lf 13355901063) (lf 13355901063)) (node (lf 3154485291) (lf 6420169582758764707864) (lf 3154485291) (lf 3154485291)) (node (lf 125907840344261) (lf 7084369478396991160372) (lf 125907840344261) (lf 125907840344261)) (node (lf 1990885) (lf 7969885233938512265236) (lf 1990885) (lf 1990885))) (node (node (lf 149534520999944) (lf 3309929) (lf 149534520999944) (lf 149534520999944)) (node (lf 12953460905) (lf 819740897712521244) (lf 12953460905) (lf 12953460905)) (node (lf 1663051) (lf 13288128539) (lf 1663051) (lf 1663051)) (node (lf 16040943819) (lf 129755526299716) (lf 16040943819) (lf 16040943819))) (node (node (lf 10330573028832560988168) (lf 918820090991370268) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 135802102669479) (lf 783720896249823262) (lf 135802102669479) (lf 135802102669479)) (node (lf 102762974726248130400632900) (lf 9002839845076273135624) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 958565) (lf 140749837828152) (lf 958565) (lf 958565))) (node (node (lf 8412490009117514285188) (lf 963864889196724268) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1466539) (lf 7896107275837910876200) (lf 1466539) (lf 1466539)) (node (lf 778323) (lf 1153003977508569102) (lf 778323) (lf 778323)) (node (lf 3293449) (lf 9003056061838852423768) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1204363) (lf 3375389) (lf 1204363) (lf 1204363)) (node (lf 8486322024707362447522) (lf 1008905279020490804) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 864795044384964764) (lf 7084369473998944649260) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 761941) (lf 792724803412082702) (lf 761941) (lf 761941))) (node (node (lf 7379454317793297612932) (lf 3408201) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 95119232770189) (lf 7379454317788934766616) (lf 95119232770189) (lf 95119232770189)) (node (lf 40136939708425) (lf 7896071254737473241142) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315693605) (lf 108862657576996) (lf 7315693605) (lf 7315693605))) (node (node (lf 83418980840614172431630340) (lf 3506557) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 64324987297813) (lf 7895981168451274506268) (lf 64324987297813) (lf 64324987297813)) (node (lf 121510062301381) (lf 9002641686692668473352) (lf 121510062301381) (lf 121510062301381)) (node (lf 1648378493627318318) (lf 130856380121176) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 221195) (lf 107214597963806) (lf 221195) (lf 221195)) (node (lf 31339772715033) (lf 98961684070430) (lf 31339772715033) (lf 31339772715033)) (node (lf 122610110881943) (lf 7674485122781442850828) (lf 122610110881943) (lf 122610110881943)) (node (lf 7986913385) (lf 1108013063494090856) (lf 7986913385) (lf 7986913385)))) (node (node (node (lf 4630814725) (lf 3326245) (lf 4630814725) (lf 4630814725)) (node (lf 10920940896786378440712) (lf 963877535526600768) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 1441187619047702584) (lf 8265105209906579554348) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15101321431) (lf 7969930266636251168782) (lf 15101321431) (lf 15101321431))) (node (node (lf 5167620109) (lf 3473749) (lf 5167620109) (lf 5167620109)) (node (lf 61026049777679) (lf 8264925054926368129048) (lf 61026049777679) (lf 61026049777679)) (node (lf 57730333745161) (lf 963875879145603136) (lf 57730333745161) (lf 57730333745161)) (node (lf 7047274535) (lf 134151559610406) (lf 7047274535) (lf 7047274535))) (node (node (lf 30238650343447) (lf 900827138058944536) (lf 30238650343447) (lf 30238650343447)) (node (lf 103915996881045) (lf 8264952078723155656732) (lf 103915996881045) (lf 103915996881045)) (node (lf 12322848423588385046542) (lf 101164197019656) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 16040730801) (lf 17181884534) (lf 16040730801) (lf 16040730801))) (node (node (lf 8117414155484147122316) (lf 123158389325854) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 106115288719529) (lf 1008916274136809502) (lf 106115288719529) (lf 106115288719529)) (node (lf 48934106603545) (lf 130851279847436) (lf 48934106603545) (lf 48934106603545)) (node (lf 208914994659388) (lf 9002983986652628320312) (lf 208914994659388) (lf 208914994659388)))) (node (node (node (lf 2617368583) (lf 3408175) (lf 2617368583) (lf 2617368583)) (node (lf 128104447385737) (lf 112163272949836) (lf 128104447385737) (lf 128104447385737)) (node (lf 614467) (lf 864786791604420654) (lf 614467) (lf 614467)) (node (lf 141302345474257) (lf 129752305074196) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 385039) (lf 3375457) (lf 385039) (lf 385039)) (node (lf 8781505959783715651726) (lf 7896107267041817853976) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 119310502109321) (lf 140747891376140) (lf 119310502109321) (lf 119310502109321)) (node (lf 15638257865) (lf 114361557975096) (lf 15638257865) (lf 15638257865))) (node (node (lf 963870385950048390) (lf 810737553593761820) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 65424633258023) (lf 8265060165114212745244) (lf 65424633258023) (lf 65424633258023)) (node (lf 15101206733) (lf 1153012773199069192) (lf 15101206733) (lf 15101206733)) (node (lf 1153051262549885104) (lf 7231952430489609371686) (lf 1153051262549885104) (lf 1153051262549885104))) (node (node (lf 88255274378863047984037892) (lf 783720904101576748) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 516147) (lf 7895990182247599030312) (lf 516147) (lf 516147)) (node (lf 123709622509721) (lf 9002839847275296391180) (lf 123709622509721) (lf 123709622509721)) (node (lf 3195139) (lf 8560262135479863541828) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1677795335) (lf 3408193) (lf 1677795335) (lf 1677795335)) (node (lf 15772000427) (lf 7895909108658213191704) (lf 15772000427) (lf 15772000427)) (node (lf 8412634141899923931268) (lf 864790090139303988) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990887) (lf 108861718052886) (lf 1990887) (lf 1990887))) (node (node (lf 149538950184968) (lf 3162479) (lf 149538950184968) (lf 149538950184968)) (node (lf 3691405331) (lf 85767544356892) (lf 3691405331) (lf 3691405331)) (node (lf 15772246155) (lf 14496784472) (lf 15772246155) (lf 15772246155)) (node (lf 1941613) (lf 114362497499206) (lf 1941613) (lf 1941613))) (node (node (lf 119307280507029) (lf 963859940924637212) (lf 119307280507029) (lf 119307280507029)) (node (lf 135802505322663) (lf 918828887084204062) (lf 135802505322663) (lf 135802505322663)) (node (lf 1761367) (lf 7969876220142187741192) (lf 1761367) (lf 1761367)) (node (lf 7852433461) (lf 1098986073030033476) (lf 7852433461) (lf 7852433461))) (node (node (lf 30239724216359) (lf 819750800632234030) (lf 30239724216359) (lf 30239724216359)) (node (lf 4362575925) (lf 8265060171711282511912) (lf 4362575925) (lf 4362575925)) (node (lf 1827037) (lf 101164599672846) (lf 1827037) (lf 1827037)) (node (lf 3408145) (lf 1153055659521900632) (lf 3408145) (lf 3408145)))))) (node (node (node (node (node (lf 548883) (lf 3195157) (lf 1153056760912593012) (lf 548883)) (node (lf 88859811084653856798556166) (lf 963877534318641198) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 4094074909) (lf 7084333445201925619756) (lf 4094074909) (lf 4094074909)) (node (lf 1827019) (lf 127552879132686) (lf 1827019) (lf 1827019))) (node (node (lf 4899151881) (lf 3547567) (lf 4899151881) (lf 4899151881)) (node (lf 59926403964965) (lf 810731499300306968) (lf 59926403964965) (lf 59926403964965)) (node (lf 98531217821732469624815622) (lf 7896107282434980642868) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1925283) (lf 134150485868566) (lf 1925283) (lf 1925283))) (node (node (lf 14161191059) (lf 3375481) (lf 14161191059) (lf 14161191059)) (node (lf 12282388627) (lf 7527028272577902870556) (lf 12282388627) (lf 12282388627)) (node (lf 44535388872717) (lf 16509747227) (lf 44535388872717) (lf 44535388872717)) (node (lf 7315497005) (lf 135253218738246) (lf 7315497005) (lf 7315497005))) (node (node (lf 119307280490633) (lf 92369915805726) (lf 119307280490633) (lf 119307280490633)) (node (lf 9076626847213796245654) (lf 819750793317302302) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 65426780905495) (lf 8560181037701221892104) (lf 65426780905495) (lf 65426780905495)) (node (lf 134706416615604) (lf 140750777352262) (lf 134706416615604) (lf 134706416615604)))) (node (node (node (lf 7158066364012550996100) (lf 3522845) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 31338833174565) (lf 1008906383028650038) (lf 31338833174565) (lf 31338833174565)) (node (lf 4228309039) (lf 7527136367765052981292) (lf 4228309039) (lf 4228309039)) (node (lf 15101305037) (lf 882802293517877262) (lf 15101305037) (lf 15101305037))) (node (node (lf 80396297311661228071944203) (lf 3440973) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 103915728511117) (lf 6715389545532692463640) (lf 103915728511117) (lf 103915728511117)) (node (lf 48933166964745) (lf 7896125297933001785398) (lf 48933166964745) (lf 48933166964745)) (node (lf 15638241477) (lf 130852890460196) (lf 15638241477) (lf 15638241477))) (node (node (lf 86321931657349) (lf 878287699444989976) (lf 86321931657349) (lf 86321931657349)) (node (lf 101716973740197) (lf 7379481341585722294300) (lf 101716973740197) (lf 101716973740197)) (node (lf 8117504253868195217548) (lf 6789041405042750504968) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16040943791) (lf 134155988795496) (lf 16040943791) (lf 16040943791))) (node (node (lf 10478020865789331144716) (lf 109955995164702) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 4362543157) (lf 918834384642424862) (lf 4362543157) (lf 4362543157)) (node (lf 135804116066455) (lf 6789077436038792790028) (lf 135804116066455) (lf 135804116066455)) (node (lf 7986683961) (lf 7969876246530466807864) (lf 7986683961) (lf 7986683961)))) (node (node (node (lf 10000375941) (lf 3375401) (lf 10000375941) (lf 10000375941)) (node (lf 128104447402149) (lf 918844280247222339) (lf 128104447402149) (lf 128104447402149)) (node (lf 106115691389105) (lf 810743596075876398) (lf 106115691389105) (lf 106115691389105)) (node (lf 12986944728738600517712) (lf 1153040261392826382) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 95118293049477) (lf 3424599) (lf 95118293049477) (lf 95118293049477)) (node (lf 11142328850567594819598) (lf 8264952076524132401176) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 110514274869385) (lf 1008916274136907848) (lf 110514274869385) (lf 110514274869385)) (node (lf 15638257863) (lf 13288996934) (lf 15638257863) (lf 15638257863))) (node (node (lf 100615582834835) (lf 963853888912908312) (lf 100615582834835) (lf 100615582834835)) (node (lf 9002857885867424759972) (lf 7379562406379015110684) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 5436448841) (lf 127552476479496) (lf 5436448841) (lf 5436448841)) (node (lf 17248919729) (lf 9002839860469435924516) (lf 17248919729) (lf 17248919729))) (node (node (lf 86441664369572064459407374) (lf 810740302842593320) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 101716973658265) (lf 123151745450014) (lf 101716973658265) (lf 101716973658265)) (node (lf 6510288981) (lf 882802293383659532) (lf 6510288981) (lf 6510288981)) (node (lf 17249001663) (lf 1153049060304551992) (lf 17249001663) (lf 17249001663)))) (node (node (node (lf 10134560903) (lf 3424565) (lf 10134560903) (lf 10134560903)) (node (lf 6789194545579406164104) (lf 123156241842260) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1728707) (lf 7896107279136445759534) (lf 1728707) (lf 1728707)) (node (lf 1153045214564942032) (lf 7231952420594004721684) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 11678113930) (lf 3514795) (lf 11678113930) (lf 11678113930)) (node (lf 11879702701) (lf 963853888913047576) (lf 11879702701) (lf 11879702701)) (node (lf 128107668906121) (lf 11007123492) (lf 128107668906121) (lf 128107668906121)) (node (lf 15638012073) (lf 134152767569976) (lf 15638012073) (lf 15638012073))) (node (node (lf 31337759301641) (lf 864780749122306076) (lf 31337759301641) (lf 31337759301641)) (node (lf 93696104730989123407757334) (lf 783718697226534942) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14430134419) (lf 1044931879700856840) (lf 14430134419) (lf 14430134419)) (node (lf 16443662547) (lf 891813893100847160) (lf 16443662547) (lf 16443662547))) (node (node (lf 99517145063557) (lf 864785690951942188) (lf 99517145063557) (lf 99517145063557)) (node (lf 1564861) (lf 7084369471799921393704) (lf 1564861) (lf 1564861)) (node (lf 123159866687640) (lf 1153035863212032012) (lf 123159866687640) (lf 123159866687640)) (node (lf 3449251) (lf 8560226107782356140102) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1204357) (lf 3211543) (lf 1204357) (lf 1204357)) (node (lf 127005338443943) (lf 819754099167117364) (lf 127005338443943) (lf 127005338443943)) (node (lf 499741) (lf 7895990184446622285868) (lf 499741) (lf 499741)) (node (lf 999920077649821850) (lf 135249460641806) (lf 999920077649821850) (lf 999920077649821850))) (node (node (lf 110511187370119) (lf 3260741) (lf 110511187370119) (lf 110511187370119)) (node (lf 11068532865973856059428) (lf 918817891967811608) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 1035937878814244998) (lf 8265060178308352278580) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1876069) (lf 7674674279463350894614) (lf 1876069) (lf 1876069))) (node (node (lf 1220629) (lf 3187075) (lf 1220629) (lf 1220629)) (node (lf 31339638579237) (lf 6420241642551826022428) (lf 31339638579237) (lf 31339638579237)) (node (lf 100344827885064449117683724) (lf 1098968476816801819) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 15906676941) (lf 129756331606096) (lf 15906676941) (lf 15906676941))) (node (node (lf 972861642219094152) (lf 95668450738206) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 35737953558581) (lf 95663149137950) (lf 35737953558581) (lf 35737953558581)) (node (lf 103367511405016791359471638) (lf 1153035862943596552) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 7986667575) (lf 1098992670099800144) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 2483101701) (lf 3473695) (lf 2483101701) (lf 2483101701)) (node (lf 57728185999399) (lf 900827140743299136) (lf 57728185999399) (lf 57728185999399)) (node (lf 12953575599) (lf 900814489111822380) (lf 12953575599) (lf 12953575599)) (node (lf 1826911) (lf 1062946278613024782) (lf 1826911) (lf 1826911))) (node (node (lf 11476787339) (lf 3359055) (lf 11476787339) (lf 11476787339)) (node (lf 8707709976289488486564) (lf 8264916047727113371672) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 44535120437257) (lf 7527172407557188288576) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906676901) (lf 11812519974) (lf 15906676901) (lf 15906676901))) (node (node (lf 6641530511650192507012) (lf 756694357796782104) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 134702322573461) (lf 8264925057125391384604) (lf 134702322573461) (lf 134702322573461)) (node (lf 8707854109071898083468) (lf 7674512142180183867400) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16040960209) (lf 134156257230956) (lf 16040960209) (lf 16040960209))) (node (node (lf 85837127663780156267462668) (lf 112163272884254) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 35737953443865) (lf 900825483422728222) (lf 35737953443865) (lf 35737953443865)) (node (lf 9076770979996205891734) (lf 101164465455116) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 7047159865) (lf 7969885253729721565240) (lf 7047159865) (lf 7047159865)))) (node (node (node (lf 13221666949) (lf 3326251) (lf 13221666949) (lf 13221666949)) (node (lf 101716168335497) (lf 109964249694280) (lf 101716168335497) (lf 101716168335497)) (node (lf 9445602264933595545776) (lf 7379517380278345973806) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1585320401457315920) (lf 90169885884436) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 918820095354028164) (lf 3211609) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 97318524477583) (lf 8264961083723387158552) (lf 97318524477583) (lf 97318524477583)) (node (lf 128107668906183) (lf 8265105227498765598796) (lf 128107668906183) (lf 128107668906183)) (node (lf 16040911015) (lf 15839133804) (lf 16040911015) (lf 16040911015))) (node (node (lf 118209782161559) (lf 85766403506204) (lf 118209782161559) (lf 118209782161559)) (node (lf 9002857885867424645268) (lf 8265006121918684200988) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 663625) (lf 135249057988616) (lf 663625) (lf 663625)) (node (lf 15638077617) (lf 7969885242734605287460) (lf 15638077617) (lf 15638077617))) (node (node (lf 1351843) (lf 900812295390167080) (lf 1351843) (lf 1351843)) (node (lf 833265998702641304) (lf 7527046293573482151976) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 5973385241) (lf 1062946278478807052) (lf 5973385241) (lf 5973385241)) (node (lf 140753998954686) (lf 1153056756886061112) (lf 140753998954686) (lf 140753998954686)))) (node (node (node (lf 11208351879) (lf 3359035) (lf 11208351879) (lf 11208351879)) (node (lf 8560118009301034123400) (lf 1008923977362178134) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 97926681079912863791333380) (lf 8265060175009817395246) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 106994141370981130044981282) (lf 8560117993903508357140) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 5435940877) (lf 3342691) (lf 5435940877) (lf 5435940877)) (node (lf 106114751766697) (lf 774704900767727644) (lf 106114751766697) (lf 106114751766697)) (node (lf 8560262138234951729288) (lf 12349300792) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16040960235) (lf 114362363281476) (lf 16040960235) (lf 16040960235))) (node (node (lf 48932092846101) (lf 900805692213452828) (lf 48932092846101) (lf 48932092846101)) (node (lf 105015777091735) (lf 92364614205470) (lf 105015777091735) (lf 105015777091735)) (node (lf 48933972254741) (lf 140749300629512) (lf 48933972254741) (lf 48933972254741)) (node (lf 1108019665060905138) (lf 1071957878195994680) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 125906229436549) (lf 900827139401121836) (lf 125906229436549) (lf 125906229436549)) (node (lf 1564851) (lf 864783493069537320) (lf 1564851) (lf 1564851)) (node (lf 778333) (lf 81373390077966) (lf 778333) (lf 778333)) (node (lf 3383707) (lf 1153040265150922822) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1204359) (lf 3424537) (lf 1204359) (lf 1204359)) (node (lf 127005875364007) (lf 98961684193332) (lf 127005875364007) (lf 127005875364007)) (node (lf 12685058221) (lf 810742496564248620) (lf 12685058221) (lf 12685058221)) (node (lf 794717) (lf 6789140487533087719438) (lf 794717) (lf 794717))) (node (node (lf 756688309476966532) (lf 3260743) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 97318390292645) (lf 6420223625954293252120) (lf 97318390292645) (lf 97318390292645)) (node (lf 44535120453701) (lf 7379562420672666271798) (lf 44535120453701) (lf 44535120453701)) (node (lf 7047258149) (lf 11812503588) (lf 7047258149) (lf 7047258149))) (node (node (lf 46732801187861) (lf 3416479) (lf 46732801187861) (lf 46732801187861)) (node (lf 31339638464533) (lf 7379472334386467536924) (lf 31339638464533) (lf 31339638464533)) (node (lf 114912724082829) (lf 76974940848136) (lf 114912724082829) (lf 114912724082829)) (node (lf 1067481769849749676) (lf 17181573200) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 972878684850651272) (lf 98960543219742) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 35737953558569) (lf 864790088797028382) (lf 35737953558569) (lf 35737953558569)) (node (lf 135804250415315) (lf 1153049057083326472) (lf 135804250415315) (lf 135804250415315)) (node (lf 16577781943) (lf 1071975470382039128) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 4630618117) (lf 3195173) (lf 4630618117) (lf 4630618117)) (node (lf 57727112224777) (lf 105564055699520) (lf 57727112224777) (lf 57727112224777)) (node (lf 1564847) (lf 8265060173910305767468) (lf 1564847) (lf 1564847)) (node (lf 778327) (lf 1153022669206519822) (lf 778327) (lf 778327))) (node (node (lf 24740957888523) (lf 3375445) (lf 24740957888523) (lf 24740957888523)) (node (lf 8707709976289488437388) (lf 7527055291976643887128) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 57730333810761) (lf 918839882737614912) (lf 57730333810761) (lf 57730333810761)) (node (lf 9003074085041038983332) (lf 118758396592166) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 810733704834072708) (lf 864780748853870616) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 101716973625493) (lf 7527082315773431414812) (lf 101716973625493) (lf 101716973625493)) (node (lf 7449747471) (lf 90169080578056) (lf 7449747471) (lf 7449747471)) (node (lf 16040927409) (lf 17181818990) (lf 16040927409) (lf 16040927409))) (node (node (lf 990878240020267148) (lf 117653516083230) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 106115288719541) (lf 1008911876090232862) (lf 106115288719541) (lf 106115288719541)) (node (lf 53332287348821) (lf 118756651761676) (lf 53332287348821) (lf 53332287348821)) (node (lf 1693418338057388088) (lf 9002947957855609290808) (lf 1693418338057388088) (lf 1693418338057388088)))) (node (node (node (lf 1543577607) (lf 3457325) (lf 1543577607) (lf 1543577607)) (node (lf 97318121808009) (lf 1008916280780783688) (lf 97318121808009) (lf 97318121808009)) (node (lf 1153027620096901296) (lf 8264961095818015064110) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 141302345490641) (lf 108861583835156) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 1171471) (lf 3490139) (lf 1171471) (lf 1171471)) (node (lf 7010555477762724118670) (lf 7896071238244798824472) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 128107132035269) (lf 10403020812) (lf 128107132035269) (lf 128107132035269)) (node (lf 1908841) (lf 2097328) (lf 1908841) (lf 1908841))) (node (node (lf 963853893275631750) (lf 774708756574732316) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 65424767508519) (lf 8265042150715703230492) (lf 65424767508519) (lf 65424767508519)) (node (lf 6510223433) (lf 1153011673687425032) (lf 6510223433) (lf 6510223433)) (node (lf 1071986469257216176) (lf 936845490657034278) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 1351717) (lf 963862690173468712) (lf 1351717) (lf 1351717)) (node (lf 499763) (lf 7379481348182792060968) (lf 499763) (lf 499763)) (node (lf 5973286937) (lf 7231952416195958210572) (lf 5973286937) (lf 5973286937)) (node (lf 2105537) (lf 1153030369411907652) (lf 2105537) (lf 2105537)))) (node (node (node (lf 13356032135) (lf 3506491) (lf 13356032135) (lf 13356032135)) (node (lf 90068884478223274941366282) (lf 7084252369413516525592) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 112713432342661) (lf 819754093865517108) (lf 112713432342661) (lf 112713432342661)) (node (lf 1876163) (lf 91269531746326) (lf 1876163) (lf 1876163))) (node (node (lf 1225023080049508360) (lf 3342697) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 864788446912544936) (lf 864776894657314844) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 630859) (lf 13288824902) (lf 630859) (lf 630859)) (node (lf 16040943787) (lf 134153572876356) (lf 16040943787) (lf 16040943787))) (node (node (lf 10330573028832560971784) (lf 89620667334684) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 135802102669463) (lf 810742494416699422) (lf 135802102669463) (lf 135802102669463)) (node (lf 102762089264516544363790356) (lf 1153022668803866632) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 958549) (lf 891820490170613828) (lf 958549) (lf 958549))) (node (node (lf 8412526037914533249156) (lf 1008900885470511148) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1400987) (lf 8265042157312772997160) (lf 1400987) (lf 1400987)) (node (lf 778315) (lf 90169483231246) (lf 778315) (lf 778315)) (node (lf 3326217) (lf 9076843038133824847960) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1335435) (lf 3391773) (lf 1335435) (lf 1335435)) (node (lf 8486285992611741450374) (lf 1008913530995081268) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1564735) (lf 7379517379178834346028) (lf 1564735) (lf 1564735)) (node (lf 6241820701) (lf 7674593210272011567118) (lf 6241820701) (lf 6241820701))) (node (node (lf 900812294652502150) (lf 3457353) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 130303739125901) (lf 7527028270378879615000) (lf 130303739125901) (lf 130303739125901)) (node (lf 48933703852103) (lf 8265006136212335362102) (lf 48933703852103) (lf 48933703852103)) (node (lf 7852564549) (lf 114360215797796) (lf 7852564549) (lf 7852564549))) (node (node (lf 83418980840616371656237060) (lf 3539325) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 93089501971846011145191444) (lf 8264916049926136627228) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 130306155323589) (lf 78074452492296) (lf 130306155323589) (lf 130306155323589)) (node (lf 1958123) (lf 134154915053656) (lf 1958123) (lf 1958123))) (node (node (lf 1286299) (lf 105564055535646) (lf 1286299) (lf 1286299)) (node (lf 3825655849) (lf 963869282075574302) (lf 3825655849) (lf 3825655849)) (node (lf 135804250415303) (lf 1152999579327774732) (lf 135804250415303) (lf 135804250415303)) (node (lf 7986913369) (lf 140753059053672) (lf 7986913369) (lf 7986913369)))) (node (node (node (lf 9463472261) (lf 3162407) (lf 9463472261) (lf 9463472261)) (node (lf 10920940896786378424328) (lf 1008911876090232867) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 1441187619047702584) (lf 6715425586424339398702) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1843423) (lf 8560226076996030562318) (lf 1843423) (lf 1843423))) (node (node (lf 5167751181) (lf 3490133) (lf 5167751181) (lf 5167751181)) (node (lf 11142112669538808283150) (lf 6715425574329711493144) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 99135164195684672269221896) (lf 1008911876090396736) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7449927719) (lf 135251071254566) (lf 7449927719) (lf 7449927719))) (node (node (lf 47830836387863) (lf 918823944382414872) (lf 47830836387863) (lf 47830836387863)) (node (lf 134702859460773) (lf 7379517370382741323804) (lf 134702859460773) (lf 134702859460773)) (node (lf 12322920488879407054862) (lf 107761266884616) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 17248919785) (lf 9002758795676143108132) (lf 17248919785) (lf 17248919785))) (node (node (lf 10551816850382935736334) (lf 774711505823563816) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 106115288719513) (lf 112155823800350) (lf 106115288719513) (lf 106115288719513)) (node (lf 6510288983) (lf 134149814779916) (lf 6510288983) (lf 6510288983)) (node (lf 208914457788476) (lf 9076770962947600744504) (lf 208914457788476) (lf 208914457788476)))) (node (node (node (lf 2617434119) (lf 3457327) (lf 2617434119) (lf 2617434119)) (node (lf 101716705222793) (lf 963882476215304259) (lf 101716705222793) (lf 101716705222793)) (node (lf 680003) (lf 7896071250339426730030) (lf 680003) (lf 680003)) (node (lf 141302345441489) (lf 134150351650836) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 3154370575) (lf 3408225) (lf 3154370575) (lf 3154370575)) (node (lf 8781505959783715618958) (lf 8265042148516679974936) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 128106595131529) (lf 9529679886) (lf 128106595131529) (lf 128106595131529)) (node (lf 15638257833) (lf 118759604551736) (lf 15638257833) (lf 15638257833))) (node (node (lf 1253401) (lf 810733699330375708) (lf 1253401) (lf 1253401)) (node (lf 65424633159703) (lf 963856087936303132) (lf 65424633159703) (lf 65424633159703)) (node (lf 15101206729) (lf 882802293115224072) (lf 15101206729) (lf 15101206729)) (node (lf 1990771) (lf 1153022670817132582) (lf 1990771) (lf 1990771))) (node (node (lf 88255274414891845003001860) (lf 878297596391964716) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 516139) (lf 8264925063722461151272) (lf 516139) (lf 516139)) (node (lf 119311441666201) (lf 9002893890470824935436) (lf 119311441666201) (lf 119311441666201)) (node (lf 3219847) (lf 9002983993249698086980) (lf 3219847) (lf 3219847)))) (node (node (node (lf 2751537159) (lf 3440961) (lf 2751537159) (lf 2751537159)) (node (lf 11745452171) (lf 8264843990133075312664) (lf 11745452171) (lf 11745452171)) (node (lf 1026930679425286276) (lf 7896071253637961613364) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1892547) (lf 114359276273686) (lf 1892547) (lf 1892547))) (node (node (lf 1543675923) (lf 3211631) (lf 1543675923) (lf 1543675923)) (node (lf 7717969971) (lf 963856087935860764) (lf 7717969971) (lf 7717969971)) (node (lf 1053954476615417994) (lf 15570526312) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 7315742797) (lf 118760544075846) (lf 7315742797) (lf 7315742797))) (node (node (lf 101715094462601) (lf 963856087936163868) (lf 101715094462601) (lf 101715094462601)) (node (lf 135801968320663) (lf 94563637493790) (lf 135801968320663) (lf 135801968320663)) (node (lf 65426915254343) (lf 8560172030501967134728) (lf 65426915254343) (lf 65426915254343)) (node (lf 16443654372) (lf 140750643134532) (lf 16443654372) (lf 16443654372))) (node (node (lf 30239724199943) (lf 878301994572759086) (lf 30239724199943) (lf 30239724199943)) (node (lf 4362575917) (lf 1008898681950863400) (lf 4362575917) (lf 4362575917)) (node (lf 1810643) (lf 107761669537806) (lf 1810643) (lf 1810643)) (node (lf 3440913) (lf 1153056759033544792) (lf 3440913) (lf 3440913)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3277077) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88859811120682653817520134) (lf 1008901984982138926) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 499765) (lf 7379481350381815316524) (lf 499765) (lf 499765)) (node (lf 1826971) (lf 129751902421006) (lf 1826971) (lf 1826971))) (node (node (lf 4899282953) (lf 3178821) (lf 4899282953) (lf 4899282953)) (node (lf 59927477723173) (lf 819738698689265688) (lf 59927477723173) (lf 59927477723173)) (node (lf 118210990497927) (lf 8265042163909842763828) (lf 118210990497927) (lf 118210990497927)) (node (lf 1990851) (lf 135249997512726) (lf 1990851) (lf 1990851))) (node (node (lf 12013723795) (lf 3424633) (lf 12013723795) (lf 12013723795)) (node (lf 16308953267) (lf 756690504942682140) (lf 16308953267) (lf 16308953267)) (node (lf 59928820162573) (lf 16510050422) (lf 59928820162573) (lf 59928820162573)) (node (lf 13429720636300764741676) (lf 17181491270) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 119309428007061) (lf 107213658325022) (lf 119309428007061) (lf 119309428007061)) (node (lf 9076653869361651826838) (lf 864786790262095902) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 103367511432038939215151174) (lf 1153030365385375752) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16443539636) (lf 972891880533196880) (lf 16443539636) (lf 16443539636)))) (node (node (node (lf 1089541) (lf 3359007) (lf 1089541) (lf 1089541)) (node (lf 22542605918217) (lf 1008913531129298998) (lf 22542605918217) (lf 22542605918217)) (node (lf 4228309023) (lf 864785692092792876) (lf 4228309023) (lf 4228309023)) (node (lf 15101304989) (lf 936845489046421518) (lf 15101304989) (lf 15101304989))) (node (node (lf 9597722763) (lf 3457357) (lf 9597722763) (lf 9597722763)) (node (lf 130304007577741) (lf 7084324427007554584600) (lf 130304007577741) (lf 130304007577741)) (node (lf 57729259986953) (lf 8265060179407863906358) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638241445) (lf 134151425392676) (lf 15638241445) (lf 15638241445))) (node (node (lf 99516339658901) (lf 89620398456856) (lf 99516339658901) (lf 99516339658901)) (node (lf 101716973740181) (lf 7527055294175667142684) (lf 101716973740181) (lf 101716973740181)) (node (lf 8707800064226900869260) (lf 8559928836122088685576) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16040911023) (lf 135255500439656) (lf 16040911023) (lf 16040911023))) (node (node (lf 10478164980977407000588) (lf 109964249595934) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 31339638497305) (lf 100061195714590) (lf 31339638497305) (lf 31339638497305)) (node (lf 9076798002144061571270) (lf 90169349013516) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 7852597337) (lf 8707746009480191049784) (lf 7852597337) (lf 7852597337)))) (node (node (node (lf 11074117765) (lf 3408169) (lf 11074117765) (lf 11074117765)) (node (lf 101716705222823) (lf 918844288233209928) (lf 101716705222823) (lf 101716705222823)) (node (lf 106115557171377) (lf 7896017207143898185774) (lf 106115557171377) (lf 106115557171377)) (node (lf 12986944728738600517712) (lf 1153055654555844622) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 112710479093893) (lf 3473751) (lf 112710479093893) (lf 112710479093893)) (node (lf 97318524510375) (lf 7084369463003828371480) (lf 97318524510375) (lf 97318524510375)) (node (lf 119311039013063) (lf 8265105225299742343240) (lf 119311039013063) (lf 119311039013063)) (node (lf 15638257831) (lf 13960085584) (lf 15638257831) (lf 15638257831))) (node (node (lf 118207768879251) (lf 1008889885857701912) (lf 118207768879251) (lf 118207768879251)) (node (lf 9002857885867424759956) (lf 7527136358968959959068) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 6510223437) (lf 129751499767816) (lf 6510223437) (lf 6510223437)) (node (lf 15906513073) (lf 1153022670682914852) (lf 15906513073) (lf 15906513073))) (node (node (lf 303139) (lf 819747502097350696) (lf 303139) (lf 303139)) (node (lf 106115288604825) (lf 1008923970718318622) (lf 106115288604825) (lf 106115288604825)) (node (lf 53332287332377) (lf 891809492638416908) (lf 53332287332377) (lf 53332287332377)) (node (lf 16577847487) (lf 9003083065844430651448) (lf 16577847487) (lf 16577847487)))) (node (node (node (lf 11208302727) (lf 3359031) (lf 11208302727) (lf 11208302727)) (node (lf 8560118009301034123428) (lf 123151745450051) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1613893) (lf 8265042160611307880494) (lf 1613893) (lf 1613893)) (node (lf 1153045214564909264) (lf 7305739396888977145876) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 11678113926) (lf 3539297) (lf 11678113926) (lf 11678113926)) (node (lf 106114751783081) (lf 1008889885857841176) (lf 106114751783081) (lf 106114751783081)) (node (lf 8560262142083443769540) (lf 11141341222) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1049465172316979368) (lf 135252279214136) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 48929945346057) (lf 864776894858919964) (lf 48929945346057) (lf 48929945346057)) (node (lf 101717107957927) (lf 819747494782369822) (lf 101717107957927) (lf 101717107957927)) (node (lf 1089988771729391762) (lf 1062946278210371592) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16443662515) (lf 936849889374634040) (lf 16443662515) (lf 16443662515))) (node (node (lf 125906229469349) (lf 878307491996762156) (lf 125906229469349) (lf 125906229469349)) (node (lf 1548467) (lf 8264961092519480180776) (lf 1548467) (lf 1548467)) (node (lf 119311374549144) (lf 9002983962463372509196) (lf 119311374549144) (lf 119311374549144)) (node (lf 3482023) (lf 1153035867104346182) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1335429) (lf 3277079) (lf 1335429) (lf 1335429)) (node (lf 100616656707719) (lf 864790095440904244) (lf 100616656707719) (lf 100616656707719)) (node (lf 12953559221) (lf 8264925065921484406828) (lf 12953559221) (lf 12953559221)) (node (lf 1810525) (lf 17181032462) (lf 1810525) (lf 1810525))) (node (node (lf 92919001325701) (lf 3293509) (lf 92919001325701) (lf 92919001325701)) (node (lf 11068532857727317475340) (lf 83568521101336) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 8486466154191170060422) (lf 963869282075836468) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7315726437) (lf 1153022669743390742) (lf 7315726437) (lf 7315726437))) (node (node (lf 29139004497941) (lf 3219847) (lf 29139004497941) (lf 29139004497941)) (node (lf 31339638579221) (lf 6641602571436743295004) (lf 31339638579221) (lf 31339638579221)) (node (lf 100344827939109294114947084) (lf 101166882185272) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15906676909) (lf 130855843250256) (lf 15906676909) (lf 15906676909))) (node (node (lf 972878684850667668) (lf 95662008287262) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 31339772813353) (lf 963865983540641822) (lf 31339772813353) (lf 31339772813353)) (node (lf 103367511432038939215052822) (lf 8560262102494514708488) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16577880279) (lf 140751448440912) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 4630585349) (lf 3490079) (lf 4630585349) (lf 4630585349)) (node (lf 57727112241161) (lf 918839888039215168) (lf 57727112241161) (lf 57727112241161)) (node (lf 1581247) (lf 8265042159511796252716) (lf 1581247) (lf 1581247)) (node (lf 6510338135) (lf 1098975075632054286) (lf 6510338135) (lf 6510338135))) (node (node (lf 13624270987) (lf 3408207) (lf 13624270987) (lf 13624270987)) (node (lf 8707655931444491223180) (lf 6641611576436974796824) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 57730333745221) (lf 900825484228100160) (lf 57730333745221) (lf 57730333745221)) (node (lf 16443547845) (lf 101166210285606) (lf 16443547845) (lf 16443547845))) (node (node (lf 702645114753925252) (lf 774708756306296856) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 103916265447589) (lf 6715425576528734748700) (lf 103916265447589) (lf 103916265447589)) (node (lf 7449747531) (lf 1153002877594271752) (lf 7449747531) (lf 7449747531)) (node (lf 16040960177) (lf 135255768875116) (lf 16040960177) (lf 16040960177))) (node (node (lf 103914386137229) (lf 10939432990) (lf 103914386137229) (lf 103914386137229)) (node (lf 4362543145) (lf 918839882200645662) (lf 4362543145) (lf 4362543145)) (node (lf 9076798002144061472918) (lf 107761535320076) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1693418338862825528) (lf 8560181064089500958776) (lf 1693418338862825528) (lf 1693418338862825528)))) (node (node (node (lf 13221798021) (lf 3375405) (lf 13221798021) (lf 13221798021)) (node (lf 128105521160359) (lf 963880277192015939) (lf 128105521160359) (lf 128105521160359)) (node (lf 1153027620231151800) (lf 7527091332868290822190) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1585320401323098192) (lf 11812372500) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 918828891447050372) (lf 3359067) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 131403519221927) (lf 7379562404179991855128) (lf 131403519221927) (lf 131403519221927)) (node (lf 119310502125705) (lf 1008923970718318676) (lf 119310502125705) (lf 119310502125705)) (node (lf 16577781959) (lf 15973351534) (lf 16577781959) (lf 16577781959))) (node (node (lf 118209782145171) (lf 107212852936732) (lf 118209782145171) (lf 118209782145171)) (node (lf 1499191) (lf 7527172387765978988572) (lf 1499191) (lf 1499191)) (node (lf 794705) (lf 17180983304) (lf 794705) (lf 794705)) (node (lf 17248690353) (lf 8781695104366632828964) (lf 17248690353) (lf 17248690353))) (node (node (lf 1368227) (lf 900812289283219496) (lf 1368227) (lf 1368227)) (node (lf 864792845495894168) (lf 7895981175048344272936) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 6510288969) (lf 1071953477733564428) (lf 6510288969) (lf 6510288969)) (node (lf 140753462083774) (lf 7674737355146901635140) (lf 140753462083774) (lf 140753462083774)))) (node (node (node (lf 13355835527) (lf 3391803) (lf 13355835527) (lf 13355835527)) (node (lf 8560118009301034107016) (lf 6198808653873847435288) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 97926681115941660810297348) (lf 1008901980485746734) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1892581) (lf 8707691946493453205524) (lf 1892581) (lf 1892581))) (node (node (lf 5435940873) (lf 3178857) (lf 5435940873) (lf 5435940873)) (node (lf 11879686313) (lf 783712100156686364) (lf 11879686313) (lf 11879686313)) (node (lf 8560262142083443769480) (lf 13153894427) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15906726091) (lf 118760409858116) (lf 15906726091) (lf 15906726091))) (node (node (lf 48932092846089) (lf 900827138327379996) (lf 48932092846089) (lf 48932092846089)) (node (lf 135802505339063) (lf 963862685005709342) (lf 135802505339063) (lf 135802505339063)) (node (lf 64327403610133) (lf 7674674271766769500168) (lf 64327403610133) (lf 64327403610133)) (node (lf 2007157) (lf 1098979475960266808) (lf 2007157) (lf 2007157))) (node (node (lf 6641602578041397330052) (lf 94568939421740) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1564843) (lf 8265006128515753967656) (lf 1564843) (lf 1564843)) (node (lf 761931) (lf 82472901722126) (lf 761931) (lf 761931)) (node (lf 3178761) (lf 8560262142076933308496) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1335431) (lf 3490073) (lf 1335431) (lf 1335431)) (node (lf 127005338427527) (lf 963869287243235380) (lf 127005338427527) (lf 127005338427527)) (node (lf 12685058205) (lf 7896017206044386557996) (lf 12685058205) (lf 12685058205)) (node (lf 6510321693) (lf 8560027918612425900046) (lf 6510321693) (lf 6510321693))) (node (node (lf 900803497552822404) (lf 3293511) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 97318390292621) (lf 6715371531134182948888) (lf 97318390292621) (lf 97318390292621)) (node (lf 48933166964805) (lf 7527136373262611120182) (lf 48933166964805) (lf 48933166964805)) (node (lf 7852630117) (lf 101166076067876) (lf 7852630117) (lf 7852630117))) (node (node (lf 83417800140907063963435012) (lf 3441021) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 64325255864357) (lf 7527046286976412385308) (lf 64325255864357) (lf 64325255864357)) (node (lf 112713566560397) (lf 792710509358055432) (lf 112713566560397) (lf 112713566560397)) (node (lf 1957999) (lf 127557845188696) (lf 1957999) (lf 1957999))) (node (node (lf 237595) (lf 100066497314846) (lf 237595) (lf 237595)) (node (lf 35737953558553) (lf 900818886352863262) (lf 35737953558553) (lf 35737953558553)) (node (lf 119311441748119) (lf 78074720927756) (lf 119311441748119) (lf 119311441748119)) (node (lf 16577650871) (lf 1108004267401068632) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 2483200005) (lf 3227941) (lf 2483200005) (lf 2483200005)) (node (lf 57728185999369) (lf 105558753960000) (lf 57728185999369) (lf 57728185999369)) (node (lf 1581121) (lf 963864884029325356) (lf 1581121) (lf 1581121)) (node (lf 6376054815) (lf 7674737325460087685134) (lf 6376054815) (lf 6376054815))) (node (node (lf 3020005381) (lf 3391829) (lf 3020005381) (lf 3020005381)) (node (lf 1433647) (lf 783709903683698712) (lf 1433647) (lf 1433647)) (node (lf 48933703852041) (lf 7896125303430559924288) (lf 48933703852041) (lf 48933703852041)) (node (lf 7449944167) (lf 127554489745446) (lf 7449944167) (lf 7449944167))) (node (node (lf 810733705035423876) (lf 878307490654584856) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 134702591025317) (lf 810733700471226396) (lf 134702591025317) (lf 134702591025317)) (node (lf 7449665551) (lf 91268592222216) (lf 7449665551) (lf 7449665551)) (node (lf 17248936145) (lf 135256305746036) (lf 17248936145) (lf 17248936145))) (node (node (lf 990895282651873428) (lf 117660831105054) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 101717107974313) (lf 918844280247222302) (lf 101717107974313) (lf 101717107974313)) (node (lf 48934106603593) (lf 127552744914956) (lf 48934106603593) (lf 48934106603593)) (node (lf 208914994790492) (lf 1153035866164822072) (lf 208914994790492) (lf 208914994790492)))) (node (node (node (lf 2617319431) (lf 3506477) (lf 2617319431) (lf 2617319431)) (node (lf 101716168319113) (lf 112161125466188) (lf 101716168319113) (lf 101716168319113)) (node (lf 565315) (lf 7379562416274619760686) (lf 565315) (lf 565315)) (node (lf 123709890961617) (lf 118757188632596) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 3154370575) (lf 3539291) (lf 3154370575) (lf 3154370575)) (node (lf 8781505959783715651750) (lf 8265006119719660945432) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 114912455598217) (lf 882790748511567884) (lf 114912455598217) (lf 114912455598217)) (node (lf 7047028777) (lf 107764488110136) (lf 7047028777) (lf 7047028777))) (node (node (lf 963870386017198226) (lf 783715955829489692) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 65424767508503) (lf 918820091528314908) (lf 65424767508503) (lf 65424767508503)) (node (lf 123709085556937) (lf 792724803009429512) (lf 123709085556937) (lf 123709085556937)) (node (lf 1153052362329948336) (lf 972874287676063782) (lf 1153052362329948336) (lf 1153052362329948336))) (node (node (lf 29140078370853) (lf 1008898686447255592) (lf 29140078370853) (lf 29140078370853)) (node (lf 499755) (lf 7527055300772736909352) (lf 499755) (lf 499755)) (node (lf 103971162662587912732344344) (lf 7674674273965792755724) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 17248821441) (lf 7969930296323065118788) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 7305658333200028598407) (lf 3350935) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11745468587) (lf 7379400274593406222360) (lf 11745468587) (lf 11745468587)) (node (lf 1026932878649893058) (lf 8264961099116549947444) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1876131) (lf 11812388886) (lf 1876131) (lf 1876131))) (node (node (lf 149538950201356) (lf 3244397) (lf 149538950201356) (lf 149538950201356)) (node (lf 1466419) (lf 900805692213149724) (lf 1466419) (lf 1466419)) (node (lf 15772262603) (lf 13959913552) (lf 15772262603) (lf 15772262603)) (node (lf 15772246187) (lf 135253084520516) (lf 15772246187) (lf 15772246187))) (node (node (lf 84122774184073) (lf 85767544659996) (lf 84122774184073) (lf 84122774184073)) (node (lf 135801968418983) (lf 819749693805658142) (lf 135801968418983) (lf 135801968418983)) (node (lf 102762974726248130400632852) (lf 7305793433487435923464) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 958517) (lf 936856486444400708) (lf 958517) (lf 958517))) (node (node (lf 8412526040113556504708) (lf 1008913530458210348) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 855787295240175770) (lf 918826688598081576) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 680011) (lf 91268994875406) (lf 680011) (lf 680011)) (node (lf 3358987) (lf 1153049062452035672) (lf 3358987) (lf 3358987))))) (node (node (node (node (lf 1597579) (lf 3440925) (lf 1597579) (lf 1597579)) (node (lf 8486322021408760414342) (lf 864791194952532022) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 4362592311) (lf 819749695819005996) (lf 4362592311) (lf 4362592311)) (node (lf 761933) (lf 8560036925811680657422) (lf 761933) (lf 761933))) (node (node (lf 900812294652502148) (lf 3539273) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 103915728511141) (lf 756688305919426584) (lf 103915728511141) (lf 103915728511141)) (node (lf 57729796874311) (lf 900819986669961270) (lf 57729796874311) (lf 57729796874311)) (node (lf 7852564517) (lf 118758262374436) (lf 7852564517) (lf 7852564517))) (node (node (lf 86321931657363) (lf 3383707) (lf 86321931657363) (lf 86321931657363)) (node (lf 93091568025198314593337380) (lf 6641611578635998052380) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 114912724033677) (lf 6051171642093026263048) (lf 114912724033677) (lf 114912724033677)) (node (lf 1958119) (lf 135254426697816) (lf 1958119) (lf 1958119))) (node (node (lf 1269907) (lf 105557613084702) (lf 1269907) (lf 1269907)) (node (lf 3825655833) (lf 1008905279020367902) (lf 3825655833) (lf 3825655833)) (node (lf 119311441649815) (lf 792714907673067532) (lf 119311441649815) (lf 119311441649815)) (node (lf 7986913337) (lf 140753864360052) (lf 7986913337) (lf 7986913337)))) (node (node (node (lf 10000343173) (lf 3211559) (lf 10000343173) (lf 10000343173)) (node (lf 97318121824421) (lf 1008911880586788928) (lf 97318121824421) (lf 97318121824421)) (node (lf 175926223028284) (lf 7084360467899201519662) (lf 175926223028284) (lf 175926223028284)) (node (lf 1827031) (lf 9002947934765865107470) (lf 1827031) (lf 1827031))) (node (node (lf 42334217805837) (lf 3539285) (lf 42334217805837) (lf 42334217805837)) (node (lf 11142328850567594852390) (lf 7084360455804573614104) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 114912455614661) (lf 8265105220901695832128) (lf 114912455614661) (lf 114912455614661)) (node (lf 7986798631) (lf 17181229094) (lf 7986798631) (lf 7986798631))) (node (node (lf 47832447000599) (lf 918817891968114712) (lf 47832447000599) (lf 47832447000599)) (node (lf 134702859460757) (lf 7527091322972686172188) (lf 134702859460757) (lf 134702859460757)) (node (lf 12322920488879407022094) (lf 108860778528776) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 15906709713) (lf 1153012775078117412) (lf 15906709713) (lf 15906709713))) (node (node (lf 10551960965571011592206) (lf 878296496611885096) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 101717107875993) (lf 963882476215304222) (lf 101717107875993) (lf 101717107875993)) (node (lf 53332287348761) (lf 135249326424076) (lf 53332287348761) (lf 53332287348761)) (node (lf 1711431637323710524) (lf 1153040264211398712) (lf 1711431637323710524) (lf 1711431637323710524)))) (node (node (node (lf 4764917767) (lf 3506479) (lf 4764917767) (lf 4764917767)) (node (lf 128105521225897) (lf 1008918473160097859) (lf 128105521225897) (lf 128105521225897)) (node (lf 1614019) (lf 8265006131814288850990) (lf 1614019) (lf 1614019)) (node (lf 9445746397716005191888) (lf 135249863294996) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 95667109314694) (lf 3440993) (lf 95667109314694) (lf 95667109314694)) (node (lf 8781505959233624260750) (lf 918817892505059352) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 128107668971721) (lf 10403037198) (lf 128107668971721) (lf 128107668971721)) (node (lf 15638241481) (lf 127555697705016) (lf 15638241481) (lf 15638241481))) (node (node (lf 13745439023113) (lf 819744752848519196) (lf 13745439023113) (lf 13745439023113)) (node (lf 93696104730989123407855654) (lf 1008892084881096732) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 123159329734856) (lf 891809492369981448) (lf 123159329734856) (lf 123159329734856)) (node (lf 7986913395) (lf 9003056034351061729318) (lf 7986913395) (lf 7986913395))) (node (node (lf 88255274414894044026257412) (lf 810742501865848876) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 516123) (lf 6715425583125804515368) (lf 516123) (lf 516123)) (node (lf 123709622395033) (lf 1153029266142167052) (lf 123709622395033) (lf 123709622395033)) (node (lf 3293443) (lf 1153040265016705092) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4899020807) (lf 3473729) (lf 4899020807) (lf 4899020807)) (node (lf 15772016811) (lf 756688302966554648) (lf 15772016811) (lf 15772016811)) (node (lf 1026932878448541828) (lf 8265006135112823734324) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1892515) (lf 118757322850326) (lf 1892515) (lf 1892515))) (node (node (lf 3422724115) (lf 3285391) (lf 3422724115) (lf 3422724115)) (node (lf 12282405043) (lf 1008892084880654364) (lf 12282405043) (lf 12282405043)) (node (lf 1679437) (lf 15838961772) (lf 1679437) (lf 1679437)) (node (lf 7315742765) (lf 127556637229126) (lf 7315742765) (lf 7315742765))) (node (node (lf 119307280507017) (lf 963877533110681628) (lf 119307280507017) (lf 119307280507017)) (node (lf 7010591510958326464662) (lf 963864884028997662) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 48934106488855) (lf 1153029265873731592) (lf 48934106488855) (lf 48934106488855)) (node (lf 134706416615604) (lf 936857585956028486) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 56628540203047) (lf 864786796906020910) (lf 56628540203047) (lf 56628540203047)) (node (lf 4362575901) (lf 8265105207707556298792) (lf 4362575901) (lf 4362575901)) (node (lf 1810635) (lf 108861181181966) (lf 1810635) (lf 1810635)) (node (lf 3457297) (lf 9076897090125446414440) (lf 3457297) (lf 3457297)))))))
set_option maxRecDepth 524288 in
private def p31316 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x76e0e380330512076a892c10102651bb63768714a247029c06f5121814e033a88fc7d508a144760e782218da20882288c42d0a21446e2089119885e1142334c3e907de0bb617684508ccf19a42fd866690d72424435511788be1abc23f41b9833a06e288ac0a70199444e0d0819d0199092e05380e081cf039c125511183a209e4012435586aa081a7fcc42d08953f2600b868a9f7b3f243d487a71f793f267e487ad1ff1443e22c80610909443617f83f69f731e7c3ce8fb8a217073c366868aa213018c0564835906a441e48787f0a20b20f44774891912224343f75103802a006c07051018eea382a87fc57321fb245c45cc909117143ee3cd8ed2a1f3117c26d804308f943de0e380330d2a077a87ac3e310f2247c43650f3884210ea878c3ff0879241e48b87b10fcb1f9448350ef88021ee2876c6150f6d11b622b846c9b4700cc01d8da2a1d7243444850e99d2a3b2c1148eaca1cf071c0ed50e580ca025a871c4070f71438622b8693095611b286fc3150d2a00dc0ee40ad84ee02b406f50dd820204ba069c4f50c26142a068c0d10016034a86dc55301ed43068608648a1b318fc3cb87cca1af1f2c1b982dca1ab0664213813b0381434e0cc842901ba070a861c4212185434620587050f79433620086150c5e432632590c1887e42fe47188e5110142ce31e90b28a2309dc17182da8a1b14342f78510a1671f5c832c42f0f9d3e6e31b8199027a06fc7cbc58b08ab23144154137832e19242b781a8826304c4006813688a7073402086b1066e095c0fa409f88aa0f94229409d813e002404e4e7580ca02723eec04d08f11f6e00387dd0fb51bce37984fc891701cc245481585c64192248c9091029122e23085a50d9e1242125cf911ed61e947cd40e781ce3da43d18f9681cf1eb43d08f7080ff10d43e8407b8d4a11da028c05500ae0164029805100f637fc73d8ec51d620b340e790cd1dfe01fc3688f050f463b641238371043101fe8668eff039e43041108ed906fa1e8c782407d8d2a076a03dc05500ae014c028807b1bde39d473b82cd01cd01ee078805700a6014403d8ec71c023acc16686d3219a42448608f0b06fa3b6c3d18f1280f701f403d807f00ae014c02890bf09161b4c85990c10496039c86690c91c09092e36990c121660b3412590c99c061eb46fd50c1839e4342859c461216542fe2308ead0da642fa125c1cf0da60b3470284c90496430486450d1848e0dc410f50c1a182087a404c4330f951f863f08808a19f167424750cd839e1b1c125821c85a702b416980dea1970c1c1fb50c988c21324362848ea18f0bfc1c050c5809a04ca861c401087d43060a68a9a8917014424590c11d69122e230848aa183014485b8eb708c2430c24886cf2181430e02890b71d6e1694860c7a11d7942fe85b90af09223b2c26385a51d921e847694805921e201247dc8ef121a23ea85ec6b3009e11ea447c8d9111d42ee4878834a1731d8c3cc448b8b3e131c24550b7899242d636290aea167167c263848e9077040c1fb47e38fc620ea058c1a101610b2e16582c707ed02be05780e0a163118424550af88c21232854c6cb0da60b5a84ec46121511fae418864b0fd6239a413d09d104d42b629d90ab8fce20b2854c6d30919429e368821ea14b073c11050a3820e054a850c10102a5427e2ab8660a02f189c80b509d923e236a84dc27705b54266367909788c2124284ad0870c95424e23086d3092142160ce9084a123073c3698220a107067484148ad923e22b2481c11b111a201e47f880691ef240c47b508f8ec61df2846c90f1111422e369821ea11323dc481888a9183247c46048b1903a23723f3c7e71161214648a8850a10f244c46e48c991ca2322462c7e5118942163149083882606e2840c88f11b220e2466c889121e233280cc629203141fe4328909103d41f6444890f11e141ee0d080e0a0f31ddc20387baa0c70b9c831507790ca242448b507584ee0b5a839d0730f4e1ea476e50739dbe1eac78b50719dca3c743d68f24a0df0ea40eb8e96a0db208c48d506b81661bec82d5069810634e2833c91320a54196208844aa0a710148295063878e112a830c3c32039417e06381b8a0bb07440e983f6a0b709dc15850598f3a1e6c78b505784523aa282ac0630132002c07047ed8fda219c1b050538c461ddc3dd50518fce1ffc07b504f90f6207648a881c900340dc21d47e98fd22002826c3cb1d81412e0f084150555412643d8863922a218a823c46308ca1832822c5b90ac615da821c5630b154106192903ca07f0bfc81ec277082a0fda81dc1970c4606a281cc3a50eee10ec3dc9037922621ea81ac417024e06da819c1b9036a105c09950318842107c626502f8c461eea816c3b10b863b72815c6af08f940a6419883d921a20f2813c0d71bf10396072801301cd220e3f5888290c31fac430485d9202217242cc91f10b14096080802492272454489502390f2408648f8826905f2394417501f87824076207844aa03710541565019833a032480bc4190371405621083ff032e10fc05c88810356208e3f48822a027065c05c81ab202303dc807c81d122a1fea221c6310c9506de0ce81b68883110c1e98440a01b065c30b83ff0351402e0cc863308460702327c4f70a45193632785ed0c9940261cb841f0881401e37c83f50c19) (ReplayFast.packedGroup 6 0x46ac36584cf1d351b2e74f91c11e923a748d585b308ce139c03485351e9e425c3d086cf0d963d4a7a4c5b32356473c2738f4900d21e8484c8f4aa39f46ac2628e9aa39b10cc1fb517580ba45d28e5c4491d55472620c81baa38f00f404a51c58d96425a7a7c535212e1b2c7a751c382da3a7a819c035206547062998e9ca37f04fc24251bd87ca0e228ddc0430d4a11ea8dcc6c30dcd46de20981b6a35737d489e91ab1d3946ce31481b4a35f09240338914a35714cc74d513d80d242c227cc4f90161435e6fa80ed1b4d41f64789192a0e741f48c9507190f210f2237d1930d2600e4478908d08dd2b6e2de85d315b5417e81081c0912f225c8b350338a0a4382809ce9f0f5a3a827dcc7d7013d247e31381b4922b0b3c366821c921b1b4c247490982c6243209bc617026d087e123821e920310cc86b48ed833a40ca475c40920252396205913c91c741cc83848d988be46ca46bc03d235d235603191ae91a71e6c7dc407d838e01f2069c54701a506a60cb81a8837b06640de41c38332070a468c62920bd077e0e381de83bb071c0ee41ab832e06aa0d6c197035906960cb81a4834f065c0d3446b88ae11aa238c45708e107160cc81c4838306640e041bf833206fa100c1c90401121622c8484840b072410242038392080a442c4af235520c64428830904b22144124819910a2062401c885100521c64728870917b239447148a991ca22f243bc8e51151205e472881684eb21dc13a400791b2001a453c901114d2276480889c9093240442447ff92021ffa432c90910c921be48a886e8fbf24543ef48a3922a228a439c91f10e5029648f80a490cf247c433466d91da19b2467c8eb0cd917e646b85f890eb234c2fc4873919e17e2438c8d50bf121be46885f887c721d41f1484d90e20f8a3fbc87307c51f7e43783e284eb213413a40a58fee0292003c7df000d13960c484e4a2cf01848b3438788c20e1a1a6c461069944de0e6913683b71a6c0ed4da3806e368a379c4630de546d631c90d2a1bf08cc86f47dd88be1f7240ac42d102901ee22f807a85a701b41695017833a405a085c19f02150a060e88280843b073c10e421b839e086a27ec46309f906ce0ce81b2836b06740da41bb833a06ea0fbc1cd03ed07d60e681f483e307340f841f3839a07ca10cc1cf043111e622f847888ff117c23f448f88c2123a184c1d30611159e232856683df07340f7502f881a40ba23dc45f08f511de22f847686fb01c41be51898d9e462286cc43321b1424603a9090a17b117c85e51b38a3e11ea8d8c3f307de0e0273ac2491ce9457e19683f6856b04048af42af855e0fa415a51af84ba02528d6c069212d455e2579156a35700e48ab51a98d9642ba8d3c4cf213b01a484e490f8d56243a81fc431207d210e43b8842a2eb08b48ba51a58bfa169a1b3c36707ed441688286d8a34702548d0c00b01c5429e8b0815886fb073c1be90a6a2b7456c36c47db8fb6224a8cfc373079d46760e783730da2086a10fc1cf043e08741b382caa28318a48a05127839e449a8a6c6cf2299466e46e88b7922a22da8abc4570d26455a8ccc2472115463622c918ca12701d48495197820a18328cac1c905760812237c45708dd081e0e48206a2eb072435d9174a3271a4c36c5191848e0dc41e7422180e2073c1be8220a117073c845518f805605ac044518d8afe1212845c371211545ae0379096a24f1b448b547f5a24e1fd28c5c0fd02c6050a8c2c1832309462623080730b4a123a8c3c6c5091b1184034848c86eb06041ba5185807e026a8c1c7d3230318f4332486d923e21b41f1511f885e447a8bfc415069545f60c2803f012d45ee23086c509a212328bcc1cf211511f622f847ca2ef1f5404f490d807215b407e846f0286221c405c90d101545d61a98206921f117c024890e86eb16841ba8156a2e70cc419383f686df1ba4383436986d20dbc8b0515d81fa050a867c2b701c5225e8ae8896921f148423d44cd88c21b0c26690ce86f718fc3e7437786ee0dec1fb48e9921e23a43365171839e087a8b7c6c509861a9437346bf815206bc1fb43558392015c35f8354a2db10d41fb516b86e6087a8b4c457005e11ba883c81d105122268838888a2cf07243608206a2cb06248b1c25d013940ae0048019205523d63fa887711ea1b628b0c2a5052e0fda8afc3390265457646c88408b370a9c29080ce8b2f166c2cb860ca2b743ac47745af8d021df22d6c5ad0c0616ba8acc0752139455e2b6846ea1f31abc87c515588be40aa3f9c8d90fe50e1e3678069091d0e161c283ed070d454e01e9120a2a31a8c37350df838e437a8a7c77d06061e0247fc42f20c112262308488901f23fc40744e584c6139404e434d80de12321a4c34d07ce0d22845c075211545362ce8488a29710042058c10a29310cc3e64159807a025400980ce82af056400a8156a28f451c8a48ea104623b7a8a4c235046e3a5a8a3cd451a7608cc69a51459e723aac18d8e609a5734ac6a5831b1a69450e0e6804703dd1e1e211863321811e063c386730f01450600d80c3206544fe2ab86250a5944f630f80bd21a21c14148913b923221564808854a27309cc16151378d6607da89ac0a7019544ce3b1877ea2630dbc1b483f6a25f10c41bf512d82020552895c7d30ccd44a6401850d110a22aa893c87711e9)) (q (ReplayFast.packedGroup 6 0x6fa920c6d300ea490219bc33703e1082e105820d212d02fe05f81aaa6d708241df826ca6d31c24386868aa6cf185c94042dd86820b729b2c27d05b54d8e22f84630a454d86309850ea6bf185c9a348c78fce231a9aec617268e22c4324535b8a9e18c430b93471162192a9acc0d90a9e070c9abc8270c994d5607b93539006239a9a8c08701f54d3e357922708fa4d3606381baa697070c149c8270c910a3e14983d7051d4d261749342a68f102405c81aaa68b3f646c5849b1fc94d0e10482d8a683187c93192dea67f049c1a4530790ca4c2a16ec6b103ed0b6616e83ef05b14a2e20b9306a1a3184c94590d0a67b1f4c99dc72326654ce63e98662a66f189c8c15335804a1a1427e53138f2e4c4a8d8c20923620b5a84ec385213a16b2999c4350f9d4cc64899276a65f189c81a532d821a247a995c0d925614ca631d85db0cc14c9e21787d7262d4bee17c839325f54c9642c82bca5b74b6c14553238d6207ca990c6d104354c7e05981b2a63b185483c531b84e62392974c3c725d14c661799176a0c710b483152b38c4e104c0db842f0fae18f4959844ea62f103c1e1844ea62b01b410c52d5a5aa245a989c14d07054c4631e8662a61f219418f530d8c7e4192985c40303ae0ea4191530981660a2a983c12703654c1635681f290c30b0c430853ca537043494d5303820a1da63b48566a6030dc403890a0a5ff189c20990b3223e1cec8c152fd8e2e42ca8c0c7d723014bee06e92b0a5f34bd416152f78d5a07c297ac82f10bd4bce0fd82bca5e341dc18f52ef81b638d2976c55b0c4a460a975c3e1063d438e3bb90e2a5d30bcc04f52e78c22171432252e5885a0bac22852e38b9a1ec2970c5c50aed4b7e382861f0f7d4b7630f90d0a5b72194429450f89ea143a96cc5630b72162a96bd27f10f54b5645c8576a5a7084c8974007800e233a968c7910f2a4b3e387870b0d154b361d090f2a3a710ac8e952cb923a49da964c6d50ea54b1e17892c5885e112a961c1e106854b063028528a57f1aac23e52bd90e2246a95dc8010f754ae63bd92a2a4df186c3d8926f0f754ade81b87bca56b189c80b81b7008a030408f8024a567061c33152a3880e4a8a958c4270c6e05043c681c506c24abe435882aa55b176c33352ab8d9a086a954c723086a0b5c03682da915322a448552a7904a22fa952c6ad03e94a8e1908865122e1eea950c41105e2114294fc127068d4a760f08344a5371dbc1a3529983f60d7a94bc10d036d4a5631d85db0cc54a4e3ba877719054a460728e30a51f1044946c2f1223d4a2e48d88bd0c8943b648990eca513186c83c528786721e02942d0ab0a794a0e2de864c8d9f1b3c2445281821e06a293fc91320f149f61a583f3055949ee21787d708a149e630d87750f7549de3ba902ea4eb10bc2275273917215ca938c627236d49b6936850a91671b1c10d486190c222ca937c7e5122d49b64538820a4d71b3c246526990ee246a933c6b103e1499627e860ca4c72464453850e90272074409501d88560ed480e5261809607ba92fc6a703e149763139082a4b701cc858525988560ef422750db817a035c0e190db24af1ffc416525582ee44b2929c045026a06740d8860ca04b01ac81252518d820812927c103061149360288088a4971aec02b91d9040e0be421287f7858621743fb52498d2a1b628c7c63d0f99455e03791a8911300ac8c7888922ad491e18581dca48b011c0f952298d6648a2921c24503e91d9e3b38308a4831acc02791faa47f087481f9170a47b012c358834103e948ee4618586a473012423c52378d66013c23f523581561bca919c28107ed1bd614a86f5050148c60178088a45f1a043388782a45b167c260890ca457094c19b81f4a453013c23e45998a26146c2c9c5990b26183246cc2cd2245135635284d511b1489e026915491b3012446c51fd848a47f2912c33503e9488618b9220a16b01cc85a52238d4211b2264c6c50991488634f81dc89ef13dc37c521f85fe0e0a90ec6c50699486e03a821e899313241a65219853e087c33781f503e60c9414a82cb07ee0dac10c429f853e0cbc0f752178da6087290ac29507ed026e033809aa1cb05fc87251eba3d611b2867c063014e433a909c039062a07721a9c05d06a6081a908c6b103e9483e17f8431070548362fd85aaa41719bc85752098cde07ca903c41520b548160a3810aa407051488852018d4e07ca8ffc6030cc147ae84691eaa3fb1b1c35391fba2e208740fa903f03e547e635981f4a3ef0fbc15851f58d6607ca8f9c2a103e547c6032817d01291f6e22c87db231947be02081eea3db42ec8f5c8f10db147a685d839303b9479e03382490129479685d81dca3c701a42688098a2f701a48bd51e18086137404c51df824e477620b91db8c5206da8a9c03b0d2a1b64478908d217611b487384ff0506454a8ecc6bb045e0812434c7f10fde42ec41e81dd21ce08141038403062209cc21287df10d20d82296c057045e463a293c5270bfe14b2867c6c100c220f48678204a3af1c443aa51d58d9a4292839d0732065463602f918ca3a70ef422546f1853a1bc47a951d190aa1fda8e7c649238321bc46e51ab85fe0d0a870c27f0d15426637a8f5381520a02365c6cb1d293d3e31491b68d9737d43658f4b8e963aaa365d1c10d953d2628190e08d97) (ReplayFast.packedGroup 6 0x512e072843504ee4104954824aa8931cac3919436a86b0c0c1fb5433a86a50caa23ce051c1a1e84701544590f6244c43c90210bba4f245e28ca9199e510e0a081bca88319cc3378798a87f4fb41a5543586ca50d43a5943781ca50b47075435a86a0bbc1b28401082a0e2c072942d286e1d44220887910f621fc81089130ffe4f24a1c90f70f8a10cc1e78e051c1a1e843cd8e03205e1eec0c3860f036e2d7aa1ec549199543de1418e091c0a38047038cdf0dd21a3c90a8df5046a03cc28390f70e0e50ee47b8836a8732f748da8b70a86f0d94a1680e50e9e383aa1ac36505a31ce4a1682d11c1d50ce1b2943181ca50be6fc942d81b603645c8542b8fa23b4c2fd879b205e3b443dd83390c3e06dc5ad542997222aec62a8423273b18e49c590d486cb105421a872305ca09dc83a92a9055a0c941b2939d2079509e27a80db0a9218d429e5215882a0c9490a54258efa3ce2a11cd3928423ab28d6c4f1235a139aa10c0670431507e0768dd2a08309dc20a8ceb20820aaa15fc3e1057d507606c941b8c72070aa09c32507ed501e20a8629019206ec19a82aea80b0c94159540398fe1004a02940718fe500c48e888308820ebc1d8941317c62b14372809305d209b2a01cc7f0802500aa0cc7910d15505e372826aa82b036c2a480f8a8270ebc1cc8c7704122f8aa08c209012609b2a07c0bd281b152428753eb8e0a4faaa05c8830879501663f838b0802501422054098e461b941748754a80f3124861940590f6244ca01d2791921500631b81c2a7ff21ec9fec81d27890ac620c80c905614fee06b813b03794fe639284f6a7ef03640e153f588024b74472891d07ba220c21f51f3808e47ca9f9c1410c6e07029e7c41503c20bbc9e7834aa7e3188c9a353ef88e61ad29f6c3f305654fae05e829090ef21dc42b53e98586216443c53e7824e105c0dd53d185de4f429f2c417036d4f4604981e104dd4f1e20a82e503d609dc15653af867206da86dc42921b548661209218a71f1aec9c753598c624d6299ac46326694dde02b9376a6e300cc9b852e18c224b82444c4af1111486e369921aa283002c8a0534f8d5e4d3a9b6c62f27a14d8634f93aea62710cc989529f8a8e4d8294ec63726d94a0620b929ea49b10149404adb805249322cdc415253914b625d852c84eb01242cd419b8b9e2b6a052c19b0149072e0e58274a603102405f5251881a4f1a46cc06d11b1488e01d922280c3018492843378d620cda96fc179260149560329254a487102c96f522d8d4e490a14fc253053d4536039922ca07311848a64fbd880240e2468cfbd0f361e8c3d08fba8ecf067446842a98d5a0aa2196c32d0ecd4ed635793b4a3eb013c8fa51bb89ba46ea486c075121944de0279136a5d74bac14540bf8c4202fa94dc40d0c46207448981a9253640ba9f1c61b022210340d453e1841244ba8a4c63d22914f7e312855b0cbd4f761fe8438a69f11dc314934ea78b18849e252b588324ad2390c06305b10836106868b060640f2106c20d0e4241d29edc7d520c94f6631786170c914f5e1d884409f2f3e5c0e053d58386495c07c53d38c6e04f40e053d18b6a410a9e7c3f307ce078415653c9880249e29e3c62303554f0e217843518ae2eb49e18cb3236a20a440e93c90c1e189c31293c6a79310bc9e18cb30fa610bc5d6843518ae46d441687ff278632cc31e80d707ca19942a192ed195a4f2407b53cd80da44729e4c0b3017606e45a253c3a79210bc5d6841d086a315c06b8633038620b43ff864107ca03949e1854f2796157c70053cb8c5206e29e4c42f175a107421a8c5701ae18cc0e1902111b62d1430b854f0c954f1e5a28cad081a4f1605d81aaa78702cc659854f01ed4f0621a87230f954efe31c87cd0f92107438b928503854ef61f0841f08720d4415e53bb80ce092404c53b9808209549cd42a9808e0aa40fb43658482449a1b1c36507b60d8a9dbc6e90e351d9e0818766a3b3015c8ec53b5809a11fa8c3c4dd230d4ece7098e1b044e348a663c5c3198d4ec666a80eb19bd4ebe18d81dca7071aac9c153ad801242ba882d105040933ee6788cfb092e33d29d5c0970132062413350e780761a848734fc980323f22909c6a12425050e419880b02854ea6349846ca6f71e5c2d84d11897e4dea687cd11046e343a9cfc047273d4e9e025939aa74b33b411b8cfca74705340c753a182ee02529cfc6ad055207ca9cec6070fa14e6e1519304a4571ac4915539992ae02e44ed4835906a437a9c2c6af27090fae1fa83eb033a068406680d1008e0ab29cbc03d01310b4616880e4a72b182c0ce86010342034406580490a4503a616680e8a0e71af4255822920e54e4e1b88218a723177c2ed8488a71f1a3c11786d881d3068403680e8a71b188c20687bca717408c21e521780ea485a9c4cceb27121d141f8c3f10c0e1f3a9c4c72b1a154e1e2848c08a2af13148ab538589a611da16ec04b05b94e0e269851d08ed4e063408714890b0164242537f868204d29bec45f08c213b29bdc6ab0a3a11ea9bcc4ab20e54dde115816f01111f8e33c87148cdb1f8c3365371a6e2076a9bac4c723514dce81481daa6e320e43f9924ca6df18cc9a5515d8af60d3c02a815f22b9344e363821c8feb1fd48c94cd9884610f266bccd90a0e140c66b4cd999b21424689536d827a))) (q (q (ReplayFast.packedGroup 6 0x2fc65c855908ea50243aa86df0db60b245a693f1104a2474a3242c9948618a48ef82c886b740840e142c9882e10d41e782ff0592438403f8603275e1db205fc723086a102c30f8705017a33fc3de89191236229c41180bf169a105c1ad94090eaa1b6c4728271221a0b421adc5430a1d0206a0183650716020437d835b200e1d1c3a082f5076e0f1412e942b19ba42e60ce84170c5206e428c852109d613c42c985e4a00f0d6ca18460b8c5206ea261c81d27e10d6e200838b0e460d6c2ac84c30e8a1d041749333278217ec31f87c3200e51b421c887b103a244c30550078e821d141c583731d7e3ca4a358229045e3aac9dc8d4e8f87105c8ef81b90a420f3c2f287952359130e3868723086a10041c584c30e7a1b9436d9333278251bc16885fb0c7e51b421c83cf07e60fa485c887b103a244c305812703764e7c1a544c38ab21c8c38686fb0eb2130c3e14cdd880251b421e887910f6408448987bd0bda188ca3b8b428f8710041c5844110f6244c3de862328f91bde3ca941889871bec67584350c52477c37b83b709850c9e20b905d064e04ac09183f704fa0092261c41708020e2ca36843d036e06e443d84c3064e02cc42883f704e20a4237bcceb08020e2c220887b12261ee41e786010f86411c1644601a1f63b2a1adc38b0df61004220887b12261ef430d835a8b471fa4440435b99964b7461c42d185ae23f416d42c9882e067417f90a681031004a0183650716020416482f5076e50f421c887b103a244c30586010ab210041c582f5076e50f421c887b1226091c12e83c50dca0b443a885a30f8a0394a1694291c1237dc66e8e0d27920ae43ef835b1951168e314841708ea06dca169141064e0fdc14086f70b461f0c31f85e501ca511a2d1c6790d021f4480387990b2a168c277460187160bd41db942a85930e2c39182e928f21d3c3a5844110f6207448982c9079e18048ef860b89864fc4a3e4601871650aa164c38b088221ec489881d059201cc30085fb0c0a14a4059925128f9180623a83b905fe10d403f919f0f2a1e441c483e9065e0ccc16f93f927de3f24070801d003e1a2a23ac6010c164e5429443898f2a1e5c21a83f704fa0e24293845f08e6429a1c4c0cb001211d401e909709d501ce17f819d082e0b2c21a819d05fe105c1fb827d0c524d8c82e83b90ece06dc19c833502464fbc01290a700fe0e2431f91f100e6179427750a7886a1e543c890e085930e2c71e9459086a067417f841707ee09f416482cb0772513403f87970bca429c0d9833528f651fc07690d71b6e08a46d4547f9e163a741148eb2a8f737dc6fa82291c09429e85380cf009213c2a3cc2e90e4610041c59333278217ec302863f28f251b41e7843910f62074489947b0ab2148c3a8852923ea1b6c05990b90f324944181947d082e049c1a5547da7922d7aa3dc38b0e464ccc2fd903528b151e621a87232666181c30285fb27820bfc3ca83730f2251e42ac93630a461d4429486a508ea43841f48417226a0b7a870d05d21c20fdaa3cc38b289a5162a3bca7d21aa2bfaa3ac2f707e60d7c0fc82dea8e703645d5546d8846107c5d5544d8c0e17ec20b81b703720c9c02283f704fa033a040c081286150f6210944c8103500c1b2838b01020edca0485592857130c9fa844119964fde43d89132791130e2008c211872107c40093c881030204a01411d88464fda040c723086a0adc1b2838b1daa130c1e780810eaa1b5436d811d23be51ac763844110fe2124a158df905b203bc0fc823aa8573b1c76788fd05ae09f429880e100de3b1247ec06d22e10476763844110f6244c9e4943c810305742a185590e9238f4a2c81a32516049c7668ecf1d9611040598e4f0dd21adc43d887f0e36244c3ff88fd01f6201404093c90239130e76a8723086a0e2ca1586df0db61d2426183730f2250bea3682d8898710d403f85fb0c0a3b3c2619459285e105c0dc81b726ca011406744c39d8e148c26194718a623b12a17d459082e06e40db8045224150ae1dc8723086a10041c587550ab250bca2c80d5082e0b64765844106e621ec489942aa8df10d448083730f2251b616b827d04fe3f24070546b97a22c2ca34d3f128cf413c22054598802110443d881d28b22d6c9f88c34a8b3244c40e92dd278a2c72a17c5430ab238f4220887f0ffe03e40418aad27ea2b8a71ecbd127ea2fea1b2d42f06ca1c4465c945905461d1c3a082e505de38f45f754639b524a2c05d8b4c9c7b2ed462f80d7085203942a486391c7a4f5411a8e9ca8c337e45f78c5f193a4c54a2dc1fb1d595166a258bb528af03646fc4365a85e515c1778bef06ca317c06d9459176a039421491b5105220b448987ff10ba516ca30874b28c610cc64e81fb057a0f5ca32d2791979518e5da91b5105a1ffc06d90f6a8c30d9462f80e528bf036c707545d83f637daa2dcc5f01b60bbc5f785430ab203dc07c8cb9016602ec0418b4d25162b5aa2cc36518be036c1778bef082a1c5c5da80e5085246d4416885d05860b1413881fb193a0bfc2198cdf07ed515ea1794569c4b1424712545786ca317c06d943381ca37e2a17d433285e1d141729436a8ab11fc27854539bea381411a82291a3a50846fb54519b563b1c0768df8a89f02b4891904aa89b107c62a544981e236aaa17d449289650bc84dc4352135) (ReplayFast.packedGroup 6 0x511694c83e10579475e2ac91d6a85707b4a0180730c0250b407287af1bf550363b787baa7f318a4a1553d185661d141555323882a1c3c0f582b28c0318049d78401285a03949e893f91bf637e417a843f0dca21ec70289130f524c8a9fcd3af08660bfc200819d082e049c94083f706861dbc13881d5087e21e443d902110a2244c3dd860f0bda06ec9849418a7a31804072942d05fe10549e88dfb075e3d8c5859439253620a29f7cf711bf14f4620a843305fe049c9ced281068607840f5877d0cf61e441c0838300e20872992c421218609cc99288788c03180421982ff285a03946fd8e0928623dc417a91fd8dca38148fe87970bca1eb470151fd8f4638327b8ccdf050610548b083f71b2e0a6414a8e070686467c6fa86e90d3600cc0ef883711ee1c1c27f8509276a37f2455c62320291dce44190c28e1b1df41a34601a85a0394a1887391c1d0fae42c881a8247048c095802486070b949e383ea83db07b42008073280622aca36860122820c0c21f887910f6408440e93f1283a2bfa181d14128da1c8c21a8401082e049c181878927ea10fc43c902110ce3db41cc811d0c5206ec061870d05d240b417b947506c203540708139288a02340c8470d8ab21c8c21a870d04461b94a0486fb0ee504765e0863902393db65d5863923f90c0e093914128da1c8c20093c100fe17ec302862d0c7e4fd421f8879204204742ac91fd07323db41748745205a148c181847323ea1df41a44f6d9eda3dc47b3878d178e14d40e151fd975651cc0e15141a8da10046108b81073218e421e9023283143ee2fd81ba9ed30b9413b90750da20b447b1c6e527a122aea36860111561ebc9ee887910f6408448993c91c7b2f146548ae70c724352300c723086a10541728277213641d4954907b0496038481e904b0556002c168832b23fa1b443008ed0915751b42008c2111562ab49ce8b808f5f0ec41cc8acc8ee7100424984411ece3db47b5887b0d6e244c9e487b90ee61e9c36c8f6911e242342358f630a6213047b2470d8e1a1db61d7839917cd1c363c48401088221ec43e89130fca1db43aa86fb0e1a1ee43b790fb200e1b441f982d68edb1b5436f86db0f5e1dbc87d41ed80e607b4a01452988464fc4245d04f087d0e2621183b127164f4a0f6d33322820bfc391840128f24fd429493130eda1e54a32940d282238f424594470e8a1d2c23a838907d251ec71e93f9279251645348a6528fa2f145fe86f7017203641d793ef03da52066d691351bf5122e24592d3212d504637282e9282151963c882ff082e4a0409383430d621df23b6c2ff0a524c4c2009141266651e49fa8723086a01fc1c086030bf6181431681cf042a08241099465212e156481694470e8a0b1c9b1852327f211cc345876d0ede4c8ca3dc91b123a208c44193f1087e108c57f5323a05e51f2816c4172502049c0dd8343018e4c8a294c4010a522474441843f0882108c1d88a928a534504294879727921794573902d199d14a6200933328f24fd417f8723086a01fc1c083830bf61814316863f0412084c896815528ca006c006855901c24f9406594510e8a14a2a3ccb8128ef108c06c863928e3070ca37d02110f210faa35c3af28cd51663b7902f16bd38f6a2c83af1c79511e76794711d8d4cce17f8723086a0b9413b903d21364aa483d51418e46100499986070c5a40fc8a08911123a4084441941927ea04742ac843f084651ac22082e9288d51ae3ac86e51ee6511e1d78b70823b04745e05419823a2e028a0c7232666181c81f862d05fe100476a82e9288e50649fa9465279251ac37d87b922821dbc9408b5ea8d715649e087910f2a1c8c99985fb086a1d449b186df23f629949fc86f6a8cb2f0471e842301b20ebc9ee944da046070aa23cee928530ebc1d88aa0a8334f2461c540f8c3e1c14a07540d8a8615645e087b316b60364475471b91f61c6a9d7c42108462e429cac3b115754b8e9e48bc4a3f70fcc1f483f521c146b657481411525467e1f983e90689079e0f3809304dd43ee16883f307d2401a85ccacd195604f45d55007868a0d1c66ec04b03e5205e40b8880915730841cb8aac8f67187c3118b5a87d709dc20a907505b6481c15681cf014e01b41f581e103d247ec81e867d06cb0c040124081882a40f482e83030d1501cea018365010230ac205807318be1ecc17a83b7078a327456b8425176a4fec3e1c829122651923d9c07328610c9e8da842925f102fe15e8359037901ce6158a3f14861c8c05f82e900e61bec3a387450e824ccc9e085fb0c5a18fc5da80d9064e32e4384870d0f861bdc5a68c9d27e2109c1ad881a864f187c05e832680e70ba43918c2b07161c8465c85590f661d2c03988a9969a200e9f88825123a49dc65e407380e6477c1e747b38ab21c8c99993c10ea217ec302863f0f121b542918cbf08ce32f43ba861b0b72158c3d988a90ae51c8630f870519b90c9e5da8549281a0364455880301ed02fe39184351856102c52180bf0df633ac80387090e1a156487d873d22822d3420b862923be42e40db832700ce1c828a0c40b0c464fc483687bca1f71c8c51f8a4326664f04316863f176a1bdc06c8cbf193a05040df8cbd10521dd430d89130f7d401e05f86fb185632e430f8cdd817a4b74287c919114e5032164c77525c502fe3918c2b0816)) (q (ReplayFast.packedGroup 6 0x4f2420f8ca89ed70ba485190fa9ecb01e47b390a70e9245647b584a71ec914a618581ed014614a4984946b0a5249bc06c93cc8a5310045e88b0b0a522dc29e6c0870a9a03e43ff887f269b0ebc2205309a8d640f2958cbd116164ac45fa52f98e9e3b02960c1d306c945061728277086a1c8c9e082d10da241d2851c3991d813e8e2848fa291f31ef48369250860717ec96040a38bee028c20a81270c1610d4391933306061beca3682e50e46426c06a8127082a100421f887910f6408448988f90f79028e2fb82e5056e028c211841f175640fe675903e8147100421f80a310f6244ca3e4f718c1e40d2455c27b07ed02fe0cc902110b202fc436435f872a021c21c85a301f1072e20093f7087d028e3118415050621ec1af881d122649449e2902f0f7a028c34b81ca8c17032430545f7861607b42fb871711560bfc98993af285a3dc46338b9118e218e42a68483038642ac29f4f718bee0c2c0f690a311560394a16871f05fe4c4c2449141082e049c7b890c2a28337e46ff873b0e6a4f347008e05236a127c414881d2079428e2fb871f0e2e0c2c0f6841511560bfc219931309124ebca1680e51bfe428c633848318e1428e66f8dff07ee4f3413892f9236922ae2fb80e5285a50f420094791c6a1ce4711476d882a0fdc1a181e9222117de18581ed0bee1db4a1682ff262622ac0938417275e10048518b9118e218dca3850a391564ebc200843f1ee321e443d887f2042228c3ff91b5281122ae9d78401087e21ec455881d23f922ae43c887b204220747b8476d8bee50b421982ff01ca0c2c9f78e088bef50b43b6943d080222ac09385f718aa30845d582730332428c4148f6ca147105c42887df27d60bdc65383430c52075498481ba8bef50f420085f7087d41462a68ee3a0a220b22fbc5f7024e50f4200887910f640844898ee31722070c31685ed0fa20fb4a0692809dc7105c1cc93f9037602cc8a08ee303f64c922fbd34d2805164685184830bee1642a04cbbb17021534a0780f7178202cc3055403a87a1004a3d8438a79b2eec2418bc6a69b21e4810943d269a506c5c8534da87a1e2443c902d024e105c1cc93f9037602cc771c87f0ffe03cc03c887b10a221e4810840101ca4504a1c8e351c4609cc992874b051607e40ea826a91571db47718c55184222ac5a14ee3861607b43b6943d08023b8c21f887910f6408440e891324de070c31687d107da0f9494d947c9dc73b8c6078c67165a4ac6311854d11d53b8ea1e84011dc610fa7b8d26f1ee250049f88c3a9dc750f4200887910f6408440e926f033206f41cc88670f1237ec77193cd05723abc1ac886ca4df2e049f88afea3fb303c9f88b2ca1f7516461050a79ece1d2413650a38a9a120c29d503d96aa4fc46174a3d8a9a4f523b6d42d08021db443c9021287a28f47b6476da87a10e43b682ef286528f643c9021147940b6433885903f60e54a224f7195fe50045b04e83832a063c0328098947b03946fd8df9072a0bbca1c48f98c1e17b430f81bb038603245e046eb8bda188c0e18afe83971bac0e588f90e0d0d7e43d8879032e4a6c17b886c85730f8415c835e9153477c65c47c3a5362d3238cc19f060240f217ec623081a3d8c0d4420b83d204a41a440a583da01cca0180a515ae0bf4615820b176a0bfc20580d90c721f0c21981bf253a04e465f87970705082e0f6940300e6029417e8c2b0e321c8c64e8bb5084e2b5c09d80d9041606f4414881d11464fc4a078b4d1972105c31485590372092c037806b1cf639f42988e828e332ed462f80d701ca082a300c7750b9a49ba297d269281d1486095934c85fb0bf49998c5f176a035c0728ad71bf60ecc8fe8bee85fb2b5c64e82fd086a0b9413b92a9073e2ed409d8ced1cf2428c81e42fd95ae317c5da80d704160bec37282ef03c2513c133806704dd0bee62f8c9d17de4c541cd8f6884172b5c64e839f1bf502960f68a4300e6500c30080a505fe4c4c65f820b0e4650445f78bb50c6e01fc06c82fa80ff0bfc0ce8417024e4a041a186b1214e07cc03f804721f50bee5da8c2b08162d3405c93f11036208481087ff10aa070c0df80f307ba04e403c828b031608c40949480841730ac62f931b1972477c45440a583da18040399403193a30ac0528c5f176a036431c8427038620a4416881d11461ffc9f8940f169a32e420b81270c5206ec17d85590dca0ba4049940904da148427884eb0bba082a17dc417024e18a40dd80c3018e02cc51f8a4317de40b41ce82f7060203cc958802500f232fc0a585dd032102965208a3d263632e405291df1699029606d842504e6102c0cb8623017223ac9f8881b1042216443687ff10aa0af416182fb05fa03cc148828b0d7a07f438c852f0e0600b405280068c0307b403994030c024ccc7b8540181ae10a4a004f7198be10cc17f841501b62ed40728df919be3dc41fb8271064d18060f680730c02500a83dcdfb262a3aba7b4c1fb1d5d3d8e836902e8c0332747b18bef073a2ed406c8601086a1c8c17282771ed2426c954807f20f618fc81e8cbf05ee4ac2300cc9d176a03645f7839d28e907b6039940303da1804a41548590aa2082a41d42d28ea51eea1e840128f310fc1cc887920423db2a3ac0e51bf551ce072942d1bf55196307861f0376032408e5459a7e22d0aa23d3f92069) (q (ReplayFast.packedGroup 6 0x6467587248533205401940ad85fe0dfa019c0ad07163db4185829918be2ed42148033078a0edc56b8c9d02764fec4158073092232cc1c1c0850baa05ca1afc82b010a1754248817280673db414c80ad0066317c5f78bb501ae1054a308ceb1bf20bfc1dc83f715ae44248344357881a188c47c412b882a04ac06281b2853300cc20a911e841f1df41a240e9a56201940a940ad80663db420a844b18be02b414c8357041e03a21abc29903c202b420a844b18be0d5c13786c70d8642921abc4150896327414c81e1015a317c033835715ae2ed4a2780d7027637bc958815286af02b403394190532094484884150896327462f809319662ed4a2780d71bfe38347028dfb06ae128c6f7817f1c050a6605684150896317c5218bef1d8233ac14c82ff07ee0d7c1c186d1043a1b0e0368df901ae2ed21afcec105320bfc038821d0d8e3b2c11982371d2a34e40f4920327dd0a660fc821b28461b1c11b8eca815b10542258c5f147e290c05681e104ca099c14c8c9d05fe0e041bf859b06861b0c95880650ec61a8c01f80250d1606844554299882a112c14c8ad7073e3b0217dc03d012d0a6620a844b18be02b40f08265011603a65da944f204d02b620a844b14862fbca2d8ec119d63ab464e822b05fe0dfc69c806527de05143b6403385f600cc1238f6d082a0c2c0568c5f17de03a417f83b915ae020c6738cd107ee2ed416980d71a3903a61238bef18be07e498a8bb501ae03a490a835e815b091c8ce83b508924aac3e540339eda0bec05683b7076a2fbc1dc8ad701060bfc20a82830616518c69b8cd122c248541fb8d151a6a0a6401982291a8e351434d874d0e6a077c6a08d49106e141c37488f70e0d518e17d80ad076a0edc1dc830b19cf029404e40ad85de51d417d8f6d05e2317c64e81fb19ce485474980ad1a6e08d475b874b1d7d02b61e78c5f193a07ec6738bb501ae0d7c03180ad22461c44a318cb8a8eb3db41788beea74b4e946685473881a40ec965c825259551c603191a1013151ae928900f01e5468e8d1823104563a4a8d1cd37044a34d2888d111045a08ac6a251119d6e08dc69b42fb85e20bea3e1c06323450bee1778f6d082a0c2c62f8bef176a035c17d87c328d60bfca3880e9014a32cc0439110a8e30bfc5218067043a1b441c1814501d21db2a35cc5f01ae51965f78c9d28424c541ce8d2528b3021c0528cb28f873db417782fb18be2ed406b842917de516464e82ff06fe04e40a48145037a20a441687ff0f860bfc7b68a4306160294659808719a21db23e1c2ff1eda105403c80f301664a2c3e154599eda0bbc5f78c5f03f62ed406b907b81ca37da17dcc5f176a035c5f7841515ae020c17d81f901d241ec17f94592223444468e507b97de32741cd907a85f72b5c20a82fb05fe0dfc9f78d1d19a20fdc035827901bd4fbe20a806527de025217dcbef18be327417d945c9e7f3d746ad82311e7d516620a91e727df07a49f740e981d2337aa29c06d00e237baa25c7170f9d511e0428cb2a88b0e7c56b511185a60fda3b6c41507ee1db40949110a87b4aac99087caa873019c8b84725a78e1c92a19c0130199506e9e3870b04195066033911ca3ab019c8ea4f6d886e3db29e3c70f278d410e2dd9042a82304ec1b0540d810a17540ba5409a642424410c80710b595016041808517e9500e06d93ff8a9a03e29fbc3cf1dd14fbe01f8342a79b4f341d6839717cd4f36566839515414d46041808715b93db67b6903d1eda028c172903f26131ebc76052b1860204041a14f6d9eda0bbca18502d88021eea7b6c0a31eda50a4a3983cf086650c443c9021287221fc3ff902ca5031ce431f90f78f2e1f42816d4370e8a1d3c3a5873906160394a1690f69edb110486193949ed7374c0758e3094a70f5c21c44f78e1213da393c1e105de0aba392c7270e4a0202424c711055d1e2e06c8ee28ebf15449a8470189164f1237ed10727891bae883941c8cdb4ffc220435fa8a622cc6fb423987de0aca08ec3ff2789028e18581ed01461bac1dc838b288e40641dc83c5071640f409384170616110443f884910f6244c43c9021287a0a0c200942d1eda50e4a32811d06be40b43de87bb0e021bf40fd875f0f361e2c11c823b038e00b404381df14a619b2375c30b03da028c1dc83c50dd60e2c220887b103a3daa056c415224602b4a0283f68dd7028c375903d85ca1c8ca25909a8dd70c2c0f680a307720f141c58401287a10e443c887b2042244c072942d1eda50e43758e0f1bf20d7c81687bb0e961e6c702435fa87a2f7462a835f18cd3d96211941c8bef1004a3b452990f24084a0e40a38a52028c2fb8f6508620bfc20b819d0e460fdc13e903d27c24d240a480e0a07b0bfc9408417024e0d0c358807f002207ca7b2c5f7014614a418581ed024e105c95882e928da100421f8879204240f49fa811d0c5206ec0598f6528f23dca7b2d46d080210fc43f87ff10f24084a3c941d177615347b280faa56351b4200843f10fe1ffc43c9021082e049c81e93f5023a18a40dd80b3283a2eec5b8854d26a140f65c0863928313daea36840121f640f493780d91ed5429e2fe86090a553dae958835f8a9a0d7a294c5f70a523dac17f93e102921c8c104843105d2428e9a482d704fa03827b5c5f70a52028c2008f6b103a209443d891d087e) (ReplayFast.packedGroup 6 0x11a4286926925b91bae64e80330dd630aaa11c1ed283710d4207940585d6112a375c6eb27e1356e1168d5aa7f30364722539581f614d4079535184fa030c27c47b9850a1ee298ac6a70d460d228b0d1611559491609f813b178d467634086790f3144d63908cb8a2031b443cc50a380e20b627cbc1d1039e0b5a7b6c20921453d8e10992d300d60b6271ec63f0fa121161a186b103e50d6e213941c83fb3d8c92841ed806607f40f683b5076e0bd41dc830b1a1e34e4039809c83db38f4422835b03fa00cc1858f6d082e06cc19c833528620bd4123825f04ba088c0f68f970e5e1ceca1441ed9c7a3db40fe803303da105c1ad81b90c520e2c92293f9017a32e27cbcda91b6e34546d38dbb1b7a1af434a802d03ba42ec47886d90f4e506a7b6c1fd006638f4a1882f504ba50b4422835b061603946cb8d1d1f2e01cc2fb93149c7b1f54a1b4d379a8a34dc1148d3486b707f4019835b28620bd4123825f04ba094c11194370e9e1d1418580e5285a37dc7028d1d1bea3804a118e0683db07b462f4d718012038a687c07317fb4d44a028aa086b702cc01981fd07860f04217942b089250b4072835b1a3a4e548ce82731eda020c5f38bfd16e21734193813b1c061c5c6f785e50b421f2a1adc03303fa0f0c1e0842f285611241ad942d081e02cc03c81ff11ae05640318e3d0c5206dc19c910086b750b40599403226a34746b88f6d06b6020c2128d0ea857103c88f54299b5236dc68a8da71b6636e4a11c02d0d2a077425c90bb11e24e3aa0dc4930bd636d28ced19d157550660058094a807471c01e801301954e56556808317a121160fe803301460f1417a8844a5c7173466745218c52105c29051298aca1832828c3fd087d2396248817083fb44a4a1b87d506160294a1b81fd0faa491413988e520a2430c43c887b2042244c8da92e2a0a32ed465c8cb301ae4142922c03318561004861887b122649e461c5129806650dc3ea8c0f18be102c0519395088221ec489927918dd319e35892450685200e48892788d630d0c358834683db028c9d78033082e0c2c6078c6f157607b46338085225231b431481b90166200a894c0bd0e0a1544234912901f54146314841703722ed462f80b320a246d2454d1111151419631f871720c91b0e31b85bb0d8520be41783e2a4af0d143569006a407102c93c51fd81664212147c0bd0e0a0a3a81ed03d211d3db65568a931542102c1398429221246d43fc884f105a28f6079828b10ba480a401cb91285a50740ffd25701e507f67b681fd169a028c53e8b2d084200cc58e840b061602945aa8085087e21fc3ff940283fb188c0fe81ff202a07f40ff8437014650b451e41ff806647f440d9021275e50745c841fd80660c2c4018f6d18be30ac05c93f101b620843ff80f3014a4c52003c1ff03fa001a9fdc27305154fbe0318094900700cc9f5880318554fae21793d18faa4c5a9e6d037087d4c56a238ad6a56336b46fd9135a246002489a4a3d80660c2c615842128562ab46178085170218e451e5203844e0af28cec08317b945860428c2ea2770444a3951118816490c89d93eaa21310a4810885903860b0c316944aa1431e342b185b90282162a834c2f3258941567b193f0a0835214145503f817251aa81ec6a90d461d427cbcb8101722bfa687cbd116162dc420582731a1e4fc27b6c42f1a9113de38e84f69ae331545c886eb23f9352620787d5089d0d6e87d8bab103610a431c835a9a4b03c46924d0f817e206a673d1111a763abc1178ede99a7152406d80f691f31e342b186371f2d1bae21386ea9027204c0ba45798c3a15e2425d1c7007a50ca422cc5f01b651823f4c42727a9069e9e681a717dd1c9630e83ff0af304440d4435f84523aba15cc14925a50a66a148bef07662b5a0d3c39d07662b32074c0bb034d00ce019843501d108ee20693c481d300cc20e8f6d061610bc2198c5f176a3274074838b00e632cc11d83c515ae4fec09d835e847700cc2178f6d17de3db4019842f18be10cc64e81fb06165164074807319660e2c5da80d7083a0fbc20a86d704762114425902110b2219c3f481c3058a0af407980f90c5a1c5c15c80b30a8615443c48cb90f921c44293922927a103a67b68033085e317c5da80d7086632741f68415061603a4a3281e10b360d0c3b7857915ae04eca2990a101ca37ba074cf6d006610bc62f8bb501ae10cc64e83ed082a23e40f0859b06861dbc2bc8ad702760bbc0f0841504ca0a640748dee8af304347b68033085e317c5da80d7083a0fbc20a830b014a049c3928cb3197a2d3440d881f104a186c2069021117224740e187bf0be61bec2bc8577056612c4059946a91f33db4019842f18be10cc64e8bef03f60c2ca2c8bb501ae029469b94711bed1c960868127169a1446206903a8533018ca27421781ae5172019c033207a0a64019903f00661c8c14c803304ee0b6c10b8f6d193a144451f8a430616029447c8cb317de0b4404386d720aa1b1c1ce8d708d87158c7cb451180660a64391907485330b94019421785321c9401982e30d861b3410b851104964102361c03305c60a641da83c10e4a09dc8b886c305a123e613b841503c20ab4675941a91570364a3548159a1e334a392c03305c6105439284508edb12646c04725806609dc17182d520ea1cac903824b0d87))))) (q (q (q (ReplayFast.packedGroup 6 0x73409154fb88023362a7cc1cd039e09aaa78c1cd29e153de05d8aeca9eb0bfca79c43306fd481618092048fc719bc3f142938c660a4c0df54a3884610fa1afc35f1d2d3e8e7d18fb297db528c5f654f1839e0992a77cfe31fde129c6c454b79d2e0a24770527d882a49f2355c6ab08ed2d9ea5b83af07322d9aa1bc4330f2250da84ac633212953b6675860ca9d737ec76d80ed1b595396a7294eb29da36ca572c5d315c953b60758d40a9d703b40778d14a9d301a40208098a9cf209c0e054e59c02365c0788d1c8dd737e43758ec6a9c718cc14981c0a9c302f405c8af8a9bf108ca264ae58b7a17145725413865e504aa6ec2ff2399536ea20908ea9b318bc3244a97952e0e6454c543f882a0124026943ea9af10849e654499d8e512469c54d58b7a171465d54d38cf6159aa68c6a72371533e1128e94a99b035c4ff54cb882e06741b2d05d06ca0fda7cac2bb1f29532633d866f0ef9530e0e681d32985531e2e985c5151d53163b793cd88024f3481654c38d1219dc10754c1a79210044004f419b920a247a054bf8c66108ca5ec64b104e070aa5dc5cf17594d2e2e9934aa97310a49b754b796d20e745d054b5975e52ce98d8b78a9630e645bb54af8b9e171465754ad8b8a2ef29a5c5c515a51d8e319842326951c361a387630d631ac438654ab917a1932a54c5d30f69529e3178586a94b102c60253418e0a102c9a054a388162f2aa50c6870cfa1e625f6d27917d9527e896949da20e413aa4dc015001204d2a4cd1f525ee450c2935497a28649840d954958fce14f2a49c0b30a5546b60eb8f44a207440ca4050b9a35a42e288cc413223150462139410a8f71ddca3d549185a60dda93ac41324e95226a2294890d15491635681f6a35b49148d64379818a04940d9410786f2041aa0cc06328320382a47cdab1a7203ac6fc4d71801635c2a46c00b00120382a45c2271bed037e00d801501bd52267e4801f01bd521e18483f6a90707c48744107820e52063b58308a5330be47b1c4271ec522ae05c8083115549a60eb8bee857f07ec1ce82bf2531319e0cb819915fd0c3e0a29268858b0f0c093928b262e0fb463341ad832e0b1418781ac8c171064305547d81ae4f525afc10f16bd42ae855853c9ed30e3c7b4547b8eea3242a3cc1d71d5551d66d691431d2d0c8617c8320a8e70fec1fe8c18a8e310043de4d659ac635942518d5ea8cb1e0479c5411905621aca08546384e6100c3ef54618c3e41e2158c7110561504617c839128211efe20387bea8bb0f1c04f431388560eec227428d90a21f7c189828ca8b7108ca2cd38b28391bf637e941ca5031014940544fa0ce21eca25c3a50881078e0f182aea88f045472e4321880a0c848965445803a005c06f42ed88220bb28e8d44523a231faa22c3a507263272a1bc307070150ce17c831e85c30b84104843120e950c62658096a85b006c00680cca857006c06654298ef6186c08992a28e030ffc3804e3385f20e347194b5f82262d7aa11d12d20da4a22a01c08f04dd4fce0e681cf04cd14f627a85490a790c8608a8320a77700f40664d0f8c46343a987c72305ad2136987884ca72b036494e50f7886643da8e8c39918ed0c3e18a830f23a20a2a162c40305894c26432884ca5730eec98c52af85e60c32472c8e5103d4a06833887b24df0e9421e503b881a40ea934c30527c10c361dd809e858b206c410886d10aa0f84186828a85830b141ee82c0a2c31bec2934d0f9a1e414a81dc81d122640ec18c902ea25b101430e8115035143ee3118115257141ae20f843c9f2f1034311881d12263e5a82ac03f0259413e21393f2a0931ddc82a4f97a4a241ac3de4f6da6424aac3e84f63828218dc1b092af03811136175842d089938ce21c9049063d0c8683f83209a1f246c411924c998f003400a809497fb007400780cc86bf0d7c76f484581a23702375c0ef1a710e0e6eb8d6f01d638ca148c3fd05210a6616d82d700da092a0f6c01f0022032a0d3c03d2775052605980832729029620787ae8147105c1c14073908a01041a14033a4d207b40d38431061600cc1dc83b700e6343c04e8d391a9e1d3c3a592811a8235142f48d43096a331c56e407f8926488a019d26903da069c21882ff061600cc39180a500fe08249f082e907020b5c7cb8f630f2e0fa413f8155225a008c35886f680ff027414c8bfc806749a40f681a708620bfc0518bb50e4600cc9f082e902923db2019c0a3061607b43918a43006630ac5f7807f28b22d3405c88aa8707049c633928a834f0e0c93481a703da0c2c37583cf05d201cc2f58ec90ebf1d7c2ea85cd19891d7e57385c915b91bae93481a700660c2c1e280a323be4a2c6158bef197a32e40598775248624643ff875f00e632ca1c1d269034e0e2c01983831842327437590fa8707069c9349309071600cc185807322c20e0c5da926f0dd751b482793dc87071bac21393dd10f621f440e849127e229f45aa813b070545866158aad170230bc8b0840128da04ec2ea843d102e05ca984c0a30dd62ed2934c40f03da1ebe175911e8a1b500c69c41a78a1a508c0f6830b014a069c17487af261232723d7c1ed034e0ba476087af28891bae3758b4c834f069c04e8bfd97fa34ea286d4230616028c0528bb5196600cc0518c2b0dd62d348ef928b197a32e405987050aa2) (ReplayFast.packedGroup 6 0x40bc34e81890f523b5a34ec0190022025a18cc35727fa553c24980192aaa126c24b84991e2e3514aab8edf0d3a02cc928917d103a209472c88dd123a1934817831919b51a761ab955509324ff4aa784931e16125c78b849b1a8a555c76f8f29003200446db80352ab245f487280971cb23a040ae80fd0d3a23743268ef28d3b293481d890312262934817869d08e1556628487431e45555e00c80112aad55561ab93fd2a9e124c230801900223bfc25984af1a7e3bf4aaa8ed92aaf062404b55558cea1a1c3be846127fa553c77f87a91e05553eaa78f152aa31d3476a554f8e921d2c76355058952125477e53fd86ae4ff498084610e96541424a8ec4aa0b117c76153fd88c2117c9fe8eeb093e3bc29fec49509563bfa980c46108be3be424a8f06a37f46fc230845f26011db6259876ca6034c046bb849d1af14c0625484971b0146fe25891bea0db41b49804ddf8772541267bd161047518ae172920686af49b41ab8ef28ad315a4439435786ae18ac49dd55719ee4d8c78a462b8c5600440d1801f1276377c066835714b602ec2ae8db28c571a1c33a877d0c5655543ba8f1ca4db0d5c311844327fa49b449d845f11ba20744899251271a02cc37d95298ab2149a9fec62b27fa237440e891324a214249c653fd86ae188c221526d86ae188c9fe862b11ba293452d5161817649b2315c35708be3bb431583571bca3bcc3119251103a2374221462b8166553c3a180bb127615641ab8de51de645840d1862aa7fb192c31989aca2c3118c22f852b22c2246c45e864d0b8a296a8b0c40d24f2296a6f2cde52a9e117c32a865b19e2411a6f2c45f1dd9377e2ab8dde86af0d5c2a7916108be37945348ef919e24d8e32c8653208d379633a86870efa37922bac81f117215d26f2c45f0eea3bd2228c40f08a10d5e1ab8de526c6153c53453638a86377c52d4de586ae24ec52688dd26c645842d986231bca4f663188648a6c745842a185df1bbe44ec4a05161a2c2150c33387d322c3153c779ca691bcb508c66d4ddf8c4a4d8a66dc0331439335e2838ef286af14142818356949b207448985110ae240ba49dca4d0eea24ec52686750d0e117c817891b104614443be95511e390bf63b7810d05f924ee20681a30022117c00f85b322c2291c49d80cd01764f1440e882511ba24749ec938d14aa336c32e86590ca6335c8234cdb88be377c66d85032ab63792528c63d208d24ee2d99161148e54a4206862314a224ec52a864927fa2372a94c63514a254a449dc5db127644ec52655578cba342caad5161a2c218e44d355298c6229528b0d1610a86555caac955b2a522952aadc6510cae411aaacc5432a52295432e8d0aaa53188c324952911ba207428885711499555eaab91618c46117c9b1862514aa45843245557aaae295432e954eaaaf150ca94877514994d8e231845f26c6149437d80b306ad55562b5856d05f9553e22f8ef8a37f118422f84b7094a3f3a7e4c46108be1564274436b9f92038a1b3c36b06cd461603391849cf720f487591bf040d1a6620992e488db1a642364581aa9e3c5c784849f1df915f62be8e7b0b023c122bec57f0afa3a1aaa9d5511ca615ac72e55518ade15b477a554faa9e3c2c2518efaaa9f12d424e8efea74301949d0554d845e015c882554b856e4762265c4cb29d111b601a846caa93016401581690111489666381328097012c912435584560d52aa3c05502ca48c28b4c02f1e91225e34984b322d11b0644b86c0aa8b011c1509120a6ff013c9bf446d8a1211b2918c4b32461496e2cf925a8487019c02082430131550e2ad80d10e761cdc6e95541904a08eaa9fc6570b2506ce20981b28e0f1ba41448706a20b1aec882553d9a6e08d41178e92aa77108c31990c8a97f03642a794beaa730e64835552d82221444458952caa6f54dca9c8d869e7f3cfc11582251aa954e67ea84b11fd954dea9b8d9109363f7aa9bc497094a35fa887c063012d1b06360910eaa6b3a5c75782271a7554ce01d81deaa630a246a3552f89164032a96c5b527b1197e6ae84971abd180e301865eaa5704ec21394e2aa53188c3229087205d458646e881d122649449c680b322c11406483902c87b317143ba861f0ac618bc97388db11ba22dc48985730f761edc1ec850110e5549e21e90bf0c99242e21a87ca9193232448555258d8a1222a91d515250549be1fd926eaa43037494254438c5e16f432452d5a5121dec96a50a18c6e4282074c62101d14d9e2139442861f0efc18747b38c2a1eca9b0c03726c14bae202936690d300dc434524b845e492a7cac40325d51f6e02f87da9213115c4844f579c523e547ab414588161eea085c1450215547e2e28afa8acb04842b2551d8eea25e2a5cc0d7297141b683692dca7a7108c9e950f1884643c2a8dc0130012032aa73d4e70c9550fea1f8478aa33541ca84cd7b2a12363aa8bc64d2a2b42fc22055138036003406755118a1236caa87c105025d3fe62078ff8aa1b0fcc17f82d0aa174a6c46e5507aa0e3f6c24d8fe8aa1312646c15507894e12cc7e852058c26184465a45658aca4812a82c14d0159540e2aa85530b8a33022d7c6a90b5e1c5233dd0070cf61df2353c6a30d4e0d12a80d02320a153fe30b86130c222d5aa1fc04f287d53f62de85c517854e063399380a583105c9608347068a)) (q (ReplayFast.packedGroup 6 0x37e42d989cb0032004417289e707ea28cc22f8099145a021c68e445f8ab238021fac613017a4d5432342db8a9e272c0fb8a0301b219544f68a2d05b60b944f383f50ff61ffc40e935f12d20674823863f147623842de86471c76184c2ac8a3287eb195451680f901ee01e405e8fc914650b6e4f68723086a0b6c1fa90470c7e38a42de8a3a83ef0364230845f236a10a4416902127aa1ffc46d8079010e03dc51681f71f924df427489f714661d347128e2c83ef16cc3238611147107b62a781ed05e60ba41778a0313ce268406d863108c6117c8da90db105220b4519881d0ffe4d7c07b8969016618a429241ed8a9e006400f81ed126e28b42e789a101c24d5c0fb49378a9e07b4230845f0dca24dc049937d09d617742ac8a3b14720f6451949378a9e07b449b85d30c62006400f89a101c203640fb8e012042156446d8a330c26191a0fbd1b506b6280c5108723268507b63ea830d0faa517400c867d20761c8c852801f01c61c5c88f840f0cea104c20881ed002207dc01194510e66054c3188269012e156430a89ad128140ee3ea842f27b61f2c31f94a0935b118423285b319f62b924a0c64711b6408445689ad12824354a0e842913f926b64d689911ff3036c29e4fef8c8e22c49754fdb8eee3ce266dc19d0c52411a534c3b5089d290e2e9952a928318cc4a08931236a13d406e85472509289e21783f6943b10a4a3e49f788c2117c274873f26f92766209911e861344b495385768497336c1848a430496260c30d8a6893070e943bb840120f24a8c48e83db281514ae3bd8e5c8a4b14ac3a38524929309cc193c0dd064d0c2618c8983082600cc513911f143a0c644c18413033a1a0c33a802300320044343801f05d60bc4224844505e60a044fb81f713b2075c1fb830924b2252404a80831a69289e0198a1d0cea004451382f105e627dc0fb906f13b1289e0198a1d0632260c209844b08563fbc1c98a269e87554c72b431da6120c72695c72305b5092e125894914d2044c66d4a6da06e336252ac40f1fb50d5e24d8d448497092c33a868706ae062466d830b1a560efc5368a5514d21e0c3bc846108be352c7a18f0294db289c185867d0cea1a1c2ee8a6d0f3229a43c1878d0ef23cda695c10d04960d5c66d830b031219f433a801900221a1c4ec81f514d21e0c3bc81151d4e34ac6818ed11306075c11389f71d76106410f435799b60d5c52183a51fdf0c2c33a86870efe1ddc7724f4389363bd2505c2f907264caa1abc10d0cea004450583bd06ae103c17f901d06860bc417981f286af282c1de867500221a1c50e877f0eee0d5c17882f313ee07dc4dd89d8941719d43438033143a1dfc3bb8357143a289c33e86750032004417582f105e6282c85289f703ee27640eb81fb1e790d5e1ab917693770ea48d643578cea004434383c3078e28743bf89d903ea1ddc7a181d7251e27da125c10d06ae092c20981b70c52007c00881b3251a033a125ca43137629a420093c9123a220c66c83a504950d5e32a835713053f8e20092ba9fbb101c40092889fb70bfc1da83469fb3151c8684fd783c20d227e9c34b030e0d127e8cd4f044e3afa7c3c53d115a206a779d1a32a6939fe93a894e92b349d44ac4a4791ba244c944424b8496336a4f6c24b148627b44b486291466154c51c860f08be18c427a8e7f148e06c477986471cae3bbc67c856911b53bce12585c5148539fe1258a4313da25a43188629146628e41258a430cea1a1c22f877d0b8a1dd49738fdd11ba14248764a479472092c52186750d0e1df42e287751bcd27b61258a430caa49b24b7c55d2255092e3e986550cce156c2ae8a470496370405d80bd12de405c4f64de581b6365a125c6670aba156c00891130495362606c8e0e9afb15f473f4d7b8c7616a267dc63f0b5124ee1e18ff88cab19546be849d1af633ecaa7893a99f719546be84a31af633ec22f87491de135f622f8d7b08c23baa6bdc655092e12bc25484612a9e3bfa67dc65508c2117c78384971df1294631386629277118422f893b1fa612d47e7493b894612747ec46558caa117c5288d7b1afa24ec1308cfa9afb362452886551afa09847cc4d898e9235f66c48d7d0e9e3e426c4cd7b0932117c7774d7d9fee35ec24c845f1fbd35ee2308efc94a311845288efc99f73e1c24a8f7894a3124c33e86750dce117c78b84991ddd24ee49d8fd709323fba49dc49f092a3f6a32ccf7909363e0232ac45f08c2196432a89030e9254da481d507094a12ec2588fd28cb3195432c87491276118422f8903149b125c2518d7c934f103c9624655a37e195249dc46108be5422481cd770d3b12bc6c2465988c2117ca9b465588c2117c32a8d7b1b0612546c4465588c2117c32a84a1095a3f4232ac46108be3f5c24d8fe28ca718cc21394e68b030c6433a86870fa61604313951d2849160618c865314a1092e2c080190caa092c70780d9134d194e0ce86750d0e54743be8d028b03118422f85808633118422f83570632160634e858119f633d424a893a8b03240c34e846308ca19542c086530cb218322c0c4612a0a553c2c0465588c6119432a865b0c19240e34e84611e0e4c0424b893b1e411a766f2846108be3be47758cf1093a4d8c777431986ae124c230845f27fa553c18c8eeb1de2129c2518d3d1dde3bcc32688dd1226) (ReplayFast.packedGroup 6 0x74400b81d30132060c0c492410ab2474c1fb938908e9490633b800f0d12073450881d70f0a295c23f95531d3d474e8d9841a888f02f4111800f002e02548e990e90856111c920808319a24172920c0b31cd2421449e5207839e073469b8d350e8254c2484c223001e005c484898923ca39dc04a892f010633448fd91d321d147ee21591e9888e4172874c22307a139de1dc83bd13be278c21183fb28b124261a784e59d8201760e78ead039a3a540e790e90446003c00b82271a7247c42728099012a478c8f08e771d92124c0c18ec51d8601742bf8e4f0d422422271c223001e005c0e681cf23460264059801d23d2088c0078017039a073c8d18099003a08941198eb709c63acc07680e11bed47e60e781cd299e3ab28f4ce93045a3a842718e9d01c2435a8f2c2230166073c0078017039a00741af95350132138c07094eaa3a74794111800f002e02548e98d4ea3cb02cc0e781cd00f2020c8d19535077239a44978417037202f4314893ca3a7073c0e68d390e9634da8e0c9bd01722542863c01d002e003c0e88e290196073c0e68dad1b4e36a41db83b9012a345411389bd28d22542734c921017224ba724c6f710110c861c683209adf1c8c3e84d318412431a696cd2d1a623a340b48e489a5b35bc69681651cd135be0b0815f1add46fe07c93530c9535de5268d76819b004c00480cc91cb239428848f98b7223e28d6d38b03813fbe17f92d28ba318cc30b85d11fdd466e17f83b9068d45de30d886ea24f3b9c76e87a11dbd446e211946f21a53e1e7c393c48a7f18d42a684830a7d1e2ea0e854f0f1511863098460a22704f42df94e2a2171c148555105a04646d2876c6a3211d43964138442a03f10b4173901ea1c34d4c07c50bf8b7e1922857c7930f1e1a2a146c28d0f7d42ae20092b7087d16d62da85630c8e466c2bb506f8c7a1f5c21787cc902f043440e8510887b05d440b843ca08f02cc80b503b8c7e1f2281bc4810ac216a2812c3b108021fa2807d5212369402631393108613187408a83088d8704f43614011814e01140084fd1a8ce4d1a7e6c3d11d8111be01b86d908de23c408991e49f93057c51c4f019e2638340778d4c9dc703cc80781aa9d37149c89b8e9c9cff18443244e3d880249e481b90088d9b1b341678367043538ee34986b70a1247aa716d4dd0f311bbe37780ab09f9004600890249c570044960436580220d92714c0112995048e0088122810300440404e258022438270dc01123f51bde00886f69c270044968420d802208326dcc011256935e600892ce99b700449b44cd98022442a345c0110d150096008802484b30964a6842318d76015c118802d19b2081c66d839f0111336e34a91e90fe1336602b8695046200b441f884121761fcc0ee83ab01110a9e15391208b2f42bc33c84fc847f08fc92044cb84aa132a0c0c18109a64e142f3851b0a26165a52dc61b25a928ee0218478947300b402a808894671a3c5024a2d8d2a2812128c6c704a250e2510c2cd2725281615d805b2209280e06c8b728887153c22149fd88460ffc30b848b035527de2178e3c93db0fcc1f4834293cf013c8fa920723f1277609392c293a70ee490749cb8b0a3bf24e1c3ff2a7126fe3c4936c8ff718543fd49b787f60e8c21e49b388021e1a4d6c63d0f91268621987ce93373af479982bb1c1926463ba814493173f4475549879b623a6c1448f0092ff3ce44bcc74f1da125a61e1933e92c702e46e04959885a50124a9c41323a51606178911a849718e485591b4802300442c0824a929f14142818db8928325044a790030f3e3f124a7c79b0f523f324a0cfcb200a1e8c8004937884210fa498c41105c649ea495ceed2a223c32492c11101d123ae77181c28897104c22547fb880243023f4d3d30d0f408c66c46838b7e430233ec13b01ae37ba33ac61707fe54ea32ac615080254ea2c1c4a71af108768e0864683db15e40888812803f13d42c191ce8033229c47040118c2a07b410e8cdb0c7e0044a5f8011003e0064070854f136e4334a918421083e0ebc4c8899b130e1c8c9a4421d8022185410e8a5b0b8a4f2448d8465917a4f6210ec615043911862a9953a87eb09dc18cc4351a55087600886310a8e192c46e8913279252fc4d941f7a17e10f20f6c319002207b44bf81f70ca907b610e801107ea258c200953903da21ea1fac63f08c211941fa46558c2a510a292c63108bf151c32543f5829a4dea10ec319002224942e986150c6219240fbc8dd03db244c9e48978804749fc46e40118a9e19f433a80190022007c0f680e103ee117c4c3802307ea08744c880db1c4e386c0fd899b203a07d470993b3045202642718e2a8047261c3ea86830032004400f82f105d60a044c5899101b613a401180951256020c68e44e98c2e23aa011c42f00461a1c4a78e7f033a104c1e183bd290d117e318801f0032038433e86750022117c17882eb03e6087427489c3137e03648da90db105220b44e9881d0ffe4d7c07b91fd12a513a617582f10faa036427480f90fd24f543fc87fb0852408440e89dd13fa4d7c86c852512624a745024525877a2562274cdf7044e08bc74e874d1c2d118e1138e9c88bf006400f80e128ad0fd63ea842f0e464f0469582d9224e0b6e1f492c483ef18c400f801901c207b42a789cb134203640fb8a0305b6))) (q (q (ReplayFast.packedGroup 6 0x105c0d78677002e1a240e6834f00ba11d472685911a6a235c0c48e9f0efe3a9c2b78777142516460e681cf1d2608bc7a58ea088eb003c00e80cb05ce111c20b81d7141e0e2c220887b12264f245094447801e007406582e7033a19fc33b868903a60d3c23a805d088e0bd223ac19d02da19fc33b868903a62704223c4311c490b9e0ce846282db02dc00781d103a6007415b816d01960674173842b08260fda173c00f003a02dc15b816d01960674139838b03a2074c1a782f500ba33a44e483fd08424f7443c886d239a073474a81af082e393c18889c482db33546d591fb05e902de0e6844702da02f417380b72382295c4e08413082e0bd44e489c512e210847de40b785ce05b405c80b7016610cc2c8905d08ea255c20989ff131a108c29493dc88eb02dc173816d017202f40e694450e52036c05984751bf209745194729886602cc0e780170042074c1c0837f1bf61e5c07580d702aa34ec4a5890913511646a2284d199d633b49d8825d19a10b9e21881cf03a24c3c21881cf03a20b9c06a872305bd0b9e0b684d105ce1d1486c42e785d20b9a272c13d1bdd134600b81cd003a038423acdf50512381a173c44702da02f417380b713a227544e492ed13ae153ca9142e785ce47042098a56870f537c220416d816e111c4de816d076e0eec4ef89e307f6516c4c4416d816e05b44ed8989288a083e06b8dfa840344cc772416d839a02dc74b81cf1d5e111c4de81d3069e0adc21893e1070205b441f90bb03b60e1c770416da2ce080c1008ed90d7601448c48edf09a234ea05bc447071602dc4de820f02da10c41c3c1cf03a20ba49f9872905ad05b605b8989016e276c06b9445070e24bc0b6892f19be003c010842b20ba104c2078955025a277c0878dec870f02dc4ed80d7288a083c22389bd071602cc27284751bf21d1c3978e0129ca382404983870a6237fa272c1cf03a61392107c38b039e074c10784e588660e02107c0b70716073c1078447137a07342728093282d139605b838b039e083c23a89f30cfe005c4f4848f09ca120c75844e5816e262406c838b03a6111c05b89bd069e083c00b867f08ea123c27293e1027227a44c489f30c6e1e240df882d10561f9c462859089cb26240e689db288a035c7038dff1bea4dcc8b3447583a64c4a107c0b7125e0e2c33b868903a6073423a83ab13be103c1074475925e05b61d889e2816f0e2c22380b3039e003c0e8802103a6073405e80b908ea13941c0837f016e25ac4c3816d05120fdc49685591d3a149c0788d35127a04bc26d8e69238639320b6c0b3001e074401081d307ee24b42ac8f0d0a4e03c46a3893d025e136c7348e5b02da3c624c3c1cd142202cc0078017012e46244c389cd0512351c0788f0d0e9a28b24e6c1cd1a6a03c474e874d29f227347504a2da9f23c8c4e6c4a713992846766897185123a524b5cce5051233fa49ec00f004218a4476492d92e224f420b841314220e8c51740b7888e11d44b5892d001e005c04a809707161a1433f86770d12073400e86e527e60ba43978745145a02dc1b58df4945b005c00e80e31c0902de24980b70d2a3a9447890bb03ba488486f830b14593a9636c86b71e6928b633b800f00421a2409987851cb924b62238475125a03c42a180b328921d146a7492d871602cc0e781cd145a3a9475694491d663a743a094f9125a3c2a756c38b039e07343a3873f04ca3ab474a8ecb125b24b404282309d4b35043a38d38945b003c00b8097012a0e2c37293f30e8e1d1478a496b871602cc0078017039a035407680eb145a1bec7528097012a1b944b593f30e8e3a72752cd3914671d1ca724a2d801e005c0e68a2d012a54c469a4a2d801e005c0e68a2d05123a5469a8e9d012e09842709012945b003c00b8d471d9a3c3404b826109c23c8c3d68f1889cb02f422383e509ca03b40758a57039e003c00b81cd145a3a547498d351d3a098404b87470e763a842498ea314663a92516c2891459295e05991c127962742516c1cf001e005c0e6896b012e53c47f8826a92d7073c24986e527e625ac75c8f231e1a1a54502873b1e5525ae3a3872f1d663c2c5168f0e89cb10c4a22842b039e003c00b81cd1bea37dc1448e071bf20bd48f287470e5e53e47028e011c12025c83985311bfa13146ff44758716073c23a896b29ea111c8e080b9039e074c4a581cd027205344bd863714ae0d0c0bb897529e209ac27282891fe203ac0df882b118a47941c0878925b1479621894450e82381a52bc0b9081e25942119501038125ae2238475238202e40e6895b14ae024c4b591e502ee05340bf897b0b823a7c18a8e56a3cb0e2c8e9c1cf03a653ca52bc44708ea47040e681cf071609aca7884e50512295c7f8c7411a8d295e07887410e9a1d2c7f844e5802e073400e91d288eb0e2c23a80b325160e2c05e8017039a00742728a571212474e69a80eb01c237d252bca110ef6295a484c1cf03a618a48d981b902ee0f941bf44e5862e138e3ba8a1288eb02cc94586770d121e1434281cf03a6073475382891e5a3b4438a862923661d1c0dc8f1107ca03c41bf81771a95111e271844688c710ac209905c888f0d3c272890923ca02f411180b3039e073422383b9077a0bd42188475240e03c4231874d0e8e54f479182891d41118e0e781cd08c63aca23ac223001e) (ReplayFast.packedGroup 6 0x76ca1d870699d30ffc8604a1387f6284a274c54f09d114ae213852a949b12945264ce5846e551a3b6c68f06dd1b8e255876c83cf1b8c0f34a6d8c66436a52bc03f274128ce21a8d6e849b09348c24a2d8d4254ca377c3ef1c35146628c86ee835b10240d640078392001a05fc425017d08369e3820c857f109415f4a1787aa4ef2509c41f1c652846355943e93e70fb4a8641e7878a079a4f4c63f215e1f324efc42320a10ac613b82b083ef07dc324467d83a2074c5134153926a27fc00b80210866287c0a994450cfa26724eac1411d11274682b8ebc8ceb0ffc21186330cea10fc076944c92ab073c0e88954939b0e2c2204987930e1102274c0db09d1257e4af80b913c1271620293c49353159c9324993888a37ea2d5c17d031216aa18dc40d0c2a54bc18d93cc92ab10d4987478592ea02bc3c28a191426164448d88bd09c618cc4c947858042003c09a8975015a1e14a118a648f0b02bc33b86890f0a511c4aa89ae92670ec41cc8932930f0e941cc8a0c902f188c1ff843f102e4f324bac0ad12b625d43118987135250744c649a9a36a4f343ba89ae930f0ffca37497b8c6e446a4bac423084226324b8d021236925ae0e981cd22fd24be1db8d30902f1dbc43d881706910bf61a282fd0685248631e892c815b02b449083b1125e252a4adc63d2679255e4418440888f105415940ad815a257c20f8399088d070630d87750b721402056c1c112f605344a58423015a256c1d287771fc6186c4ba40ad839e0ee405683e52985255630a893d88020e9453690788383252c0e0838b125f108c223492d8fa64f7a484d0872885070631b840123a604e4211946f038123e63e98ed48e531764333469f92e236aa2e3c28510d9164630a902c8a57050447c44e38b8a39fa266c00f03a2005c00e94c1083a0f6c7149429132511d631985d308c718543244447a98225d21eec2bb1ea9069605c81a48703171c73f4171821a0e2c0e88427027605c44089021037a035c4ff843522e50dae06b8e2e86bf18cc8694355895647aa18acceb07ed0b9e3bb8a1883ff24d45078677001e00843448785026607fc51a4291802e00840aa42659232247442a888305220f7421d41ff822614aa0d7c419019d05b6a9e8d371d6e089c75040b7839e07347558ebf04525544794405d839e003c00b81d3039a007405b805d02da06bc3b7826508660dfc0ff8e2b0692032c0bb8dad012e1b943d48db683ff05b421982e704ca01e405b81cf03a60dfc09c8381132603640ff81bf0c6e1e5c50b42e78eee06ba135c0db01b22632132c16d039e074ca7981cd00ba073c0b6826b035e088c05b8017069e09946d38da91b5a345434f8317005a07744198839107a1fcc8b383551b6236fc26691891b6a124c9bb426580ba05b40d7876f001e005c00e80cb1c5607340e7826b04ca0ba43a586850cfe19dc344801d06d61ddca2f89f88403003c00e80cb23b6033a0d7c1af0cee1a243be41af803a003c0b68017016e36f40658e2b05ce3b940d78431288a382c10083a5299a2672100c99301ae27e20d7c01d001e005c71582e7039a3a9c7728d03039e07440e9837f07ee04e40d78e5d062a277c5078993084641449e688790bda417a0b6c05d0cee1a241db877f02da007400b8201086203840e881cf05d20b52100d4451c163b4412e8d4b01de25fc788416d80ba0edc057c77709c5017605b81cf001e005c0e6801d02da26f4057838b00ba032c6d38da9044e34544c48e770129017605b816d015e0e2c4de800f03a2005c00e834f05ce017417a8989086239dc71490e8815f26f40e7800f03a2005c0e6801d03b2032c067862904020d7ca9a8ec105ce1d348f0874105ea148c2188735015e0b7a100c00f003a032c06789bd039e005c0e691a305ce471c4f191df0742277a0b6c0b703a2074c231820119aa05b44e4842b07ee103c223416d816e05b41008dad08c6073c0e984371b560bd4218838108ea25449f88623103a23743cb89d5288637043e989d688eb07346d38677001e074400b8689003a38a44e283170f0a36f2100c46302da19fc33b81cf001e074400b868903a6073400e80cb033a11d474b8ec105ce0bd42188e25070238a40d789c51ca20c6c1004475801e0074065819d08c619fc33b81d1002e1a240e981cd08ea3a542c884311c4a38a40d789c5062a393a2c8c9c1288a409c4c24475801e007406582e713920bd40ce8475082e0e944e2447588624172231c16d016e003c00e81d9019606742c8846308e916468fc8ec088eb003c00e80cf039e005c0e981cd05ea10c4897838108ea3a5c8d191c7013205342ac80e10d9511d6007801d0196033c3148677039e005c0e684752346089411991c702fe3adc81a8eb50e9644cc3d58f3888eb073c0e6835f0e963ba20ecc1cf039a369c6d482251b5905b605b81cf001e07341a781d91b4e36a40b6805d0452089c6db8d1523c61d3439a8db11b6614c46dd416d82da270421880b7071611d41da90c7139111d605b81d9088f271433b86890efe1ddc6de41d982da0e2c05b8677039e003c0e88689039a007406582e7088e0f940d7841708ea27244e089c50b2207643bf87771d763b448a284410e9e1ce43a5887f1e220b7c79287ff01aa03cc25c954c8b23271433b8689039a1dfc3bb8ea688eb003c00e80cb088e)) (q (ReplayFast.packedGroup 6 0x8d41148d4d049a3af201bc6b3009500ae1438f27006e3b9c0a1802b00bf08cc050402b806e3b9c1438f27066e050c02f8f05006e3b9c01582871e4e397c87c8d4d2452129caa488351d51050e02f8f0500563b4c2698f130a623cec07ec7391e65017e01584c100be02869148ea88137496c743405f805600dc77382871e4e017c3838d4c80bf017c01b8ee7050e3c9c04d8ebd06da08c204dc02b0982456202fc0371dce00ac76982871e4e397c68386b90d761adc7828ebd1e66130411f914d121a46bc1678ea91d0e15ec6a6909121be01540af80fd069e050a01bced3050e3c9c01b804f8d72139c782403780563b4c683805f1d7a091c04d8d4d006e3aa402786b3243247cc03682071b7d00de015805f1d7a3b4c123809b1a9a0a1c7938235014236fc0b189151e66060401b84c109a6081678281c98a623c4a0c0c2871e4e00ac76982470136353411a8e5f030212e44068f132176147c9b093851e6d00de769805f1d7a091c015809b1a9a058c48a8f33050e3c9c11a80a11b7e243c79786e90d2a397c01b81c7139e492447890bb11d24d840ee875d1e6e0c2c357878282c70a1c79382351cbe00ac036807500e238347828e87094e03bc7e48f130fe2134c85d902b0391026e02184db0312026a050ced300be3af4123802b1cbe028479b90f91a9a058c23f8fc901d63a1c70694531441058e76982871e4e397c0c084b9101a3c4c85d84be81433b4c02f8ebd048e00ac1438f271cbe4d84419880b014206040b18d4c8303124c12384a71e0a46648bc890d22ba3a1a050ce5f26c220e43f9805f1d7a3b4c0508d4d1f922b6c79d8e8702ba11248c8405f850e3c9c72f805f1d5208a40508d4d00ae0a140058009009236fc0c08f3726c220cc41e820501d60adc0718e0c83030a140248dbf00be3aa41438f27045214b40508d4d0056397c683847f01e23f2478981811d0d11fe1438f270d2a23d2142c05f1d5214b40508d4d005611fc6df87db1e6e1abc23e84d305091f6e1438f2704521a543ed8e5e88ff017c75482871e4e08a429680a11a9a1a5472f847f1e6e1f6e8f6936088ff0a1c79386af08fe147c789876d814e03bc70640a180560284769452d80be3aa40158ed306da353412e816286db124c1438f27045207e40158057094e12e47828f1306da002c004804926ea36fc25f8833107a081415b80e3133512fe01581db27063cba1b6cd111e5e0db41448dbf0a3e48e21b6cd111e5e0a1c79382291cbe00dc0fc8ed300fa20cc41b883d11ee081439d8f3313361db446784ff0cde11ea02fc05f092648a2103c0eb1c19058e24981178312027202fced300560a1c793805f045e045a02fced3009e1acc12981f31a0e07d490a844523e636fc9158f3700560a1c7938e5f00be045e6a680a189b6459202fc69100be23d456d405f82ba057c1e7836d1d0d00ae76982871e4e3c7c0b18ee7022e0a1c7938ed301423c140b18ee709ce3c7c02f8d4d1cbe00ac6828695046a12fc75e80570a5a21a43f887ef027242ec41e818d03ba081c185834f0796112479d44bf850e3c9c02f8d4d046a3b4c0508f0502c63b9c72f8f1f02d612ec8cc8247031a2a6c90b84bf059a3c02273c6bb0d6e3af4799807506e3091c48a4163850e139c79340a19e3e0a1c7938d03050e3c9c72f8f1f00be353476980a1022f3aa4027922b1add02861c580590d7212040b584bb0056341434a823501121fc43f78f3b217643ac22481dd090a4634185857d10d23af412383710791017e78f8ed3050e3c9c72f80431b663aa434a8dbb1b6e3c1435c87ad1dce3cec12e8e070892224c44a8899100a42ec407884300be3a1c0be9191079e3af41a7822922cd017e01b81c701fa017c0b1857f23161f6c1a780a107920c2c0ef8117050602d40d180cb1b7d381e1438f270d72010c8c691f11d0d36de6db8f1e9bdb456475e4db7850e3c9c7698043098a36da6ddc0431da60a1c793849309463c146dbc0691a6202626d9c2871e4e3c7c68184531adf1e9c79b48cf897e0d32195d1591e090a1e769874b1e750a160788f1284eb448c6df41c9a6c23cda031c06304c24782053ced3065636fc02480a71a9a018c0e48493096a026478f825d21f20cdc77341c980c63b4c02482290d761a5436c88f111de42ec41e90cf1e0a131404c809704ba3b9c86f83530391029e1958dbf1da6029c13a8f2f04521a5406a8d05005a12e49c7954d11e223bc15b90bb107a01f40ee8287050a492c2988f0500de448a195c32b01e23532195c32b1e0a14c47998ed30e723cea383d0f9066f1ea479b432b808608a48ab84c51e661c1c95f8f2e8393397c0bb8e868007088c6b78e5f00063cdc19b9267067a0cac7738073023708dc6a6400380721adc34984570eea1dc43d387770f52233c78f8ee70392000c75e811b21163a1c0af91a71a9935be91e92611e6e0cd43d48ee69a8f46bc7998ee7049208cc754804127723cbc27384db09c23bdc78985030f523cdc91e9211067a0cac72f807300720a0c7a490890ed9139e3d68f1e86673c7c68387ad0f4e3cec7738f3708a63aa41148ebd09ce486c199878089cf1b543a784e69a6f1d3c79d4d3184ba340e3d68ee68023004472f45f98c3e13d42fc46f3801242c228ac0ab0a2a1bca67fc2e520b533b630685930ca2178a383c5070d36) (q (ReplayFast.packedGroup 6 0x3532033c0671d7a088c1438f271a0e08dc11a8ed31dce03f4754403780063cbc01a80371e660a1c793802b1da60ccc26784e10409019e1438f27045e08a46a680a11d5100de1438f271da600dc75e822f045235349dc8ea8806f3b4c11182871e4e341c03380fd235e3aa411a8d4c80073b4c01a802b050e3c9c0018ebd045e08a41168d4d1d523b9c19980410312133c27088d51e0a3c4c2998e0c800700d401582871e4e000c75482351a9a0ccc8d784cf09c208147994003806a019c111802b1dee0a1c79386931a0e00dc48a8f330dd248640238dbf08da1424445888d111e23dc403836f0506000c0c08f0480cf0a1c7938ee71a8e046a01bc223050e3c9c6838013001201b403380751c1a353478282371dce0a7c0a182950d9a00da0a1c29f03de07cc192866f0ce20b2c10d828106cd03f635682a3273607c40058009065e0c9410f82cb0cf20a041b3821880c300ac77b82871e4e1a4c0b19545054e48c4754804508de397a01ac0351a6e3b4a02fc2871e4e1aec6f64035806a35340158ef7050e3c9c017805f211a4ea478985051b7e3d2479780fd09fe225c0778e0d00c23aa4aa28ed280c342ec0158ef7050e3c9c34981dd0ef2018479b40fd850e3c9c1118235273e3aa202fc0351a9a0a1c7938d07107e3b4c07e8223046e08bc11a8ee71d7a3aa48ac8f0503023ccc02f814300260024955829f0dea0d9a0c0cd070a6e3834166806d234248620b1c05700aa3af48cc8e8681fb03f479d4143850e3c9c15b82cf23b23af2027c287009e3c9a07eced311e200ac77b82871e4e1a4c36c86b701f901f632e8f3a80c3423485d922321ce13fc14185ae806b3b4c0158ef7050e3c9c0308ebd235e3ccc03e81a71b7e00d471d81179e5e029e3a28f3a80fb0a1c7938223014e3aa41198ee700fa045c78f407d80c23af41438f27014e3aa41198ee7049a397c769807d1e0a1ae40158ef7110a221c875918d1d0e05f473a40a780c2090c75e407d9bda018603e8ea9050e3c9c030822d1dce114c79b8ed322ca0602030c07d1d52018479780a1a7723b4a030c07d1d52018478294e904aa3b4a030c02b1dee0a1c79386bb0d261b64478908d08da36fc477883d00c2433c06d8e0c80fb0a1c79386bb00563bdc114907d050e3c9c114802b1dee00ec85d807d211a4ea405087051e5d028676982871e4e08a435d802b1dee1a4c39787471e663c4c8398a051b7e454c706406389365522025d1af1e6500ae0158f27009635340508f051da6018c39a8e0d006f14dc799402b80963534015814314ae00dc0c38ebc806f02840258d4d006e136c78f857d1d0e058c44c88430286029c75484931e0a00ac11491750d821e9c773834f1e6e060c19c83cc830f0284782804b1a9a00dc26b8f131da646bc2988f3282c7050c0258d4d006e136c78f849301423c1435c802b231a295c74341438096353401b84db1e3e34c476940a7806e012c6a6802b014e3cdc9da82dd068248f480c80930261029e01b804b1a9a136c0c040a1809635348c384c5006e3c9a025c04b050e3c9a025c02b006e02849da8f370096134c0c040a1814e012e789804b1d7a03bc706806d0141029e01b84930056134c28f851d1e3e36fc79780a71d5208d49b8815d02ce081c74340a78a36147c01b84d308e6012c75e8079005601340508143002a01c40c988ed025d012e01b816308e6061c01580a700963aa2053c0a70fe623cc11786bb006e124c9244163806e00ac9da8f370f4e3c7c26992371e261db475440a780ae08bc01b849300f200ac0e48ea9005a02240ae80a709a63c7c0b38e8702c6081e080804d0a3e146c47690dc8393061c01586b30097012c1298ed2830f00dc249802b1dce08c47698ea90392061c6df82a105ba0cda0e4c02b0fde20f48ba87a91d0e3cdc08093b505ba40649bf41878052124c07893771e26134c78f40a181423b4a0a1c24100950286015804d1a0e028411b82351dce486475440a1806e028479982cf06e23b9c3d68f1f09a63c4c0778e0d01e209d2050c0a11e0a1ae401b84930056013468381431e3e1eb477392191d52061c7438167231a224451c4187a5be00aa0b1d3b51add050e01b84d30391028601b84c11e3e00ac3d687a71dce4a1c79b405f8446245476940378056489c79b87a901423b9c02f80371d7a091c76940379dce00ac9138f370302017c769825d1a9a015c35d8143006e00ac0268d07030e1f7495f8f2f014e058c28f85130a3604140808dbf19da3a1c0ed93711e0a39ec419414380be00ac6838ed304ba353425d84a709723c7c7828f13030e058c3ee81050a26146c676405f80be35340a18ebd040e129c1954207806e00ac9138f370eea2fc20a1c02b244e3cdc0a181870301050e01592271e6e050c0c0c7a71e3d050e0a1805f1a9a00ac0268d070fba11f43378181094e12e47828f130b32123a0c0c02b009a4afc79787dd00be353402b86bb006e341c54d80a702c6147c289851b020a36fc67681db1e0a20cc73d81011d0d029e78980a71e01050e02f8d4d005600540a18f0500de3c040b1c04d218a1f7409783310a3e146c0dc4143802a015c35d802d006e00ac9138f370d22129c54d876d1e26050c706806b1d0e39ec41992472189050e76985370e763cca02fc02b0306027201bc02b0446017c77380371d52) (ReplayFast.packedGroup 6 0x19dc0e7800f0d120074a44802b00ba00bc0658021006e257c10b9398806f3354025844503b1008602e81cf131226344a58021132d00be00b86890cee1a14175867f291200ac209826b039e07346fb8df5006e08944c9402b85e20bcc17589c1130a26f4139840b01ae01744e380bf10364fc40178950804302e40fd8da8802f019c010805f002e026c4e4401780be019c010800f03a2005c00e82e905de27fc4f1805d143e00e40378a0f0056054c714406f884a102c1398d090c2a0be404a83e28073278c007801d00722592033c0210c2a017c200806705de0b9403780ad0142270421093cd2a5e1dbc3c2810d12d5028602f8021013702dc03ec54f1e2901be68584010c2a106482e841d0135019e01084010c2a017c02e806700de01f420f809b887e025e4408095917a110a03ec1cd1d56073c0078017138e27840eb898b141a00ac04a406f801e007405680cb1b8219d405c898880cf017402f81cd00423aac0e78ebf001e007403380ad019637044af841f06361e1403e838b102d019e174805d00be07340108eab039e3afc6848d0b08021854033806f00fa0e2c04b89f9141a108413990c306a243d204bc00f03a2005c0e981cd003a105c1b28345083a531203ec22308823ba4440825d04be22f46a78f29005a1aec34a81dd217623c492485550b9e1932037c9db08424f343ba89ee80cf0ba402e805f039a0084755861500c20e3418b94d713f5018696b84408043017c0108a3f00c227d4019805d1432289420f838d05f24f7443d806713ae0ba45038d0928c5019e0e6947880c300840338a3e80bf008402f8a3f00c2019e17782e513ae281c210803314320e847ee8a6480c3008402f8745147e100451f89f50cee1a24019805d14320b9c3bf8987144a284c17c8d011e5a21e420f85c680bf1d3c39c81cf03a2005c00e805f086a038416f405f802e0074071826b0a9e3802027c41529b90086010804f0fa640244ba4059883e3f8a027c059004210040279477124d013e02c802112ea19dc00780170d120074027809505de097402e877d126638ac0578ee4809f01642d9802112ea017c03084230c4e10041d8843d1a7604349f2804f0c1601741e54061876213344d7405f92ea189c042805f00de268a02fc42308020ec41c494c114c21764524402180b219dc007801700421a2449a805f033a189c03085b3133a28d447681ff082e4f943be94c30eea235c6a5808302e227241db8a1e80c3017c02c862700cd017e02f806080cf019c037c55d2305019e49a800f002e025c51480850baa350a030c05900ce01844b289350cee003c01086890efe283c096810f1cb9019e4b280b303f901864b281d1039a018405c80bb13c628bc20a87110565018633b86890efa36f202cc67f0cee003c00b868903a6073400e8059265e25d44b2805f00c2019c2ef85db0efa11f4514848f1fa6105406589e3017237746f184951bc1019e895806180b24cbc4ba805f12ca07440e685430ab61d1c5178bfd09ea02ec9a0844713c5017e3ba8a3480b302bc33b86890efe015e3e98f3880ab1f4c80440539f523f042558fb4809f189c007801d036e06bc48f404ba3d2076201cc0cb12c500de66f905c806b07ec710402f8826067433e402b882e049c100928a804f1854855401184da0104133400380563bdc1438f270006124c24c84ab09663c147898d4d00223b4c8ac84cb13a100461438f2700563bdc00184b31a9a12ac78984991e0a004475484cb1da500460088ee70006124c0158ef7050e3c9c24c8f0500be12cc6a68069095e3c7c8ac8ebd22fa397c86f8833107a0d4c04d4011850e3c9c0158ef7000612cc6a684af1e3e124c0c491631da5000e0158ef7050e3c9c0138d4d1da600e478980030fe242348b4811680070a1c0158027006a00e427884eb1e2635340778e0d00de000c02b8ebd0da600da001c287006a00ac013803909d613c46a6804b1dce3bdc7938ce51d0e167c01780031e2603bc706808901e205740b48dbf05220042025c287006a00ac013803909d63c4c7698ef71a9a00bc0018f27009e012c47888f3211a1fcc9d49169206613fc7978dbf00c23c02025c28700563b4c0278ef70006464c7934039850e3c9c0138d4d00563bdc01780391e0a0164001804b0112057435c803509da1a4c36c88ef21d612142bd807d0bc9012e1438f2700723c1435c802b1dee000c3fa40399da600d41438f27098e3c7c01c84e71a0500e601a84c71e3e3b4c0158ef7004e35340178003050e3c9c01c883f108242343f988970f5a17347738163011100e601a84c71e3e0a1c7938003004e35343d38f371da600e4706806f0096014c6df8adb02ba05bc0b3816b1dce3a1c72f83392332040475e91d9056e038c005813280a73b4c0138d4d050e3c9c46c91232a963af2025c02b1dee000c14387f51e4d00e601a84c71e3e0a1c793800300563bdc3d38f370fea009c6a68003050e3c9c0158ef700a6222472f80eb246236fc0ae816f02ce011477382b51d0d00de02a90970b3e3a1a013ced3000600ac77b82871e4e1a4c0538f2f1a6e3c4c28180370db20d549bc88f111de009c01c803b1b7e423441e8e5f1d520a8423582dd04aa47bc79b8a57066a15ac7438ee71e3e45d40c291e71d7900de1438f270d761adc0258ebc8007000c7978067006e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x115c22e845b0c361dec0c0417182e2061c4a38615030e251c317892908ba116c0cc91ce845b18540dcc401045905c60b8862f0af6117422d86150372473a118c615121241e2116c45d08b607dc1ef91ce8033192400c850a840f285c1b0417182e2061c53341f38e460b820dcc18708ae116467c8cf303e633ba0b8c171030e06e44dc41f38982178a0dcc62f037239fa0e9c187034e29020dcc25311b9061e10381b9030e08cc0e9897d046209320e9c1d303e608b41034231a566179a0e9c2330462074c0c385b3049a16dc804896c849b08cc11881b9201225f2119c24d046606e431c89b4849b081c8598717032e07cc0e9845d08b2116c8bb88af0a7108ce126825f0c6e074c30e81970466081a12fc5b903a509360c389a503a607cc10385b7045b42cc83787170f1208b2118c7d7040d07ce103854303e6183c8c041f3840e1f5c0dc818703e6293c2a186670b66081c83791810f12189c4b681970c6a08120f9c543040e4604313862503e6150c33385b3040e08c431a8233a0de1e2410242318372151452e41f3832e15144b941d383a607cc51b422d88ba116422d86350a72231c2c3420588ba116411941f3a0de1e240f989770c46065c0c38a4b0372298c22e84590b8226c431b823283e706e40c387d72566179c80441b983e6176c2d98231049a06e41028a59127e08b444d8253916e06ba102c1b9049a081c0f985db0b66115c22d8205128608b444d88a304a625dc92e80b30c3e142a129c45708b602ec310850a840b07cc2d98619040a22ec0d742058372093410381f30bb616cc22b845b113a229c116850b016602ec92e892283730934118820703e6176c2d9818708ae116c5228939149618640dc81af12da22ec102925c849b061c118854d0a922912118c625040e18ec3ec855b0cc906be22b845d035d081e0e98187145615340e9899f03a6081c4ad8a00840f10a410341f383a6061c1188a2b133e4bb43e98a312012436430f855103e508c631d82310fae2942118c457030e08c427f824d0fae3c8477c807b08f23ca402184bb1a9d0936118818712da41b494789ea83e709340f98960849b115c22d8cf683e7109c0f942318fae18ec0c384571e423be433186670a3611dc3ee8a590d5e39842b78f38840b229c059850a83fb117422c820483a74bb40e9823103fa26aa123d1df128508c60c381d325da291210bc141209e11542c441fd8a9a091a0e9c63d0fa64cec0c381fd03a60152100c7d309121b3c11841fd842e08040fe855103e62532100c20112d9091e21181f2848311e423b8009241508fe22b845d25121dec87f41f381b207ca10bc4210846263a0e9c7d303a613fc0c38216846704b491d41fd8aa207f2118c71f135908b622b8459010a12f2115c421043f1ddc1d2861f1fc5074e2d985db03a6069c4a141d38b66061c10f822b03fa074c2a88a4a8457069c4bb421f8b6613fc10f818708ae11641d8822b010a154425e889f10324cb4a06422b834e292a10fc627033a1f4c0c3845708b248e41159235043d08ae3e9845708b226b42ce8fd4843f164c7ea421b8fa640f44d6421788ae11647838ef90de611e2103c0dd03e5061e2ae8186840315240fe41ff8ef20c220e9c45708ba187408885750e49061e0c385b303a608040d3933712ed074e2ef81fe830f081c10b863b030e074c4a642178402081c0c389b12792508c89d891d132a24a444189c31332083617f83b92625081e1008187136a26c42dc81a6840b04b446185888373188c22b845d037108060c3855d133e061c10091810c4e25320ffc187125210342d989b103fe4a9c2bc42018fae061c8c086670c4a16cc4d889ab03fe550445f41ff8c46115c22e87750ae506e63ba81b927c507f622b845b023a18848b041f388b2116c31c90ad038505c631b819908ba116c2dd917702e107661d894fa82e3230c0b841d38c4e19820e8c7752799061e0c3896e839f21cc40141cd8c4a427a0e4c7970b5906e6939881e834f115c22e87750c3643fc9e44187833216cc2ec85df034e25144a186370c36061a0d3c5d9034e22dc0dc85b30c6e05c4465883127a6072430781cf146e187c0e68a58839f066422e845b22ed07362ab9180839318dc0cc812c837316cc22b845d14c606be3ba861b0ae5069e2ec85b31186069c2f681710c36298a0d3c5d90c72230c2d9819902e2298c0c3c45708ba116c3ba8181a4e621d20b8c45d08b204f42c4416f81060e9c0ba416b8536504a0b1c5d32a2d054e7e28d9504563d82023c27707ce0c141568cff008e00920a1c0d9037e209c941412f884a4bca096c45b08ba21ba091c431236103d627a81c3105220b445187ff0fce142c07a849b0a7500de1cc839f07262afa017c02f006d046e022942b025d045e18587770f023b92080c033190d03f620c81b881d703ac07e8a77022a2b6207ec10f02262d42075cb3315820444641400f801e27a2071c00f1c91038600790ae816f003c09140af801e1bda056c00f1c25029e007820c8143003c6bc409b801e336a037c00f1b71019e007868a804b003c012405f8aba199a007c00f12aa51141358df880bb174c860404b83ae0c8a01cd105218500de4a78dae805f24ac4a78cd680573cfc7ae8f47044e35d2010c55321990076319911a802f1854221400f802e0bc417586850cfe) (ReplayFast.packedGroup 6 0x186c3ba92790f6205141fc838b258e2c6a125c14916b22bf4859895b0e2e2cac06c824a8657036c192c0bb0a920c6e8089250862f052412f821b8292256c0a483171766317407291b51052244c06b855b0fa632ec3ba92791c8e0f5c10d8717064d0c5e0a4895b02922ecc62e80d7196e0c5c07285490fa6390218bcc5d176610a406b85430aba32c4042863927a90c3e91c87dd123d0ac617282b085fb41e463e42ed81922122173c01711ba244c30a81450eea32ea161ca5305850b7e210827327d24f72167c7811e390b361169276856750d4716429ba0f2305a0a4c14905362ba465f8bc70066324c2118529136d0a6e0a482b305360ad630a94be8537052414d82b3059a30a42a782e504ee0c6406a86330c2a192c46d902103860f4c15a42cd88160ad6319821d19750ace54882a317650a9e20f8ba88547153c0b1429b85361854a5f8c5d053f0d7c81088db002d0a6e5d98b8f052b430c13ac881117a005a00ec401003908fe33a89fc829309d45748bc70066324c0a4842d0e460bac3ea93db1216447c04f862d0f120fa411f82d706e632aa0a4cae902924a3c61d414998e209cc2178bc701ae1f5488480e50ff2206c4508df91292503c9f882f3199a2d845ff8149210909d613a829185d62b942f28ec8850f41e459c42859f2e237213ad28f04ea2a4455c8aab085229b4274878b15c247f453d427581ca1f54947842f04ea104c88f844f05e636245c78b7f16de4c6c2a780db01062efc7008d1d0ab2458a13ac0e5251e0a1414382f3052209d459588ab17b509d6319835f105220749af827516110a463198c0d04ea2f3a143d28f223e103c14390271656311c05c854f01b2365c2e88e0101a2156463242879636303460b835f220e4baa142cafd171e13a45bf42818eee322a13ac54f04db035c214808327a909ae7a983f684bf49c492e8627033a18f4859906f23021454981860c84a7024c9b540478142011a123c42b0776112a11fd41121a908ce20a81e105fe0bf2116d4ab1235058e1d88162825b1854096421da4f2421c27141dfa0ce23720e9c40f05fe0ed4a8541b9886a09dc1fb8277086a1c8c17293c120ea0a643b586d1014233fa0d3c72307e210d4172907521364f0420882ed29224502096d2dd210e117a00cc0e51c1d000600080190c2e065c318812d11ba005a0c3c6af08ed060621087008033061c5338001030e508c0198a1a8003061c0008181148200040c3842f14ce00642e68947034e4f4450d41a7830e0004533861b1372066422e845b03a506060c3800114ce186c4dc819908ba116c0dc93c882331f5486c40c7811e0c3c04580248003000400c85c512ed01661fd95388093030c06380248003006400085d3030100163bb80588003185400c845708b6069c10e822d251602cc0008919114e151c2854001843a00641168127082e01248cd8a232516069c27f815d0c2a0674000923712d20d2451b838b080241ac44088bd0a490006185801908ae0014000866b1ca63bd408c87e110721e743d58ef925ba000c76b89f103be1f140b58e988093006410e822d251602cc093830b034e13fc0ae8457000a0004335876f009233bc72981190fc220e41198591248628dc4f881df085e3a6415090608467185422b845d08b6244448c8873114e190c285422d8f02185422e845b142a41e43bb891b1a0226c43198870843b171400c40498092445a0d3c1a70c6617144d841a782ba185422e845b0b8a29641238a15136241e40cc92bc830317144a140198032061c0d38a6b030226d20d7c6311fb1069e0d781810c7e11640d3899f085e1f5499d87cd131e039406d8e450b3a38e20d3c1af034e085c10e838b07320ec45118797086608b490f8994845b0534494421d8c6208b210bc61500c30e94030420592ae24720d7c187035e26e20fec797146506be0c381af03fa17b452084010846061c06c80330386286c81083a520e107f60c381af148210044dc84230066286c1d2880120f106be31f818708b2116c3ea933b27b6282438b80db14ce06bc45a88ad0a8218e44dc41d3a0f206e6488863910e50606319823e82e31004a9c40198032253400c81b912ce10bc0cc8181030e2604317817108ba116c0e98139028225841de820510e61e24488921f20f225720e9c0190302061c4c0862f03f906e600c8187130218bc10e821712c20604219842308ba1164a718649037204e446d838b1182529c3c481d2843b00644a641d3a43e0e944ae41818032061c30a8980803305c40c082330032074c317826b08ae116c10e8a310aa6191486888dd13ca228c20c931f0a150876317845d08b2118c0dc88db11ba230448994a70f3e16420e9c019030e074c5334019846609ac0c3845708b606cc059801914be08742a4850a843b061c12f8a66803308cc13580190a9e18bc22e845b043a26aa00cc62f003206ca119c127030e08cc092826b08ae117422c845b0c5e473c67c8cef04a633ca119c23314cd08760cc821c8033154c22b845b01660062135c1870c2a187c52f42338466286a12fc8a5117206ba129c4c108f106060c08170847f066411f4181830226c40c091df04662652126c88320a106061268180842f117422c8216849b0664317823f88b6117430a91ce8303061c31a89b90332299c0c091df143508ce30d823e8303)) (q (ReplayFast.packedGroup 6 0x1d404680a11db6157c3a787490bba039a050cfbf08a63eda046c565024e10643c4878f0f261c343d887b501420fcc3b786d5267e082c0f5923701c21c7437c84fb0bfe4cd40dd82a10eaa157c2ee808d090e13b203ac6412032153c20c82c301ca159431f83c502d6115c14d928b206a000c06080c50bfa10fc2d885ab00ea121c2af8e7d0dd63acc1ae874b054205b45f2416b878a40642a7864d11be1f9420c82c30aca049c31f819d0f121e3c3c993210f621ed4050876f0daa14743e2928b206a03140b585fd24fa11743a785dd0b3a0624a3f846b08c62fa228ec54f08af190422b427b8a9e545a0d8d0190c2a153c32688dd11be244c3f281b10c7e43dc86c87390a4906c613d84190362000c31f83cf03c20bbc28e85250fa20fbc15686fb0e861cf4785879b0f6d149639b8ec68a3b0bbc0f0863f1e2a40ec3e6872d07de406a0d8c63f0f121e3c3c987b101421dbc0d883cf04f73b6c97c8ee8836306740f08727279e0bbc80d80c1036209ec27e860d0b2a3b2228dc3b1074a2af2285c3b1074a13fc561450987620e6456584ff880213a6318821c89cf2b1c1d58c72899b43641e58fca89971ddc3ba8c7a89830e7c5f244bf8e9e13aa25ec5fd2419123e15880e486730ce40a9447fa83e3e3a237c7750aed11b606d8e4688d710649a78a1088c74d1437185831f9d117e326935301f510fe0a5843e818b0304062445d829616a4034818c88b701a4a1843e384ee0f8a22cc5c51761115e7908f1508a717742af444ba5564c844fb44478eea1ddc5cd42c385ca09dc31f84350e4628cc3c78793058510fe0a38024887b051c08f818e87c70b9415540b1818202c42ff80fc87bf10644ee4379815e4f021bbc015001204ca0afc15f1ce10dbe01f92248207006c081923286a72b949718ae8866703641c343318a9e1932197c5c5186d0cae40e811c818b031401242e791ce220ca2542a785f20e4c87d428786ee1dac8804281824e3f5a027c4050355001e027895b000d092e0218194800f0b9c027895b000d069e1728298800f013c14080070802092c97681a703020cba0d3c33318d5001e140804f000e0cc459540078fa6001c99781a70f0203941a98e468503013c9768281169631741958cb68503001c0278c5d265e31f43bb80db0f02085e0728e0a834f1ddc3ba8c8e809f069c02785f7178d013e0d38281042e013c143842316fe4d6c57e404f84ee0b94675828708460a9c57e804f289e2e7210bc1a70502001c0ce836f050e108c5bf93f5177e477c10b8b9c86df1c8c21a827705ca106483a8287054e432c10a82c381420a6467f40c78dc20ba4063936a8503069c1408c7100722f1a140c281034d0a6e20c8378850310041258280850f1004140c275087d07d60249084834f0b0c17e81f50066324c0d38c3b050a41245b041a78faa069a0fac00703ea0a142a7861505d60a0432588dd103a244c47f8615050e4fc414d428585d627620fac00703ea153c208836f05d60a0430a8287050a192a140c62d04371f5499d41f586de1044175842d05621a6410d895320c60f5c0fa8ec70aa60a020fac2770e6e1d0c16882ad0cde07d21ebc7811da10dc63b4860c850f185457e9095050d0dbe171893a85fb0b0c0038cbf06e230a41b78cb70c2a110c9ad88dd1696244c8ef82fc86e30b0c65f836f196e1854388837107131c8c21a82e504ee0a64315437198fa008e011844286df0dbc3908c2886df154c30a8277176618cc32588db11ba408440e8913047641e45a58c7d033a1064a6e835b19350db6221882706b50d9630a864b06ab421c96e42c385860b9e3ea80e506a6383a166c411258d0b0e65f82c3059a0b9c61442cd997e40645a5854f05990d4e06c80db171d0ce611b8d5a859b32eca6a82cc8587001c19c928f05850d46205821c85871f540728d8905850ce665b8cbf0aa631741a8833916950d462a9861529aa193446e88e112261ffc83c8c7d251602cc66943398176036c18d43178c661fac1af42c3971e2efc98d8b7e8437049406281b2840f13643a8401981ae00620dec207037a1e244169021135a217443c87170585081e2118397027606f4416882b204221744358879040d001e003814904360c5c01c8a90866f02ec18d431792b62ae213fc27f0df10a9e21182a6800f001c4ad8148800f0524976800684bf02149ff40078292086c12f8317065e4fd401c8b7e800300040034335800223a2199c6fd171d097e12f833322763322199c11d103a21ec9eb425f81ca097c18b432f80722efa18bc24b08022e3ca0e83b10d0d097e861887920420cc412f832f08661f4c18b918e866300e457e43178866430c43c819d0832097c06b9109076238d4138913084bf092c1d894c11785092e2118421171d086e0a4895b04362b540a48ab91522035c214825f14f61f64072941d105220749f883311555086e18b821b04964bb40a4433185e238c2125c1490496256c1988c6b177e0ccc928897110350cce31180b918660bc4675841101ae10bc859906f258a1c7c8da8829105a207442e924d19160ed415983c1194a09c40978bf8866308ec41087ff0176103485987170662036431c8f86865f18e4197433199a62e3a197d0d321aa314a017c02f1255092e0a4824b12b62bf459591b5105220ac837892112261f943c485b316ba) (ReplayFast.packedGroup 6 0x7640b8859315120c549fa8a8082e301d431981d90b1207f418a85530c26192c28488e711060d940b88aa488c30ff423041d9862a01d40ec85930aa607f42428b7916ee107c27641d9862a184c31985530c96239c441859300ea07f40ec851a8b5341e45ba45a786ca2d8a2cfc4312219166e1b28b768b3307f403a4595a1a22de22c9c0750b1318fc10d456f8eee4d021aac5cf0c8901d630a83550ade2ad403a8119189e174ca958b8a8b0f18c41a845838a9e0c5a285cc43249a2c9a1aac55306a913ee309850a86ab01d418a856f09f61f5486c85830ba60d5432645838c26300c2e9952b16e5091e17982468aef37042bac0bd29ed15c63ea8f208adf01d42b5c0e50faa517a2b4cf090e9e3c822abc40d0aad0f761ee8e268363380c0d88f1a8aaf101c57842218442169a2aac0bb017a2c322a3c5d30b9e171456c45418b8a2ada296c62f0a590b0e1d982c287bf0f141ef4539862a001a29bc431125d14ce1e0878084cb0ff4132452d8c2216d2294c4232359029e17480a680bb1854210805c8a4b174c1d884230c2a07de20081f680bb100402e4163a5ba2a9a03ac54f0a4a1954292807502c62a3203ac52500ea058c54140758a4a058c01380751501009e21080268a4b149462c8b870c660d9403a8c048a4b185418a83172969146e31986150c96236c810851b11ba244c28490d50a3b4b7460d451b95a2435464b434b86961bec9f6450b86ca4b7438285f524c514265688365154d13ee2428aa2804f1c1401344ed8802174c1d89526899b1084828448787fa43ca242c63106c9011e13b804688ff23447f94315a51e01d212bc42b14d1057e0af8e8e80cf1b84033421584ae19a4155421388fe38c2023c213062a0c1c10a8046870b485ca0481c9829a072219cca6f24ee2a7a17dc63f21ed0b0e1cf83ab17bd09e60f089ed2095088611085a880ef121c03b4237a2b249ac1c2422d8086445a0a9c153067235d41178f5c82673d0c78e85711ddd03a60cf883a81cf033417d40df81be35c409940b184f202c2069d2f10f7d025e27a80dd277d01d60748075082a0b0a03ac61501a603a41068097046e034c074820d012e01d4a57854f0c9a236c81080e715ea08b45d842378bba08dc17340d38a9e190404b934b01a612142f585590685121604b82e781ca0ab470140d3812e4d2c03a854f0c9a236c46e9021103a228c069835f05cd034e62d8b2301a631621c0c38111624f8a1a1c0e5055a3802173cbb115ea2a244928bae855b036406d8b8683bf18fc99d4197875e07da04bc0e9082a0b0c0cb823f07fe03a420a8097126e2e34a9c934d170a2d9417f83b703c2166c1a1876f021a403440f881d1172237497085f309c5025e0cb8617012d065e074841500ea077c388819704ee0b9415681e109f64d3415a8aea832f185422194bf032e2bba0efc07529fe110ca5f88dd12264f2457d41978ee6239a0a8c63109ea151c29d40e981d2077c03a815109d903a60a88c7b02a2153c03a822d1661034e30b81970c6202ec27a80e90ad2034a0a8c15100ea1214266861705ce110a266c617047e0ffc22188dd11ce2074441900d138604345c98b9b0af22a142ee89cd2745121626683a5088221e48108f65090913ee31888791102408445e84e31eca2bea266c2b515e1077e30b81df088508b693b85c50459115e37486b70e361b620b5c797070905462a7815100ea133431984ed0c2e192c0b588db11ba4084489845720a60d6c63981fd8c7e07f2276c46b16610546266807515ea52ec30b864d11ba244c0a844cd80ea13342119359047e108c2e78b3309cf5074811926e899b01d424284cd0c9a237447389131106414c31f89c321862e4c0fe8b82899b185c22188dd1226414c2e78b96890b2bc4235d31d210e005a1fac2e507e9117691482ae88af41e461f435788ae117424c835688bb3bfc2598d3e88af3bac77884a71a79114e0cf912886bb010c026818c85770e64a7d428184ee45b2105c42324dd06c615d8eb4825710640db40a18c6652f201bc12b006e139a03ac41900ea0b0c050861501ca06c43c086150c7e1164265854f046e036471f90f702db1cdc86c40a18832082c161861500ea0834050838b02da08dca5f8b668143082c10684190586185403a80a1046f116487280e68417185403a814fa69652fca6340e18b8a316a03ac41900ea0384161814f0c2a06c622188dd11ce244c44194bf218602320b6c12703c20bbc14083df13da406c354914e82d7236c46e902112260d7c0a8414f8c2a110c46d88dd2042244c0a7815106be4c7461f4151a0f22e520a7c38b0832049c10680e717622d9c3ba87b703c20bbc37d89ed0559039e1af835b1895038603a84190586039c070412b806e146a073c38b0a1204ac28540e18c2a18fc320857b0a9e110c46d902101c2039c87b87970e6e1cc400187a31e1504ae21987970832067409594dd243e09e40a8814f0049039e073835f15120e7c5d040e795620e7c62540e19e423c542f584df09a6138426384931e523be46a78f070d2608dc35c915b090901d603a861501435454221408da7922e3203ac0750f02132c04690190c82153c78e84531e21023603a84cb0f0218fc2668ee507960f4487b82ef0a9e149203ac6150362110c47388830882083432090190362153c32688df0fca))) (q (q (ReplayFast.packedGroup 6 0x237407290211226380c156808d27a60e5207ec0fd0a82118417a86410a9e088c2b485eb092615643728f151e161d1439c8f0d1e1e1a3c22b44618a9e1182342c6151365118607e86410d0903f607e81d315062a8c2308ab48a83174c2a046859d923b1c2ac85ea8cff15ec32a40fd956203f462c467da94a087462d467794e64d6c5514169843a31ea0b2c775166d057e0af816902ca392a008c267002249120b0cd331aea058469746759626161c5a445ef8ac60a8a232c42504e618c406d854f2272218442f85ef08c9198604186608cd72b4c4c88aa68a3b147464b46698eea2c1a330c54f01b643849ec454b8aa60f62296c7750a590d56318854b06a919162de86448cab174c2de8ab883b318c40ec464b843a2ada07fc5bd000d000607f80008c8f161478346458c2e33a2315c2f9080621ec31588632865190e2188723286e50ba18ec2f9084a0c72315c87910f621b448987b88c3b0ea470a46199d3a4bdc74d422f845e3842146c40712260a322fac5f51aa63d441178f3c8bff0f9c8de45f7801a00240ad45f58bea08a411a8d588beb3d7c1138d92839f13d40e745ed9b1653bc2518d808b2b16545c045e3970216545cf45d18006395c3d08e588b3305742cc45bb97c60be45f345b58ef20454896907f26150f561ea87ec8b33170c1a9459583ae2dc22bbd2f522710f761d283dc88ab428422a93668ac3062c2d081948a5f075c5f345198b2a46d2051c2ff014511be0908129004911367b183d50a5107fe2b185b903fd0f761d78be2872b036c06c8a828583158c23741cf8ac6073a0f4c1e9004903d621587d50e4615dc9e04097812e4a3c07a42ab8c7216d207ac0970a5e256c07a8aa9156a4bfc06892ff14f2102405c827321661c5c31193f101b6206c4108ee310b22154160828b1b56089c1798a9c848b1f646e040f5a5fe1f6422640978a5e256c04b8ab515a2430c43d891327922b7a05fc4210729025e29780bf0b322a2455880d70852066430f87d30c7a039427a85490c725074807809710521c5c40e886f07e21f3c11d856107ca0fbc2198a750c4e1834122855d159e411c07a42458e2e2ac42dd82ef0eae1d641ee8519048a0aaa2ddcac715622a6499085ba8b9f10cc8a487cf015a1e443ca871d00ce1d6a2ccc52f0b3202fa2ddc1fb1c3916662dd85990b9e2a0a195c32b10f5173e2dd85990c3e10840e88a8e8b33108c01c859929822ada2e3c717134116ee17788f88b6f500400345b58e2e403a1cac395087102be0579148817f14bc4ad80be8b53523488744cd8d5601ec3ad40bf8a5e16a45688aa9156a2a341fe82730fa6035c05f8879099902fe05f910908662b222d4c5a915624fd455145a98b524c6c55345a98b5200e454045b189ea036c2a4863510c114be2d8928f0a5e00cc562452f95c62ab43bb852f248516c656b8ae300662b1430f893d152516ae48994608b53108430f910a889b113442245a78006416478e87a11e49166ea8c89031aed166655883af1529142e1e58f72889b02f405d8a708627055c4ea4293833a106414041d38c8201d40a481d301fa0a4c30a85bf0c5e54ac2264293862616fc149444d86262e945de878d073e410c46482c885272e9430a80d905250c4e09f813d174908c630a947081c719bc07141d383a603f43188231175e100410e8bbc846303f4318807503a608c430a911307a6108c10e8cb48463149465b41d384620ed40e9841701fa01d432087d50626113427686150ba617947df83b316d605c45eb423181fa13b430a82308287153c0a14231883a236c810939504622e62173c2db166a044c5ab42db821e044464440e38e3e038a0e9c61500ea074c00380fd083a236c810862f272a2ebc0ecc5d305cd074e03a80fd03a607641da82ff081e185420e88dd25362be43ea844d02e22c9a0ecc61500ea03f40e9841d11ba207446d902103b205c494e850b01aa1f54175872305b5074e30a8b590ba6343c318864903a6322a2cad023090d164e09f813d17410b6e18c890105b515de972809f07d20dcc16b450983f63a4a20ec62f217d0176317805c81fb184c03a80fd000e0d9631785bf05cf1924473888327ad0a1e2b18c5a81fb03f41b2861309da16fc2a9862f0c8e236c81093950b2903f61b284ed00ea184c2df85530c5e191c46e881d11b6408420e823b15ea067420c82e704ee10d41728723050241d414c828701fa17ec51942e78c8216fc2f282e6883b444c94e841d01aa0ab413b82e51a5513b603a800686cb4a3c03a80070c2616fc2a9862f0c8e236c81087d50aee104c46f87e50922237448988a306ca1c8c9e082eb089a1e241c584ed0b2640741e0859b0a12169a2c9c6130b5202f494f86fb259252a2276c6130b7e154c317864711b640849ca43658c8201d400385bf0aa618bc072836509da036c2f28e4486cb184c2df85530c5e191c46d902128024a741b28a028aef03449ca85768b174b7457642e384ee0b8c39187d5258a242c1f8913085671b24159451b84fa167a1a3c3f307d20d1a284c13f073513b61b28b72854704fc3c6858a82e310a4889407582e2164c1518ad1062a2aa41fe807503fa2b2413a953885470a8c2c98171175e164c0b885d30b321854a958c96890b0ff41ff8b168737020c1cd817283b32be49268b9880970eac201804a82e3) (ReplayFast.packedGroup 6 0x5c492b827d0d661d5406583570a86193446e891302a6339c47e948e84431c8c21a82bb04421b6c16842bb80ea049c30a85b3086a18c432488e711062374489812927d61c8c15d919f228e0a640a7840b0d3e1ef215dc6150b66192446e89130e464c143aa855901a2523c06a82bb16ce3b0219cc075024e18540868723086a0fe41f4833b05ae0b4436886c71466451c316864911ba207448981a90cd21eea18bc0750316049c30a810d27d61c8c21a85b30c820bfc10689d3057244bc31885e108de19240d0827d26ca2374a48829901aa207448983f9035219d4a2487630ab2162c57c42bba6de1d8c213851c852317748b584ea83b31c8c21a919b06920d1c18c82d1291a48220d7c2e90631050e317934d0cea4f140a141978a9e193423188dd1226054a0b1c33f22bd053e5e58bc913862c02096c5c5184d02de03a80a7881e0f0c4ac4075861600d403a933300ea0c5429c8415061600d413b8157086a0b9439192a907120c64675854f20ea1c2c18b80a7037248fc36887430006029673e85851df501d605281d300ea02940e986150c62192405b88dd059a244c20e868502c62b4203ac5bd00ea18c4570812d155502de318864911b623748108913083a115c827807515c206bc55540a5814a18540a780a515ca0c2c2c48034814b029430a82bb061600d4318864911b6408446e891308ea0a44335900b02721d8c06a842311ce220c39181d92692065c8ee9351016e27347f741978c2a192446e89130802065c19c4291861600d4320829088eb2a049018a8e8577029430a830b006a16240fe84750c66192446e88e71226220c33581d98c660aec0ec4475951213fc54741d995960d4455240a58ba60764319852503b211d446e8913116e1854a9580a5061600d427c91dd021a15043ba82c1028a306c0fe8c288a8311d446d9021193207f49ca8cba89f3076423a88dd103a029427c452d8ad23b2227cc6752276494405c8c2683b3029430a81d916f2161c5d844ed827226fa052c30b014a00d222bcac925ba2a9220eca8d25ba2a021f9c423084e2b1a0b0c4350f821e3c0b04381aa32166c4818a4d0d390c5e854916a854712847f441618dde0b420afc15f02c108861f983e902e31a9c803415397d24f245f8402b82a64804015405d84fa13e201ac05d059a017421781710002007c3ea802701ca50f4110803484af103c12b41718002017400f817105450b361da842b1a910a8e0e98615083a237445b857b0c8217942df840f0faa009c15182ff076a4a6c1668fbf062e102c1d981508547107446e88b711b623042bd86410bca074c2df862f02ae3a4409f8ba7043a0b04151840b021a182c1c0431785fe2df457682c1033a18a4086831729b90a8e2df862f0ac654b41518af287032df42f78b76862f06ec35886811ea5017600f800100ba18bc2de84210ff5017600f805d15120004110c4290c2a16f406e936e80bb000400f805d044205c630a81708443074c1108bb10c5e0e0480c8af4844308845bc42eda6ba2bd2110c40b0c5e08745d84001800e000414f801e800300049f58001003e039418a87d50232009c22594c7044200d653f80db006a2a1a110c615044219845b14221881618542e9866102a313a45b64027881e1502000c007004e054400041d1a12208820a8c01d003d02d6200911a8003000400f80b5004d050e65a8b47026f103410e40b5a40a02d42a98316816b481465a85c52971009e000801f016a185421083152186220445e8137004e154c0a4864c826f07445de40b580022ebc00f8315296500060008006806309cc9794001803e050c00e8143003e14e430a84290c6603748da936f105220b4810934b103a244c42e88db041a477c33a840d035206ac81781371932309c489902f271a1a5c0188429033209cc05a87df0dfe0af43b080008287007c0038295028505262e28b7c82872ec418a858716f1038630b861115f5007e0468b83003e03846008539028630fc0a48b1f0c2e510c46d9021209e30f41de82cc8293023480c8c450a96310a0a1c08d01c2300429c85bd0d0a2e0a070c08d170618cc205821d18890236046928f003e023407086330286302c2e2821d07a64d620a1c633081608740968c6923be4d6c59440e18cfa1a22046c01f011a0ad4070801f011a18cc30a864911ba244c0a18b2324ee316a0a1c12708ae316c30585390a963162046cb8708022e34046821d123a18bc4418b8f2a7208345c240fd8b7e052200fc01f155e2e0c31980fd188e04f40a140fd803e2abc5c180fd0ba61854a958119187905260a49394803f007c07e4149904e4f6200fc52d033218cc0a481d309da2ad433f86130c92236c81088ad072a06fc00f815082930524176928f0ced0bb60a4852d0c82192c551831505e2123c305865505da179455b839506821dd4721464b8c66102c32541498a5a052494785d30c2a54ac319840f085e1f54072844f1c1e0ed4501935d16410526296840f02920bc438894072589052623a88db204219043458119272a0522345c5d30c2a54ac3198c0308160874628452d9506074c2e9852d15de18c49ae8689a51e2dca296c67d16e614e43058b8d0a9e0434296467d881618c410e8b8c8a830f0483444618802087222bcb870c6619f207ec0fd0a7219fc31783150c82179430a864911b6)) (q (ReplayFast.packedGroup 6 0x32c05040c380ea0f142d980c302a5032e20f8331014f093447340a196fa52c4a604095814e01ce30a809501fe01cc065802b203e025431994d50c92236c46e9021122601d4013802b203e0254a6a83c5024e105c0b18160812b185401582e900ea0f140398095084618cc013810b0b66030c2d98075078a0ff486485432a061b940f3809301425152085c073012a032e1fe878681430794a014095804e01d4015901f1ee2042c22180a111b623742139021122604840654073804e01cc00386150c6601d4093802b02920ba432488db11ba4084489904f025a108c04a817a825b01cc0a4814280e70ad403a802b203e309c0968775041a01ca061c565024e105c29086290376030c024843f02a105ee9e48c1e82c70bfc3868536828718cc30a864911ba244c46d88c1204201d4015800702c20f1480f8143184d0586015901f019505460458190829316f4197410b8862042a05bc21d184d025603a83b905fe538c9b7813901aa483c18c83e90e19009e01381490c2a01d401581510b7a0254003842d021602da0a8d35b0b7a001c0a486150b1252fc33a4149804e05249ad951e821708246ef40278216009c015414f95da1034274410b8c2a042c319864911ba239c4898883029e277c0b1414f8c2a18cc32488dd12260584200823f043a2c62085c6310c2a192446e881d1226042c0a7935d08c22bd20a7d27715d9050e17f853709da4f82085cafb27e22df204ac12d047e171458c405d8c2a051404a891a805700ac02e85bd02f502de1b685c5183d01760a78615005601740a194d5041a01d2039c6330c2a192446e8913028a0542015c0b7029e18cc30a864911ba244c46d902100ea00ac085807300ba032a039c127082e0bfc1dc80728217053c31986150c92237448988db2042017401581630216413c0bdc589000d042e03a83c3081e18cc30a864911ba244c085935d028a1dbc0bd806b14a905ee3ba8b40821701d40858c1f24ee2c420b1c16126ba05143ba8b4882c3309c93b8b12829f0174053c63100ea029c094cbb106a22de2085c2ff00d601ca070cbb124ee2bd202ec2b501c210dc02e807523be054a070c68500ea01740938417086e00ac13d838b16ce0bfc039405d880251dc02e407190f240847b2405d80ba185421b8071075e038202ec685086e0174003807504f608345b3405d8c5e1a1421b802b0c2a192446e88e71226220c220838b16ce08c42c886fb0ede153c03a82ff057201e422f91bf0166035403e805d08de0d2402091f5004a429c085407d8aea53845bd402b80ea00ac1dc83c3071601f42d98129024e40d48ef818d0c1e04e40a9814f0242153c329414f8c66053a0a9d4ad08b24fd40a4415186da306a0a7c4010a5104a6094807d00ea00ac1dc83c30c2a0ad40a1c36d024104a603e807500560f0c1c5861501c3547c22c8fd1029101f6070807500560ee41e1838b00f9038603a802b07860e2c070928b23be02cc13d8b79175e154c27d40e180ea00ac1e1838b0c62038432488e7110611041768b788143153c06c80a08243171464c407d8c2a18cc32488db11ba4084489807d01974d641ad83d324f2326203ec633084607da038c5c516d901ae17f82b9014611ba015d41b019601d403e8195024e04a40908193086a01ac01581df087e1d2c0d0827d02c6238a015c00702b601c40a781430e9600aa0a7c615288605443b7814e80d71c8c090843500d611bc0ad827d0c7e0b4416b86d1146501ae03590a2819701d403e8195086a0bfc15c820d08de001c0d0827d02c6032c0a8c8e30b7a1d2c79040cb80fa01d410680070b7a3b22051c1a10a3501f62d9807500fa05ec05180cb00ea054c2fb93eb02a21d2c90093c121da0d22065c0a300ea01f40bd815327d61c8c0cb8631027216cc32086150bc219240b080ca832f1c8c98a874b0e824cec1bc860504fd05868a38ce723ea0df484984bf1011028e03e807502f6054c05185f7086a1c8c9f585b30c8217840a886db240227b416841538c7e158451941518c2a04e431881430c92032e46d88dd2042244c0654143a28e339c038815b22e2003490440a380ea0834318807d01464fac0bd81390e4616cc32085e10c2a192446d88dd11ce408440e89131106032c0a1931509be136436d864306fa28cc40485fb0c0a1cf429180d12891050e03a80a3041a451c673881523ea424c275855901a2050c19e94dd05a6523a0a1c075041a001c05193eb03b20fe40a140cb97da1004805815080fb16cc03a93eb0316032c0a981610e961d3403e416180ea049c30a93eb0b6619040b085e10c7e077c519874f2072065c8a3854f1db63c2c32687a9029d065e19d832923ea065c67393a50595058630a810d0b6618c432488dd103a05848a3814f0a2219a20b0c5dd0e4633749d391f50cde5104519890b0bf618143a7852305220344a72415380ea049c30a810d05fe0ae4897863108de0b1c32481a10b3e237447383f9103a220c0d4867508821e1c1d78aea819701d40c581270c2a04a49f58723086a16cc18b81530ede0d04a6482d104fa032c0b09151228e153c0a7864c82c353243b786150b6618c4324814f228e3bcc26f88fd28a1053e473888311ba244c0a2814e82a716cc19c8075024e04a49f58723086a190411085e10c7e077c51990390f2627cc16881611fa6) (q (ReplayFast.packedGroup 6 0xc14954819b00164a941f14057800232749958bb4804f009c035805d265e31143c0877500ad017603592ff00ba01ac997802700de4cbc5ca8c7301ae115463d405d80d64cbc013805d00df01bc976840112f62e6498d8b7480df1004313932f083206dc086897b173616e405193c880bb01ac997802700ba4bb463c405da65e017498d8c1080bb4cbc313857b083201bc80b81b7002a0172051d0fd026901ae013806b014a040a035c001004e01ac05193eb1921028e0008033000231fc000840112f62e7a035c0270146035401380b700d600046158c7f04e61dd445440d5804e028c000843301aa02dc9478c7e81ab106409382ff07724e7205bc4210395028e05180a5800200ca051c00118ee14ac5cf408989260222040c199080e0be44179366804f009c18587d300eb1e047ed40278002009c9d78075074a3f745e240758002009c9d784e6804f01d497f802680eb0c2c3c084cb01ca0ab4705405d8c7a1f4c8c184330f9e452428a876924a5009e013800106164a3ca3d807517222f145c0827322222f04314805d236d01d6000830b0f0251ec947806b00ea000463792fb195101d606c84130616447c07282f3292e386422a801f8002007a035c4130251009e0008bb500d632f4000877718be30ac1399111197218a421480d70c6e066430d85b908aa327421980751052216c0e282bd027207e402e8629036e0f9c2ff837f0f120e2c01340758b72186c2b182730eee101c42888b7051a518c8bb90450ae61bec18884f308ce524c145406b800232f40009019197200045da861b0c6e066420381ce80bb04342b185b914b5011e2dc8134806b000483c92890c3e332a010c4212716500200fc52f184100760418d50802f0b94218804702c1000600b800100ea14e418a8415003a10d4391871907124f1c13b82e502c201ac38592a919d6424c040815b03721b443a180030a9e029200ec46b003e0a5400b801d00ba000480c861508d6007c29c944311b62374810891306be038200ec61508d6007c00b800100ba14e42de94b9175e154c1ec8bb0802f11ac02e8017003a008401a8a850802028c003863f03fa28cc01b87890c022e6a051c46b006a185400b8a8506ca008201ac2b50043007400b846b00ba2e5455f861501fa31f40fe8a4318e50076235805d003e028c00e914b04ea24da00ec46b003e028c21080170a7218bc0108615003a155c3418034802f11ac00b85390c5e02dc39182e5213603540b48143080208745cd4169816e005c17287232136035429c862f08d6017430a8b950b7a4dbc1e9816883371064062905a804311ac01040b788d6007c00b85390146108431780b7003a191457840b788d6007c00b85390146008680c8421003a00845cc40a388d6017430a8583172901ae20a83b9014601ac17f91ab057207a204ac277086a1c8c0d3407381aa0fd202ed28f00ba104c3ea92e503521f5403980e508d6007c0cd80b7012a436498687170c2a160c5ba8b930ba6119204ac54f01b639042ac809483370a7c54240958c8217a40cd8e4480bb01cc02e87d505d63b5202ec05d003e1f54072928f1c1e035c04a41b5879a027a02ec7d501ca06a4707928f072a0364687877700ba2bb20d4d28f002d06861399040832f450c93081ba82df207c248816e8323036c5c6404fa022013a0bdc06502a9058e1de927482c30b9483a415387f60e8421c4151a28649840da4145880605120a7c2f904e6075c1c7884c82931c7c3ac41458ef61c1406941438c2a16f43b14035806a2a1209bc3fb259901ae1dc806a826b186c16041218c72403a018c425006103d617580f48217151c3af40e38cf2038a081c01f189100d61858034816f05740e940a7833e040a011c4d308f9005e01180a70002005c3c08001016e3052053c023002e0004308810b024217143c081350ef2029a09ac01708261ebc09a41218c6600040908a4709c504d6a5c801e824318cc09b8b0e8217008c00b800116ea1de408584130f021f543d780e508da2dca085c023029d018631492968047005c011841300c21f543d780e51b1101860008781002e008c209810b1736185483c8777122e21940908ba700c2447c1798b6c82432e6c2098953077a0bcca4b89bb16d9008e085800126b618540118b368217005c08581210bba17142b8412d85d6254a094c7d524b10486003862f06a1025604a8af08217005c00081210f02042c05b8b96824318442059279123622f41aa410b8c660d4207fcf411f2502de3bb80a78faa3ce2050c3a903ae3e52030c40303ae029a00bc00100c2005c5bc8c110c66101c05b4017802e018400088dd12261854265814480c3018408580a101fe042e46d90211eca2374489800116ea4a245be40a180e218cc1058001014103fe5be86110885018603080cb80e2277a030c61500020ff403084e91735030e2298048814f0e3ca1940a189c6305204ac00126b62dd2046c135033e465a015c4f50add009e483814480030c2c01380010c5e15ec046802b29fa185432488e7110601cc861812880e74fac03a402b861618540138001005615ec07f402b8616009ca5c808c804f01cc30a809500ea009c093841700560f140b180cb083e030c05080a729fa536400340cb96ee2e9c1fe84e88187009c0398095086e00ac061841700ea049c1e28163083e) (ReplayFast.packedGroup 6 0xcce0008b5e866300041ee432f800216ea194c0010b29025e000809682030004080431f800242e218cc00128f50c5e0008c66862b00048e84311800251b2183c00115250c160008aac8603000460742ed80022e4216bc00115750b4e00085d685a3000466742cb80023152163c00116850b060008c76857b000465342bb8002328215cc00119390ad60008cc4856300045e2429f80022b9a14dc00119790a560008c6e852700045b0429180022eea146c00115fd0a2e0008bc0850b00045cf427f80022ed213ec00115ad09ee0008cb884eb0004659426580023062126c0011919090e0008ac4847f00046484231800231fa110c0011599087e0008a7c843b000456e4205800230820fcc001170107de0008c3483e7000461541e9800230e20f3c001154107960008bfe83c700045f141d980022f720e9c00117a1073e0008b70838b00045f341bd80022fba0ddc001163906e60008b4c836f00045aa41a980022d6a0d3c001167506960008b0a833700045fd419580022fd20c5c00118d905fe0008b2c82d7000463841698002317a0b0c0011985056e0008c86829700046174147881206920a1c3970276108c06b81bc828315242a68b4e82531c3c0f141278bce199a092c0cd272d041e3e990d8818f189c81a8048818b527411d40c181822c0405e8b04818302e405d8bcc816f0f948fb408b806a00cc1e283df024e001c180928b05360304062843f0116062a02ac00128da4a02029c57d1396000a024c05500090096012847f11a23f043d28ffe804b1dbc46988d11fea1eac7e14005816e00143a580c2800b0094024818902fa0014019800700a60f2412e80c3800251ec1eb405385f61e5c38f8128809300040298001006a00941c58033000e51ec00287810186031c000947b0f02352c7928ed109721d3c7884005800251ec3c08f39004a00cc00380050bba05f40c18093079207f43cb8385097a17fc0db4005800251ec3c08033000e009408383c9044604940a5814702f2001402491b2800b00040128033000e51ec2ee81070f020f2411181250c7e001451985a512fe13ba09cc001226a30aa002c035000a04b60008c2b19724c6c62f41258066001c2ee803502ba124c7428d4b1e3a3c9409291371d4e1a5451c87a10fe6000c47987c10db21adc798412592f213c2083c00128f61e040198007004a00d4061c3bf03fa0bd47684025804a02de0008053a8f65192012c0010066001c01280b7006a1e04a3d8053018647440638fc11f762344251926b1f61030e0a687972139017e0a6816a80a700cc003863f004a02dc01a818500a6010c23c805f0c5246cc28b808b0185014e000817f28f61e0431f810700be023c045812523a2031c7e08fa900a612643a78fb1275616745199090824b4c4c17d816b060e1cac38e86b519b1041e000947b0f0247bc12a824302d647447b740b78126017e00080b10f0251ec7724025800200940198007006a1e04a3d805f23a23b9202fc00128f61e040fe82fb016e1ce402f826e804b00040198007006a06740ae84930bba064c21e819502960534092802523a21e04a3d8d731f8204b44688ddb0f8a041c35f40c7800232cc6178c87194251b40634135800231fc3bc8cbc825b04b4111823524c23d12096cadb0fe623cc46887c11f8e1adc92491931e8a44dc7d44129891a16b2091c001185649a463f40fd8002178a070c00128e5003e27b800e816f02c417a8f6e816300041ee8c7f07522fba02fc001226e1e04a3d8f6f1ad63dec8e8805f095a0bec39b8f8c80bf000465983a5190d00d6947803500ab00cc00385db00a900d601a84190066001c0ce82810c7e07f417287231466440c84d4035a03200d4002c0010066001c07293af000a015a01ac0010f0251ec14d90190066001c62f8c7f1972187c01a8911115a036c27a85490c7e03945da80b119c238fc31c843f0abe21cc29d85dd206d015e00093af173e087c5e040058002015c8e8800501ae18e41c340578002436417d873928f61e041b5810318de0e94a6040058002040c6368c550c3e0012019c001002e4cbc01940278bbe017a00bc02712b6015c00b8027050a000463b8b9f028218dc3c68c7f23a2113200bc00100ae009c0968c7f0002015c5cf80170196306202bc027050a015a04ad40f10ee0a3a037c00117021c845e040578002015c203802700de474404a82b128da038421d8879204202dc3bb80c7880e10ec07e8fe2816f00047b28baa812b1ddc000805700de474404a8001080e51b406380b71fc610ec65380fd8be218aa063c00118422e043c69298812b000403791d100ae009c20c840705260bdc04a83e319fe075437d831f20ee43ba037c777004e01bc02b806b074a0ac40008407018e16545e28fdd25120f6c97840e180022e041d280d580e253ea037c77700ae005c03783a5016e000402b8bc1018f18dc19940b78e0a02f413292dc80df00042038c35074a187c10287ba80af000403791d1193a0be402b406f80021ddc013857b002e30ac0358bef03ae01bc3c08ea68147101c30f870522220f84069406f800230ac89b81ef25ee47bc92f9267228600240378cb9293215642f090b1070232ca037c705017a37aa035c723086a0ba410483bf024650dc16b879504fa031c3774017804e1c8c20c8277052607cc1728017012a))))) (q (q (q (ReplayFast.packedGroup 6 0x1c1405e861f074a143c921403982264bb421b811300720164063809702860ec41488b89084253045dc4143886e044c01c8059018e025c0a19025000d050e04b829102261f4c86c8143003238f46314039839600641488039023a208440e8825114e21ec48e818120a64d346208bd50466503c60340398522318401c8bb683970e6420f83ff087221ec40e811d0396330215ac7d30c7a173a148c95b022508ce1db823282a721e40a941c3a5da025a089c0a5086e070c0248113056a040430d89828387070c2118290838701649408100836f070c80081b72009070e0e1879b0f4e3ff20e1d0030f3a3fda0dbc7a11ff5044e0ad82b502260872062c0c5175904862fe860281ff3de47ab80ff270e3e4a06ec0dd075a0e9c11840dd837a0e8c0f140bf817e087c1218115053d02fe199838f034d02d606883db1b81016657b81b700b202fc5a281b7016a2d4c06e80190fae0c4a06ec0bf168a06dc3eb80dd00ea2cca06ec0bf168a06dc3eb8256816b02fc5a281b7016a0a5400c40b5836e03745a885db14ee16cc57b80bf168a109c09d833b073e1dd405a87b081bb02fc5a281b721661c5c57b81b712b624845928b4f0282048205fc0dd017e2c920a1d0d90286006206ec95b036d02fe21081cb16a1016657b80bf0032256c02c8b24817f256c59287d321b22d4c31b8b510ac602fc9768b4e817f46d441881990bf10166214863901ba070c81088791056231441687e70ffe20a445187d30c7a0aec4908b4f0a7a503c38b8b1521661f3c5a283ef080202fc5818cd300b20bbc059904b16650aee2ed8b5321422d4200cc41d192a0aec00c92ff1679048627a812080330ce420e8c9505761f5c626801917450ce620e8c9517460aec8598717067224c460e43398c460aec19c8418883b0aec4ad90310396327a20cc95b189903ae0d180eb0a21102e38a875287c30a141f0828c880b069c1638a0b05190afe9f1881b10b2219c15f43fd81b203f2013c7d9004d0fee1fd823107fe069a1fdc3fb080a06e21fcc24d07be09921fbc01f05810fd67b281ce87d7036406d82ec87d303441ee8dac87cf09fc11881b9293e0a6a0b4c0db02d10f761c483dd03ed0f8e05e828a870b408443c820a86fb02944e2823086f3029402442a386f20df415183851b050eae1f183ab0752079a1f1c1e30766090a1f0cd0f060d0f7e002804907be08c41f081a687bf1ddc024800507be0f840d281d701450f863108fd087bf01240dc862107c20f7c42b43e18506048c14743df90464d1a1eec0bd017206a21edc283071202e45a743d98d7a46521eac5cd18c5019e36e806687a746943314397872e0e8c16043a58eee056a1c7c111047d0e2605d80bd00410b4e2b682d2870f08c40dc82b9054e0a6a1bfc2310372508c14d4351834a02ec0cd434b88420d42117c415279a42ac3b7834a84531c4c1bf42278452349c70f82271c2d08a61178d210452347a117c235045d0e161be849f1b1d0dfe239913e86fb0de415184b5093a3612151c4b9096e0a8a1bcc5ed29de12ec2528fe486db133c89e436b8bfa47fa1b2c3b1098108e61f2823886ab3e9c7d985051bb10d462118b64859712f499442c58cde19ea14ac7d721b1097e12f865f1ac5097e32c84b1094a3dd20eccd6503b23e0425d8f8283b312942538f90836b11440da41bb8d5611720b7c10f02de14420b5c7750c36140205ac60107aa2412010caed00421f4c0dd4021816a0084538816b163206ec0108a710bb618ec9ef8b17162a17242348fdf08f252349fc40b5963618dc0ec8b130376256c05a8b0c804306ec3e9815d037629c40108b1b163207645898f6501b220b43ff82950bb2097c58a429594e206ec333855d162a02142e58d430b52380a010c57b0041076614a81ba80432c6c57681bb03b22c4c1d8895b161a1004010429592b60a520eccb1b03b22c6214acb0d163206ec3ec90b303b24bb438b8b1b162e13d409085430a8a1ca458a41d9837607649768b1683b318d42b181bb0c3642cc38b895b161a13d40ec886f115e3fe20ecc19915d905ae0dd81458bbe25ba007c2eb001d034e31180d2801f0bcc3ea82f106a2104c1aa82c506a21f5493a835108261f541aa92590596040c17c82f303b20e3c17883010806075c1768427006605ac14a8199033a111418c861b028a21340c582710c52003c1fb91b70ce6493a1abc413292e1e0418c8ea686ab0d4417682f10602104c17981d905ae020c0528103292e075c69a82cf27de03646fa4351814a0bc4180817f05e6076408185b505290d267798d13228d0cc60bf81d905ae020c0528103021e0e9c7288d3b198e4152196c55501722c9a184c42901ae15dca0042fd8c0e086a135c32d245e09aa167c03f007a06ca09ac0db03b102c62dc829e80bf0c641674005868e00141aa827c800b02941ab805f06620014035834906a20ffc49b887b074a244c9e4823e80bf0d5c0528005037208c4058838b04fe0bf402f8797026a0a6c1048003225a05a43d2881b0852035c18490210be6070a17ec2fd014a08c400281b906bf07fc14d4357814a0c521aac3a5014a090a1a8c3a502050d261d281a6868f0ec41d580a504610d068da8168867f1374021847c85a712bc44288cd05a50cf678b857f1dfd0cee3c4906e8673035c214934707d644e2000c001275d) (ReplayFast.packedGroup 6 0xe740ad8fc480970ac45cd81d7075208f4423885110c6111c1478f95177a02cc05c862500962bea0e4c95b0561060ea928f0681c7038c4d0880906061e4404d417d9de622cc8a34153897a4a52099d5530265045615987ce80a70a6c77f8f1705223bc200bc115002e05f40c48153227a072433380070ab6014c31e8a3b0536060c8dc87331342510214dc29b056a0bdc775429b9dfa0a5477741c98fa6005a0a9c115002e05f40c481c902a507ee94a81c98bfa12f49358d7a82a718f499c4115802e06244b740178716005c1dc83bd00920fec08a823128b60a1208ac01707720ef40248153037204541af800683070cf4740411587720ef402481b90312060c0e48797053645ec08a85d082a7005c1dc83bd009207eca27828d0626108c810815283f7078c0de81cf070a0fd2067c2d5058a0b4200bc0cf07864a3c8f781fb1d2a0f0c94791ef03f60b3c00b82eb001e508428441fb8786030c00b82cf001e07ec175942107864a3c1fe907a859f0b3c15c928f07860fdc8f791cb1d290c4e7b2828c859f10dc0674017802e033e05283c8802f0f0c0f18017034a4a3c054d04903a5005e1e181e3251e05f40c48183033a104c0d982cf002e46dc0038629097a544c06794810152289a17ec4930db10066258801885f312cc00c42f7895e0062043c08700310bb62a8801885c7153400c42d58b920062166c4ad00310b2e2558018859312dc00c42c58b82006215fc4a700310aee2528018856b128c00c42ab89420062153c49d00310a8e24d8018852b126400c4291892e0062140c495003109d625d801884bf12e400c42338dae00620a1d0a90285088617782b4843b04741be41ff8bb60b2a040c4270101012e9f3804a837748e40dd405b80b60f6200bc30b002d017615b805c82530bbc09441f18d4a0cfa0ecc7d31359072e00c825f00f607620cac4a90031028e1cb80a28303172c00c405380a635f20b8c63b07a50216042801882df14fc00c4161865a0e24604415b881e05c435182c50dcd022e04b91210116445205ac383016a34946cc414b8a0e3e8a0a1d09322d60b52089c483003104060528101028610440a5811305c6040a089c0a5022610a4142414b822602940a54143822602940a1814b8582109c1424143814a099405c81010296078c041946b01b6003c0a1414b82964abc080414b8faa0402089c0a502260a120a1c0a504ca02e40d1815d03c6020c2868daa82270404a0e8829103a029494793f104c9040605281a307f608c4142800528b503ae01081d304ca05bc18240d3a49a043c40940c5818a0ecc1d7839d158d03161b28a96816b03bc0768d18814708841c68242814313bc151801880eb0d546ea85031bad019e1c0801880c311a400c40598b1e17cc2c6404ba106012201cc2cd048e00e407a82ec807307e414281cf01fa100c215841300724fec42988650faa113c92c838b060e1ddc051804b00c20a2a01cc0b3210a0f8a01ac5d5003300e403a93c3014232c401a8059081a09d431e87d312b61f343e790d918ae1e243c9878f0e2e1c7400c842501b602d465689210ab6026c2ed8caf159e15e415f881b17d2216403391390eb60bbc61140b580ea00e413a895b18ae036c01a832500b1028603a803904ea18f405a87d30b8e028401a805900ea00e420693c5103622b413a895b284e315a05ac019007201d401a8059018a028601c8075030232b203ac0a1006a016405a807501d50286069803500b202d4288810d081e0284080801905fe0ed4386906e820300d402c807502022b641ad933110510406213803500b202d4288810d081e02849f1813b073e41bc9f88789185a18e486a882b092221ac1b0836305ee1c341e08bf1073607ec1ea82fd0501034e03a8a8b016a00d402c93e3177102d605087d701a60284859842f016a0404641873b08a1040601a92cb00b1034e050906f0f12034c40f87e500ea199c2f382950b4200641cf8e89059204ec5dc40d380ea2a2c40d9021014201d44ad91b5156502d6412891d006a414c02c40a1814a01d410e803500b2343c0ad407580ea02d405087d50b024c9c60940758faa0c2c03a40b58202034c17980a10faa02d4089803500b202e408083a903ae1f5405080d3016a0c2c1798283006a51d41de906f25da510406881f11b4d044e01a805917e607fc5f8410181a60bac17980a10faa02d4080932717c102d614180350c76176c9ef80b482030284993803500b210246208b97190a02e4a00842904e6035c414882d10a21ffc51e40d3806a0164204828301423ee41e383bd078600640698be1022602843ea803500b218ec2ed93df172e320421386fc81a702847dc83bd00320f0c1e3838b006a016420482830faa0be408081d7054e044c31d85db27be4a4c660870501a5044e31e906f085e256c7b694412372520a080c3bd00320f1c01a8059054e2fc2050c7d5006a01640a180a5020202e49f88821103e215443283a501424ba40ca403582c24bfc0b080a5074a00d417983d6806b05840808195014a044c01a814b06ad044e0898195043a020c04e80a5020218a480c81511a6a052e0eb814a83034bb413a4161807209d49768113822600e40b08cad0302315c2a484f50c7a4f0c3e987cf05562eb20c0c95b0225058697f8113807209d40b0811302874a3c0a54113814a)) (q (ReplayFast.packedGroup 6 0x3d52016c22300da0064164802d0e923dda016ce95005a071c35287310e921cf47c58f890d7a1ba434d921d1c4e016c41f90bb066a07743ae877106161dfc7c6406d80320b247be8f8f09aa13247b5405d91e60bf201cc00908f900c678a8ef905960a040c18f28804f10dc002802181aa0a2a00fc01f10f6244c20092791861007e0fb843708820ec404b80c7090a528c5bd401d9a6a03bc6fa400f804e4bb4007801d04e6008400f80310616009c17882eb05e601b40fc80d7035637d200ec2f305d60bc401380310616008400e803900da0ef400f80e507d6187201cc021003e00c4185802705e20bac179805d007201b6a4c91ef03de1d3c2ac8d71010e0fac694403985e60bc4013800f0062007c01c802105d60c2c03b9421043201b4a8d90d70c321d3c2ac80871aa901de040877700ed0206284820480ef101c03b80e3058d01de212814e80bb003c01c84070c5246dc842810d016601741d4831d06464b6c102405d86160c6201cc30b062e18a420981970f020c64686402185e6007417881d3039e003c06b8429033209cc00f8031080e0c2c01382eb0eee00841de80390c52104c0cb878101ca3862010c30b038a0cbc1c9884c803f007401884070616003c17882f30042074c1398329033210a406b805d08920ef400f832f01021fdc83281e480bb0bcc00e802105e2074c0188329001e035c214827305d600e420981170faa0e4c92c81c48073074c0d28623017206b4958402183aa00c400782f105d60bcc010842b088a007c0be94211ed1008617982f100620ca40eb801d0062003c01382f105d60bcc3ea80e50c72434c414881d0072029c08685110042017493a8163023e07d4003801702f250f403b40a7814e02cc9288f4f0041029e0d98021225a07a201cc08705c6287200ec027015218a48db82f1015200c401382f3021a00740f3830503ae003c203908501664fec4298777260d0076018801d0616042c18c87810bd63c7200ec0a900620c2c17580df06ee0bcc1b782f10826009c3148197001e030400e8449088a42143b381f5224a029c01c83cc814f156406b8d1d1bde029c07481670e12426470182070c9d0306018830b05e60eaa00ec20f039e03f400e40bf81ca3472054c7d500620bc417980bf0152069205fc0bf0062075c01882f1060a0bcc18580eb0b9a07a205fc031080e0c2c007802705e20bcc06094991d3a03c469a8cc720aa02fc72640e38172038a078c0f101e6069407181d281e7020c182821f01c74feca4293f0818300c4185802705e20bcc2ac809d018234d493080bf1a5d0306043808503cd00c60528031001e009c17882f303c609941218083050a035c139842f0faa442431c91b512921fe450e882d0e2e03cc2a1885d016604bc07182c08063003c01382f105d60bcc018819d0c52104c8ef805d032e42147a781e3000e10bc3ea811908964c34227826b06321cd400b85f48063003c17880a5034e09949f8881b204246d414240278062009c17887d507122112018d2ff014a003c209802705e20bac17994970a92036c01880e5085218e46fa8e01143a23ac3a680bd1c0a08d40e940478c4e08ba018d31b03f1009e175804701ca068c06d8027012e0bc417980c1010604040fb8031051504060ac925c8063009c04b82f305e2068c02380c10106036c31c91b5129209b4416882b0e2e14c43ff885d118a03cc01880b324ba0af421787d502321f2c0038789027a170c02c40c1979a043c5b54047804e025c17882f301a204045828bcd0182066c3ec81c927e21574394881f17ee2fe445c8111008d043e0cd92fd1291040617982f10346009c06d8097010604043ec82eb01ca043c03e863904da150c17180971a3a1ca4663800702f61392087c2eb01ca0bc40688de5034504060fb83dd03521024080810f03ae06840a3402785e2009c0fb80a5049a0bcc0cd81d703460bac06d81e10826525c0728df483c3068c06d82f1004e07dc052824d08060bcc0cd81d704e60f749fd884f2042216409782bd023216dc145402785e2068c3ec81e101a2009c17580e5046601f406d82e3047a366a119c7d9004e08cc2ed8667047b1cec85942338346001c06b82e3022642cc100873b1c6d0786313805d03c1068e175800f03464bfc593422f8066078694a800682b3056468e41a383460bc4175816101a2091400741c982ba02740428d1483570bac072415b81922ec402582b10fb20bcc7dc83c10a66111c7cf40c982b62a3c1d8804b056218f43e9895b171a10840d581e110f621fc3ff81c9177a156c490840101922df413980e503220b7c9928ce31c6a1c5c3ef87c913420dd45d383591be5032624780c905de084a0f0c15b27ae2a3a0e4c15b151e0ec40d582b10c4e256c5c6815b151e460c2ae8085282906ae158895b171a108457d83ff25da10e41958bbc82b710dc15880c715f6188c0e48b8d02b640545be415b83922e3421084370562031c57d83ff091607245c68421086e0ac40638afb0c460ffc025851103560434059928117360784117404b82b62ef42a4804b17620ac44ad8b8d084206445b683af080210e419b887f15f61ffc063941501062a3a0add2ed0561012e5b6928f16fa012c547808305624bfc4ad8afb032240fa025d28f16da0ac40138233010e1f645be804b04ae4c5c1e18ba707da) (q (ReplayFast.packedGroup 6 0x18c014895b0105018e03180e50fa63622031c0290105017e7c282951ef9015604d8211002100ae2ef81c2800302bc003802b00be00cc0318001014a02c402a80c6816302941f382b880bf02bc05885e500bd020e05785e10106017e052805e810702bc067407581063f7c03a8d90816316640588352815f0294057863f0436003c3c0831901ca0fac71740c38faa003c88c40af8f020c6405780c3000207f40248395042d030e05780c30092018c0638055070d031e18a8231047e0c44a6040c3862a0c1c13e829f07e65302057c3190f020d1c0ae8ee5079607f41f58216814f003c7dc40a39b863d9c0768e22812b0334a16815481170aec15a82911a723b2c8dd8ec2811300d41ca403b807611c2043c2ad298203640644083818e0aec00c8fd480eb0a8c7f6402d805a03fc6e44073803e3092038cd3d05963512035c2cd1de10146028806b05020aac6bf406b9b0e0b347ea40519b1a0144776405b9a9e3be41518f0680af0d540a58074804f04543e64021814e350200ecef91e2a01ec51d8f2904be353a002c16d05f50006002800100e6018c220887b103a0474010400180c601cc052800500ae0004a2782650206121c261887a8003015c038800500c601cc1ff800101ca0fac21c8cdf1bf637e443c83bf002e408468e83f5010e009c70094e5054a0a8414b83672916007202bc071000a0294039843300c607f4391806b00ae0b9413b909b0e2241d4760829902865234157922d002e279c8eb805a80af513c02b4073814a0dfa038c0a500c601cc1f0800500e243c2039c27d1a1e08c2031c06303720a3405281a7041621e4810831280df02140b9406380c602bc07a8063851a036402ec7d5001e4a4202bc2850462032c132405185463f9a027c09725da003c3ea804f02ae0c7c745404f81ea15ac16b402980521574015c0a5001e030a014c0290aba02942ac80270092025c06e8fcd009e00a42ae80a50ab2009c024809701ba00ac172874f0e8e03840ef933b000e17ec3f48151051607e407e87051d45013e014855d014a15640138049012e03741f580e507a237ea015c543037a09ec0528049012e020c015816901f21fe4810834104fd00ae0de8083014a0124015827f01b234e4a0c8df880570b940f981230129009e2ae85590056009c027402b8aba02942ac802b009e01440d387b325ae2732028c0a507160fec336404f814a150c13d82310372188405d804f01b209fa015c55d0ab200ac028827b017606e2028c55d0ab2009c2ae8559005200ac1a880a507f602ec0d383a1051a1a1c189402b8056157405280290ab2014402e805703360f7c0e9405d83e60f7c13d40578aba02942ac8029005601441fc83a107d101462ae80a5005215642a1805100ae01740dc81a9034e05fc66985a3026d0176052805d04f608c40b48621009d0176052805d0ffe0fac07b405d904221fc10e824d026e062a02bc55d0a8601cc07b87f920420c6c18981b880a302941fd819b037a06949e2881b20420fd2015c55d014a00a42ac809701ba00ac1f48ec105ca01446d6884b019a0a848918349026a37ea028c331012e0d440418d3b0f86036c6fd402b8052157405283d08053157405280290aba1564028802b025a001402e402b805215642ae802b07ba03443728223056e0ba46e58dd30e6e1d0c6e780d71b9900ae02880290aba156402b8379000a0294015805d05d2142c2ae85590052014402b8005014a1b94015805d05d20adc111834f04121104031887b03ee16ac132406388823e747ac93f510f61aec101824d122620f487188ef0e060bf202ec05d00c64fd40c54063a7ea1464145405d83ee099411583008057150c0f9827b046202f401540578e9e01442ae800500ae0294024904c80af1d3c02880290dca15642ae805704a6025c002813903fa100400387e900dd015e2ae80510052156402e83b7077e025c002873705f604e400384010fd2015a02ec0510aba001497c405180a2091c02883bb001e00a437282230aba156406883dd1b96370c02e87370e86373c6e686b70d1e1eb43d482fd1b92374447984e109a6131c3f9826f1a2e37146e382dd00c6367a02ec00f061a01463ea855d001e00a4372855900a2162439193c128824674205405181ca0fac7184029a51e0bbc2ae80df04ee06bc2ae80a505de037c2ac802901463b5439b82e08053523417786e5044615640ae8093011634e46d58ed51d9600a402887370e8602247678ecd0fe61adc347805c8147025c82680a305720e4411840df81ca0fac6fc40d78d6e1a3c9db88fb05f903560428d4e818f34f41488d868183365417b8d7e804b532401240b98006449c3d287a31e2d02be05284050b120a4a019c033000d029e78582f91dd9016e02d80a6815302bc38e89a0814f34f46a282951a7d020677a8f03052a3c9203bc3c5002d01b6029804d0495016e02d8ef105463bfa02dc2bf05f23baa016c02d00da098c02d406d80b6005c04e405b80b60b2415d8f7f0e923e1202dcd5f054e016a016c6c5005a45bc246806d059200647bb87491ef901b66ae819500b701b46b0402d9d2a088c131824f005a355c02d8d5d032a3584131806d8e9235b202dc05b1ac2487469185351ad21cc46b6405b89aa1324399873f1a2e348c6b48d6703b640a402d402d849e0b24036802d0e92) (ReplayFast.packedGroup 6 0xb607f80d0804b0edc898801d0835008605280e5071616cc0078001079e0bd400b83690f12008466f4013871600a4077875b003203cc00385b3001e1d4438b80c9014a000400983d1079e0bd418580a9002e0dcc141813503d64c8c3c4809704e20394010802509b61b2c6fe802f012500960728021044e023c012834b005a0704025402d8d860c9c5ec402597a62da421485b080430ab4812816b009500760678102802700a4077875b04ba02940148012803300a40a6400d975e2de498d8b86800305140068000802b3b140458ec88003000408e8001000e0b1400a401781de043a00ac11301de3fb2004c0db1715000607b80b1024600540a2812d002a02c40a280f701de029400c800900420004031807127b5002600a8145030e02c403d80ef147611e40528009009206dc88e86ab003248e485e8269002e1f1c3a8806302b601f43ba801c804311e400486ab00f628ec17a81cb23521d4a00ecd1b1bce09d46f440198d5648e485e81bb0472005e1bd873b0049005600b80ef028a00540588018802f00540588145002e12040294015829e05140588749002a45ec0a5814702ee43b4031813302b500560588145029e1d2403a80b1028a053c3a480470e9a1ccc39f80e922b2132485b90b5018e03340a4819304b20abc016401381ca5392006c01501e202c4006810b007242c4a92806d004219e400980d901ea035c0749264801b03bc018846701e200cc07f801d01e2003439d83f0806703c401e80ff099900c600a80f100a20374078805b002b02c401980f103120614053803101ba03d40748065002a018c08f87cf1342056c1f683e529b61c34223815100c23bd200ac0310e761cb407480f10e6601ac058836d00ca035c07a80dd0312061401980630e3a01c415780b719d6010404d8015025209e48478447010100560a9809909fa00541b8407181d201f408b406b816200c407480d701ea03740c4803301e20494068942d277602ac1778ceb0c1a159c3b4876500d61ccc4a0406b806203d406b80f101d202c4019812501a20bbc67593bb01561834a16876901ba1f22018c0ef0061000e05d8002806302c407880ff00ca00c2028c0ef00a1008607880b100725494010806b00e1037e20681ec81b333f4678829505f233d41b68cd08183098404e40bb8c8e3a2205cc0d9032102862d980eb01c600a403181810321024e03f90811459024607f809680d7008412f806a804f0324013408f97d62fe48128b6a809b11cca94402381ae03d43ee804d0a3e144c011860d0ce6023c08280b10acd003607480d701ea02c423b84790ce619c4005800d135100f607480b10079023e026810511da543a03bc0cf0196033201cc0b1021642c4337803880db42c4244801529a5019626d8a3a807f37fc14a8e04807b11dc23c86730ce200342b380f501ae002c27e94ec8033030400c8ff705f23f7a012c07b08ee28ec23c866f275a028200bc0f70162048c01280170126023c23c403b9bfa380c17b8e04804b00ec00b8093007a49ac058802500ee1e042d340258162024c012403d8076005c04980b100a500ee0a7874922f63c1a00bc0b10076005c0a6403b816203dc032806919f617f407780de802f046400b80b102ba04bc048803f031e00ec01e8e671cca39ac8bd82f71cd900f62bd803d0daa05542d2806d1f4a1e847d5406d85a63b7201ec06d0b4a3e8401e8fac80db3b7c8bd8749028d00ee0588017025e00fc0c7803b0b4a45ec05c403b807e010408c80b11dd600ec7a68e63007b15b4031804a807700fc72a80b10232024401e803f009201b41288eeb0d4203f47588efd1b6208942b69213160e20e405d888f007501b600b8091016201b20aacfa11f5a3ebc1698e66825f00a404c41198232055400b8ed8823307c40aa8eff0f5a07c4058815500863fa408c8e7302ee33ec09784d722aa056208cc0f7016205540f88fe90086005c0868e83023208b40acc7a91fd505560218069098a02620a9c00b002602620a8cb9902b62ebc5d2832115f1053e058814d81de038a012c48d24d60092000d2ad0001020e0418000814f029c0004107820e0002015c02b0001011e0238000829707ec0004145828a00020a4c153000102a60548000828f05c4000414383b2000209cc221000104860908000826f1ca4000413584520002097c36b0001049e0938000825b0c3c0004123925a000208fc9ad000104761008000823307340004117aa86000208ad27100010446a9f8000821f4524000410ba7220002081d1830001040692e800081ff4bb400040fd923e000207bc63b000103d6328800081e7176400040f18bbe0002077c7d3000103ae3eb800081d3156c00040e38cce0002070c6650001037e331800081bb197400040d78cae0002067c6270001032e3128000819318f400040c78d8a45641a682d8815f39bc02b82e6814b256c000409ba31e0002046c42f0369019e36e81488093000486c80a5029a18ec2ed865b00ce02bc11b93a31af600fc1068609011a026c0244067a1b2029432d85db029a064c1dc83bd0e92012406385db031a18ec6bd80670c120d7404640c78bb605340c6819307720ef4024949b23520bea00cc27500323f82060c0c11b2102c62ed8000815f0efc00b40a5829a1e5c0ff80ae81370ef4053408388221f6410a8fb880c7)))) (q (q (ReplayFast.packedGroup 5 0xf2c1e88019019203bc4d0872f19d604e400b80a50de2009200cc0010006006c01480ef026e00441e58013019202944d0872f01ca084a008c01300221cbc0a180c901de268401582ef233a0062008c02b0dca000c00d8013014a00a400080e50042099c00882a9027200dc0514021814a03bc0648029004203cc083812103a1008601586e501de00a403387590006006c0528001000e008485291d506ee00ba010c0a500561b9407780e50006006c00980c9000202a400b80ad0f2201543548789012e008401383b10996391a013c3b1055900860728e35017207041564019a8820082001c0ff003203cc05280e500561b9400980ef0052000401682ef027233ac3ac81570062514420a8007053a01dc01391c50f8e000a018c029020500b605280e5002600a401681430e5e0074018402d802600ac01687e301de03242d79381003203cc05280e500521e644d083b705fe1cbc1a2841700630344a28402d803203cc00986ad01de032405493810fc61bb43cc81428057029400d801301de0324000802b0e1e02a406293f680570bd476a402181fe1c5200dc0ef018610bc00780a5005203fc95080d101ca5142009c0ef0192004c36f80a90dca0004015801b07160314007804f134e0b0a00dc0ef0192004c36f80a9000200ac0ab86e50042006c1e78e78803703bc06480130dbe02a400086e5003500ae0778029026d00860778029026e03bc06480130dbe02a437280010042029c00380a5002603bc06486df01520004048813f027a164c0ad8b8508425302010c3cf0037003c046401381de02940148001003203cc00380130042039401580b509b6149c02b8097003604f49778b8a803700040108029003200ac00980ef0ea21d6c05280e5016a136c2938097235e01e407980070b66003c38e80c90062055c0bd9255069e02a400b801b033e331c084868d0f1213f411182ef04aa183436580cf005900c66d28e8d01da37c2015c0190056008401480ef0eb6006407980070b66003c3a887170192029401880a9002e1e240268033007204f431b83b1055a3e6c0df8563105a525465a40398762003c5bc82ef07662da2019c28307620ab40068f9b06120a1a018c0a501ca001c00780ef0002055c1d882ad0b2637ca016cda302e6015c40880731182016401681dd061602bc17382891b4100b64198839107a223c8b3807f1eb50086010802d00520072017c00102ae039401b8e3502be0e52010c029003a00a4077875b05420bbc009801901e6003c06480a5000200ac07080ff00ee046c4258095069234b42a4808e802700640158013005203bc3ad801901e6001c01082ef003a) (ReplayFast.packedGroup 4 0x5d4086812b001900260318029000203a404b80850016150c009800901b6009c0448441019e21fc43e87ff092203ec0ba80b3017a04348e48b72800b03bc0648029000a2684003871702dd004e07480290002025c042854301f21ffc43f93d68017002c031800f01d603a4014800100260274073808300fa3702009c029000203a404b800b01d60352005c029000203a404b80850026039400b800b002a03746a78013000203a40728029002e002c00a80dd01ce3704009800101d2025c0728029002e002c00a802701ba0ab476a800100520274074874722c6095417794b70712007a00ac029000203a404b80851a8602740738db5002a1cec12482ef03620582005c0290026005c2a1800b0a59005e00080888017004c000802901d2025c04280e501ba009c6a780e90052000404e80e708b644f403484d10016005a009c0e5000203a404b80290026021466f8d1d0482116c89e806922f6002c01d80178b2e0442009c01b0166006400080e90052005c04e804308f604a4009401b81ca00040748097005202146cb80e71a3900660728029002e006401f8dfc80330004014809d01d2039c07280c10e7e1d2412d82af1b3a03a40094017805200040748097010a02fa009c06300f9004606e8d4e800700a400080ef0026006c00181370022)) (q (ReplayFast.packedGroup 3 0x38c2d980cf026214cc00c82db0476207c24884470276000c005401991ca397409d8446802f0324002801101d6038400993190a66033c1e0800f00123e7a008c00d000a053400a8399083e03cc00280a5010e0394008400d800200140064015800a029400182e30685004e0028001000603fc04e809705c602146a0401185c63802006c00301de049a005c03500dd00263bb8164800b02940058005000203a404b80090142040408a804501d6003c04f8029010a06747cc80110046027422d826300be3e72004c05d000b00a400080e9012e00d40318009055a021400580cf0a8603e43fc87fd115a12440028ba1073e) (q (ReplayFast.packedGroup 2 0x2cbc06f8c74801b15ec0064003801e000c00080910192004400580170246006c1768018803700140778f14802f0b8c00b4019967e44ec6514017810a00146a083b11db645947634011800a0072007c1070019002e0088013263214cc0078ed101920044000800501d603840658097002e004c98c83c10716) (ReplayFast.packedGroup 1 0x3002a0324000800501d603840658097001a001c09b808500264c6429980e30b66033c30783c107164ae4005800f01a600240a08f10801f)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31316 : (runProg 6 (evenMask 217) (s31316,get4 s31316 0) p31316).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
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
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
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
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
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
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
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
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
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
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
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
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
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
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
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
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6109 := (m.poolC false [6, 15] [12] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6157 := (m.poolC false [6, 57] [12] 0 0 (by decide))
  have Z6165 := (m.poolC false [6, 63] [12] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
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
  have Z6337 := (m.poolC false [15, 57] [12] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6389 := (m.poolC false [17, 57] [12] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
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
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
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
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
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
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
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
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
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
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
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
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h16 h24 h39 h60 h62 h64 h72 h79 h80 h103 h106 h120 h124 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u126 := (R u62 Z3158 62)
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s31316 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3397,(R Z7841 u64 64),(R u1 Z7 1)⟩,⟨Z957,Z4379,Z957,Z957⟩,⟨(R u62 (R u29 Z1504 29) 62),Z5418,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u109 Z2317 109),(R (R Z7074 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨(R u8 Z153 8),Z3618,(R u8 Z153 8),(R u8 Z153 8)⟩,⟨Z1091,(R Z4922 u79 79),Z1091,Z1091⟩,⟨Z1765,Z5608,Z1765,Z1765⟩,⟨(R u113 Z2515 113),(R (R Z7301 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3830,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1286 93),Z5073,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1930,(R (R Z6337 u16 16) u80 80),Z1930,Z1930⟩,⟨(R u62 Z2751 62),(R (R Z7456 u16 16) u80 80),(R u62 Z2751 62),(R u62 Z2751 62)⟩⟩,⟨⟨Z601,Z4171,Z601,Z601⟩,⟨Z1408,(R Z5217 u79 79),Z1408,Z1408⟩,⟨Z2199,Z6848,Z2199,Z2199⟩,⟨(R (R (R Z2995 u106 106) u124 124) u126 126),(R Z7653 u24 24),(R (R (R Z2995 u106 106) u124 124) u126 126),(R (R (R Z2995 u106 106) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3455,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z988,Z4472,Z988,Z988⟩,⟨(R u29 Z1555 29),Z5449,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2338 45),(R Z7106 u64 64),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z194,Z3671,Z194,Z194⟩,⟨Z1133,Z4947,Z1133,Z1133⟩,⟨Z1825,Z5667,Z1825,Z1825⟩,⟨(R u49 Z2532 49),(R (R Z7405 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z488,Z4050,Z488,Z488⟩,⟨Z1330,Z5103,Z1330,Z1330⟩,⟨Z1969,Z6735,Z1969,Z1969⟩,⟨(R u120 Z2820 120),(R (R (R Z7473 u16 16) u64 64) u80 80),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4212 u79 79),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1424,(R Z5247 u79 79),Z1424,Z1424⟩,⟨Z2225,Z6906,Z2225,Z2225⟩,⟨(R u60 Z3060 60),Z7688,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3505,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1017,Z4535,Z1017,Z1017⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z5511,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨Z2435,(R Z7151 u64 64),Z2435,Z2435⟩⟩,⟨⟨Z281,Z3716,Z281,Z281⟩,⟨(R Z1171 u24 24),Z4981,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1846,(R Z5754 u106 106),Z1846,Z1846⟩,⟨(R u49 Z2591 49),(R (R (R Z7423 u16 16) u24 24) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z531,Z4088,Z531,Z531⟩,⟨Z1353,(R Z5131 u106 106),Z1353,Z1353⟩,⟨(R u39 Z2003 39),(R (R Z6785 u16 16) u80 80),(R u39 Z2003 39),(R u39 Z2003 39)⟩,⟨(R u120 Z2879 120),(R Z7505 u24 24),(R u120 Z2879 120),(R u120 Z2879 120)⟩⟩,⟨⟨(R Z747 u16 16),Z4258,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1450,(R Z5280 u79 79),Z1450,Z1450⟩,⟨(R u60 Z2250 60),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R u127 Z3242 127),Z7720,(R u127 Z3242 127),(R u127 Z3242 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3543,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1034,(R Z4650 u106 106),Z1034,Z1034⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5542,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2483 u80 80),(R (R (R Z7201 u16 16) u64 64) u80 80),(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨(R (R (R Z348 u72 72) u79 79) u103 103),Z3761,(R (R (R Z348 u72 72) u79 79) u103 103),(R (R (R Z348 u72 72) u79 79) u103 103)⟩,⟨Z1228,Z5023,Z1228,Z1228⟩,⟨Z1862,Z6157,Z1862,Z1862⟩,⟨(R u120 Z2667 120),(R (R Z7439 u16 16) u80 80),(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨Z568,Z4143,Z568,Z568⟩,⟨Z1383,Z5178,Z1383,Z1383⟩,⟨Z2083,(R Z6821 u24 24),Z2083,Z2083⟩,⟨(R u49 Z2902 49),(R Z7622 u64 64),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z920,Z4322,Z920,Z920⟩,⟨(R u29 Z1477 29),Z5342,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R (R Z2289 u106 106) u124 124),Z7006,(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨Z3326,(R Z7758 u64 64),Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3418,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z967,Z4403,Z967,Z967⟩,⟨(R u29 Z1508 29),Z5422,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2322 109),(R (R Z7078 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z165,Z3633,Z165,Z165⟩,⟨Z1114,(R Z4926 u79 79),Z1114,Z1114⟩,⟨(R Z1812 u103 103),(R Z5618 u106 106),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2519 113),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3861,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1304,Z5082,Z1304,Z1304⟩,⟨Z1943,(R (R (R Z6345 u16 16) u64 64) u80 80),Z1943,Z1943⟩,⟨(R u120 Z2763 120),(R (R Z7461 u16 16) u80 80),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z611,(R Z4194 u79 79),Z611,Z611⟩,⟨Z1412,(R Z5225 u79 79),Z1412,Z1412⟩,⟨Z2211,Z6856,Z2211,Z2211⟩,⟨Z2999,(R Z7662 u24 24),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3462,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z993,Z4514,Z993,Z993⟩,⟨(R u29 Z1567 29),Z5458,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2364 109),(R Z7111 u24 24),(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨(R u65 Z226 65),Z3677,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1140,Z4957,Z1140,Z1140⟩,⟨Z1829,(R Z5688 u106 106),Z1829,Z1829⟩,⟨(R u113 Z2553 113),(R (R Z7409 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z499,(R Z4055 u79 79),Z499,Z499⟩,⟨Z1341,(R Z5108 u106 106),Z1341,Z1341⟩,⟨Z1974,(R Z6747 u64 64),Z1974,Z1974⟩,⟨(R u120 Z2867 120),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R Z694 u16 16),(R Z4218 u79 79),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u60 Z1428 60),(R Z5252 u79 79),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨Z2237,(R (R Z6933 u16 16) u80 80),Z2237,Z2237⟩,⟨(R u60 Z3067 60),Z7694,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3512,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1021,(R Z4562 u106 106),Z1021,Z1021⟩,⟨Z1650,Z5516,Z1650,Z1650⟩,⟨(R (R Z2458 u16 16) u64 64),Z7180,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z293,Z3722,Z293,Z293⟩,⟨Z1177,Z4993,Z1177,Z1177⟩,⟨Z1850,(R Z5796 u106 106),Z1850,Z1850⟩,⟨(R u113 Z2612 113),(R (R (R Z7427 u16 16) u24 24) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z546,Z4104,Z546,Z546⟩,⟨Z1357,(R Z5141 u106 106),Z1357,Z1357⟩,⟨(R u39 (R u8 Z2034 8) 39),(R (R Z6789 u16 16) u80 80),(R u39 (R u8 Z2034 8) 39),(R u39 (R u8 Z2034 8) 39)⟩,⟨(R u120 Z2883 120),Z7525,(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4270,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1461 u124 124),Z5315,(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u60 Z2256 60),(R Z6975 u24 24),(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨(R u127 (R Z3258 u125 125) 127),Z7730,(R u127 (R Z3258 u125 125) 127),(R u127 (R Z3258 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3574,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1038,(R Z4656 u106 106),Z1038,Z1038⟩,⟨Z1723,(R Z5552 u106 106),Z1723,Z1723⟩,⟨(R Z2487 u80 80),Z7240,(R Z2487 u80 80),(R Z2487 u80 80)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z3767,(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨(R u120 Z1234 120),Z5042,(R u120 Z1234 120),(R u120 Z1234 120)⟩,⟨Z1866,(R (R (R Z6301 u16 16) u24 24) u80 80),Z1866,Z1866⟩,⟨(R u49 Z2682 49),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z579,Z4148,Z579,Z579⟩,⟨Z1390,(R Z5197 u79 79),Z1390,Z1390⟩,⟨Z2145,(R Z6825 u24 24),Z2145,Z2145⟩,⟨(R u113 Z2933 113),(R Z7636 u24 24),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z926,Z4330,Z926,Z926⟩,⟨(R u93 Z1486 93),Z5363,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R Z2293 u124 124),Z7024,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3337,Z7776,Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3432,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z971,Z4434,Z971,Z971⟩,⟨(R u93 Z1528 93),Z5432,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2330 45),Z7082,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z182,Z3642,Z182,Z182⟩,⟨(R Z1119 u24 24),(R Z4931 u79 79),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R Z1817 u103 103),(R Z5633 u106 106),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2524 49),(R Z7382 u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z472,Z3873,Z472,Z472⟩,⟨Z1315,Z5090,Z1315,Z1315⟩,⟨Z1950,(R Z6470 u24 24),Z1950,Z1950⟩,⟨(R u120 Z2776 120),(R (R Z7465 u16 16) u80 80),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z615,(R Z4200 u79 79),Z615,Z615⟩,⟨Z1416,(R Z5230 u79 79),Z1416,Z1416⟩,⟨Z2215,(R Z6868 u64 64),Z2215,Z2215⟩,⟨(R u127 Z3038 127),(R Z7667 u24 24),(R u127 Z3038 127),(R u127 Z3038 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3467,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1003,Z4519,Z1003,Z1003⟩,⟨(R u93 Z1590 93),(R Z5474 u106 106),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 (R u39 Z2384 39) 45),(R (R Z7117 u24 24) u64 64),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩⟩,⟨⟨Z244,Z3684,Z244,Z244⟩,⟨Z1145,Z4968,Z1145,Z1145⟩,⟨Z1833,Z5711,Z1833,Z1833⟩,⟨(R u113 Z2557 113),(R (R Z7414 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z508 u106 106),Z4068,(R Z508 u106 106),(R Z508 u106 106)⟩,⟨Z1345,Z5116,Z1345,Z1345⟩,⟨(R u39 Z1983 39),Z6771,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u120 Z2871 120),(R (R Z7483 u16 16) u80 80),(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨Z715,(R (R Z4227 u79 79) u106 106),Z715,Z715⟩,⟨(R u60 Z1432 60),(R (R Z5261 u79 79) u106 106),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨Z2241,(R (R Z6937 u16 16) u80 80),Z2241,Z2241⟩,⟨(R (R u60 Z3075 60) u64 64),Z7702,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩⟩,⟨⟨⟨Z88,Z3528,Z88,Z88⟩,⟨Z1025,Z4568,Z1025,Z1025⟩,⟨(R Z1656 u80 80),(R Z5525 u106 106),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2466,(R (R Z7191 u16 16) u80 80),Z2466,Z2466⟩⟩,⟨⟨(R Z297 u72 72),Z3735,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1184,Z5003,Z1184,Z1184⟩,⟨Z1854,(R (R Z5970 u16 16) u80 80),Z1854,Z1854⟩,⟨(R u113 Z2616 113),(R (R (R Z7431 u16 16) u24 24) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z558,Z4126,Z558,Z558⟩,⟨Z1362,(R Z5150 u106 106),Z1362,Z1362⟩,⟨(R u8 Z2043 8),Z6795,(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨(R u120 Z2887 120),Z7554,(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4278,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1465 u124 124),Z5322,(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨Z2260,(R Z6979 u24 24),Z2260,Z2260⟩,⟨(R u127 (R Z3263 u125 125) 127),Z7734,(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3593,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1042,Z4906,Z1042,Z1042⟩,⟨Z1737,Z5572,Z1737,Z1737⟩,⟨(R u113 Z2507 113),(R Z7247 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u8 Z366 8),Z3794,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨(R u120 Z1242 120),(R Z5060 u79 79),(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨Z1870,(R (R Z6310 u16 16) u80 80),Z1870,Z1870⟩,⟨(R u113 Z2714 113),(R (R Z7447 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z588 u16 16),Z4154,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1394,(R Z5203 u79 79),Z1394,Z1394⟩,⟨Z2156,Z6833,Z2156,Z2156⟩,⟨(R u62 (R u60 Z2947 60) 62),(R Z7641 u24 24),(R u62 (R u60 Z2947 60) 62),(R u62 (R u60 Z2947 60) 62)⟩⟩,⟨⟨Z931,(R Z4343 u106 106),Z931,Z931⟩,⟨(R u93 Z1491 93),(R Z5375 u106 106),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2301 45),Z7057,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3352,(R Z7811 u64 64),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3439,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z983,Z4450,Z983,Z983⟩,⟨(R u93 Z1534 93),Z5438,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2334 45),Z7092,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R Z190 u72 72),Z3651,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1125,Z4941,Z1125,Z1125⟩,⟨Z1821,(R Z5656 u106 106),Z1821,Z1821⟩,⟨(R u49 Z2528 49),(R (R Z7401 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z481,Z3877,Z481,Z481⟩,⟨Z1323,(R Z5095 u106 106),Z1323,Z1323⟩,⟨Z1960,Z6720,Z1960,Z1960⟩,⟨(R u39 Z2803 39),(R (R Z7469 u16 16) u80 80),(R u39 Z2803 39),(R u39 Z2803 39)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4207 u79 79),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u60 Z1420 60),(R Z5238 u79 79),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2220,Z6890,Z2220,Z2220⟩,⟨(R Z3049 u124 124),(R (R Z7672 u24 24) u64 64),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3495,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1011 u24 24),(R Z4528 u106 106),(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨(R (R Z1627 u16 16) u24 24),(R Z5489 u106 106),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u45 (R u39 Z2397 39) 45),(R Z7144 u64 64),(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩⟩,⟨⟨(R u8 Z261 8),Z3710,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨Z1161,Z4973,Z1161,Z1161⟩,⟨Z1837,Z5720,Z1837,Z1837⟩,⟨(R u49 Z2578 49),(R (R Z7418 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z512,Z4083,Z512,Z512⟩,⟨Z1349,Z5121,Z1349,Z1349⟩,⟨(R u39 Z1998 39),(R (R (R Z6781 u16 16) u24 24) u80 80),(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨(R u120 Z2875 120),(R (R (R Z7487 u16 16) u64 64) u80 80),(R u120 Z2875 120),(R u120 Z2875 120)⟩⟩,⟨⟨(R Z721 u80 80),(R Z4235 u79 79),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1442,(R (R Z5270 u79 79) u106 106),Z1442,Z1442⟩,⟨(R u60 Z2245 60),(R (R Z6941 u16 16) u80 80),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),Z7712,(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3536,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1030,(R Z4595 u106 106),Z1030,Z1030⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5533,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2473,(R (R Z7196 u16 16) u80 80),Z2473,Z2473⟩⟩,⟨⟨(R u39 (R u8 Z309 8) 39),Z3756,(R u39 (R u8 Z309 8) 39),(R u39 (R u8 Z309 8) 39)⟩,⟨Z1197,(R Z5014 u106 106),Z1197,Z1197⟩,⟨Z1858,Z6070,Z1858,Z1858⟩,⟨(R Z2651 u56 56),(R (R Z7435 u16 16) u80 80),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨(R Z563 u79 79),Z4136,(R Z563 u79 79),(R Z563 u79 79)⟩,⟨Z1374,Z5159,Z1374,Z1374⟩,⟨(R u120 Z2068 120),Z6815,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u120 Z2891 120),(R (R Z7577 u24 24) u64 64),(R u120 Z2891 120),(R u120 Z2891 120)⟩⟩,⟨⟨Z901,Z4296,Z901,Z901⟩,⟨(R u29 Z1471 29),(R Z5333 u106 106),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2273,Z6987,Z2273,Z2273⟩,⟨(R u120 Z3310 120),Z7742,(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩⟩,⟨⟨⟨Z141,Z3614,Z141,Z141⟩,⟨(R u93 Z1076 93),Z4912,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1760 u106 106),Z5599,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2511 113),(R (R Z7296 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u24 24),Z3817,(R (R (R u8 Z378 8) u16 16) u24 24),(R (R (R u8 Z378 8) u16 16) u24 24)⟩,⟨(R u29 Z1255 29),(R Z5064 u79 79),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z1906 109),(R (R Z6321 u16 16) u80 80),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R Z2731 u125 125),(R (R (R Z7452 u16 16) u64 64) u80 80),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z594,(R Z4164 u106 106),Z594,Z594⟩,⟨Z1402,(R Z5211 u79 79),Z1402,Z1402⟩,⟨Z2161,Z6840,Z2161,Z2161⟩,⟨(R u60 Z2962 60),(R Z7645 u24 24),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z936,Z4370,Z936,Z936⟩,⟨Z1500,Z5384,Z1500,Z1500⟩,⟨(R (R u45 Z2312 45) u61 61),(R (R (R Z7070 u16 16) u24 24) u80 80),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3392,Z7830,Z3392,Z3392⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3399,(R Z7842 u64 64),(R u1 Z15 1)⟩,⟨Z958,Z4380,Z958,Z958⟩,⟨(R u29 Z1505 29),Z5419,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2318 109),(R (R Z7075 u16 16) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨(R u8 Z158 8),Z3619,(R u8 Z158 8),(R u8 Z158 8)⟩,⟨Z1095,(R Z4923 u79 79),Z1095,Z1095⟩,⟨(R u39 Z1770 39),(R Z5610 u106 106),(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2516 113),(R (R Z7303 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3854,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1287 93),Z5078,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1936,(R (R Z6338 u16 16) u80 80),Z1936,Z1936⟩,⟨(R u62 Z2752 62),(R (R Z7458 u16 16) u80 80),(R u62 Z2752 62),(R u62 Z2752 62)⟩⟩,⟨⟨Z605,Z4172,Z605,Z605⟩,⟨Z1409,(R Z5222 u79 79),Z1409,Z1409⟩,⟨Z2204,Z6849,Z2204,Z2204⟩,⟨(R (R Z2996 u106 106) u124 124),(R Z7654 u24 24),(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3456,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z989,(R Z4487 u106 106),Z989,Z989⟩,⟨(R u29 Z1556 29),Z5454,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u62 (R u45 Z2339 45) 62),(R Z7107 u24 24),(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩⟩,⟨⟨(R u1 Z200 1),Z3672,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1134,Z4952,Z1134,Z1134⟩,⟨Z1826,(R Z5673 u106 106),Z1826,Z1826⟩,⟨(R u113 Z2550 113),(R (R Z7406 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z491,Z4051,Z491,Z491⟩,⟨Z1333,Z5104,Z1333,Z1333⟩,⟨Z1971,(R Z6736 u24 24),Z1971,Z1971⟩,⟨(R u127 (R u120 Z2822 120) 127),(R (R Z7474 u16 16) u80 80),(R u127 (R u120 Z2822 120) 127),(R u127 (R u120 Z2822 120) 127)⟩⟩,⟨⟨Z671,(R Z4214 u79 79),Z671,Z671⟩,⟨Z1425,(R Z5248 u79 79),Z1425,Z1425⟩,⟨Z2229,Z6907,Z2229,Z2229⟩,⟨(R u60 Z3061 60),Z7689,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3506,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1018,Z4536,Z1018,Z1018⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z5512,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨Z2440,Z7155,Z2440,Z2440⟩⟩,⟨⟨Z282,Z3718,Z282,Z282⟩,⟨(R Z1172 u24 24),(R Z4984 u106 106),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1847,Z5756,Z1847,Z1847⟩,⟨(R u113 Z2603 113),(R (R (R Z7424 u16 16) u24 24) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z536,(R Z4095 u106 106),Z536,Z536⟩,⟨Z1354,Z5133,Z1354,Z1354⟩,⟨Z2030,(R (R Z6786 u16 16) u80 80),Z2030,Z2030⟩,⟨(R u120 Z2880 120),(R Z7509 u24 24),(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨(R Z748 u16 16),Z4260,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1451,(R (R Z5292 u79 79) u106 106),Z1451,Z1451⟩,⟨(R u60 Z2252 60),(R Z6971 u24 24),(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨(R u127 Z3243 127),Z7721,(R u127 Z3243 127),(R u127 Z3243 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3564,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1035,(R Z4651 u106 106),Z1035,Z1035⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5544 u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2484 u80 80),Z7206,(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3762,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1229,Z5024,Z1229,Z1229⟩,⟨Z1863,(R Z6165 u64 64),Z1863,Z1863⟩,⟨Z2670,(R (R Z7440 u16 16) u80 80),Z2670,Z2670⟩⟩,⟨⟨Z569,Z4144,Z569,Z569⟩,⟨Z1384,(R Z5193 u79 79),Z1384,Z1384⟩,⟨(R u45 Z2084 45),(R Z6822 u24 24),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u113 Z2921 113),(R Z7633 u24 24),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z922,Z4326,Z922,Z922⟩,⟨(R (R u29 Z1483 29) u61 61),Z5347,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R Z2290 u106 106),Z7013,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3328,Z7769,Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3422,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z968,Z4404,Z968,Z968⟩,⟨(R u62 (R u29 Z1509 29) 62),(R Z5424 u106 106),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u109 Z2326 109),(R (R Z7079 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z175,Z3635,Z175,Z175⟩,⟨(R Z1116 u24 24),(R Z4927 u79 79),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R Z1813 u103 103),Z5619,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2521 113),(R (R Z7342 u24 24) u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z455,Z3863,Z455,Z455⟩,⟨Z1307,Z5083,Z1307,Z1307⟩,⟨Z1946,(R (R (R Z6346 u16 16) u64 64) u80 80),Z1946,Z1946⟩,⟨(R u120 Z2764 120),(R (R Z7462 u16 16) u80 80),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R Z612 u80 80),(R Z4196 u79 79),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1413,(R Z5226 u79 79),Z1413,Z1413⟩,⟨Z2212,Z6857,Z2212,Z2212⟩,⟨(R u60 Z3008 60),(R Z7663 u24 24),(R u60 Z3008 60),(R u60 Z3008 60)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3463,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z997,Z4515,Z997,Z997⟩,⟨(R u93 Z1580 93),Z5459,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R Z2381 u106 106) u126 126),(R Z7112 u24 24),(R (R Z2381 u106 106) u126 126),(R (R Z2381 u106 106) u126 126)⟩⟩,⟨⟨(R u65 Z227 65),Z3679,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1142,Z4960,Z1142,Z1142⟩,⟨Z1830,Z5693,Z1830,Z1830⟩,⟨(R u113 Z2554 113),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z502,(R Z4056 u79 79),Z502,Z502⟩,⟨Z1342,Z5109,Z1342,Z1342⟩,⟨Z1975,(R (R Z6749 u16 16) u80 80),Z1975,Z1975⟩,⟨(R u120 Z2868 120),(R (R Z7479 u16 16) u80 80),(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨(R Z695 u16 16),(R Z4219 u79 79),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u60 Z1429 60),(R Z5253 u79 79),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2238,(R (R (R Z6934 u16 16) u24 24) u80 80),Z2238,Z2238⟩,⟨(R u60 Z3068 60),Z7695,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3514,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1022,(R Z4563 u106 106),Z1022,Z1022⟩,⟨(R Z1653 u80 80),Z5521,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z7187 u64 64),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨(R Z294 u72 72),Z3724,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1179,(R Z4995 u106 106),Z1179,Z1179⟩,⟨Z1851,(R Z5797 u106 106),Z1851,Z1851⟩,⟨(R u113 Z2613 113),(R (R (R Z7428 u16 16) u24 24) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z547,(R Z4122 u79 79),Z547,Z547⟩,⟨Z1358,Z5142,Z1358,Z1358⟩,⟨(R u39 Z2035 39),(R (R Z6790 u16 16) u80 80),(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R u120 Z2884 120),Z7529,(R u120 Z2884 120),(R u120 Z2884 120)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4272,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1462 u124 124),Z5316,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨Z2257,(R Z6976 u24 24),Z2257,Z2257⟩,⟨(R u127 (R Z3259 u125 125) 127),(R Z7731 u64 64),(R u127 (R Z3259 u125 125) 127),(R u127 (R Z3259 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3575,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1039,Z4675,Z1039,Z1039⟩,⟨Z1733,Z5553,Z1733,Z1733⟩,⟨(R u49 Z2493 49),Z7241,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R u8 Z354 8),Z3773,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R u120 Z1236 120),(R Z5057 u79 79),(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨Z1867,(R (R (R Z6302 u16 16) u24 24) u80 80),Z1867,Z1867⟩,⟨(R u49 Z2688 49),(R (R Z7444 u16 16) u80 80),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z580,Z4150,Z580,Z580⟩,⟨Z1391,(R Z5199 u79 79),Z1391,Z1391⟩,⟨Z2150,(R Z6826 u24 24),Z2150,Z2150⟩,⟨(R u113 Z2934 113),(R Z7637 u24 24),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z927,Z4331,Z927,Z927⟩,⟨(R u93 Z1487 93),Z5364,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R (R Z2294 u106 106) u124 124),Z7028,(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨Z3339,Z7779,Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3433,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z979,(R Z4442 u106 106),Z979,Z979⟩,⟨(R u93 Z1529 93),Z5433,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2331 45),(R Z7083 u24 24),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z187,Z3644,Z187,Z187⟩,⟨(R Z1121 u24 24),(R Z4932 u79 79),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1818,Z5638,Z1818,Z1818⟩,⟨(R u49 Z2525 49),(R (R Z7398 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z475,Z3874,Z475,Z475⟩,⟨Z1316,Z5091,Z1316,Z1316⟩,⟨Z1951,Z6538,Z1951,Z1951⟩,⟨Z2779,(R (R Z7466 u16 16) u80 80),Z2779,Z2779⟩⟩,⟨⟨(R Z616 u80 80),(R Z4202 u79 79),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u60 Z1417 60),(R Z5235 u79 79),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2217,Z6871,Z2217,Z2217⟩,⟨(R u127 Z3042 127),(R Z7668 u24 24),(R u127 Z3042 127),(R u127 Z3042 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3488,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1004,Z4520,Z1004,Z1004⟩,⟨(R u127 (R u93 Z1592 93) 127),Z5475,(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u45 Z2386 45),Z7120,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z247,Z3688,Z247,Z247⟩,⟨Z1146,Z4969,Z1146,Z1146⟩,⟨Z1834,Z5712,Z1834,Z1834⟩,⟨(R u113 Z2558 113),(R (R Z7415 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z509 u106 106),Z4074,(R Z509 u106 106),(R Z509 u106 106)⟩,⟨Z1346,Z5117,Z1346,Z1346⟩,⟨(R u39 Z1984 39),(R Z6778 u64 64),(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u120 Z2872 120),(R (R Z7484 u16 16) u80 80),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨(R Z718 u80 80),(R (R Z4228 u79 79) u106 106),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u60 Z1433 60),(R Z5262 u79 79),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨Z2242,(R (R Z6938 u16 16) u80 80),Z2242,Z2242⟩,⟨(R u60 Z3076 60),Z7707,(R u60 Z3076 60),(R u60 Z3076 60)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3530,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1026,Z4571,Z1026,Z1026⟩,⟨(R Z1657 u80 80),Z5526,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2467,(R (R Z7192 u16 16) u80 80),Z2467,Z2467⟩⟩,⟨⟨(R Z299 u72 72),Z3737,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1186,(R Z5005 u106 106),Z1186,Z1186⟩,⟨Z1855,(R Z5982 u24 24),Z1855,Z1855⟩,⟨(R u113 Z2617 113),(R (R (R Z7432 u16 16) u24 24) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z559 u79 79),Z4128,(R Z559 u79 79),(R Z559 u79 79)⟩,⟨Z1368,Z5151,Z1368,Z1368⟩,⟨(R u8 Z2045 8),Z6803,(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨(R u120 Z2888 120),Z7562,(R u120 Z2888 120),(R u120 Z2888 120)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4280,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1468 29),Z5329,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u60 Z2261 60),(R (R Z6981 u24 24) u64 64),(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨(R u127 (R u120 Z3298 120) 127),Z7735,(R u127 (R u120 Z3298 120) 127),(R u127 (R u120 Z3298 120) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3594,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u29 Z1044 29),Z4907,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1750,Z5587,Z1750,Z1750⟩,⟨(R u113 Z2508 113),Z7258,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R (R (R u8 Z374 8) u16 16) u24 24),Z3799,(R (R (R u8 Z374 8) u16 16) u24 24),(R (R (R u8 Z374 8) u16 16) u24 24)⟩,⟨(R u120 Z1245 120),(R Z5061 u79 79),(R u120 Z1245 120),(R u120 Z1245 120)⟩,⟨Z1871,(R (R Z6313 u16 16) u80 80),Z1871,Z1871⟩,⟨(R u113 Z2719 113),(R (R Z7448 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z590 u16 16),Z4155,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1395,(R Z5208 u79 79),Z1395,Z1395⟩,⟨Z2157,Z6836,Z2157,Z2157⟩,⟨(R u62 (R u60 Z2957 60) 62),(R (R Z7642 u24 24) u64 64),(R u62 (R u60 Z2957 60) 62),(R u62 (R u60 Z2957 60) 62)⟩⟩,⟨⟨Z932,Z4346,Z932,Z932⟩,⟨(R u93 Z1493 93),Z5376,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2302 45),(R Z7067 u64 64),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3357,Z7820,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3451,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z984,Z4451,Z984,Z984⟩,⟨(R Z1552 u126 126),Z5443,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u62 (R u45 Z2335 45) 62),(R Z7095 u24 24),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩⟩,⟨⟨Z191,Z3653,Z191,Z191⟩,⟨Z1127,Z4942,Z1127,Z1127⟩,⟨Z1822,Z5657,Z1822,Z1822⟩,⟨(R u49 Z2529 49),(R (R Z7402 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z483,Z3878,Z483,Z483⟩,⟨Z1327,Z5096,Z1327,Z1327⟩,⟨Z1961,Z6728,Z1961,Z1961⟩,⟨(R (R Z2809 u56 56) u63 63),(R (R Z7470 u16 16) u80 80),(R (R Z2809 u56 56) u63 63),(R (R Z2809 u56 56) u63 63)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R Z4208 u79 79),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨Z1421,(R (R Z5240 u79 79) u106 106),Z1421,Z1421⟩,⟨Z2222,Z6893,Z2222,Z2222⟩,⟨(R u60 Z3054 60),(R Z7676 u24 24),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3496,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1014 u24 24),Z4532,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R (R Z1628 u24 24) u64 64),Z5494,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u109 Z2409 109),Z7145,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R u8 Z262 8),Z3712,(R u8 Z262 8),(R u8 Z262 8)⟩,⟨Z1167,Z4974,Z1167,Z1167⟩,⟨Z1838,(R Z5732 u106 106),Z1838,Z1838⟩,⟨(R u49 Z2579 49),(R (R Z7420 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z518,Z4084,Z518,Z518⟩,⟨Z1350,Z5122,Z1350,Z1350⟩,⟨(R u39 Z1999 39),(R (R Z6782 u16 16) u80 80),(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨(R u120 Z2876 120),(R (R (R Z7488 u16 16) u64 64) u80 80),(R u120 Z2876 120),(R u120 Z2876 120)⟩⟩,⟨⟨Z722,(R Z4236 u79 79),Z722,Z722⟩,⟨Z1444,(R Z5272 u79 79),Z1444,Z1444⟩,⟨Z2246,(R (R Z6942 u16 16) u80 80),Z2246,Z2246⟩,⟨(R (R u62 (R Z3181 u61 61) 62) u64 64),Z7715,(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3538,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1031,(R Z4596 u106 106),Z1031,Z1031⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5535 u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2475,(R (R Z7197 u16 16) u80 80),Z2475,Z2475⟩⟩,⟨⟨(R u39 (R u8 Z310 8) 39),Z3758,(R u39 (R u8 Z310 8) 39),(R u39 (R u8 Z310 8) 39)⟩,⟨Z1198,Z5015,Z1198,Z1198⟩,⟨Z1859,(R Z6098 u64 64),Z1859,Z1859⟩,⟨(R u120 Z2660 120),(R (R Z7436 u16 16) u80 80),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨(R Z564 u79 79),Z4138,(R Z564 u79 79),(R Z564 u79 79)⟩,⟨Z1375,Z5160,Z1375,Z1375⟩,⟨(R u120 Z2070 120),(R Z6817 u64 64),(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u120 Z2892 120),Z7578,(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨Z906,Z4314,Z906,Z906⟩,⟨(R u29 Z1473 29),Z5334,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2275,Z6989,Z2275,Z2275⟩,⟨Z3319,Z7748,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u8 Z146 8),Z3615,(R u8 Z146 8),(R u8 Z146 8)⟩,⟨(R u93 Z1077 93),Z4915,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1761,(R Z5601 u106 106),Z1761,Z1761⟩,⟨(R u113 Z2512 113),(R (R Z7298 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u24 24),Z3818,(R (R (R u8 Z379 8) u16 16) u24 24),(R (R (R u8 Z379 8) u16 16) u24 24)⟩,⟨(R u29 Z1266 29),(R (R Z5066 u79 79) u106 106),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u109 Z1917 109),(R (R Z6322 u16 16) u80 80),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2734,(R (R Z7453 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨Z595,Z4166,Z595,Z595⟩,⟨Z1404,(R Z5213 u79 79),Z1404,Z1404⟩,⟨Z2189,Z6841,Z2189,Z2189⟩,⟨(R u62 Z2965 62),(R Z7649 u24 24),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z941,Z4374,Z941,Z941⟩,⟨(R u29 Z1501 29),Z5385,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2313 109),(R (R Z7071 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3393,(R Z7831 u64 64),Z3393,Z3393⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3413,(R Z7852 u64 64),(R u1 Z16 1)⟩,⟨Z959,Z4400,Z959,Z959⟩,⟨(R u29 Z1506 29),Z5420,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2319 109),(R (R Z7076 u16 16) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨(R u8 Z159 8),Z3620,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨Z1102,(R Z4924 u79 79),Z1102,Z1102⟩,⟨Z1789,Z5611,Z1789,Z1789⟩,⟨(R u113 Z2517 113),(R (R Z7304 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3858,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1292 93),Z5079,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1937,(R (R Z6341 u16 16) u80 80),Z1937,Z1937⟩,⟨(R u62 Z2754 62),(R (R Z7459 u16 16) u80 80),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z606,(R Z4190 u79 79),Z606,Z606⟩,⟨Z1410,(R Z5223 u79 79),Z1410,Z1410⟩,⟨Z2209,Z6850,Z2209,Z2209⟩,⟨(R (R Z2997 u106 106) u126 126),(R (R Z7659 u24 24) u64 64),(R (R Z2997 u106 106) u126 126),(R (R Z2997 u106 106) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3458,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z991,Z4494,Z991,Z991⟩,⟨(R u29 Z1564 29),Z5455,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2357 109),(R Z7108 u24 24),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z218,Z3674,Z218,Z218⟩,⟨Z1135,Z4954,Z1135,Z1135⟩,⟨Z1827,Z5674,Z1827,Z1827⟩,⟨(R u113 Z2551 113),(R (R Z7407 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z496,Z4052,Z496,Z496⟩,⟨Z1335,Z5105,Z1335,Z1335⟩,⟨Z1972,Z6737,Z1972,Z1972⟩,⟨(R u127 Z2828 127),(R (R Z7476 u16 16) u80 80),(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨(R Z692 u16 16),(R Z4215 u79 79),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u60 Z1426 60),(R Z5249 u79 79),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2235,Z6921,Z2235,Z2235⟩,⟨(R u60 Z3062 60),Z7690,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3508,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1019,Z4555,Z1019,Z1019⟩,⟨Z1637,(R Z5514 u106 106),Z1637,Z1637⟩,⟨(R Z2456 u64 64),(R Z7157 u64 64),(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z290,Z3719,Z290,Z290⟩,⟨(R Z1173 u24 24),Z4986,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1848,(R Z5769 u106 106),Z1848,Z1848⟩,⟨(R u113 Z2604 113),(R (R (R Z7425 u16 16) u24 24) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z541,Z4099,Z541,Z541⟩,⟨Z1355,Z5138,Z1355,Z1355⟩,⟨(R u39 Z2031 39),(R (R Z6787 u16 16) u80 80),(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R u120 Z2881 120),Z7519,(R u120 Z2881 120),(R u120 Z2881 120)⟩⟩,⟨⟨Z750,Z4262,Z750,Z750⟩,⟨Z1453,(R (R Z5293 u79 79) u106 106),Z1453,Z1453⟩,⟨(R u60 Z2254 60),(R Z6972 u24 24),(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R u127 Z3244 127),(R Z7722 u64 64),(R u127 Z3244 127),(R u127 Z3244 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3566,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1036,(R Z4654 u106 106),Z1036,Z1036⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5545,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2485 u80 80),Z7238,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u103 103),Z3763,(R (R (R Z350 u72 72) u79 79) u103 103),(R (R (R Z350 u72 72) u79 79) u103 103)⟩,⟨(R u120 Z1231 120),(R Z5036 u106 106),(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨Z1864,(R (R Z6294 u16 16) u80 80),Z1864,Z1864⟩,⟨(R u120 Z2673 120),(R (R Z7441 u16 16) u80 80),(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨Z573,Z4146,Z573,Z573⟩,⟨Z1385,(R Z5194 u79 79),Z1385,Z1385⟩,⟨(R u109 Z2122 109),(R Z6823 u24 24),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u113 Z2927 113),(R Z7634 u24 24),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z923,Z4327,Z923,Z923⟩,⟨(R u93 Z1484 93),Z5352,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R Z2291 u106 106) u124 124),(R Z7015 u64 64),(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨Z3333,Z7770,Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3424,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z969,Z4422,Z969,Z969⟩,⟨(R u62 (R u29 Z1510 29) 62),Z5425,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R (R u109 Z2328 109) u125 125),(R (R Z7080 u16 16) u80 80),(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩⟩,⟨⟨Z176,Z3637,Z176,Z176⟩,⟨(R Z1117 u24 24),(R Z4928 u79 79),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R Z1814 u103 103),Z5620,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2522,Z7345,Z2522,Z2522⟩⟩,⟨⟨Z459,Z3866,Z459,Z459⟩,⟨Z1309,Z5088,Z1309,Z1309⟩,⟨Z1947,Z6389,Z1947,Z1947⟩,⟨(R u120 Z2772 120),(R (R Z7463 u16 16) u80 80),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R Z613 u80 80),(R Z4198 u79 79),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1414,(R (R Z5228 u79 79) u106 106),Z1414,Z1414⟩,⟨Z2213,(R Z6862 u64 64),Z2213,Z2213⟩,⟨(R u60 Z3009 60),(R Z7664 u24 24),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3464,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z998,Z4516,Z998,Z998⟩,⟨(R u93 Z1581 93),(R Z5466 u106 106),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2382,(R Z7113 u24 24),Z2382,Z2382⟩⟩,⟨⟨(R u65 Z232 65),Z3680,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1143,Z4961,Z1143,Z1143⟩,⟨Z1831,Z5708,Z1831,Z1831⟩,⟨(R u113 Z2555 113),(R (R (R Z7411 u16 16) u24 24) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z506,Z4058,Z506,Z506⟩,⟨Z1343,Z5110,Z1343,Z1343⟩,⟨Z1976,Z6756,Z1976,Z1976⟩,⟨(R u120 Z2869 120),(R (R Z7480 u16 16) u80 80),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨Z696,(R Z4220 u79 79),Z696,Z696⟩,⟨Z1430,(R Z5258 u79 79),Z1430,Z1430⟩,⟨Z2239,(R (R Z6935 u16 16) u80 80),Z2239,Z2239⟩,⟨(R u60 Z3072 60),Z7698,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3525,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1023,(R Z4564 u106 106),Z1023,Z1023⟩,⟨Z1654,Z5522,Z1654,Z1654⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z7188 u16 16) u80 80),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨(R Z295 u72 72),Z3726,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1180,Z4997,Z1180,Z1180⟩,⟨Z1852,Z5802,Z1852,Z1852⟩,⟨(R u113 Z2614 113),(R (R (R Z7429 u16 16) u24 24) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z548,(R Z4123 u79 79),Z548,Z548⟩,⟨Z1359,Z5143,Z1359,Z1359⟩,⟨(R u39 (R u8 Z2037 8) 39),(R (R Z6791 u16 16) u80 80),(R u39 (R u8 Z2037 8) 39),(R u39 (R u8 Z2037 8) 39)⟩,⟨(R u120 Z2885 120),Z7532,(R u120 Z2885 120),(R u120 Z2885 120)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4274,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1463 u124 124),Z5318,(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u60 Z2258 60),(R Z6977 u24 24),(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨(R u127 (R Z3260 u125 125) 127),(R Z7732 u64 64),(R u127 (R Z3260 u125 125) 127),(R u127 (R Z3260 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3589,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1040,Z4676,Z1040,Z1040⟩,⟨Z1735,Z5554,Z1735,Z1735⟩,⟨(R u49 Z2505 49),Z7242,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u8 Z357 8),Z3774,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1238,(R Z5058 u79 79),Z1238,Z1238⟩,⟨Z1868,(R (R Z6306 u16 16) u80 80),Z1868,Z1868⟩,⟨(R u113 Z2708 113),(R (R Z7445 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z581,Z4151,Z581,Z581⟩,⟨Z1392,(R (R Z5201 u79 79) u106 106),Z1392,Z1392⟩,⟨Z2151,(R (R Z6828 u24 24) u64 64),Z2151,Z2151⟩,⟨(R Z2942 u125 125),(R Z7639 u24 24),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨Z929,Z4332,Z929,Z929⟩,⟨(R u93 Z1489 93),(R Z5366 u106 106),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2297 45),(R (R Z7038 u16 16) u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3341,(R Z7781 u64 64),Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3434,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z980,(R Z4443 u106 106),Z980,Z980⟩,⟨(R u93 Z1531 93),(R Z5436 u106 106),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u62 (R u45 Z2332 45) 62),Z7084,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩⟩,⟨⟨(R Z188 u72 72),Z3647,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1122,Z4938,Z1122,Z1122⟩,⟨Z1819,Z5653,Z1819,Z1819⟩,⟨(R u49 Z2526 49),(R (R (R Z7399 u16 16) u24 24) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z478,Z3875,Z478,Z478⟩,⟨Z1321,Z5092,Z1321,Z1321⟩,⟨Z1954,(R (R Z6716 u16 16) u80 80),Z1954,Z1954⟩,⟨(R Z2785 u126 126),(R (R (R Z7467 u16 16) u64 64) u80 80),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R Z617 u80 80),(R Z4203 u79 79),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1418,(R Z5236 u79 79),Z1418,Z1418⟩,⟨Z2218,(R Z6873 u64 64),Z2218,Z2218⟩,⟨(R u127 Z3043 127),(R Z7669 u24 24),(R u127 Z3043 127),(R u127 Z3043 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3489,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1005,(R Z4526 u106 106),Z1005,Z1005⟩,⟨(R u127 (R u93 Z1594 93) 127),Z5476,(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u45 (R u39 Z2393 39) 45),(R Z7127 u64 64),(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩⟩,⟨⟨Z255,Z3707,Z255,Z255⟩,⟨Z1147,Z4970,Z1147,Z1147⟩,⟨Z1835,(R Z5718 u106 106),Z1835,Z1835⟩,⟨Z2574,(R (R Z7416 u16 16) u80 80),Z2574,Z2574⟩⟩,⟨⟨(R Z510 u106 106),Z4078,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1347,Z5118,Z1347,Z1347⟩,⟨(R u39 Z1987 39),(R (R Z6779 u16 16) u80 80),(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u120 Z2873 120),(R (R (R Z7485 u16 16) u64 64) u80 80),(R u120 Z2873 120),(R u120 Z2873 120)⟩⟩,⟨⟨(R Z719 u80 80),(R Z4231 u79 79),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1440,(R Z5263 u79 79),Z1440,Z1440⟩,⟨Z2243,(R (R Z6939 u16 16) u80 80),Z2243,Z2243⟩,⟨(R (R u60 Z3077 60) u64 64),Z7709,(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3531,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1027,Z4572,Z1027,Z1027⟩,⟨(R Z1658 u80 80),Z5527,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨Z2469,(R (R Z7193 u16 16) u80 80),Z2469,Z2469⟩⟩,⟨⟨Z300,Z3739,Z300,Z300⟩,⟨Z1195,Z5006,Z1195,Z1195⟩,⟨Z1856,(R (R Z6042 u16 16) u80 80),Z1856,Z1856⟩,⟨Z2628,(R (R (R (R Z7433 u16 16) u24 24) u64 64) u80 80),Z2628,Z2628⟩⟩,⟨⟨(R Z560 u79 79),Z4130,(R Z560 u79 79),(R Z560 u79 79)⟩,⟨Z1369,Z5152,Z1369,Z1369⟩,⟨(R u8 Z2048 8),(R Z6805 u64 64),(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨(R u120 Z2889 120),(R Z7570 u24 24),(R u120 Z2889 120),(R u120 Z2889 120)⟩⟩,⟨⟨Z883,Z4290,Z883,Z883⟩,⟨(R u29 Z1469 29),Z5330,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u60 Z2262 60),Z6982,(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨(R u127 (R u120 Z3299 120) 127),(R Z7740 u64 64),(R u127 (R u120 Z3299 120) 127),(R u127 (R u120 Z3299 120) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3595,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1065,Z4910,Z1065,Z1065⟩,⟨Z1751,(R Z5591 u106 106),Z1751,Z1751⟩,⟨(R u113 Z2509 113),(R (R Z7294 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z3800,(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨(R Z1248 u72 72),(R Z5062 u79 79),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u45 (R u39 Z1873 39) 45),(R (R Z6314 u16 16) u80 80),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u113 Z2720 113),(R (R Z7450 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z591 u16 16),(R Z4162 u106 106),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1396,(R Z5209 u79 79),Z1396,Z1396⟩,⟨Z2158,(R Z6838 u64 64),Z2158,Z2158⟩,⟨(R u62 (R u60 Z2958 60) 62),(R Z7643 u24 24),(R u62 (R u60 Z2958 60) 62),(R u62 (R u60 Z2958 60) 62)⟩⟩,⟨⟨Z933,Z4350,Z933,Z933⟩,⟨(R u93 Z1496 93),Z5377,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2303 45),(R (R Z7068 u16 16) u80 80),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3359,Z7821,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3452,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z985,Z4452,Z985,Z985⟩,⟨Z1553,Z5444,Z1553,Z1553⟩,⟨(R u45 Z2336 45),Z7099,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R Z192 u72 72),Z3656,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1131,Z4943,Z1131,Z1131⟩,⟨Z1823,Z5658,Z1823,Z1823⟩,⟨(R u49 Z2530 49),(R (R Z7403 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z485,Z3879,Z485,Z485⟩,⟨Z1328,Z5097,Z1328,Z1328⟩,⟨Z1962,(R (R Z6733 u16 16) u80 80),Z1962,Z1962⟩,⟨(R u127 (R u120 Z2815 120) 127),(R (R Z7471 u16 16) u80 80),(R u127 (R u120 Z2815 120) 127),(R u127 (R u120 Z2815 120) 127)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4210 u79 79),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u60 Z1422 60),(R Z5241 u79 79),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨Z2223,(R Z6900 u64 64),Z2223,Z2223⟩,⟨(R u60 Z3055 60),(R (R Z7677 u24 24) u64 64),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3498,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1015 u24 24),Z4533,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5509,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u127 (R u109 Z2411 109) 127),Z7146,(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩⟩,⟨⟨(R u8 Z263 8),Z3713,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨(R Z1169 u24 24),Z4979,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1840,(R Z5733 u106 106),Z1840,Z1840⟩,⟨(R u49 Z2588 49),(R (R Z7421 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z519,Z4086,Z519,Z519⟩,⟨Z1351,Z5128,Z1351,Z1351⟩,⟨(R u39 Z2001 39),(R (R Z6783 u16 16) u80 80),(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨(R u120 Z2877 120),Z7498,(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨(R Z745 u16 16),Z4254,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1445,(R (R Z5278 u79 79) u106 106),Z1445,Z1445⟩,⟨(R u60 Z2248 60),(R (R Z6943 u16 16) u80 80),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R (R u62 (R Z3182 u61 61) 62) u64 64),Z7716,(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3540,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1032,Z4599,Z1032,Z1032⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5536,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2478,(R (R Z7199 u16 16) u80 80),Z2478,Z2478⟩⟩,⟨⟨(R u39 Z320 39),Z3759,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1199,Z5016,Z1199,Z1199⟩,⟨Z1860,(R (R Z6109 u16 16) u80 80),Z1860,Z1860⟩,⟨(R u120 Z2661 120),(R (R Z7437 u16 16) u80 80),(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨Z565,Z4139,Z565,Z565⟩,⟨Z1380,(R Z5172 u106 106),Z1380,Z1380⟩,⟨(R u120 Z2073 120),(R Z6819 u24 24),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨Z2893,(R Z7587 u64 64),Z2893,Z2893⟩⟩,⟨⟨Z907,Z4316,Z907,Z907⟩,⟨(R u29 Z1474 29),Z5335,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2277,Z6998,Z2277,Z2277⟩,⟨Z3320,Z7751,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u8 Z147 8),Z3616,(R u8 Z147 8),(R u8 Z147 8)⟩,⟨(R u93 Z1082 93),Z4916,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1762 u106 106),Z5602,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2513 113),(R (R Z7299 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3820,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1267 29),(R Z5067 u79 79),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R Z1920 u103 103),(R (R Z6326 u16 16) u80 80),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u62 Z2742 62),(R (R Z7454 u16 16) u80 80),(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨Z599,Z4167,Z599,Z599⟩,⟨Z1406,(R (R Z5215 u79 79) u106 106),Z1406,Z1406⟩,⟨Z2197,Z6842,Z2197,Z2197⟩,⟨(R (R (R Z2993 u106 106) u124 124) u126 126),(R (R Z7651 u24 24) u64 64),(R (R (R Z2993 u106 106) u124 124) u126 126),(R (R (R Z2993 u106 106) u124 124) u126 126)⟩⟩,⟨⟨Z953,Z4376,Z953,Z953⟩,⟨(R u29 Z1502 29),(R Z5398 u106 106),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2314 109),(R (R Z7072 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3394,(R Z7832 u64 64),Z3394,Z3394⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3417,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z960,Z4402,Z960,Z960⟩,⟨(R u62 (R u29 Z1507 29) 62),Z5421,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u109 Z2321 109),(R (R Z7077 u16 16) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨(R u8 Z160 8),Z3632,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1113,(R Z4925 u79 79),Z1113,Z1113⟩,⟨Z1800,Z5612,Z1800,Z1800⟩,⟨(R u113 Z2518 113),(R (R Z7305 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3860,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1293 93),(R Z5081 u106 106),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1940,(R (R Z6342 u16 16) u80 80),Z1940,Z1940⟩,⟨(R Z2757 u56 56),(R (R (R Z7460 u16 16) u64 64) u80 80),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z607,(R Z4192 u79 79),Z607,Z607⟩,⟨Z1411,(R Z5224 u79 79),Z1411,Z1411⟩,⟨Z2210,(R Z6855 u64 64),Z2210,Z2210⟩,⟨(R (R (R Z2998 u106 106) u124 124) u126 126),(R Z7660 u24 24),(R (R (R Z2998 u106 106) u124 124) u126 126),(R (R (R Z2998 u106 106) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨Z35,Z3460,Z35,Z35⟩,⟨Z992,Z4496,Z992,Z992⟩,⟨(R u29 Z1565 29),(R Z5457 u106 106),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2359 109),(R Z7110 u24 24),(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3675,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1137,Z4955,Z1137,Z1137⟩,⟨Z1828,Z5675,Z1828,Z1828⟩,⟨(R u113 Z2552 113),(R (R Z7408 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z497,(R Z4054 u79 79),Z497,Z497⟩,⟨Z1336,Z5106,Z1336,Z1336⟩,⟨Z1973,Z6742,Z1973,Z1973⟩,⟨(R u127 Z2831 127),(R (R Z7477 u16 16) u80 80),(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨(R Z693 u16 16),(R Z4216 u79 79),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1427,(R (R Z5251 u79 79) u106 106),Z1427,Z1427⟩,⟨Z2236,(R (R Z6932 u16 16) u80 80),Z2236,Z2236⟩,⟨(R u60 Z3066 60),Z7692,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3509,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1020,Z4556,Z1020,Z1020⟩,⟨Z1643,Z5515,Z1643,Z1643⟩,⟨(R Z2457 u16 16),(R Z7171 u64 64),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z291,Z3721,Z291,Z291⟩,⟨Z1175,Z4991,Z1175,Z1175⟩,⟨Z1849,Z5774,Z1849,Z1849⟩,⟨(R u113 Z2605 113),(R (R (R Z7426 u16 16) u24 24) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z542,Z4103,Z542,Z542⟩,⟨Z1356,Z5139,Z1356,Z1356⟩,⟨(R u39 Z2032 39),(R (R Z6788 u16 16) u80 80),(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u120 Z2882 120),(R Z7521 u64 64),(R u120 Z2882 120),(R u120 Z2882 120)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4266,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1456,(R Z5298 u79 79),Z1456,Z1456⟩,⟨Z2255,(R Z6973 u24 24),Z2255,Z2255⟩,⟨(R u127 Z3255 127),Z7727,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3572,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1037,(R Z4655 u106 106),Z1037,Z1037⟩,⟨Z1712,Z5546,Z1712,Z1712⟩,⟨(R Z2486 u80 80),Z7239,(R Z2486 u80 80),(R Z2486 u80 80)⟩⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u103 103),Z3764,(R (R (R Z351 u72 72) u79 79) u103 103),(R (R (R Z351 u72 72) u79 79) u103 103)⟩,⟨Z1232,(R Z5037 u106 106),Z1232,Z1232⟩,⟨Z1865,(R (R Z6298 u16 16) u80 80),Z1865,Z1865⟩,⟨(R Z2678 u124 124),(R (R Z7442 u16 16) u80 80),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z574,Z4147,Z574,Z574⟩,⟨Z1388,(R Z5196 u79 79),Z1388,Z1388⟩,⟨(R Z2133 u106 106),(R Z6824 u24 24),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u113 Z2928 113),(R Z7635 u24 24),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z924,Z4328,Z924,Z924⟩,⟨(R u93 Z1485 93),Z5358,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R Z2292 u106 106) u124 124),Z7019,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨Z3335,(R Z7775 u64 64),Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3427,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z970,Z4426,Z970,Z970⟩,⟨(R u93 Z1527 93),Z5426,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2329,(R (R (R Z7081 u16 16) u64 64) u80 80),Z2329,Z2329⟩⟩,⟨⟨Z181,Z3639,Z181,Z181⟩,⟨(R Z1118 u24 24),(R (R Z4930 u79 79) u106 106),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1815,(R Z5632 u106 106),Z1815,Z1815⟩,⟨(R u49 Z2523 49),(R Z7352 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z471,Z3868,Z471,Z471⟩,⟨Z1310,Z5089,Z1310,Z1310⟩,⟨Z1948,(R Z6450 u24 24),Z1948,Z1948⟩,⟨(R u120 Z2773 120),(R (R Z7464 u16 16) u80 80),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R Z614 u80 80),(R Z4199 u79 79),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1415,(R Z5229 u79 79),Z1415,Z1415⟩,⟨Z2214,Z6863,Z2214,Z2214⟩,⟨(R u127 Z3037 127),(R (R Z7666 u24 24) u64 64),(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3465,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z999,Z4518,Z999,Z999⟩,⟨(R u127 (R u93 Z1583 93) 127),Z5468,(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u45 Z2383 45),(R Z7115 u24 24),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R u65 Z233 65),Z3682,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1144,Z4966,Z1144,Z1144⟩,⟨Z1832,(R Z5710 u106 106),Z1832,Z1832⟩,⟨(R u113 Z2556 113),(R (R Z7412 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z507 u106 106),Z4062,(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1344,Z5115,Z1344,Z1344⟩,⟨(R u39 Z1980 39),(R Z6763 u64 64),(R u39 Z1980 39),(R u39 Z1980 39)⟩,⟨(R u120 Z2870 120),(R (R Z7481 u16 16) u80 80),(R u120 Z2870 120),(R u120 Z2870 120)⟩⟩,⟨⟨Z714,(R (R Z4226 u79 79) u106 106),Z714,Z714⟩,⟨(R u60 Z1431 60),(R Z5259 u79 79),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨Z2240,(R (R Z6936 u16 16) u80 80),Z2240,Z2240⟩,⟨(R (R u60 Z3074 60) u64 64),Z7699,(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3527,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1024,Z4567,Z1024,Z1024⟩,⟨(R Z1655 u80 80),Z5523,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R (R Z2461 u16 16) u64 64),(R (R (R Z7190 u16 16) u24 24) u80 80),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩⟩,⟨⟨(R Z296 u72 72),Z3733,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1181,Z5002,Z1181,Z1181⟩,⟨Z1853,(R Z5838 u106 106),Z1853,Z1853⟩,⟨(R u113 Z2615 113),(R (R (R Z7430 u16 16) u24 24) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z554,(R Z4124 u79 79),Z554,Z554⟩,⟨Z1360,Z5148,Z1360,Z1360⟩,⟨(R u39 (R u8 Z2039 8) 39),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u39 (R u8 Z2039 8) 39),(R u39 (R u8 Z2039 8) 39)⟩,⟨(R u120 Z2886 120),Z7553,(R u120 Z2886 120),(R u120 Z2886 120)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4275,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1464 u124 124),Z5321,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u60 Z2259 60),(R Z6978 u24 24),(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R u127 (R Z3261 u125 125) 127),Z7733,(R u127 (R Z3261 u125 125) 127),(R u127 (R Z3261 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3591,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1041,Z4905,Z1041,Z1041⟩,⟨Z1736,(R Z5567 u106 106),Z1736,Z1736⟩,⟨(R u113 Z2506 113),Z7243,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u8 Z360 8),Z3793,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨(R u120 Z1240 120),(R Z5059 u79 79),(R u120 Z1240 120),(R u120 Z1240 120)⟩,⟨Z1869,(R (R Z6309 u16 16) u80 80),Z1869,Z1869⟩,⟨(R u113 Z2713 113),(R (R Z7446 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z585,Z4152,Z585,Z585⟩,⟨Z1393,(R Z5202 u79 79),Z1393,Z1393⟩,⟨Z2152,Z6831,Z2152,Z2152⟩,⟨Z2946,(R Z7640 u24 24),Z2946,Z2946⟩⟩,⟨⟨Z930,(R Z4342 u106 106),Z930,Z930⟩,⟨(R u93 Z1490 93),Z5368,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2299 45),(R (R Z7053 u16 16) u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3351,Z7797,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3437,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z981,Z4446,Z981,Z981⟩,⟨(R u93 Z1532 93),Z5437,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2333 45),Z7089,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R Z189 u72 72),Z3649,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1124,Z4940,Z1124,Z1124⟩,⟨Z1820,Z5654,Z1820,Z1820⟩,⟨(R u49 Z2527 49),(R (R Z7400 u16 16) u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z480,Z3876,Z480,Z480⟩,⟨Z1322,Z5093,Z1322,Z1322⟩,⟨Z1957,(R Z6719 u24 24),Z1957,Z1957⟩,⟨Z2787,(R (R Z7468 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4206 u79 79),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1419,(R Z5237 u79 79),Z1419,Z1419⟩,⟨Z2219,(R (R Z6886 u16 16) u80 80),Z2219,Z2219⟩,⟨(R u127 Z3044 127),(R Z7671 u24 24),(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3491,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1009,(R Z4527 u106 106),Z1009,Z1009⟩,⟨Z1606,(R Z5488 u106 106),Z1606,Z1606⟩,⟨(R u45 Z2395 45),Z7137,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R u8 Z259 8),Z3708,(R u8 Z259 8),(R u8 Z259 8)⟩,⟨Z1148,(R Z4972 u106 106),Z1148,Z1148⟩,⟨Z1836,Z5719,Z1836,Z1836⟩,⟨(R u49 Z2576 49),(R (R Z7417 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z511 u106 106),Z4080,(R Z511 u106 106),(R Z511 u106 106)⟩,⟨Z1348,(R Z5120 u106 106),Z1348,Z1348⟩,⟨(R u39 Z1996 39),(R (R Z6780 u16 16) u80 80),(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u120 Z2874 120),(R (R Z7486 u16 16) u80 80),(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨(R Z720 u80 80),(R Z4232 u79 79),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1441,(R Z5268 u79 79),Z1441,Z1441⟩,⟨Z2244,(R (R Z6940 u16 16) u80 80),Z2244,Z2244⟩,⟨(R (R u62 (R Z3179 u61 61) 62) u64 64),(R Z7711 u64 64),(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3533,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1029,(R Z4594 u106 106),Z1029,Z1029⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5532,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2472,(R (R Z7195 u16 16) u80 80),Z2472,Z2472⟩⟩,⟨⟨(R u8 Z308 8),Z3741,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1196,Z5007,Z1196,Z1196⟩,⟨Z1857,Z6062,Z1857,Z1857⟩,⟨(R u60 Z2648 60),(R (R Z7434 u16 16) u80 80),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R Z561 u79 79),Z4134,(R Z561 u79 79),(R Z561 u79 79)⟩,⟨Z1370,(R Z5158 u106 106),Z1370,Z1370⟩,⟨Z2067,(R Z6806 u24 24),Z2067,Z2067⟩,⟨(R u120 Z2890 120),(R Z7571 u24 24),(R u120 Z2890 120),(R u120 Z2890 120)⟩⟩,⟨⟨Z894,Z4294,Z894,Z894⟩,⟨(R u29 Z1470 29),Z5331,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2264,Z6984,Z2264,Z2264⟩,⟨(R u127 Z3300 127),Z7741,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨Z139,Z3613,Z139,Z139⟩,⟨(R u93 Z1070 93),Z4911,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1759 u106 106),Z5593,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2510 113),(R (R (R Z7295 u16 16) u24 24) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R (R (R u8 Z377 8) u16 16) u24 24),Z3813,(R (R (R u8 Z377 8) u16 16) u24 24),(R (R (R u8 Z377 8) u16 16) u24 24)⟩,⟨Z1254,(R Z5063 u79 79),Z1254,Z1254⟩,⟨(R u109 Z1905 109),(R (R Z6318 u16 16) u80 80),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2726 113),(R (R Z7451 u16 16) u80 80),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z593,(R Z4163 u106 106),Z593,Z593⟩,⟨Z1401,(R Z5210 u79 79),Z1401,Z1401⟩,⟨Z2159,Z6839,Z2159,Z2159⟩,⟨(R u62 (R u60 Z2959 60) 62),(R Z7644 u24 24),(R u62 (R u60 Z2959 60) 62),(R u62 (R u60 Z2959 60) 62)⟩⟩,⟨⟨Z934,Z4352,Z934,Z934⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5383 u106 106),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u45 Z2306 45),(R (R Z7069 u16 16) u80 80),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3361,(R Z7822 u64 64),Z3361,Z3361⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3454,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z986,Z4470,Z986,Z986⟩,⟨(R u29 Z1554 29),(R Z5447 u106 106),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u62 (R u45 Z2337 45) 62),Z7101,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩⟩,⟨⟨(R Z193 u72 72),Z3660,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1132,(R Z4945 u106 106),Z1132,Z1132⟩,⟨Z1824,(R Z5665 u106 106),Z1824,Z1824⟩,⟨(R u49 Z2531 49),(R (R Z7404 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z486,Z3881,Z486,Z486⟩,⟨Z1329,Z5102,Z1329,Z1329⟩,⟨Z1963,Z6734,Z1963,Z1963⟩,⟨(R u127 (R u120 Z2818 120) 127),(R (R Z7472 u16 16) u80 80),(R u127 (R u120 Z2818 120) 127),(R u127 (R u120 Z2818 120) 127)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4211 u79 79),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u60 Z1423 60),(R Z5242 u79 79),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2224,(R Z6905 u24 24),Z2224,Z2224⟩,⟨(R u60 Z3056 60),(R (R Z7686 u24 24) u64 64),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3500,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1016,Z4534,Z1016,Z1016⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5510,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u127 (R u109 Z2420 109) 127),Z7149,(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩⟩,⟨⟨Z267,Z3715,Z267,Z267⟩,⟨(R Z1170 u24 24),Z4980,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1845,Z5738,Z1845,Z1845⟩,⟨(R u49 Z2590 49),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z522,Z4087,Z522,Z522⟩,⟨Z1352,Z5129,Z1352,Z1352⟩,⟨(R u39 Z2002 39),(R (R Z6784 u16 16) u80 80),(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨(R u120 Z2878 120),(R Z7500 u64 64),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨(R Z746 u16 16),Z4256,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1447,(R Z5279 u79 79),Z1447,Z1447⟩,⟨Z2249,(R (R Z6944 u16 16) u80 80),Z2249,Z2249⟩,⟨(R u62 (R Z3183 u61 61) 62),(R Z7717 u64 64),(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3542,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1033,Z4603,Z1033,Z1033⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5537,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2482,(R (R Z7200 u16 16) u80 80),Z2482,Z2482⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),Z3760,(R (R Z347 u72 72) u79 79),(R (R Z347 u72 72) u79 79)⟩,⟨Z1200,(R Z5022 u106 106),Z1200,Z1200⟩,⟨Z1861,(R (R Z6110 u16 16) u80 80),Z1861,Z1861⟩,⟨(R u120 Z2666 120),(R (R Z7438 u16 16) u80 80),(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨Z567,Z4142,Z567,Z567⟩,⟨Z1382,(R Z5173 u106 106),Z1382,Z1382⟩,⟨(R (R Z2078 u72 72) u103 103),(R Z6820 u24 24),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨(R u49 Z2895 49),Z7620,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z908,Z4318,Z908,Z908⟩,⟨(R u29 Z1475 29),Z5340,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2286,(R Z7000 u64 64),Z2286,Z2286⟩,⟨Z3325,(R Z7753 u64 64),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u8 Z148 8),Z3617,(R u8 Z148 8),(R u8 Z148 8)⟩,⟨(R u93 Z1083 93),(R Z4921 u79 79),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1763 u106 106),Z5603,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2514 113),(R (R Z7300 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3823,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u93 Z1281 93),(R Z5068 u79 79),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1924,(R (R Z6330 u16 16) u80 80),Z1924,Z1924⟩,⟨(R u62 Z2743 62),(R (R Z7455 u16 16) u80 80),(R u62 Z2743 62),(R u62 Z2743 62)⟩⟩,⟨⟨Z600,Z4168,Z600,Z600⟩,⟨Z1407,(R Z5216 u79 79),Z1407,Z1407⟩,⟨Z2198,(R Z6847 u64 64),Z2198,Z2198⟩,⟨(R (R Z2994 u124 124) u126 126),(R Z7652 u24 24),(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨Z954,Z4378,Z954,Z954⟩,⟨(R u29 Z1503 29),Z5403,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2315 109),(R (R Z7073 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3395,Z7840,Z3395,Z3395⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31316 ok31316)
