import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s40088 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195139) (lf 140747420729364) (lf 57349)) (node (lf 101715094462601) (lf 819749701120606252) (lf 1153056760912593012) (lf 101715094462601)) (node (lf 8389107765) (lf 8264916051025648255006) (lf 8389107765) (lf 8389107765)) (node (lf 15101321375) (lf 1130537658029604902) (lf 15101321375) (lf 15101321375))) (node (node (lf 13355835527) (lf 3211569) (lf 11140382752) (lf 13355835527)) (node (lf 10847144907794593103878) (lf 8855121781696298680336) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 13490512007) (lf 7527082325669036064814) (lf 13490512007) (lf 13490512007)) (node (lf 7986864231) (lf 1130537662458789992) (lf 7986864231) (lf 7986864231))) (node (node (lf 17043571204103) (lf 3309923) (lf 1107976775717486630) (lf 17043571204103)) (node (lf 91277957943850287122169870) (lf 9298167898639304491024) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 12322920488879339945998) (lf 698139315229851656) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 139104127393965) (lf 8560181037701221892104) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 117108257235077) (lf 878296495538143256) (lf 9076870042139403075640) (lf 117108257235077)) (node (lf 65424767508503) (lf 112160789856286) (lf 65424767508503) (lf 65424767508503)) (node (lf 5973385289) (lf 828747553519894548) (lf 5973385289) (lf 5973385289)) (node (lf 139104664576181) (lf 8781325797102559870990) (lf 139104664576181) (lf 139104664576181)))) (node (node (node (lf 1335431) (lf 3293449) (lf 9002893894868871446548) (lf 1335431)) (node (lf 1269907) (lf 900827139535339566) (lf 1269907) (lf 1269907)) (node (lf 1564847) (lf 8855247890182446678046) (lf 1564847) (lf 1564847)) (node (lf 140752589652184) (lf 140749837656120) (lf 140752589652184) (lf 140752589652184))) (node (node (lf 110510650499207) (lf 3391803) (lf 1062950674377408544) (lf 110510650499207)) (node (lf 15637733513) (lf 6641539514444890226704) (lf 15637733513) (lf 15637733513)) (node (lf 119310502125765) (lf 8855355985369596788782) (lf 119310502125765) (lf 119310502125765)) (node (lf 1908841) (lf 9002650693891923230728) (lf 1908841) (lf 1908841))) (node (node (lf 96217938911367) (lf 3342703) (lf 1153055656166457382) (lf 96217938911367)) (node (lf 1369121227842879504) (lf 6715326495137909162008) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 64327135043605) (lf 140747891343368) (lf 64327135043605) (lf 64327135043605)) (node (lf 7449731119) (lf 78074720927756) (lf 7449731119) (lf 7449731119))) (node (node (lf 84022336846697872777953286) (lf 11544059948) (lf 1153055658179723332) (lf 84022336846697872777953286)) (node (lf 135801968320663) (lf 98967723868206) (lf 135801968320663) (lf 135801968320663)) (node (lf 123709622395033) (lf 10403102742) (lf 123709622395033) (lf 123709622395033)) (node (lf 135805928259766) (lf 8781397854696597929998) (lf 135805928259766) (lf 135805928259766)))) (node (node (node (lf 2483200005) (lf 3490073) (lf 1153056754470141972) (lf 2483200005)) (node (lf 53328528793625) (lf 918841538581725238) (lf 53328528793625) (lf 53328528793625)) (node (lf 680003) (lf 1080950779504345118) (lf 680003) (lf 680003)) (node (lf 1990891) (lf 13288824902) (lf 1990891) (lf 1990891))) (node (node (lf 1006739467) (lf 3408201) (lf 15972810784) (lf 1006739467)) (node (lf 11745452171) (lf 9297933711458680799248) (lf 11745452171) (lf 11745452171)) (node (lf 1663051) (lf 1008905279020580916) (lf 1663051) (lf 1663051)) (node (lf 15906726091) (lf 7969669054559328321544) (lf 15906726091) (lf 15906726091))) (node (node (lf 26940249612301) (lf 3441021) (lf 16509747248) (lf 26940249612301)) (node (lf 31339638464533) (lf 8264925054926368129048) (lf 31339638464533) (lf 31339638464533)) (node (lf 9003002018649834406084) (lf 16845471756) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 13577312605488510992432) (lf 91268860657676) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 100615985488007) (lf 13423370312) (lf 129757942218856) (lf 100615985488007)) (node (lf 12416639129) (lf 138550545711156) (lf 12416639129) (lf 12416639129)) (node (lf 1827027) (lf 127553751547936) (lf 1827027) (lf 1827027)) (node (lf 2072827) (lf 9002893891570336563214) (lf 2072827) (lf 2072827)))) (node (node (node (lf 1006706695) (lf 3162407) (lf 1107967979624464406) (lf 1006706695)) (node (lf 10773132750418740527108) (lf 138551552344142) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 125908377215173) (lf 810742496161595436) (lf 125908377215173) (lf 125908377215173)) (node (lf 6778560549) (lf 16846225512) (lf 6778560549) (lf 6778560549))) (node (node (lf 9887797121270329483268) (lf 3424597) (lf 8707691955289546227748) (lf 9887797121270329483268)) (node (lf 130303739076749) (lf 8264961079325340647440) (lf 130303739076749) (lf 130303739076749)) (node (lf 130305886871693) (lf 8855446061760190873654) (lf 130305886871693) (lf 130305886871693)) (node (lf 110016382146554406048989228) (lf 8560036922513145774088) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 12013707411) (lf 774708755769425936) (lf 108863999754296) (lf 12013707411)) (node (lf 103916265447573) (lf 9298059816646293913624) (lf 103916265447573) (lf 103916265447573)) (node (lf 14161600663) (lf 85221681004558) (lf 14161600663) (lf 14161600663)) (node (lf 7986896979) (lf 130851279847436) (lf 7986896979) (lf 7986896979))) (node (node (lf 18143619751945) (lf 16912769148) (lf 8781695132953935151192) (lf 18143619751945)) (node (lf 1548459) (lf 123158993305676) (lf 1548459) (lf 1548459)) (node (lf 8389369933) (lf 1130533259848810532) (lf 8389369933) (lf 8389369933)) (node (lf 9445872513900345131196) (lf 9003056021156922195982) (lf 9445872513900345131196) (lf 9445872513900345131196))))) (node (node (node (node (lf 548869) (lf 3350935) (lf 1153011674492731412) (lf 548869)) (node (lf 119307280490633) (lf 918841537910636588) (lf 119307280490633) (lf 119307280490633)) (node (lf 2072765) (lf 6715398556030482104350) (lf 2072765) (lf 2072765)) (node (lf 1585320401457348696) (lf 2056240) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 1122313) (lf 3326257) (lf 1098969576328445984) (lf 1122313)) (node (lf 11745419399) (lf 95667175669776) (lf 11745419399) (lf 11745419399)) (node (lf 48933166964805) (lf 7527091332868290822190) (lf 48933166964805) (lf 48933166964805)) (node (lf 7986798631) (lf 1099009161364930670) (lf 7986798631) (lf 7986798631))) (node (node (lf 25840603750411) (lf 3228009) (lf 107763280150566) (lf 25840603750411)) (node (lf 105015105872015) (lf 95667712540696) (lf 105015105872015) (lf 105015105872015)) (node (lf 5704933395) (lf 85221278351368) (lf 5704933395) (lf 5704933395)) (node (lf 9298240007368015970476) (lf 129751499767816) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 954846693886673028) (lf 878301993096364056) (lf 8560181070686570725444) (lf 954846693886673028)) (node (lf 93696104730989123407855654) (lf 131951999451166) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 53332287234073) (lf 16845537300) (lf 53332287234073) (lf 53332287234073)) (node (lf 139104664330421) (lf 891790796242812942) (lf 139104664330421) (lf 139104664330421)))) (node (node (node (lf 1597579) (lf 3244301) (lf 129752305074196) (lf 1597579)) (node (lf 86441664234464075638292494) (lf 1080971124630487086) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 12819226783) (lf 7822239229252087496734) (lf 12819226783) (lf 12819226783)) (node (lf 843843) (lf 16845930564) (lf 843843) (lf 843843))) (node (node (lf 84122371432581) (lf 3547567) (lf 13153894432) (lf 84122371432581)) (node (lf 15637880969) (lf 7822131135164449013776) (lf 15637880969) (lf 15637880969)) (node (lf 119310502125705) (lf 1135002771931119662) (lf 119310502125705) (lf 119310502125705)) (node (lf 13282160193960349040712) (lf 81372987424776) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 783713206245908618) (lf 3457393) (lf 1044936275599491120) (lf 783713206245908618)) (node (lf 1369155862660481040) (lf 7822131139562495524888) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 102762974726248130400518164) (lf 1130484879725854732) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 131957436268774) (lf 8559955859918876213260) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 87421443301523) (lf 11678277678) (lf 130855172161606) (lf 87421443301523)) (node (lf 9076626847213796245654) (lf 11677581358) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 761931) (lf 140747891458070) (lf 761931) (lf 761931)) (node (lf 7986815065) (lf 972855590743572494) (lf 7986815065) (lf 7986815065)))) (node (node (node (lf 9463472261) (lf 3473695) (lf 1044917583901622294) (lf 9463472261)) (node (lf 1297089471455625232) (lf 1080971125167358006) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 1728707) (lf 8855446048566051340318) (lf 1728707) (lf 1728707)) (node (lf 1990819) (lf 1130531063107223622) (lf 1990819) (lf 1990819))) (node (node (lf 13624254603) (lf 3391821) (lf 1044953867785797664) (lf 13624254603)) (node (lf 1417261) (lf 7527055287578597376016) (lf 1417261) (lf 1417261)) (node (lf 13758980235) (lf 9298167918430513791028) (lf 13758980235) (lf 13758980235)) (node (lf 15772246187) (lf 882780298318970888) (lf 15772246187) (lf 15772246187))) (node (node (lf 10035244966473436872712) (lf 3383707) (lf 1071975465952673840) (lf 10035244966473436872712)) (node (lf 64324987297813) (lf 810731501045317656) (lf 64324987297813) (lf 64324987297813)) (node (lf 9003002017000365523092) (lf 1130533258238197772) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 132507192107241) (lf 1098955282677366796) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 6715326495144419672198) (lf 13691805772) (lf 17181769832) (lf 6715326495144419672198)) (node (lf 12416622745) (lf 116560447045686) (lf 12416622745) (lf 12416622745)) (node (lf 1728715) (lf 17181138976) (lf 1728715) (lf 1728715)) (node (lf 1711436585663037532) (lf 118756785979406) (lf 1711436585663037532) (lf 1711436585663037532)))) (node (node (node (lf 1543626759) (lf 3309863) (lf 118757322850326) (lf 1543626759)) (node (lf 12148121765) (lf 1135023667417153620) (lf 12148121765) (lf 12148121765)) (node (lf 117111747289221) (lf 9297969755648862617644) (lf 117111747289221) (lf 117111747289221)) (node (lf 15638241445) (lf 16846274670) (lf 15638241445) (lf 15638241445))) (node (node (lf 95117487743109) (lf 3490139) (lf 108862657576996) (lf 95117487743109)) (node (lf 1062952877763674252) (lf 7822320286348798918672) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 130306960629901) (lf 1135017065582280776) (lf 130306960629901) (lf 130306960629901)) (node (lf 139104127639757) (lf 1098953083654111240) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 14161436819) (lf 810737552788455440) (lf 130854232637496) (lf 14161436819)) (node (lf 134702859460757) (lf 1080947480969461784) (lf 134702859460757) (lf 134702859460757)) (node (lf 16577716375) (lf 10403037198) (lf 16577716375) (lf 16577716375)) (node (lf 16577880275) (lf 8560262104693537964044) (lf 16577880275) (lf 16577880275))) (node (node (lf 48929945329673) (lf 878297595452440606) (lf 8781713147352444665944) (lf 48929945329673)) (node (lf 1564843) (lf 15033172046) (lf 1564843) (lf 1564843)) (node (lf 14832804045) (lf 1130537657895387172) (lf 14832804045) (lf 14832804045)) (node (lf 210014640652382) (lf 9076897040647423164430) (lf 210014640652382) (lf 210014640652382))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3482023) (lf 972858889278455828) (lf 77978150488493595035746308)) (node (lf 972861642219094152) (lf 1080958479508570156) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1564735) (lf 8264925058224903012382) (lf 1564735) (lf 1564735)) (node (lf 1585320401323098144) (lf 134150821412912) (lf 1585320401323098144) (lf 1585320401323098144))) (node (node (lf 9739988966106397196292) (lf 3359031) (lf 118753161773088) (lf 9739988966106397196292)) (node (lf 100617059360903) (lf 112159850332176) (lf 100617059360903) (lf 100617059360903)) (node (lf 48933166964745) (lf 8855256906177794457646) (lf 48933166964745) (lf 48933166964745)) (node (lf 15638257863) (lf 140753864188020) (lf 15638257863) (lf 15638257863))) (node (node (lf 81604190059559036492267526) (lf 3391851) (lf 127554489745446) (lf 81604190059559036492267526)) (node (lf 1071952929991475342) (lf 112160387203096) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 14295916691) (lf 1130512367248523272) (lf 14295916691) (lf 14295916691)) (node (lf 7584211051) (lf 17180983304) (lf 7584211051) (lf 7584211051))) (node (node (lf 954862087250813060) (lf 954870333587488792) (lf 129755526299716) (lf 954862087250813060)) (node (lf 101717107957927) (lf 100067101294636) (lf 101717107957927) (lf 101717107957927)) (node (lf 14564368585) (lf 140747891441684) (lf 14564368585) (lf 14564368585)) (node (lf 1135041812513849524) (lf 1071934784021987342) (lf 1135041812513849524) (lf 1135041812513849524)))) (node (node (node (lf 1089541) (lf 3490065) (lf 17181081620) (lf 1089541)) (node (lf 105014031999119) (lf 98966985883700) (lf 105014031999119) (lf 105014031999119)) (node (lf 140750240579768) (lf 900806792127774750) (lf 140750240579768) (lf 140750240579768)) (node (lf 1925349) (lf 1071964473856475204) (lf 1925349) (lf 1925349))) (node (node (lf 110511187370117) (lf 3293509) (lf 140750642249760) (lf 110511187370117)) (node (lf 1044936279761125512) (lf 6420241635954756255760) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 128106595131529) (lf 9297978767246163886132) (lf 128106595131529) (lf 128106595131529)) (node (lf 16175145189) (lf 9002677715489687502856) (lf 16175145189) (lf 16175145189))) (node (node (lf 9346855575561) (lf 3408249) (lf 1107986671322202160) (lf 9346855575561)) (node (lf 12148170899) (lf 774702704026288152) (lf 12148170899) (lf 12148170899)) (node (lf 117112149942421) (lf 1130493675819008012) (lf 117112149942421) (lf 117112149942421)) (node (lf 131957436235950) (lf 9395503116) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 100615985504407) (lf 12080930868) (lf 8560262136579375169606) (lf 100615985504407)) (node (lf 31339772813337) (lf 138550143057966) (lf 31339772813337) (lf 31339772813337)) (node (lf 778267) (lf 101165472088096) (lf 778267) (lf 778267)) (node (lf 7852597305) (lf 7231952417295469838350) (lf 7852597305) (lf 7852597305)))) (node (node (node (lf 10000375941) (lf 3244321) (lf 747680004737122326) (lf 10000375941)) (node (lf 417827) (lf 1080973874818842696) (lf 417827) (lf 417827)) (node (lf 55531042086981) (lf 6715398563727063498796) (lf 55531042086981) (lf 55531042086981)) (node (lf 7852597349) (lf 1107994370387132486) (lf 7852597349) (lf 7852597349))) (node (node (lf 7453250302387237781643) (lf 3359055) (lf 1099005860212703264) (lf 7453250302387237781643)) (node (lf 59926672416805) (lf 8855220860888101011472) (lf 59926672416805) (lf 59926672416805)) (node (lf 59928551661581) (lf 8855337975369133785142) (lf 59928551661581) (lf 59928551661581)) (node (lf 62129722712109) (lf 1044909887320227848) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 79724123619464) (lf 3506559) (lf 140753058463792) (lf 79724123619464)) (node (lf 93091568007182266614972436) (lf 819738700300075032) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 14564352151) (lf 1130537656284774412) (lf 14564352151) (lf 14564352151)) (node (lf 1153054011731837160) (lf 8707691942095406694412) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 31337759301653) (lf 14227767363) (lf 17181802604) (lf 31337759301653)) (node (lf 499755) (lf 112163608428616) (lf 499755) (lf 499755)) (node (lf 1663131) (lf 828752501791981604) (lf 1663131) (lf 1663131)) (node (lf 14020088509751603462204) (lf 134149948997646) (lf 14020088509751603462204) (lf 14020088509751603462204)))) (node (node (node (lf 4764917767) (lf 3457325) (lf 134150485868566) (lf 4764917767)) (node (lf 99517413499013) (lf 5829855753602429288464) (lf 99517413499013) (lf 99517413499013)) (node (lf 8412670170696942895236) (lf 900814488709169196) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16443547845) (lf 16846340214) (lf 16443547845) (lf 16443547845))) (node (node (lf 774698310208405636) (lf 3440993) (lf 130852890460196) (lf 774698310208405636)) (node (lf 26941189349415) (lf 8855355968876922372112) (lf 26941189349415) (lf 26941189349415)) (node (lf 1062970472097464460) (lf 1135019264605536332) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 132507057823949) (lf 8781478916191355863048) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 46732801155093) (lf 1080953530431176720) (lf 8560262128882793775160) (lf 46732801155093)) (node (lf 9002857885867424759956) (lf 9298113859841822457880) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1108007568621060246) (lf 1130534357884059662) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 7852679253) (lf 1153040261258608652) (lf 7852679253) (lf 7852679253))) (node (node (lf 48932092911641) (lf 107212987547678) (lf 9076897081329353392216) (lf 48932092911641)) (node (lf 1466523) (lf 131955623329876) (lf 1466523) (lf 1466523)) (node (lf 1826911) (lf 91269867372582) (lf 1826911) (lf 1826911)) (node (lf 1720439936224313406) (lf 82473304375316) (lf 1720439936224313406) (lf 1720439936224313406))))) (node (node (node (node (lf 1335429) (lf 3178761) (lf 8707691946493453205524) (lf 1335429)) (node (lf 253979) (lf 810743601377476654) (lf 253979) (lf 253979)) (node (lf 4228243487) (lf 7527082316872943042590) (lf 4228243487) (lf 4228243487)) (node (lf 123709958095064) (lf 12349300792) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 9740205143287027277830) (lf 3522871) (lf 17180262432) (lf 9740205143287027277830)) (node (lf 11208532105) (lf 131951059927056) (lf 11208532105) (lf 11208532105)) (node (lf 57729259970569) (lf 9298059828740921819182) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040911015) (lf 7969624018563054534664) (lf 16040911015) (lf 16040911015))) (node (node (lf 87420906365063) (lf 3309933) (lf 135251071254566) (lf 87420906365063)) (node (lf 26941189365777) (lf 131951596797976) (lf 26941189365777) (lf 26941189365777)) (node (lf 1744981) (lf 1130531058946473992) (lf 1744981) (lf 1744981)) (node (lf 7449960527) (lf 1153051256106614792) (lf 7449960527) (lf 7449960527))) (node (node (lf 17044108140551) (lf 1135014318682636312) (lf 17181474884) (lf 17044108140551)) (node (lf 135802102669463) (lf 116559775957036) (lf 135802102669463) (lf 135802102669463)) (node (lf 14564270233) (lf 747682760361295894) (lf 14564270233) (lf 14564270233)) (node (lf 974963) (lf 747675606690611214) (lf 974963) (lf 974963)))) (node (node (node (lf 4630585349) (lf 3162391) (lf 9003074038853966594068) (lf 4630585349)) (node (lf 999903581552459926) (lf 1080962877555081268) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 17181409464) (lf 8855355976573503766558) (lf 17181409464) (lf 17181409464)) (node (lf 1925351) (lf 1107993270875504708) (lf 1925351) (lf 1925351))) (node (node (lf 13490069641) (lf 3227975) (lf 140750776483872) (lf 13490069641)) (node (lf 3154485291) (lf 774698305979777040) (lf 3154485291) (lf 3154485291)) (node (lf 1044945627757707400) (lf 8265060178308352278580) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1925227) (lf 6124994647185017716744) (lf 1925227) (lf 1925227))) (node (node (lf 26939175854089) (lf 3219847) (lf 15570108464) (lf 26939175854089)) (node (lf 16308920467) (lf 7379481339386699038744) (lf 16308920467) (lf 16308920467)) (node (lf 134704738771093) (lf 828747552983023628) (lf 134704738771093) (lf 134704738771093)) (node (lf 62129856946225) (lf 140746883858444) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 12282175639) (lf 12214362166) (lf 130856380121176) (lf 12282175639)) (node (lf 1405154423445291032) (lf 12080234548) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 1810643) (lf 138001997414432) (lf 1810643) (lf 1810643)) (node (lf 1693418338862825528) (lf 8781478919489890746382) (lf 1693418338862825528) (lf 1693418338862825528)))) (node (node (node (lf 13221666949) (lf 3227941) (lf 828744798566744086) (lf 13221666949)) (node (lf 1466531) (lf 1080976073842098252) (lf 1466531) (lf 1466531)) (node (lf 97926681115943859833552900) (lf 8264925065921484406828) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7315693637) (lf 140754334302278) (lf 7315693637) (lf 7315693637))) (node (node (lf 42334217674757) (lf 3539279) (lf 91270471270436) (lf 42334217674757)) (node (lf 90673421184014633310388236) (lf 7822230214356251344912) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 12249124504285601153036) (lf 9298077847537477845046) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 68727060930605) (lf 90169080578056) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 9731932296) (lf 10939924496) (lf 1108019656671526960) (lf 9731932296)) (node (lf 134702591025331) (lf 900803493592891416) (lf 134702591025331) (lf 134702591025331)) (node (lf 16577667271) (lf 698140415144149006) (lf 16577667271) (lf 16577667271)) (node (lf 140753663541480) (lf 108861046964236) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 48930482233367) (lf 15033983072) (lf 135256305746036) (lf 48930482233367)) (node (lf 417835) (lf 131954818023496) (lf 417835) (lf 417835)) (node (lf 6510321741) (lf 11007123492) (lf 6510321741) (lf 6510321741)) (node (lf 141304224653533) (lf 9002983963562884136974) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 11208302727) (lf 3457327) (lf 1062939679260966944) (lf 11208302727)) (node (lf 30239724199943) (lf 6715299469142098378768) (lf 30239724199943) (lf 30239724199943)) (node (lf 98531217785703672605851654) (lf 9298077842039919706156) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7449944167) (lf 1071975468972752984) (lf 7449944167) (lf 7449944167))) (node (node (lf 918828891447050372) (lf 3539297) (lf 9003074047650059616292) (lf 918828891447050372)) (node (lf 61026049810471) (lf 1080943082922950672) (lf 61026049810471) (lf 61026049810471)) (node (lf 61028197523471) (lf 9298167936022699835476) (lf 61028197523471) (lf 61028197523471)) (node (lf 132507057627309) (lf 8560172030501967134728) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 99516071190675) (lf 13087473688) (lf 9003056044246666379320) (lf 99516071190675)) (node (lf 1499191) (lf 95668115193886) (lf 1499191) (lf 1499191)) (node (lf 1777753) (lf 85222083526676) (lf 1777753) (lf 1777753)) (node (lf 7852564533) (lf 81373390077966) (lf 7852564533) (lf 7852564533))) (node (node (lf 84628054252200188107194376) (lf 783720904101576748) (lf 1153055660864077932) (lf 84628054252200188107194376)) (node (lf 2056347) (lf 138554572243056) (lf 2056347) (lf 2056347)) (node (lf 778319) (lf 16845684774) (lf 778319) (lf 778319)) (node (lf 17248952545) (lf 828743699054985236) (lf 17248952545) (lf 17248952545)))))) (node (node (node (node (node (lf 90117) (lf 3219847) (lf 90169885884436) (lf 90117)) (node (lf 119307280507017) (lf 878301994438541356) (lf 119307280507017) (lf 119307280507017)) (node (lf 8389107757) (lf 8855211861385427648542) (lf 8389107757) (lf 8389107757)) (node (lf 1826975) (lf 1107976778201088038) (lf 1826975) (lf 1826975))) (node (node (lf 11208417415) (lf 3244337) (lf 972868784883023904) (lf 11208417415)) (node (lf 10847144912192639614982) (lf 9297843639466133225488) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 15503777927) (lf 810743595673223214) (lf 15503777927) (lf 15503777927)) (node (lf 7449927751) (lf 140754334580840) (lf 7449927751) (lf 7449927751))) (node (node (lf 25840603766799) (lf 3342691) (lf 140748628820006) (lf 25840603766799)) (node (lf 91277957943850287122137102) (lf 9298239956233342550032) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 12322920488879339913230) (lf 698140414741495816) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 9298240007368016167116) (lf 8781541966586139164680) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 117110136316053) (lf 878297595049787416) (lf 9076897063737167347768) (lf 117110136316053)) (node (lf 30239992635415) (lf 10603839518) (lf 30239992635415) (lf 30239992635415)) (node (lf 48933972287513) (lf 882790749048438804) (lf 48933972287513) (lf 48933972287513)) (node (lf 134706483601589) (lf 747675606019473422) (lf 134706483601589) (lf 134706483601589)))) (node (node (node (lf 1597575) (lf 3326217) (lf 108861583835156) (lf 1597575)) (node (lf 1269899) (lf 107214061289518) (lf 1269899) (lf 1269899)) (node (lf 1564831) (lf 9297969747952281223198) (lf 1564831) (lf 1564831)) (node (lf 843877) (lf 891820488761327684) (lf 843877) (lf 843877))) (node (node (lf 10268778631) (lf 3440955) (lf 1071957873766367264) (lf 10268778631)) (node (lf 12416491657) (lf 6715326490739862650896) (lf 12416491657) (lf 12416491657)) (node (lf 128106595147973) (lf 954858784151945262) (lf 128106595147973) (lf 128106595147973)) (node (lf 7584161895) (lf 5534689829625983565832) (lf 7584161895) (lf 7584161895))) (node (node (lf 6420178585566483398790) (lf 3375473) (lf 882806686598234160) (lf 6420178585566483398790)) (node (lf 1369155862660497452) (lf 7379409281792660979736) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 102762974726248130400632900) (lf 140754333794312) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 110620845065368920025317422) (lf 7969633027961332547596) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 10256524826167014998022) (lf 11543273516) (lf 118760544075846) (lf 10256524826167014998022)) (node (lf 7010591510958326464662) (lf 100067235512366) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1008925627771322520) (lf 16845553686) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 7986913385) (lf 1153012773601722382) (lf 7986913385) (lf 7986913385)))) (node (node (node (lf 4630683653) (lf 3359007) (lf 82466593570838) (lf 4630683653)) (node (lf 53328528793617) (lf 100066497511478) (lf 53328528793617) (lf 53328528793617)) (node (lf 1614019) (lf 1134993975838097438) (lf 1614019) (lf 1614019)) (node (lf 1925315) (lf 16845946950) (lf 1925315) (lf 1925315))) (node (node (lf 80396297311661228071944203) (lf 3424585) (lf 16375513120) (lf 80396297311661228071944203)) (node (lf 15772016811) (lf 6641611572038928285712) (lf 15772016811) (lf 15772016811)) (node (lf 5302231115) (lf 1080962874132250676) (lf 5302231115) (lf 5302231115)) (node (lf 15906726059) (lf 8707538817509052563464) (lf 15906726059) (lf 15906726059))) (node (node (lf 26940249612297) (lf 3473789) (lf 2097200) (lf 26940249612297)) (node (lf 64325255864357) (lf 8855220865286147522584) (lf 64325255864357) (lf 64325255864357)) (node (lf 8117540287063797563540) (lf 972862741059141644) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1657386792662171696) (lf 9395634188) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 10671546503) (lf 13690830883) (lf 130857453863016) (lf 10671546503)) (node (lf 12416639129) (lf 109963377180726) (lf 12416639129) (lf 12416639129)) (node (lf 1827019) (lf 138004279394336) (lf 1827019) (lf 1827019)) (node (lf 2056435) (lf 108861181181966) (lf 2056435) (lf 2056435)))) (node (node (node (lf 1543577607) (lf 3211559) (lf 101165136543766) (lf 1543577607)) (node (lf 10773348927599370608674) (lf 1008922877850550356) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 117111478853765) (lf 7822230229749414133804) (lf 117111478853765) (lf 117111478853765)) (node (lf 15906709733) (lf 15838961772) (lf 15906709733) (lf 15906709733))) (node (node (lf 95117487743115) (lf 3473749) (lf 9002839860469435924516) (lf 95117487743115)) (node (lf 846771849111306380) (lf 9297978747454954586128) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 130306960629957) (lf 9298167919530025418806) (lf 130306960629957) (lf 130306960629957)) (node (lf 139104396091627) (lf 828737101985349640) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 14161191059) (lf 774698305241579536) (lf 118759604551736) (lf 14161191059)) (node (lf 101716973625493) (lf 918817892102406168) (lf 101716973625493) (lf 101716973625493)) (node (lf 16577618071) (lf 828747553117241358) (lf 16577618071) (lf 16577618071)) (node (lf 16577896691) (lf 134149814779916) (lf 16577896691) (lf 16577896691))) (node (node (lf 31338296188949) (lf 16912449603) (lf 9003056061838852423768) (lf 31338296188949)) (node (lf 1548443) (lf 131955086458956) (lf 1548443) (lf 1548443)) (node (lf 15101305045) (lf 1071946881670430756) (lf 15101305045) (lf 15101305045)) (node (lf 9445872513900345000124) (lf 9076842997451894620174) (lf 9445872513900345000124) (lf 9445872513900345000124))))) (node (node (node (node (lf 90119) (lf 3416479) (lf 91269397528596) (lf 90119)) (node (lf 119309428007061) (lf 107213927071788) (lf 119309428007061) (lf 119309428007061)) (node (lf 12685058221) (lf 7379481342685233922078) (lf 12685058221) (lf 12685058221)) (node (lf 12986944728738600517664) (lf 138004547862576) (lf 12986944728738600517664) (lf 12986944728738600517664))) (node (node (lf 40133852209159) (lf 3375413) (lf 101158828245024) (lf 40133852209159)) (node (lf 15503581351) (lf 98965710602256) (lf 15503581351) (lf 15503581351)) (node (lf 57729259987013) (lf 819750794927980590) (lf 57729259987013) (lf 57729259987013)) (node (lf 6912794663) (lf 1130537662861443182) (lf 6912794663) (lf 6912794663))) (node (node (lf 43432789794827) (lf 3260777) (lf 108862791794726) (lf 43432789794827)) (node (lf 131403384938639) (lf 98966247473176) (lf 131403384938639) (lf 131403384938639)) (node (lf 12470512450370236071954) (lf 828747552714588168) (lf 12470512450370236071954) (lf 12470512450370236071954)) (node (lf 9298226494919463764140) (lf 130851011411976) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 954862087250813074) (lf 918841536568459288) (lf 8781541999571487998020) (lf 954862087250813074)) (node (lf 93696104730989123407855638) (lf 138549069316126) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6510288921) (lf 972862741596012564) (lf 6510288921) (lf 6510288921)) (node (lf 134705544077493) (lf 9529720846) (lf 134705544077493) (lf 134705544077493)))) (node (node (node (lf 1335443) (lf 3162383) (lf 130851816718356) (lf 1335443)) (node (lf 86441664369572614550798358) (lf 1135002774548742190) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 17248542905) (lf 8264961087021922041886) (lf 17248542905) (lf 17248542905)) (node (lf 843811) (lf 972885282054144068) (lf 843811) (lf 843811))) (node (node (lf 9731907717) (lf 3178821) (lf 972885277557686304) (lf 9731907717)) (node (lf 101166211170440) (lf 8264852992934283558928) (lf 101166211170440) (lf 101166211170440)) (node (lf 128106595147913) (lf 8855392014166615818286) (lf 128106595147913) (lf 128106595147913)) (node (lf 132506789404873) (lf 7969660047360073564168) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 783713206245908614) (lf 3482023) (lf 1062950674377408560) (lf 783713206245908614)) (node (lf 1466419) (lf 8264852997332330070040) (lf 1466419) (lf 1466419)) (node (lf 119311307530437) (lf 698140415009931276) (lf 119311307530437) (lf 119311307530437)) (node (lf 1080995317913796782) (lf 8707529812508821061644) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 100615582834835) (lf 11677491246) (lf 134153707094086) (lf 100615582834835)) (node (lf 9076653869361651826838) (lf 116559910174766) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 761883) (lf 90170355646496) (lf 761883) (lf 761883)) (node (lf 7986815033) (lf 1098956382188994574) (lf 7986815033) (lf 7986815033)))) (node (node (node (lf 10000343173) (lf 3490079) (lf 1098960780235374614) (lf 10000343173)) (node (lf 303139) (lf 1135007172595253302) (lf 303139) (lf 303139)) (node (lf 1613893) (lf 9298167906335885885470) (lf 1613893) (lf 1613893)) (node (lf 8929278100447367282850) (lf 1071965573368102982) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 11476787339) (lf 3440973) (lf 1098997064119549984) (lf 11476787339)) (node (lf 26941055131685) (lf 783705505234534416) (lf 26941055131685) (lf 26941055131685)) (node (lf 15772246155) (lf 9298239976024551850036) (lf 15772246155) (lf 15772246155)) (node (lf 9224444023324234301610) (lf 891787497707929608) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10035244966473436856328) (lf 3408255) (lf 1108004263508508720) (lf 10035244966473436856328)) (node (lf 93089501971846011145191444) (lf 7822230218754297856024) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 9003002018649834291348) (lf 1071941932861472780) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 141303419363565) (lf 140746883989516) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 1253401) (lf 639043) (lf 130857722298476) (lf 1253401)) (node (lf 1515673) (lf 123157516910646) (lf 1515673) (lf 1515673)) (node (lf 2056403) (lf 17181925408) (lf 2056403) (lf 2056403)) (node (lf 1711436585663037500) (lf 127552879132686) (lf 1711436585663037500) (lf 1711436585663037500)))) (node (node (node (lf 2617368583) (lf 3326247) (lf 127553416003606) (lf 2617368583)) (node (lf 11611185285) (lf 1135039058432458864) (lf 11611185285) (lf 11611185285)) (node (lf 8412670172896167502018) (lf 7527091331768779194412) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16443613413) (lf 16375832692) (lf 16443613413) (lf 16443613413))) (node (node (lf 112709673787525) (lf 3318163) (lf 118758262374436) (lf 112709673787525)) (node (lf 8707709974640019669132) (lf 8855337954478412857360) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1062970472097464516) (lf 8265096218100487585864) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 139104127639725) (lf 140746615554056) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 7748434236364146507923) (lf 819744752043212816) (lf 134152767569976) (lf 7748434236364146507923)) (node (lf 134702322458773) (lf 1134990677303214104) (lf 134702322458773) (lf 134702322458773)) (node (lf 16577519767) (lf 16845488142) (lf 16577519767) (lf 16577519767)) (node (lf 16577880243) (lf 8707836057283482812428) (lf 16577880243) (lf 16577880243))) (node (node (lf 48932092846101) (lf 810737553727979550) (lf 1153051261475323992) (lf 48932092846101)) (node (lf 1564827) (lf 16107044942) (lf 1564827) (lf 1564827)) (node (lf 16980353237) (lf 1107975678689460260) (lf 16980353237) (lf 16980353237)) (node (lf 210014640652350) (lf 1153055654555844622) (lf 210014640652350) (lf 210014640652350))))) (node (node (node (node (lf 1106053) (lf 3514795) (lf 140747420860436) (lf 1106053)) (node (lf 972878684850667668) (lf 1080971124496269356) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 4228309039) (lf 8855220868584682405918) (lf 4228309039) (lf 4228309039)) (node (lf 141302345490649) (lf 138005084799024) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 79791760533807327459983364) (lf 3408183) (lf 129749620228128) (lf 79791760533807327459983364)) (node (lf 127005875364007) (lf 9664315408) (lf 127005875364007) (lf 127005875364007)) (node (lf 57729259986953) (lf 900815588220796974) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638257831) (lf 140753998405750) (lf 15638257831) (lf 15638257831))) (node (node (lf 81605370723237347941498886) (lf 3457387) (lf 129753513033766) (lf 81605370723237347941498886)) (node (lf 1071961176664260750) (lf 10201186328) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1990867) (lf 10402988040) (lf 1990867) (lf 1990867)) (node (lf 7584211023) (lf 8560262102494514708488) (lf 7584211023) (lf 7584211023))) (node (node (lf 1237015) (lf 1008913529116033048) (lf 130855037943876) (lf 1237015)) (node (lf 105015777091751) (lf 109962706092076) (lf 105015777091751) (lf 105015777091751)) (node (lf 14564368537) (lf 140754333892628) (lf 14564368537) (lf 14564368537)) (node (lf 1103514964915290292) (lf 1098956382188863502) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 872488965) (lf 3522833) (lf 8781623037976501747732) (lf 872488965)) (node (lf 122606218043535) (lf 954862087988478004) (lf 122606218043535) (lf 122606218043535)) (node (lf 140750240579768) (lf 8265042151815214858270) (lf 140750240579768) (lf 140750240579768)) (node (lf 1990885) (lf 1130534361507938372) (lf 1990885) (lf 1990885))) (node (node (lf 13490004101) (lf 3342661) (lf 13288128544) (lf 13490004101)) (node (lf 127555698213000) (lf 6641602564839673528336) (lf 127555698213000) (lf 127555698213000)) (node (lf 128107668906121) (lf 7822320306140008218676) (lf 128107668906121) (lf 128107668906121)) (node (lf 15638241481) (lf 9076464691784659927048) (lf 15638241481) (lf 15638241481))) (node (node (lf 18143082831885) (lf 3424633) (lf 13153894448) (lf 18143082831885)) (node (lf 16308936883) (lf 8264916047727113371672) (lf 16308936883) (lf 16308936883)) (node (lf 121510599237781) (lf 747682759690207244) (lf 121510599237781) (lf 121510599237781)) (node (lf 131407344877742) (lf 972854491231813644) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 10671562903) (lf 12080144436) (lf 8781623065464292442182) (lf 10671562903)) (node (lf 3825655861) (lf 100067638165556) (lf 3825655861) (lf 3825655861)) (node (lf 614427) (lf 107762541953056) (lf 614427) (lf 614427)) (node (lf 7852466233) (lf 101164599672846) (lf 7852466233) (lf 7852466233)))) (node (node (node (lf 11074117765) (lf 3277089) (lf 7305658333195195957270) (lf 11074117765)) (node (lf 1351843) (lf 1135017070347386952) (lf 1351843) (lf 1351843)) (node (lf 97926090784102505085681668) (lf 7379481350381815316524) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7047258181) (lf 1130538759688732742) (lf 7047258181) (lf 7047258181))) (node (node (lf 1155085) (lf 3408207) (lf 1099008059235991584) (lf 1155085)) (node (lf 59926672416781) (lf 9297942718657935556624) (lf 59926672416781) (lf 59926672416781)) (node (lf 12249124504285601153092) (lf 9298059833138968330294) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 68726792478765) (lf 1062924286098145288) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 79724123619464) (lf 3539327) (lf 1099009158747635760) (lf 79724123619464)) (node (lf 93091568025198314593222676) (lf 7822239225953552613400) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 14967054535) (lf 1107970729880502284) (lf 14967054535) (lf 14967054535)) (node (lf 1153054011731837160) (lf 107761535320076) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 48929945346069) (lf 14228676692) (lf 134156391448686) (lf 48929945346069)) (node (lf 499739) (lf 13422411848) (lf 499739) (lf 499739)) (node (lf 9224371956932425629850) (lf 882795697320525860) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 141304224719085) (lf 135249460641806) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 4765048839) (lf 3506477) (lf 17181098006) (lf 4765048839)) (node (lf 125906229502117) (lf 6346364587667236257808) (lf 125906229502117) (lf 125906229502117)) (node (lf 8412670172895966150788) (lf 8855337969871575646252) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16443547813) (lf 2097307) (lf 16443547813) (lf 16443547813))) (node (node (lf 918813498284261508) (lf 3473761) (lf 134151425392676) (lf 918813498284261508)) (node (lf 26941189316623) (lf 9298077826646756917264) (lf 26941189316623) (lf 26941189316623)) (node (lf 8707854107422429315212) (lf 1080980466318344270) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132507057823917) (lf 7305793433487435923464) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 46732801122309) (lf 1080971122617221136) (lf 9002983986652628320312) (lf 46732801122309)) (node (lf 9002839869819446395028) (lf 8855446045267516456984) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1108004269683425430) (lf 1098963530759962638) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 7852679221) (lf 9003056020057410568204) (lf 7852679221) (lf 7852679221))) (node (node (lf 48932092846089) (lf 1008895937332641822) (lf 1153055659521900632) (lf 48932092846089)) (node (lf 2056371) (lf 138552693194836) (lf 2056371) (lf 2056371)) (node (lf 6510338127) (lf 882796796832153638) (lf 6510338127) (lf 6510338127)) (node (lf 141304224686305) (lf 7969669061156398088212) (lf 141304224686305) (lf 141304224686305))))) (node (node (node (node (lf 1597573) (lf 3211529) (lf 9002839851673342902292) (lf 1597573)) (node (lf 221203) (lf 819750800632234030) (lf 221203) (lf 221203)) (node (lf 516143) (lf 810734799580200990) (lf 516143) (lf 516143)) (node (lf 1153045214564942040) (lf 1071957876786708536) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 9740205143287027277828) (lf 3178809) (lf 12348489760) (lf 9740205143287027277828)) (node (lf 15637733541) (lf 138548129792016) (lf 15637733541) (lf 15637733541)) (node (lf 57730333745161) (lf 918829986730311726) (lf 57730333745161) (lf 57730333745161)) (node (lf 16577781959) (lf 8707493781512778776584) (lf 16577781959) (lf 16577781959))) (node (node (lf 96216999387271) (lf 3162479) (lf 17181229094) (lf 96216999387271)) (node (lf 62125695688749) (lf 138548666662936) (lf 62125695688749) (lf 62125695688749)) (node (lf 64327403610181) (lf 1071941932593037320) (lf 64327403610181) (lf 64327403610181)) (node (lf 61030076637231) (lf 9076870015751124008968) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 30238650343447) (lf 10940039198) (lf 8560262135479863541828) (lf 30238650343447)) (node (lf 100617327796375) (lf 123156845821996) (lf 100617327796375) (lf 100617327796375)) (node (lf 123709622493385) (lf 85222217875478) (lf 123709622493385) (lf 123709622493385)) (node (lf 974951) (lf 91268994875406) (lf 974951) (lf 974951)))) (node (node (node (lf 1409392645) (lf 3211543) (lf 9003083046053221351444) (lf 1409392645)) (node (lf 999903581552459918) (lf 1135006073083625524) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 565315) (lf 9298077834343338311710) (lf 565315) (lf 565315)) (node (lf 1990887) (lf 1130538759554515012) (lf 1990887) (lf 1990887))) (node (node (lf 13490135177) (lf 3260743) (lf 14496235552) (lf 13490135177)) (node (lf 11745468587) (lf 7822194185559232315408) (lf 11745468587) (lf 11745468587)) (node (lf 8560262138234951729288) (lf 8855355988668131672116) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7449976939) (lf 675614714117668872) (lf 7449976939) (lf 7449976939))) (node (node (lf 26940249612303) (lf 3375485) (lf 15838576688) (lf 26940249612303)) (node (lf 8929043885775664726162) (lf 7527055291976643887128) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 121510330671253) (lf 882790748511567884) (lf 121510330671253) (lf 121510330671253)) (node (lf 62129856913457) (lf 6789140486433576091660) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 100615985488019) (lf 13087719478) (lf 134154915053656) (lf 100615985488019)) (node (lf 12416639157) (lf 116560312827956) (lf 12416639157) (lf 12416639157)) (node (lf 1810635) (lf 1269792) (lf 1810635) (lf 1810635)) (node (lf 1693418338862694456) (lf 9002839848374808018958) (lf 1693418338862694456) (lf 1693418338862694456)))) (node (node (node (lf 13221798021) (lf 3260709) (lf 10066722838) (lf 13221798021)) (node (lf 1351717) (lf 1135019269370642508) (lf 1351717) (lf 1351717)) (node (lf 117111747322053) (lf 8855220876281263800364) (lf 117111747322053) (lf 117111747322053)) (node (lf 7315693605) (lf 14496784472) (lf 7315693605) (lf 7315693605))) (node (node (lf 9887797105876965343236) (lf 3277139) (lf 11006246948) (lf 9887797105876965343236)) (node (lf 90673421238059478307651596) (lf 8264952072126085890064) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 12249124504285601103884) (lf 1008906378532208694) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 62129722466349) (lf 1153011673687425032) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1204243) (lf 9664225296) (lf 140753863868464) (lf 1204243)) (node (lf 99517816152213) (lf 7822320290746845429784) (lf 99517816152213) (lf 99517816152213)) (node (lf 14564253847) (lf 85221680873486) (lf 14564253847) (lf 14564253847)) (node (lf 140753663525096) (lf 118756651761676) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 31337759301641) (lf 16107462768) (lf 17181868148) (lf 31337759301641)) (node (lf 11584834534455200006170) (lf 138551887888456) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 8389402717) (lf 16845668388) (lf 8389402717) (lf 8389402717)) (node (lf 141304224653501) (lf 9076770939857856561166) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 13355786375) (lf 3506479) (lf 1098968476816801824) (lf 13355786375)) (node (lf 56628540203047) (lf 7379382255796850196496) (lf 56628540203047) (lf 56628540203047)) (node (lf 12027736542807803314182) (lf 1008900880974069804) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7986815079) (lf 140751984590875) (lf 7986815079) (lf 7986815079))) (node (node (lf 918828891648401540) (lf 3162467) (lf 1153055656032239652) (lf 918828891648401540)) (node (lf 61026049777679) (lf 1134986279256702992) (lf 61026049777679) (lf 61026049777679)) (node (lf 12322920488879339946054) (lf 9298239993616737894484) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 139104127590605) (lf 8781532959386884407304) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 117108257235091) (lf 734173610880778264) (lf 9076843020541638803512) (lf 117108257235091)) (node (lf 31339772796951) (lf 98966650126366) (lf 31339772796951) (lf 31339772796951)) (node (lf 53332287332425) (lf 738675560972320788) (lf 53332287332425) (lf 53332287332425)) (node (lf 7852433461) (lf 6124994650483552600078) (lf 7852433461) (lf 7852433461))) (node (node (lf 84122774184073) (lf 810742501865848876) (lf 9076897093423981297774) (lf 84122774184073)) (node (lf 9224227824150015983770) (lf 6420241643651337650206) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6375989279) (lf 972868789379727398) (lf 6375989279) (lf 6375989279)) (node (lf 141304157569248) (lf 9932374036) (lf 141304157569248) (lf 141304157569248)))))) (node (node (node (node (node (lf 155653) (lf 3260675) (lf 8707601874500905631764) (lf 155653)) (node (lf 119309428007063) (lf 900814494413422636) (lf 119309428007063) (lf 119309428007063)) (node (lf 1548469) (lf 9297933719155262193694) (lf 1548469) (lf 1548469)) (node (lf 1843297) (lf 140748629696550) (lf 1843297) (lf 1843297))) (node (node (lf 13355901063) (lf 3260721) (lf 1062940778772611104) (lf 13355901063)) (node (lf 88859811120685952352403462) (lf 86871082516496) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1035937878814244998) (lf 8264952088618760306734) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7449927719) (lf 1130534364192292972) (lf 7449927719) (lf 7449927719))) (node (node (lf 43432789811215) (lf 3178857) (lf 101166210285606) (lf 43432789811215)) (node (lf 91277957943849737030778894) (lf 86871619387416) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 100949364644899552838074382) (lf 85221278220296) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 9298240007368016167084) (lf 118756383326216) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 117110136283269) (lf 810737553325326360) (lf 108864805060676) (lf 117110136283269)) (node (lf 65424633258007) (lf 116558836432926) (lf 65424633258007) (lf 65424633258007)) (node (lf 5973385241) (lf 891797948303196180) (lf 5973385241) (lf 5973385241)) (node (lf 139104664461525) (lf 78068547059726) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 1204363) (lf 3490059) (lf 118757188632596) (lf 1204363)) (node (lf 1302559) (lf 1008901984982138926) (lf 1302559) (lf 1302559)) (node (lf 12819292335) (lf 7527091324072197799966) (lf 12819292335) (lf 12819292335)) (node (lf 827459) (lf 1130512371275055172) (lf 827459) (lf 827459))) (node (node (lf 110511187370119) (lf 3522875) (lf 1098979471933243424) (lf 110511187370119)) (node (lf 15637880997) (lf 7379409277394614468624) (lf 15637880997) (lf 15637880997)) (node (lf 110514274869385) (lf 1008901980485697582) (lf 110514274869385) (lf 110514274869385)) (node (lf 7047258185) (lf 666607513789169672) (lf 7047258185) (lf 7047258185))) (node (node (lf 711647915559436422) (lf 3408241) (lf 12348489776) (lf 711647915559436422)) (node (lf 11216124826914795126800) (lf 7526983234382605828120) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 102762974726248130400632852) (lf 698136016963354636) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507192090799) (lf 8707502790911056789516) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 10256632912558071889926) (lf 13087637548) (lf 127556637229126) (lf 10256632912558071889926)) (node (lf 9076653869361651925158) (lf 109962840309806) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 778333) (lf 1071941933532561430) (lf 778333) (lf 778333)) (node (lf 7986913369) (lf 828740400520232974) (lf 7986913369) (lf 7986913369)))) (node (node (node (lf 4630814725) (lf 3408159) (lf 10066591766) (lf 4630814725)) (node (lf 53328528744465) (lf 1008906383028650038) (lf 53328528744465) (lf 53328528744465)) (node (lf 1630403) (lf 8855392005370522796062) (lf 1630403) (lf 1630403)) (node (lf 1925283) (lf 972886381565771846) (lf 1925283) (lf 1925283))) (node (node (lf 9597722763) (lf 3457353) (lf 16509747232) (lf 9597722763)) (node (lf 15771984011) (lf 6715398548333900709904) (lf 15771984011) (lf 15771984011)) (node (lf 7181279307) (lf 8265096207105371308084) (lf 7181279307) (lf 7181279307)) (node (lf 16040943819) (lf 9002686722688942260232) (lf 16040943819) (lf 16040943819))) (node (node (lf 10035172900632860393480) (lf 3506557) (lf 1044953867785797680) (lf 10035172900632860393480)) (node (lf 64325255864341) (lf 9297942723055982067736) (lf 64325255864341) (lf 64325255864341)) (node (lf 9003002018649834406036) (lf 1044920335097200652) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1657386792662138928) (lf 972854491231944716) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 12282224791) (lf 13691543628) (lf 134155988795496) (lf 12282224791)) (node (lf 1515701) (lf 112162400469046) (lf 1515701) (lf 1515701)) (node (lf 2056415) (lf 130852286480416) (lf 2056415) (lf 2056415)) (node (lf 2056427) (lf 8781541969884674048014) (lf 2056427) (lf 2056427)))) (node (node (node (lf 2617319431) (lf 3227943) (lf 107762206408726) (lf 2617319431)) (node (lf 10773348923200854310916) (lf 1080980471888609364) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 125907571875973) (lf 8264952087519248678956) (lf 125907571875973) (lf 125907571875973)) (node (lf 16443580645) (lf 16846258284) (lf 16443580645) (lf 16443580645))) (node (node (lf 112709673787531) (lf 3359067) (lf 9076626836764408348708) (lf 112709673787531)) (node (lf 1062952877763674276) (lf 7527172381168909221904) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 121509793800333) (lf 1008916274136858696) (lf 121509793800333) (lf 121509793800333)) (node (lf 132507057873101) (lf 9127198728) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 12013723795) (lf 783715955024183312) (lf 127555697705016) (lf 12013723795)) (node (lf 134702591025317) (lf 9298077831044803428376) (lf 134702591025317) (lf 134702591025317)) (node (lf 16577716423) (lf 882790748645785614) (lf 16577716423) (lf 16577716423)) (node (lf 16443662547) (lf 135249326424076) (lf 16443662547) (lf 16443662547))) (node (node (lf 48930482233365) (lf 16913031292) (lf 9076843038133824847960) (lf 48930482233365)) (node (lf 2056381) (lf 138552156323916) (lf 2056381) (lf 2056381)) (node (lf 15101305037) (lf 1130534359360454692) (lf 15101305037) (lf 15101305037)) (node (lf 9445872513899808129212) (lf 9003083042754686468110) (lf 9445872513899808129212) (lf 9445872513899808129212))))) (node (node (node (node (lf 548871) (lf 3449251) (lf 828743699055116308) (lf 548871)) (node (lf 119309428007049) (lf 954857689941966892) (lf 119309428007049) (lf 119309428007049)) (node (lf 16980091061) (lf 7527055295275178770462) (lf 16980091061) (lf 16980091061)) (node (lf 1585320401457348640) (lf 130849266073627) (lf 1585320401457348640) (lf 1585320401457348640))) (node (node (lf 40133315338245) (lf 3391797) (lf 107756703318048) (lf 40133315338245)) (node (lf 15503646887) (lf 100065222246416) (lf 15503646887) (lf 15503646887)) (node (lf 40136939708425) (lf 7822239238048180518958) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040927463) (lf 1108016360619688046) (lf 16040927463) (lf 16040927463))) (node (node (lf 43432789794823) (lf 3309929) (lf 8560181054193896308774) (lf 43432789794823)) (node (lf 855780147877691534) (lf 100065759117336) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1745107) (lf 882790748243132424) (lf 1745107) (lf 1745107)) (node (lf 9298240007367613317292) (lf 134149546344456) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 7822230218758660702340) (lf 89620398850072) (lf 118760409858116) (lf 7822230218758660702340)) (node (lf 93696104703966975552176150) (lf 95669054717996) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 5973286937) (lf 1071941933398343700) (lf 5973286937) (lf 5973286937)) (node (lf 1135041812513980628) (lf 972855590743441422) (lf 1135041812513980628) (lf 1135041812513980628)))) (node (node (node (lf 1597587) (lf 3244303) (lf 134150351650836) (lf 1597587)) (node (lf 86441664369572614550798350) (lf 819754099167117364) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 17248526521) (lf 8855256897381701435422) (lf 17248526521) (lf 17248526521)) (node (lf 106994141370981130044981282) (lf 1044942876092203076) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 110510650499205) (lf 3195205) (lf 1044942872669356064) (lf 110510650499205)) (node (lf 127555698213028) (lf 8855148803294062952464) (lf 127555698213028) (lf 127555698213028)) (node (lf 128107668906181) (lf 8855446057362144362542) (lf 128107668906181) (lf 128107668906181)) (node (lf 16175145191) (lf 8559955857719852957704) (lf 16175145191) (lf 16175145191))) (node (node (lf 783713206178758790) (lf 3252619) (lf 1071957873766367280) (lf 783713206178758790)) (node (lf 3691421747) (lf 9297870665461944008728) (lf 3691421747) (lf 3691421747)) (node (lf 134704738771155) (lf 85221546655756) (lf 134704738771155) (lf 134704738771155)) (node (lf 1080995317913796782) (lf 76969035431948) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 10268893331) (lf 13087653934) (lf 135253218738246) (lf 10268893331)) (node (lf 9076653868811560468630) (lf 123156980039726) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 778323) (lf 10402267168) (lf 778323) (lf 778323)) (node (lf 7986683961) (lf 1107963581577953294) (lf 7986683961) (lf 7986683961)))) (node (node (node (lf 11074084997) (lf 3522847) (lf 1107967979624333334) (lf 11074084997)) (node (lf 319523) (lf 918844288233209928) (lf 319523) (lf 319523)) (node (lf 46734412161093) (lf 9298239963929923944478) (lf 46734412161093) (lf 46734412161093)) (node (lf 1876069) (lf 1098987171132375110) (lf 1876069) (lf 1876069))) (node (node (lf 13624270987) (lf 3457357) (lf 140751984590880) (lf 13624270987)) (node (lf 59926403964965) (lf 7822203192758487072784) (lf 59926403964965) (lf 59926403964965)) (node (lf 1053954476615417994) (lf 900819986267308086) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1941613) (lf 9127067656) (lf 1941613) (lf 1941613))) (node (node (lf 79724190736521) (lf 3441023) (lf 1099005860212703280) (lf 79724190736521)) (node (lf 93091568025198314593337380) (lf 8264952076524132401176) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14564352199) (lf 1130534357749841932) (lf 14564352199) (lf 14564352199)) (node (lf 141303419363561) (lf 101164465455116) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 18143619768341) (lf 1597518) (lf 134156257230956) (lf 18143619768341)) (node (lf 516157) (lf 131953610063926) (lf 516157) (lf 516157)) (node (lf 1728667) (lf 747687708499165220) (lf 1728667) (lf 1728667)) (node (lf 1711436585662906428) (lf 129751902421006) (lf 1711436585662906428) (lf 1711436585662906428)))) (node (node (node (lf 4764852231) (lf 3375405) (lf 129752439291926) (lf 4764852231)) (node (lf 15369347237) (lf 1135039060579942512) (lf 15369347237) (lf 15369347237)) (node (lf 7822338331541218279556) (lf 819749695416352812) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15906676933) (lf 16846323828) (lf 15906676933) (lf 15906676933))) (node (node (lf 112711552868493) (lf 3375457) (lf 127554355527716) (lf 112711552868493)) (node (lf 1062952877763625100) (lf 918813494055895056) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 990904631520952460) (lf 9298113886230101524552) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 130307900154029) (lf 101164197019656) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1220629) (lf 878301992559493136) (lf 135252279214136) (lf 1220629)) (node (lf 6936804533563976614036) (lf 8265096191712208519192) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1108007568621060294) (lf 972862741193359374) (lf 1108007568621060294) (lf 1108007568621060294)) (node (lf 16309182643) (lf 9002983962463372509196) (lf 16309182643) (lf 16309182643))) (node (node (lf 31338296188937) (lf 819744752982736926) (lf 9076870059731589120088) (lf 31338296188937)) (node (lf 2056383) (lf 16912449614) (lf 2056383) (lf 2056383)) (node (lf 16980353229) (lf 140748495478820) (lf 16980353229) (lf 16980353229)) (node (lf 210014640521278) (lf 675621310113693716) (lf 210014640521278) (lf 210014640521278))))) (node (node (node (node (lf 1138821) (lf 3547567) (lf 101165002326036) (lf 1138821)) (node (lf 972878684850667656) (lf 1135001675037114412) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 4228309023) (lf 9297942726354516951070) (lf 4228309023) (lf 4228309023)) (node (lf 141302345474265) (lf 882806692436803640) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 9740205138888510980100) (lf 3424567) (lf 130849266073632) (lf 9740205138888510980100)) (node (lf 8486322024707295297670) (lf 116557896908816) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57730333745221) (lf 8265042160611307880494) (lf 57730333745221) (lf 57730333745221)) (node (lf 16577847527) (lf 5239505895649074839560) (lf 16577847527) (lf 16577847527))) (node (node (lf 87420906365067) (lf 3195245) (lf 130853024677926) (lf 87420906365067)) (node (lf 1071961176664227982) (lf 116558433779736) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1728659) (lf 16845438984) (lf 1728659) (lf 1728659)) (node (lf 7584210991) (lf 8781623031379431981064) (lf 7584210991) (lf 7584210991))) (node (node (lf 17044108140563) (lf 1080971123154092056) (lf 134153572876356) (lf 17044108140563)) (node (lf 101717107859607) (lf 112161729380396) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101272265) (lf 85222217744406) (lf 15101272265) (lf 15101272265)) (node (lf 1135041811574325428) (lf 6789140487533087719438) (lf 1135041811574325428) (lf 1135041811574325428)))) (node (node (node (lf 1409359877) (lf 3195157) (lf 9002983966861419020308) (lf 1409359877)) (node (lf 855771350710796430) (lf 954870335466537012) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 17181425852) (lf 918821190637289502) (lf 17181425852) (lf 17181425852)) (node (lf 1876163) (lf 1098986071620747332) (lf 1876163) (lf 1876163))) (node (node (lf 10268844169) (lf 3162439) (lf 972886377069330464) (lf 10268844169)) (node (lf 127555698196616) (lf 6715389541134645952528) (lf 127555698196616) (lf 127555698196616)) (node (lf 1044953874296258756) (lf 9298059832039456702516) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 16175145161) (lf 675614713043927048) (lf 16175145161) (lf 16175145161))) (node (node (lf 26939175854093) (lf 3449251) (lf 13288128560) (lf 26939175854093)) (node (lf 12282388627) (lf 9297933715856727310360) (lf 12282388627) (lf 12282388627)) (node (lf 134704738771141) (lf 85221546786828) (lf 134704738771141) (lf 134704738771141)) (node (lf 1974385) (lf 1062926485121400844) (lf 1974385) (lf 1974385))) (node (node (lf 100615582834823) (lf 13087703092) (lf 127557845188696) (lf 100615582834823)) (node (lf 3825655833) (lf 109963242962996) (lf 3825655833) (lf 3825655833)) (node (lf 12765570287955020955674) (lf 138001863180320) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 7047159865) (lf 7969822180245194080270) (lf 7047159865) (lf 7047159865)))) (node (node (node (lf 13221601413) (lf 3178789) (lf 91269531746326) (lf 13221601413)) (node (lf 1368227) (lf 112155421147171) (lf 1368227) (lf 1368227)) (node (lf 97926681079912863791333380) (lf 7527055302971760164908) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7047258149) (lf 140750776483867) (lf 7047258149) (lf 7047258149))) (node (node (lf 24740152582149) (lf 3457359) (lf 140753461166112) (lf 24740152582149)) (node (lf 59926403915789) (lf 6715425569931664982032) (lf 59926403915789) (lf 59926403915789)) (node (lf 12249052438445024641036) (lf 918834384776822838) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 62129722662957) (lf 1098953083653980168) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 9731948684) (lf 734170311808974864) (lf 1108016358136594480) (lf 9731948684)) (node (lf 101716973740197) (lf 8264961083723387158552) (lf 101716973740197) (lf 101716973740197)) (node (lf 16577716441) (lf 140747891376140) (lf 16577716441) (lf 16577716441)) (node (lf 132507124990184) (lf 9002893890470824935436) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 18143619768329) (lf 15033720928) (lf 135255903092846) (lf 18143619768329)) (node (lf 516147) (lf 116561655005256) (lf 516147) (lf 516147)) (node (lf 1810525) (lf 891802896575283236) (lf 1810525) (lf 1810525)) (node (lf 141304224719069) (lf 8560262105793049591822) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 9597689991) (lf 3359023) (lf 90163174998048) (lf 9597689991)) (node (lf 8412526040113556504708) (lf 6420151563962208682000) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1630279) (lf 918828887218683948) (lf 1630279) (lf 1630279)) (node (lf 15369543845) (lf 2097403) (lf 15369543845) (lf 15369543845))) (node (node (lf 7527046280383705464964) (lf 3490145) (lf 135250937036836) (lf 7527046280383705464964)) (node (lf 61026184060967) (lf 954842291477528592) (lf 61026184060967) (lf 61026184060967)) (node (lf 1062970472097415308) (lf 1135023662652096590) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 139104396091597) (lf 107761266884616) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 83418980840614172431630340) (lf 10939990040) (lf 9076770962947600744504) (lf 83418980840614172431630340)) (node (lf 9002857884217955877012) (lf 9298239960631389061144) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1108007568620961942) (lf 1107970730014720014) (lf 1108007568620961942) (lf 1108007568620961942)) (node (lf 8389566549) (lf 9003074034455920082956) (lf 8389566549) (lf 8389566549))) (node (node (lf 84628054144109948558278664) (lf 1080971123556745246) (lf 9076870068527682142312) (lf 84628054144109948558278664)) (node (lf 1400987) (lf 131956428636256) (lf 1400987) (lf 1400987)) (node (lf 794719) (lf 891803996086911014) (lf 794719) (lf 794719)) (node (lf 17249050865) (lf 9002686729286012026900) (lf 17249050865) (lf 17249050865))))) (node (node (node (node (lf 1138823) (lf 3227913) (lf 9076626827968315326484) (lf 1138823)) (node (lf 221195) (lf 819750794189783086) (lf 221195) (lf 221195)) (node (lf 516127) (lf 7822230222052832739358) (lf 516127) (lf 516127)) (node (lf 140752589668572) (lf 1098979474550980664) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 84122371432583) (lf 3309881) (lf 972878680487821344) (lf 84122371432583)) (node (lf 12416508041) (lf 6346391609265000529936) (lf 12416508041) (lf 12416508041)) (node (lf 12101532535098123534404) (lf 7822338317239982850094) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 16577781927) (lf 78074452492296) (lf 16577781927) (lf 16577781927))) (node (node (lf 96217938927759) (lf 3211631) (lf 9076870032243798425638) (lf 96217938927759)) (node (lf 62125695688721) (lf 6420178589958019465240) (lf 62125695688721) (lf 62125695688721)) (node (lf 48933972254741) (lf 1098963530357309448) (lf 48933972254741) (lf 48933972254741)) (node (lf 7449927759) (lf 1153055654153191432) (lf 7449927759) (lf 7449927759))) (node (node (lf 30238650327059) (lf 10603749406) (lf 8707836088069808390212) (lf 30238650327059)) (node (lf 135801968418983) (lf 131952938975276) (lf 135801968418983) (lf 135801968418983)) (node (lf 123709622493337) (lf 882790749182656534) (lf 123709622493337) (lf 123709622493337)) (node (lf 974903) (lf 7969741115451901263886) (lf 974903) (lf 974903)))) (node (node (node (lf 2483134469) (lf 3277079) (lf 9076870022348193775636) (lf 2483134469)) (node (lf 8191210140077751713934) (lf 1135014320561684532) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 581699) (lf 954849988058923038) (lf 581699) (lf 581699)) (node (lf 1892547) (lf 140750642962500) (lf 1892547) (lf 1892547))) (node (node (lf 7379382255801213173892) (lf 3293511) (lf 15570108448) (lf 7379382255801213173892)) (node (lf 11611234443) (lf 8264916043329066860560) (lf 11611234443) (lf 11611234443)) (node (lf 1044953874296258696) (lf 9298077846437966217268) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 13355938164705535279146) (lf 7305586267904576503816) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 18143082815497) (lf 3391869) (lf 15972810800) (lf 18143082815497)) (node (lf 1482805) (lf 783709903281045528) (lf 1482805) (lf 1482805)) (node (lf 134705007206549) (lf 891797947766325260) (lf 134705007206549) (lf 134705007206549)) (node (lf 62129722695729) (lf 90169349013516) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10671546515) (lf 13423108168) (lf 135254426697816) (lf 10671546515)) (node (lf 12416639157) (lf 123157382692916) (lf 12416639157) (lf 12416639157)) (node (lf 2056413) (lf 2056224) (lf 2056413) (lf 2056413)) (node (lf 1693418338057388088) (lf 9076626824669780443150) (lf 1693418338057388088) (lf 1693418338057388088)))) (node (node (node (lf 7231862348606289805445) (lf 3309861) (lf 972859988790083606) (lf 7231862348606289805445)) (node (lf 29140078338053) (lf 131952334995534) (lf 29140078338053) (lf 29140078338053)) (node (lf 125907840344261) (lf 9297942734051098345516) (lf 125907840344261) (lf 125907840344261)) (node (lf 7852564549) (lf 16846094424) (lf 7852564549) (lf 7852564549))) (node (node (lf 81000834017446539126980612) (lf 3293523) (lf 1098968476816900132) (lf 81000834017446539126980612)) (node (lf 90673421238059478307602444) (lf 9297969740255699828752) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 130305886871749) (lf 1080963973643878454) (lf 130305886871749) (lf 130305886871749)) (node (lf 68726792429613) (lf 7305658325498614562824) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 1543675923) (lf 13087408144) (lf 107764488110136) (lf 1543675923)) (node (lf 134702322573461) (lf 8265042148516679974936) (lf 134702322573461) (lf 134702322573461)) (node (lf 16577667223) (lf 738675560569667598) (lf 16577667223) (lf 16577667223)) (node (lf 1990771) (lf 127552744914956) (lf 1990771) (lf 1990771))) (node (node (lf 48929945346057) (lf 16107044931) (lf 17181884534) (lf 48929945346057)) (node (lf 1564861) (lf 13690847308) (lf 1564861) (lf 1564861)) (node (lf 6241820749) (lf 1044925283906158628) (lf 6241820749) (lf 6241820749)) (node (lf 139104664527037) (lf 8707908115977032499214) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 10134610055) (lf 3522863) (lf 140748494503968) (lf 10134610055)) (node (lf 10846928735012479320070) (lf 684626313432203280) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 12027736546106338197510) (lf 1135001672419491884) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7047274567) (lf 140751985139800) (lf 7047274567) (lf 7047274567))) (node (node (lf 1171471) (lf 3195235) (lf 828753594659766310) (lf 1171471)) (node (lf 91276186993368266130636814) (lf 9298113855443775946768) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 12322848423038629232654) (lf 698134917183275016) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 139104127590573) (lf 108860778528776) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 117110136283283) (lf 878288798956634136) (lf 9003074058645175894072) (lf 117110136283283)) (node (lf 31339772698647) (lf 100066161770526) (lf 31339772698647) (lf 31339772698647)) (node (lf 6510288981) (lf 747682760227078164) (lf 6510288981) (lf 6510288981)) (node (lf 68727329169461) (lf 675618012652552206) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 101715094462613) (lf 810742495423397932) (lf 1153055660998295662) (lf 101715094462613)) (node (lf 1548349) (lf 7527046288075924013086) (lf 1548349) (lf 1548349)) (node (lf 778271) (lf 1071947981182058534) (lf 778271) (lf 778271)) (node (lf 3162371) (lf 972858889278324756) (lf 3162371) (lf 3162371)))))) (node (node (node (node (node (lf 286725) (lf 3293443) (lf 9002749779680795328532) (lf 286725)) (node (lf 101715094446217) (lf 900827139401121836) (lf 101715094446217) (lf 101715094446217)) (node (lf 1548461) (lf 6641611579735509680158) (lf 1548461) (lf 1548461)) (node (lf 53332555800609) (lf 1269808) (lf 53332555800609) (lf 53332555800609))) (node (node (lf 13356032135) (lf 3309873) (lf 1071947978161569824) (lf 13356032135)) (node (lf 12282355879) (lf 94567664025616) (lf 12282355879) (lf 12282355879)) (node (lf 1646665) (lf 7379517380278345973806) (lf 1646665) (lf 1646665)) (node (lf 7986798663) (lf 1130537662727225452) (lf 7986798663) (lf 7986798663))) (node (node (lf 43433863553039) (lf 3211625) (lf 9002839861568947552294) (lf 43433863553039)) (node (lf 96218744414351) (lf 94568200896536) (lf 96218744414351) (lf 96218744414351)) (node (lf 1728595) (lf 738675560167014408) (lf 1728595) (lf 1728595)) (node (lf 8855504637150434525356) (lf 127552476479496) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 810731505810817156) (lf 819744752580083736) (lf 7969885260326791331908) (lf 810731505810817156)) (node (lf 65424633159703) (lf 123155906297886) (lf 65424633159703) (lf 65424633159703)) (node (lf 6510288969) (lf 10403086356) (lf 6510288969) (lf 6510288969)) (node (lf 139104664461493) (lf 882783596853854222) (lf 139104664461493) (lf 139104664461493)))) (node (node (node (lf 1335435) (lf 3195149) (lf 127553281785876) (lf 1335435)) (node (lf 18144022421519) (lf 1080959579020197934) (lf 18144022421519) (lf 18144022421519)) (node (lf 12819292319) (lf 819741998834958366) (lf 12819292319) (lf 12819292319)) (node (lf 827427) (lf 13154607172) (lf 827427) (lf 827427))) (node (node (lf 13490004103) (lf 3350935) (lf 891820483057057824) (lf 13490004103)) (node (lf 15637717129) (lf 711647911196475408) (lf 15637717129) (lf 15637717129)) (node (lf 128107668906183) (lf 1080959575597367342) (lf 128107668906183) (lf 128107668906183)) (node (lf 7584161865) (lf 6789068426640514777096) (lf 7584161865) (lf 7584161865))) (node (node (lf 783705509597364358) (lf 3441009) (lf 972878680487821360) (lf 783705509597364358)) (node (lf 1369155862660497424) (lf 711652309242986520) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 102762974708232082422267924) (lf 698139315498287116) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 132507192058031) (lf 9076437672385918910476) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 10256632915856606773254) (lf 11677319203) (lf 129755660517446) (lf 10256632915856606773254)) (node (lf 9076653869361651925142) (lf 112161863598126) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 761939) (lf 1098963531296833558) (lf 761939) (lf 761939)) (node (lf 7986913337) (lf 9529851918) (lf 7986913337) (lf 7986913337)))) (node (node (node (lf 78582687194285503361908741) (lf 3440927) (lf 972859988789952534) (lf 78582687194285503361908741)) (node (lf 1297054836638023696) (lf 1080963977066709046) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 1663171) (lf 9298113863140357341214) (lf 1663171) (lf 1663171)) (node (lf 1990851) (lf 1044943975603830854) (lf 1990851) (lf 1990851))) (node (node (lf 11476770955) (lf 3375437) (lf 2097184) (lf 11476770955)) (node (lf 8633859947400709554314) (lf 7379481334988652527632) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 15772262603) (lf 9298113875234985246772) (lf 15772262603) (lf 15772262603)) (node (lf 16040943787) (lf 828737101985218568) (lf 16040943787) (lf 16040943787))) (node (node (lf 10035244966473436872716) (lf 3359103) (lf 1062968266563715120) (lf 10035244966473436872716)) (node (lf 64325524299813) (lf 7527082313574408159256) (lf 64325524299813) (lf 64325524299813)) (node (lf 9002984002601856041108) (lf 1062934733606715404) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1657386792527921200) (lf 1044912086343614476) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 12282159239) (lf 13690830915) (lf 135255500439656) (lf 12282159239)) (node (lf 12416622745) (lf 12214452278) (lf 12416622745) (lf 12416622745)) (node (lf 1826971) (lf 138005084799008) (lf 1826971) (lf 1826971)) (node (lf 2072701) (lf 9002902898769591320590) (lf 2072701) (lf 2072701)))) (node (node (node (lf 4764803079) (lf 3260711) (lf 108861718052886) (lf 4764803079)) (node (lf 10773348927598900822020) (lf 1135023665269669972) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 125908377247941) (lf 8855247897879028072492) (lf 125908377247941) (lf 125908377247941)) (node (lf 15638241477) (lf 15973179502) (lf 15638241477) (lf 15638241477))) (node (node (lf 112711552835723) (lf 3391835) (lf 107763145932836) (lf 112711552835723)) (node (lf 1062944631225090188) (lf 900799095546380304) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 130305886822541) (lf 1080973869248528456) (lf 130305886822541) (lf 130305886822541)) (node (lf 132507057873069) (lf 972852292208689160) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 14161207443) (lf 878297594512916496) (lf 129754720993336) (lf 14161207443)) (node (lf 134702591025301) (lf 954846689524039704) (lf 134702591025301) (lf 134702591025301)) (node (lf 14966907031) (lf 891797947900542990) (lf 14966907031) (lf 14966907031)) (node (lf 16443662515) (lf 17181016076) (lf 16443662515) (lf 16443662515))) (node (node (lf 31337759285257) (lf 774708756708950046) (lf 1153049062452035672) (lf 31337759285257)) (node (lf 1564851) (lf 14227767374) (lf 1564851) (lf 1564851)) (node (lf 16980386013) (lf 1098968479434702884) (lf 16980386013) (lf 16980386013)) (node (lf 9335178535360133824700) (lf 9076870019049658892302) (lf 9335178535360133824700) (lf 9335178535360133824700))))) (node (node (node (node (lf 155659) (lf 3457285) (lf 9932505108) (lf 155659)) (node (lf 828746454143238280) (lf 1008900885470511148) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 16980091053) (lf 783713201815928862) (lf 16980091053) (lf 16980091053)) (node (lf 1585320401457315872) (lf 138004682096688) (lf 1585320401457315872) (lf 1585320401457315872))) (node (node (lf 40133852274697) (lf 3424565) (lf 393248) (lf 40133852274697)) (node (lf 15503515783) (lf 109960827043856) (lf 15503515783) (lf 15503515783)) (node (lf 57730333745223) (lf 8264961095818015064110) (lf 57730333745223) (lf 57730333745223)) (node (lf 16577798375) (lf 140753461534830) (lf 16577798375) (lf 16577798375))) (node (node (lf 43433863667727) (lf 3342697) (lf 118758396592166) (lf 43433863667727)) (node (lf 1071961176664260774) (lf 109961363914776) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 16309199059) (lf 1130511267736879112) (lf 16309199059) (lf 16309199059)) (node (lf 1957999) (lf 135249057988616) (lf 1957999) (lf 1957999))) (node (node (lf 954862087049461892) (lf 107212584894488) (lf 127556503011396) (lf 954862087049461892)) (node (lf 93696104730989123407757334) (lf 98967589650476) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 15101272277) (lf 1130537656821645332) (lf 15101272277) (lf 15101272277)) (node (lf 1135041812513980596) (lf 1062927584633028622) (lf 1135041812513980596) (lf 1135041812513980596)))) (node (node (node (lf 7158066364012550996100) (lf 3457297) (lf 135249863294996) (lf 7158066364012550996100)) (node (lf 86441664369572064459407374) (lf 918841538447507508) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12752224440) (lf 7527172388865490616350) (lf 12752224440) (lf 12752224440)) (node (lf 1892581) (lf 1130531062973005892) (lf 1892581) (lf 1892581))) (node (node (lf 10268778629) (lf 3227973) (lf 1098986069003108384) (lf 10268778629)) (node (lf 127554490237064) (lf 9297870661063897497616) (lf 127554490237064) (lf 127554490237064)) (node (lf 119310502109321) (lf 8264961099116549947444) (lf 119310502109321) (lf 119310502109321)) (node (lf 15638257865) (lf 8781316786604770230280) (lf 15638257865) (lf 15638257865))) (node (node (lf 1187857) (lf 3375481) (lf 1098979471933243440) (lf 1187857)) (node (lf 12282405043) (lf 6641602569237720039448) (lf 12282405043) (lf 12282405043)) (node (lf 119311307530389) (lf 738675560435449868) (lf 119311307530389) (lf 119311307530389)) (node (lf 131957436268718) (lf 828739301008474124) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 87421443301511) (lf 12080021539) (lf 17181491270) (lf 87421443301511)) (node (lf 1515577) (lf 131953073193006) (lf 1515577) (lf 1515577)) (node (lf 778315) (lf 16844718112) (lf 778315) (lf 778315)) (node (lf 7852597337) (lf 140747018207246) (lf 7852597337) (lf 7852597337)))) (node (node (node (lf 13221568645) (lf 3178785) (lf 90170020102166) (lf 13221568645)) (node (lf 352291) (lf 109962102161480) (lf 352291) (lf 352291)) (node (lf 46734143692805) (lf 6641611587432091074604) (lf 46734143692805) (lf 46734143692805)) (node (lf 7315726437) (lf 1130537660177088582) (lf 7315726437) (lf 7315726437))) (node (node (lf 13624500363) (lf 3490125) (lf 1071984262045827104) (lf 13624500363)) (node (lf 26941055082509) (lf 8264925050528321617936) (lf 26941055082509) (lf 26941055082509)) (node (lf 1679437) (lf 8265042165009354391606) (lf 1679437) (lf 1679437)) (node (lf 62129722712141) (lf 972852292208558088) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 79724123619464) (lf 3473791) (lf 1108013059601662000) (lf 79724123619464)) (node (lf 93091568025198314593337364) (lf 7527091320773662916632) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16577667283) (lf 1098963530625744908) (lf 16577667283) (lf 16577667283)) (node (lf 141303419347177) (lf 7969822179145682452492) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 13745439023113) (lf 14228414548) (lf 135255768875116) (lf 13745439023113)) (node (lf 499763) (lf 138550679928886) (lf 499763) (lf 499763)) (node (lf 2056395) (lf 137999715532836) (lf 2056395) (lf 2056395)) (node (lf 1711436585126035516) (lf 130851414065166) (lf 1711436585126035516) (lf 1711436585126035516)))) (node (node (node (lf 2617434119) (lf 3391789) (lf 130851950936086) (lf 2617434119)) (node (lf 12148056197) (lf 83572547584016) (lf 12148056197) (lf 12148056197)) (node (lf 8412634141899923931268) (lf 8264961094718503436332) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15906676901) (lf 16510050422) (lf 15906676901) (lf 15906676901))) (node (node (lf 112711552835717) (lf 3408225) (lf 129753378816036) (lf 112711552835717)) (node (lf 1433647) (lf 8265060158517142978576) (lf 1433647) (lf 1433647)) (node (lf 1062962225558880396) (lf 1080976068271784012) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 139104396091621) (lf 7969822176946659196936) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 46732801122323) (lf 107212048023568) (lf 17181376568) (lf 46732801122323)) (node (lf 9002857885867424759972) (lf 8855392002071987912728) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 999917878626533526) (lf 1071941932995690510) (lf 999917878626533526) (lf 999917878626533526)) (node (lf 2007157) (lf 9076770938758344933388) (lf 2007157) (lf 2007157))) (node (node (lf 48930482233353) (lf 878301993499017246) (lf 1153052360986968152) (lf 48930482233353)) (node (lf 1466539) (lf 123159530176596) (lf 1466539) (lf 1466539)) (node (lf 1135030266232471756) (lf 140754334023716) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 210014103650366) (lf 675621311187435540) (lf 210014103650366) (lf 210014103650366))))) (node (node (node (node (lf 1204357) (lf 3383707) (lf 7969822183543728963604) (lf 1204357)) (node (lf 972878684850651272) (lf 1135014320024813612) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 516151) (lf 6715425577628246376478) (lf 516151) (lf 516151)) (node (lf 1153045214564942040) (lf 891813891691561016) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 9740205143286557491204) (lf 3506487) (lf 134148203610144) (lf 9740205143286557491204)) (node (lf 12416508069) (lf 123154966773776) (lf 12416508069) (lf 12416508069)) (node (lf 48933166948361) (lf 8855337970971087274030) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040911047) (lf 76974940848136) (lf 16040911047) (lf 16040911047))) (node (node (lf 96216999387275) (lf 3244397) (lf 134151559610406) (lf 96216999387275)) (node (lf 8781505959233624260750) (lf 123155503644696) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16309182611) (lf 972862740790706184) (lf 16309182611) (lf 16309182611)) (node (lf 62129856700463) (lf 9003074032256896827400) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 30238247673875) (lf 1134996726496591896) (lf 135253084520516) (lf 30238247673875)) (node (lf 135802102669479) (lf 11543363628) (lf 135802102669479) (lf 135802102669479)) (node (lf 15101272217) (lf 738675561106538518) (lf 15101272217) (lf 15101272217)) (node (lf 2023543) (lf 90169483231246) (lf 2023543) (lf 2023543)))) (node (node (node (lf 2483101701) (lf 3277077) (lf 9003056024455457079316) (lf 2483101701)) (node (lf 999886538786652302) (lf 1008905283517022260) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 17181425848) (lf 8265060166213724373022) (lf 17181425848) (lf 17181425848)) (node (lf 1876131) (lf 1130537660042870852) (lf 1876131) (lf 1876131))) (node (node (lf 110511187435657) (lf 3211591) (lf 1044943972181000224) (lf 110511187435657)) (node (lf 1400875) (lf 7527046280379342618640) (lf 1400875) (lf 1400875)) (node (lf 972888033719779464) (lf 918833285265195060) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1080992019110461640) (lf 6051207670890045292552) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 18143082831881) (lf 3187075) (lf 14496235568) (lf 18143082831881)) (node (lf 16308953267) (lf 6715398552731947221016) (lf 16308953267) (lf 16308953267)) (node (lf 119311307415701) (lf 137998104920076) (lf 119311307415701) (lf 119311307415701)) (node (lf 62129856946281) (lf 1098955282677235724) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10268893319) (lf 12215148598) (lf 129756868477016) (lf 10268893319)) (node (lf 3825639449) (lf 112162266251316) (lf 3825639449) (lf 3825639449)) (node (lf 1827037) (lf 108862053597216) (lf 1827037) (lf 1827037)) (node (lf 1693418338862825560) (lf 8560117990604973473806) (lf 1693418338862825560) (lf 1693418338862825560)))) (node (node (node (lf 11074183301) (lf 3195173) (lf 8781397859094644441110) (lf 11074183301)) (node (lf 1400995) (lf 112163272900684) (lf 1400995) (lf 1400995)) (node (lf 97926681115941660810297348) (lf 783720898397323308) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7852630117) (lf 140750777180230) (lf 7852630117) (lf 7852630117))) (node (node (lf 42334217707533) (lf 3490127) (lf 140753863868448) (lf 42334217707533)) (node (lf 90673421238059478307651620) (lf 810727102998806544) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 12249124496039062568972) (lf 8265060179407863906358) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 68727060930637) (lf 140746615422984) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 9731948680) (lf 878285499884830736) (lf 140753461166128) (lf 9731948680)) (node (lf 101716973740181) (lf 9297978751853001097240) (lf 101716973740181) (lf 101716973740181)) (node (lf 14967054487) (lf 698139315632504846) (lf 14967054487) (lf 14967054487)) (node (lf 140753663541484) (lf 1153029266142167052) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 31338296188951) (lf 15033172035) (lf 17181818990) (lf 31338296188951)) (node (lf 516123) (lf 123158724870216) (lf 516123) (lf 516123)) (node (lf 6510321749) (lf 1130512369127571492) (lf 6510321749) (lf 6510321749)) (node (lf 141304224719037) (lf 8781623034677966864398) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 10134560903) (lf 3408175) (lf 11006148640) (lf 10134560903)) (node (lf 1368103) (lf 6641512492847125954576) (lf 1368103) (lf 1368103)) (node (lf 12027628456416746422278) (lf 8265060173910305767468) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 1892455) (lf 1044953871208480856) (lf 1892455) (lf 1892455))) (node (node (lf 918828891648401546) (lf 3514795) (lf 17181212708) (lf 918828891648401546)) (node (lf 61026184060943) (lf 1008885487811280912) (lf 61026184060943) (lf 61026184060943)) (node (lf 61028197556239) (lf 1135039055815114830) (lf 61028197556239) (lf 61028197556239)) (node (lf 139104396091565) (lf 7969876220142187741192) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 10182981059645083369476) (lf 10201096216) (lf 8781695115361749106744) (lf 10182981059645083369476)) (node (lf 9002857885867424645268) (lf 94568603549726) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1108007568218308758) (lf 698140415546802196) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 8389566517) (lf 1153055654421626892) (lf 8389566517) (lf 8389566517))) (node (node (lf 84628054252200188107210772) (lf 1134996726899245086) (lf 9076897090125446414440) (lf 84628054252200188107210772)) (node (lf 2056363) (lf 138553498501216) (lf 2056363) (lf 2056363)) (node (lf 6510338079) (lf 11141341222) (lf 6510338079) (lf 6510338079)) (node (lf 17249050849) (lf 81367081943060) (lf 17249050849) (lf 17249050849))))) (node (node (node (node (lf 1204359) (lf 3260681) (lf 107762072190996) (lf 1204359)) (node (lf 1302683) (lf 900815593925050414) (lf 1302683) (lf 1302683)) (node (lf 1564855) (lf 8264952079822667284510) (lf 1564855) (lf 1564855)) (node (lf 140752589668568) (lf 1107986671322202139) (lf 140752589668568) (lf 140752589668568))) (node (node (lf 9731907719) (lf 3359035) (lf 1044936275599491104) (lf 9731907719)) (node (lf 15637880999) (lf 6420178585559972954128) (lf 15637880999) (lf 15637880999)) (node (lf 12101460469257547055112) (lf 8265060175009817395246) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 15503777959) (lf 8707502788712033533960) (lf 15503777959) (lf 15503777959))) (node (node (lf 96217938911371) (lf 3285391) (lf 9076897053841562697766) (lf 96217938911371)) (node (lf 62125695672337) (lf 6641539518842936737816) (lf 62125695672337) (lf 62125695672337)) (node (lf 64327403610133) (lf 1107970729612066824) (lf 64327403610133) (lf 64327403610133)) (node (lf 7449927727) (lf 6789041407241773760524) (lf 7449927727) (lf 7449927727))) (node (node (lf 30238650327047) (lf 13087522846) (lf 8781623064364780814404) (lf 30238650327047)) (node (lf 135802505322663) (lf 138550008840236) (lf 135802505322663) (lf 135802505322663)) (node (lf 119311307448473) (lf 891797948437413910) (lf 119311307448473) (lf 119311307448473)) (node (lf 16577781943) (lf 8560036925811680657422) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 4630618117) (lf 3424537) (lf 1153055654958497812) (lf 4630618117)) (node (lf 18144022437905) (lf 900827140072210486) (lf 18144022437905) (lf 18144022437905)) (node (lf 614467) (lf 1008893184392675358) (lf 614467) (lf 614467)) (node (lf 1892515) (lf 140754334285892) (lf 1892515) (lf 1892515))) (node (node (lf 1138699) (lf 3342663) (lf 15838576672) (lf 1138699)) (node (lf 15772000427) (lf 8855211853688846254096) (lf 15772000427) (lf 15772000427)) (node (lf 1044953874296242312) (lf 954862082686828596) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 16040960235) (lf 82472499068936) (lf 16040960235) (lf 16040960235))) (node (node (lf 26939175837705) (lf 3416479) (lf 16375513136) (lf 26939175837705)) (node (lf 64324987412517) (lf 7822203197156533583896) (lf 64324987412517) (lf 64324987412517)) (node (lf 134704470204565) (lf 10403020812) (lf 134704470204565) (lf 134704470204565)) (node (lf 1657386792662171752) (lf 9002749775282748817420) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 12282159251) (lf 13422362691) (lf 17181638744) (lf 12282159251)) (node (lf 1515703) (lf 131953475846196) (lf 1515703) (lf 1515703)) (node (lf 1810587) (lf 118757658394656) (lf 1810587) (lf 1810587)) (node (lf 1693417238545760312) (lf 107761669537806) (lf 1693417238545760312) (lf 1693417238545760312)))) (node (node (node (lf 1105927) (lf 3326245) (lf 1071939182068629526) (lf 1105927)) (node (lf 55528894341157) (lf 131954482479182) (lf 55528894341157) (lf 55528894341157)) (node (lf 112713432342661) (lf 7527082324569524437036) (lf 112713432342661) (lf 112713432342661)) (node (lf 7852564517) (lf 15570526312) (lf 7852564517) (lf 7852564517))) (node (node (lf 9887797121270128132100) (lf 3391829) (lf 101166076067876) (lf 9887797121270128132100)) (node (lf 130303739125901) (lf 819734302253563920) (lf 130303739125901) (lf 130303739125901)) (node (lf 112713566560397) (lf 1135007169977630774) (lf 112713566560397) (lf 112713566560397)) (node (lf 68726792233005) (lf 91268592222216) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 10134659219) (lf 878288798419763216) (lf 1153029269094957112) (lf 10134659219)) (node (lf 103916265447589) (lf 8855337958876459368472) (lf 103916265447589) (lf 103916265447589)) (node (lf 16577618119) (lf 747682759824424974) (lf 16577618119) (lf 16577618119)) (node (lf 7986913395) (lf 129751768203276) (lf 7986913395) (lf 7986913395))) (node (node (lf 48932092846103) (lf 16107724912) (lf 8707908156658962727000) (lf 48932092846103)) (node (lf 1548467) (lf 116561923440716) (lf 1548467) (lf 1548467)) (node (lf 8389369941) (lf 1062939682415673380) (lf 8389369941) (lf 8389369941)) (node (lf 9445872513900345131228) (lf 8781695092272004923406) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 11208351879) (lf 3178801) (lf 91262686642208) (lf 11208351879)) (node (lf 10847144912193109418018) (lf 7822104113566684741648) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 15503794375) (lf 8855446056262632734764) (lf 15503794375) (lf 15503794375)) (node (lf 7047274535) (lf 140754334449752) (lf 7047274535) (lf 7047274535))) (node (node (lf 17043571204107) (lf 3260771) (lf 11140464678) (lf 17043571204107)) (node (lf 91277957943850287122169894) (lf 8855446040869469945872) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 12322920480632667160590) (lf 698136016694919176) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 130307497500845) (lf 7969885227341442498568) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 99516071190661) (lf 774708756306296856) (lf 9003083065844430651448) (lf 99516071190661)) (node (lf 65424767508519) (lf 109961766567966) (lf 65424767508519) (lf 65424767508519)) (node (lf 53332287332377) (lf 85222083657748) (lf 53332287332377) (lf 53332287332377)) (node (lf 139104664576213) (lf 82472901722126) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 119307280507029) (lf 878300894926897196) (lf 1153056760509939822) (lf 119307280507029)) (node (lf 4094074925) (lf 774706002561171486) (lf 4094074925) (lf 4094074925)) (node (lf 1843423) (lf 1098969578946330662) (lf 1843423) (lf 1843423)) (node (lf 3187075) (lf 1098959680723746836) (lf 3187075) (lf 3187075)))))))
set_option maxRecDepth 524288 in
private def p40088 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1dec57e5323812a215e42b931f9272206a988c68d26254be627184dd0e0219b41ac874b2622251c989931f264647643d78e7125f246f2441c92d11054cd635482812667486448253238f521e8c3fd9323262e46ea998c93710fd4c8e3d487a32376184c29593230ba54be698b852b25f2174a995d2fb26560252997c43d08f20254996c8b5265724dc40c532988421cba992c2bb0e5d4c7e27381590c7e18ec38084430e964c7c3fd872f080e108415d926305c6016c992932307f60d541df833b264f007c0128124a64b048408f8601047200bc0b283fb264739b4990c7a31ce14c7e34c874b0e5e4c7621082bb06194c6e39584071ae1238649a88e0a63344fc3d19140a62f110c257804f08e14c563d190c2a6271d2c39447698c961f0c3b485d2a623139c336844306b21d2c1f183f505c6094c988869524ea192a988d3111cd54bee21e92faa6231e8c73752fb916a11ea1acc66b0e961f4c381835909ce4bec3824933895a1ada405c93d101623bc305480d901a24ca987c5db0f914c3621d8454a61724dc45a5309848a2c22983cb7904822c22982c5bf0ba213b2981c24b04c94c060a08f5ca5ff01dc05e52fd827a050c7a14d03861a1cb2680d2fd1a06073468052fd83c207546bb476588021f2a296c68d0d6d0d6697e874b0cd61f4c382870306b20fac93a920f0f1d0d663e9874b0ff6185430984070cd614b427685cf0e5e49d4210926305760d62296c66b09c21d943c6878f0a5a174c1f6920e8ecb1f0c3b252fd8e9619ac3e987050e061fec20385e525f6186416f85c50b8e1cbc93a842124c60d663c7835907f54bee203872f24ea108493182bb0f1e0d9417152f98c261fea3b2c7650ba54bde15d80cb02454bd679881351f154bce3c487e2a5e3057c0c440f781ee005407d41b1884e06c2977c5e908b613b2976c219082a066c11552eb84321064087822c8eff1e143bf864aa5d3100c36f87ce89b7087c11c44d789ae16a426d52e78bc21b5c91052e5963208fc5c452e3848a090c58247e58bda1f9221cc71323ad06463e087e30fca1d8c335864a8317062c00b8190886f10e41ee8436a5c3016423648038022200c40052df8c1a4b763f792dba42a23b241fc935107d453e8a291290f5a453a8a5d2db224e1eac8a552db8f6a1ea489852d98cce11aa96bc65504c94b5609f813d211d4b4e1d38571065e14340c74337866e0fea968c32f07493f8e02c818c9fab3f548b191650f5245b27eacfd5236a1eb48e34fd58f6a1eac8de4fb79f6e3f8c7ed87b51f793ede7db8fd50f563ed27dbc7ad0f523eda967c44304a6016c01752cd8a1a174a965c4a325854b2633684e308e535c615d82e2923724dc48d4d6f9ae235bc2e952c78cea016c23748b191d622c2962c93910ad4b0e34892bea58314745ad485f82c20fea404c80910bd034611180d0a57f111424252b58d2e1a7c18752ad888a4ad2426c26b005d2056426860d102a23e2421d2ad10854af63878312a57713f495cc811109148ce2fa87130a061fbc46ad23311a94ade35f8728a56b1a7c24252b384aa0a52958c16503914abe0af81c8a55b2524476417b82f6060401752ab85760c4a954c5e90a854a9e94c860ca54b095434f8294a54714342a44829925a20a2950c409086923464a488d0906f247c41b4917925a245a94fc7630f194a762f284eca5371f043f248af927222b2006c00d000219643708455122e24b4457481190222352437c93f10dd4a6690f88eea52f22c4475885ca52b17b42795293880e495a948c1b304294a3e4568939120d4a3610f822302494a2e3df837f0f6d4a263bb84010f994a1e35f8704a50b248c3a152838d2a49d43d049478d2a1ca2445c9471292222a940c2bb061d49fe34786b6a4fb0aec37f826d05c949ee332878f0c761ada93cc62f0f41427e84f87af0f62427284fd09f0f66432293bd0a521961ed486852758c76190439452738c5e18c439452718bf248a2937c6950f4149b63a28923928e25244914929902224a2935c7ed24d3485449d52678bf2499638987e8a4c7101c2175261880e497e1e5842ea4bb0f1c906525b879e0e2a18bc3ad07de0c5a92cc25704b20fea92bc2bb05d1495643089371155494e3d387a52139494626485d2a49f1f0420787010fcd20c63d287a32191205e40b88910715204e4098830a49b09a420582e2a497048411d488d927e2232924c4470892174a923c469005d49160428484924b100c36c87431246249440b880b11a224f43e785a52421490e573810f15494906196838aa47f0f0c10a523d8306085a0d8c21f036208e291dc6650d6d48e63388470a46f215490cc93710c11cc638a8f908e5f1cbc31c87308257041490c412982520074095487d902a21f291ac7150f3a1faa47dc7130bf21e743f447ff8ffe23ec31652339256253a918c7ef245f0c044a78879925621e2916c715245717f43f752298e261fba43ac3011246252443a522782be00ba912c21f0475488e2868544a4431d0c3e78925243f24fc49e521d80ea049290dc949108548662fd82190e2610743f7822d242f2544425c8f7109548564a48946a42710bc1ef83a4a42316a4280520f878a4836202842ea417102c17252099ebe3d0c39c8f60a40f17cc30652058176085a308c4c709d5183e30885a50c1d480e36583f50ba5) (q (ReplayFast.packedGroup 6 0x4dee12682f305020444432882d925a20b29bcc017002607229bbc24d05023ca404b53758cfe01bc1415369849a05740e8837d05064d960d2886726b7247c41e4377810212121b9c37707be0dca84ec5e326c53fe68a18ff903d242728a1c1e703e63ff27a6d0d720fa0d24800479582be061a3c8c5e30b361862386c7950c661e42384c70d0c621c22492c5e70fe61872438c5e101ae4ba436f82db128624ac438423385720c0207dc0fb046612bc25880bb1e9a24927a2c67504e9249620484051e8a450c4929368a2871d6c3ac866d0d7e1c2c22d84e70f2a4d92492c9250276450a7a2c405081210b47a24925a6b609145f48bf7124a2e6a9b9c6bf0e554d6e5898b071636249618f871312494d1606280f0a6331d8c3c74f4d81f612bc25883590fee10b42028f459faa4c0411dc7630ce21e3a07dc233095e12c405980b9017608ec7a683bf26b64d1c2f286c701f618cc31786710f424c649a28f44a633050498c535b86b21fe422185ff0c32178c2f286c725924b9407d867126b608fc5c08b770db6035c7af535b960e0c7c9ad4f4d885e108421181291e9a4d8a9b8c42507453da631786310e553d362f286c701f619c49b88f691e994dc60998f639ec63f2a9b7c57d16294db6453890e9ed34db47b687b11ed14db63da87b31ee54c067b191c5236a1ecc8b24f658cfa19fc8854265849600f416a82649ec73d8c8dd87b122c53d8e3da87af22d508ee25784b1017608ec30f8423086a483c21783bf26da05049808f5b0f5e1ea47b18f650ce21d8c3c7926f0fa61fd49049368a6db44e489b935b0f5219c48a087630f1e49bc3e987f5127a4da29b3c76324dd3d1e0af818c9e8b3d1c7a287af1e914d969ad8141268b4c047ad87af1ec518869a28f2102823e9a11dc0bb0c4208ea9aecfa71f9a1cf47e5534b818a048a11dc233016602e405d823aa613031407a423b81e2187c11180c5047549ae3b18792927b44ec89e8737227108ce25784b1016602e405d8233080e4d2c9ae8423086a483c21782a3077e24f49b68b1724d64d9c9b282e508b60aec58a93090afa0c7489b526b8e6a0b8c17686c3057619b49359308a6db09145de936d26ce4d94172845b0576062c5f78bad0b0a05c418e9010a6db1cd417182ed0d860aec3368bad24d70c74935936b8e021fea935c7350e061f4c9ad493d880e108c21a936b0d9a4d9c17182b705764da437c87f524d609145d68bcb177a2fdc19684130f3a1ddc2008765127a24ec49f89491296227c3f685b107b549ae58b930916222c6c5858b0d0bb24a24209879d0bea49aa9b5c75526d32c641228bf4a6cf139c9b2c21f229e08ee301823aa6bb4d2c05d861ea6b309549abc69d05294d2e11984af096202cc05c80bb06b21fdc3fc935708b611742f2934726964b949b2935d26b14d9605380b902524bdc2109263053a0c3a9a5d34b0f1a1d8c7ea5357880e4d5c9b1c5ff0c314d863908b42a6bf1084955535da6b604ec39d8fcaa6b744fc89c87af226d4d6689e813b1f9d4d5e22185e30d8e4b2433a9350a6ab0fa417246c788864d52119c2330d7e1b1c05d840705ca0a8c21784370842108c9a1861ea6ab178c2f28472846708cc25783590176101c21a86218846187e971935686b318842db861e846712bc25880a7016602e405d8359080e4d541f4920f085e0a8c11953438ff21cba452c95307b622a445251d9871622564a68517926a225211cc79d23b108ce20382ed08864d0412b83f707ea0fa49a8845b09be117427282330ba6059c28b82390c961e4c97b8695268508ce0c582bb07ea0fbc2e0816b26b208cc39787330fea18ec34a878f26854d6615d92f70e6618ec34a879326854d562038359095e12c417282a326a94d5e58b823f170d4d56203842f08421ccc34a8fd4a6a718bc395535185ca0bb415e80f2a69f1e841d0856ea69b0e642b7534b878a1e529a4c4210e554d1e3008618a68b04ec0998f42a29f03140794947844603ca1acc74b0cda12bc25880b301720d643818947053a0a8c8a75343a63204ec7e58fc90f5e3f42992c0c50249453e3ed874b08564c948a75319a63244e28a7c2e301e60314186872e928f251c7ea514ba296453a9a0c257057a00ba997c067265d4cfe90783cb030d4cf63468728a6770dfc1415339884210ba98dc2ef0e594c4e010864aa6231a6439651f1887a11e28bad1f10f621ebc8ba51f1a3061ed48f852f9887a01cc23d45318f4e1e948b84359a67619b41ac874b0a624be43468933227e1e9489b52f98a624be489c45318a6218ec9894ee187c60fd41714531a5f24c4499c866d08864434298933d1dc114c6221866d221a14c433b9312a21b095434c864a8a631d2c1ac866d0e02139c26e84e325f24cec99c9311263614c498090bc9dc3443478080731dc144360328067221914c67838531217a471488887a5236a4cfc2a8906aa67f09340ea838701224ca61418f29a4322062298c443006200d40198f291ee6058c29887a5031211c42cc8f68a637110c98d86971cc2397c22185d30ff6101c30984bd26521cbc21782bb05c60fec02d835508e215141e58161030d4c6e325825326354ce63a5932926714cf634b9312a673101c21784e70e964ce299dd2f90e96251c989868d238d4ce6992933785460b8a56cd33715ba1dd456c53378eee) (ReplayFast.packedGroup 6 0x19c32690db280e0254018938b09ce4ee423754078c4e188c41088eb10d20a0417782f521e24dce3a49372a7fb019c01c940f01294ea6343825521d643a4033808927514e8e03386250c464fc49d180948faf43bc32c90e708864ff434887d6a7fb501c87453b78d1e4ff49db540780ce43bc32c90e70cae43cc326940721d6503c9da8000a81f189431193a2a80f110c04484ad0a6a11c402a8159151d49ae49c88fd0c5922760f0907686d3009407c409ba1da0da444e93e721d649ac87a809b21be0a7c86c824d00ca1a2429dc53b104223ac4348281280e0bbc34890db05ea4dcc8785403849a019499dc6892675026e9f390eb24d602663d690f480030264000809aa4d74f9c8758691088a500c86c80650a76206c49c88ad281e437c29e926aa823128c35b54038d0e50440319402a8234f9c875853b103624e4456940f8d22198c3d990f721e61d3c9eb86b70a32128c873940d887600e422b54078e92501aa05c7490d1a1cb2a00c749256d2276876889d06d14ea60f980991046229c45f9401052a4ea47a386b6a8031a4c21e847b0d0643c43a486bf050e1cb29f6c0d302b14f4622193ec913b43a4033889d21be0a7c86c824d0d1650049fd828106f24f449f893b70d1e43dc3a793cf280d4f4603393d1012950263a4872ca803019c9eac43d2741227603393db21d64fc404a8823114e22fc44e93d321b1227603393db21d64fc404a882111d6221c44e8823114e22fc40d8939115a10f433182550d2650041bc829505de436c190832705921cd449990e708aa133c38386bf27a9500634993f1087a198c7a3893321ce115c22a8519099e500487a87a721e643dc3e99405a75a1c0aa00c6931e8e4fc4a0081db0aba413aa00c43d0cc624cc87384570a3243dc9eb90f30ef60ee29ebc7630fa61e327a3c74f21ed0da687690ef27ae4f9c875836921b20194a0090df0a76206c49c88ad280a4b0c25190e7087600e422b84552756147429e851909a243cc80190f51e7a0d9c1c38051209e07f47a35407a1e20bd486d453d887614f229dc4451bb6376404c809503ba07a401880392716413c80190e70946199c238846f0a1a14ec26f85670ba55016032824d1036208449c88eb115a21a414186290d1243d496184a321ce14f601c84572756147429e90f306ce400aa00d3e721d601940f98099104223ac43480650f5a43dc87a940106fa500e2b5904ea8030934141827d0d0a0bbc878874d0e5d0da61b48687853e437a1b4d0ef06d24f9c87581f30d22022495f84a30d66439c01c809b1036208449c88eb110e22b421d8686a63f0b0c1fd526ba1ce1f5e25184848fab4c7c45646c980724eaa29ec03908ae4eac28c90f30cca49aa1b4c37927ce43ac0f982550d2211143d687b321ee43d487983a1073a0e7c3328763209e192c0318099103224dc41c81a50ec6376c6ec815d200614f42af85650ba61b241fd83690fae1e3a29ec53d0faa1e329ffc24d0d120e1c14153e78d2211142538484a7b3089c83b53d7a1da43a49f390ed00ce4fc404a882111d621a49eb837927f643649ff868321e24f6487b53ff80ce43b49fed3f126554fb602c93eca7f709343458282a7af019c9f880951046229c45f843d270e4f5c87a46878d26095486d829505de0c9c19087350db61adc343845521cd4fe628c853708ae439a9fbc1a10022089405f810b025a3e5a9ebd0f727ae4fd434190f10e9a49d29fac43d08f54fc60188039006a4fc29f9c099012a073c018803927e3400c873853727df110c33393ed895a11c2994c24d03b60df49948098a7d707b483b53e98a6e4bc29f3d0e921d64f6c86f93e7053e43629f3d0eb21d2019c9da93d101314f96475886905024f8e17a93e1a1e24f7e3a690f6a7bb0bcc14053db80ce10f40f987ad0f66026487b90f521e6208c3b188a7117e4f4c86c93d708f61a0c87893d98e9a0a1c39753d7887a49bc9ead0f10d0611ea9e9c43d0d1611ea9e8c68b087a4e8a9dbd0e921d6019c87a93cb116a24dc40c93b6a79f1a2c126843d24de1904395847b05de22f49e18280a79b014497853cb887a4e1a9e4c013004619c429a8470a78f14dc0c453c58a720d9c0c653c391d621a29e0c48b08761aa439a873721e24e849c7c24d05064e3c140837921ea0bbc9dfc69524de190439553bd8c821cca2abc5570aa2174a004d30b1209001e04190d9010a43a4345807d1f2e0004003800905e64eee14093a1a74221aa9dcc03921ce12b4875848727664ede04c93b583de41da9d9d0770286436a9d8c2f505014ebe38293ad8c821e329d5c43b0cba146c22b53a985160a1c25b84bd0d0f436c76c8487094612b487490eb087a019c0f9868721e21a0c9d3d07702864e9604c93a390464e8645388bf08f54e7e1a281748d0f3b6487581f300ce436c1858f970272026441188a7117e3b64033843d21d611ec34390f50f421d8c2bac7b321e515ce2b985c10ae94e7604392aca73714342b853998a3a115a9cbc43b00e2122c9c388bb03494e560eb9076a72719c429a9316a473110c91c539183aa41da9c7c38726f94e363da87af21be0d9c879538b806e00cc79e5389887a11ec0d188bba6b622ea9c3c68708f54e1604b83ab91d620821d4c3a907ce0eaa9c1c049029a4c229c0c069044e068a9bfc78d06661c329bec24d26e9))) (q (ReplayFast.packedGroup 6 0x53479e832706520bd4169939521e10a5607090d900e6437c827868b26d2400a085c08905550386876810b21d60384033881e8217001c8768491103d036e7cb90db21da437c0038487091a4fc409c81db21ce02442218667103624e44138835021611c496c8055099e3cf406080da81c3436c87690df052a157487a80e11e8f1994a1640e1a1da437c00382a11db2123487380e103ce400c29ec53727a1038622190ed000e121c34982a11db24fc435b853d08e24b6402a84cf1e7a04fc048881b1272209c87b874f21de0b4c070489f9292227c1ed453d8a7a437a40fc2a11db11a1e41e891f103d14f629a942c852b436c87682a1209e43b4349825521be001c2438ed9091a4fc40ed90e70886199c4998735073a024440d8821103224e44758937106a221c41c810b08e24f4402a8f3d0a7a0de414a82ef1e8e4f4c192453da09e400c0ae90df1db2076c0d2410b8a3214dc29a900321e6026e0ae939e800f43b404d80070d0e02047cb807b1db20214827808721b2017c86d93b921d6077409c810b00020e1c40d882121ea24e447588ad10d24e9431186850a7a43c487393df08ed4ee686d813927e620844758869274a1a249bbc55921e91a1e042807b010e3b6402f80811f2e436486f904f03b60df408590da88ef1a44343410b849a04e417980011e5209f2003c09b21da042c1548006873f0e7c98b90e6800f43b404d8ed908ee4364874868b26ee436c03e8f9700be04e49d28861126e20640038094a76f43c435d90eea74b09349ee53779db2413c9c8847721d24364345843d00be11ec45a89371032436c76c91f1873a0002312c225025114ee33386650a76439a23bc29f021743a4085807921b21a2c86f8077209e10f402f86248217437c874805f1db24ee408590eb03e611dc86c9433209e01f47cb93b721d21a2c76c843d00be4e9223bced900fe3e5c9db90e91db24ee408590eb27b6437a085d0df00be042c041807d21b23e5c9f893eb0d164dda085d3f121be017c82784770216436223bc1db2879042e86f904f03b64fc421e805f0026007c03f8f9720ee04dc049881b021624e44568477031118ae33186bf0e921c1a23bc39f27f1068e34184f923e1042e801815d00fe3e5c02f8819126e20e441188a7117e206c49c8801087a11ec0d184770c56042c00853b9836e4ee29bbd37705e6436aa19c43d28654ee69dc90e8a86b108c11a53b9a09e3b6486f843d00be50e49dc9434a873413c76c90df00be50e486c807f1db2072c000881d125a21447cb9077044e091aa1ec0971e5212c2a1cc68b26514ee603f93b889630df49fd409ba1da026c76c854b096150de10493cf809602f2258c4b101363b6487682a921d250dc86f843d025e0a8486c90db049a01cc3459439017a1abc35a93cb21ea11ec45e88eb10d24fec140837905ea4f3c878543b8ec61e82a1cc0491e7a050483b5437a1d250dc8279077025e436c0a0813b1e7a3e5c06281b3024950de86f8071087a0a84a1ad0d928670934345837d27420a0a258c09b1db243b4258854b888a1a4425584848a8f151c2dc854aa79701cc9e55431822e00baa17c40705c512c604d8ed921da0aa4258542ba0064f560e69076a7a70b4c87748b9888611c2258d0e9117212c29cac74921dd22e615090d921be01cc9ca904f20ee07c487593d5105b4cec2ae90f4896312c49e94113822620b445c44b18c9a437c15090d921b650ac35784b3096202ec05c90eb21ce255c4aa86590cba1eb487790f321ea1d8c32586bf0d8643c417a8a75283f108418753d3a1d2507c9e9542d8f4e43ca9e9cf3d21be10f415090d900e650ac25984b10d6643ac87387b30f5a43cc87b90f5285a22ac49b88b527a550b601f845508ae134428c93d721dd50ae54780b5161d02663478098a8534c2c23d541fa83e43a2a11c7a721e9507e150941f2846413aa13c281064e4cc69988860a84743643458073049a437c86d9423096643ac3d687b321ea43cc3b193d527f60a041bc82f5284b49bc87853d58d1601cc9ea5423a1be508c10190eb0f5a1ecc87a90f30d1e1d8c0dc87a0a847436c86c8a7b029a3e5c1798b39084210bca10c3e10619507e86c868b00e6437c21e862586fa1892a0ec41f07460f7c21753b3926e20e204dd3b30135506e1be82828fbb110c02a87dca83313e4391439f8a6e14e41cf90e6a81f0d9c29c879286c3503c9c4435786c20d5c1fd53cba7964f0c99dc24d2675505e35d86e0a82b0d9c0c55413825e049aa08c15d0349503e1129324a80f14442e953fd8c7a18fc0175387887a0e1c9c393fb27874f0c45e53b99f2e4ede09b9076a7471114331805509461f76273846e8faf139426f85d28d0f199ca08455f8abe174a313c68b087a0de4312d3a127f514ee29090f2873b050c83b409ba1da0e7404d4453837208521cfc65d21e50e7631386230fae4e8c9f390eb073e0e7487a93a327ce43ac14f87ad21bd0e7631187d727464f9c8758627073a0e7e86c80650a750e7634387d727464f9c87581f300023d1c40d8939115a095432687d727461a442228ddb1bb21adc25190e70072197487987630c961b0c22987a1073a0e7c1fd44538c9a18943ee878f0f1a102c28c8709099e114a9d1c62321d2019c9db93a2a7534adc87853a3a1d21f5c32693a3275243649fe90e70886) (q (ReplayFast.packedGroup 6 0x111400384871bb637641c390f5105643ac24b81dd21ce199c23b873521b6026c009808108e211bc7cb85e902720bcc41085650abd208626f84dd1e7a4e2c877809105a6208419288eb110d213e435862d114e240a416c6910a5f121c95f4005800a436a085c52f0ba50016876800f0d2211140038487105a43d408590eb000a20d6922904e800b026412680650d120a0c433891f107a218449b88190009042e04c824d00ca20b487a86890506003c2ad904f272243b49f88861126e206404c8065021520b6007809900ca09342b5904f105643ac04d80811f2e0bcc13e886110ce24dc48f8819107a02640328005801e077404d80811f2e04e40488005034920ae2ac800e813343b40078691088a001c243809921b1207e391862d123a24e447e453b80de4da2242c5e90a890a5622280db80f6121204dc00f000e121c96190ec8133021c242400f81323b6400782a921d9003e874800f01323b6403c90d90d1601d47cb8077209e017c21e90ed21be12c443588a7117e036c87582950135036e007807921b201dc8278013004643a4003848721da122487386670a7611c204dc00f01323b6403b904f21be436c03a8f9721da026c873809f01464e4c0d390f320060dcc1a281d1273e29da04dc00f01323b6403c90d900ee413c86f90e90d1601d47cb805f087a43b4258886b114e22fc04d90f508fa13e48788f47000e121c87693df0d6d026e007805f21d2026476c8077209e01e486c84b110d6229c49080751f2e0bcc34590ed01b6198c35890ef013613e435d87390e45036e00780991db2017c8748077209e01e486c84b110d6229c4908863127223f403a8f9705e61a2c1268021004610f4003848721da1adc06d875d0ec643cc32e862d21ee1d343a793b681b71cd432586b928324f8204cc00f00be43a400390ed0922123487590e727e2069c80180990cee1a4c346868f21b243c487a824d21b60bd40708281209e218403e89371f2e206409c881e813343a4003848d21ce1244875800f21da069c80193f100be026414f90db21b21a2c06d90f501c2413c03e8f9702724e9443089371032207e44e809081b7003c02f800721d21244875848d21ce43b424386670d6e026486d829f21b21a2c011801308e214ac23785e9279243cc010843d01b643da1cec9391229042e1ce809081b7093439a84cf0cce376c3a6874f21e243bc17a86bb0cae0a044318939122a23f4370862d05a61d7479e864b09be15549014099800e43a424890eb001e017c085808300fe036c827400fa1d2001c876800f013243ac24882a91db115d649b882a813343b4154809887730b4c32c84d1282d026686d800721da3b64033848d27e2439c0d39003013219dc349868d21b243c412682f50502218449b881920ee050c0f0809081c3019c0e7815d01c1026676c90db073a436c76c90ed000e121c24690e70cce0a7c86c868b049a1adc0d3900327e2019c83b81e101310926998832481c30e1c9b293fa813302449f28820801f43a400790ed000e43ac24490e70cce121c22184911db2013c23890df0772437c87590ed0132038486c90eb000e122487390ed0cce121c86d868b00e6093435b82491f2e0bcc1408861126e21fc9dc4249800e121c87690eb0912439c33386b721be400c0f590db09223b6402780e121b215d405e812f103e41dc442891f10a6161c1244575800e121c87690eb0912439c33386b70e6a038486c84911db2013c86d868b00e602d483b857502823cf49f080c50d1601cc12682f50502218449b887f06460b240784575a1b61cd49f1853d849a509a29dc68b00e64da480183b98a7e15d2007c00f21d1069e333853c813749cc878400fa1da026c33290f3001e437c2ae9422813703840858ed9001e080c86c90db0d1601cc126843d000e121c876809b1f2e0bcc140886b10c2229c49b88bf10fe069c9ca86b7052b1a3487884f908f9069e0978135017a012479e409b81c2042c76c800f0406436486f90db000e121c8768ddb1bb2026c0af804b286e069c430893710fe207c35b863d0c7e00bc06685570a6643dc30a85a2834f01cc416409b81c2042c76c800f0406436486f90db00e6001c24390ed2006157487a837f2676218449b884f10fe226c04d812f103e41dc35b81e30c761a341dc90f10f4e0cf417a90f721e61e3c19387d30e7243ba04dc0bd002a012479e8125044a41dc0f18141048d003e070810b1db2436486f90db0d1601cc21e8007090e43b4827837d0962218c4308867127224dc48f88ad106a226c41e82950c9a199c332866321ce43cc877809b200650dc097853b1f2e4f649bd800f034d4f4616984d101b914ee0a690771e7a075c01f84d107721dec22c409b8cca43cc33390e703a214ec021809a852b038486c807321be436c82784b110ce247c41e8861126e21fc43588a7117e042c76c868b087a001c24390ed052a0ea49b4847d200608240259437025e4f447cb82f309f24e5429690f0a7a30df4003848721da207c35b90770c7a18fc34681d721e2069417a815b28622cda14ac0e121b201cc86f90db209e12c4430893710fe001c24390ed0d1e1adc14a8f9705e64ee69ca939f827641da9cac735064d0a5682790df01c2042c76c8007090e43b486c90db00e612c4430893710fe1a3c35b881f286e0a5240fc735025e) (ReplayFast.packedGroup 6 0x1c004c0050f6a0d848754007800e413ca1590db001e012c8278007039643a40028ddb1bb20024243848f09161a9435390eb21ce110c9c9853721e64c5c23685a30f621e8c31786310cda133c2ff85e521be43d4877829d0a9e43642e9907709be1c6c79e4009a09e43a4002800921b24e1c87a847b0c9a1944329828d21e6439c875853f0ec64e343c9447ba1d200149c390f50cfa10f423d88bd11d6243441c4009801e002445d48618a725052004c00521d219f43da90eb10c2002431380050f621eac06d90f321ea43dc877853908e1218644290e88fbb4d5c86f46b98cda1f72313c00f000a194432990f32726439a003d0e9001e001400390eb091e1ed43d487af21be43d4879829d0ec643643138456800f001c874800f000a376c6ec8209051a22d4243848b0d4e439c22193930a6e4c5c97090f30b4618bc318866d099e1ae42f287b10f4617fc877904f21be43d42a785d320ee137c79e829d21b2436c38dc0050cfa10f4169814111fa218c43588611272229c49b8915117e21fc370847d064a1c6c177873321e123f6002937d06f223f245ac007051a43a445a90d91216437c487904f270e43d47cb8937120a436c41cc0050cfa11e435490f10e6a1a549c788392667229c4354f97800a19f497d490f801e0824025800502be4f1444d490b800a19f421e87ab21ea157482793a126d122d600788b511770a7486f48b5800e0a3400290e90cfa1ec43d590f321ea43dc29c8885117a23ac486847121de036c86d46b980964bc21cfc4c909e10c9e1c883fa851b003c002864d0ca60e7a003c00521d2400c146938921b20c9c24787a90f5e43d4879876308ae0014247867d087a0de41cc904f000e22ec23d4457800a49bc87890db049a19f421e82f527750c9e9c490d9051a43a400290eb08ae121c24590e70d4e436c002800f272643cc3d190f520061574827815d064e0de435c4327800a19f447e886110ce24dc48f887f107a22d4801815d121604bc193490b801e013c10680bd00ea4e047cb48fd849a0a0445ac2ef05ea43c4456c695277a49ba35cd36526f9115e875938921b2400c87486b9209e001433e843d270e436c87a845721e6194423c90f10d2a20e4453886b271e1cd44854839800a19f423bc90f08ed115e9c390f502ba001433e800f27261d8c87386530086115c1bc942508f3093441c4457800a194c9c390f50cfa10f49be847910c64f0449c90ef115a19ac87b84570a324f5a35cd00321d6001435c889a90730bd439d933490034ccc35446b9801e436c875824d000a19f421e939321ce194c021847b116e22f449c88eb11fa22b448684570d52146439e90f721de1ae433587d30eba1e3223cc24d000a19f421e800f120e241449c8937100220e443088b500220684142847902120bbc9fb80751f2d4e261469357853a003a96fc0cd024d0a36146882aa1db1ed487546258bea4b7a146d0df000a43a4007828d0916439c9c990ec851b0a3482790df000a0d862ae84a0851b437c80190e9001e189486c80792006057400290e90cfa0d8483b828d1f2e089c9c4428d801e400c86f862521b2436c12a815d000a19f421e8b0f095e02e41464625800a19f421e800f270e4da43d890f510c621ac8798939114e4e4c456890f21ce194c02193c108ae43bc28c847121ed0a368738653051a189487a9357061643c439d890b8d5250a4482462587024e5a146c0050ca60de414682871216247c41e86250341242e002867d121611de23b86a886c3003c05d80b52006057400290e90cfa436c9ca836120ee064c6ec8f970276089ca1a8aa4a72b41dc79e8141151d4e069c0907691bf24fc46f52458876194c9cc482ba48a43aa367c24d05f60a0235cc0050876194c22a862d0d52133c35c87350d9e43bc335882aa6f710ec22b4283849a0a0a9b4c24d0cfe506a76cc13101290e86041825507424d5a007c00f21b511c633593d6801f4da476c800f000a1a84157800526ee11c4874937b0d3e4e4600287af287643ca9bdd37b00094916922800488e3001424d843d0cfa019c23d93b508e14dee1cb93778f5243d29b6c03503d2025a9b4c005001e49163da90dea3e309349d850ed8f6243ca7a3c7a321e5248633f93a4923b194c33c873b0d51003e00790ea913b04fc04a489ba1e615743d190f4910b0014410c67d27e912863d590f488ef001439a873d0e764ea487742058d82174a007c00f209e156c00286a1056a003c82782051db243a425084b908ee164444e900300b24bc223bc06708ed12860338005092619f421e8205094211ec45a893710322274801907702860254018803927d2439a250c00509260814587400f9db24e4476c8063000a003c24388210942439c21d86530072025c40d88231272229c456890f08aa133c9bb80050942439c32984870cf61aa43d187350e7a1cec87b90f321de43c4429c66b106b1afc415c7d30e05208600784871db2018c00290e9087a19f49d3455f90464db4354400f9db2001435082af0abe003a2b2d36d1045157e0318477800a10f433e8493274d11c60028493116a24dc40c91f081b71cf4354409b8faa025a007d39d21d1001e0ae81d303490016876800f0d2211140038487000a036c76c4005a1da003c3488445000e121c002883481333ca40484005800a026403290ed001e)))) (q (q (ReplayFast.packedGroup 6 0x3af2829c06300ca019c82953a98cc2450a9d3ca7d14ea043c53853a180c204e4048539f83ce43dc42b8000a44f01f491353998d160a029cbd143027e4c8a9cac07f20054e460628158a71f00dc09f9323269d4e3630184daa713400c18581c502594b5696a8000a70f02041465381807207cc04d93aa9267014c0ac41a18a4224ca084c8192766486440d824d21ea0df40ae862904fa04240d042618682098296bc67525ad4df63019224a6ef0b240ab80f6a6eb0fec9b4c76706754d96028818ea6af0154236534f8caa450a99ac67500b611ca996c41f24b94bee33e8493006e4bce32a855ea5d700e404b52e18c8218c43c952d98caa19e439d90eb22853b6601980611db14b5e02d88b88abf157c04a52c98aa615342e9417582ea099a3f1c5370fc54b1e330851c9227016448951f18d0a47c2947c343251d4ab604292c2a54b1984986528f8cbe099a93bc32f074d13d6348837682eb13d40ba524f812a3ca4140409380c2068c9968092a497080c97f5245883e483a901d30d251e1aa28a1c03d059e4c0a87bc0430682099a87ac06f06fa0a0a879c5b70ae143c60c19222a1df06b40b550ed8842483a875d2c5120e1aa22e0c5c10c3143a602286610a3a0d04873c8b31012099a86fc0730d1647c228ec51d26f5436e24a909ea1b301ac179867f0a7924ae346892aa13f1984981929726f542760ca87fca0ef101c21783e905d1152e03d854a89eb20dc42d44ef89de16ec27a504f8df21d52801c30b1f2f1a64959410b8a66042a0d0c15d03a206827a3c3c1085d3d1620f84308227182c41288ee80db01b40d182f702253cf6161864a9bb705ac0174dd98a7e11ca6ebc2f71595252631c8702927f108c21a493986ce150249bc421086524d62f284ea926719749bd492d8cce11ba495c74d0d6d24862f284ed123f170c30c49158c0208da01dc15d0076030440149138a7e48e2488c4c901a1243e6ea8dd70ba50c5e2128316921723fc3298043120e22bc9bd490380d62482480c67f050123fe32986a891fb4cc413e48f78cda11ba47ad2730a5923ae3fc843691d3180491248e78d1a4ada084c1091005239634e934e88f319fc23c4871880621c246ec7c52405236e84f927691af018449043b98e720ee2258c073096114c63d18530919f092c96b48cd83da450a464c7c125e523163338932845b086411642638496098a130c24b04c1099e125826688b310ec22c422f843208ba115c219045508a610c8228850b0934142427d849a09f2140c24d050109fe126827e915310a4925447d887a11f222ac49508a922664548898906722a4419486191ee2182061c8f70185230e47b88f4917b23dc46b48a791ee233a420c8f71081222645388889047229c411450b91d6142a403c8eb100d22ee47588bc8d7b24ac35e40479256011a45ac92b1199228e49588c4905f24ac41748a1926a230a447c935111d221649f8884904b24fc4124805927e201244dc93f119116d64a485b491232524448480f923e203a428c92d10a1209e49c88268ffb24dc3fe46bd92261af2442c9110d7918b6481862c90ff2404316486b91fe18b22dac8e50b69218647485b4904b239c2da450b91ba142a407c8db0a150f6e45183da900b22841ed40c3904a030a023c80f008d004640280108ffb1ff40084807900e0042429c7d30cd64eba0d1c06d034520f62c7909c907301cc9fd4377888a0dda415c2531e89099632d82648fcb1f043f247e78bf64baa3f1c44325c11f8621092628fbf110c96447dd88864b620b5c22102d50b1e12b82c6899b111c266427584a609d2236c44308d911ce22184728d971f1436547b18f821f8a38dc7c10fc11a963e087de8677096419d4237843e08da11ec21f047908d610f82348a5f1f043f3446f888611ba235c44308d5128604392a488f7110c96340db8bda493a004c3ef07d20e92003c79d1519001600290e9000e01cc86c800f01b60a7400444578a1a15b2004c00921bd001606d80050ab643aa176c7350e51001606d80050f5215ac87a40db801e115c03c904f01b601c4874869f257e001423d90df001e413c06d807121d212a487640db88f6003c22b8079000e036c34f852e85cf0b9c1f082ec88f7003c14e845688ef129495f4457a09e436422b806f000e001433f824d001e128424384a521ce194c23d90db08f24dd4878886b0d2e229c23b447ba09e436422b806f000e11ec8758379070e43d434d93908c4f1a6c95f44a180de001c23d90eb001e01ec95f80050d364dda23dc00f00de001c0028559041a43d423d87a321e64f54430900288f7003c03780070ab243d41c3820d000a4df4433891f107a06940ad815d2006012c9e28f4688af001486f90ed209e436486f800500de001c2ac84a081b7036c4154455808649121b0c02501e1036e0078007000a189c2ac90f50cf60d8487880db21b211e486d4361895201ec146c697257d036e254807b2559001e007800521d2001c06d848f091643ac87393931135036e00390e9001e001414690df01b643ac3d487af21ea43cc14e83990ec6115c86c40dba1b6001c14690df121e400c313800521d219f421e800f06c243d43d190f721e64e4c873804308f6436423c92fb21e224dc455890508aa036c35484cf21de1cd4429454f8d7e1c0a23dc28d0fb90d862ae8006851b) (q (ReplayFast.packedGroup 6 0xae42fe87150fde253c43c8ce5060150f62fb9339174a106418d82b90e2a1fbc4a78879287a0c02a6cc3c1267148b620c922ca9af100c5ed487d821e1406180887d0a015356210925ca9a71fdc94d54d18bc21f3aa62c3670f1d52963ce832d114a1fb21a5c2cb069551461ca8083255d48be18d945096c32d845bf8303083a53145c994a517b610243fb93e317a6513c5d2927105720c6c087922ea94b531420194a51296487c9f994cf907a2f52a65d215294b48a45e95449880a10ca920c40527c52d865ec8b7f0bfa0c0ca6287f906b223ac2bc83af299617542f385e3299e0eec5e1924116c251245ad5241875e10740cd8b9317b61e7420194a52481533e5da818b0e1a2c3c5ed8bd50eee53360b8903ea9972dfca6287f9295953263dd93e90fd9531e90b822ea57b03f495e54c3a9860c02a62cb0f04822f5a1edc51707b5530e425887aa7ab178c9ea54c1850e0c3aa5fc32d082e1ddc1d9879d069a1ee41c4825b0d4209dc15654bd82da15e410b54bb8fea10daa5cc5d70afa1822a5bc3c7086d52d62fa93daa96715f429254b185720c6c16d54af8bc24ba226cc4c309b152b62ff861ca9571c4c2fc9284a95323842924807900e21faa53c6f30dce192a181c30316fd3d1e20f8f46a94b224c28b8891243e253449787cf0fd61ef4366870f0d421d4aa51c3bf085d5286476949fa42a52762fa93dca9371e743dd544b881e512aa4cc5e50c3152460749490a92f4854914c5fb083a48a2a4ac6930d6d524e38a87eea923038c017548f84d20aaaa46c0b52479522e1978370a913170c2785487816a085aa42c66d1171520e2fe93dca7a7177c3dd93d30f9952062e484f0a8ff03b40ac547d8986134aa3dc32d22ed51e613b8388a2ef10048bb54778a2e211aa3ac59706b1512e2f3944aa8e719c423754718f3a1fb49f487b8a8df178c2ce9362a8db046c186544b8fe6512aa30c93b251151762fd810f045d45de1a7888f12821f3244bc3cb014608521a3c3a105650c0e181945d080e51b41819461085e107c1f483e70e6a10dc3fd85fd083a225c5e1879d0fda253428b9129176a0ecc196834707121a8413b82b3016a2a3a894c2691f2a1d063e982e4868f101ca30946d0fc210dc39a842f07d2107c5e18ba50e2a17f420e879d0fda253c4948741129a203428b894b07ce225c3de87b90af21dbc7ca8bb5068e45ec9df91769f2b09a41b7434784320cb41c583890326089c1788215100a02d415380a3068e0b8c9a58f948e831d0436682e504d209b45da83b3225a24ac894546d8796225aa35c40727c551a6286856ea8c3225c9eb94690606225ca3083c1078e2f0ca338bdaa8d31fd45ec546197b65184203842f083e2f0ca33c5fd27ba252c90f8bd70bb64a245da54638e423332a30c407085e107c5e18bdb080e10bc1f385fd27ba252c90f946128c551960c1876f06e1518e5ea818304d20db2a30c407085e0fa43ba85df0f921b34a2fc26905c951761218bd6a8b72f64a2cc3cb11d50c0e44b93d7112e0f2c3fc8bd90fc217f420e8303289e1fba181d4590e2a0c0aa2cc7e117490c0e3fb830317b54d0e261850086070c0c9a19453816a05629a1c94f10f2252c90f841d080e514c5478103063a0c0415b842f05d20f9c36694568607252c90f87e1080e10bc1f3841f28b22f4407689511096253c43c85fd083a2a3c5e18103063a08bc181837d268644b2a2bc7cf0f96177c3b7877728ad514e1e89453151d51662f086d725121f243b7877528af2f545da818306e1515603f802ea8a70c740818300a8a31c54942544f8e2a1c4c649544d8c664eba659c7750eee32ca44bc897161d512e37b929aa8931dd4a1a5447928a51164618608a86b1e749f593dca4b74f743ba894b243e4c3a44bc241080e50d492d889717ad50fe1da879d27ba1dd42c293ea912f1fe421a93e3083e23ac2fe841d174a2f0c0cd9241112e212ca1f5241875e0f145da879d2481510e37c943981da0ba292dd25b01da2f645eb85e5083a17f4a1c815501fa1fbc4a58951243e212c117819b178617fc41e92450c3a2f545da87f717b651062ef9288a4b72f445eb8bd9287217f420e87ef129625344a8921f0a2e212ca208437085e1fdc20f8bdb1786178436b819b076a1e7492d87cea88310741d794410fee2f6c2f086d725121f3c5da83cf248a2f0c0cd879d071551062fe841d086a4f8c20f8ba51786066ca1fc22f287b043c5e954398e262f4a672c10f19c94a1694287eea86b08fc5475433a57214020d8c601036150c620493e2a7b310a49ec542d883a1fb4a15d217045950a646a84faa84f17e4a12c4c327f1508e39087eea83718e435b541992964fee90f9288a7e34fc45f553f98fde235428053f7a6aa10ba9f9c5df0eea1f328ffc79d23fd4fc63908baea7d71eec9f4c80d1299229e4538950a7cb21844a853e3884210d29f0c42106254f7e2fc93dd882e4f6e3ce87eca7ab17fc9ea53d9823a23a29ebc3cb086d4f562c7861a91b30474189487d90fa23629e9c80d12814f2636f8bf8a78b02d40a753c18d360a529ddc8a712894ee626685d2a76f0b8c15f8702a76b016447b53b18cd61e3c9d7c6410e0548361dd920ca0a7107411787ed1dbb064c3cb83a69d7b0a1c1864eb9883e0f042194071a0a63af403980711d713af68298edd00de) (ReplayFast.packedGroup 6 0x361fa83eb0dc20c4c177951507c60ba4111821f001a209c01888870e72099467e804f009a34ec6a38d2f0cb20c94981839da58a2202132c73905a60c94440839d258a0ee413289fd00b6013c68349fd9a1a01346e948878ba216fc6a58d1b05a6013c2798e3109a202ac55b400d87ea0fac370830f06260bbca8a8031001a351c4fe865b260621644418887064a1ce4733488787ea0faca838312801b0fd41f586e1061e0c4ca8a83e305d2174411085bf0446087c96784f3001a209e0978124801b015c1118221259e0bbc018821f001a209c39c8c5518d60b4c1928881110e0e741d583b90122360c0e581cf03ce367470a8d3d872a4de2635cd3b091a34f262ac7390446088496780951036207445788831add209e6a58e3105a613441378287052e317c63583b31c3500361118221259e002c62a800d0002206c40e88af104e220c6e28d4b27a238c26e2c7391adf0c941698d3b0cb2542c986400d80c6019c1118221259e087c0e58d6f001a07246e283951b0a079c70b4dc580c6003414b8dc50ab6079c0f98d8a801b1ce435d8d2b001a36726e2c7390d7634e470a800d85a613440064d6f9b1a079c14b8e1a98ab019c2438d3d1ade31547254d3d890e315469e4d6f8e720b4c1928881073a0ee47118c558d3e0dda4fec0310ba2171c2df85cd1a8e34bc6f1813f0e7227f41928881110e0e741d583b91ba601646bd8d4525aa0244243806718a93516110821f0396079c0e78dd11b2e0e540e446e1aa421b840024cff8bee539262ac377121d27f633b869f0d2637546ee80670c9e124c2af45658aca0252370c6e118aa0f8c1fa82e92a2a54846b787391a8e088c10f826510b2220c6e289fd025a33fa4fec6e12a42315409f8d470446087c09683e307ea0ba446ec14f150d1b8662a83e307ea0ba4a8a95211ade351c2df85c70ba2173446e80311a5e33f432d930310aa48643708d330e3f01948f846e18d761ce4697865b00624c0c42c89170dc24b144838855276650446a28693053e542c69c8d2f0496006400d83e307e201643338d2706da192c1a0875d13fa313c38f87fea82319e435484990926126c69d8d3d1a8601642ad84a11a4e34ac1bc8ddf80c6073ca084c5587c60fd417495152a4235bc6a38c551a5e196c02787390d7600c46ef930298ab16fc2e89515009e13cc1f183f505d254846b787390d76351c62a865b04ca377e42c89172a161b826e2c2f7026a0c9262ac04f0446087c6e984d118aa0bdc05581231ab935be6a38de31a9600c4132885d0756377c02780591a3636342e885c70b7e1734111821f1b8a4e840968d6e9b8b07846e24ddf9a9617442df84f31bbe38c2a90c5bf0ba2088c11092cf09e60f8c1fa82e91a7e54241118221259e389aa84c2d31bbf13445ca4d479bbe54246a34ddf859e0b4c6ef551faa3e0bdc1798dfcaa3f17442e385bf0b9a357c17a8d6eaa3b088c10f812caa2b381c731951505a634faa8dc0b90d6a12e2a8cc223043e04b494682ef025e493aa8bcf29012954561f183f505d25452a85d50b1a7d545611082232a2726844d2802eaa23129425182aeaa1f02e4157550d80ce0252875d0eb119d542e2688e26aa130b446975507825e4a32a82c223043e00049d0812f024a3492464c5eb081a2322372c6e50de2192aa81c66d0cd61502a80c7c50d8a174aa7fc25704aa0c320e1c1bd038600baa7ec6f50bda14342c8845b0d561504308877ea9f714342c88542a9f30daca6954f785820c4aa7ac443088e13aaa79c5d909b153c62fa949d25b6182aa74c2b9020e53a2a77c4270c06071426d54ed8c7618bc3c941b38c0606cc11b54eb8c0606cc26d54e98632106c39092308383109c0e0823491f3090c082822d1086183a419c83311f11aae355847f0969539e2e485c30ae1539611682dd9086182a16cc2dd07a20b62a71d18f1e0e12348d254e18d821332a6fc09f02ad531e20e94c6a9bb4dfc1b6546d87c20f74144946ca9a719cc13a431585120aaa188c31507d20c42974c5d9288e4ba20a8c0d302a152fe37a84eaa96b0a1c1d45467850e5196004830ea8c706dc10a4ced8e420c02668c5ff0b2e186264ac5e526c52d863bb877b19d90c0e1818b7f16c23254668545b8bce534a669c5db251133465c983cb19a2516c5ec94bb19a610145da4cd387963d1c21783e7176a2f5ca6b8bdb178617dc2ed93dd1296487c9f987cd28ca2f52438c2b9063221c2668d45b083a2f5ca33944f0bee0ffc10c8cd3192e0ae47a394a519a1334ea2783cb29763d1c20e85f707fe086466994b5294a252c4a682b9111a145c40694bf1931334e6698c870bb64a2449d921528c648aaa6dc51502d5519e2fb833d07960f7c1ee840917b6176c20e946725122f0c49d92150fda1e5ca6d545788121fdc75c543d88124a6a666c4090fee10d264acb6116fe0c0c5c993d729ba325466687f71296487ca1e86d908060f2c21783e728ad50f6a278c99063650f2a27c3cb26713336a2783c10bfa48a49ee8ccca89f537499c944f245552a6a548940a9bb0f7c1ee83fd081210141e58bdb0db22ed43bb841d0bfa1f2c49d92150fda4f743cb8bc329b706e41d3522b883a48aaa1ec5fd083a0ae438a87ef129e21e4180810f19d1325664a83cb08121cd4672c7fb086d32565c983cb267250f464a84190636))) (q (ReplayFast.packedGroup 6 0x2396096814e91bb019c995405d9a7e1a841108223043e2394967805d097215961818dba80bb17442df82230442239496784ed001a19bc1298565088a00bc02e86bf11b901764728e071a261b2402e822304424b3c72d8e671c4e1cec68648e59c0e344c364805d11ca354c002934f25b2346c42e83ab1a0e399a472c067271e00122b2ce071a261cd43648d3f11ca15946a9851f8a3e00126a9c6a10ba2171c2df85cd121e4e3c96c806500c2018c7258df51ace367c80183950569347e711851f1ba51596364822104464b3c71380331c8219f4033856491cb01744728e5a9a374e3c96c806500c239e46fd88271ad923967038d131a7e1b2439a88e5000a1a840068e071a2634fc68d87590e6a1b2422285d1044216fc1118253259e00bc27680571a1a38c46c186791a3e1aa43288e350fa619bc137826b0f1e19043854d1f806624341d58d529a1b11140198d1f121a0eac6868d5389e6156c6d04d1f923a23fc33d85591d19346e39a86c911ca1114019822104461afc3a586971a0e206c1d588af121a37b4129866f259e34343258e3d11fe068433d8e6b0ec639ba686c2210446094c01780571b0d341e0198ed9012a0194031855b1b32209c6ac48e5859e4d3c9c7885900c2018c441832505de156ca8e8d588acb159447f46c9827e34fa28fc06725f511560398478872f030409a806d89f201b202ece07001a0fd411083e3044601741cb8cfd1a1a19b496782e31a0e4b6468d86bf0f5e347469087d30e961c12225c697256d0e6602c8794872f381c2bc800d07ea08841f182230f6a1ebc3d4844b259e0b8c22a83991a9e38746f3938f25b201940308e891bfe35cc1cb900288ab354c6f5938f25b201940308e8d1c06209c6ba4399844608849678443073211c46aa8ded271e4b640328e048733088c11092cf0a7e11547108d551bda0e6428f934e88ab14fc3b1822304424b3c33683e307e21f4c3c7836d08aa1cd43a586c911ca347c1ccc221043e072c0ee81e91aee0e640e44d1fa5aa34fa472c67907562434354865500091b266a58de31b1a4d3c0f4851e88ab19b4221822104461c143848645248d112e2df85cd1c2a38d471e84551c7101762bc800d08961ed43d787a900ba16fc2e68d0b1a3a348468f84558cd611c43b187d3298a150a02ec00d1c0e1ea43d787b50af200e4364805d115622bc90c930b120e247422a88ff0e6a36946be8d9d11ca39326becd7d0d2e1a6c7464da580ca0a0418e809488ab381c00687b50d9201744578907123a1ea43d7844b0af216fc2e686770cfa19fc6d285412a06150c4728d7d08aa3a347478e1b0ec61f4ca6248e58b8e17347288df50ec623926d2c00d1b4e37446be84558e963a4c2b584548d9300e43d487af0ca6206c1d588af121a4dec48e85191b4e369433b867d0cfe374422286c90e963a4c7028e908d9300e4329937b0a32374422286c89b4b0eac486891d0072194c40d88af26f614646d38819261623fc6ce87351b4a37426d3ce8d1d1e11c47444da58d2e1afc22283ab121a247440c9219103622bc32986c900ca4c6c1404d9d80ce4fd26bec5790b8e17341118d7d1c0615c47468d5327123b646ba4d7d8ad64adc6a58d9d1b4911566d48d9d1aa9017601c8653089611549bd93ab0a32017469c92d503de36c202ed3fd027e4b5404a81cb00ba01946ff94151af901769fe813f012a019c96a81dd039608841118255052e369c6c2805d2765369e10f8da6a7fb349c6a783670316072c0fe809700c634aa6d3d45103160d9c6d353d180ae063a9d9c445005d20d601c81f325aa5412364c0390d924c349bd84cf0a3220d495b8e88906b19ac7028e8d106a3a4a702c66b0ec611c47478e051caf1afc8864dd19ca2395c2388e4c9b8b095412982ae927308842df85cd031224e40c34d9d83ba4b526b7c3970f41351e3e983f507c6214c386827105c531ae0f9809698ab0d244d849fd8442088c9fe49198c721c2a46ec26b0e0d220633187490d6d00360068e0690af215c048400d801a398a279c063039e0242006c3e307ea0ba4a8a800d1a2634fc169804f09e636cc0a080ab150d13ce2df85d1009e13cca84400d801a34fa132c68b2a310036006813f05a60224a8a83e307ea0ba4132950b1cbe016c39e8005269e2164441832505de547446e42658ba216fc278813f05a602241f183f505d2099228fc85d07564b52132c159156d0036169800d2a2a00c41f183f505d20fc4132825b0cb6220428f8067272e12347138e6b00b20dd46c38349171d147e440868d027e0b4c044803107c60fd41748919090e2a1c0a993870a3e1d3472b49198cb6450c42e83ab10b220a409f82d3272e3b6400580dd2a1635a472084a3270d147e2df83e30a5e196c8a1885d11620b4c01883f505d2393428f85d10b7e23142798e2309a211643ba8c788a3f393412d83e30b7e0fc42e68e45092e388c02c83751b0a15141a4851f18c5220632d914310b220a409f82d30062220406e800b272e121c332892b1ce5221e72084911cb5220632d80312a160164440848709464e5c0338e409103133c32d914310ba0eac3ee85351b0e396c0f492d5274212446b493871c81099616983e307ea0ba41108223000a4b3c2df85d109e609923eac7d50129209e111821f061604b2370c91911624c32132d50b1729) (q (ReplayFast.packedGroup 6 0x38544a380f70062015402982c91ba6195487542498cfa019c48e8e051209000e0888221043e092412a8e070006357472586790e76378c48e8653120e243445783ab26f60254000851900be018c0e58d9f03920e5470b81e7279a36126f1ce630442088c711844300aa00bc710805f25e53576033867d265501b616480f8800709547318221044600c40018039006e378c710806d1aba01fc01784431c4d38862e885c70b7e1734111890f1c42388a6f1c2231c6238846f14d5d844635947108d5c849309247034e2189ce0b8407c42499bee044473380651cc6088c39d91f108f20924434865305920eac04a80311c3b03e470ac4e71c4d34ee00683f507d601fc18780891a7504460888e411cbe38540198d3e9c2b003433e849300be33f49954e05a6164fd2701c653261937fe6ae81a31bc536a627c932e822300340438081010a017c0098cfd1c0e36a46b484870112398c72f8d1b0936368469f8df7290a396c01980c105e614dc0888d87103213ca6d4c05f010e34ae04280811ad2368469f8df71a5600cc06082f31b5134ae0008ed91a5537ee95387ce9be34a643e74397872e37c26f6c6190ff534d602c8d349a5b09045f44d2b9a5a07546954deb8372084a6e8d28d1b7f05340064db3802601240064d0b8442088c6854db18442088c3218645005d05d632f834902e936a6088881883b70bcc0ed837d27423ca413e4da5a46e4c0a6cec3f507c6088c07980f700a60b923fec05101e118a6110822304aa021c01745758cc201149919302833b17442df822301ee03c402a84ea822309342ba9219050209f40888629033a1ff26ccc9fd257d35f62fe822c9ab7004c0964d598c9e1aa26aac07f0259351e7038e6723e237da69dc21f02b204a269ac221278d34962fe9483242e4bb2124c2f5049247c2684c11b0e5933f669d800d19fa34d409e81331a1201d46b04cfd8286050409d8cfd00ea349269dc00d1b5a34b409a813f1ab601d46824d338e76294202ecd3300ba122c24a8e449a67388c716848f1c55017602e8e469a1718d431b802e830b13e4511405d891239da006c05d030a00341508e5e801b01740c2825504ca389c3298d3f001a342c35f85d10b7e13b470383f504420f8c111829d05320b8c690800522864b144838d33005e111431a8e410e0e122c33e873511fd34ce0028e1907c60fc40258d8706da0d045c74d0b80ba061412a82651c0e342c14e82991a7e389c7338e5f1c32001496c84950916396c72085590f5639ba690cd3f059e0012685c18505420172364c6bf2815099611082230886013c017426187ea0fac6be418580ba088411182611c8211140c28253009a00ba0c2c6c91a7e381c9468d69026a0612130cd3f1c0e09840a08dba84c3099413048578a9214844e9426580ba08841118dbb0d924b3c713821f04c91b2669f805d1c0e0fd411083e304460b8c00282cf0156544a132c2a70172397c245830284c34a340c2cdf71a7e017470383f504420f8c1f58223061a35a4179896712ca00bc02682e3000a0b3c558405d9c0e0fd41f58223043e06146898e410d920994733805d061e37dc09682f502a635a427c8aca80bb344c0c28e4100ce348470386c91a7e017472f8221044609546858005059e0a7c70c826110ae00bc2218e27091a356242bc0671a6601642468e2684c338646c38d9d10ae0982699c2cf012a4e5c40d8661258a389c1308da49a17017414d8e5e84cb34cc00686bf00ba061472f87490d1a1cb46898e4100ce34841fa83eb1a160c341328df69a17003402e8e5f07ea0f8c685829b05c5342e3a486630c56342c9824d3380ba397c00684870a59348611082231a1a4b3c6ba4d1d8d1a500268bc3c9055514b633187490a59342e221868d0442088c12a802f08be1ada0c2c05d1cbe34cc14f882d030920d672d84971c4d061600681850e9e39ca0c2ce071a161b2496184a7259634cc0c28d551c4220d400081f303da36fa41ac81b258a38f49d4829b1bd9061668592c3094e17442df92cb09da088c11084451a66095401780311c0e00342e68d171a7234ec6a18835103622bc9d58d4f0fa6351c9d881850a85345e68592c3094e4b2c6998e071c4e386472d883510364b149d4829b0009342e96184a70ba216fc96584ed001a34cc1fa83e31a16345c6cc8d210f66347414d87d31b4f0b8c3844d8b860636ca6c0cd8b03e636026ccc74f1a4134ce6898d3f1a6620b46cc4da580b2361a6cecd8703ce386204cc065013247c26ccce070d9234cc0068663088a17441fa822107c616fc1118d9909da367435f87490e0e0b8c129884c9b3b00cc6fb8065012a206490c91f11ccd36669658d3380ba397a1cbcd331bfa37d41cb8d5e9afb0c3ca8e4d75806600e469d4d7387c60fac2174d6da40e525c4764d598cc24e5a6a9c66328361c1a697d23723e1343601b80331a5d258e02b94f880bb344c1f183f50446088402e8d1b259e0b8c68684871c0e087c24d84930d92396c69f938b000a390412582cf269e4e1c42a885d02a635a42ad83ab12c62a7406080611b4242749d04d0d80ba08841118d0d259e346e68984991c4d343602e8e071a260884111849b0932124c3648e271cb634fc9c58e67000a3904221873b059e4d3c42c885d11060eac19282f51bee09542ad802f1b420164683c4f31b0d) (ReplayFast.packedGroup 6 0x29c006462387e20f8c1f582a9085d14b6731822301e20b840028e2702a622dc42a43f18006344a0a9c0450cc24c0a049c22301e201b637c80f28007398c1fa822107d6088c04480030126381c036848707e214b412a8693106a399c41684430d7200bc67e807f0626054c31182f71ad120d624388808a5b398c001806d090e14b403683f1110e37dc7038e6705ea398c03683f11cce0fd41f5830f090e000c044882d0d72069c0068cfd00be188c0a9807d1a8e21a41d58835006600d469348359a0e3682311c21f02522b2c6b484f91c810fc670380930006398c1fa83eb088a18a4311800d010a020418688d72a3e37dc044815307d60fd41868cfd07e220d41d18ac51b420df470c48358112054c67e82a51dc2348455846239c0e188c09781391ad20204946462380da121c22280930c52381c1fa822107d6088c3118081270e37dc733802f061e1f5617a89a88c47398c22280930c52000c1fa83eb061a235c03684871cc61ae400187d5255a188a3eac0391c4d188e22280930c52381c6fb8e67013204466d081d51b7501b6088806d1c8114fe1fa83eb1a0501b629f80930006398c22286292746242c3ea928d025e20d471384450c52088c110802f04a601b401c8095103622bca8c8623261a133c07c82c90aea0012036c06d1be520d60328df68fab111404986290faa01940308d5e8fab0fac22280930c520fd41868e07121636c429f80031cc64e8c3489409106901b61118dcd0faa01b42ba490b8a7e000c73193a3088a024c3148e0707ea0fac02f8081061a20d446bc69126e520d668f8e271a8e00e4a8b47d59b9a37cc01b87d5254914fe0888e070126003467e805f004639043148d2a8223024c0018221022200cc01a88351aea343469381a7054a350c69c853f031e0dac46b453f800620d40888033006a349c6ba81a71a8634341528d390a7e235e3d98d4e906b044401b80051cc6024c088803904460b8470e4111906a04440338e0711ae242c68f809510324c2c6b481a31ccd242e10f807f264a04bc033809510324c2c733868327e9235e03383f507d6087c187890b025204bc46b490b9ad2242c6fb483580061a3468d43978e0203c2130c0232625044673180031a3a019c67e809510324c2c90c8e07000634ec08882610c461a0c6a59397053637fa130d32f1cce13e46b4411188ea0e5ca8f9398812f4c3494b930280db133c03640939c0e004c006805300a201540188003022209846a288351ac20a7c6b380671a7a243c0f38093012e35dc40c930b1bfd024e7188d650272024a487c013001a01440188d8d121e355c3418da89a7b386c6b186831a7935de41081e7270a21726b3ce231b0a37546b38e170cc204e49cf4d61800609840098223043e04b414f8d5d87c64ce26a2c00304c21a4c68dd4011cc5098668d81111cc6000c68e8013001a01546f98df5091a00c46fe82610d06357c69ec1391b51346e0888e63000620d468e82770062004c1308d691217019413b813911af025440c88b7a432351a41ac013001a0154416ce27091a3902088c013001a000c08893e700a201547138d8700aa20d40328053006220b440d88af000a4b1c72d482da6da396a413c1e92581208633090f684932a2c0b88a6e8223000c009800d022237dc02880530492015414f8e271b0e001470c90e91cb5092600993e68223004c41680038112398c0888003090e1ae468d8e5e8007000c72f400f84a6014c0174003822202247318223000600c401c8037001d000e00181110492208441384450c520154713482180be021c41042498006092445b805f1043020470388211bed22de12488279bee0194703867f2a3220866b481392a2e235a124c003088a0444043862900a220840978827027209249468d56904f04bc043928d1ac204dc6d64249904e04bc222862900a6021c3298e671a7a19e439d8907121a242c96283ab0492025c94688b6904f021c4138e071a3f04e46b4490f9afe04e46ab48218222000c222862900a2361c00184450c52044402880530ca6208404380891cc6347c40d88af258a243c69e8827000a4ddc4674d3d9cce24747034d1f888a18a402880530ca6208404380950002078445b88271cce24746d648b780c235a2410c013043e241c48688af258a0eac9bd80950002018c0e582491aee34f42ad8d80849335140b88266800704440448e63043e000c7038249006200e401b80351042139c45b4821844603e41708dd31af619b435c84730a6e12f2007ce1501f20b8400742498112398c11188211a3e04bc07980f1121e0b2417088b30492003a68fcd5d1c81243e267890e916f12e46c548219cc61afc00988b71a3e133c0758821115e243e7018e14916f014c00985d10b8e16fc2e682c901d2208496288cf121e35740a18daa9043360c40d88b7012a050c4108db69b07088c10f806700ca01846fa8d670616048a68fc05300a2015410f80f7025e347c40d80950002019c03280630396388c6c28dd51bea367c329939f1a7a385a68fce63258a38146c18d1f1ba61cd432a82670e0e0d243358e349c0b4b144578e630ca64dec28c8d5d1b0a37540d082671c9a0cf40b8866b00021e4c38383ab0ec61cd44868e510cf623fa124c809119d000e08880031c0e04bc72082491ccd378e009928c849319f4731873b0492))))) (q (q (q (ReplayFast.packedGroup 6 0xfea874c41d1ba13a3e02581889be717b437a852e900f43a4608427b975a37cc747427984f609e440352fb80fa0722448c94b24690be6209921511220be444f52f58d264aca979c055268933b620d810719d94b5620d83018e2a0c02967c42324494b1e2f484ea83eb02240fa52c18c06071411e4e1b8e2e386a95ec69d0f414aee211925c8a4b16b446f8524a54b1e741c652a18a2a15ba946d34b0026453a894c5f927f137ce2058df3078a10bc1e2840b07ce0fa48948436a4b71fd437b93550861491e3e0840b1b9a0b942df83650a5d48d62099234a48711cc99a805505c548be31e86430e5109c62058271200543a60958ca49bff1fd437b87529be743a421083c519ca43a421183e9081604bc13482e5086e1d3c15a8dff1be63e2a8bac2ad0e9e10da6ffc0751bfd39ae20e85fd1cd648aa8b9c48b1df91bce20e86f2a1d30f14874406d80da0b8a8a4c4db00fa48926eecddd05c541fe83f8f8505f642528a3c077039145163ce8d68a1ef0fbc17150e9881610ba86dc0490179427e34787a0a13b1a9c3a24ce1991e33846158ed988323b62801c04905c51bce15d830d250203f438786f31af93e5e211920e9f2b45248a28737228d3cf615a82ad1e5301e49ac4ee180f23e5a76ec04b06e53b6638a8cad0de7485c91542738de609ca75ec19b07153a4e2fe92ec9d230fbc1ba4e8f973635d45f44e8d8e5e425217cc2f90fd53a2637c82e69cf3103489447e58dea1f9273bc6f905c939ce2fc94229cdf06dc24085729cd7485c1154e679a863b741154e1d84b2387272dd22b257a35f2728c5b7291138ae1f3836c9beb1f1415f83fa85fb0e0c17e4cad8bfa37d2439ce2b1959204e0a3881310e5393624991649c9709a415642f987b20be41c44e47883208b2722c5990429388e0908e229c831dd42c293d29b6752bc9dd8db29c7348940628dd89ba717a46e94db78d6a36da71ac45b09dd36ce2f086df1b6538c601481249c5b070c26d435b88160fbc1ad82e29c57040c6244e2787de0f841b74e23823e00ba710c5e117c13876198802e9b6317a422d8db10a81386e3f384192985386626384c9058d385e02a84be9c2b496479e83fa9c0f51dc1c64e05a5ea423a6ffd2f7269649326fec33307f537de2218445096937d6081822c85d70bac1ba4dcd881637326f9cdf3194a04146084df38206041c61f4ddd857a049a6ecc4db244a01f40934dd580aa11ca6e9c45b09d5374608285fb045937361728dbf86aa0fea6dbc28701760aca6d9c0d709b10b6e36f82da9b6317242754da98dae5342175c3ef05d50b6e06b82da84e7102c1398da185760b92392c7250e4e192a084c06f0211367e20d922e9b33105ca384827892e209a0edc06503b5356633f8d5891f317cc47c4c6b80ca31aa6c6c5d72965362e2fa925a9b0f011486d4d8580ca4ca26c1c41b292514b611f852c906b20d472f4d8180fe37426bbc11b29bd35d62fc94e889e700d42794d698bfa50b26b3c40b1f293596022909e8a3b010c28e4d6380d64e92285c4410a15203e220880e818708740614d438bfa350a6b0c0452549357e03993988343010c0d04d57884623a2391c4f90e721a0c17b86bb0e4522a68ba87a30f561ea48b944dd843e22a21aec66f09b905861ae81608acb19c42b24629888a18a26a7c40928b520ae02d882a9a97108ca754d478bb218326a2c47b0d720b8a6a1c41d0fd934fe20681830f120dc269ec28726e134ee2f286169a7317d43054d2b85161c9c9404d2791da182a690c3e907ba0b9268fc5f70c1a1894476870f24364d7c07e822c9a3b1fd49504d1b8c021fe430e4d0d8c16341e96d87ec921f109475e490ba44a0c0a480c3ef07be517a46bc30f06260314a2a48b78e021f92271c2690569137602982e104e90e3e26e84e30ba50e361c783d5071922062fd92bb045105860b0936890030194480456580b23762007c2210446003a29fc66b280914b61208a9687e32004140403b80fa04b2001c0030076344a049c3cb0555017603a8dbe8077398c01d805d0126027c2438db3001a27f435c92bf1c82389c2448e5a8127017410f80b90ac90176049800d1b66398c45b805d090e251c273822301e20b242678e27012e0012049c0a700bb00ec02e800d00f6171c2e680770add01766d9803b1cc6088c07888b70d720b2404989fd00be01ec03c800507e20174346852c87e3088c07882c9128e133c04b8e268127398c6d986b9116e0fc404980bd0a7e111431483cb055914fe4a38e63044603c416484cf116e00ec02e88811bba38b404bc661012d024e6d989471cc6088c07886ed0592024c02f807900ea14fc29643f19cc636cc0498947044603c437f86b680770fc401d807b095236cc6cc482d81da1c0a311c0bd041a0ab201dc0031a26188c4168e63043e00ec00686b90aca20d6720848b1c4d00ee72080751ad220b43118e0707d601e41fa8075061a01dc02f8db31cc6088c10f803b11ae027c67e86b901e203cc45b8e270592133c41a403b887a398c2458e271bee368433693170d72093448185371a7e218c01d8d8691af027c443d243158d188e3118e5e905b188c1f884af1b66397c44380b9105922de11188b6905b398c111882d116f0b840784887905a121c05c8881844603cc26780f10592389c41ac653000a025e0228096905b) (q (ReplayFast.packedGroup 6 0x29eaaedc5d91521576624c918c95d32ba453d55c98892191c31e87a10ad946c617a95c8a3371124323863d0f4215da8c3d187233612348d855d784ae0b9277fc48b1dfd461e2498499230d57562ed85d714d14dc62c4857b14fd4c269b89308aba71b3400150ef8a2a43baae8c58717a1573e2c38ba4ab9b0b441678f5ea75b19ac9d6870aab97194c22a55c98d0a14f2ae3c6671171571694c87ccab87107c21084a085d717642eb8bde80b7016c175452d8c3e14b4302861f150914b62968a6eab831764a7855bfa9e22a32686c5f51a19566e97e959b211d56f62f684eaab770e842b6451f9d9a42f428f90b2ab4f094cad355b98952055aadbc0eb005d56d631b86450e1543be19890ee923318bc48c55b3a11e04e476655b18bb617645f255af8bb6176457955ad802a004c09155ab8bb6175c5f955a98172055aad3c2550555569607c8158ab47468c8da84931e095686336846a9bab19b46ea54dd88165372acfcf8b2b3e3cc26edc2070402376aacfc1311d995676421822a85bb17dc16e822a9b7f035c5c0435f86be36fa175c40b00aa0164175559b9e6204fc76655998bb6176461d55978b0e2b1aacac07b02ad392e1e48e4aa10f0bdc1799086ab2704e478255918c7618bc3c6558f8b1615f45944d1784d2345aac6c60d108608b2ac5c41919fd14ee342853a95d315fc5744e5ba42a486c15d84251cb5562600f8013031d561e05a8156ab0b17ac3bf87b0ab073af4196955d112556066c192691b5155fe1c5889524690bfe38a85fd04320cb420b831b2aba0ae44a5884510ee1fc4115838705fd55f693487ce99c31dbc670557b865a5572ab1c4152ac5208694b882099f319cc3c74cc5998a33e46644cc58eee3312ab8c3bf078a0ceaaa4d5492ae2192aabcc66f04e955ceab992faa5fb4bf474b81411dc94db600a936caaef080426d5575802a004c0925573804a007c091557184c200a4091556f855a0aac05d86b6aadb1dac19d55598bf2041caac556b84322e1a2d8c5b128c1530e0d594c2a84b17e43899424aad31ddc6cc5449878a5122716c6031c59559e04192b0995b106c65652b9a5724d0aa3bc6032735440e2129476998b1dd4662484f85f6440a13fc24d109e09faab2c65f260516c620082f9a42a0be42d893dcaabf50ec3b194508ed31a6c3b455218c5e5482749d55f1d25558e42385171d7955861e594baaabf211caadc5172ab5557615c83ff1009556e3ce8ebd865a0ec475e55598e424d0aaabc62f0cde4c129dec63b277933860b6834e90e7487c6d4433f99c221cc8a28c4885af21bc402833f05ad555694386bf26a5554e939854e916f103c45b5551852e0b8aa9ec26b2a79553e20783faaa9b080c26d554b85c61afc3378702aa93009c0108122aa8f009400f8126aa8b16949fd554387620e2aaa0c6310f1d54fe2f485d309be152267cc77b19f11d9e3b3878eaa7b03bc171476d8eda145419d553b850e1094379511b850e109494040e19e2240c488d91dd235e038483955398f860ce41fd55378c7e19143945535804a005c0795533804a03caa98d21b242a396aa97c4072a0d45de3be85df02e245daa96c70f0fd154ae3fd946aa947107ca5153f98b5216949fc42f9865a0be23a9c6b50ea554a60b88beeaa4f10046d4552584d602bc15a552384a6095415655218c621ccaa8fc94d0a2e0e2c0c9938caa3b09ac07782e6aa331c4c6525517809203ca92fc42324bd545619a83a6aa27108ca85c40708690be63ce82f8aa131e74a845493855a524c1595509882e0ecc19682190bfa350c6b494a5129a03f415b851728f20c32a83c421294510c620f83bf08615416348864aa9f30f7c1d354e9a42a360a960c42725810d86028836126c953963b194ed0f41537e2118d1c862f0a1c18b5465884a0a1c1df94df109625446a1922b0f2e1c3ca3254df877e10742fe8ceb045603f40c994c5a98a243aa68c0fd061953161f78d3ca9870cd469e54b3877e10daa4bc3e1085d484e14384232425524e02694d2a9130cd41fd5477a436485473383ef1cb551c633482e6a8b722341a64e5b883a396aa2ac32d129625344468517101a0d3c1c581d30f755146317878ea85b453c171542b82ca0ceaa11c6650f1d5056013801901e5504607b8f38a817108468e540980260622a02c37100ae0dbaa00c313061e01fc99253fd803a004c07a53e78052006c07853d38bfa107411553cd881a1e246bec5eb0a5d33ae20e8d7c84f70f1413d4b6d96da16342c28cea96db2db42c08b5ca5ff4de497f427b84f64f1e2029338a77711fc25e53b381fa08d29d8c30f06220b0490e53ab8e1e03f418853a58b2214349d1c45b25514e7e3358704a733095c12a830ea71f48ac20e85fd28554e2e3378704a7130a2c188531f8f8a4c7a9c2c50d0b2217a422d8540a6ef18e43825373a42a4dcc387922aa6e7105410c921b242a35f41c280fd113e0adc1894385882e17f46a18385045537f63e18dfca6e301440298372a59b17a4966536d8026049a9aacee51f4e04c47a1532f8ec649e43c6532b8a1a15242a285910d714ca628a85d2a647064c13b83a2a637211c41f81f69ccf17f420e921b242a399a280c41b020e1c842fc84c30a01386e15c8e1aa62f178436b87d0a627100c9f9530d92a21fc2982c2ad056a01e49594e199c32) (ReplayFast.packedGroup 6 0x256b0f8d152c5e02544348197092622ea0cbd62f2c46094c7278197088619d43e285cf07f217142de8e431cda1da49904197ac46393c04a9219120a58bcb0e8197093238a20cbc67f0d521cd40328e091c8611e46ac8e690896399204ac0652c5e025424384931c12240c8f880c39cd2390c9c38d6a812b588c3e187c12c6258bc7178e09110a24341d581970072030c04a81431b8d065e032962f1c5e3824482930b23e220041778e33032e4be471241978f8a3922061d6232c5e38bc7048065110a24341d5889d120e22bc482961d10020bc48f889030cfe0a0c1bc8413049a0ebc3d187af1c7610ec01c8e03281a068497580950ee2050c3ff84c5018625443f540c39082030c0fb819710052216b0e806523e219fc141837910020bbc6ac86a90e6a394c3d18e3b007210ec400831d05e201948f8867f0506093404a881b075622bc7018885281938ee3e18e3b24de38ca729c72f1d1522163b8887f098a22144484e4f8f861f04b184e2f9c1201948f88e692c5e38bc03296230f861f0434a8e4f1ca6227473896251ab21e8cb1a963706ba33e46a856378f861f0467c8e86ac6b19d43e287c106ca09a47438d5109ce1c2ab12d62f2c46393cb128904ac6738e4acd4e53ac4a2062727ce2f0d2a1a5c3e187c11ca61e8c727963186ca33e26acc73d1ab158beb1182a51cc1531e2fe94c6947f1e7451f55058f8a1f0c22295048137026ca06562d8d220aca64bc713192d4bae24c92eaac57124c24c8e249a4738fc2468d22a13f1f0c84f56299cba125471456279c86122c7145625a6164be2b11c3e507da10bab10c76f0d9a1f22b0fc3ed05460f942174e498d2e1cca717c7c50f86094c22186750c9509fe17a86bb04fd22ee45d92f89a333924717848d1a31587632986511c6d586e3458d63246f48dc0a948ff881223fa1f8c07307e158660a9839d0645585e1689302ac2b00742664dfb80d60bcc1f84b038ce21ff2579c6d71bf52bc65798b030dbe2bc2579c6db0db22bca1f8c67f07e14c362fe841b0fce1c84425930cac271c543124e1b821e386ab08c4030db237eab07c4db06055836300842309b54c6e0cd92ed07624c6ab05c0390cb24deab01d603235d582603982f523e24cc69988322ac0746fc23a9602ac0f01d405e489d8066227204ac06501294be634592f88dc3134401f86e1077158168b0848922b9580e8cc8489235d58061a19194abff00148b583492029577e3898b6a96e717dc30692db1a852dbe2ff946896bf2dbc5b9857b16bd576e2fa8d06a9a317a42a05409803e502294bc0ed05cd488e94b84589cbf102438d4e2d8b16183a70ac4231c5937ce0cd841505b923fe3fb87b08ffb178c2c79222840b540c38187c504091f961e38ce48f0b101c7a346e98e26481c3a186a5925223ca29ac4090fea1f9221cca930bae2a54aef95db0baa10e429a845b0dd21a9434686970b2212d2352c6a515321c4c3c291b90c0e43023c2c5d70b222a52374ca9508b6102437d895912ba1ff437487d30c96143c3bfc5910a8114d654986a51532577c21c87130bae2a542ea95db08121bec3e0895912ba2a3c2c386a70efe46d472f91c30e5e49d421088ff0c96385436286bf0f0a14d4ade48ff8d4a2a6438986a72386161c8da85d7152a1a548e3879d151a164ca77852d21791dfe54c87130d6e24ac349868f237247543ce8a8d0b260efc20f8a6f22d24b4437ac3b7151510e6aef84090d4a2a642eb8a9512b22574aed85d5287a1ec4374877f0dea2a3c35391c90d1a10e237ad5db2bbe175c54a88c912ba256420485d50f6250f4374877f15161abc37a91c9076e1ed4537859f237d1bd68b785d7152a0f2c537858b0b2246fa352d5df1be653443fa95df0bae2a54aed86f52bfe19dc39a85d90baa1a948df91d10a6a14e4ade84ef233240c426486590086116407888af0092241c78886ad2392126447f55ff8bae2a544ac895d2bbe576c2c394fd151d5346aef94d12bb537ceaef95db1be653463fa88b69be7576caef86f50bae2a542ea895d12b21ff46f9853508b62a3c2c391b7279a2a1c415800505a244da6f9d5db1be6577a702d2db0c1d37ce2048df28ffb56f427786110b9213243bf854901b61ff23c2d5df2bb60f7c2ea852f0dd2175c54a86fb12ba2564325870f1cae1a545498785082e10745468e0515091e162d483ef07ce534489446fb8df61e1429748a5857222946c154a9a8821df4a5455fd883a08ba909c41b1a1938161df92128c4318847024db7878636daa61c3c3298538862ed8e209ce7106c73955fb87ea000c36683e305d14e6601b80049a3f107468f50538bfa414a46bd39911ad529620b94a49bf7176c6fd5539844254e2afcc99f048225e296ec5f525ba182aafbc36f12260db2afac4030f9957ce2ed89e4abe3007400980f8a1df15f45c2417982f243baaf7c9d30eea2792af6d1331dca123489a55b38ce211caac5c1032b15391e0818e46ab3b4d5409c81351d2d564e00e801301e14dc6ace860c9bab139c6ea4ae9a6e22ba2365d5b31f150b1616286ca80b7016c2364effab263f2277bd1871dee3bfc7894d079a0e1832af5c3e707ba0dbaaf4c025002e03d2af3c4d11e6157960b18188abaf094caeb55e38b3e12f2af0c0cb07f5577e2ed8a9aabbb53c4551452d8c0a14b253dc5870b16))) (q (ReplayFast.packedGroup 6 0x187e30f8d189c5f49147175637812a0fdc1f282e4ac6b190c31a844708864f9c27684ef2c6317b4382560393323d14312841d133d26664ae8243133d263e122895c9317580c4b9495792ae26644c5898f1b662602b17c445088642a4859848b2179589622284432c4a538c245962b89263bd2b12c4450886461474891a4ac3f22d4479560f890e168c4c95605816e055a4c8c58b0afa2642a06c60927f74fec477533d91da183a94ac5db0bb2296a8afc5f30bee27c2873d2890b16511a834c443089240c62f485489e8b17644e44e838f3a473a73fc1b90ae539f620786f70e35393e2f68e4e9cb318d4323878f0f2638fe2f587f50dee50f271ed269245538be210863500360efc143842f0fc20f8413a830f055a1d346734def8fea23226e5c3c5086d37261dd8f449b2702dc25c4d9187ce339a691c44708861c04076929494c702dc10b4a359202359a42bc775146907fe2bc81ff10ae178c2f585e9218e27244ec89e514c6269499e92e890af215c691802d003606248184d238886274c4bc852103c605c48af83c51369298ea89947290af110c42b90b0845303f41144857805a006c0c489d30a424002219c41b25b907fe0ff924910ae10cc6e4821f0c3a51ca42bc4431c7a11242a08e7d0a36274a219c1ff24920f8c1f58857041610ca42bc4431c7a112442b8d90946b1ddc51a41ff87e60f9404a8a631c5e39fc0ff80951bde110c71f84491b261524a0641ff888a39641f68443041207fc6918dcb0b32583a73fc37504160dba717ce2f0a3200b400d84431c7e14840c48d929c5f02541f283f3005a006c73f8e2f146a06241ba4e7f888638fc04a8def008a19741f283f30892152473f833d06de3a0c24390e712093a0e4e084451cb2110c71f848b1a460aa47414e7f805a006c0c34e2f812a37bc016801b067a0d240c68d9294c7110c71f8449072e150473f851b14c638bc222844920d152fe35084ba92df257c4b787e712cd4bae90f9440a0d315bc0dc95c89e4b23bc3044e9ba5b61822727c447088652fa1cbc39725d641a21cbc3972c0a18f431a84450886587c35b43979c9e179c00d8447088600a474d924f072e13b274dce4f0bce1f0422384491d3617fc2e94e9b8046006c4a3800c826704cc09b8e9a9d3f3a7c09e8f24ac3f02e425b4e4f93be2794321863d0e5218d422384432c4a4d1c727924f09da1c140768029004604944e6899f2c3e2572727c6430c7a1ca431a870313921b5c72789ccac4b11142219625096e581405c86430c6a179438180292a2e0aa483b895d139227346d989a4ac4b3bfcb02561f8e2604147e756059bee41a2b01c9f5020628a29d4d3a914b21b7c50953a98dae1b64504537d8bfe15ba8c3c4151d2541a64c989c09f53108c9be439d859e0e749d44e31804638c2745c4cf08b129a63c292b29327461c22289932c3e122424a91a49327461c5348445003600a47d48489054e001489a89931d16054c9d482c901e23d62745c48714d2461c7d48489054e0014222913508860a84885863d0c6a216444186b72c063a2c39a874f2352469c17a82d10645264e15480b508861114b0290b303e210dc83487f90b0e264a7d4c4450886461422284432c06110c7d4874f23221d348c9873514d244cc15382a1000a44241689608ac3f11142219185091e463a8c3c443230e4632a09c2a9086d4dc620484052845461e2219371230e121c31e86350d6e4dc4a0991b70886461c222874f2c05504e9b88a690886461c150910f0d1601cc1538005226e121c011802905a25874b0b885510b23f2490c888305020bbc77f873528260ca2b0ec2d102a5585e168961aa3130b548c4551b89f2297aa39d5f913b143d634290f4873b0e741905371888a468a8c4c4d11411461e8c6848b23693be68c384910936125c8c44e258912123c77c4a699c4a4dc251eca690ef628f2a06c521069228d2780c4951e014dee85590b5091a3b3a9b8cf05088a110c8c6848d23454d4e2fb841526e14cf62f989cca64310a491252f98e264302975c44508861ad425a524f8bca53d28b9c6130c2a174a834c4450886461424a91a51f53121c77fc63d0c6a1ada745c4450886461424a91a50af2580c243863512553896712844508863a2a748c49922e53a2e77a84891df9389624b8e249cbb102c1348e912499394e12782511009393e38991ca9c93162c4ca4e3b888a110ca8d4e338c2a184c9244e2f8b162642712c445088612448c2426184c2049a70bc52108b1380e0248e169043090458c4393808619844108458864f0e4c19346c38d7e1b0c18946a98caa1aa26e3ceff1f523b9c09b90909b13100c36c85db0f9d35666ac8d119a2242ea6b7c54328e6151232dc65b2c2d35666ac82271f963f242478fc29ab341ac833848f20d1344685e848f2165343e2f1861899cf10dc21784090ff5243635f93530e052416022937a91ff179c47f48bb827e0194927489d8f461ebc73885591cb922163e2933c90831f141fb83ed0e521cbc34c830c8fff1f0c34e8d6e8ee31c8438a8ce68ed334542468e288ceb36246fc8e691c1236f401a81e10286026230fd62b1a22122c68744c58c3e14b454b444b9a2a124c72143f9ac4e3982142c24d0ebe0e1c316933305090bc617b8c5a812b025414b9622812b02546fc41a186ba05620cbc7c50e65) (q (ReplayFast.packedGroup 6 0x1a0c4c98579252a25cc52d85f50c1223b44779215243e4f749448a41248a28ba4b9c6e10d9a255c3ab86df0fea2792370c4551dfd12ce22a861f12ae470c221918f096644e2327ca07149a1b6c52844b394da1b3431a801b0e7229645288a13089a0b445328005279a09d222ac6430c6a111400d84430052121c5298707096612e44c08005053202e407a8a0b0c9e11548c78f5d0dc244e2327c9571ec244f41698a0888ab193c00d802901ea111439b8a59142625cc06b8f591e8611547a04a0b92ae111422191a7239646448e091132b9644ea4c0c4b314a6255c4c08a3d238636d45098713141536d61689138947b26045298957147a298489e4a0992ae110c8c9801b0052282426880b901ea3d82530c2d10e7a284a51ec981088a110c25984b914a61cdc50982d505a23d0c89a93832a363e9a4c0c4b30c8618d452987072382255c8e58487003600a489d80f925b23d7a259ca5303fe27642598443088a12dc15380050c8618d4383848712ae006c01480bb017203d45308e49241226044b6c2d5059e44ea259c96d096628f26c0c6db1b3d29864ab8443231a46dc89b91b90dc23d6a4c0c58b1301294e35a861e947b257400d802901f2566a370c6590dc125b6259965302b1187e4ab86430c6a1d643aa87f50e150fe6211812c872f187c1cb83f913260f941f685bd088e110c27589c11bee1d3c21a43978b7a1f0432186350e0a53d41cb483588361c8408391288d07293450386df14a50fe62bc85bd0f8207fc4ec8957088a111c221861f09d61b347348e4307f235ac27c8a61141617d42ed84031be218221fcc4451c86025400287c10c8618d42de8443088e187c275870509da0fe40a6876910690fe62228e4312ae39a434184431c52025400287c10c8618d42de844709d61c1439a84cf07ca18f4323802904c24f8c3a78e6107f2194a41ac443088e16f427684eb099e1cd41f283ed03fe111422184350e9e20d44b68a3d28e525b622284431b8636d46dc867d0ca520d62e283ed088a110c912814d12d9187e3e086430c6a1c2c30f8e65003600a407a80950886001471491891a81187e32187c10c6a1c2c732861f106a282452bc095000a0b447044835825e02544ab8445088600147348e291c86382427c84d105a235ac6a0814d0ed2345403385748c3f298452b86df14150e5e32187c10c6a1c2c5368e6483ff190c31a839703fe1fe43fb86150c26187c382924f14da398c73292488c3f20d4203839703fe184c30a87f91b021b3400192492c460e5c011801b1c66592430f4e338b2a0e5a30fc63d0c6a111422186b70c3e27026c0d657249e36744b39248906b101c1cb81ff0c2618543fb87f90c8618d4b2b80ed0e06259c719821f07d620d4217496787ee590241ac1ff08561fe43fb86430c6a0e5c30a86132cae03b43818957088a110c4b3963725024d7c719829f1b0220d44b6c4b91381259e222839703fe184c0168023005204b40ab820d077e466a0ffc3970c7a111401680230c8e112401494ad0b6e07fc4b3840728d6544c21a812d086e107c0ab87a1041a07242bb4967a95a179c31a89570bca190c385875723a107fea5685e50052006c07985e70bc618d4323878d072e16dc4b6896703fd25b631e80230c8e00a4203946b086a049c20f86210f4225b43ce91dc83ff255c32186350e161d5c53681ff23f1592610680bc92cf165c1cb495f92be259c08289e892bf043c083895ea45f49a4a574957ac9248bc4ab89d90ff20e5c2c786350c8e1e34af791daa33707248cd5649a45e255c4ec87f90c8618f42049648acaf008c006924907ca0fdc04a82e2ac0704b40ab49b5889a46524abd657136a1c3cb018d4b0c8618f4399965d0846595c4da922f0c8618d4a0589570e96542c38549578052006c07984432526255c4c795e713915976b2b89b50e1e580ab2bc9b52cae190c31e801b00525974b2f95f8acbb1c3c4da965d252a190c31e801b0052189420e899f2cbf1ccc08e815502ae58e407c565dacae48bc3fa90c729be57e2b2dc11d258159663068609060615e44c956578c7a190c91787332b0e0c2c9eb80b507961d34159565587821f82b29c01b005203e2b28c2431959593e8cc91af091a3c42b26d16522ba122c8b0564b888a110c89c9133091644d26e4c4051b91262622284491312180c0e285769323110c4c85649a7c61cca4c8c5790a8e2642b23c44d234158f62fa87e8a88b105c3124e4f84ea0ad24dad22f1c9e26d42fa870f088e110c4f285db0c4a18341e688ef243e1f343e786cd258e57ba975c40724bd194e3298045240526d62238443136a17a4963922f0036111c22180290df21d2c3a484ed2c7a591407849b593ca176c91785f5088a110c4da86cd0df21d2c3a489a52c7a100c4e087cf096a25142bc9444936b111c22184eb09de26d40768999131e352c4bc49b58b6e274c4f2870f0c8618f49f387332c6218144cf9473245653544a592eb1369591671d89c0ac630474990557d823a48926c9d57d245528f66c9830290af215c51e53a98c8618d4b188706a3a3190c31a87050bca4744536d3a914da285c36d8a5a86b70f141ad8d66ac8755c41fd4dc1800636b439e8dc0abcf42a4af390beac830254172563f883a4b72b1ec445088658ee8cc91af09164722b1cd31d053a1f8268cc3cd1b51) (ReplayFast.packedGroup 6 0x110c1fc87c11a463d1430688ed242a04941df8201005a26b2092cd8302490fe60ff80672a26110c3fd401b80362572092ce7314bd006e221801b0c6a27344ef81ff13b217d432789791c5a4b6c932401b80361c1c0ff89d90c6a193c221915f07f224042c581250c1514f620f853c920326544be8ed913051c1e31a89010f3a1c1a480c63503fe2764327801b03fe27643218e2d11da48544d687318bea360a383c7971311190e22189de803718d4321821f00ce0aec4ab935f0842101c0ff89d922361c1c00d87c107f5190e4ab80671c624d7a016c42100ce101c217895713260aec01686472ae20a7c6e083fa8c6b019c4ab863512be264a31ac7310886019c20381ff13b2497c4cc83f90c6a28a44f48d6d144518d60ff89d9088618f432186470c6a5524480898b134b106cb09490183fe27642218797088a24044fa84190f3a33fc52485791cfd240618e8fa68e63257c398401b805a006c323833b249a2404380914e92bf019c203944f00ce18f40118a688e6307fc4ec8d4b1332352c4ab8067132626b44ab80671326190c31e86350c8e55244af89a512ae1cc24afc95f020627c24d2c4431ad227d2427cfaf109e455a4c9c421250126464b98fac931f47ec88f82f522b125ce88082fb22a9215e2be94f08dc3101ca2744438886019c203944f00ce101c221925f03fe27648af863d0c8e019c20384431e8e1e843708857088a25cc4dd899f293a254442588c32bfa064c2b985790c1125ce4b989ac93034554179911c92e7267c4b7c10f13992296843907e824b23b490d921500ce255c0118029024a4d7c4b788a513e232b451148a5a1d239cc4f4485783fe57cc4ec48238bea1832221c44300ce1d5e20394a28887110c37081ff0e0e27623a8ce9b29391c1eaf9864f12f2162ca7889ba889311142bc95c8888707fc4ec86e1088611242fa89790b1657cc30588ed03fe276490a949d248a26ea224c44303fe27647cb95f8888707fc4ec86e1005a006c0c380671cb21d444c887072bf2108c221960f2c89110e4ec85f52bf200b400d81871322110c22485490b6e55f474d84468ea3110c22485d50a925752383c1ff13b217d403389570c1623b490a8707133e273473989ad023a4d7a383c1ff13b217d430588ed242a019c4ab841d19fe48ac07e935f135a1c844e646e180ce255c37b87f50ead1a0e4618e2c8c9f263c4bc461f876e1efa29ec3bb24ed12ce96d94b888ab106c45243f9887226b44ef8ed9133d0e5e18f8746858f1024a274201a93a29220d1c5db288e362207ac20d040215ca033c0f500ce38ec0d181ff27ae1fec07a81a300ce02dc0ab802300521024a27925f0259019e033963501ea068c22284430d6a02ec25c41a383460b1c4bc81ff131e2762163c1ff13b2068cafc80f5058e0474ad442c780ce03d40d183f9072e190c01482c703fe276422295f9088e252c90f8423043e00b400d8647088602e490784b9030e339cab883fb07fa10249b889e520d2176c42b87cc888f273473989ac834703d403381ff13b2111c22181a309da13bc97785d50bda1b342fa89d30afa12cc30541a3a7ce068c4ef83f99c7603d211cc4f91f15068e03387352c6a019c39a823901ea121c26789570c6a1114011801b088600a485490b32182068c002827501720f1490793c707f2055a0d1c12f1ac2011445588b32616208c0d18f8b029a543476640f5938203d422a8eff2c49115603380f52c6a019c07a823903fe27640a680b51dfe58bc7d495f88473111c22184ed275213ba07ac0f51382264c0ff80670a6a255c0118447088600a422a92c70eae168c05a8d4b02ae04b4717863d0c8e1e8431a878d2bde08e44dd44558d9a000c4e089930af207fc4ec80670a6a0e5c29e84e9249217c44f285db288e115229ec9c1132615e40ff89d900ce14d4223844309da17542fa8609096723bc90f89e508ab1f3c20189a481eb2704033801b088e110c01480f109da13bc2db895d1326008c00d802901ea02f43108127024a1084aa6418590161f3a07ac445088658943a7964e81c3162c3054067888603d40709191088a469c25984550c7a191c03382a9077e3c243d0848d147e473a033c44301ea03848c8853d000a01143308445234e12cc00d8029030a0a84784913b091a019c9cb80f91ebd061607a80e10886464429e80050cc2255c8e58445234e444c039861f22760bd48f88863258a450c7af93831f9a0c440c2461f855614f64ab80f501c2472c22291a70886464425984550c6a006c13a82a505360a9c89d840522263c2417a848d26722882070c6430c6a1c2c38394bb03fe190c31a87070c7a191c385840909661d3c21887a108aa27044c980f500060e5c222802d0036111c15483cb053e0f14b0781870bd6155c07044b38c8618d4259861f0e0d12ce07a845512ae111422191a7239646448e0848b0c3e34cc89d40f58d0612cc366895701ea1cf449e40f58d0611544ab86cd0dc21d443279625096618d4222801b088600a452c8a132c962984169800504ea0a649e68f6514ca11348c9918522123d4c03982f501ea04bc29e47518fea1d42370c6830c3e29b2341c6cd08aa07fc4ec89570dc21d5c3fa92950d06264c2bc8973142e17d430488ed11de485490f93dd2512280c92289fe92e707fc4ec86e10d9a255c3ab87f508aa)))) (q (q (ReplayFast.packedGroup 6 0x17fc22b48bb8bca18720dac1ab036a111a452c6c10192133200dc01b244d227600d8e14910b006c70e484d80365612420c01b1c45200600d88d68ed3006c72b47258036529a383c01b0e49070e00d81c282f7006c0bd46e5803653f2356c01b0dc919f600d94908cef006c9a04675803644320c8c01b0321192e00d864a805f006c017447780f611da311c6231d9612247644623892e1244853456f8a6e3f8a276c5db0bea343430583cd2b8906162ed85f50309112e2ef94a885e3013c23642eda78215ba11dc70d0476150a11ec23d05da317c36b8c6685db1b7c36c8cba847b32f463486db1995002e0059622834f198c06f4197812a19d46e78d3705aa382a06fc74f0e09030e1fc8b9a801738240d38e750f8a1f0406184ed0896013c0cb866d0d7223dc38284cf0e960a746a080951cd200147308df9269e2164414885524320b3c01e91f10016037a0cbc0c3089613b41fb85c507da065c03c807700ea37e411e830d013e35ac17987ff18ae2ac40828bfa832f069c7308e75034e030c276844b0d5a0a7433e804f012a188c6fc82f107ee0fb432a8197061a35ac17987ff1719065e0979393009e1f142e785bd029a13c433a846f08da18bc29b867710b2220c0cb82ef05da0c9233bd14304c635441a48d2885e30fdc1f68755061e39841788707029a19da33ec67d0f8617142de87c10b9618641df87fb0eaa49bc2b6467d9cc20a746fc829d009e13b41fb83ed0cfa0c3414682f18eaa1c1c3ff8e6905e235aa33ec3f707da4e1c3aa830f0cfa19dc383c73d1cc919f62e283ed029a1c1a33bc67518b60bd4734444b8186069c73a80950ed2200433b80051cc2112c33e8907258a233c01b8d148cfb3994721873d0cfa1aa233bc80109da1f143e0866d0d721c14385874b1cc2006c3568735012a1f0c2258a0518e21b94157867705161aa462989070e424b149a78d4c900302543ff86b9000a0b3c6a04769834e1da23ffca571cc91da69ce87fe8cf30e542b84675812a19e433a8de08cf30b441678d4880670bd401988ba89db02541fb83e505c61ae44b340c3834e39840618e75012a1f143e080051c52011433084ed1cd219e439d8769100224743298907099e22bc962870b120a099c335851916c239b2400c095000a13b473487690e7638a4b1396290932345403d820d10024d3c6a08049017a04bc0a6829d1ad643646fc4801812a001433080450f8a1f0c3e0885d11622274736866b0f1a1c2c28c8e8a8ed31cec04a80051c5201141fb83e505920b8c4678859258a220c483891d2c4e58a424c8d15009201ec106829d017a37e409782f5064913b67148095000a1f143e0874b09da345424c884105921c24aaa939f099e0bbc7368d61115648644008768908312643a58095000a01143e287c1012e233c2678855121a1c0c90c82ef0cd6200473687698f461da2276c4ed0f8a0fb43e0872f108218dca7f92870e064e1c16484cf2c4e025a276c09507ee173c1f285bd0f8213b46d34841909a210400d804907e6172c0a680c51bb602f2426c07510811ffe04a82ae8e0f02f4abb934a818738a47328707018619ec33f87699ce21ffc6fc4707834e3982061c6590b7a173c275809507ee0f94172873d0e0e122c24c800514ae345402288cf10aa216490c8917018613446a093831ad6358c14e8df88187295ca0b829d0186358c6fc4707812a001439e8659008a0b4487541a7853e069a33ac2d31a61069e73a87c507ee0fb40d386750d224e1c3a68d028ceb1c1c04a83f707ca17141f685bd0f82213418782e51c1239a404a80051bf2399416882f50e72316c4fc86748e0f0fdc1f68559061e38241f983ed0ab60eb43568df90ed21c1c73847698ab6368a383c24b1cd21a24037838705064ccc17a8a1d143654143cc864d0d6218b43888c908d5b025400246758d6254120d3ce750e0e006c72180950f8a0fdc3e183e507da0aa4442874d0e9e1ab4358830f05ca192c68a81a7149e281450f8721114a383a0d3c769034e19d2442c2a91c8622144658769034e19d468a48cb87ee0fb418787711cd11c1e38385cb0b8a15b23b8c771192e324a452c0951bca0b44742484d8e9e37b2383c3bf213d193e025807703f602f2323cb61196632d2321c50d0b1e150231ec01b05d20b94062884c8c6b0fbc1f0836c88931c2433684ec888f006c07295b6888b006c3378e56801f006c007800c888746dc7ad84d123190fe65bb8241160d08e673992170fcd07fe1978e66824b23844654067a18208e4859402d88522362014ce9b1b05008e30196308037006c0ff89d90bea008a00dc02d0036019c0ff895726be264c08e895f28e5008e22189df135a008ca7488ec804707fc4ec8447088611244ef895f135a019c2038f4707f2049401180292cb2121c0968715079618f432387a112ae11147e28fa11fce4f2c7dc4449888e4bac0334447824a07fc4ec844712a2230c304802d03fe2764afc860329de11221fcc02d03fe03f41fc895f1f5251ca1fcc9ad12de26b407e83f91f5200b40ff947287f303f40338443080e3d1c7d489f50e2a27bc4ab863d0c8e1e843ce8980840303f4452402d824a07fc4ec802d22be183447692150c86019c4cf8d831a3e26b2092c01b00ce07fc4ec85db0bb2272469189e4805b07fc4ec801b0bea108c0338407085e) (q (ReplayFast.packedGroup 6 0x1f0431b86490f1e03ec1f28435041a1fec39a81a7007a002c2e785bd0b9656d497795b509ce1dfa0d3c00b090e1f04322825504a637a47008e13059e0b446a88e872b6a069c26784e71d0238dc33f8652841b00dc1f2843501f618dc01b87c10c8a1fe438287fe81f7483c31b8649006e1f043c789cd1cd902661e29522806f00dc2048099078a10ba06fc63f24760f1405c95a6813300dc00c80270042095c12c840907f6003407c85350b7e000c366852f0ba218fc31b86490f26026491d845b2b79026601b8019004e008412b825908120fec00680f91406268412a8253055e094c00183f1081210bc2df86cd0a5e18dc3248793004200342e885c70c7e053416a95bd08b64e4c48592bf0796094c00183f1043e008401583bf03920d046ac897a806f00dc04c80df01f610b415486cd0eb627944ed40fb9342037c04c80370d9a18dc00c82570042192412c802707f617342df85d1001a280c07c84eb078a0b543c780fb041a02dc24288b881f7094c1f886370c921e3c16a8021043e00ac07d83bf03920d044cb43f19b560b446d6434186820b446bd81cd1b2d0d066bf81cd1b350b5600c802b040e061a06fc9a1085e026401b840513c21b64324952328460b5431f86370032094c01389f50d6e037c05c80f085ab1924a9194230d42006412980270d6a23ac4d889d5137a28142c385db01be57d40788941016a203430f897481bf037c16a82d321b9037e79f82d11e91026601b8099068210dc20280de868b456c16890fa81bf18dc00c802b0c92094c049933f0f1e037c4e68997068a40241689012868b0d14168907d03c23b6a1a2d09903c23baa06fc25322b6037c87d4341813210d207dc2531c22037c6f34099806e095c12c809907f6026421780fb043e0064010802b01260efc99f81c91a0225d207dc2531b5636b406fc2d1134100f64d68777133d00de0019259007a037c01b8099885a569a01bc09301f610dc20286450c6e00640158649030e00dc3c789b112ea28141df809912ae1c2c81c81e11e2d02664db8975004200ac0e4899b03363b140f08ff4806f371421b840507fa18dc12a86490d421e3c1df89d51362281401b89e1136e176c3e8858b12824484406928a806f191431b825504a63c748ad91f921f6448401b80990e0a1d248fe40df8006496401e80fb080a037c154800324b2101401e80fb01be10b44ac8019005602d499f89b10c6e19243c789a10682281412990fa8683281431b86490f1e44fc31b86490f1e095400c8257004e0b3c7bb814d01f20c3481f897502e226a44e7831b0bd2276c995875a81bf037c4ac4261a1c244ac1678f5081bf10dc3228637003200ac324825304c2548c05a80df2846061c8be90e118aa4062130d523086e191431b864901be508c05a80190056094c0c3834104c226c21a0c25303c626141a0834521f103ee07d83f084c3406481c8343200903ee2028637003200ac32482610c8a095400c82570c92094c0139523086e03eca1181a701e2053484990a120f24214869830d1f1e0d0c1798a1887e3101431b8255003200ac324825305560986216933f0f1e094c4e0403d8006496401e82610032009c09780f12b35024e12a8253012503ee32280fa84c30984a91842d218d098600c8027025e03c42028645055203ee21b81a70c92094c79a90a120f226eca1189fb0686434a01ec3f122760064013812f01e2191431b80210e0a098497e803d22661f54a9180fb08ed1f5632286370fa900f6ada84cf0c8a18dc3828735007a1f5606f9412807b094c0028661007a095487f812f0032008489c867f24062824a914261825e191431f863704aa095c32480270c421f5418782608fab1d2c7a543f18032009c09780f10c8a18dc0108141140e1c14ada8735099e188497e87d50e961d2421b8f5d13920bbc1f88a09890e11de1e580bc87e309547a0867f04a6001432a863f0ca60fc47a984771eb1272609789c88fab09540a08f4104ae0c3c3ea8f60940f05047af4a058eee2782501c0190042009c078800c93ff095c12c84072bae574c1fd49f594721ddc53549f18e02103caeb48cd919a07940f781f11d4d23364668eef03c63aaa466c8cd03c2405a4f7c9ef13e207540f08ff293e327bc75581cd1d8127be0f281ef03b23a8a036c4070032095c129802700da575a311c62326f527a65088a5d1aea289a4f2c9e10db22682099c1331d3d277e05a95a693b305c44d849d39d52408c246901e939b27ec3bb8a14932f26143bb899693930084013812693833d344d849bb937641e4167909293770b541699074935b28ec3bd8a66933f1dd45194999865a550a4cac0af04d60aaa4c5c78921e1262614392d093074d54ace8e9d027e3c824c0c79d15c125f65788ab7157e1b5c5604979882e2c824b7ce251de5259e32588cf0d1a12d2400c09507ee259c171874b1001257e00e801301e525762118ccc92af180445d48e9885223a2486c429023a08d2483c665253d210e8748843240d202e2fa85d710165102222c2bb25560c3492b844505c50e662a283990a8124167398cdc9203486c3f34283806e01946d2828291c3018409b81ed012123661c0837d220102c6830837f20a1029605880a5005d037616980dc91af0314028801a8d2b1a5494d86bf0321233e35f86970c95232e2eb860a88af) (ReplayFast.packedGroup 6 0x26a4c4c4972701261e5c594411709261615d890e8523109415d830d05221f0420789850cfa0884a444985881e1f0421282bb2bf60cdc222496d92da3d0a4bfc593131525ee0218e1692eb124471249738636386a22bc58f08ad25c620389368c87178c32146fb8bda1bea4b5c665263125a62fe95fc914b1384452427987665152126c24d04f1016ead0805a92cb198caab4961881e496a16dc40305b50d7e04a835e92af105475e4901883e34723e8c90111d919fe2078701287109664d0825908ef1f4433f425984b2268423b84071217006401589a927c6108440087ca91971fe4a89447784b2268423b87ff119626a223bc25504ae0f7423b89a884b309644d047d1881e1f4216ac0ed1d11096612b8253080e575c17186cd0006242c37c941505aa1d3c12b825912ae0fec215952292af095412983f1aa1e002a16ac4072bae242c37b86f90d9a544c21a89e112ae107c4db8dcb13c218dc324878f29060b541f849579296487c4e285e10f9e10046e589b09217101c33f87ff121525563fc90d692172564036831d13b523663e0954e9197191431f8255132601b4394484f99d60bdc915482daa6e43023ffc6450c6e095c12982e3105a575a3bfc2010efd1cae0a682e28b4316841ac467f8e5619fc31f86370ffe10aca9195a701721ada3ffc7c10fab27fc01b472b881210d4a18841f0c9218fc3d086450e56194c8ff89b68cff19fc4ac47d18dee575a385c70b13a91f2e21089fe8eff3e0c7c882f51f091c2e121899a8cff19fc12b825308120b8c01b467f825e006401380f113e203ca329c9a90e2a276a30fc3bd131111dea9b830e868b16541ac43018b1653c216bcceb275648aa106c57d1195067e90f8cd2824717dc2c585db0c1503ee17d82f721fd037e2fa87ee816315fc46540998c7e18dc12a80190042094c05e86b7055d024e4ba89d9139d00de04983c50c9200dc20f863f0f4203ec049842307ba095412c825306da0264ad380df0246067c0589058833f0e1c46c90fc824744c446c906081bf008401581fb03910266129803707ba024c12c836d06de1dbc07d8423082218dc32480990d42037c3c68183133617f43ce87ed129a20343dc83b512e9037e0498099006e0f7412c825306de1084a5d80df0246067c4fc831f12c9067e18d831d12c1048e4f4897081f700dc20f89b6812700dc20f84210602286c5168a01041a067c3e380fb0c7e18dc12a864904a61e3c1a2842b2a46569c049956f0d6e02e40914093aa460d1412987f9148a0b5c3a7893b08ee486c1db9651130e024c4b54477a1c644bc168917c868b100c12a825322b644841a282f51c7a1f2a180c19f0f8e03ec01b8421083e18fc31b86490f421e3c1808a1907661e748c1842b24010c0631b8649033e1f1c180878f01f600dc1f8c649083e18fc3d082550f3a48044c7842b0e9a548a180c19f0f8e03ec01b8421083e191431f86370c921cac3d0878f0c8a18dc3e38705060227e451386d91d050c0612a879d131d0b5e2ed95f4841b00dc211899a833f00dc211899b006e0b5c0cf820d024700ac01b841f0042108c0e48421004e048c208863f0c921e841808a0112d6261c18c8103047e3e12180c2550602040c1f8831913f625fc11f8e9287e33e647d683871ef90c0610c896912c225543ce9582833f00dc20f89b70c9200dc20f863f0f4208642fe820d0602108401080270846048c208825507e225a44b0879d07660cb4aae894b112648d43f8838b07121c3c0cf91b113210fc63248037083e18fc3d0820d0602108401080270846048c07d810307e211dc18e83192ac2284223bc79d1f590fc631b8649142a1e3c3ce831922b10c0601b8421145618fc31b825504a60f2ca5d956e841b00dc10682d7884226a2106c037083e0b5c1068093060208e452143018056107c01084230392192431f87a108220c044c2879d03364132180c219065a5574749897e812702d404942d7841a086401b841f08220b5c23b83010c9218dc1f844778c6e192451d83f191fe1fdc9ea879285af26c401b841f08220b5c9eb80370856277a180ca152af6292a16bc21905ae55ec180420d8bfa00dc20f841112960834516879d0fe21c84518420d806e107c208820d07e226dc449894b0bfa1e743f88ebd0e4226321f8c037083e0fc44a585fd006e10449ed43f18c6e192452588ff0fee1e4c2ce8358841b252c2fe8219041a52744db420d941e08345224301941e09044bf42d7948a09044c342cb8e1e213c17b82f51f45069e196845481f71dbc01b841f084610441ee863f0c6e095412981a711fe03ec4fd89e71402283c3bd879d293a28344a685eb0a2e1ec475e87f5085655bc4bf40fb8ede069c01b83dd01f60b2c29740fb834e192401b841f0c7e1e84366876f07ba03ec3d882cb8bd626c43bd89ce81f7108c20f84210ede23fc07d84110c8a18fc3fa842b269217d41658a47145a27b450d831b1b060ffc10c82b905ae252a165c5f504a61e74a4e894f10f20c041d98e1f05950c0612a8a1914720ae418d897306010b2e3ce83ff0766529489882cb21c903ee4f98a45144a03ec51b420d85720ffca5241a7806e2734211841f084208340d343418a561f5a16ac77713d508363bb89b0834f28ec4fb8a4b145603ee1ff82190bfa0ae4a524037806e03ec3ff920f006e))) (q (ReplayFast.packedGroup 6 0x10fc2a987f513ba210410c8861022625441208731293a25dc4d594d91371210609289d7087a2674301922529de03f44dc84172466272a2a9c43d1082086472a8e7b133a154c2ad84da9083102409289d70bea110421f88610226254442088a1048225dc75c884c914321044ce94ef109b1e744dc4841824a275c2fa87ed1a86105c4ce94ef1371169e21e843f09fb17cc27e4527a51226ca291d49d1371127e44d8f24893b046408a802e838304640e0443b824a275a1ebc1710a4d0f4e4a68d42872f1fdc45b4125872e0f5c2c7857907a610ec21e843f093a27444df895b024a17742d388e3114622d424f84d501124fb224ec52311c6228c1eb85790bfe0f4c21d843d138e26fc24e88bb0d4e2132291c3d70b1e15e42ff89c713a2169c3fb88ba872f0e5c4e383d70b1e27441eb8579024a148c47185a78b4e278a291c99707ae165c2bc88a30a4625da092c5dd07ae15e421d8441087e353c47f86cd0ede04921cbc3d70b1e274426783d70b2e15e41e98977137e148c46088a111be249c2d389e30fee353c42088b70d9a1a9c1cb89a28b4f10ec22085a687af0f5c1ac884d8ff227721ebc5ff192a0f5c4e5461b8bce1fdc30d43d7909a0f5c4d4484d8baa213430d43d787ae263a4d4c7130bf210f421f844b11a613ea426c7f7109a278a293c77b0a4d129e2ff84a6934305ec01784690a85267e3c480da933717949a3499787a626fa4c8c77b2195148e21d843d011e127a269c04f00f602f2092c4d3024a148a4c7d27111aa25b23f9c41b22510f4e3f983d3133a25744f149898ede1f3c3668db087a71fcc1e985df133a18043c889d087a70f4c4e549879a9625da1e9c441087e17e41e985b5089624ec469898712da100c4c4842313ba268c4acc7f92a150f4e2fc83d3130e24ec46889891aae03f44ac49898fe626724c3c7f3133a18043c893f313a125b62fc843d087e1c4c27d49678c22026244ec71322511fce2ca8359113a1fcc2fe843d087e272c4ee92290e2650a24acc43d087e13f2440c1051101248e38989ca913b165444e89138ff20d6244ec9e3113a242e2f28042913b17f410c8441087e271c4ee89cb0bc2227246bc0fd02ad227620e93e524e1213e264817a909b17844e34841938e14d44ee45a78eea177c29145298c0651a2293c5270b4e14a241ac835020e040c6204835994e04146094283870e0a0a416c76f2be9204e4c38b7a8fff486c90a884e8b5b1a542d48834889710fc2208824816315fca20844b128a16b446180b08fab1d14491922a8f9757344b6472580a254cc0c4470b8eea1dec65847078bb65064a4e46e5884a0efca3346ad883e34f4a5a828707de1e5ca96830e8d2b106c33ec7210c49194e37c92928c97176441142db81ae0ae418c881305b5140615c83190a01192693692708c8b2ed4587817117a90a46179806b04f9006600c82908c7f006446b40a5803202920dac019036918f600c89668c6f006434a45c9803218f2223c019088d006e00c801a89d3006444e4477803221321f8c0191081099600c872484b300643834257803209920e1c019038505ee00c817a84ab0064372425380321ab20c8c0190cf905d600c819081330064325402f803200ba04bc2411be5024e03793fe80671a14019406d9ba617249d1403d83a607ac82c4037808205d2015c5db0b0e17cca064027883648c2010c5fd2869006612a8253003200dc20382c92bae09646d790990faa1f2c21582ad0e9e194c4164019803211dc01b40198c6e006412b802b0c92094c01080371226101c03682c905ca505427484cf09ce009c1e583c50132061c3c78487265618dc324878f003200ac0c38253012600f480380972041009e0108037080e094c12b82e512265054274806d0c7e18dc12a82ad085e108c01380430d6d009e38589588043095412b8253006e101c17287ff22ea00dc20387ff12160bbc4c48021004e580c01b84070ffe0fc43ea842b12160bbc322863f05521ccc3ac43f184a600dc12b840705ca09541f684350e9e0fc24c4c25504a600dc48984230faa101ca8985c52c6e1ffc967874f029a0aba3d0c7a12189244e12b8253285e00da40dc6d91035233e2ec93529037176c9104819821e1d7615c92d48cb3176c903453b8f3a431228ec5db288e5102253c50d0b1e15c2251c42911b109fe1368da083b717b429741098eb21afc3ad40438b2a4d8a01cc2b3009a0ab201ac6690d220a9c14d82a510323b34840909b211e430c01a836b12c6010c854851d087600e4253855b0a7248ec82287930e1a076c1be875d0ec61bdc7c590c5217e4e1c344865904fe4302021c4a3122500d684782a521360a6c84082a71d9a3fec021803503ce4b2c04080851f16411408493a080873fec8548043054e0a6c15288191d9a420484d908f21861474253855b208a076c7c593870a76430240cc2a5213620642ac87a7218920661538ecd05364204032908f054a426c85d81f3131242a49658081010a3e2c3658157208a0854179837d14ea531453c451d8cd2094c85490bb054e0a6c1528ecd2102426c8478497007231ac40d8819115e486438f9403218243143b188cf217e1964b05851d0a323fec1b58792931b014c8a7498b8fa614fa118c33529b5049e03e81272ae5021e043828c824f049c11895e082eb05740ba409b8072) (q (ReplayFast.packedGroup 6 0x1ea485e4a458d2215ca521c79d17452906a778bc6947f53bc5d14a3d8b4642ea51dc57d17cd28e62c3857d17a928de2c38bda94674a9c9444a318b0e2b9a517c587186128b60958be6945719a435b44a38576128a510c6050b462882514d0b3217a122c24990a9009e3b32513c04f11ed28963bd8a8a944708849944a2183162ba41248ffc93ef27dc073802e8493092454a4a1f8c8a400250ed39d221d286e17482e700ae19da50cc5f72b19285e3448661050528563628a13819a1332508c1c7037e00ba507c58b14e128362be8a0b95ea08e45664a098e264d0a503caa928822a82502c5b921e5280e2d190cc940315f455446ff8afa162c53f46ed8dfe1bb404c49f793ee00ba4ffc5db0bae2bf24fdc57d19551abe23f86af096927e6a718e912c564612058c1710161119e23394d093ef19dc48849f58e2a33ba4f9d39d270e4a024f8c0250a2a4ee24f6d49d19bd0c561e4826901460c524e8c1b713a127ae2d68c3c93d3162c2be8b6693cf11d42b949e58b5a2c9a4f0c3e9229219da4eec6030852489426d81bd07e1127e2cc8e6e87430e8424f8605098a278454d89dd1516276e1e389da93bb27741d089e1153610742fb8605093e101c2628785079652ec5468a99293a1e7419683b3129a270428b8193071209dc4ca89e51b321a8435382b301762a3a4f2c76f0ef6036c54a850d0b2617ac10a852f0a82540c05d846e93c73d1c54649e18742127c4f08a8b0c0a13141e38439080e3d1c92e8a8d07ce0fa4a4e894b243e09a46b39621241527861d0849f0c0a27842624897836e225a4f0c4071e8e277e3838a8c93bb127c1d08a8493b7483c9eb83e707d239e24ebd3bf22590e86302849f080e1314a27849f0c0a13141218b7913ae2e2418e85f50e621c544a789511252230c3a294b90d421a9c5c283030b2602ec1e5821505660e848a549d9837214f24ebc24313ae55845c549d78486101c7a38b7d293a252c90f85db25122dec92e83e913ae2e0437c945e93af090c2a98b8293ab2a843838aa293a306b401749cf8ede57aa4e6c58b1d35272e55790e714e127263bd89c7a93a1e741d993ea938b1064087896c896712cc39840a58b3200bc0529462918f12cc739449fa9de180c4e2842909ba53ac91284db023e06f40e1849f048a2c3458984070576172413586cd05c6034c0778b110bb2231c26c449f880e0aec5378a930b1617cc21c85c904d61b3417180d301de2a4424f94f2918f527c46349c5a9de180c6a584070846136c907842f03260ebc4e3824516122c344e28b0a938f2a245468a8b138b0cb420989c18f3a4764a4e49bf8b0e18224dec4091e8d1d0696d8e2c8c6b18d43a08372937709a492682e70fa6389a4dcc8a50ba50c9e193833704b20c3a4dbcf5b226e04d47e449b38ef61efa427c1050bf643a438992b889af587c26b406d9c6a374c0369593109d0b662c58f8c84bf1b5412f82d884671c5c11949b18dfa1bac04c49ad884a53023a8c5f50ea126462be899093571c347bb44d5889a13524d4d3fb240d268e201820c902b17dc40a9650866f1f0c19b428584d2482a0a4c08f029104960928284849b04941264011824a004243fc12510fd2676092926a8c5b0494316486b824a21aa401c125100525c62c686a70f79250e4b8829f1325234ea00955090e71c4c2fc84c32686227446983cd10e521d636b831d25ce1d0c1e883cd10e922d636b85e109b2231c45a9215128634649384997a36e262c8dd45538aa6556240dc4031035138e1e284e293131004579481f93121f3232bc125080623b44779215243e195c91546d3824a100c20e85db0c1a189447688ef2436485490f90e90caf350cafa87cf0ebe1a0432b86d3103d263e2c58d26930f162c2ed884c9117222c6a1497781fa4c724b6c721284d256e9f98927a4d25272491c5fb0e2e043c95c87e691c717d426187e7021e1c84a1948d5aac64bb2460c5e51a35228e2ed88a2841b4fcc94c820c91474a9ca5748a18ede12121c2c41d0432486c90a8385113d169e715925c8a4f0964a0045238fee51aa282c25b06a5112e422894b1a864f4c3cb81930a7907fe20f83bb03fd10f63ba9646836703f40d9443b881211da189c3bb278d0496092843a84ab108c30185271f51049618985d713a204942c389bf0bb6278c2ec89c704aa27742d288a11a96267420e85048627272c2f988a10626112c10c88a2862722844a588d31ce6169c21e89ab01fa1c3c210831307c23d1c29148a39a962672450c1250b1625da430c2b9004d21369fd860a9083381491445539022253c73943d392ae145c1e945278c7e136a220c5f325d110fe35087bc887b10f421f85f309f504964e5812513ae11042ed89e30bb2271c29a89dd131e25b4408841d129e2282282c43d087e248c3f7894f102213ec4e54441824a275c2fa8441087e154c4f188410a0a267410c841d10c2044c4a8894504821fbc4bb884d13565354293484d8e42272a282c95b024a275c2fa843d087e180c21189cb244a008c07e85051355210609289d71082090c12289871339210609289d70bea110421f81130c1623b490a88d1043226744e5812513ae17d42d380fd25824f744dc45058e4239cc46a85048aa704944eb85f5088210fc2a98423083e26744dc821910c22544a4e4553881204944eb85f50882) (ReplayFast.packedGroup 6 0x1b9c1328d71132613341abc7c304aa01542e983fb0bde4da42a38591186109c67d4811f13ba180c21084db0fc20aec20383a10c0a1fec3e088d9131a1bac37e850d0ac21db42a8924306ae09c425b88269927306c6218707184d263615d840713191bae3ec86eb2771321e21082bb11b2321c39387fa990f108415d8407263e0fec394874b2c6d320e15d953d13b931ae03e92b098d358e43654c678df24daa62ac00319fa311e3668d9c98631cd415d82ef05920a5c6d08d45211e0014b0c90a8980f1dec62348278c0a168c4134b5f82f6085a59bc35f05c52ba63898b3c94cf1e5c387963c94bf198ca38484fa42a106c3f6483382723f42357c63324f11946a788c8a898f1cbc860423b847620cc4278735080e10bc2118129083e0f9c1d082c90d9602ec05384c704d20db49578b36898f0e84203842f084604a436580bb0d6a52ec39a8487083e0b2452f86f9209e3b8432885911ba6116c35784c70e651946386865094bf10bc21181290d96188420f8485166d213e203823b085e108c419841f07d20f9c1d086050ff639e439781290d9602ec427870105ca0a9c533484f8e5e3e2c86088350e2a1c4c4278c83181e461c6454833906608ec1d08407085e0f9c1f48423083e297c39a812905922ba459bc41f211e426c7c5904514da4204ae18ee11e52019c86090c505ee0e061c08c8a94db0bcc1be9331052120ce0c9823b0742101c21783e707d2108c20f8a5f297604a42088ae9106601dc97f924b035a27dcad8908f1f1642ec31282f70b0e29b2574c3a10476101c217842314cb04a43654a5f825218143fd872f1cf2423c84d8f8b218220d417b871319060ecc645483384d6400a0a2c60f10660512515d49d166d286e3c7863b260922062868939110202f24f2c69b2875278615e80d0928f17ac28694fb0a82057c3e98a1a9273013c0258542910301dc03d94688f2b162c4f2472d982a334c60346ed97624a245d044eb894213aa2f6d39d27820ea22e1c7392371155625b84bd00aa1acc2394231837e08c223cd2b308f113aeb168479856628ac15542df85660aac334892a84770b7c11d84790b2210ac1e588810b220f2c1d086cb055217b42db85c30aaa431453286f909d64e4c98a90bc8bdb18841d086cb009216441e580bd003e01ec92582a30552002c286842b077e101c2bb8a650df2413c172933f26ce0fd4a9f4545a11e42cc840960921810b7e11d84790b220f2c1d082c90a8a04a48478f8b0c421b2c41a82a9053a0a8c02490bd017a1cf403d90bf0d720b7a2a2c23b08f2164421586031f52136c71c936d2496566a257c4070c063ea48a484db037a4db433b85c889533e4c84b81391da911e6215840708f24db409495470c06452471c8677266e566a23cc3cb0c0a08ec2d183a105921b2c14e82a3095212bc16fd08f1f16420400290b32c3642a211dc5ed0a1a0b7c21583c5077e0f2c20383a104761ad44f081290c42380c23c86f9209e4e149d18dd326ce1e54a7344798d960a8c14e86b5090e1bb43a5908f1f1642f48408005218201ac32a8478847717b416f842b07960e84440850d0fea10ac1e283cb14ca1b2c37c85e92a3a02f400f807700f64cfc2b9823b0a8917b616f87f5085617b2376c0b305464d422f6c3c50e1a1cd41e583a10bda121c35a89e102521b2c14e86508bdb56ac52f4485a6f2257c5af42df8bda143428c842b078a0efc1e58407074212144f081290c421b2c053829d01660aa41518947270a116c9d189f702c21abc49c8df50e5a1bb442f82df14cf2ba47c549478166101c1d082c92a2e251c85d8dbd217a001401282bd1b0e451c1fd90a92ada54442b9448588560f2c2428881a6da04a430191491c7202f4acd47af892e3592242c5ed0a1a10ac1df83cb0742299431086cb01de0aa405e801f00ee01ec99f85731a2212149b38771218117b621583cb0742299c4f0812908560e841e583c514ce278430287fb0f82062c1df84070d96029c05982a905461cbc3d780db13ee17b438094e504420b941f794db032630c428a8567110130c603389e9217522062e9856d098211d485d958f110227a23d7d351131642ec86187af2179278620386031f52136c0de963301660a8c4f081c3018a0b8a533d0bb14ce423a328d08f218642f48408f8b0ca237ea52fd0bb1862162c52f85f50836341a618c70d21761e948614a678b16299a4c6d293131a0b92535c10314d52d7ea9981c88ddb1f0c3769636904f42ec8548ffb104e3b32579c4230c06087c26d84e9019a155a578cff91d4a3b1c0f58ece95d324f441a4a5b94b6304a4a4c62f129129fe2e685ca94db302c9a98c86927b24f453691c10e76472a536c7390e7a470a535c1051951217e110885e94d34edc1734a678c0a297c18e8b5e94cb1b2c310895f21b51d662ed85d916c90b2e20d82ca82131d64084873294c3040c0838b2685970b2c3124a5f967e15ec59c4a5da022449c0e8905c8cdf0ba433782e28b97172c3b683fa94b716b4620484f96862c7459e884f1675296624d84951de9295ea68836b25511f463e8920692ff17ac4bf4a538742431a528c4392b7d293e476921b15262a243f38a84949b2a442268a8e9497060c9d24a0da6f24bc2500ca0d1401016e235867100b529260be93a288cf1e2c23340858a1a15b4042939a948f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xafa2a2ca8904722a4a15fc3c7080e09a42d340358066101c7a383a100be00d41398e3f0066352c21c82bf09da02ec35a84a12bc50afe15f8a310d2a565a276c0bb0d6a096215fc5f509d900ce01a82731c7e017c1d082bf00664914093c1270a8a283c11c8adf1a4a29f22a2c1270596176c90995dd0f3a08e456f44ed8c1611f6477921f08fa13b411c8afb19a62b5a15fc757057d13b65698cd3158511f65508cd3155d0afe019803504e638fc02f83a1024e0b2c2ed82bf13aa08e42c58a7c85972abc5418d2515c50afe2fa860b11de484c90f879d15aa334c5714033a9de108c203842f00be0e8401a82730c0611f421c8423043e101c96784db037a0afc96e870f1c7237649b682bd05c6025415182970596121c2c8909121063ccc0198ece85971cd416486770a890afe02f847d087200d41d08a7b0d6a291caed4273857e13b4a5b805f09da0afc01a83a10e66101c75c86f704e622dc21c83cb2a1625841f4826b05d2453c4af92b305962a22399c05f09da352c40044ed857e372c15f803500be101c1d084ed0dee39f41398a2125c21cca276c2bf2a16108c02f83a109d91aa6348856c88fb105c23e44ed8e1a1bfc4ff85f50d52182c56c88ed11de456c90f87ff09d91cce3998752857f0afc20380351e8e017c6a587f513fe0e84413925d0822280496e94f115be1c845624827857e00d402f8d4b0fea20061d08a85083a27fc54d8a011416202c96e8ac30fb31c8456b46a994ea2b4c56680b1158513b65038aae857f00d43fa8407057e0f14134920f248a0fa4af582e506fb56443a79304857f017c01a86ff0fea27fc1d082bf0bea182c47692150e6a0b24302870d0fb22b6484b90cb09da0ca42d1879b1106121c35a837d1212434448e86a9215e4cd483d47d9a5ba48ac20d8a9e8b9322a48f142bf806a1fd402f83a10846483c38682be89db484c2768ad28aeb17dc10644c7809e11ca257c5d9134911f620d8ac488671c542194367894256ea093ca9f158a349453a403594a6049c01a840708f900d601a8127098e10ac09483c50796180c26d81bd26da12bc1b387010e1a0df229bc423095d131e093840708fa00d4093800b00be0e841e583c514f628842f4936d02522bcc85d447d885e108c094437d80be0e849c282bf8492062c2ba412780be0e847d484390e5e11f48608f8b05ee423a01ac4072946049c0948035057e0a841be447d95a22a7c1fbcd6d15950df677084a100be0e8403390c1217a423c39d8af8857f0afc093805f07420df21cec47b1a8a0b921becf8b211e426c84082f3158a0df429b403580be0e8401a84a11f16423c39780671bae430201ac39d090e017c15f812707420aac1598ecd1f16423c84d9081006a42cc179868b1b0a14da1cec05f024e0e841ce84a107ee3b3485984910926123485d90bd21521a4c46243f795d62b945638ae712462a921cec05f057e049c1d082ab056611ec7668f8b006a42a4443848d21650afe0938407057e0a8c1ce807508f90e7615f829d0796049c02f83a11f16423c84093a705e62a7c562819b0a6d0afe0938129073a0f141e5842b024e017c20383a107ee131c2fa8f8b1d9a36f48479045274e07740e790bb1ff616440c6885f057e172417b82f321824c4484045c995862a7c98d8ac48aeb2b647ff44c7824e017c1d081931f16423c29b82f7098d14de5648a9f119e2b121fbc39d0796049c02f83a10592181453d90bb1f163b342d183f7208a221c9d381cf1ff614e429b90c32152197424c848d217a42cc14f82a50ab2420400290c505071a2414143f79f16156c85988870926123485e892d21510e76093805f074256b413583f7053a012402790811e6242a484780051f160bcc1ce43f78796049c9bc826b2b5a017c1d082c907ee121c0028f8b208a3b3403093a70aea073c85480591ff50fde1e5812700be0e8453d8a4f0c1d049ea778423080e10bc7d484230c06087c20383a1078a136c8a481bd024e172c2e48801038638e40668dbd0cde174c1fd87d907ed20069b68fa887ef4ebcab841278c06108c26d8d4b1f520fbc203821f07ee049a1b3d385274a0d9c0c3471b8166117c25c46fd880e1bdc37e8dfe80bf017c52946fd854a0b9233bc40701020ddc33b863b2c851bae2f993428bdf19dc17145278cd60dd223ed2f726960b8a1afc68b08f90cdea4e8b508513107c19b4273a5361c6c2f594ec84b30f2c159423b857649f414482592a7227da02fc23b0dc208eca97827304761814633929301de0aec20382e508420e843f089dd09ba017c6dd835e80bf36ec02f44dd98ce4a4c15d84212802101c17287fb24ea49cc06d924724de1e4c14b850d263a4c9c992833b010201f446c85c70aed09ce11d952f04e50c8e9af931d0722321a139c23b18aa108415d8407074218143f084dd0bde017c1af8dfd04e6149c6b8405f8e6a1f8421082bb05de101c16486eb2aea4c9c40083fb18d655b486286fd052e264c3a585c9211e4114840805f06460e1c47e46fd857635c46d0874b28011bae15d840726be4c743a5829705c917be3f08c5508420aec20387fb11b231a4aba932706760d7ca16433b88420aec203833b24ea151e469899289bb08ec62a8421074209c4907940b0c06108426d81bd1f52047c4ee84dd0fc20aec20386050b9617241358d2b0e96) (q (ReplayFast.packedGroup 6 0x806100801106ce1bb428f891d0846180c7d4811509b6070c0568ecd02b2014458481e91ff51cb690f94ef248a1cb228fc9d5248a281a1b3c01104021bb42ec851f0af2106caed86250f2e1c3c39089e90a1a1dc430194ef28ee0d9c26e47718b162c9a28fc60f11da485400882010dda1cd409785d90bea106c73987ef0e1e1dc44f684dd094202e435a81590a3e0d743aa47718c1e23b490a8e7311de487c37685d929de491449346ed8dda1ffc2ec85f70c1a23b490a87710b1628aa376c7ff0bb217dc30688ed242a486c675922b01fa1bb432884f9216656e485d46ed8bb217dc30688ed242a350c3cb921b27a6064c3ff88ef0a7a1bb23ffc5f70bb2183447687ff211d24262fb8baf176226245d048cd971652bc5bb42018bb2080446689430bea106c306862511da1c8490a858b066d23361008011119a24244ea8a078bb23e5c4fdc75118111bb690f85d90dd924260088201119a183c47692150bb239cc48489ed9f2e1d4461349098c1e23b490a8e7313da183c47692151ce623bc90f89fb0846180c7d4914909b606f44848a03893a28060c889ff815605624fdc60f11da48547398c92919b23342ec8b09012e2e8a4eac60f0bb223bc90f86ec919b176430788ed24361f9c90a8337012e2f1a100c5d929de23342bc89430bea106caed86250c1a1e5c38788ed0402272e2c3858b1645080690d8ceb27a6064c2b9939d0401249e60d928918852336466892729de183c4e0c8ed134f48544bdce731705249e46680110bb2183c47688ef03fe486c3f3921f17da4a245dc4909a95e334c63048cda9de183c477921f0022176446683bb0dd923365bc860f11de487c476841f00221764733832f0dd91dc61df88ed083e10bc1ef8e6681f7233407d8fa705ea3e6a26ed08f21820bd484041138dae1b6c59a40c18dae1b6c602403192123ce2008c031002213744a185d90836189439085f50c1a23b43fa94df018228ba008c4dd00221fd4a6f860f11da48547398b8301831ffc84c401189ba00c4a6f860f11de226c47692150fea10242ec85f50ee214642f5929b17522c2436684c329e651f401f89a716f2086420e8d4314320b740898761018204340ca80108ee3181450144dd806217644938943083618943b887210b1213724a1c58b0b0e2ce2493c0310f82176449385eb0a1a250c46e8baf0c1e23b44b6d21512c32de49148ba891bb183c476921511b9250e397821f0846180c2e98fa909b642ec57990c1019a156c3b884cd145218c4a0d49278c0a28f248ec58b1639217e2ec8b89134a2de2008c80f002100c6018885f081217642fa860d11da485448e949d08622e8a48ec5d90bea18344769215002e03dc7398a93120a2e5c18c8f4a92132a2406b8b8c920b035c5cb485f8fea1cbc2ec85f5120a18342c5885e920b183c47e8baf25f22ea247ec8ed242a176446ece73134a2faa42fc8ed242a176442f8b08806300c486348d988362c72411c905118915fe2ec857f11da208a2bfd21511a20cdc2f98a0926c21baa018c7f5006215fc2c588878bb2210c44384dd11da234e2f98d468aff15fc2c890ba8aff1fd4018857f077e107c3028ce6919f1c4c607457f8bb2183c4768887242a1cbc2bf90c1134a233a2bfc57f1ce62312467c7130ca1233689e911505e63f3a462cc13012e3242443d2151086217e73984dc90872c7459e8d6d168500c63fa872f025e121c3e0821f0846180c8608fa909b604540e18031015a3b3442190bb10be17ac28684630ba653ec26686c100a2579a42fc9e90e421c4c4fd48438aba156c86290b30d022372413c58b0b0e15f45ad48198486562a40ac2431029200612188428ebb106c4b64753882e2702399c74f1285049618d881880df01bc09246ff919a2bc2373c31b0eb9134e2f9961082470904091439b8736559a252c4a509a5187e212861e8cbb19744bd46bf878a1c3233dc7e105761084afd8407166d18f635f863c824b1a240924677ac6e37322bfcc4119ba33cc2bf80968b974ef43c9455f924e52ba228c58b25b90f5e069815486a717645c041f987fe0edc3bd817107ae1eec3df835303f20114228844d0cf6157a2d3c79d2bb513764d28b68888b162c3a88a3e858b1c5c36d82c487431b3439f43578386136a19cc19124990c2e0e182368597106c3908e9b0fdd0b1618d8742857f162c3a84271a942183a11dcaf90e2a2b2a077cadf2b822bb202fc4cb058900ce15682b3009a02f200bc03328d600cc37080332a5e00cc87683a100be00cc13880170476101c15d86f905ca58dc32980ef0fea108415f833928020b2c18586f313a90ce6286821f0c060fc41fd833910be33e4a9f42bf88721bfcadf423b880e194c077842126be08ec98e401784e21fd4019805f0742005ca7783130bea5194ad789cb1541005e01990ed00661f841d0805f006609c415f87f501fa111408f898d0dce13343a589930c06101c13982bb0842172c30289dd1a560a5c00b826506ae35c2222d5af0596275419dc41d14310afe3fa935f0e1e56bca228a8c84e300cc370803321da00cca9780330c0a09c415f84dd0fc10afe138803308420aec20383a10c0a1fec3e087e11b760fec19d8025002e0ce499380f3088909ce0018c472bf509c610f8033080e320c138403595f629f40588ad6806709cc01980350306) (ReplayFast.packedGroup 6 0x10742fb85d90c1a1894aed8a1911da1c3c07e921b27a6064c3cb83170f3a2c32161c79d16ad066660186df18990026004852d0c96002400b819905860b3c07b8b8905b63cb418f8b76859f0b0c479892911de226c44688ed242a066400480170bb200445568a0f153a577455386db0bb2499c93886e90e2653cc3cb83cd07aa1cfc167861f0f561e8c1a68aa085870b0c4768009002e486c87480f7120a3cc2161c8ed242a06640048a9924522a4a114c7f5084210ec16187270f3e0eb4188819304510b0e3fa828b087506660048605098a06640048017002223bc90f82c328162332161c8ed0c0a002400b80f7098a0044210953107c210bc90d921505ae0c1c2fb92ed28ca2a3414e959e833317642c58d3881c3045c08d802e8013004407081991712162c2ec85f5057e18245be88ed242a23441618287077e243c1888a6700110b0e07e8a091705066612085f701c200442ec819911da486c97682c3179a35b45e342c3848251920fcd465179d066612085f70ced0386220801101c209040cc40e1802211040708199a8162e2a070c5f70882176407080110ffe17dc39a8421025e23b447788f124364854a98888d11be20fc40692ed27a60b5c1f082c30332206c5c88bcf0b161fd449b83c517660a2c0fc84771791206ea3280108fff17dc21082bb2a6217644c746778bb20382220c0110c0a162c33b87ff0482030c2208b828fff162c2ec85f529e2182c477921f295e334c33dcb91248a2e3a33bc58b0bb219dc12085f50c121d444778b7d243e49146698b7a8cef108415d87e10b161ffc47688ef1136487c40d8cd31046210c33d80d329e61b346dd867690872ecc6928b7a9047491472d8b7a903754c45c147ff8bb234e2337d53128c117160aa8157009203e219ac4210576101c2e285c707f60c8c193833502360644337475d918621ea38bc7170636206a231c4631621111638b8c42802311140088ba68dfb09145484011888a2c440088fa901fa53bc20d84450dfa537c5e28bdd040244a42d482be8dfb00442228be517ba39cc4a5921f0846334c9078bb6802300442228b1080231114008846384822e02222c46308891bde91488a729e5157e1208b78893b0c6c15c841909861c5c43e44638022157c3ff86fd0dee17d47d480fd0bb21d742318017160e360458c44638bea3ea407e84230c06136c0de9149081212745b48731129e254443c88c30dce182459885792a2606444f4858716b2118c4a347ff8dee23f237ec6f70dfa3ea407e875d16251bf630285f516322c6c58286d7245a56046cf894b0802030c90f8b0b04d24c3c1e289cf241d1bde12086f71f5203f4a7785d90eba0afc5e346f78bb22e2439885f51399157e2af844580222c242ec8241088a2de22e5c57b0a39157e2af94df0ffe23f21b2c7f5081239f437b8e3f05ca19cc1b285cb0df91ffe008855f0bb2090468e841f1045157e3ff80110abe242447e8fa901fa1d745988b6b245e0cda2afc85f10863ea407e875d17da2e5c2af8bc690bf0904a77858b118a2e0a3ffc7ff002e217c47ec8fd16092426a7792450bb223f458f8b2d251224ec90a8e73164d23f64e28b12918b1764443c5f305951fa62fa8e9b0fd11ffe00885d90ffe005c421885f8846180c8a484db1f5206f4501484384821764411c2bf16f91ffe12094ef248a2dec5c592890f63269c49d47958db64f223b8c0ab055d0426084875a8a032c1c2808b128e5b106cabd44cd88121f043018423043e14346f785eb25361ec42e986e3099a033406792c126e91bb61f48d1c8ca3334c5db457f8e5e1fec86a42018e4227d2008c201002215fc59d8c9b194238b447692152452527460694ef191115fe2bf8e7312a2230c307858b162115fe5b18cef0e821cc228fc8ef243e334c9228c18840300445d382010022147ca6f94ef16ca33642c595b129e1147e5ee82391701080600882011676326c2f985db0f8e162c30594f111da23bc644921b242a487c39693d31a86334c0c987970a7a3202100c011040253bc2ed841b0bea183431288ed0e424854a4e8cd48403004420d85db04022c9461a872108a1080620d85db04722d8c2c58d250246484c16e8cd511de1e5c0c9921f0a7a334c65b410992320422077c58b160d00460778201002e00442ec85f50c1a23b4477921f0a3e15fc451858b168915fe0088201002e03bc2fa85d90c1a23b4477921f0a3e4ba45d8451fa42a527462e8c5119a6107c62783bb065e399ca778bfa86cf1d445c842db81ae2dda093c58b162503be0938201002e03dc0088fa929de03f416d860f11da48541b38f331ce6241407742db8eba162c5988b6b05b629f2093c2010022049c2bc860f11da48544bd847d8bb220544718a92824f049c85d8795141d049e2ec85f7102a1834093924508f90d9e00b80f70af2183c4768f31242a39cc4828a9284030d9c28f8b791f5203f4a77851f0402004430287fb0afe24fc202858b13a9147e28f8367040219443768fa901fa162c2bf46ed8b162c12328c20111fa183a28fc367040253bc42f436786ce147c2c58b088a3f0d9c100851f044a176442186511ada231228fc01104020d9c30287fb1b9224221b3c201002217dc2ec860d11da486c20c822b03261f9c477921f242a08944d28d430f2e221c67b8d252512162c411853d1985))) (q (ReplayFast.packedGroup 6 0x47121cdc83d05761f8421084070bfe165402185b90b7a16fc1fd839b263a264c9399275248618f492b82e5029a0a9425f439b87220e6c3568570860f48ac6c9894b0ed6226c1eb8b1282272094089883d08761fcc6d4893b242a0c1c582443b88762dac5968b71098648a420e85dd129644a444d83d781fa0f5a412c5ff1047179c3fb861c90371dd44da480fa326113458a47f388062c1a325c6790a3e192c3b5c3cd0ed5192e6d49581127623443254293960a19e420e829316111e8e2008b0a8a3f19e45b5851f16891d86af880c502591d2e2268f568dfb03f489446a392764854351466f89861c848cc9129089a043c59442898bfa0a2226cc71316250f5e1eb84d885270a4c58944d5a5ca2a0224ec5dd09861352191c7150527130c24e42898e42043c01342658576101c10f8323051226343a5829304c90a1690783e905090e0e1c189688bf709a41e2920f1a425884af543578c060d5a1a5d4a5065a0d2a24ec10f22510b5e2fd849c85870b5c58b82c30cde1fe4a35466f8ff2544ca85841f0ec22c745938b210e421e7486a88ad21890b0e5888b1705ae1e8c58882c327b22c1416187590ff24f8c20283e108422c6c58585e10cdd0b0e58887f905861bf23d1c7f90df90b0e3f987ff0ff223ac1ac83c502120aa40ab81592be20314096960d1a36178c2ae87a3058643123ffc5ff12491fce1df88ea8f471c34585877712a91daea138b128ed356843ee875a8ec32c2411c8b128d5b1dac95e42d7962e0b5c58c87590fee1ab23acc7f728611c9e93a926f21891bf629d94108ddf431441890cb0f524342374d18f236a125c78346e3a57e0ddcaca46ad8e5e19e486a46979dee3be44b746578d2e4e7418845279b322d4216bcb1716222c6458d85270e120b5c36b865685af2c1c20194af1276485416b8b090d4739cc58942d788424f64582937305ad195e07b8f350a7729bc06b8b068a4f2c4458c8b1b0a76195c2938b090e2a29bc43a8b0501fa355a32bc5270a76195a33cc71515d1195e5848ed914dd149e58d85270c4b2c146ab80fd10e62c4a293c527163514ee5888b19163614ec3128b09160a106c38a8d57162603f4a134651964e58340e2923516a1192e58e8d57167a03f42fc8a088c4b2c6c29d8b0912462c4a29dd3d9160a149e15d84210dae000c20386f32a6224eca938b0b062637f458692bd0a75147e26187f2899b29a41f7852688c71a8c35393f48877577c5ba43bda43e20b21b3c58b10990cee1de948a866b0fbc1f0837085270a4c4c94327823a101c3f0935f263a49d49398769052e3682114c7131cd5004619a8229001200441938462845308a419ac009162108a60088229001217d471688ed242a527423b8bc4845308a40048b810b16183c476921517ba48a45f1432780461bf215fc19f11dd08a6114862500122c4428f832700120cd4204843b05d610c415f43358a3e0024ad883351b920afa19ace2d11de487c26643278022147c114940b2b62005c07b8f39213200245488b81026a0cea114c0091622002400880230a3e108423185f5066a1f04204893706ce1754175943d17021b3437186ef0b163494001860f178a0c9c47683ef243608a21b3c0110012008c23185f50c1a23b490d865100120044011851f08c60cd420483bf126d0cd601185f52b6238b4476921b0ca217d471688ef243e23b490a921b084256c401183350e6a0bbc1b386571702086420e953127a633ac9158d43056e065438e871909ee20945f2876108061f3c44f86dd04a221ac9f9880e866b108415d940b2b6238b44769531066a192a312c0090c4919de201895a8c4b1bf4588451f80122c443fa95b10a3e0024a7782bf857e2f1228fc7f50012147c2318009164a10742fb8b650eb21834aed88ef0f3a487c5a78cd3248a2d1a28fc7f5001218941209599187617d42c5864b0a3e182232bccf1186a295463a85db0cae048a312c0090bea1fd4ad8860d11da486c31286518c964bb45e2464b857e3092312c5f50fea56c430688ef243e4914266c65117c90d9e477921f11da31e45fe8cd322060eec62f43359cb62e02004c00906ce0cd430180110852489407e94ef0c4a130c58c84cd161918961b38b128a0f130c266c41711390cd60088335002e0d9c583940b16362c4c6d98a6e86cf00241b394ef066a09142ec844086cf0cd400b80f7099a0d9c06b8f3086cf0cd400b80110012176432588ed242a17d4077847706cd133619a8009002217642fa860d11da48542208477838a0eb2220c2bf151910ee3fa87c10c06087c2f584cd287a1b8c4f843ad877e1ab219ac0090c0658c400842cf81720562004c009160a0b3c29683ad059e004419a80090c0a2c6421d80c316321b6c20e8b1309861c4c37b912901a603f40aa443b962610742049339075e130c9148713129a44a428b80fd044e4c7400c8277254a2c321d6c011066a002458d84210c0a339c3fd93e3080a2c2c38383bf16190cd6167852d0022502c0088335059e00242fb860501862c6ca57893b242a48ac6a193dd0e1e1e5c3728b0c866b0044a05800900221764a3587e116262c6c2618335078a2c2a19ac5f70432181466987071276251458692150b6a230c19a922b1a86141c304870f0f2e15e433c8992862f19b43388e5e860f48a458942d7a8ca2c32167c0110012) (q (ReplayFast.packedGroup 6 0x253407e851728f24c7216bc21d28162f840138bf5170e10741d1421d85ae08745de87f5004e39f471f8109039653940c582c50212009c71f952917961e741a5901c843b2ef416b8109043a3ea407e8bcb17c22fd45d68be90826509210ec21d17e90b5e013840f2945042616b853505ae558408442d785ae009c1a8c70101da0b9c83b82a302b10b5e08493d7004e042416b825124b90b5e013840f02120dbca2783a105ad0c8e20e832285af009c2078f47079602d497592610822348412d8bf517962e1c2b8879d0fd6253c408894d0a2e1cbc2fe8351193e321465282d7065a4d0c851822707150d462b8879d0fd62534406894b111a0f6c1a883830ede35f21edccb9064633021d0c027081e0b84a2780e3079602d497582ab1aaa055a1c1c79d06a21dec5f74351865a0ecc1a894bd0f750dbea29810886cb02dc0ac434b8dda0d9219cc41d05721c84087880507060c12061c7f5296d009e06180270fea372a185c6c50ce90bfe32b92be8187030cab0802683831e74445834e8377288c22340c3804e537c0dd8c01038231bc63285350586030c8c341bb85fe009c29a84090fea537c5de841705860ffc9f1879d175a0ae40dd8b8685ff07045e542358c060c2a0e0c901004d069e21381c1034e08d217cc4212a11009e0138bf483b7008c1e98c4883770cb410c83db12ad03663b781da804f009c204944f01b1009e06c840905fe0f2c05a94a324be10bc1f384110376009c62c8c010e2a17f4916894f12a224a4425836f18f6043c191822f18ee064c10a820f0b320dac18181db0d4e0e82013c409175a497c05a831b0572009c5c341bb881203641e5925f29461cbc2b8956b016a06ec5cd831b190a304464782d707fe17f4915879d1296460444684d502da0d2a0ddd12d05ae06ec63283b318dd0b5e64283b3191d06ee15c80270c7a307a06cc0d91f2e036487682ff018603641e281bb162e2f2c1da879d175a0c6c38a821b93ae44c20ddd24501b3086c01180d8834f06ec223815481b30bfc06c8b3318ca31640618423083616c4637832d0762180c26d81930f3a55fa06cc0d9034e3ea408a84e901d627fa162c3b10b7d069e5de956b0b62069c10ec5710439069e1ff8b2b16822d542fe81a6849b16144d940d981b2008c10dc2ff162e16c45de821b043b2e1c20e922b1796556c4a6421b8e2634b461f40d981b215c410d8c7718b231ec20d942701fa3ea210dc409294615c43978bad063638345e592351296253c396892919720b1466040d9962e0b5c6008c1f182230dc20d87150db60ae41ff8409294630ac1d8832d246a1e7417c894b129a253c13c886d0e5a145c3b98779296216cc10d821d0712036435e824c85af2c5c20494a3067215c416b440d84f21fb219ccc6518b231bc91a879d129a145c4ab42d7962e1024a5182d724561e744a6851712ae0ce465c42d7991e336c16b8cd685ff10347cb82fe881b0bfc6a5840c8a4f0c6c84a440d85fe008c58b82ff084610345e585710f3a105c30187eb09b625340c9851713322ef2206cb17177a1cbc1db8571077e428a17fcb9b081a0bfc31294d518221c5418d94d51d19103617f862529aa149a1b7c40d06de0ad415587870f021a4c95e92b3093e1ada17fc62505fe1024325944f1821192e2048c1f06360f2c84594a3076630aa17fc625058e192c5de8bcb05fe2eb2325c9bd0c4b18945c3463d98561cb444846258b622c5c6928bca8b7f0edc65745b18812528a2b8c7152a3114ee1e788168a4f2eb44b98be88a3f02dc72245018b26085226ac20f0aba085a24ec1172b0d10fe10a82b30af210fa21ec1b91a790f26071819113a2027410a43a3803203f4a128be883671c4c0d99426804f1c542fe88d7004d0c1e0bc8306835f35541d141a9921a04740d481af03224f1218ac287298626141e183148673319464282d719810c5608d8117132a00ba183c2bb062a0ce2128c3e907ce0f2473c424f849e094444f42c385862c5c0848b11060e10f446580f70a761fe47b3443d96220c1c412843d044a189458c443d9aae03f4a778b6b16ea141c5ab4307962210f4537830716361fe49ea8b150eea13549f1946b080a127226ac43d14de0c1c58d87f927aa2c543ba812907363fac35f88ea860f502ca258306893b03dc29d89aa887b2c4426a8825163629bc58286d7083a2c4ca558141116910ee1d985b087af1c5418e87d48737298459e810516390e4620e88d8860f140458441138e264fe2084cb170586044c3fc8359086e0ebc2ff93d50b2a249430e87690baa042421193d929de10d420286bf060e2d9459d8b4f0b622d1a183cb0d161e2c6c40d8b3f0b622d2a084c7f906b216541818b110ff217fc9ea83590b2a1da4492810912b251ac2088b1b1b961c3421e8b670cde2cfa084c7f90bfe4f541ac85950ed2249421b810927c610143868b1b10362c52084c1090552055c149c76102b1044e58c8b1702262c449ec86791aae03f44ae82250a3e192c3b585f91b522cf449d92150ca1044e5888b170586044c41282930576101c41e839b06060e7418386cd0dae495c5b58b2d16e2034c91488a709390c1e005830305261f841d782bb28d61084203800308760fec183870f0e26264c5938b67072217f435387750a4d0c1e21d85e10606203c1839273165224ac9bf86a70eea) (ReplayFast.packedGroup 6 0x175c443422d82f21b9c07e822c83ff090c00b8a99150e0c6c15c82891525025e01683a104a6025c0ff8825078e030c0bc8419088a1d84ad5822d01fa28e467f422d82ae055404e844683ff00b41d082530bee1514723884b12a239cc6a185b30f2e276204bc02d04a60e843768097024f08e45f5409792fe1f6421987d1147500b612983a10292095c01682410022025c29a924516362c342ed94831296254490f88c3024e2c540ff830309462c4a0ffc50d08b6164440f8a5705aa1fca093cd8b12b61b3414287f2812f00441208097162a20849168951129e21e44a5921f0e2a10642fb8b13021e08cc31283f90c0e267c2fd8b1a812f20849168951118617dca5c402d8742094c0088257005a14d409384190bee025c40b85db19fe182c08781ff11d9025e20c85f70cea176c67f860b012e043c11688ec83ff48540ff8336845b07fc5e3402d874200b411681278472049a116c5db083217dc67f860b021e23b490a81ff08cd00b6208822d021e2fb4008802d116d119e19b8097245a3372208c22d021e19f423384108cfb08b40878bed0bee19f49e686cd172e367c5f5467d8bee1f643c444118b16205a116c5f7083208b4425895109a9095e00883a10292005c12b8535082209041218a731506100c53e8339248a29e2208c3a10a8a004429a84110bb619d611c8bec882317dc723921b11da562c903812684af005c12b824104862a04539831b05720a2453e425782521cbc8608f8b021e040c11d425387420524129841104ae2e041e384050cea030c922842f088a0fa418194430ec21f5433e871717fe309c33b8c3c8cfb1c5c6214675878e1814672897f0f0e19d4181867d18821c5e2c388868cfb17d433e457b8af60b2a33ec587005119d61e3844484af2e0433e853517160f1c20286750a1a17a42c98183149648f49548213001624e40db89d104ae132490792cd07ce15a41b682a71fa919d65c190ef0ce919f600b87bb17121c5c5bb44118f02104406187d50aff17d44e0860c888b166443a44118c0a10443e3882d0afd10463028411189a11142bf441192fe1e1c1e3840510d615e4217841110ea19f451748758d5602dc1b2815710db18fc10a486b92fe1e1c46e47898c1623b490a84d48f032e043c0886b0b0e15f43c48a4b145e16b4552486b90d614d43ea80170bea21b4305840311de083490f87892bea14342c98183114121ae29a8b8a8f0317d400b886b12fe1f5443a878090d71e1c43589a50afa311243ac86d10865844556486b88662e223c0c9a51899094e1d0814910d6094c00885350faa1e02129c0110af2563c12989ca90e74e1418146758bea19d2436ca9d0b5a2ffa435c86b0faa2e0c582858b110d1c5e5c58717170521ae436801110d6267c5bb486d971217d443593cd0d9a367a435d58f10bf17d45c18b850bae0b2a421c5ad170520b639087151881209611c8bdc90371d445be47bb92fe1eea19cc2191ce6252c4a7895110f2212c19c481784722daa407c10f02062bea3f2c58719d11f662eb823917cd1f562ed8b8a8f772e142fa85d70afa0b2c5c1478993d62aa23c3c5d717091e0e5f189c517d51e064438b828ef3162c2be8b1912fe2fc23b9c5d717e1119e51d897f024d0e861d08ba0877b20045d443a18742052423384050bb62de41de8f471746520c3b5c94b243e17ea1decb79078e10142ed876b03062e34996925d17460f9ca418371077a252a3b5d32d17562e3433b8ba28ec3164ca4646ed8c0a1f92355c59914c5119e1d08bb10186119c20286ab29462e8a355c3c70c0a1aac6c88d3e8d571d442eb8baa88cf25fc2be8baa877714d400843a197420524584855f16f2162c1d0841f065e0eec733933c874334945d142538bd2116c28693850d56119c3c1825312cd05261d08f97174105160a482d3028908ce18d82328d8b18eca2846bd8812497a1d0cd4b07411ab616a82a328fd19d62ed82ca87430e84211860300223ea426d9149022a06f40e1844713fd0e8633a92eb074119d633a8f97151519d67cb8b8f1aea2ee2316d3330c5916265e08b8f2c222efa1d0cf970c960e8453b843908361f6422843a18c960e842c48bb88cdf57d45c74651a6da581a325cb0b048a2a2a1d0c3a114ed18f690f86cd261d18d61e2837087b70c6c1ed4625918622f4908860889ab39cc26a45bf876a526a2d9d3dd178d162612285ac89ab1cc45f544a38be626fa213c5cf1c310f6e2fa87150db64a121d1c58b26dd0e862d68b488707176c5e0434f80924d121a6c5890c1d096e1a6834f04b605b415a82170d4215e43df4351850e02d49eb944f07c20d421b7c59316bd0d461e5842109da0b7c187434b8832517216bc5e9134106ae0d59514858b043c11942bd9e0a0a3e52c86e8843b3ff47f681dd1d4907ce78395a3091e3bf2056c0151ab5028605680a1005d009e33f83e9081e10ba00cc02706a200620edc1db03d607cc75741dba066079c78a418982b2055404f812c82130af40e140198032372c00c80270212072c016c40f04d20f144dd863501d20624198802c83130f1473c83e9241d00b60c493cd0f1226ec6b381910666027c4d8828f291d0066013821d2816076c15d821f005a0474251890d24ea0064a1541db977a0b5c10e8027281604241628bcb17c20cb420b879d03b60f4c61f9271284a)))) (q (q (ReplayFast.packedGroup 6 0x1b542eb85f70c1223bc46f88ed243623cc12182190136352c0e5822b0ba20ffc20e8ceb27a6394c07f810102de1d440d2883b100609740b9844f011a011a36acdbf0e962e022e8c84f29e23ae45d9446b8a6a1fd45269198862f14d43fa831708d510c61158a8b0fea102451289c708622a320a5c87b0bae352c115814b0486206444585d1175e1d44340d4651799011e06a80468ba3175c2fb860911da48549158d430d02486c1218ceb02020ffc4778219083a394c9e981cb063e1c442eb860911de237c0b787510f321a9c0d285d110761b544ce488b8bee18243bcc8ed242a10743bc414b8bae2e242fa814b103618245bc887d83721cf243dc4090136352c2eb8a8510f62a64a78814b151a5194544487b8bae215c0a58875a89e2a22438c815174921b65e08a8b135e20945bd486b9716090c54d48579712090c54c484f96f6090c545409b813615e442780b70b9758140ac83cb0b95213e51c809a902702d4a2995870cfb21b410b45cb816e21b45314293816e0a4cb024509860630bc2578c0a8137026c1e585090b9606e420f94a307be0e9c3cb85f72b563a6c6a145cb8136142433e814707fe17dc05a83cb2b56352c3bb87cd127625044a2921b111e2034461860b2b0e03f412d8bc912d2064c28f85cb0605096e1d9832d04b514261e5809b0a12352c11588570372107ca51835107be0e9c3cb881316f224ec2fa884e90af352c119467d813608ac5e084031776256c5d945098136135e30286a4828f2fcc4e48bce81375584204814701362fc43bd89c70cf91156a278ba28137026c0a3840909ae1154a518bc888ab0ffc2fb8219065a1154a278baa89af1024a51877b138e175c16384d6828f08ac5df8bbb0812175c0a385091765051e3ce81468137352c204809b0f0e0f0499c8b791712052e2fa8028813708ac6a587870136215c6228c290f3a052a42bc9c916f9026e2048c210a12026c60b45098bea0f0499c80290741026e3ce809a89af2e8c1628bc682971b7c61e41478dbe2ee204dc6df1835018606b86db063e135c0a5814704be018404d416f8ef614240b78d8c8f1f19ac3c744d789ae351a412c5f70486584440a86d28fe706e491f44fd883a04146e8920711f235a442485a90af21e5c40884fc8fd30854107859f031d1f968e0918f09a23d723ecc41d11391f565e7944117911efe6b68ab88f7708e45e94789904a2e9a3b5c58705951d762c38bb48be7088c3b54481816e116c9d284b7090205ea162c419063617cc3ae82c48f07352c3c045f38be618223c0c22b16f51de65dc9271177d1dae2f485d309920b5a036c59f00d91d868b382d122491d4e0c987468d7b1af45f2474787660cb43a9419f833e252a11dc23b0e421c4c56847438e261d0a27ec9e709f91cf6476921507591c5e54d8bb11aea2fb2376c0fd2b0d1b7e38987e88d57277c54d439ba42a52745d140d98f7e1b3406c40a187360282352c7fb27ad17462e894b88d2f0cf4004467da9462f3233bd4a3172117463528746884f17442134675971658445c44467a42a5274233463d8d9a000c1c746119ada2a4a303c0bb042917ee4008bea8b6715f45cc457f8bb62e7a16dc2db1b7e2ff229ec52b071d14460828a18896704740ab447da9e22c32233cab5100231b2219c51114910e6e16081170992039406840a18142055c0ac811b088d0dc6a788bcc85ab184439442898842339a137cef70d2e3be44ba8f0084a716e4a40425184de3b72116cf95045a1ce439d91de845b47a439e91e084570cf4876800880674e740194179a4e624aa061c33d00460022054c2c11221025e1cd93a6805b176c58d402786fe2f32004c3a10292009c26785d9001202a401680970bee030c9968179138a16cc3b58bec82f327145f68b970bee52bc49d92150b65025e1d08149012e17d42678009078e17645c188c705962e142c381830d560c0a04bc3a10292025a016c4cf00120f1c3028ce5099e00241e3840502f200b4267800912fe1e0c2fb822b09662e62115c41907b500b601684cf0dda0022016c4cf00120f1c202802d02f310dc128842e8153009c2678009078e05e42ec84050742052411682530bee106414480c3265a10bc3e883e705aa10cc2c98183247a1aac10983710152064c3b783c904560b7483b88450c7a1f92219c5d90fa22f1c51d94f085ab133c00483c7265a030c2ec876105aa10465c8885717310b562ec87d105722fb4a5784030dbe24ec1c281850afa2f22144c149074211f412942578d6a12f2129c5d90afd08ce5bb8b8b170a19dc5be40978466005c04b4233899e030c004422d874208b401384cf00120f1c3028ce50bb212bc20c877905ba484ca7881930f2e14f45e6422d804e133c00483c7074205243028ce5099e00242ec840512fe3d1c2578c4510ae30b204bca8516ee21c45c5402d96ee2e2420d83da804f0e840a48253005a0f1c04b8243004e08b454880c32b624cb45e2948312a2212c4618bdd09460d2c18181930a3d08b629a8243078e1014116932d24ba11141f494430ec228e4ad58887172e2fb45e3867717cd08b629a8405002e2a1c54d8403152607fe19c89e2804f0f1c2fb8605004e2f8c9168951118633944bf94b917bd009e37681ff078e17dc4bf822d004e2e644638b96845b25fc26a894f10f208b45f58bf10ef2) (q (ReplayFast.packedGroup 6 0x8ac3068243109e1aac6a183c1083e1e5c9c281b90ece0e9a06ac10100c2352c115814b029e2f0443580d4829f011c08080610456053c0a8940b0f12176440a83bc82a31fd42048a8b0a8a0ffc21095091d722a320a7c24328162a4454989c51511052e080804700c2352c115853510d614d45e080d587fe2a6c5f6871721d21084a84921b179e23b406a410180620974014408d8b3e1202023c6050d4a011c0308d4b011a2a6442b8beb020a43a46b4921b0f3a23b45e680d5837213f2046c047081201846a5822b011a03540958ed90201035621c8610811b090c4278a9307fe07fc43a4047881200c46a5822b008e01840468be317d62714a278bae811b018420e8029016e023436d83db01aa0406a278ba881ab1074a1286f701fa0542046cbdd2452253c43c8125289e2e9a023c4090796513c02394a3029d00a66a5822b005202341818bb519a62514461865917a5023601485db0f8e035403085f71a9608ac046860d11de487c944886c811b090c0a5884e805300a406a8d4b011a2a3c5ed853517a21764080408d805203540308d4b011a558454d8a370c1e23b490d92152ca22ec4a4e81f8811b090c435843908121fd475c85870ea22a32014c0610bee352c01481af0052176c3e380610bee08ac0468a330b11023601487c701aa01846a582430b0e02320dac7cb000900a606a80611a9608ac0148bb506062f6454783ff1db22e9421094652a122f0a014c0d500c2352c0148587036a2a6430788ed24364854b288baf293a1a020dac5870c1e23b490a85f72452360ca4e896d28ca2f1a014c5f70486215c43584390812513c2c38029151106be181961117b1035606a803104564f5c1e580b50fea06bc5da8bdb0e0e2f0c2c98452835f02d41e5806105120ffc0d787770056334c49d894124364854447880d04b6561c07e8bc7083e528c1ef9052835f0a241ff80d527ae1fd41e580610bee08640188d4b146e0b1c5d882b9294a2f3c20f94a307be06bcad8888717d906beac3945301ca06d40d742c7816a0f2c6bb849d06dd0a2606a93d70fea08ac5e0875d0bb62ee4443875107420d445d940d58c0a1a9405a83cb006208ac20485eb29464ce40a7882b0b26143410b89630a81018601880d50b3e018411583cb0d6a02ec15a882b097d097605b859f0b9503566a58b7f1a960974ab080619a962e246a58031058e2a1418f822b16f603542cf8487051214640e585f501760c5c4a5894f12a221bc41788111252230c030860d170216a422d8b830e2613ec3a28475297d0c5e2fa8d83293a2de418b8b7c81ab0a246a580d51a962dfc5c482890812161c30788ed242a17d46c1944f16f10b1e6a58b89006208ac30293d707960b1c2cf920503021fec67384090bd6107c210844f029d0b1e05a83cb27ae0a240188d4b045618143fd8ce70812107c21084eb029e011c41585090b26188a144cd4b00620b1c3c1860507960d4c1448b7886a7215c3988715129e24a418d909d0606167c05d821503261d1c0dc8b7c858f135c6a58b89058e00c42f5840904560f2c05a94a3029e0d4c2bc846b042d053e05a82b505561a4c959801f0026020c03f87e9029e1adc37d95f086a71024a5180311a9608ac0238353086111ae0c0844f92c655e429744318bea00a44fd4047816a102437d8275002a004c02988e4806300c45cc8431008e00c41158b8f173e510449d92152906350c5c887970782107c7a381b929f110c6018825f081200c42d9877b138e19da12fc22b171d093e90a9229172d05ce3df8abe81ff090c54340479a962ddc018c0311a9608ac5c28047048603fc0b995ab17762fcc4d48be6846733d49448cbe813756ac04d41738a6a0bac3fa840904861074aed879d1d722f2207fcd4b00622e140238243013628b43b9409b90022f9a023c09b152a00c60188047013603fc12783ff04be08cc2fb8172846716646a58233058b0f040dc860684bf026c0238031049e1664115870d1a9621ac4c8424f9a9608ac427824f080615d45bd424f84562f0207fc0470b3200c4115870d0136352c54d80ff0efa510449d9215150a15f43558d43078206e43cb82150b92152c2b940ff954217dc07f4173848608320a3c82d119d03fe42789a315b903562fa86748063035404d80ff028e15f4121853501ee1fd42eb958b281600c45d34147813603542be843081ff026c02380d50a6a03dc3fa8d4b028e36fc2be85991ee103560b985d71a9603542fd8b8881ab08ac6a5809b02e60b142eb81cb089e17dc121860d11da23bc43788df0afa05bc034d21b0486086418f83ff083a2dccb1f875127a633ac12787990f361c4403480ff034a20ec401899d01aa097a227cd4b0afa113c42f8b78889f175c2be85f5297221f440d431783720eb2162c84f0bae2dec2fb87790c1905ce04d8a990136051c20485d70afa513c54482c51525051e04d8d4b1509011e2be8d4b008e051c18194d716fe17dc1068bda828f05cc02385d7062e17dc12188190c1223b4227851d1762051c1e09102889f08ac4d18bc0862f352c12ec22b03472e2c5bd802b170505ce023809b151e08ac5458a9b029700ac549408d950a2a6454d85f70345011e04d8047011904065bf940b10e102366a58a8f0606175c5bf88710ea251945e140478812026c6a5814b0fea14d407b831708d6) (ReplayFast.packedGroup 6 0x537c58d421d881203b43808159085e0a8c94b4147825e0b1a06fc0290002005a015c14716f2051c34b8b7b005600d410e40b18e422e0a015c21d0836051c0158001016202dc3a080de843b051c01580011609051e015821d057e051c14983a0857f087401580d5176214d410e82bf175e1d044b042bf843a051c015421d84720b640158697043a0afc5dc42d9805608e416c8bed0a6a035216cc2390056026c16bc74109a9087611c809b80022c4a015c02b01362de2058cb8b03522c1204dc02b10862a1201ac5db0bea0d9a015c2d7006a00ac5d885db077900ae01a8697002e00aa01aca89058e1a5c16b809a8057594490d88ed108a487c094802905ae00d411c80b10246594490d88ed0052211490f8239016205cc081802b0b220b62058cb4919a6205a04dc23915f62b5c1498a7c806b0b5cad58035043a200404d83a1002e00a465480b11611087601a82d72b56106440c821d058e27a201aca8904722bd416b8239002e08ac014803485af0b5c29a801085af0b5c1758a5b002e0b5c5bc80290e6225443418b0485d717d416b8aad153e360c4a888c3002e00a47168a7085af0bac5d782d702562ea4175c2d72ca23b642d682c7243623b4307858b16d10b5e16b8ad108720fda16bc23915f2005c11c87150e5e149c55c42cb971e134c5dc425d838a2d4a083caaf020e30520c6ca6b04b9058e0b1818c80230044163c01700510b16585824116f50afe5c18293857e048a083c1070206310a147c02d163626a458942899526043c544425f8d260ea212ec80f15a5096e211938c8347068c58d424f85722012123c9a5161108060768701081e495a0d3c11d034d068e1208b8a82f71a5c585414780022c22071c0ed0df21ab483b40d58002004204ec213042a02740bd40b7905a051c609402b993208e4674400983462dfa000c247051200a40008009016e056407196051aaa13b2004c029016a0a24a3f800916fe0c0c0158bd1083a54ec2ec85a7178500260148001016a51fc06a95d10dc22f742fa8ba700120b2c71f95b081ab0354014831505de08042ec824e8403101c22a40d58bb217d401480d50bb200a43c28201178e093e2c38750840317643b540d5ab9e1e143a88ba280572e945e98b7f0606238c5e840098bea0bac5d38bdf17ba15ec5e8400189ae00a43c2800100122f343ce8417293a43144a689511a96145c4258b8919d6096c07e832d07660e2413b931d175e4efc3bf4009800200a43c28247001200ac10085d9095e290c5b9402b8052091c12e80010f8e097c2578d4b16f10026014824704ba000401583a1047212bc5ee400180521e140008009179a10543ce949d129a145c40680d50d2e2efc19683b30e8e0e240c98277079602d421f40d58f0a2f34a4e894f1022253428b879d082a0aec3f094d50cfe0ebc5df8be3065a1d1c1c4822704ee264c38786eb17d500260048029048e00043c282010bb203541918bc70e8e0a3c1e580b50326140206ac41d174603541274201805209742fb8785174e2f745e28201021e23ec3a38951032618941e5851f2ba1002612383a1005209740008293064600245dc42938d2e2eda147c41d0e8e1d4411394251475091e3708028800300a40e5812f048e214440e800125d62e22000c02900561b8412e87c70f0a072c09785f50e5e097c2ec828916fa2de45c1814705960ecc2c38001079602d47784289a5d600a212fc6bd170109760768701079641da015c02b13b62dea12dcbbf005209745f1825b0742238c5f5425d881603b438092570d2d096e1838028849f50945d4424d8be60b5a121c82117110876121851083ff27bc10e41f9876e09320d7c85717e906a60e583ba82e709141a641518af20a3a0a7c7490e65052e4138b6c82030e8464240ff83960042046c5fd0da501865798fa8808f08844f840318e261922015c1a9029100a60148d4b008e00ac5bb85f7029e01845cf808d01fd00ae0148d4b008e00ac5bb814f006217dc07fc60d11de487c944825e806300a40308b9e805700c412e80611a960c0c014822b171e2e5c0158b9e811b03fc5bb4061811a04042048029008e053c03081510fea052c55c8ab70472234c55888ed08ce0f0449b414b883a053c0a54151883a053c0b9814b8a222e5a030c08d020210240148047029e352c0a5806102a22dcc3ce8f4718d905460148047029e35b411c944f18b5053e2ec8b94829702340808029029631c43e88d6d18a6502c639414b820200c42c3859321750406014808d172e00a40238b95098608ac5c78409138a2e34a058f47173a2e443ec80d5844e1d1a046cd4b00522dda023c02904562e3c0468b9f008e334c4a288c30cb22e5a023c031005202345cf8d4b16ee08ac5c780ff008e2e4c0158b96811b00a45cb802901aa2a1c0468535173a352c0958b7681ab023401480310a6a2e746a58b77008e2e4c2c3860f049e23b2046c029006214d45ce84091a962ddc07f80471726161c5cb80291a962ddc2fb822b171e48a438989510c4a089c7a3806d8e8e2e42030d40b0525011eb028365018a0232014c02900c200c46a5822b0202035402385db0bee01b40a588a3138620920a5c5f711462a42036c7c70b3e090c42782c50d55011e0188029008e0354201859f0bb6207c4a288c312764854080806d0de21f1c03085f71a96))) (q (ReplayFast.packedGroup 6 0x2ef2015c5930c9e00aa050c2e512ca1d3c50d409b84c20b441698f3a811b00045de406d80da30743ba8c2280db1ddc60340699dd23eac09b84a8806b00d42e488a922f21eb48fb40358ede14c445491e50f6645ea016c2bd02a25764374402b852a15ca00bc14302763a82008c001159e2aac9868af6801300046088c370aa630fa000c0110002037c0158017001208ac01182c4801300ac00b8023002200b412085f5067a00ac00b80d50f8e1c1c6698b7d1276485400480a1037e0eb2016c0170056008c582841d0bea00ac3838cd3161a24ec90a87ed24561e5c014c70f0dc9005e00880170456192a00bc0110a5a0cf400b80110a5a1c1c014402b802200ac120802d02921e02016c02d006a53bc3838ba2806b1c1c669893b242a39cc520402d802200ac2af801104821ec46694017802209143e394ef002d00ae58482bf02f500a6a778b0c802f1aac545400180220004122812f028e4b8c211801129de180c1158b0d09b61d4c32540018022005c0008a9a802f005c29a87f501fe03549eb8a6e802f005c54d8011000300040d180c3178253bc12d8753179d005e00b802900460354100822b002210240008243058a0fe41ff94a3005609045be949d27d200d2015c011161a2c140168b13082e1e743a386df044e044a014c5b1005205240158069179900ae2d88029029200ac5d180698ea6096a015c02b0e62253c43c8fa904b603f40c986e700d900ae211821d01a900a62d880010d2e03540088243058a00a4398894d101a00ac1208b7d006b0ec400882410f3a162c4e387bd0ede1dec3538873170900ae0008011048600a439889511186253c43c871501aa17d4582809b024a043c3ec83f90c4a13042d480ed0746128c977830280534c1c0084017802210e41638a6f0a5a53bc22040118456005c01580110052008c5bd4029802200ac01a801701aa2ee40148bc10706000458589af00d22e3c201841d043217d42c5812308a2083468682dd19fe0614476871d0e321e640ca84f70dba21fc28585b480d303b43294035802200a45e0801700562efc01a8b7b064e0b2a01ac01100520e0c6b68bb88053004401440178bea005c01a802b058e1cd400882ef151626bc5858b8f03520e0c5e0808d0c1a2dec47788f3243e20bc337876f08061f3c07f801126260c042c58bbb17664e149608bb501fa051201ac5f5006a1f1c00880170b1100d60088bc1005300d42c58028806b0044204802b0c1e23b490a949d2a0e2eca014c0df16150046008802901be162c14740118052162c014801100020354015820101de0ffc0b7802c8023037c0148069002e004407783ff0b1600b61d18b0d065a52741d9858712960a4c5874029805a05cc014802b006a07d401181f6806b035401581f5081214d401a802301b21e1a01ac02b0602008c5be402d82e600a40d3802d1a4a00d45e7402d883a17dc000802b161a00b458d860b25ba33fc20088ed0e1e03f41c282b727c1069e01480d502e6069c29a8d25179a21045e341a781aa00ac1008001161a2c1c1ff82f882e700a40b981c5034d07d6000802b00462c120d3c5f501aa000401581f5034e07de01a8b8a83eb00b44268b1a82e700a406a802b02e607d42048535038a069c06cc02b01aa08042fa8b7717120ffc1db8b830e26183c47688ef11e623c490a888d125220343f783d5048e2dfc35380d90e7d07d60b9802b0052035410081c5004617d40158787170a2ddc305817107fe0edc3bd88ef111a07d20e2d465005505ce015802902df0004b2d9465160900a6014816f038a07dc06f8b1b15362f3c07f949d138e25443b788c3270a05cc5ed41c5838a07de2ed85f5109907160b7802b03ee17d401581c50e7a183a0fbd465171505be03482c714a2005c0b781a904e22f345c8831f211d05be1388b0c80d31024a83802a805301a4ad585f50c1623bc90f802929e21f52014c5f500d200a40b78b15130e2fca0b7c0692b5600a42fa860b11e220fc4769215101605bc58d4029805259540154069802201a40fb85d7179214d420b87730c1e23b490a927117cd07de008806901be17d430588ed242a11f429a81f717922fc447d8be683ef004429a85f50c1623b490a806901be062c00b81f708220dc40b8831f1fed07de5468a9911f62a4a034c0df00d2175c58a860f11da23c490a883f03ed01a62fa80110c1623b44789215107e0b5c29a806903ef17d4015816f28ca0eb40e28b8482df05c42fa802b076e07dc0c983ac80d3005c06f8b15160e2c642fa860b11de237c43788ed242a00ac0b7806908ee2c1216bc01701be17d40158a6f04922a1c1ff8a9511de223451283b703eb14140fa4293911a091a0fac8f1107e23b490a83bf075a0a1c0c981f50555091e9d28ce1270905160478144833f495422c402b848e067c015858b0c1e23b4a77839a848f067c06f8b08833f067c12381a900560a4c2d682d702910a4e0cf80ff0056052412381a90526038c16c8e7312961a542d585db0afe1cb4a778bce85b300ac0a4819f048e06a416b42938bea10e430688ed242a0a4a16bc03517d90a4e7398a92848f0b5c0cfc19f0b5a2c4c0a3819f8056052406f8247033e39cca778336848f00ac06f82930056037c5378247083616a458c809b1f521c5437e4247848e2c6215fc5db08021ddc35187cc8527) (q (ReplayFast.packedGroup 6 0xb640d893d9161217e4a1f8a3e85b325749ec8bb083f318043c841b3876a0b720d8c2eb03624f645d341b183624f645d193d91752105c0d941eba7b22ea20bcc179034607e40f58b770c02186c5cf84012c1a064c16c8b070eee53bc5c884170f3a266413c87ed2a8a224a16cc1eb1a962dda0fcc1a303f20c045cc82f903d62ddca7782d917210c0641e81a285f3068c9ea8179067a07ac5bb81a3173253bc2cb8b91160e062c3ce877b02e24104a72903e83f3165c5834179971e07ac5bb81a30c02352c58381f917260be45cc93d50b1e1fe40bc42f983d62ddca778b911a962c1c21182d928910b763ce84170eea16fc720853b125d0b660d187f7173e50fc2fc8b9683f307ac5bb81a329de2e446ab80fd0c021654a4c8b9505b21fe40fc42d9868a068a0fccb9d0a0e2e5a0f5c2dd03f22c1c0d182f917320b645ce87f7173e1dd42ef83011722520c4a5921f0f920bac0f5430185f22e6416e81a30fee2e7c0fc8b07083e0f049228b8f288224ec90a85ff0b2e06e46a18deb042a1e5c02581ab25a50be60fc8b0728de068a175c5e519a10b760d181f928ea2c1a0fcc1a303f216540d182d906b21fdc5cf81a3173a17fc41e949917322e542c287750dae265a0fccb9705ba0b645ce8b930d4e17f40d18713245225344a7880d12521cfc3668d4f173e163c5cc81f9287e19ea16ec2d917260b740bcc58d02f10b762ff81a282f32e745c986a70346186ca4c8b9f0e122e5436b91df23d62e5c389817923d10b660d187f927aa068c3fc8b9905b2108416e925d0b4233345c98b9f0b020baa16ccb8d0832068c3fc8b9905b22c1c2d08b9305f22e7c6a7853528ae1b345ca8b91172e17f42ee844d0f3a1c84a3e88a70fe10be65cc81a30ff216845c9858105d60f1c47542eb97321dd43e381a30e1a165c8f942d983461fe40e582eb173e17f416c42eb8ffe068a16ec1a30bfa1fe49ea82dd05b22e7a16ec75903450b665cc8b070f8e1dd4a1f8b911b922e3c0c5870d29990b5e3bb877518c507ae5cf86d7172904ce7958f5103d63daa098c1331da63cd40988f8e85ab18bc9bb41d1a0d645940e8902685974adc16a4259972a1b645f240c181822ff436c8c3a8333066461c4245973a1e545f141c592fa353c12281c50db609620cec2cb00ba378c1108223005e01fc040807d07ea0f8c210830f294636ec1f185c70b9a087c262819d24ea49bc2bb405d859608841f1821f01c2046c02e800d2946014422392fb05260b4e6808d791a0a073c6ca42cb879635720cec7f927c5003e006800f07ea0f8c00186cd05ca06720d3c31d0632069a163c4071ced0b16333866d0eb50b0e27986871bbd0afe85c8ed7091a42c215ec3df21ed00060009528856f00042b8401980020062149c00105850a3e000898084f700046624271800255aa136c00104f509ae0008ae084c3000462c425980022bfa122c00115dd090e0008c8e8483000466b42318002333a115c00119c508760008c32841f00045c3420d80022b6a104c001169908060008cc883ef000458b41f580022d720e2c001157906be0008c008353000463b41a7800231fa0d1c001173506560008bd6830b00045f0417b80022fba0b9c001152d05be0008be882a3000466d414980022c020a3c001198105160008c4a826f1abc93f4125ab2248ea091c001107a2f2a089c117142103fe3228ffa81df062c11840e78b364cd206fc0c5029a545a06dc2bb2a96495a06cc6630a9d02863e187c5013101a60008bca805700045fb401780022fd2004c407079649843c293d70dc20f9c1f4800904d239e4af5836d2416060c1be87fa80130004370878507964bac0048017067e00044038001063a422c76c8c2b0766307a00bc12f00124bac0d786e101aa0c7493083e9080e036400b80bb01460c0c9a586a722720a9c15082e50d9203ea00bc40725d61e1493086e107d200249eb87fb01b204bc0d780d5063a0fb41f583cb00564a34a9a80690b32085c10a8dc700a2063c4e8850d0bd603242e980a10ad21eb400b40a19f4a04dc771406986060e7427595ec805749841f486e10f0a0f2c203953d01ce036c06f89d106de0854a76859908f1005e97586e1001204bc0d780d5063a4502004c6e125d604bc05092eb01de1e1493086e1079652ec06a80ff2a4a037c01583e7025e4d2c00b80bb26020004097934b01aa0824925859329b633144fb800902063f4200bc001079609649ac80350b26331400b806881ff49841f486e127ae0f2c9758407025e1d343a7907705ca09ac14d80df269603ea077d2eb24c21b849eb83cb07d2101c09780ef0e9e41dc172826b054e037c9a586ca81df000401592eb0f0a1b841e594bb0e6a0b24097952501b2037c9a580ef0176236c9258593198a429482590971f26434453687ab21124d6486240ef80024bac3c286e1079652ec01580d9025e549406f934b04b212a49ac8cc5218a164c41840df8796007c05181b7112e083c2c9818e81b31b84975812f014100ae97586e1025e00ac050c1290c4100ae975878524c21b849eb83cb2976101c1f480a1025e00ac094829b0e9a03ec06ac001175900ae1e594bb0e1a101c3c293d70dc249841f480a119f2143c31d826d263209ac0978593112e4acc15984ed0056084c4e880e708de150c2ea80c380022eb45e58bf70876) (ReplayFast.packedGroup 6 0x23a4acd93950eaa24f454c41bd88be17943eb838f073e070a054c395053e0a740fa84bd045615842b384bf01060804959821d08be1f5c12081bd03860fc40544241872a020c0e482cf264e260c0b9422b843e4de4314421d853a0e54041822b04824de40e48025043909060b9829d053e07d4100839501064acc118c9dd1c06566a115c29d02b20a7c14e81f5097a159c100839501064acc7019631072a020c95881c9004a03e415d81570612101c1fd41f5853a0a7c0fa939d03e508760b980f32b3508362378b0308d907d69ce8395010609dc0c983af041a0c0c0fa879716fe2c3c5e185fd1c0e4bb2106c603078a06545da8d0f10462d84322818b0d7e40b2100c29d053e0e54041827727761a7c34e81f303ea180c2b685b90c0618640ca41f583260ebc0e4830302ce15b42f885ff043a07d411892ed108e145c18d838c81c704bc0d184c50013038c004817282333c3c0a1914081c702d400c93d70ff6038c27180e327ae1d3c14240e38f0a006420383cb2672046439a80e30022388406141a980d206a40b9842304da02340b28417065a0ecc1008d4b02de07dc2fc87ed1296254c90a82790eee223444c892f00220e2c1068193276508360b783b3065a105c106942512e209e40c281950ef6091c0bd420184da02341e88401002208344a6894f0a2e21e410080d5063a33b40b7420d91f605ba100c26d011a0ffc0bc840100221cd4196841702ca0e2413b8727132506a60b9826d041e01a40468165083a0cb41d98d431ad22534081851701aa0e24210950904ee0ffc379817882d30e6c5df41478fce05ba008c011028e07da0b2c79d00d105462fc816e829305bc6ba8178828f005cab0802a81af04bc06b411b819e0fea06bc31701ae06a2080c6032641004601580170022537c10740118396005c11283010236131400885fd020209ac106828f11a90406a0580110a6a05248c3879d02024c340a341498482090c6568849102255640a84011a8160894136828f0021046e1158301029208fc13691870401034616094f701a20c3493992750615036e32b829480bb014c3fc8421199a101c15d87e100ba0b8c151829728fe036c187405d907a1f841e590ed0316101c02987f90842333408980ed00ba37541d186630236002c05c8595097d046e2108113199a014c3fc840721da1f841e5883d031603b402e83a30c661b34001829305760fec3b6957102ca0e74366800300a6074c3098615137101763f083cb01da0a4c074883d21da062c15d840700a64f64089842105ca58dc1518297061e0c3450a805d023603841fd92b102d20e821d1c29327b21b3438180030f8a1b0c360931f18d605343b683a1a2e6074a1cec7e10576101cb1c82a30e550d9639c90be868b02ac49942bf856a52541554117a72a49cc49582750559014e21b83cb074a0d1402940ffa56a4afa029c2930746108421a811328da0e741f09449086e51ac9ec83a1022e03fc0ac80f926f2014c1d3829f25860c3c31593d506ca274c15f81cd03c205e47618ebb05a23ada1d3c1590742045c07c805327b21dc49ce89f906064f5450f40ff884210dc21a83e107420e8c1ce93d905520a74187938727aa1084a24963b060603fa1d1c34507460e962f294ac874707ac9ea846c83d702ac0f543a1861a0a740ab439d884251249ea818a870b1ddc3bd8bf287073fd40ea8eb086cb1914181900082270e0c1b2924508420efc21788eb07be0f841c28d3d121e10f40898293015620f42ae818b0dfd0e6e3bb877b19f50e161c185e508420a1c1df94b3294650741f0890f2982044c9398039008624aa1c1d4b3077e0a1c00c8421085e50741f0890f2982045c1c1803914210e0e3a687fa86fb179c00c43718f8e54aa1b2c3bf06c90d9ea63922886cb109499c83df050e0e920a2c11d0289035e0b980d70309077e34286ce807b297401e8fef03be40321a9d125211e078c8074351878a0db21a6c79d17910cfe386818b04922b6480d433785520a848824327a2ba45842468eec86371e74118431781ae05e218ad10722fe0bd4897430788160b9c26682e28603006401541f383e6568c24d849123490be62dc85c085bb3aac75687a91d6507fe41e80431171039e073847a83a727bc0ff81d3039e07a482341d39d9e074c75a42d98b76247a16bca0519a10ade5f8877517f106ce2c281b284672efc0b88bf083b717fc2cb861a823b108c00c873503b6047411987fb19ce10d414e9420846712cc0edc73500321fec39a872f056e475a0d8c7fb2891046600c86a4822b352c6ab8115023202ac2744119a7b21cd439781190d4e1a84211920f1aae04544ae81b109d208cc41e864703b508ce2ca8e0302b1076e386818b0e2a191481d41199aae045408c960d037a13a45008d4b0846483c41e818b1aae045427480ab27b21cd439781b108361c54a7780fd12ba583411987970aba1fac4cd894d129e0a4c16c880d10f2076c3dc86e705ae31f2119c71503161c3416e879d02f20c6c373886122a621dc2d285f90e16487c11942dd8e1a45548628f1b207a47ec18d81e105ae2cd216cce73129e21e4373817883d701540ac41b1907a4f646ab80fd05b20b740d8829303d628fc175850719390bae2fc943e85bb0b744cd93d90e6a1cbcb068ca30e2653bc2ae8c8d0f3a475216ed3d91752))))) (q (q (q (ReplayFast.packedGroup 6 0x36dc1f0941d135a07ec16f41a78012352c00b81a7063e06bc071946503510eee6a5820f00420eec1e08dea87770024010826100d20f2c8768415042602340c9832d0766068e0b2838b112a520a010c5990af2165c1dd80091a96068c034831f0632004406a90ed011a1ddc1d98021041d0eee2cb800907823d1c21b81a307be0f8418c80d5050e34f44d6820305bd047603a811d0dc24d2a1d8d197235a0b7478743ada17a0c4c85443a7aaea567a15ec049009a0af21d2c59725210e8e1d18ecf027e3cca1d1c14302823a621d0c31f02f109860bc831901a9069e00b81a7063e09821cec8b906ad0e6e772819522650e6618490ca872b3c2c8e1830723510bde1ca839905ee0bcc82b43999ef60bd47c04395a0a2417c17d8f7c871f469c1679190828b00640a280108713100c0bc437d97922e145f985fd2ad10dd60a58a9886af0d5c85b90c9059e42b21abc35706020c2c8534357a16a0b5c85543519f1a3e241678f86869f46ac8ca82cf23750cae2f18d6e864f0b5c8ca42ed8bfe0be417682c0835304bc0d4431b890e4fd20cac49703290c4e24c8194861712540ca43098b020652045c08b03290c1e2498194860712440ca4301891e065216ec48d03290b5e2458194859f12240ca42c589360652042c5930109013e02795748583165c16b41c58d9a071213cc4ad04f1077e2028350823b05341a7406b80d6077a06cc74901b1045608a811c81d303a41e4418d839a078c8314107831a041a14bc5030b5e13fa147c583032902162868085273606b4126428583060f1ca43427b80d2083c046816507a509e6149859d0fb9066615d840708420fea047c08f03290306060819884db448c09d8fb083ff1b1c0ff42318c7e1bfa115c0ab013e00ba104c0e10621054610b86ff0525052e3538194824f06442f74121819a055208fcbaf024e2e2208cc1dd0f5e4192080c327032903d600c837d0fee52b204dc025003e04b2027c0e91ae202b2016c02d097e0652019c019045500060198001032a1ad43018023085223040b989dd09b602cc2ad8230806700040ca86b50e362772000c8c10e6a00443e3802302e6040409084870852013c01992c3273a27cc1bb869b1a96000413681650231000631786c500020abc2f4850d04ea20ac02b854880671cd40088033078a0ebc6a587c7090e00042f484870f8e000404d8579023e1ddc046404f8e6a00443e380330202048424380230852054407a86af0c0655dc05e93cf009e0f14000931902950546090802308520ddc07f860307de0f84abb82a3279e12941a886c50002052e286903081eb1cd400880330202048401183c50f8e0ebc24380f5000202f49e785e908d2026c95185790ede047e0348151286900ce21494eb006623049e3806907660ed4104409b8a1a180c294856d2abe0e62000c14b0b461c340c5827b000240d2019cd4b0046026c0808121090e02f486d804f09de00ccb26874f22dd00ce96180328137040409084870136047c19392c304f1047e01181732b36047c214805506ad026e30085e50c3a04040908487004609e49618327013605ccacd87e125e5026e2438101024209e4961874f0016047c30085e5268e026c214951d06ad026e1939125090e10a426d8023043e27742a880552b36026a13cc121090e10a413c949701fd09e67768e4d22c1026e23492d7071e026c54341f3897a07cc0ca426f858a22e2135c4b913f20652123c26f032908ae7cb817304561314136422ba57605cc13680e3078e0904115424381c609066ba816e847311340ca422ba78e035210ec58d0329081620b840c8387105c0e141f58a1a08120e1c3b50f3a16fca6489310b4a14920deca8b062e2eda0cbc1d3052500060fb8001011906560ca819717b61fdc0ca819717b6179ca564197832a065c1818b7f037a163c5ea85df03ea2f0c0e19289176a0c4c3dd8ba484034b5cafb41f5832a06f42cb8b0f032e2dfc1818d248387065c1818195037a165c5878b7f1a4a2f0c1df8197060606540de8597161e2dfc6928bc3083e163c5ea893b243e399c225832b176a0edc8bb41bd832e06f40e18a8f16fe0c0c5ec812b17a5070e0ca85ff0ff234ec5e881bd151e065c0ca87f916fe0c0c5e982391b662e94a358b92837b06540de81950bfe52645e8819716fe0c0ca65893b295e2e4c02e8ba512462f4a0dec91317b1065e0ca94ef1786352c58794cf032a58340c981b281530f2c14e829f072a020c10092b3052e07d425f80a907e61f041f280a10cda117423084650ce258dc0de89dd255e072499383752bd2260c0cb824915762b04559877d1b1d06f614e829f03ea12fc10080a9014211941ca80832566277414e829f03ea12fc10080a901421174232866d072a020c0e480252c6e5692054c0a9053e0a740fa84bd0ace070c1ca8083037a0724012937904024acca4c815900ba03e20e1c395010606f40e492af26f202a414f829d03ea12f42b384bf052e4c9c021949906b220f42f387df2b6612141738983078a1fe40e2824915b240e20dec395053e07d41008083256606f470189dc837b07d414e829f097e12f42b38561072a08ac05481bd01060804959856b052e070c9ec84bf00860d644ee883d0bce01643fc959b05261c24183824905ba3fec0f7902483870a7414f83950152020c10092b327b2) (q (ReplayFast.packedGroup 6 0x4f744a5921f27e605ec0118173015e04ec0fb8593050902be0878069000203542fe8011065a02349ee89511096253428b8165071a25a417983c52249008e4a8884b129e21e41ec82250826040c071831905fa08ba008c225000203540a18011005600641218172802317f410c8225021e01a400080d5082605949ee894b129a145c1c5813b03ee00240bc8389049d00060088001004624ec90a810f00d24f7c0b74001802210840878069079a0f3c1fe8389085e00241d781f70002083c09d81a28003050c0088401011a10843e3810f000206c2008c421021e01a4008802b006602340b2832d0766105c057816f2a3e49c2057c14300560064204944f0989008e0a1814702f21f841d7800903ee043c03481a902ca105c000820f0276520c2fe894d12a2145c425838d045e09dc4bb40018046000405781728353051c1b88178828f051c107810f1a9607dc8768116828f108408780690432051c0fb925d011a0cb41d9877725121d942d29483294a252c166945a828f0894876810f04f5050e0878069028605cc0a380d50046083c0d4808d29aa34940fb41a9821e01a40a18173028e0354011820f0842006401581a9071254220a3c10f00d206bc046832d035205e420981c104e2083caae8845028d07060d7810f028605cc00c802b022e352c0fb41af9f2e083c0d48179028605cc00c802b0712043c034833902dd06a60a18173003200ac0878407001207dc0d48423085e0f1408b41a9821e01a400481f71a4a083a0b3d16522ba0b5c8b041438352043ea77841f041e050c08980d50eae05e415c83bf29460f7c0b78419021e1c84739894f12a221e4425830526460d2a0a1c75702f205cc0a1824101a9050e10783bf050e519426281b9283904fe2c281c2827701a40cd820e826f062c81a4135a16642a416b90bc823b15e42ca814b0f79035e21082bb080e151a069c3dd284102be09780d3035e02ba069c12f01a602be2628423241e02ba069c12f001203dc06b8f42815f05cc14984c5030a108c68e802b022e02bc06980fe822f05940b78069011a1ddc2fc8401040903fe0b7855301a9034ea8982650fc102be0b781851b6605e2043c167228d020e09d8e9c8073020c01c81af079610dc3fb945901a605040108d4b025e021c05d82a7026e0474057927b0582193c3fe81171e9e03fc7b641178d420c245e48bbb07660df207fc7a71edd02be92e840507ce57ac1b681830249021e04183cb004219f4acd4083807206bc1e580d3028204ec0a18021010e02bc1508215042e020c0af805125ea43b4a37818e815f034c0a1813b015e02ec74e40af807206bc069813b00420f2c21b9459026e02bc07f81170f5a1e947dd41179fd21ecc7de40ff879610dca2c87f724f643b409a40af826e1fdc7da8f9d1fb61e9c1bf8fd902460492043c3cb28b23a5478f8f23017604dc3d68f268073034c0a0813b1a9604bc01c86e102523c840d780390dc251646a580d3010e02bc725812f02521cbc09d835d01fe3e7c7ee8fdf05ea1ce45d740ff8072352c01080d30dc204bc094813b1f9202bc01c8087035e352c06983cb056602ec370812f025203fc41e92d681ff0c2c3da826c812b3d4c7ae830b1eb500e61e580af056602ec01c81af086e516404a842121da513c1f0830f022e0c3204ac3cb015e0acc05d80a30072021c04a81af086e1fdc069813b0042352c09780ff04264c040948fb70ac64cbc2ff81ad049a0caa07fc3cb010e034c09d80211a9604bc4b181291ec502be1e58021035e021c14c8215042e057c02b80af04d220f40c740af879600840438299042a020c10b805712c600d4357935921da09d2043c1af079610dc3fb945901a605040108d4b025e0ad415680af017603fc37090ed289e0a2c1f0813f0d5e50eca3788b904c2021c08e8f6d1ee60c2c7aa408782764f8404381c0827f06bc07f83cb056a0ab4010813f006909861d0816883833f1c7f082d71f8104fe87683cb086e02ec3fb870d273a115a07fc1af079610dc3fb8f3d260a03fcac886c524ba10140c18e2a81ff0f2c010803481a706bc0698d4b004204fc1e581c101fe43120e0d459025e070409b80bb14c907061e5889726b21abc1598039017620f445c862706ad04fe0d783cb086e1fdc09f90c5107a4cba09fc1af01a600843cb81350796225c2ff84370fee20f43869591260a09a433989630f1a481428992bf0ad904d61e584370fee516444b883d0e1a564409292b3017648141b582aa81a7034ca3781ae81ff494c85287ad2195034e0d78421079610bc1f087e111d6333492e80211a9604bc386813f240a084c10b80a3015e034c8618135268a4f8417f88f524e60e72069c421199a1c3447580d3063e05a41cc8bf081a71f8418b80d308423334386842f07ca0f8c1f0843711d604bc07f8b95005e17942ff80d10992045c2e993b10ac60a84377413f884249743f08d4b025e0d8409f80af074d04fe01081af08421f8421783e124ba04bc1b08ccd0e1a04fc6a588eb026a56240c7815f0c0e03fa09acf2f0f663cca07fc421025e04d499380ff27c20d4493988b8827f352c0978f37026a04fc7c98ed5015e4c9c0c741af801209840d781a7077605b46a5842124ba1cd4008944f07fa0234034832d07661ddc0e0820e835f069c1dd800907820984a278437050e) (ReplayFast.packedGroup 6 0x215448d92190042357c8c291ab23520d0c03587390772505c7e18bbf1eb2133c51a9308804304bc88491172216445416783430e461ce48878f9b177e00841289606807f1e9c88c401b8c9a19943318667002e19a400282d102ba21644418855243218bc35982ab052a1ac400d8a990e7249cc0b79193235244548b482ef01f60b3c25886512372080c837401b8c9a19943318667002e19a400282d102ba2164441882910aa486431786b305560a5435880b5015649cc0b780fb029a137427782930036046419b401b8652075c0f18739241241bc8159193007e134406e80bf003505be19287392352357c88a415d8116098c0a2d60122b904e61778f692395046617a9168812306d4899408b808a054c3b0928f227e0b448e64083843a025a032c679163100de0228458805701cc1af401783ee0a7c15486690cce198c35886b3000a035401581af0cb6215490c82050d661ac433382a9053e07dc3348005002e022c01586650236035433181af0cb6215490c803710ba22c416e90230a4219740d884cf0272069c0478292806f3bd488491850e3e357c0fe91928057005c334800503ee0a7c15486670cc619342ad802b23223bd4884906505a20a0c2ac91968057005c2ad8475011615e433480050cc619940418065239a00ac01b902880cb0a7c00b855b0106019404586690552199c06a800503ee1994359864d0cb60b4442e83ab11620464048813908b215640a28521038505168058ff1050640ba09cc14502de05ca032c06500c6415208cc62f0c9a008404781390526133c22c83771ef214844194083802e022c33482a90cce035400281f70cc619947848f0d1d523afc32d83490a42057442d883702ed005e33482a90cce035400281f7053e198c33286b10d6618cc3268111023207040cf8f091e0a196c28d885d11621164267814502de005c0b98739034e3c2c14993870105067e08c8111032a443c8db865b10aa486438f91b9270e3f241488d6306f21a2493791bc823304448c691911dea442432d82d110aa217490c83ab0e3e464c9c38fbf1ac64e84344828f232e15ac08c41118222463477a830323090446088819505ba468a088cefd059e3c12045c20b0222067c04541b18cd200140fb82a90cce03543598663035e196c42e88b10c9a05bc22c408b8cd200140fb82a90cce03543598663035e196c42a921901160a4a0d7c1af2321022e0fb829f0552199c35886b3040a1acc35882a90cce07dc14f808b04321c7c09f8f6905de0a0413e868906f2083c1d8419f822219a4154866701aa00140fb829f0cc61ac435981b1099e193428c819f0432089c431871f027e3da41778d5f234e4614911865a844f22bc96284590cb646420cfc64d1dea067c1024219a2120b74885420f8c661c7c937813f827e464a102cef51dfa3b7c0d48d5f03fb0bbc7b441b18416051e1e2818a8223082c15486670cc61acc2ad81110b7614cc0a389350b4504462ad820b0cd20aa433380d5000a07dc14f86b10d6618bc08884cf257e15640d8820b0c5e193400b85a30a3207f418f86e302e507f6981885d1162116477a910920ca0a0c8cb41b1894e5022088c6b30416156c005829303620aa40888d1283631acc318862f0361051e10582930a66168c30a8147218d07de14f82a90cd2199c33186650d621acc3268005226644fc1cd913721fe3b940da855b20b600dc807820b03ee075484741f78ab6416c89d913304962c642ac91410ebe1a2450b80930da218b201bc521039e00da0e1c1cf20e1070678681952375020e04786cb01063b920d8d2bf2c2a4b220b7c6b30d620aa40a2816f14be133c317895f257e06d435986b1099e0514154862f14be257c95f8669000a0b240a9885524320a7c33181a91ed209fc4c680d2835306a477e8edf21be3c2a0d4c2dd027e1c7c885416f8cd2133c11c86670cc61994317816f1a9e1344267897d036203dc0d441b59dca0b7489a41b186ee4afc9fe898282df44ec78481af06ee4afc3218fcd27fa04e40da8aba828b0f140a2800082cb18bc37141458cd200140b786b304720aa433386630cca17fc3218165035e046c26886d7035206c40a280510316063c2cb81fd254106c607a8cc6828b05141a482dd1d51059635982a90c5e05920d7d1a705ba3c220d4ce9705ba3d620d1cecd05ba42ca0c2d06d217e0754784417b82d2046a0b7c6b1002e1acc11c86670cca190c5f8416586ee055a0a4cfcf2182089c8374147a0e607547884145a0460d248d541438472463a09fc2dd235104ee16e9066823746ac78682dd2329045e1898f08821f467c8c583031df503fe9f487b681c7046c2e940d5800a4e640228ef4818715ac01a40af8eea04fa046c3071d9901a612281790db60962019c3ad1d9900ae8db91a70ab641b2011cecf06023b2a00cc6910dc500460a68230801316dc2dc934d0ad90006087806900020354209814300220ecc1da808d03ee00cc00492bb005605e41c48271041e0ae42fe948312962544402884b00460dec0b986ed12d1004600c81730022083c00080d5029205cc000951301fe14dc6338184803300441078423021e00640a2816f0bf202bc00481f7241e045a057c10f00d2000406a817907120ae4907808d018616aca524011821e01a4008832d011a00cc01583cf0bfa089400080d50286))) (q (ReplayFast.packedGroup 6 0x70c05d84cf05e2009c05191b5231e0b3c14691a4804f02ec26782f1001202940e1806b01be110c04a87e5062e084c185939d2782464c8c89109232e1cdc17382a322ba1d54013406b8176133c17880b504e60014144806b273a080c10982c1859e4692035c4cf05820c2c3f291c3222201ac7e542c1899e46e4221910f1f9201ae07b806b059248da144d18d231e084c9e087a9232d09ce05d84cf05e20a643aa831101f624f465582391f7e352c41a421384060c041859184840f3ecc7e987ad1f9108161448a8483ff199c0ff405faa02017a0fdc1450446494206cc1c30fa61c24139826d01b107d61368139036a1aa20d8c66b253d03cea7085d281d304e40da8a4481b309440fa40a58796070c12581f7041605140fd833704fa0814194874f129204e425b87f313161c2406c821501d21f840ac81c3096e08540d682ff0fe60b54250812913c2265405240e9835a070c31f80e900a24d9417080f3036257aca7b84a083f707dc13e82050652070c125802d040e07ec160847103864c02102c2050cd60ce41e581f7028a082c13e821329ba4eb2109c20504fa0ce40fb8145041609a49d6420586560f2c0e1821303ee051413e820504160cb4125433983860cac1e5821303ee051413e82050496082c386832d866e09fc4a4832d052a0c6410187b3069d0cde3a78949017604e2196c0c309690cae0e183cb042d0ca602c87de8633458c8ae82cf22c10c4e91c8034816302c45bc4203a31a468c16b91b48003080c000415d82ba0002186d45900010c165b78000823b047400042ff874a000217ec397000109e613c800085f7242c00042f9926a000202ec05d00010836106800080a7014c00042f592ba0002160c2c10001039e073800085db52b400041db83b6000216fc921000107fe0ff800085b30be400042d585b200020fcc1f900010b3641180008597148c00042bda9320002021c04300010ae622b8000856b22ec000429191fe0002145cccd00010a166a7800085074f540004281922a000213fc8eb000109f641e800084f74d1c00042718f220002136c5ff00010996309800084c7163c00042618b3a000212fc59b000109662ca800084a3178c000424f8ff20002126c7f70001092e1ac8000848f187400042458c32000211ac6170001084630a80008417179c00041458bca000208cd0b3059e42a2022c0451631037605a821081b742ec8598301217901be07a8948808b0004149890b00020a4c022815901d6055c2f2800b0bfe526403780810a9a0a3437189fd2586174c452893c80df0004149883d0bca52b4005804501b62c4c0bb822700dd036e00085ff02b203ac0ab873504d607fc27384df0c5e18c449e8d09023101be389802080cb14f4a424045800205140a682930bca010c02280db01da03ac2ff87351046019447a927303fe4a1c16580dd26ba1a648768275000a052c8c79139234a585c888406588424f8418883e1053a10ba022c0010526051407580e5029a08d407685e50bfe20f4021873510462c4c032872f072249c44a78929008a0b5436686b9052a1cfc8c982d72351011689e8735239624f415382a9024a0014022806f05a22cba0a2c0010526055407e85ff0e6a04544118b13028a044c02e820b098222743ec8978841700042f2929d09e211240f581fe828b00040aa883d0bca010c0568189019a0514a42929c82c7082c11d410b8ba6042c0b14243a0ca419c16b906a848312ec12342318f5a473a0d0c1a1055d08be9c89604844f07acae34219857a0662107d04303de4172105c23f016d081633684c6840714549be41fd8446088401741c1802e0702004c0090387165c00041c1836a097c35b4009837207040e18215001207de6688000838700040dc82ec838306e43f983c30bd906d600b927e8357107c1e081b9035637ac10a804b25a506c6ab780170559069e15d89f30619067e899830b227105de00b892a82e7071438491ce82df10141e2920f04d257ac29f93f682bb178c2c78880828b17941cf413f871e46da09cc0170d6d046627281ba81bb46448e082d7234d022e39c809080df474c1a191688037170c89b4017802e19a433386630cca1ac4359800500360a849ce8091023606bc080834311ea008439c8bbf008b57ac907403f834642a2010c13f1e15006e3348005002e199c33186650d621acc317801b22ce46448e69113008a4a3c42a921900420a541bb8fcd24e60462010c0170cc6006c8b38665239a19a400286672322011494788552432444c35886b3234e01cc6af802123e204e200dc6b124e6006c3348005002e199c33286b30c5e1934045829506ee4ab406a806f01ba00fc08c8fb31f9e43d47bf403fa20a445c76f8195221e156401f411980d63c2c8b49403032a47542ac91b881bb44248c9806b1f7d01be43192c504ce051443192c504ce21a41d580dd22d6441477691691f66418c0ca86bb05f601bc8b1855922d903761a18f0d1fa22384861408b8cd2001400b86670cc6199406e8863258a022c89940dd802e199c3598020817f086476f4021a24a44cc87f9135059e01cc25891372676416c2ae9140803719a400280170cce198c33286b10d6618bc32682ab052a006c097927300420bbc07d81291a961942010c2d102ba215490c8021220a357c8b04021825e0b440ae8859122e) (q (ReplayFast.packedGroup 6 0x1c340b48eb081973bb40658ecc81271c340cb406380c640540f68ffa80c707840f3909a8027018c00981af01a61f740a295c700aa394407f8093048d03fe7848013234e0c0c8db409380c6004c0d780d30fba0514ae3805509e2173c02c8f091cc6024c7af9029217e078409e81c314dd034e0698f090606098c8db40d38026469a049c265044e05640f5852b0fae24b2031c0131e12470418391a68027018c00981172381018e0098691273a4ab41bb80631f9a024c0e1817705020c440ab8185012d024e7848195236d018e031812f04da1a441bb92c30262091c0a2895e80c70a0c95692c3273a092c2ac81c3239e502478c911320da40a41c382c28027018c8e091912586004c13e95c680c73c248c8809300c6156c0c24093858a46da031c2c5236e070c13185590ab64b5c8e7906d000a4e649ce80630caa444c1c3809310c6219c962935b04ce377c0d2833d2052056c2b740b58526075c7f8401b8c5e04e400d40a3860e3aa200dd1af1e220c1c8e4401980360064136827d057a0bc200dc01902b20484128814526ad006609380a301a6092c05a80a3024e03fc0a682df002a110c5f18019027e23d400d40198032028a07fc0b502323f2205ac0a3024e02d402281410d22044407f81f105520c620a0c1270272028a05ac0a3024e02d4069c08b0221028e051812701a600b2051c0a3005a046409391371f9246d40a6938704960b7c8dc80150e76110c5f1411991ae054408c827701fa049c8c6913705e6054c0a086390d221a3434791a3062246e48de84f9194e006c8df91b7054e0aa400291630f4e586c8dd82c90fa64e7a0a0c14102a704640a8918d024e235c051829504ee03f41448863258a44dc34d8fd505460014b0e8121236e0514037415181fa055c09380d3816a034a0a0c1270271046607e811902820544884830b059e44442a5910a82a344240ca8ede8283055c150939d0145046650e80a3024e04648874127849e092a090c26d048904663498138821f14340fa40f3841605d2069c21d0089031e9ce81a6817b0054173408b8d2204e2024c0c7021e0b3c08c401f8042022c0d7401580161b340a88211003e005400181210aad005600f81510ab6005400f8151249602f447b804904d502fe05f802103521c7c77a40cb83c63aa200ac01f02a2084400586cd00060054a708556817b007c0a882110d9a002c3a78003017a098c2ab95a104d60484925801529c102f600f855b02a1007e127801e80f7090c0e6807985aa409a03ac86310ca4b144418153064a4232038c1e1039a3b12025d1c5064e46aa00fc07b02a20994108800b0196007c02580750cc649fc0bb8d5302721a4c164894900e21f4c3ed80790762008405f811b0f4e040415280911a5e0354ab2800480f3039c47b86b91ae24db203ac0f304d60a4c13095a08097007c06f8a2700f6032c03c813502a201d4a1b80bd20d6409c0e6804a817b034c16b9135017a3d62069cf53226602f60a0837480f301d46a98139054e252406f87db1ae2377200fc07b02a2007c8228079144e04d4331927f02ee04e434982a9218a1dfc033938907520e0484d4079a166068c76690a9060e1f8c85e8ffb039e09e200fc151003e012e0e18292803f007c024c2e50271007e0e5815104ca032c03d8211001603cc02480bd0096034c00f895f2812061c29c835a8097002c0a8821104ca01ec07980cb0396012405e8079144e08dc0c682a30096034e12687088097257c06981630e5e46a48e182d723250126065800b02a20844132807b01e6289c11b804b0092063414e8621049a10ac54c95530e124a040a58163238503ce13587e32b4223dc169852b002a03ca065c07b02a20994108800b058209cc13581211446098c0e18e8f02a20844132800b0242288c139807b058209ac0658155049a1c2404f819081970544108826500160484511827300f60b04135822b04e601ec0a882c104d605340e1829304c6262c10882650016048436680030ba604d4065824d0e123974203875714fe10ac0c64121914a0484a70404f809e049a03dc00b02a2084413181c32b420a4c17f801d00f6120c09c803329c24b24a048d0085ff4afc172c24d1291074610f828109b6020421492df2591065e0b48233205905460a8824f049a252409c8197052a00b20cbc24f049a252409c80a302a311ec33686b9144e05440cb824d085a29a438441978e9e065a0a8d3b5144e0542069c0d31ae1065e016827d2b41008e01182c5060e42d206ec0dd032d06360e8818d05ab408c16b901e858307ac47b4289a36a44dc7e48903221d09ce3a7806f0271084e11c828f2319080e127927e833f09b412888808147028c101411985ba3c52063c0c7236503fe08c90ba818f043c0ca8f02812b2a6c54a8a8d150a1dd43ce9483061203fa013c26d13a2158c0fd4009801202ec13e82f1028a07da004c0090176067c0e183cb22ba46343da918e801302540e180bb014a09f400480b5004e031c0cfc1c305b20c340fa40c785aa0be454891b50072067a04ac1c301760024350821307960252051c2130582463a04ad30113ca3f52013c0b5004e02ec035c2391529009e26780b5014a009c153806b05ce545c063840705c901ae05d80b5099e002407b831700723d0a013c0bb099e0bc405181c3004e01ac146821280d7) (ReplayFast.packedGroup 6 0xb34382926308460072001c055009623d40a281390d26003413680e501d6002c0018051211e027c0a6822b13fa0c443bf85150ba6138403390c106ca329a001c01900aa012c47a80e5006e0184020800b01d6051409c86930c76005c006826d004e001403882bf01aa02fc027940f10c6046c962865f0cb6099c0018013067a138408540718082001402a804b01ca00dc030800b01d6051409c8693001a09b404f814d045627f428a85d309c201c40af9023203e402c81496171ef101c602a804b036a09b42bb4061809601540138045001a0244154822b224a0d4c0eb815f20b500de025802700aa01140068037211e02440f182a922490106025802700aa011400682a7054a00fc00dc01b02ad00de0b6804b004e01540228037054e0a940314037800a03ac0768055009623d40a281390d260034136817905a2000c01b91931c52464427085d30a2a0824081403780060014020816d099e012c02a81390d2623d4006826d0cc2018401b8393115622cc90c8809017e099c154809f067a57fcb119167016e53b2030c0410096015409c869311ea009c022800d02e2099c42a9219017e033c04f814d00c203ec8d38d5f2225019606481548097003400c826b004e0154022826300ca02ac978807902ce09b416683c50e1a012a032c00d004e01540228019026a090c0eb816700e2098c0a3406180160064108826d002a13840dd4055849e033a00dc10103ae078c056863f009d003600680190fc607ac106400d801a006400d826d001607ac2e6806504a61454072822a803709b415a824f01b2002c13680e303d6003400c93930c7a006c96b80ff0c6218bc00c802704da07ec0a28061059a1ca449e80550aee1abc92280ef04550156013804500ee4bc450892b103be065a00dc26300310036136800b01b200640ac815700361f5c006807f055e098c96b401b81b2056435c8027003601143aa815703d60064295851501fe0384a90401b82b209b400580e301b202340f58019004e01f41a087d70036579402a407d82ae009c69a807d0019038e00c826302ca03fa06cc01904c6089a03ec07d05a5034608b9071039a40b2067c28305da082c21b8dcb0d7e045c8ed40c38ab6074205dc4d90e2604fa05bc251088e1384a03402b90724f0c01540a582e22c12042c2fb052501ee53e8adf03362a9a038c07b0269003e1198b18801b08840068447001d017e08b807107050166a0493ce80af083c0ea81dd2121014601f808b0065012e08b804a807304e40bb8693283d00b63209540804f070c01c8027061a00b41e581c303ea04e43498515021e002415593d1042d00b613e802d07961112016c3cb005900e68768038805b0c3417d81c30176085c10a81ad03b60294073856b005a014402b9167046246da02bd59b038900b60b7936520ed009e00483cb005a0504013402d805a070c10a821703b61c340af818f00b2030c120402d80be070c10a821702be02dc13682fb005a0604042402d831e016402b8241273a0ac2013c1c3042e08540bf80b7005a053c17d80270625017e0e182150372085c0a782410ad600d40b08561036e204c05b81db04da0c341288183050603640c0836f0d8a088c02f85d31426032406780e3080e534c0689304819f070c10a81b706de09b405b814f0482158412882230ba6033c064828310260c342b5803501b2085c0c183dd2b860ba4a49414f838608540dc82170aca016401a814f03061abc0a88421068d05469308e4e829f01643578472816f16f40fb4039861a040c922830d0e5e02dc01c913c816f0f1c409814f0f2e02da0a7c30d078e204c95d8129086e0934922872f0282053c99782051f723f943d98fd6829f0f1c4098437049a4914186872f028247b48c087b50f6647d48fd81252b220bec05d849f2566345c0b94103a7e21c4c38a8ba8816f0c340a7823b04da352c0d58129016e054408181050f3a322a0a8c3c7040d053e1e3830d0e5e45a43d691b8828300240c18261078e085a042c0270109008e0118ed121920c0c85b413f970608fc549413d849e04f40a282ec827b04f45f3813f027a049c1278bdd17da09fc3ba82590ed208e435f91a0827f093c10582ec827b093c141413b9ffe07bc81a413185e20466131819e822357c49bc8369039103e62f085dd15f9039e0f984b700b207fa028c0f700a208bc07c40dd8416010a065c24d0495015602a81cd01963afa046d0b3011a42f205ac29303c602d203cc07903c604d2065c11120cd02b6832813b1d7d02765e0817117e5013e80f8ea905ba408a01dc40701720a9c15493f7002a10da00ec01d018a013c09480ad013600ec0968d5501ea03b40a680810196046415582e101ba063c0c382610139037613f872f05560374073825924f6007c090c26302f504660278129003a03146aa814d019604b404080ed01ea00ec04d80ad0796061c06e825904c607fc386811b022f0e145dd87751781032e1e2948e809f067402e8421003a0aeca00868d002e02840cc93272aea453c3f082a52ae20b1c93a401d880e007494982bb029e0b8c14d88e7132500762038129013606240ac801d054e013a051c26d04b208d202ac055204d018e03180ca80ab028c811401b80aa22e42a893570ab6055c005807d1a161f5c132805504de006a088c30720d503fe0f588b881a7)))) (q (q (ReplayFast.packedGroup 6 0x4914386824904b200aa017c0030046093454d402b8006008c126802715b204da011c24b04b2004e13682cd00aa000c0098263000e2a4454c814b019e00540178023008a04e43ee88f50d2601ac00180551532464c8cb918522121c4c3ce802a80470154001800715222a648e086d7038a2bf40118142805f015400180131532052c00380270526156c045825b005e41ac542819b1519004e136800300aa001c01382931532004c11a821d0b7207d40a591e68027000c0038027002a011c027801302322a52027c00300aa001c5488a990dae09f457e4047800601540038015004e0a4c5488a990a32011c0e2814b0426008e00387dd00b6008a023c003000e2a4411c802705260a3c009813123390086001805515321c4c39f874308c60c8444488be802f09b415e4007800e01540018a99002e0964005814b019e0934010802f80aa09641df81c104c64914011c003004e0924011402184da098c12c81bf038e15742a881fb005e000c12680270eae011c12480210045011e02a83bf083e1014197861f280a0804213885305f1008e001802715b21c340c590368043000c02a824d004e23d409292450dca2b640c5823b2075005e1368145046a000c0138a6f00aa000c1268a9905f6052c10e9245002e0efc001802722e2011c19f401780061bd2003c01700aa000c54c8021004e0bec0a58023009e001c862404f8006015454c81b5209201ec3899283219d008e02a826d0006064c9bc80510f3a43140da855d0ad6013c0ae802280a301540018a99154608a456f404f80aa06d4357856b117204d2010c05504b60bec00390c5036a15742b580da802f008400b4049843e155a010c003151a05140218fa905ea096c10f826d000601540058417032603f40138145153209f4010889d0982174c2ab82d88043000c57d805114f9005e027800300aa2a6401382fb04761cbc010814b00a6011c02a81f501d2022c00b9379010e22e40244053800604a48f080831fbd008602a826d0006009c17d81290e5e08ec13182cd1f9e025c083802102922a9c55182eb1709008600193790ab6492c1ca93ef004101460d98af4809f013c02a800315321f8421082fd01ae0bec93a926f018e052c15c8094809f01540018a99004e02ec210817905f6013c915894f12520a2c0a5873f0db22a6a027c0031509012e1368270808f01540874045802e080a004c0091d1d010612f8432807f082c31b403b827a33da01bc263060900ce19e802703161c34019809d022e40b2019c033067a1c345ef811717e20edc36b803700662fc45ef86d7067a045c01d870d21a62524a26834d0f4100ee5ef833d022e10045f893171282203436b85e1076e1c3401b8bc928f607942df4037877e1d5c384917c80671df40b8833d0e1a009c0c5902c803b000c0bc8249063e08ca00dc24d119100662028634802302945bd40078006001a006c0b3014e00ba002c0030a1a098c0e5808f043a052c08c81f51e25000e002815702b203140018011025a02040064011800a009c029824f008a0174089827d049a0564008800321da062c386805f006e0442008c00502b2055c00c90bb1d9a00ec0ee81e9208a18fc7fd400f827a2faa001c037000602e408a825b0036082c0138293000607e40ac82550032049c00886bf078a003c0b4813b01a500460ab801102b1006e001825904f50036002801d001a00ec00c803e801b000c05c803b00320074782800d1d7e0764766400d8032006c00e800d000602a476f868b00e60c6c0398ee5117e4ccc019401b8032001400d81f2807f3c1477681f11d9900ee0138293006f0bec00140339abe47c4177872f1e15007600c80890006007412881450aaa056200ec0430005006e35a800280330964001400d800a3bf4001802702ae42cc0ac800d04b2095c022400d83aa0784833863f2045001605c8003800a033c00580190422027c055800304da1b8c2a689fd0ba6003411580cd00c9003600c80cf00061b8c31c855b001608441368025008e0034076825b00ba0622006c019000a033c001826d0dc618e4012862f0a9a098c04f828d273a156c96180ab001a0ab413a888502d60dac12782cd04b643b49c5809b127a006c5d782b70629006e0138045000a027c001828d273a00642ad8559003643143d390c28037075c17b8bae801b0f1400c8005019e000c13686e30c7218bc131809f051a156c961802729da062c12782cd008a1c14068893d02d2430a002c003001a0064013815902ae03140409387000a00cc2ad86e3273a098c2a6863b0c5e0abc1598345005e006c0d0818b0f261d5407a80d10089006e1aa836302d5001600184f502ad000e02a804b0272000c0378285003201540258139000601bc47a800d000a0aa400f82a9027218ec1e294230241001600d8005001a00fa002c01d00aa012c09c800300de1a4c47a800d025e0a9c847908109ba430485980051abe0d941688074803b01540258139000601bc85f401b803201540258139000601bc31c802704da002c21b8d730422006c01d801d02aa284c2e985570a2a01a48b382631d1e02d200ec0030096006c01d8019086e08446b9800b00aa04e40378027008a053403485c522ce03240eb855720d9006e0138055008a003400d81588007015402581390c72005c006826d000613bc0aa81590552) (q (ReplayFast.packedGroup 5 0x16400e8b85067a0edc052877b0e1a406c15490370296008a00ec2f504b600a419e801d00ea00e404981cb003a02aa01cc01d0296072c7d48097001600a419e82f5043e00bc043803104321c3408b81790042453200ec02905ea0bec025801c805300bc12d81931f520bd40e594ef0052021c8768bc1177606cc5d940318846504c01c82a9292d00a617d8028805f072c02580aa805300a40258029039602aa014cfa901be072c0178097009a00c40148407017a24fa018cfa90396025c8768078805f108c059920f1f52037c2118029080e10bc151840704b60424171402985ea1c3402380710122045c7ba400f801e014c014802f00b6052c20e871324e20d9c02f80311296253c0c9803b0042487c4088179052e11d401b802705961f8458a8b1b078a1e8c9f9405b8052009c042402f8052009c04f402980b6003c1128067012a014c8a2802f1ad21e5c014938e80cf016c034800e80bf052c040403b804e2c22007c0c5001e019c063805f00ce00ec02d87c702f21b6484980bb008d017e02d8067007605e45f386d900421dd4849909900be425a063c05b0042004c62b8d2528ca31b2033c067018b009c58940bb85f60012033c05b001e02ec210805b1a4a1bcc1438bc680772fb401d80271626003c0bc805b00ce0b2c5d440bb80ce2ea201dc027017600ec5b5802100b6423a05dc24d019d01560a590bc806709a40ef402b899600aa00ec0550065001e02a801c800b001c02a80048007000c05d40598006016201cc0550071030e13681fa8127015404940c18006487205fc05501a502e602a88f4816f000c13680c2816b0154aa940ad80aa04e2055c0030231027e02a8b18813b0e8c003409b80064bca04bc0032c0d025602a811e811f023c0034091800606f2046c0550465022e02a80c081130b6c003408780061942041c055043502061eb800680ff000c4c6407d936e001a03dc003090901e6001936c80eb000c327407380061c92038c055047901beacd800680d7000ca8b40698256001a033ced9000d0196001826d1c710186001826d1bb1017e02a885280bb0154972800680b708fc0034053820a001a028c00301ed013e02a8728808f01543844045800603c2017c055179900ae13685d2804701545c44021863e001a009c31d000f000c54980550006004c2fe8007152200bc2f08a990dae130c389922906461f646c9894f021a100c4088929004213ea009c003150a015400180071532009c14980130b0a2a447d494ef01fa2a5409185071525004e136801304e201540018023049a004c003802705262a4454c80f9005e1b5c54a87750f92250440685bf151a) (ReplayFast.packedGroup 4 0x3621190ed00c1002612a806f00030004008802f0396062a000c3c5002200a412c802f016600340e5800925e2000425593008023003c0148259003a00bc053800d0396004401c840500320cec1e28373066a0f9c19992b104d20a9c14c803d006a0084009926f061e2fea008c00f003a2e142c2800d0522072c0368011206900360078023005209640218763003a072c1e2801b005a1e2c006802502fa0cc4020806b0066011c022400d8a1a094405380b303fa003401b8099014200aa01bc47f0f3e072401b402d801e010c00d929f003a00a40d889070c6256440278b850b0a096411680388037003c011840500520964021801d0036093401f8b852482161405891ee8047010c01d82510096093400780430d8a1d8c4b5802d009e1e3c00e893d0045012e0518028808b02240458132807753b401d40438052012c01480dd009a00a412c870d008a28140214045801e00745c28585005209640e59379228e01dc95892af004a00cc060804500f9013620f804d241a1c32026c0dd005100ee38692e1081209340794029839602ac00e80290812093401d800f0046504c02a403b801e072c00e805d27c6504c0a58b7900264542014c00f003a00a401c8b7b078a4f1c9228b7916fa004c38a83b50f3a020a01cc00f003a008a014c00f0396))) (q (q (ReplayFast.packedGroup 3 0x72c75480631e0e02e414f800d1dca4a0400340098002000c047825b0022156c0a582631e0e3c4405c87dd002a007a001c00f002200240e5801300ba2df41da84170f3a0474497921500061faa009c011000209640478ecc8023001400481cb002200040e9801700f601ba008c01708463ea40658001000a074c37f806f015201440329281016a01fa004c3bf000a0004031400580120044002800f002600245c29245001e0024067824d02da2e2c0578b7c8023003c00980090002072c12c82fb04fa2e140398585013a00449228a0c8027072c13e818a800b098c00081cb043a023c002805d1d9d004602b80011dcd) (ReplayFast.packedGroup 2 0x53bc17a814b04c6471c876879d0e1a097438591c4800f00040078027160900160008027002e0a4a001c00f0002009c7d48b048003004412c808f00060bd400880050002098c003800d001202fa006c0070022098c04680099f2e000a003c00308460004047825b002215440058009018601840a58263000a)) (q (ReplayFast.packedGroup 1 0x108c00580b70aa201240618061001202b405c80310d2601bc940809b09c2007a004c001000e009c149800504b2002c12d85510186108c030809f0aba) (ReplayFast.packedGroup 0 0x1004e027c1498145000a0964001800704b6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40088 : (runProg 6 (evenMask 217) (s40088,get4 s40088 0) p40088).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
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
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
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
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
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
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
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
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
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
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4133 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6477 := (m.poolC false [23, 54] [12] 0 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6525 := (m.poolC false [27, 58] [12] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 63] [12] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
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
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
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
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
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
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h14 h40 h60 h63 h64 h78 h80 h84 h88 h96 h103 h104 h107 h124 h127
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u32 := (R u96 Z1606 96)
  have u43 := (R u107 Z2189 107)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s40088 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3319,(R (R Z7201 u64 64) u80 80),(R u1 Z3 1)⟩,⟨Z599,Z4322,(R Z7852 u64 64),Z599⟩,⟨(R u29 Z1507 29),Z5217,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2412 109),Z6440,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R u65 Z127 65),Z3546,(R (R (R Z7415 u40 40) u80 80) u104 104),(R u65 Z127 65)⟩,⟨(R Z959 u20 20),Z4747,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u107 Z1800 107),Z5512,(R u107 Z1800 107),(R u107 Z1800 107)⟩,⟨(R u49 Z2586 49),Z6664,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z305,Z3773,(R Z7576 u88 88),Z305⟩,⟨Z1172,Z4896,Z1172,Z1172⟩,⟨(R Z2001 u40 40),Z5962,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2780,Z6850,Z2780,Z2780⟩⟩,⟨⟨Z500,Z4064,Z7728,Z500⟩,⟨Z1370,(R (R Z5064 u14 14) u78 78),Z1370,Z1370⟩,⟨(R u60 Z2256 60),Z6190,(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨Z2979,Z7064,Z2979,Z2979⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3357,Z7254,(R u65 Z26 65)⟩,⟨(R u109 (R u93 Z663 93) 109),Z4384,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u96 (R u93 Z1581 93) 96),Z5243,(R u96 (R u93 Z1581 93) 96),(R u96 (R u93 Z1581 93) 96)⟩,⟨(R (R Z2487 u80 80) u104 104),(R Z6530 u64 64),(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩⟩,⟨⟨Z174,Z3591,(R Z7439 u80 80),Z174⟩,⟨(R u84 Z1025 84),Z4771,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1846,Z5555,Z1846,Z1846⟩,⟨Z2628,Z6745,Z2628,Z2628⟩⟩,⟨⟨Z343,Z3825,(R Z7631 u64 64),Z343⟩,⟨(R (R Z1222 u20 20) u32 32),Z4925,(R (R Z1222 u20 20) u32 32),(R (R Z1222 u20 20) u32 32)⟩,⟨Z2156,(R Z6026 u64 64),Z2156,Z2156⟩,⟨(R u63 Z2807 63),(R (R Z6893 u40 40) u104 104),(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨Z533,(R (R Z4130 u14 14) u78 78),(R Z7767 u64 64),Z533⟩,⟨Z1406,(R (R Z5102 u14 14) u78 78),Z1406,Z1406⟩,⟨Z2286,(R (R Z6262 u40 40) u104 104),Z2286,Z2286⟩,⟨(R (R Z3047 u124 124) u127 127),Z7103,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3437,(R Z7292 u64 64),(R u1 Z43 1)⟩,⟨Z784,Z4480,Z784,Z784⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5288 u103 103),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2515 113),(R (R Z6570 u40 40) u104 104),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3653,(R (R (R Z7464 u40 40) u80 80) u104 104),(R u1 Z195 1)⟩,⟨(R u93 Z1082 93),Z4811,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1871,(R Z5627 u103 103),Z1871,Z1871⟩,⟨(R u113 Z2713 113),Z6772,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z367,Z3876,(R (R (R Z7665 u40 40) u88 88) u104 104),Z367⟩,⟨Z1321,Z4974,Z1321,Z1321⟩,⟨Z2183,(R (R Z6072 u40 40) u104 104),Z2183,Z2183⟩,⟨(R Z2862 u64 64),(R (R Z6963 u40 40) u104 104),(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨Z555,(R (R Z4152 u14 14) u78 78),(R (R Z7803 u40 40) u104 104),Z555⟩,⟨(R u96 Z1445 96),(R (R Z5125 u14 14) u78 78),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u109 Z2318 109),(R Z6326 u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7134,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3498,(R Z7341 u88 88),(R u1 Z89 1)⟩,⟨(R Z904 u20 20),(R Z4644 u103 103),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1752,(R Z5435 u103 103),Z1752,Z1752⟩,⟨(R u49 Z2532 49),(R (R Z6608 u40 40) u104 104),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z273 u14 14),Z3710,Z7517,(R Z273 u14 14)⟩,⟨Z1140,Z4844,Z1140,Z1140⟩,⟨Z1960,Z5698,Z1960,Z1960⟩,⟨Z2757,Z6812,Z2757,Z2757⟩⟩,⟨⟨(R u65 Z440 65),Z3990,(R (R Z7697 u40 40) u104 104),(R u65 Z440 65)⟩,⟨Z1345,Z5019,Z1345,Z1345⟩,⟨(R u107 Z2230 107),(R Z6122 u88 88),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u49 Z2907 49),(R (R Z7012 u40 40) u104 104),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z576,(R (R Z4182 u14 14) u78 78),Z7819,Z576⟩,⟨(R u93 Z1486 93),(R (R Z5160 u14 14) u78 78),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2337 45),Z6384,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3206,Z7160,Z3206,Z3206⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3328,(R Z7214 u64 64),(R u1 Z7 1)⟩,⟨Z606,Z4336,Z606,Z606⟩,⟨(R u96 (R u93 Z1530 93) 96),Z5223,(R u96 (R u93 Z1530 93) 96),(R u96 (R u93 Z1530 93) 96)⟩,⟨(R (R Z2456 u40 40) u64 64),(R (R (R Z6464 u40 40) u88 88) u104 104),(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩⟩,⟨⟨Z141,Z3551,(R Z7420 u80 80),Z141⟩,⟨(R u84 Z968 84),(R (R Z4754 u14 14) u78 78),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1820,Z5523,Z1820,Z1820⟩,⟨(R u49 Z2590 49),Z6690,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z314,Z3795,(R (R Z7589 u40 40) u104 104),Z314⟩,⟨Z1191,(R (R Z4907 u14 14) u78 78),Z1191,Z1191⟩,⟨(R u45 Z2090 45),(R Z5982 u88 88),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z2784,(R (R Z6858 u40 40) u104 104),Z2784,Z2784⟩⟩,⟨⟨(R Z507 u78 78),Z4076,Z7735,(R Z507 u78 78)⟩,⟨Z1382,(R (R Z5069 u14 14) u78 78),Z1382,Z1382⟩,⟨Z2260,(R (R Z6204 u40 40) u104 104),Z2260,Z2260⟩,⟨Z2991,(R Z7073 u80 80),Z2991,Z2991⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3375,(R (R Z7267 u40 40) u104 104),(R u65 Z30 65)⟩,⟨Z746,Z4408,Z746,Z746⟩,⟨(R u93 Z1593 93),Z5251,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2497 49),(R (R Z6540 u40 40) u104 104),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z178,Z3620,(R (R (R Z7445 u40 40) u80 80) u104 104),Z178⟩,⟨(R u84 Z1035 84),Z4777,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1853,(R Z5564 u103 103),Z1853,Z1853⟩,⟨(R Z2651 u20 20),(R (R Z6756 u40 40) u104 104),(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨(R Z350 u103 103),Z3829,(R Z7637 u88 88),(R Z350 u103 103)⟩,⟨(R (R Z1227 u20 20) u32 32),Z4930,(R (R Z1227 u20 20) u32 32),(R (R Z1227 u20 20) u32 32)⟩,⟨Z2162,Z6036,Z2162,Z2162⟩,⟨(R (R Z2834 u103 103) u127 127),Z6911,(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨Z539,(R (R Z4134 u14 14) u78 78),(R (R Z7772 u40 40) u104 104),Z539⟩,⟨Z1410,(R (R (R Z5107 u14 14) u78 78) u103 103),Z1410,Z1410⟩,⟨(R u45 Z2299 45),(R Z6290 u64 64),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u60 Z3060 60),(R Z7111 u88 88),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3464,(R Z7301 u80 80),(R u65 Z62 65)⟩,⟨(R (R Z803 u14 14) u32 32),Z4500,(R (R Z803 u14 14) u32 32),(R (R Z803 u14 14) u32 32)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5303,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2519 113),Z6580,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3672,(R Z7468 u80 80),(R u65 Z227 65)⟩,⟨Z1095,Z4817,Z1095,Z1095⟩,⟨(R u109 Z1906 109),Z5645,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2726 113),(R Z6783 u80 80),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z378 u40 40),Z3881,(R Z7669 u88 88),(R Z378 u40 40)⟩,⟨Z1327,(R Z4983 u103 103),Z1327,Z1327⟩,⟨Z2187,Z6084,Z2187,Z2187⟩,⟨Z2867,(R Z6979 u88 88),Z2867,Z2867⟩⟩,⟨⟨Z559,(R (R Z4156 u14 14) u78 78),(R (R (R Z7807 u40 40) u64 64) u104 104),Z559⟩,⟨(R u84 Z1453 84),(R (R Z5131 u14 14) u78 78),(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u109 Z2322 109),(R (R Z6346 u64 64) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R (R Z3179 u61 61) u64 64),(R (R Z7145 u40 40) u104 104),(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3505,(R (R Z7370 u40 40) u104 104),(R u1 Z99 1)⟩,⟨(R u84 Z920 84),Z4668,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1756,Z5441,Z1756,Z1756⟩,⟨(R u113 Z2552 113),(R (R Z6616 u40 40) u104 104),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z285,Z3739,(R (R Z7531 u40 40) u104 104),Z285⟩,⟨(R Z1145 u88 88),Z4861,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1970,(R Z5766 u103 103),Z1970,Z1970⟩,⟨Z2768,(R Z6826 u88 88),Z2768,Z2768⟩⟩,⟨⟨(R u65 Z452 65),Z3998,(R (R Z7708 u40 40) u104 104),(R u65 Z452 65)⟩,⟨Z1352,(R Z5032 u103 103),Z1352,Z1352⟩,⟨(R u107 Z2234 107),(R (R Z6138 u40 40) u104 104),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u113 Z2933 113),Z7016,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z580,Z4200,Z7823,Z580⟩,⟨(R u93 Z1490 93),(R (R (R Z5167 u14 14) u78 78) u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2360 109),Z6392,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7170,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3335,(R Z7231 u88 88),(R u1 Z18 1)⟩,⟨(R Z613 u80 80),Z4354,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1553,Z5230,Z1553,Z1553⟩,⟨(R (R Z2461 u40 40) u64 64),(R Z6482 u88 88),(R (R Z2461 u40 40) u64 64),(R (R Z2461 u40 40) u64 64)⟩⟩,⟨⟨(R Z162 u20 20),Z3572,(R (R Z7427 u80 80) u88 88),(R Z162 u20 20)⟩,⟨Z979,(R (R Z4759 u14 14) u78 78),Z979,Z979⟩,⟨Z1827,Z5528,Z1827,Z1827⟩,⟨(R u113 Z2604 113),(R Z6706 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z321,Z3803,(R (R Z7606 u40 40) u104 104),Z321⟩,⟨(R Z1197 u88 88),(R (R Z4912 u14 14) u78 78),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u109 Z2116 109),Z5996,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u63 Z2789 63),(R (R (R Z6862 u40 40) u64 64) u104 104),(R u63 Z2789 63),(R u63 Z2789 63)⟩⟩,⟨⟨(R Z511 u78 78),Z4096,(R (R Z7743 u40 40) u104 104),(R Z511 u78 78)⟩,⟨Z1388,(R (R Z5090 u14 14) u78 78),Z1388,Z1388⟩,⟨(R u107 Z2270 107),(R Z6230 u64 64),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R Z2995 u124 124),(R Z7078 u80 80),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩⟩,⟨⟨⟨Z35,Z3397,(R (R (R Z7271 u40 40) u64 64) u104 104),Z35⟩,⟨Z767,(R Z4438 u103 103),Z767,Z767⟩,⟨(R u96 (R Z1654 u88 88) 96),(R Z5269 u103 103),(R u96 (R Z1654 u88 88) 96),(R u96 (R Z1654 u88 88) 96)⟩,⟨(R u113 Z2507 113),Z6554,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z182,Z3639,(R (R Z7452 u64 64) u80 80),Z182⟩,⟨(R u84 Z1039 84),Z4799,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1860,Z5596,Z1860,Z1860⟩,⟨(R u84 Z2667 84),Z6761,(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨Z354,Z3859,(R Z7641 u88 88),Z354⟩,⟨(R u93 Z1286 93),(R Z4958 u103 103),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2171,Z6048,Z2171,Z2171⟩,⟨(R (R Z2838 u103 103) u127 127),(R (R (R Z6938 u40 40) u80 80) u104 104),(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨Z544,(R (R Z4138 u14 14) u78 78),Z7776,Z544⟩,⟨Z1416,(R (R Z5113 u14 14) u78 78),Z1416,Z1416⟩,⟨(R u45 Z2305 45),(R Z6306 u80 80),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R u60 Z3067 60),Z7118,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3471,(R Z7320 u88 88),(R u65 Z66 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4576,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1729,Z5419,Z1729,Z1729⟩,⟨(R u49 Z2524 49),Z6594,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z244,Z3680,(R Z7476 u80 80),Z244⟩,⟨Z1108,Z4822,Z1108,Z1108⟩,⟨Z1943,Z5668,Z1943,Z1943⟩,⟨Z2738,(R Z6787 u80 80),Z2738,Z2738⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z3885,(R (R Z7677 u64 64) u88 88),(R (R Z401 u80 80) u104 104)⟩,⟨Z1331,(R Z4994 u103 103),Z1331,Z1331⟩,⟨(R u107 Z2219 107),Z6092,(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨(R Z2887 u104 104),Z6987,(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨Z568,(R (R Z4163 u14 14) u78 78),(R (R (R Z7811 u40 40) u64 64) u104 104),Z568⟩,⟨(R u29 Z1470 29),(R (R Z5148 u14 14) u78 78),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2326 109),Z6358,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3183 u61 61),(R (R Z7149 u40 40) u104 104),(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3531,(R (R Z7374 u40 40) u104 104),(R u1 Z103 1)⟩,⟨Z926,Z4734,Z926,Z926⟩,⟨Z1762,(R Z5465 u103 103),Z1762,Z1762⟩,⟨(R u113 Z2556 113),(R (R Z6624 u40 40) u104 104),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z294 u78 78),Z3760,(R (R Z7542 u40 40) u104 104),(R Z294 u78 78)⟩,⟨Z1149,Z4872,Z1149,Z1149⟩,⟨(R Z1974 u104 104),(R Z5794 u103 103),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2772,Z6835,Z2772,Z2772⟩⟩,⟨⟨Z475,Z4034,Z7712,Z475⟩,⟨Z1356,Z5040,Z1356,Z1356⟩,⟨(R u107 Z2238 107),Z6156,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u60 Z2949 60),(R Z7021 u64 64),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨Z584,(R Z4224 u103 103),Z7830,Z584⟩,⟨(R u93 Z1494 93),(R (R Z5174 u14 14) u78 78),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2382,(R Z6402 u88 88),Z2382,Z2382⟩,⟨(R u63 (R Z3237 u61 61) 63),(R (R Z7180 u40 40) u104 104),(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3351,Z7243,(R u65 Z22 65)⟩,⟨(R u45 (R u29 Z634 29) 45),Z4370,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1567 29),Z5238,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R (R Z2483 u80 80) u104 104),(R (R Z6502 u40 40) u104 104),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩⟩,⟨⟨(R Z166 u20 20),Z3579,(R (R (R Z7433 u64 64) u80 80) u88 88),(R Z166 u20 20)⟩,⟨(R u84 Z1018 84),(R (R Z4764 u14 14) u78 78),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1834,Z5549,Z1834,Z1834⟩,⟨(R u113 Z2614 113),Z6724,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z331,Z3816,(R (R Z7610 u40 40) u104 104),Z331⟩,⟨Z1204,(R (R Z4917 u14 14) u78 78),Z1204,Z1204⟩,⟨Z2136,Z6008,Z2136,Z2136⟩,⟨(R u63 Z2801 63),(R Z6877 u64 64),(R u63 Z2801 63),(R u63 Z2801 63)⟩⟩,⟨⟨Z517,Z4116,(R (R (R Z7747 u40 40) u64 64) u104 104),Z517⟩,⟨Z1396,(R (R Z5095 u14 14) u78 78),Z1396,Z1396⟩,⟨(R u107 Z2277 107),Z6242,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u63 (R u60 Z3000 60) 63),(R Z7095 u88 88),(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3422,Z7284,(R u1 Z39 1)⟩,⟨(R Z773 u80 80),Z4454,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u96 (R (R Z1658 u80 80) u88 88) 96),Z5281,(R u96 (R (R Z1658 u80 80) u88 88) 96),(R u96 (R (R Z1658 u80 80) u88 88) 96)⟩,⟨(R u113 Z2511 113),Z6562,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u84 Z186 84),Z3645,(R (R Z7460 u64 64) u80 80),(R u84 Z186 84)⟩,⟨(R u29 Z1044 29),(R Z4805 u103 103),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1867 u104 104),Z5620,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2681,Z6766,Z2681,Z2681⟩⟩,⟨⟨Z359,Z3868,(R (R (R Z7661 u40 40) u88 88) u104 104),Z359⟩,⟨(R u93 Z1299 93),Z4969,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2178,Z6058,Z2178,Z2178⟩,⟨Z2844,(R (R Z6945 u64 64) u80 80),Z2844,Z2844⟩⟩,⟨⟨(R u107 Z548 107),(R (R Z4143 u14 14) u78 78),(R (R Z7799 u40 40) u104 104),(R u107 Z548 107)⟩,⟨(R (R Z1434 u20 20) u32 32),(R (R (R Z5119 u14 14) u78 78) u103 103),(R (R Z1434 u20 20) u32 32),(R (R Z1434 u20 20) u32 32)⟩,⟨(R u109 Z2314 109),(R Z6316 u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R (R u60 Z3074 60) u64 64),Z7124,(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3491,(R Z7332 u88 88),(R u65 Z70 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4608,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1737,Z5426,Z1737,Z1737⟩,⟨(R u49 Z2528 49),(R Z6600 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z266,Z3688,(R (R Z7493 u40 40) u104 104),Z266⟩,⟨Z1118,Z4831,Z1118,Z1118⟩,⟨(R Z1948 u40 40),Z5678,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2749,(R (R Z6798 u40 40) u104 104),Z2749,Z2749⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),(R (R Z3978 u14 14) u78 78),(R Z7685 u88 88),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨Z1337,(R Z5013 u103 103),Z1337,Z1337⟩,⟨(R u107 Z2223 107),Z6106,(R u107 Z2223 107),(R u107 Z2223 107)⟩,⟨(R (R Z2891 u88 88) u104 104),(R (R Z7001 u40 40) u104 104),(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨Z572,(R (R Z4172 u14 14) u78 78),(R (R Z7815 u40 40) u104 104),Z572⟩,⟨(R u29 Z1477 29),(R (R Z5153 u14 14) u78 78),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2331 45),(R (R Z6370 u40 40) u104 104),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3198,Z7155,Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3540,(R Z7406 u80 80),(R u65 Z117 65)⟩,⟨Z953,Z4739,Z953,Z953⟩,⟨Z1788,Z5479,Z1788,Z1788⟩,⟨(R u49 Z2576 49),Z6638,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z298 u78 78),Z3764,Z7558,(R Z298 u78 78)⟩,⟨Z1161,(R Z4879 u103 103),Z1161,Z1161⟩,⟨Z1996,Z5845,Z1996,Z1996⟩,⟨Z2776,Z6842,Z2776,Z2776⟩⟩,⟨⟨Z488,(R (R Z4052 u14 14) u78 78),Z7720,Z488⟩,⟨Z1360,(R (R Z5059 u14 14) u78 78),Z1360,Z1360⟩,⟨Z2242,(R Z6174 u80 80),Z2242,Z2242⟩,⟨(R u60 Z2961 60),(R (R Z7045 u40 40) u104 104),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨Z591,Z4314,(R Z7847 u64 64),Z591⟩,⟨(R u93 Z1498 93),(R (R Z5188 u14 14) u78 78),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u63 (R u45 Z2396 45) 63),(R (R Z6420 u40 40) u104 104),(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,⟨(R u96 Z3310 96),(R Z7191 u80 80),(R u96 Z3310 96),(R u96 Z3310 96)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3320,(R (R Z7207 u40 40) u104 104),(R u1 Z4 1)⟩,⟨Z600,Z4324,Z600,Z600⟩,⟨(R u29 Z1509 29),Z5218,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6442,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨(R u65 Z128 65),Z3547,(R Z7416 u80 80),(R u65 Z128 65)⟩,⟨(R Z960 u20 20),Z4749,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u107 Z1811 107),(R Z5513 u103 103),(R u107 Z1811 107),(R u107 Z1811 107)⟩,⟨(R u49 Z2587 49),(R Z6672 u64 64),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z308,Z3774,(R (R Z7577 u64 64) u88 88),Z308⟩,⟨Z1173,Z4899,Z1173,Z1173⟩,⟨(R Z2002 u40 40),Z5966,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2781,Z6852,Z2781,Z2781⟩⟩,⟨⟨Z501,Z4068,Z7730,Z501⟩,⟨Z1374,(R (R (R Z5065 u14 14) u78 78) u103 103),Z1374,Z1374⟩,⟨Z2257,Z6194,Z2257,Z2257⟩,⟨Z2982,(R Z7069 u80 80),Z2982,Z2982⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3359,(R (R Z7257 u40 40) u104 104),(R u65 Z27 65)⟩,⟨(R u109 (R u93 Z664 93) 109),(R Z4392 u103 103),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u96 (R u93 Z1582 93) 96),Z5245,(R u96 (R u93 Z1582 93) 96),(R u96 (R u93 Z1582 93) 96)⟩,⟨(R u49 Z2490 49),Z6534,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u84 Z175 84),Z3593,(R Z7440 u80 80),(R u84 Z175 84)⟩,⟨(R u84 Z1029 84),Z4772,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1847,(R Z5559 u103 103),Z1847,Z1847⟩,⟨(R u60 Z2633 60),Z6748,(R u60 Z2633 60),(R u60 Z2633 60)⟩⟩,⟨⟨Z347,Z3826,(R Z7633 u88 88),Z347⟩,⟨(R (R Z1223 u20 20) u32 32),Z4927,(R (R Z1223 u20 20) u32 32),(R (R Z1223 u20 20) u32 32)⟩,⟨Z2157,(R Z6028 u64 64),Z2157,Z2157⟩,⟨Z2810,Z6894,Z2810,Z2810⟩⟩,⟨⟨(R Z534 u43 43),(R (R Z4131 u14 14) u78 78),(R (R Z7769 u40 40) u104 104),(R Z534 u43 43)⟩,⟨Z1407,(R (R Z5103 u14 14) u78 78),Z1407,Z1407⟩,⟨(R Z2294 u124 124),(R (R Z6264 u40 40) u104 104),(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨(R u60 Z3054 60),(R Z7106 u64 64),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3460,(R (R Z7295 u80 80) u88 88),(R u1 Z44 1)⟩,⟨Z786,(R Z4482 u103 103),Z786,Z786⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5290 u103 103),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2516 113),(R (R Z6572 u40 40) u104 104),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z218,Z3654,(R (R (R Z7465 u40 40) u80 80) u104 104),Z218⟩,⟨(R u93 Z1083 93),Z4813,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u45 Z1873 45),(R Z5628 u103 103),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2714 113),Z6774,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z370,Z3877,(R (R (R (R Z7666 u40 40) u64 64) u88 88) u104 104),Z370⟩,⟨Z1322,Z4975,Z1322,Z1322⟩,⟨Z2184,Z6074,Z2184,Z2184⟩,⟨(R (R Z2864 u40 40) u64 64),(R (R (R Z6974 u40 40) u88 88) u104 104),(R (R Z2864 u40 40) u64 64),(R (R Z2864 u40 40) u64 64)⟩⟩,⟨⟨(R u107 Z556 107),(R (R Z4153 u14 14) u78 78),(R (R Z7804 u40 40) u104 104),(R u107 Z556 107)⟩,⟨(R u84 Z1447 84),(R (R Z5128 u14 14) u78 78),(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u109 Z2319 109),(R Z6328 u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7137 u40 40) u104 104),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3500,(R (R Z7345 u40 40) u104 104),(R u1 Z90 1)⟩,⟨(R Z905 u20 20),Z4656,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1753,Z5436,Z1753,Z1753⟩,⟨(R u113 Z2549 113),(R (R Z6610 u40 40) u104 104),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z276,Z3712,Z7519,Z276⟩,⟨(R Z1142 u88 88),Z4847,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1967,Z5700,Z1967,Z1967⟩,⟨Z2762,(R Z6818 u88 88),Z2762,Z2762⟩⟩,⟨⟨(R u65 Z441 65),Z3991,(R (R Z7705 u40 40) u104 104),(R u65 Z441 65)⟩,⟨Z1347,(R Z5021 u103 103),Z1347,Z1347⟩,⟨(R u107 Z2231 107),Z6126,(R u107 Z2231 107),(R u107 Z2231 107)⟩,⟨(R u113 Z2921 113),(R (R Z7013 u40 40) u104 104),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z577,(R (R Z4183 u14 14) u78 78),Z7820,Z577⟩,⟨(R u93 Z1487 93),(R (R Z5161 u14 14) u78 78),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2356 109),Z6386,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3207,Z7161,Z3207,Z3207⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3331,(R (R Z7219 u40 40) u104 104),(R u1 Z8 1)⟩,⟨Z607,(R Z4340 u103 103),Z607,Z607⟩,⟨(R u93 Z1531 93),Z5225,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R Z2458 u64 64),(R Z6476 u88 88),(R Z2458 u64 64),(R Z2458 u64 64)⟩⟩,⟨⟨Z150,Z3563,(R (R Z7423 u80 80) u88 88),Z150⟩,⟨(R u84 Z969 84),(R (R Z4755 u14 14) u78 78),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1821,(R Z5524 u103 103),Z1821,Z1821⟩,⟨(R u49 Z2591 49),Z6692,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z315,Z3797,(R (R Z7597 u40 40) u104 104),Z315⟩,⟨Z1193,(R (R Z4908 u14 14) u78 78),Z1193,Z1193⟩,⟨(R Z2107 u43 43),Z5986,(R Z2107 u43 43),(R Z2107 u43 43)⟩,⟨Z2785,(R (R Z6859 u40 40) u104 104),Z2785,Z2785⟩⟩,⟨⟨(R Z508 u78 78),Z4088,Z7737,(R Z508 u78 78)⟩,⟨Z1383,(R (R Z5071 u14 14) u78 78),Z1383,Z1383⟩,⟨(R u60 Z2261 60),Z6206,(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨Z2992,(R (R (R Z7074 u40 40) u80 80) u104 104),Z2992,Z2992⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3382,(R (R Z7268 u40 40) u104 104),(R u65 Z31 65)⟩,⟨Z747,Z4414,Z747,Z747⟩,⟨(R u96 Z1639 96),Z5253,(R u96 Z1639 96),(R u96 Z1639 96)⟩,⟨(R u49 Z2498 49),Z6542,(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨(R u84 Z179 84),Z3632,(R Z7446 u80 80),(R u84 Z179 84)⟩,⟨(R (R u84 Z1036 84) u88 88),Z4779,(R (R u84 Z1036 84) u88 88),(R (R u84 Z1036 84) u88 88)⟩,⟨Z1854,Z5568,Z1854,Z1854⟩,⟨Z2660,Z6757,Z2660,Z2660⟩⟩,⟨⟨(R Z351 u103 103),Z3830,(R Z7638 u88 88),(R Z351 u103 103)⟩,⟨Z1254,Z4932,Z1254,Z1254⟩,⟨Z2164,Z6038,Z2164,Z2164⟩,⟨(R Z2835 u127 127),Z6912,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨Z541,(R (R Z4135 u14 14) u78 78),(R (R Z7773 u40 40) u104 104),Z541⟩,⟨Z1411,(R (R Z5108 u14 14) u78 78),Z1411,Z1411⟩,⟨(R u45 Z2301 45),(R Z6294 u80 80),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u60 Z3061 60),(R Z7115 u88 88),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3465,(R Z7304 u80 80),(R u65 Z63 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4506,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1712,Z5305,Z1712,Z1712⟩,⟨(R u113 Z2521 113),Z6586,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3674,(R Z7471 u80 80),(R u65 Z232 65)⟩,⟨Z1096,(R Z4818 u103 103),Z1096,Z1096⟩,⟨(R u109 Z1917 109),Z5648,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2731,(R Z6784 u80 80),Z2731,Z2731⟩⟩,⟨⟨(R Z379 u40 40),Z3882,(R Z7671 u88 88),(R Z379 u40 40)⟩,⟨Z1328,Z4984,Z1328,Z1328⟩,⟨Z2188,Z6086,Z2188,Z2188⟩,⟨Z2868,(R (R Z6981 u64 64) u88 88),Z2868,Z2868⟩⟩,⟨⟨Z565,(R (R (R Z4159 u14 14) u78 78) u103 103),(R (R Z7808 u40 40) u104 104),Z565⟩,⟨(R u96 (R u84 Z1456 84) 96),(R (R Z5133 u14 14) u78 78),(R u96 (R u84 Z1456 84) 96),(R u96 (R u84 Z1456 84) 96)⟩,⟨(R u109 Z2323 109),(R (R Z6348 u64 64) u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R (R Z3180 u61 61) u64 64),(R (R Z7146 u40 40) u104 104),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3506,(R (R Z7371 u40 40) u104 104),(R u1 Z100 1)⟩,⟨(R u84 Z921 84),Z4714,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1759,Z5445,Z1759,Z1759⟩,⟨(R u113 Z2553 113),(R (R Z6618 u40 40) u104 104),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z286,Z3756,(R (R Z7539 u40 40) u104 104),Z286⟩,⟨Z1146,Z4864,Z1146,Z1146⟩,⟨(R Z1971 u104 104),Z5769,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2769,(R (R Z6828 u64 64) u88 88),Z2769,Z2769⟩⟩,⟨⟨Z455,Z4002,(R (R Z7709 u40 40) u104 104),Z455⟩,⟨Z1353,(R Z5034 u103 103),Z1353,Z1353⟩,⟨(R u107 Z2235 107),(R (R Z6140 u40 40) u104 104),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u113 Z2934 113),Z7017,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z581,Z4202,(R Z7826 u64 64),Z581⟩,⟨(R u93 Z1491 93),(R (R (R Z5168 u14 14) u78 78) u103 103),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2361 109),Z6394,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z7171 u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3337,(R (R Z7237 u64 64) u88 88),(R u65 Z19 65)⟩,⟨(R Z614 u80 80),Z4356,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u29 Z1564 29),Z5231,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2467,(R Z6484 u88 88),Z2467,Z2467⟩⟩,⟨⟨Z163,Z3574,(R (R Z7429 u80 80) u88 88),Z163⟩,⟨Z980,(R (R (R Z4760 u14 14) u78 78) u103 103),Z980,Z980⟩,⟨Z1828,(R Z5543 u103 103),Z1828,Z1828⟩,⟨(R u113 Z2605 113),(R Z6710 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z323,Z3806,(R (R Z7607 u40 40) u104 104),Z323⟩,⟨(R Z1198 u88 88),(R (R (R Z4913 u14 14) u78 78) u103 103),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u109 (R u107 Z2121 107) 109),(R (R Z5998 u40 40) u104 104),(R u109 (R u107 Z2121 107) 109),(R u109 (R u107 Z2121 107) 109)⟩,⟨(R u63 Z2795 63),Z6863,(R u63 Z2795 63),(R u63 Z2795 63)⟩⟩,⟨⟨Z512,Z4104,(R (R Z7744 u40 40) u104 104),Z512⟩,⟨Z1391,(R (R Z5092 u14 14) u78 78),Z1391,Z1391⟩,⟨(R u107 Z2272 107),(R Z6232 u64 64),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R Z2996 u124 124),(R Z7079 u80 80),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3399,Z7274,(R u1 Z36 1)⟩,⟨Z768,Z4442,Z768,Z768⟩,⟨(R u96 (R Z1655 u80 80) 96),Z5272,(R u96 (R Z1655 u80 80) 96),(R u96 (R Z1655 u80 80) 96)⟩,⟨(R u113 Z2508 113),Z6556,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u84 Z183 84),Z3641,(R (R (R Z7453 u40 40) u80 80) u104 104),(R u84 Z183 84)⟩,⟨(R (R u84 Z1040 84) u88 88),Z4800,(R (R u84 Z1040 84) u88 88),(R (R u84 Z1040 84) u88 88)⟩,⟨Z1864,Z5610,Z1864,Z1864⟩,⟨(R u84 Z2670 84),Z6762,(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨Z355,Z3860,(R (R (R Z7644 u40 40) u88 88) u104 104),Z355⟩,⟨(R u93 Z1287 93),Z4961,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2175,Z6050,Z2175,Z2175⟩,⟨(R (R Z2839 u103 103) u127 127),(R Z6939 u80 80),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R u107 Z545 107),(R (R Z4139 u14 14) u78 78),Z7778,(R u107 Z545 107)⟩,⟨(R u60 Z1417 60),(R (R Z5115 u14 14) u78 78),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u45 Z2310 45),(R Z6310 u80 80),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u60 Z3068 60),(R (R Z7120 u40 40) u104 104),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3472,Z7323,(R u65 Z67 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4584,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1734,Z5421,Z1734,Z1734⟩,⟨(R u49 Z2525 49),Z6596,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z247,Z3682,(R Z7480 u80 80),Z247⟩,⟨Z1111,Z4824,Z1111,Z1111⟩,⟨(R Z1945 u40 40),Z5670,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2743,(R Z6788 u80 80),Z2743,Z2743⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z3886,(R Z7682 u88 88),(R (R Z402 u88 88) u104 104)⟩,⟨Z1333,Z4995,Z1333,Z1333⟩,⟨(R u107 Z2220 107),Z6094,(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨(R Z2888 u88 88),(R (R Z6993 u40 40) u104 104),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨Z569,(R (R Z4164 u14 14) u78 78),(R (R Z7812 u40 40) u104 104),Z569⟩,⟨(R u29 Z1471 29),(R (R (R Z5149 u14 14) u78 78) u103 103),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2328 109),Z6362,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3195,(R (R Z7150 u40 40) u104 104),Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3533,(R (R (R Z7376 u40 40) u64 64) u104 104),(R u1 Z104 1)⟩,⟨Z927,Z4736,Z927,Z927⟩,⟨Z1763,Z5469,Z1763,Z1763⟩,⟨(R u113 Z2557 113),(R (R (R Z6626 u40 40) u64 64) u104 104),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z295 u78 78),Z3761,(R (R Z7543 u40 40) u104 104),(R Z295 u78 78)⟩,⟨Z1154,Z4874,Z1154,Z1154⟩,⟨Z1975,(R Z5819 u103 103),Z1975,Z1975⟩,⟨Z2773,Z6839,Z2773,Z2773⟩⟩,⟨⟨Z479,Z4036,Z7715,Z479⟩,⟨Z1357,Z5047,Z1357,Z1357⟩,⟨(R u107 Z2239 107),Z6158,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u60 Z2950 60),Z7024,(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨Z585,Z4234,(R Z7831 u64 64),Z585⟩,⟨(R u93 Z1495 93),(R (R Z5176 u14 14) u78 78),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2384 45),Z6410,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3304,Z7181,Z3304,Z3304⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3352,Z7245,(R u65 Z23 65)⟩,⟨(R u45 (R u29 Z637 29) 45),Z4374,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u63 (R u29 Z1568 29) 63),(R Z5239 u103 103),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R Z2484 u80 80),Z6518,(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨(R Z167 u20 20),Z3581,(R (R (R Z7436 u40 40) u80 80) u104 104),(R Z167 u20 20)⟩,⟨(R u84 Z1019 84),(R (R Z4766 u14 14) u78 78),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1838,(R Z5551 u103 103),Z1838,Z1838⟩,⟨(R u113 Z2615 113),Z6726,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z332,Z3818,(R (R (R Z7611 u40 40) u64 64) u104 104),Z332⟩,⟨Z1205,(R (R Z4919 u14 14) u78 78),Z1205,Z1205⟩,⟨Z2150,Z6014,Z2150,Z2150⟩,⟨Z2803,Z6879,Z2803,Z2803⟩⟩,⟨⟨Z518,(R (R Z4122 u14 14) u78 78),Z7748,Z518⟩,⟨Z1400,(R (R Z5097 u14 14) u78 78),Z1400,Z1400⟩,⟨Z2279,(R Z6246 u88 88),Z2279,Z2279⟩,⟨(R u63 (R u60 Z3004 60) 63),(R (R Z7099 u40 40) u104 104),(R u63 (R u60 Z3004 60) 63),(R u63 (R u60 Z3004 60) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3424,Z7287,(R u1 Z40 1)⟩,⟨(R Z774 u80 80),Z4462,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5283,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2512 113),Z6564,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u84 Z187 84),Z3647,(R (R (R Z7461 u40 40) u80 80) u104 104),(R u84 Z187 84)⟩,⟨(R u93 Z1070 93),Z4806,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1868,Z5621,Z1868,Z1868⟩,⟨(R u49 Z2682 49),(R Z6767 u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z361,Z3873,(R (R (R Z7662 u40 40) u88 88) u104 104),Z361⟩,⟨Z1304,Z4970,Z1304,Z1304⟩,⟨Z2180,Z6062,Z2180,Z2180⟩,⟨Z2847,Z6948,Z2847,Z2847⟩⟩,⟨⟨Z550,(R (R Z4144 u14 14) u78 78),(R (R Z7800 u40 40) u104 104),Z550⟩,⟨(R u96 Z1440 96),(R (R Z5120 u14 14) u78 78),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u109 Z2315 109),(R (R (R Z6318 u40 40) u80 80) u104 104),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R (R u60 Z3075 60) u64 64),Z7125,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3493,(R (R (R Z7335 u40 40) u88 88) u104 104),(R u65 Z71 65)⟩,⟨Z883,Z4616,Z883,Z883⟩,⟨Z1749,Z5427,Z1749,Z1749⟩,⟨(R u49 Z2529 49),(R (R Z6602 u40 40) u104 104),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z269 u14 14),Z3703,(R (R (R Z7504 u40 40) u88 88) u104 104),(R Z269 u14 14)⟩,⟨Z1119,Z4833,Z1119,Z1119⟩,⟨(R Z1950 u40 40),(R Z5682 u103 103),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨Z2750,(R Z6805 u64 64),Z2750,Z2750⟩⟩,⟨⟨Z406,(R (R Z3979 u14 14) u78 78),(R (R Z7686 u64 64) u88 88),Z406⟩,⟨Z1341,Z5014,Z1341,Z1341⟩,⟨(R u107 Z2224 107),(R Z6110 u80 80),(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨(R (R Z2892 u88 88) u104 104),(R (R Z7009 u40 40) u104 104),(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨Z573,(R (R Z4174 u14 14) u78 78),(R (R (R Z7816 u40 40) u64 64) u104 104),Z573⟩,⟨(R (R u29 Z1483 29) u61 61),(R (R Z5155 u14 14) u78 78),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u45 Z2332 45),(R (R Z6372 u40 40) u104 104),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3199,Z7156,Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3542,(R Z7408 u80 80),(R u65 Z118 65)⟩,⟨Z954,Z4741,Z954,Z954⟩,⟨(R Z1789 u43 43),(R Z5483 u103 103),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u49 Z2577 49),(R Z6649 u64 64),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R Z299 u78 78),Z3765,(R Z7565 u64 64),(R Z299 u78 78)⟩,⟨Z1167,(R Z4881 u103 103),Z1167,Z1167⟩,⟨(R Z1998 u40 40),Z5848,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨Z2777,Z6844,Z2777,Z2777⟩⟩,⟨⟨Z489,Z4054,Z7721,Z489⟩,⟨Z1363,(R (R Z5060 u14 14) u78 78),Z1363,Z1363⟩,⟨Z2253,Z6178,Z2253,Z2253⟩,⟨(R u60 Z2962 60),Z7055,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z593,Z4318,Z7849,Z593⟩,⟨(R u93 Z1499 93),Z5208,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2397 45),Z6422,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨(R (R Z3311 u124 124) u127 127),(R (R (R Z7194 u40 40) u80 80) u104 104),(R (R Z3311 u124 124) u127 127),(R (R Z3311 u124 124) u127 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3323,Z7210,(R u1 Z5 1)⟩,⟨Z601,Z4330,Z601,Z601⟩,⟨(R u96 (R u93 Z1527 93) 96),Z5220,(R u96 (R u93 Z1527 93) 96),(R u96 (R u93 Z1527 93) 96)⟩,⟨Z2435,(R Z6446 u64 64),Z2435,Z2435⟩⟩,⟨⟨(R u65 Z129 65),Z3548,(R Z7418 u80 80),(R u65 Z129 65)⟩,⟨Z962,(R (R Z4751 u14 14) u78 78),Z962,Z962⟩,⟨(R Z1814 u103 103),Z5516,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2588 49),Z6676,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z309,Z3793,(R (R Z7580 u40 40) u104 104),Z309⟩,⟨Z1174,(R (R Z4904 u14 14) u78 78),Z1174,Z1174⟩,⟨Z2003,(R Z5970 u80 80),Z2003,Z2003⟩,⟨Z2782,(R (R Z6856 u40 40) u104 104),Z2782,Z2782⟩⟩,⟨⟨Z505,Z4070,(R (R Z7733 u40 40) u104 104),Z505⟩,⟨Z1376,(R (R Z5066 u14 14) u78 78),Z1376,Z1376⟩,⟨(R u60 Z2258 60),Z6198,(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨Z2989,(R (R Z7070 u80 80) u88 88),Z2989,Z2989⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3368,(R (R Z7265 u40 40) u104 104),(R u65 Z28 65)⟩,⟨Z724,Z4402,Z724,Z724⟩,⟨(R u93 Z1590 93),Z5249,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2493 49),Z6536,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z176,Z3596,(R Z7441 u80 80),Z176⟩,⟨(R u84 Z1030 84),Z4774,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1848,(R Z5561 u103 103),Z1848,Z1848⟩,⟨(R u60 Z2642 60),(R Z6749 u80 80),(R u60 Z2642 60),(R u60 Z2642 60)⟩⟩,⟨⟨(R Z348 u103 103),Z3827,(R (R (R Z7635 u40 40) u88 88) u104 104),(R Z348 u103 103)⟩,⟨(R Z1224 u20 20),Z4928,(R Z1224 u20 20),(R Z1224 u20 20)⟩,⟨Z2159,Z6030,Z2159,Z2159⟩,⟨Z2817,Z6896,Z2817,Z2817⟩⟩,⟨⟨(R Z536 u43 43),(R (R Z4132 u14 14) u78 78),(R (R Z7770 u40 40) u104 104),(R Z536 u43 43)⟩,⟨Z1408,(R (R Z5105 u14 14) u78 78),Z1408,Z1408⟩,⟨(R u45 Z2297 45),Z6278,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u60 Z3055 60),(R Z7107 u88 88),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3462,(R (R (R Z7299 u40 40) u80 80) u104 104),(R u1 Z45 1)⟩,⟨Z795,Z4494,Z795,Z795⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5294,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2517 113),Z6574,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3656,(R (R (R Z7466 u40 40) u80 80) u104 104),(R u65 Z221 65)⟩,⟨(R u93 Z1088 93),Z4814,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u45 Z1879 45),Z5633,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u113 Z2719 113),Z6776,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z375 u40 40),Z3878,(R Z7667 u88 88),(R Z375 u40 40)⟩,⟨Z1323,Z4977,Z1323,Z1323⟩,⟨Z2185,Z6078,Z2185,Z2185⟩,⟨(R (R Z2865 u40 40) u64 64),(R Z6975 u88 88),(R (R Z2865 u40 40) u64 64),(R (R Z2865 u40 40) u64 64)⟩⟩,⟨⟨(R u107 Z557 107),(R (R Z4154 u14 14) u78 78),(R (R Z7805 u40 40) u104 104),(R u107 Z557 107)⟩,⟨(R u96 (R u84 Z1450 84) 96),(R (R Z5129 u14 14) u78 78),(R u96 (R u84 Z1450 84) 96),(R u96 (R u84 Z1450 84) 96)⟩,⟨(R u109 Z2320 109),(R Z6334 u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7141,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3501,(R (R Z7354 u40 40) u104 104),(R u1 Z91 1)⟩,⟨(R Z906 u20 20),Z4660,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1754,Z5438,Z1754,Z1754⟩,⟨(R u113 Z2550 113),(R (R Z6612 u40 40) u104 104),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z277,Z3733,Z7520,Z277⟩,⟨(R Z1143 u88 88),Z4859,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1968,(R Z5763 u103 103),Z1968,Z1968⟩,⟨Z2763,(R (R (R Z6821 u40 40) u88 88) u104 104),Z2763,Z2763⟩⟩,⟨⟨(R u65 Z446 65),Z3994,(R (R Z7706 u40 40) u104 104),(R u65 Z446 65)⟩,⟨Z1348,Z5027,Z1348,Z1348⟩,⟨(R u107 Z2232 107),Z6130,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u113 Z2927 113),(R (R Z7014 u40 40) u104 104),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z578,(R (R Z4184 u14 14) u78 78),Z7821,Z578⟩,⟨(R u93 Z1488 93),(R (R Z5163 u14 14) u78 78),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2357 109),Z6388,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3208,Z7167,Z3208,Z3208⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3333,(R Z7227 u88 88),(R u1 Z11 1)⟩,⟨Z611,Z4342,Z611,Z611⟩,⟨(R u93 Z1533 93),Z5226,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R (R Z2459 u40 40) u64 64),(R Z6477 u88 88),(R (R Z2459 u40 40) u64 64),(R (R Z2459 u40 40) u64 64)⟩⟩,⟨⟨Z154,Z3564,(R (R Z7424 u80 80) u88 88),Z154⟩,⟨(R u84 Z971 84),(R (R Z4756 u14 14) u78 78),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1822,Z5525,Z1822,Z1822⟩,⟨(R u113 Z2602 113),Z6694,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z318,Z3799,Z7599,Z318⟩,⟨(R Z1195 u88 88),(R (R Z4909 u14 14) u78 78),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u109 (R u107 Z2110 107) 109),Z5990,(R u109 (R u107 Z2110 107) 109),(R u109 (R u107 Z2110 107) 109)⟩,⟨Z2786,(R (R Z6860 u40 40) u104 104),Z2786,Z2786⟩⟩,⟨⟨Z509,(R Z4090 u103 103),(R (R Z7741 u40 40) u104 104),Z509⟩,⟨Z1384,(R (R Z5088 u14 14) u78 78),Z1384,Z1384⟩,⟨(R u60 Z2262 60),Z6218,(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨(R Z2993 u124 124),(R Z7075 u80 80),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3385,(R (R Z7269 u40 40) u104 104),(R u65 Z32 65)⟩,⟨Z748,Z4422,Z748,Z748⟩,⟨(R u96 Z1645 96),Z5254,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u49 Z2505 49),Z6546,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z180,Z3633,(R Z7447 u80 80),Z180⟩,⟨(R (R u84 Z1037 84) u88 88),Z4780,(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨Z1858,Z5577,Z1858,Z1858⟩,⟨(R u84 Z2661 84),Z6758,(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨(R Z352 u103 103),Z3854,(R Z7639 u88 88),(R Z352 u103 103)⟩,⟨(R u29 Z1255 29),Z4935,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2165,(R Z6042 u80 80),Z2165,Z2165⟩,⟨(R Z2836 u103 103),(R (R Z6934 u80 80) u88 88),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u107 Z542 107),(R (R Z4136 u14 14) u78 78),(R (R Z7774 u40 40) u104 104),(R u107 Z542 107)⟩,⟨Z1412,(R (R Z5110 u14 14) u78 78),Z1412,Z1412⟩,⟨(R u45 Z2302 45),(R (R Z6302 u80 80) u88 88),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u60 Z3062 60),(R Z7116 u88 88),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3467,(R Z7305 u80 80),(R u65 Z64 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4556,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1723,Z5308,Z1723,Z1723⟩,⟨Z2522,Z6590,Z2522,Z2522⟩⟩,⟨⟨(R u65 Z233 65),Z3675,(R (R Z7473 u64 64) u80 80),(R u65 Z233 65)⟩,⟨Z1102,Z4819,Z1102,Z1102⟩,⟨(R Z1920 u103 103),(R Z5664 u103 103),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2734,(R (R (R Z6785 u40 40) u80 80) u104 104),Z2734,Z2734⟩⟩,⟨⟨Z380,Z3883,(R Z7675 u88 88),Z380⟩,⟨Z1329,Z4986,Z1329,Z1329⟩,⟨(R u107 Z2217 107),Z6088,(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨Z2871,(R (R Z6984 u40 40) u104 104),Z2871,Z2871⟩⟩,⟨⟨Z566,(R (R (R Z4160 u14 14) u78 78) u103 103),(R (R Z7809 u40 40) u104 104),Z566⟩,⟨(R u29 Z1468 29),(R (R Z5134 u14 14) u78 78),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2324 109),Z6350,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R (R Z3181 u61 61) u64 64),(R (R Z7147 u40 40) u104 104),(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3527,(R (R Z7372 u40 40) u104 104),(R u1 Z101 1)⟩,⟨(R u84 Z922 84),Z4716,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1760,(R Z5446 u103 103),Z1760,Z1760⟩,⟨(R u113 Z2554 113),(R (R Z6620 u40 40) u104 104),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z289,Z3758,(R (R Z7540 u40 40) u104 104),Z289⟩,⟨(R Z1147 u88 88),(R Z4868 u103 103),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R Z1972 u104 104),Z5772,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2770,(R (R Z6831 u40 40) u104 104),Z2770,Z2770⟩⟩,⟨⟨Z459,Z4004,(R (R Z7710 u40 40) u104 104),Z459⟩,⟨Z1354,Z5037,Z1354,Z1354⟩,⟨(R u107 Z2236 107),Z6142,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u113 Z2939 113),Z7019,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z582,Z4206,Z7828,Z582⟩,⟨(R u93 Z1492 93),(R (R (R Z5170 u14 14) u78 78) u103 103),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2363 109),(R Z6398 u64 64),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z7173 u80 80),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3339,(R (R Z7240 u40 40) u104 104),(R u65 Z20 65)⟩,⟨(R Z616 u80 80),Z4362,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u29 Z1565 29),Z5233,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2473,Z6494,Z2473,Z2473⟩⟩,⟨⟨(R Z164 u20 20),Z3575,(R (R Z7430 u80 80) u88 88),(R Z164 u20 20)⟩,⟨Z988,(R (R Z4761 u14 14) u78 78),Z988,Z988⟩,⟨Z1832,Z5546,Z1832,Z1832⟩,⟨(R u113 Z2612 113),Z6713,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z328,Z3811,(R (R Z7608 u40 40) u104 104),Z328⟩,⟨(R Z1199 u88 88),(R (R Z4914 u14 14) u78 78),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u109 (R u107 Z2122 107) 109),(R (R Z6000 u40 40) u104 104),(R u109 (R u107 Z2122 107) 109),(R u109 (R u107 Z2122 107) 109)⟩,⟨(R u63 Z2796 63),Z6865,(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨Z513,Z4108,(R (R Z7745 u40 40) u104 104),Z513⟩,⟨Z1394,(R (R Z5093 u14 14) u78 78),Z1394,Z1394⟩,⟨(R u107 Z2273 107),(R Z6234 u80 80),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R Z2998 u124 124),Z7084,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3413,Z7275,(R u1 Z37 1)⟩,⟨(R Z771 u80 80),Z4444,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u96 (R (R Z1656 u80 80) u88 88) 96),(R Z5277 u103 103),(R u96 (R (R Z1656 u80 80) u88 88) 96),(R u96 (R (R Z1656 u80 80) u88 88) 96)⟩,⟨(R u113 Z2509 113),Z6558,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u84 Z184 84),Z3642,(R Z7454 u80 80),(R u84 Z184 84)⟩,⟨(R (R u84 Z1041 84) u88 88),Z4801,(R (R u84 Z1041 84) u88 88),(R (R u84 Z1041 84) u88 88)⟩,⟨(R Z1865 u104 104),Z5615,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u84 Z2673 84),(R Z6764 u80 80),(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨Z356,Z3861,(R (R (R Z7652 u40 40) u88 88) u104 104),Z356⟩,⟨(R u93 Z1292 93),Z4964,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2176,(R Z6054 u88 88),Z2176,Z2176⟩,⟨Z2840,(R Z6941 u80 80),Z2840,Z2840⟩⟩,⟨⟨Z546,(R (R Z4140 u14 14) u78 78),(R (R Z7797 u40 40) u104 104),Z546⟩,⟨(R u60 Z1423 60),(R (R Z5117 u14 14) u78 78),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R (R u45 Z2312 45) u61 61),(R Z6312 u80 80),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨(R u60 Z3072 60),Z7121,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3488,(R (R Z7324 u40 40) u104 104),(R u65 Z68 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4589 u103 103),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1735,Z5422,Z1735,Z1735⟩,⟨(R u49 Z2526 49),(R Z6597 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z259,Z3684,(R (R Z7485 u64 64) u80 80),Z259⟩,⟨Z1114,Z4826,Z1114,Z1114⟩,⟨(R Z1946 u40 40),(R Z5672 u103 103),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨Z2747,(R Z6790 u80 80),Z2747,Z2747⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),Z3974,(R Z7683 u88 88),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨Z1335,Z4997,Z1335,Z1335⟩,⟨(R u107 Z2221 107),(R Z6098 u64 64),(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨(R (R Z2889 u88 88) u104 104),Z6998,(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨Z570,(R (R Z4170 u14 14) u78 78),(R (R Z7813 u40 40) u104 104),Z570⟩,⟨(R u29 Z1473 29),(R (R Z5150 u14 14) u78 78),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2329,Z6366,Z2329,Z2329⟩,⟨Z3196,Z7152,Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3536,(R (R Z7399 u80 80) u88 88),(R u65 Z115 65)⟩,⟨Z934,Z4737,Z934,Z934⟩,⟨Z1765,(R Z5473 u103 103),Z1765,Z1765⟩,⟨(R u113 Z2558 113),(R (R (R Z6628 u40 40) u64 64) u104 104),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z296,Z3762,(R (R Z7544 u40 40) u104 104),Z296⟩,⟨Z1155,(R Z4876 u103 103),Z1155,Z1155⟩,⟨(R Z1976 u104 104),(R Z5821 u103 103),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2774,(R (R Z6840 u40 40) u104 104),Z2774,Z2774⟩⟩,⟨⟨Z483,(R (R Z4050 u14 14) u78 78),Z7716,Z483⟩,⟨Z1358,Z5052,Z1358,Z1358⟩,⟨(R u107 Z2240 107),Z6162,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u60 Z2958 60),Z7028,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z587,Z4240,Z7838,Z587⟩,⟨(R u93 Z1496 93),(R (R Z5183 u14 14) u78 78),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u63 (R u45 Z2385 45) 63),Z6414,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨(R u96 Z3305 96),Z7185,(R u96 Z3305 96),(R u96 Z3305 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3353,Z7246,(R u65 Z24 65)⟩,⟨(R u45 (R u29 Z638 29) 45),Z4375,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u63 (R u29 Z1569 29) 63),Z5240,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R (R Z2485 u80 80) u104 104),Z6522,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩⟩,⟨⟨Z172,Z3586,(R Z7437 u80 80),Z172⟩,⟨(R u84 Z1023 84),Z4769,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R Z1839 u40 40),Z5552,(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R u113 Z2616 113),(R (R Z6740 u40 40) u104 104),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z334,Z3820,Z7628,Z334⟩,⟨Z1211,Z4923,Z1211,Z1211⟩,⟨Z2151,Z6018,Z2151,Z2151⟩,⟨(R u63 Z2804 63),(R Z6882 u64 64),(R u63 Z2804 63),(R u63 Z2804 63)⟩⟩,⟨⟨Z524,(R (R Z4123 u14 14) u78 78),Z7749,Z524⟩,⟨Z1401,(R (R Z5098 u14 14) u78 78),Z1401,Z1401⟩,⟨Z2281,Z6254,Z2281,Z2281⟩,⟨(R u63 (R u60 Z3006 60) 63),Z7100,(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3427,Z7288,(R u1 Z41 1)⟩,⟨Z776,Z4464,Z776,Z776⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5285 u103 103),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2513 113),(R Z6566 u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z189,Z3649,(R (R (R Z7462 u40 40) u80 80) u104 104),Z189⟩,⟨(R u93 Z1076 93),Z4808,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1869 u104 104),Z5623,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R Z2705 u61 61),Z6770,(R Z2705 u61 61),(R Z2705 u61 61)⟩⟩,⟨⟨Z364,Z3874,(R (R (R Z7663 u40 40) u88 88) u104 104),Z364⟩,⟨Z1307,(R Z4971 u103 103),Z1307,Z1307⟩,⟨Z2181,Z6066,Z2181,Z2181⟩,⟨Z2853,(R (R Z6951 u40 40) u104 104),Z2853,Z2853⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4150 u14 14) u78 78),(R (R Z7801 u40 40) u104 104),(R u107 Z551 107)⟩,⟨(R u84 Z1441 84),(R (R Z5122 u14 14) u78 78),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u109 Z2316 109),(R (R (R Z6320 u40 40) u80 80) u104 104),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R (R u60 Z3077 60) u64 64),Z7126,(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩⟩,⟨⟨⟨Z87,Z3495,(R Z7336 u88 88),Z87⟩,⟨Z900,(R Z4634 u103 103),Z900,Z900⟩,⟨Z1750,Z5429,Z1750,Z1750⟩,⟨(R u49 Z2530 49),(R (R Z6604 u40 40) u104 104),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z270,Z3704,(R Z7509 u88 88),Z270⟩,⟨Z1121,Z4836,Z1121,Z1121⟩,⟨Z1956,(R Z5683 u103 103),Z1956,Z1956⟩,⟨Z2752,Z6809,Z2752,Z2752⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z3980 u14 14) u78 78),(R (R Z7689 u40 40) u104 104),(R u1 Z408 1)⟩,⟨Z1343,Z5016,Z1343,Z1343⟩,⟨(R u107 Z2225 107),Z6114,(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨Z2893,(R (R Z7010 u40 40) u104 104),Z2893,Z2893⟩⟩,⟨⟨Z574,(R (R Z4175 u14 14) u78 78),(R (R (R Z7817 u40 40) u64 64) u104 104),Z574⟩,⟨(R u93 Z1484 93),(R (R (R Z5157 u14 14) u78 78) u103 103),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2334 45),Z6378,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3202,Z7158,Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3543,(R (R Z7410 u64 64) u80 80),(R u65 Z125 65)⟩,⟨(R Z957 u20 20),(R Z4743 u103 103),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R Z1791 u43 43),(R Z5486 u103 103),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u49 Z2578 49),(R Z6650 u64 64),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z300,Z3767,(R Z7567 u88 88),Z300⟩,⟨Z1169,Z4887,Z1169,Z1169⟩,⟨(R Z1999 u40 40),Z5954,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨Z2778,(R (R Z6848 u40 40) u104 104),Z2778,Z2778⟩⟩,⟨⟨Z495,Z4056,Z7724,Z495⟩,⟨Z1368,(R (R Z5061 u14 14) u78 78),Z1368,Z1368⟩,⟨(R u60 Z2254 60),Z6182,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨Z2965,(R Z7056 u88 88),Z2965,Z2965⟩⟩,⟨⟨Z594,Z4319,(R Z7850 u64 64),Z594⟩,⟨Z1500,Z5213,Z1500,Z1500⟩,⟨(R u63 (R u45 Z2398 45) 63),Z6434,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3317,(R Z7195 u80 80),Z3317,Z3317⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3325,Z7212,(R u1 Z6 1)⟩,⟨Z605,Z4332,Z605,Z605⟩,⟨(R u96 (R u93 Z1528 93) 96),Z5222,(R u96 (R u93 Z1528 93) 96),(R u96 (R u93 Z1528 93) 96)⟩,⟨Z2448,(R (R (R Z6462 u40 40) u88 88) u104 104),Z2448,Z2448⟩⟩,⟨⟨(R u65 Z130 65),Z3550,(R Z7419 u80 80),(R u65 Z130 65)⟩,⟨(R u84 Z967 84),(R (R Z4753 u14 14) u78 78),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1818,Z5522,Z1818,Z1818⟩,⟨(R u49 Z2589 49),Z6680,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z310,Z3794,Z7585,Z310⟩,⟨Z1186,(R (R Z4906 u14 14) u78 78),Z1186,Z1186⟩,⟨Z2083,Z5974,Z2083,Z2083⟩,⟨Z2783,(R (R Z6857 u40 40) u104 104),Z2783,Z2783⟩⟩,⟨⟨(R Z506 u78 78),Z4074,Z7734,(R Z506 u78 78)⟩,⟨Z1380,(R (R Z5068 u14 14) u78 78),Z1380,Z1380⟩,⟨(R u60 Z2259 60),(R (R Z6202 u40 40) u104 104),(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨Z2990,(R Z7072 u80 80),Z2990,Z2990⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3373,(R (R Z7266 u40 40) u104 104),(R u65 Z29 65)⟩,⟨Z729,Z4406,Z729,Z729⟩,⟨(R u93 Z1591 93),(R Z5250 u103 103),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2494 49),(R (R Z6538 u40 40) u104 104),(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R u84 Z177 84),Z3613,(R Z7444 u80 80),(R u84 Z177 84)⟩,⟨(R u84 Z1031 84),(R Z4776 u103 103),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1852,(R Z5562 u103 103),Z1852,Z1852⟩,⟨(R u60 Z2645 60),Z6753,(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨(R Z349 u103 103),Z3828,(R Z7636 u88 88),(R Z349 u103 103)⟩,⟨(R (R Z1226 u20 20) u32 32),(R Z4929 u103 103),(R (R Z1226 u20 20) u32 32),(R (R Z1226 u20 20) u32 32)⟩,⟨Z2160,Z6034,Z2160,Z2160⟩,⟨Z2820,Z6899,Z2820,Z2820⟩⟩,⟨⟨(R Z538 u43 43),(R (R Z4133 u14 14) u78 78),(R (R Z7771 u40 40) u104 104),(R Z538 u43 43)⟩,⟨Z1409,(R (R Z5106 u14 14) u78 78),Z1409,Z1409⟩,⟨(R u45 Z2298 45),Z6282,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u60 Z3056 60),(R (R (R Z7110 u40 40) u88 88) u104 104),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩⟩,⟨⟨⟨Z61,Z3463,(R Z7300 u80 80),Z61⟩,⟨(R (R Z798 u14 14) u32 32),Z4498,(R (R Z798 u14 14) u32 32),(R (R Z798 u14 14) u32 32)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5296,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2518 113),Z6578,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3671,(R (R (R (R Z7467 u40 40) u64 64) u80 80) u104 104),(R u65 Z226 65)⟩,⟨Z1091,Z4816,Z1091,Z1091⟩,⟨(R u109 Z1905 109),Z5636,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2720 113),(R Z6782 u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z377 u40 40),Z3880,(R Z7668 u88 88),(R Z377 u40 40)⟩,⟨Z1325,Z4982,Z1325,Z1325⟩,⟨Z2186,Z6082,Z2186,Z2186⟩,⟨(R (R Z2866 u40 40) u64 64),(R Z6976 u88 88),(R (R Z2866 u40 40) u64 64),(R (R Z2866 u40 40) u64 64)⟩⟩,⟨⟨(R u107 Z558 107),(R (R Z4155 u14 14) u78 78),(R (R Z7806 u40 40) u104 104),(R u107 Z558 107)⟩,⟨(R u96 Z1451 96),(R (R (R Z5130 u14 14) u78 78) u103 103),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u109 Z2321 109),(R Z6340 u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3158,Z7142,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3503,(R (R Z7362 u40 40) u104 104),(R u1 Z92 1)⟩,⟨(R Z907 u20 20),Z4666,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1755,Z5439,Z1755,Z1755⟩,⟨(R u113 Z2551 113),(R (R Z6614 u40 40) u104 104),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z283,Z3735,(R (R Z7523 u40 40) u104 104),Z283⟩,⟨(R Z1144 u88 88),(R Z4860 u103 103),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1969,(R Z5764 u103 103),Z1969,Z1969⟩,⟨Z2764,(R Z6822 u88 88),Z2764,Z2764⟩⟩,⟨⟨(R u65 Z447 65),Z3996,(R (R Z7707 u40 40) u104 104),(R u65 Z447 65)⟩,⟨Z1349,(R Z5029 u103 103),Z1349,Z1349⟩,⟨(R u107 Z2233 107),Z6134,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u113 Z2928 113),(R (R (R Z7015 u40 40) u64 64) u104 104),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z579,Z4194,(R Z7822 u64 64),Z579⟩,⟨(R u93 Z1489 93),(R (R (R Z5165 u14 14) u78 78) u103 103),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2358 109),Z6390,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3209,Z7168,Z3209,Z3209⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3334,(R (R (R Z7230 u40 40) u88 88) u104 104),(R u1 Z12 1)⟩,⟨(R Z612 u80 80),Z4350,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1535 93),(R Z5227 u103 103),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R (R Z2460 u40 40) u64 64),(R Z6480 u88 88),(R (R Z2460 u40 40) u64 64),(R (R Z2460 u40 40) u64 64)⟩⟩,⟨⟨Z159,Z3566,(R (R (R (R Z7426 u40 40) u80 80) u88 88) u104 104),Z159⟩,⟨(R u84 Z972 84),(R (R Z4758 u14 14) u78 78),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1826,Z5527,Z1826,Z1826⟩,⟨(R u113 Z2603 113),(R Z6698 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z320,Z3800,(R (R Z7605 u40 40) u104 104),Z320⟩,⟨(R Z1196 u88 88),(R (R Z4911 u14 14) u78 78),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u109 Z2115 109),Z5992,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2787,(R (R Z6861 u40 40) u104 104),Z2787,Z2787⟩⟩,⟨⟨(R Z510 u78 78),(R Z4092 u103 103),(R (R Z7742 u40 40) u104 104),(R Z510 u78 78)⟩,⟨Z1385,(R (R Z5089 u14 14) u78 78),Z1385,Z1385⟩,⟨(R u107 Z2269 107),Z6224,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R Z2994 u124 124),(R Z7077 u80 80),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3395,(R (R Z7270 u40 40) u104 104),(R u65 Z34 65)⟩,⟨Z750,Z4436,Z750,Z750⟩,⟨(R u96 (R (R Z1653 u80 80) u88 88) 96),Z5268,(R u96 (R (R Z1653 u80 80) u88 88) 96),(R u96 (R (R Z1653 u80 80) u88 88) 96)⟩,⟨(R u113 Z2506 113),Z6548,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u84 Z181 84),Z3635,(R Z7450 u80 80),(R u84 Z181 84)⟩,⟨(R (R u84 Z1038 84) u88 88),Z4782,(R (R u84 Z1038 84) u88 88),(R (R u84 Z1038 84) u88 88)⟩,⟨Z1859,Z5593,Z1859,Z1859⟩,⟨(R u84 Z2664 84),Z6760,(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨Z353,Z3858,(R Z7640 u88 88),Z353⟩,⟨(R u93 Z1281 93),Z4953,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2166,Z6046,Z2166,Z2166⟩,⟨(R (R Z2837 u103 103) u127 127),(R Z6935 u80 80),(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨Z543,(R (R Z4137 u14 14) u78 78),(R (R (R Z7775 u40 40) u64 64) u104 104),Z543⟩,⟨Z1413,(R (R Z5111 u14 14) u78 78),Z1413,Z1413⟩,⟨(R u45 Z2303 45),(R (R Z6304 u80 80) u88 88),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u60 Z3066 60),(R (R Z7117 u64 64) u88 88),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3469,(R (R Z7312 u40 40) u104 104),(R u65 Z65 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4558 u103 103),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1727,Z5418,Z1727,Z1727⟩,⟨(R u49 Z2523 49),Z6592,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3677,(R Z7475 u80 80),(R u65 Z239 65)⟩,⟨Z1107,Z4821,Z1107,Z1107⟩,⟨Z1924,Z5667,Z1924,Z1924⟩,⟨Z2737,(R Z6786 u80 80),Z2737,Z2737⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z3884,(R Z7676 u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1330,Z4993,Z1330,Z1330⟩,⟨(R u107 Z2218 107),Z6090,(R u107 Z2218 107),(R u107 Z2218 107)⟩,⟨Z2877,Z6985,Z2877,Z2877⟩⟩,⟨⟨Z567,(R (R Z4162 u14 14) u78 78),(R (R Z7810 u40 40) u104 104),Z567⟩,⟨(R u29 Z1469 29),(R (R Z5136 u14 14) u78 78),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2325 109),(R Z6356 u88 88),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R (R Z3182 u61 61) u64 64),(R (R Z7148 u40 40) u104 104),(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3528,(R (R Z7373 u40 40) u104 104),(R u1 Z102 1)⟩,⟨(R u84 Z923 84),(R (R Z4733 u14 14) u78 78),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1761,Z5449,Z1761,Z1761⟩,⟨(R u113 Z2555 113),(R (R Z6622 u40 40) u104 104),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z292,Z3759,(R (R Z7541 u40 40) u104 104),Z292⟩,⟨Z1148,Z4871,Z1148,Z1148⟩,⟨(R Z1973 u104 104),(R Z5792 u103 103),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2771,Z6832,Z2771,Z2771⟩⟩,⟨⟨Z469,(R Z4020 u103 103),(R (R (R Z7711 u40 40) u64 64) u104 104),Z469⟩,⟨Z1355,Z5038,Z1355,Z1355⟩,⟨(R u107 Z2237 107),Z6154,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2946,Z7020,Z2946,Z2946⟩⟩,⟨⟨Z583,Z4208,(R Z7829 u64 64),Z583⟩,⟨(R u93 Z1493 93),(R (R Z5173 u14 14) u78 78),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R Z2381 u78 78),(R Z6400 u64 64),(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z7176 u88 88),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3341,Z7241,(R u65 Z21 65)⟩,⟨(R Z617 u80 80),Z4364,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u63 (R u29 Z1566 29) 63),Z5235,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R Z2482 u104 104),Z6498,(R Z2482 u104 104),(R Z2482 u104 104)⟩⟩,⟨⟨(R Z165 u20 20),Z3578,(R (R Z7431 u80 80) u88 88),(R Z165 u20 20)⟩,⟨(R u84 Z1017 84),(R (R Z4763 u14 14) u78 78),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1833,Z5547,Z1833,Z1833⟩,⟨(R u113 Z2613 113),(R (R Z6723 u40 40) u104 104),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z329,Z3813,(R (R Z7609 u40 40) u104 104),Z329⟩,⟨Z1200,(R (R Z4916 u14 14) u78 78),Z1200,Z1200⟩,⟨(R u109 Z2128 109),Z6002,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2797,Z6875,Z2797,Z2797⟩⟩,⟨⟨Z515,Z4114,(R (R Z7746 u40 40) u104 104),Z515⟩,⟨Z1395,(R (R (R Z5094 u14 14) u78 78) u103 103),Z1395,Z1395⟩,⟨(R u107 Z2275 107),Z6238,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z2999,(R (R Z7087 u40 40) u104 104),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3417,Z7280,(R u1 Z38 1)⟩,⟨(R Z772 u80 80),Z4450,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u96 (R (R Z1657 u80 80) u88 88) 96),Z5280,(R u96 (R (R Z1657 u80 80) u88 88) 96),(R u96 (R (R Z1657 u80 80) u88 88) 96)⟩,⟨(R u113 Z2510 113),Z6560,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z185,Z3644,(R Z7455 u80 80),Z185⟩,⟨Z1042,Z4804,Z1042,Z1042⟩,⟨(R Z1866 u104 104),(R Z5617 u103 103),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R Z2675 u124 124),Z6765,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z358,Z3866,(R (R (R Z7660 u40 40) u88 88) u104 104),Z358⟩,⟨(R u93 Z1293 93),Z4967,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2177,(R Z6056 u88 88),Z2177,Z2177⟩,⟨Z2841,(R Z6943 u80 80),Z2841,Z2841⟩⟩,⟨⟨(R u107 Z547 107),(R (R Z4142 u14 14) u78 78),(R (R Z7798 u40 40) u104 104),(R u107 Z547 107)⟩,⟨(R u60 Z1429 60),(R (R Z5118 u14 14) u78 78),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u109 Z2313 109),(R Z6314 u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R (R u60 Z3073 60) u64 64),Z7122,(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3489,Z7328,(R u65 Z69 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4592 u103 103),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1736,(R Z5423 u103 103),Z1736,Z1736⟩,⟨(R u49 Z2527 49),(R Z6598 u64 64),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z263,Z3686,(R (R Z7487 u64 64) u80 80),Z263⟩,⟨Z1117,(R Z4830 u103 103),Z1117,Z1117⟩,⟨(R Z1947 u40 40),Z5675,(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨Z2748,(R (R Z6792 u64 64) u80 80),Z2748,Z2748⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),Z3976,(R (R Z7684 u64 64) u88 88),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨Z1336,Z5000,Z1336,Z1336⟩,⟨(R u107 Z2222 107),Z6102,(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨(R (R Z2890 u88 88) u104 104),(R Z7000 u64 64),(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨Z571,(R (R Z4171 u14 14) u78 78),(R (R (R Z7814 u40 40) u64 64) u104 104),Z571⟩,⟨(R u29 Z1475 29),(R (R Z5152 u14 14) u78 78),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2330 45),Z6368,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3197,Z7154,Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3538,(R (R (R Z7403 u40 40) u80 80) u104 104),(R u65 Z116 65)⟩,⟨Z936,Z4738,Z936,Z936⟩,⟨(R Z1787 u43 43),Z5476,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2575,Z6630,Z2575,Z2575⟩⟩,⟨⟨(R Z297 u78 78),Z3763,(R (R (R Z7545 u40 40) u64 64) u104 104),(R Z297 u78 78)⟩,⟨Z1158,(R Z4878 u103 103),Z1158,Z1158⟩,⟨Z1993,(R Z5833 u103 103),Z1993,Z1993⟩,⟨Z2775,Z6841,Z2775,Z2775⟩⟩,⟨⟨(R Z484 u14 14),(R (R Z4051 u14 14) u78 78),Z7719,(R Z484 u14 14)⟩,⟨Z1359,(R (R Z5058 u14 14) u78 78),Z1359,Z1359⟩,⟨(R u107 Z2241 107),Z6170,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u60 Z2959 60),(R Z7035 u64 64),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z588,Z4246,Z7840,Z588⟩,⟨(R u93 Z1497 93),(R (R Z5185 u14 14) u78 78),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2386 45),(R (R Z6418 u40 40) u104 104),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R u96 Z3306 96),(R (R Z7190 u80 80) u88 88),(R u96 Z3306 96),(R u96 Z3306 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3355,(R (R Z7249 u40 40) u104 104),(R u65 Z25 65)⟩,⟨(R u109 (R u93 Z660 93) 109),Z4382,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u96 (R u93 Z1580 93) 96),Z5242,(R u96 (R u93 Z1580 93) 96),(R u96 (R u93 Z1580 93) 96)⟩,⟨(R (R Z2486 u80 80) u104 104),Z6525,(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩⟩,⟨⟨(R u84 Z173 84),Z3589,(R Z7438 u80 80),(R u84 Z173 84)⟩,⟨(R u84 Z1024 84),Z4770,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R Z1840 u40 40),Z5554,(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨(R u113 Z2617 113),Z6743,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z340,Z3823,Z7630,Z340⟩,⟨Z1217,Z4924,Z1217,Z1217⟩,⟨Z2152,Z6022,Z2152,Z2152⟩,⟨(R u63 Z2805 63),Z6890,(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨Z529,(R (R Z4124 u14 14) u78 78),Z7750,Z529⟩,⟨Z1404,(R (R Z5100 u14 14) u78 78),Z1404,Z1404⟩,⟨Z2283,Z6258,Z2283,Z2283⟩,⟨(R u107 Z3045 107),Z7101,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3434,(R Z7291 u64 64),(R u1 Z42 1)⟩,⟨Z782,Z4476,Z782,Z782⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5287 u103 103),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2514 113),(R Z6568 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z194,Z3651,(R (R (R Z7463 u40 40) u80 80) u104 104),Z194⟩,⟨(R u93 Z1077 93),Z4809,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1870 u104 104),(R Z5625 u103 103),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u113 Z2708 113),(R (R Z6771 u40 40) u104 104),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z365,Z3875,(R (R (R Z7664 u40 40) u88 88) u104 104),Z365⟩,⟨Z1316,Z4972,Z1316,Z1316⟩,⟨Z2182,(R (R Z6070 u40 40) u104 104),Z2182,Z2182⟩,⟨(R (R Z2861 u40 40) u64 64),Z6956,(R (R Z2861 u40 40) u64 64),(R (R Z2861 u40 40) u64 64)⟩⟩,⟨⟨(R u107 Z554 107),(R (R Z4151 u14 14) u78 78),(R (R (R Z7802 u40 40) u64 64) u104 104),(R u107 Z554 107)⟩,⟨(R u96 (R u84 Z1444 84) 96),(R (R Z5123 u14 14) u78 78),(R u96 (R u84 Z1444 84) 96),(R u96 (R u84 Z1444 84) 96)⟩,⟨(R u109 Z2317 109),(R Z6322 u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R (R u60 Z3078 60) u64 64),(R (R Z7129 u40 40) u104 104),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩⟩,⟨⟨⟨Z88,Z3496,(R Z7339 u88 88),Z88⟩,⟨Z901,(R Z4636 u103 103),Z901,Z901⟩,⟨Z1751,Z5434,Z1751,Z1751⟩,⟨(R u49 Z2531 49),(R (R Z6606 u40 40) u104 104),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z272 u14 14),Z3708,(R (R Z7514 u40 40) u104 104),(R Z272 u14 14)⟩,⟨Z1131,(R Z4841 u103 103),Z1131,Z1131⟩,⟨Z1957,(R Z5685 u103 103),Z1957,Z1957⟩,⟨Z2754,(R (R Z6810 u40 40) u104 104),Z2754,Z2754⟩⟩,⟨⟨(R u65 Z434 65),Z3984,(R Z7696 u64 64),(R u65 Z434 65)⟩,⟨Z1344,Z5017,Z1344,Z1344⟩,⟨(R u107 Z2229 107),Z6118,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u49 Z2895 49),(R (R Z7011 u40 40) u104 104),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z575,(R (R Z4176 u14 14) u78 78),Z7818,Z575⟩,⟨(R u93 Z1485 93),(R (R Z5158 u14 14) u78 78),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2335 45),Z6382,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3205,Z7159,Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3545,(R (R Z7411 u80 80) u88 88),(R u65 Z126 65)⟩,⟨(R Z958 u20 20),Z4744,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u107 Z1799 107),Z5499,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R u49 Z2579 49),(R Z6652 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z302,Z3771,(R (R (R Z7570 u40 40) u88 88) u104 104),Z302⟩,⟨Z1170,Z4894,Z1170,Z1170⟩,⟨(R Z2000 u40 40),Z5958,(R Z2000 u40 40),(R Z2000 u40 40)⟩,⟨Z2779,Z6849,Z2779,Z2779⟩⟩,⟨⟨Z499,Z4062,Z7727,Z499⟩,⟨Z1369,(R (R Z5063 u14 14) u78 78),Z1369,Z1369⟩,⟨Z2255,(R Z6186 u88 88),Z2255,Z2255⟩,⟨Z2978,(R (R Z7060 u40 40) u104 104),Z2978,Z2978⟩⟩,⟨⟨Z595,Z4320,(R Z7851 u64 64),Z595⟩,⟨(R u29 Z1505 29),(R Z5214 u103 103),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6438,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3318,(R Z7199 u80 80),Z3318,Z3318⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40088 ok40088)
