import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s32460 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424597) (lf 57349) (lf 57349)) (node (lf 10551960982613777399830) (lf 8264898035527627112476) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 2056347) (lf 123158993305676) (lf 2056347) (lf 2056347)) (node (lf 7315726437) (lf 138005219033168) (lf 7315726437) (lf 7315726437))) (node (node (lf 1122313) (lf 13087408144) (lf 1122313) (lf 1122313)) (node (lf 7046766629) (lf 6715425577628246376478) (lf 7046766629) (lf 7046766629)) (node (lf 12027736550504384708614) (lf 1130538755796418572) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 130307900154029) (lf 90169349013516) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 17043571204107) (lf 864791194952532022) (lf 17043571204107) (lf 17043571204107)) (node (lf 1071952929991475342) (lf 11274977320) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 62128917192721) (lf 16845668388) (lf 62128917192721) (lf 62128917192721)) (node (lf 7986667575) (lf 127555697705016) (lf 7986667575) (lf 7986667575))) (node (node (lf 810733704834072708) (lf 92368640737296) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 34638441930791) (lf 112161863598126) (lf 34638441930791) (lf 34638441930791)) (node (lf 1728715) (lf 1107976778201088038) (lf 1728715) (lf 1728715)) (node (lf 3440925) (lf 9002983986652628320312) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1335435) (lf 3162467) (lf 1335435) (lf 1335435)) (node (lf 1351717) (lf 8855220867485170778140) (lf 1351717) (lf 1351717)) (node (lf 4362592311) (lf 747682759421771784) (lf 4362592311) (lf 4362592311)) (node (lf 15906676901) (lf 1130538761970434152) (lf 15906676901) (lf 15906676901))) (node (node (lf 1122437) (lf 819744752982736926) (lf 1122437) (lf 1122437)) (node (lf 128104447385737) (lf 105563719991326) (lf 128104447385737) (lf 128104447385737)) (node (lf 15637979273) (lf 1130522263255973902) (lf 15637979273) (lf 15637979273)) (node (lf 16175194343) (lf 9002839847275296391180) (lf 16175194343) (lf 16175194343))) (node (node (lf 10671480971) (lf 13691543628) (lf 10671480971) (lf 10671480971)) (node (lf 4362444817) (lf 810742496564248620) (lf 4362444817) (lf 4362444817)) (node (lf 102762089264516544363790356) (lf 15570526312) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 7852597305) (lf 16375513168) (lf 7852597305) (lf 7852597305))) (node (node (lf 14429708439) (lf 95667175669776) (lf 14429708439) (lf 14429708439)) (node (lf 135801968320663) (lf 7527136372163099492404) (lf 135801968320663) (lf 135801968320663)) (node (lf 123160135041180) (lf 1098979474550980664) (lf 123160135041180) (lf 123160135041180)) (node (lf 3309863) (lf 140753863868496) (lf 3309863) (lf 3309863)))) (node (node (node (lf 9463472261) (lf 3309935) (lf 9463472261) (lf 9463472261)) (node (lf 8412526037914533249156) (lf 8855355975473992138780) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1581121) (lf 1130534357481406472) (lf 1581121) (lf 1581121)) (node (lf 16577798375) (lf 6124994647185017716744) (lf 16577798375) (lf 16577798375))) (node (node (lf 42333143932939) (lf 963877533915988008) (lf 42333143932939) (lf 42333143932939)) (node (lf 3020251149) (lf 774711500521963560) (lf 3020251149) (lf 3020251149)) (node (lf 44535388921925) (lf 828747553519894548) (lf 44535388921925) (lf 44535388921925)) (node (lf 7584161873) (lf 135249863294996) (lf 7584161873) (lf 7584161873))) (node (node (lf 5435957261) (lf 16107462768) (lf 5435957261) (lf 5435957261)) (node (lf 16308936883) (lf 7896125292435443646508) (lf 16308936883) (lf 16308936883)) (node (lf 135804250415255) (lf 891802896575283236) (lf 135804250415255) (lf 135804250415255)) (node (lf 17248944320) (lf 135256305746036) (lf 17248944320) (lf 17248944320))) (node (node (lf 14564139145) (lf 8855301925681393827856) (lf 14564139145) (lf 14564139145)) (node (lf 3825639465) (lf 123157382692916) (lf 3825639465) (lf 3825639465)) (node (lf 1585320401457348696) (lf 1098986071620747332) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3424567))) (node (node (node (lf 2617368583) (lf 878288798419763216) (lf 2617368583) (lf 2617368583)) (node (lf 8486285992611741450374) (lf 8264898036627138740254) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1728707) (lf 882790748511567884) (lf 1728707) (lf 1728707)) (node (lf 16175145189) (lf 1153011673687425032) (lf 16175145189) (lf 16175145189))) (node (node (lf 95117487743109) (lf 819750800632234030) (lf 95117487743109) (lf 95117487743109)) (node (lf 8707709974640019669132) (lf 7084369471799921393704) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8707854107422429315212) (lf 1130494776001740822) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2007157) (lf 127554355527716) (lf 2007157) (lf 2007157))) (node (node (lf 7748434236364146507923) (lf 6641539514444890226704) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 103916265447589) (lf 8264952088618760306734) (lf 103916265447589) (lf 103916265447589)) (node (lf 1843417) (lf 882796796832153638) (lf 1843417) (lf 1843417)) (node (lf 3211529) (lf 9076897052742051069988) (lf 3211529) (lf 3211529))) (node (node (lf 33537050976269) (lf 6641539521041959993372) (lf 33537050976269) (lf 33537050976269)) (node (lf 417835) (lf 131953610063926) (lf 417835) (lf 417835)) (node (lf 1892581) (lf 1130537660177088582) (lf 1892581) (lf 1892581)) (lf 3293509)))) (node (node (node (node (lf 155659) (lf 3490135) (lf 155659) (lf 155659)) (node (lf 999886538786652302) (lf 6641602571436743295004) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 4362575917) (lf 15033172052) (lf 4362575917) (lf 4362575917)) (node (lf 7852630117) (lf 1130533263338471512) (lf 7852630117) (lf 7852630117))) (node (node (lf 1188972292462395396) (lf 774708756574732316) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 3825541129) (lf 7896017198347805163550) (lf 3825541129) (lf 3825541129)) (node (lf 15503909063) (lf 10403037198) (lf 15503909063) (lf 15503909063)) (node (lf 1080994218402152652) (lf 118756651761676) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 81604190059559036492267526) (lf 12215148598) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 4362461229) (lf 8855446054063609479208) (lf 4362461229) (lf 4362461229)) (node (lf 5839167571) (lf 16845832248) (lf 5839167571) (lf 5839167571)) (node (lf 135805928259766) (lf 135252279214136) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 47830836371463) (lf 7084324422609508073488) (lf 47830836371463) (lf 47830836371463)) (node (lf 30239992635415) (lf 8265105211006091182126) (lf 30239992635415) (lf 30239992635415)) (node (lf 1663131) (lf 1130511270958104632) (lf 1663131) (lf 1663131)) (node (lf 3408159) (lf 9076843020541638803512) (lf 3408159) (lf 3408159)))) (node (node (node (lf 7158066364012550996100) (lf 3228009) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 88255274414891845003001860) (lf 810733700471226396) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4228309023) (lf 882790748243132424) (lf 4228309023) (lf 4228309023)) (node (lf 1892455) (lf 1099009161364930670) (lf 1892455) (lf 1892455))) (node (node (lf 11342585993) (lf 918841536971112478) (lf 11342585993) (lf 11342585993)) (node (lf 1044936279962468488) (lf 963857187447930910) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 127556637982856) (lf 1130533258372415502) (lf 127556637982856) (lf 127556637982856)) (node (lf 16040911023) (lf 9002983962463372509196) (lf 16040911023) (lf 16040911023))) (node (node (lf 11745222791) (lf 123156241842260) (lf 11745222791) (lf 11745222791)) (node (lf 7583834153) (lf 98967589650476) (lf 7583834153) (lf 7583834153)) (node (lf 65426915254343) (lf 16846274670) (lf 65426915254343) (lf 65426915254343)) (node (lf 1693418338862694456) (lf 129756868477016) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 118208171532435) (lf 810727103401459728) (lf 118208171532435) (lf 118208171532435)) (node (lf 9076626847213796245654) (lf 8855301945472603127860) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6510338079) (lf 140754334187576) (lf 6510338079) (lf 6510338079)) (node (lf 3211569) (lf 9076897081329353392216) (lf 3211569) (lf 3211569)))) (node (node (node (lf 10000375941) (lf 3424633) (lf 10000375941) (lf 10000375941)) (node (lf 88858040197222780681601030) (lf 1080949679992766492) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 106115624304824) (lf 140747891343368) (lf 106115624304824) (lf 106115624304824)) (node (lf 16040911047) (lf 101164197019656) (lf 16040911047) (lf 16040911047))) (node (node (lf 24740957888517) (lf 878297596391964716) (lf 24740957888517) (lf 24740957888517)) (node (lf 7315234853) (lf 6715398561528040243240) (lf 7315234853) (lf 7315234853)) (node (lf 59928551661581) (lf 1130512368053829652) (lf 59928551661581) (lf 59928551661581)) (node (lf 141303419347177) (lf 134150485868566) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 79724123619464) (lf 6198808649475800924176) (lf 79724123619464) (lf 79724123619464)) (node (lf 1482805) (lf 1008900880974118956) (lf 1482805) (lf 1482805)) (node (lf 9076798002144061571222) (lf 1130531060825522212) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 141303352131776) (lf 7969741127546529169444) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 972878684649324680) (lf 8855355968876922372112) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 12416639157) (lf 7896071254737473241142) (lf 12416639157) (lf 12416639157)) (node (lf 141302345490649) (lf 140750642962500) (lf 141302345490649) (lf 141302345490649)) (lf 3391803))) (node (node (node (lf 4765048839) (lf 783715955024183312) (lf 4765048839) (lf 4765048839)) (node (lf 2751782949) (lf 6641602572536254922782) (lf 2751782949) (lf 2751782949)) (node (lf 11953940561512599404548) (lf 85221547048972) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7449976939) (lf 7969741112153366380552) (lf 7449976939) (lf 7449976939))) (node (node (lf 112711552868493) (lf 963877534318641198) (lf 112711552868493) (lf 112711552868493)) (node (lf 3154436111) (lf 100066832859176) (lf 3154436111) (lf 3154436111)) (node (lf 14966907023) (lf 891797948437413910) (lf 14966907023) (lf 14966907023)) (node (lf 134706416615604) (lf 17181212708) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 29139004465157) (lf 711647911599128592) (lf 29139004465157) (lf 29139004465157)) (node (lf 134702591025301) (lf 819750795330633774) (lf 134702591025301) (lf 134702591025301)) (node (lf 778267) (lf 91269867634726) (lf 778267) (lf 778267)) (node (lf 3195149) (lf 1153022670817132582) (lf 3195149) (lf 3195149))) (node (node (lf 85837127663780156267462668) (lf 711654508668895260) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1548459) (lf 112163071557696) (lf 1548459) (lf 1548459)) (node (lf 1876131) (lf 140754334302278) (lf 1876131) (lf 1876131)) (lf 3227975)))) (node (node (node (node (lf 1204357) (lf 3490139) (lf 1204357) (lf 1204357)) (node (lf 303139) (lf 774704903452196892) (lf 303139) (lf 303139)) (node (lf 4094009373) (lf 131956428636256) (lf 4094009373) (lf 4094009373)) (node (lf 7852564517) (lf 1108004265991782488) (lf 7852564517) (lf 7852564517))) (node (node (lf 92918464454791) (lf 89620667334684) (lf 92918464454791) (lf 92918464454791)) (node (lf 101716168335525) (lf 7084369466302363254814) (lf 101716168335525) (lf 101716168335525)) (node (lf 14564253893) (lf 828747553117241358) (lf 14564253893) (lf 14564253893)) (node (lf 1067481769849749676) (lf 17181016076) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 9731956875) (lf 1080969474624847936) (lf 9731956875) (lf 9731956875)) (node (lf 3154452497) (lf 7084333445201925619756) (lf 3154452497) (lf 3154452497)) (node (lf 48933972369477) (lf 13288128539) (lf 48933972369477) (lf 48933972369477)) (node (lf 1112522164304265398) (lf 135253084520516) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 10256777044239291965458) (lf 8855211853688846254096) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 93696104730989123407855638) (lf 131953073193006) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6510321741) (lf 138001057972280) (lf 6510321741) (lf 6510321741)) (node (lf 3178789) (lf 9002983994349209714758) (lf 3178789) (lf 3178789)))) (node (node (node (lf 2483101701) (lf 3178861) (lf 2483101701) (lf 2483101701)) (node (lf 125905692598437) (lf 7084369465202851627036) (lf 125905692598437) (lf 125905692598437)) (node (lf 516127) (lf 137997836746760) (lf 516127) (lf 516127)) (node (lf 7047274535) (lf 140753461534830) (lf 7047274535) (lf 7047274535))) (node (node (lf 2885787659) (lf 10603749406) (lf 2885787659) (lf 2885787659)) (node (lf 90068884478223274941366282) (lf 117658348077086) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1663051) (lf 1130537656418992142) (lf 1663051) (lf 1663051)) (node (lf 62129856946257) (lf 129751902421006) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 9346855575561) (lf 688195) (lf 9346855575561) (lf 9346855575561)) (node (lf 11216124825265393434640) (lf 7896026213243641315372) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 65426780905495) (lf 16846340214) (lf 65426780905495) (lf 65426780905495)) (node (lf 2056427) (lf 17181638744) (lf 2056427) (lf 2056427))) (node (node (lf 7896026205551422750854) (lf 7084369458605781860368) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 35737953558581) (lf 112162266251316) (lf 35737953558581) (lf 35737953558581)) (node (lf 15101321431) (lf 138001863278660) (lf 15101321431) (lf 15101321431)) (node (lf 3195187) (lf 9076897093423981297774) (lf 3195187) (lf 3195187)))) (node (node (node (lf 13221666949) (lf 3219847) (lf 13221666949) (lf 13221666949)) (node (lf 88859811120685952352403462) (lf 131951865233436) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 140750441906360) (lf 1130484879725854732) (lf 140750441906360) (lf 140750441906360)) (node (lf 15503777959) (lf 134149546344456) (lf 15503777959) (lf 15503777959))) (node (node (lf 81000834017446539126980612) (lf 864785697394393132) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 130303739125925) (lf 8855220874082240544808) (lf 130303739125925) (lf 130303739125925)) (node (lf 130306960629957) (lf 1130533258775068692) (lf 130306960629957) (lf 130306960629957)) (node (lf 140753663525096) (lf 9076545764274534137878) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 9731932296) (lf 7084252365015470014480) (lf 9731932296) (lf 9731932296)) (node (lf 64325255864357) (lf 8855401020266358947884) (lf 64325255864357) (lf 64325255864357)) (node (lf 1777753) (lf 1098968479434702884) (lf 1777753) (lf 1777753)) (node (lf 3219847) (lf 8560118002699601379364) (lf 3219847) (lf 3219847))) (node (node (lf 237595) (lf 9664364560) (lf 237595) (lf 237595)) (node (lf 106115288703145) (lf 112162400469046) (lf 106115288703145) (lf 106115288703145)) (node (lf 140752589668568) (lf 1130522267014070342) (lf 140752589668568) (lf 140752589668568)) (lf 3375425))) (node (node (node (lf 13355786375) (lf 918841536031588368) (lf 13355786375) (lf 13355786375)) (node (lf 3825541159) (lf 774706002963824670) (lf 3825541159) (lf 3825541159)) (node (lf 13758931077) (lf 1130531059214909452) (lf 13758931077) (lf 13758931077)) (node (lf 16040960235) (lf 8560117987306438590472) (lf 16040960235) (lf 16040960235))) (node (node (lf 112711552966797) (lf 11677491246) (lf 112711552966797) (lf 112711552966797)) (node (lf 96218744414351) (lf 8265006128515753967656) (lf 96218744414351) (lf 96218744414351)) (node (lf 122059348295822) (lf 1130522263792844822) (lf 122059348295822) (lf 122059348295822)) (node (lf 16443539636) (lf 129753513033766) (lf 16443539636) (lf 16443539636))) (node (node (lf 10182836931262867980292) (lf 6420223621556246741008) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 9002857885867424759956) (lf 7527136368864564609070) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1810643) (lf 1044926383417786406) (lf 1810643) (lf 1810643)) (node (lf 3293455) (lf 1153049059096592422) (lf 3293455) (lf 3293455))) (node (node (lf 990878240020267148) (lf 6346436651858344083484) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1564843) (lf 117660629778496) (lf 1564843) (lf 1564843)) (node (lf 1892515) (lf 138004279394384) (lf 1892515) (lf 1892515)) (lf 3293515)))) (node (node (node (node (lf 1204359) (lf 3440993) (lf 1204359) (lf 1204359)) (node (lf 1351843) (lf 6715398554930970476572) (lf 1351843) (lf 1351843)) (node (lf 12685058221) (lf 698140414741495816) (lf 12685058221) (lf 12685058221)) (node (lf 15638241477) (lf 1130533264412213352) (lf 15638241477) (lf 15638241477))) (node (node (lf 9731907717) (lf 13087506460) (lf 9731907717) (lf 9731907717)) (node (lf 128105521160359) (lf 8855256897381701435422) (lf 128105521160359) (lf 128105521160359)) (node (lf 14564253833) (lf 891797947900542990) (lf 14564253833) (lf 14564253833)) (node (lf 7449927727) (lf 828739302619283468) (lf 7449927727) (lf 7449927727))) (node (node (lf 96217938927759) (lf 13087801408) (lf 96217938927759) (lf 96217938927759)) (node (lf 7583686673) (lf 95669054717996) (lf 7583686673) (lf 7583686673)) (node (lf 64327403610133) (lf 2056272) (lf 64327403610133) (lf 64327403610133)) (node (lf 7986815065) (lf 134153707094086) (lf 7986815065) (lf 7986815065))) (node (node (lf 12282159251) (lf 7527055287578597376016) (lf 12282159251) (lf 12282159251)) (node (lf 105015777091751) (lf 7896026217641687826484) (lf 105015777091751) (lf 105015777091751)) (node (lf 6241755165) (lf 1130531062167699512) (lf 6241755165) (lf 6241755165)) (node (lf 3326245) (lf 1071986461069115472) (lf 3326245) (lf 3326245)))) (node (node (node (lf 4630618117) (lf 3342701) (lf 4630618117) (lf 4630618117)) (node (lf 125906229502117) (lf 864776895999770652) (lf 125906229502117) (lf 125906229502117)) (node (lf 12819292335) (lf 1130531058946473992) (lf 12819292335) (lf 12819292335)) (node (lf 7986798663) (lf 76974940848136) (lf 7986798663) (lf 7986798663))) (node (node (lf 13624270987) (lf 783718705078321192) (lf 13624270987) (lf 13624270987)) (node (lf 11745452171) (lf 6641602578033813061672) (lf 11745452171) (lf 11745452171)) (node (lf 15772262603) (lf 10403086356) (lf 15772262603) (lf 15772262603)) (node (lf 7584211025) (lf 17181032462) (lf 7584211025) (lf 7584211025))) (node (node (lf 44531361898505) (lf 14362001475) (lf 44531361898505) (lf 44531361898505)) (node (lf 3691421747) (lf 7896071249239915102252) (lf 3691421747) (lf 3691421747)) (node (lf 103367511432038389123694614) (lf 747687708499165220) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 210014103650366) (lf 134156257230956) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 14564139159) (lf 8855256889685120040976) (lf 14564139159) (lf 14564139159)) (node (lf 4362543159) (lf 12080283700) (lf 4362543159) (lf 4362543159)) (node (lf 14967038111) (lf 1062957274601717828) (lf 14967038111) (lf 14967038111)) (lf 3424565))) (node (node (node (lf 1543577607) (lf 3408255) (lf 1543577607) (lf 1543577607)) (node (lf 127005875364007) (lf 6715371534432717832222) (lf 127005875364007) (lf 127005875364007)) (node (lf 680003) (lf 747682759690207244) (lf 680003) (lf 680003)) (node (lf 13282160193960349040680) (lf 6789140484234552836104) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 112709673787531) (lf 1080958479508570156) (lf 112709673787531) (lf 112709673787531)) (node (lf 846771849111306380) (lf 810740297540993064) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1062970472097464516) (lf 1130538756333289492) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16577880275) (lf 9076897045045469675542) (lf 16577880275) (lf 16577880275))) (node (node (lf 10134659219) (lf 85771570872336) (lf 10134659219) (lf 10134659219)) (node (lf 93091568025198314593337364) (lf 131952938975276) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6510288981) (lf 140748495478820) (lf 6510288981) (lf 6510288981)) (node (lf 3449251) (lf 1153040262869221412) (lf 3449251) (lf 3449251))) (node (node (lf 1302683) (lf 131951059927056) (lf 1302683) (lf 1302683)) (node (lf 864792845495992488) (lf 8265105215404137693238) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 827427) (lf 1130533262130511942) (lf 827427) (lf 827427)) (lf 3547567))) (node (node (node (lf 11208417415) (lf 1080953530431176720) (lf 11208417415) (lf 11208417415)) (node (lf 57728185999399) (lf 7084333437505344225310) (lf 57728185999399) (lf 57728185999399)) (node (lf 1468229559387742274) (lf 1130534357749841932) (lf 1468229559387742274) (lf 1468229559387742274)) (node (lf 62129722466349) (lf 1153049057083326472) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 7527046286980976582794) (lf 963869287243235380) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 131403384938639) (lf 8855355982071061905448) (lf 131403384938639) (lf 131403384938639)) (node (lf 1071978770662473870) (lf 1130537656955863062) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 974903) (lf 17181229094) (lf 974903) (lf 974903))) (node (node (lf 10537312389) (lf 7527028265980833103888) (lf 10537312389) (lf 10537312389)) (node (lf 1499191) (lf 8855301942174068244526) (lf 1499191) (lf 1499191)) (node (lf 1827027) (lf 1071947981182058534) (lf 1827027) (lf 1827027)) (node (lf 3211543) (lf 1062950674377605176) (lf 3211543) (lf 3211543))) (node (node (lf 34636696838159) (lf 7084306414808068325404) (lf 34636696838159) (lf 34636696838159)) (node (lf 1466523) (lf 963882476215369804) (lf 1466523) (lf 1466523)) (node (lf 1990851) (lf 138004682096720) (lf 1990851) (lf 1990851)) (lf 3244369))))) (node (node (node (node (node (lf 90117) (lf 3539285) (lf 90117) (lf 90117)) (node (lf 10551960982613777399822) (lf 8855193845887406506012) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 9224227824150015983770) (lf 131955086458956) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 7852597349) (lf 17181139024) (lf 7852597349) (lf 7852597349))) (node (node (lf 9740061023700435124228) (lf 734173611149213724) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 31338833158153) (lf 7084360459103108497438) (lf 31338833158153) (lf 31338833158153)) (node (lf 1761479) (lf 140747891376140) (lf 1761479) (lf 1761479)) (node (lf 132507057823917) (lf 91268860657676) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 25840603766799) (lf 878307492667850806) (lf 25840603766799) (lf 25840603766799)) (node (lf 1071961176664260750) (lf 8265105207707556298792) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1513271052884082704) (lf 11141341222) (lf 1513271052884082704) (lf 1513271052884082704)) (node (lf 135805995245751) (lf 129754720993336) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1237015) (lf 6420241635954756255760) (lf 1237015) (lf 1237015)) (node (lf 31339772698647) (lf 963865983540953134) (lf 31339772698647) (lf 31339772698647)) (node (lf 2056403) (lf 1130538757541249062) (lf 2056403) (lf 2056403)) (node (lf 3490077) (lf 9076770962947600744504) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1597579) (lf 3309923) (lf 1597579) (lf 1597579)) (node (lf 29140078370853) (lf 95667980976156) (lf 29140078370853) (lf 29140078370853)) (node (lf 4362592287) (lf 1130494775062216712) (lf 4362592287) (lf 4362592287)) (node (lf 16443547845) (lf 1071986464089030764) (lf 16443547845) (lf 16443547845))) (node (node (lf 11342520453) (lf 878301993499017246) (lf 11342520453) (lf 11342520453)) (node (lf 828755251310133384) (lf 918821191039942686) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 15638143113) (lf 1044920335231418382) (lf 15638143113) (lf 15638143113)) (node (lf 132507192058031) (lf 140746884251660) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 11745222795) (lf 13690830915) (lf 11745222795) (lf 11745222795)) (node (lf 7583834157) (lf 7896017206044386557996) (lf 7583834157) (lf 7583834157)) (node (lf 102762974726248130400632852) (lf 16846225512) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7852466233) (lf 16509747280) (lf 7852466233) (lf 7852466233))) (node (node (lf 12282159239) (lf 6715425569931664982032) (lf 12282159239) (lf 12282159239)) (node (lf 7010591510958326464662) (lf 864790090139303988) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1826911) (lf 1130537659237564472) (lf 1826911) (lf 1826911)) (node (lf 3326247) (lf 9003056061838852423768) (lf 3326247) (lf 3326247)))) (node (node (node (lf 10000343173) (lf 3342703) (lf 10000343173) (lf 10000343173)) (node (lf 8412526040113556504708) (lf 112160655638556) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1441187619047702584) (lf 1130537656016338952) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15638257863) (lf 7305586267904576503816) (lf 15638257863) (lf 15638257863))) (node (node (lf 24740957921293) (lf 11275624488) (lf 24740957921293) (lf 24740957921293)) (node (lf 7315234859) (lf 8264916056523206393896) (lf 7315234859) (lf 7315234859)) (node (lf 59928820162629) (lf 882790749048438804) (lf 59928820162629) (lf 59928820162629)) (node (lf 132507192107241) (lf 17181081620) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 5435957257) (lf 16107044931) (lf 5435957257) (lf 5435957257)) (node (lf 12282388627) (lf 8855355984270085161004) (lf 12282388627) (lf 12282388627)) (node (lf 135804116066455) (lf 1130512369127571492) (lf 135804116066455) (lf 135804116066455)) (node (lf 17248813248) (lf 17181868148) (lf 17248813248) (lf 17248813248))) (node (node (lf 101165137297544) (lf 105562780467216) (lf 101165137297544) (lf 101165137297544)) (node (lf 4362543145) (lf 131953475846196) (lf 4362543145) (lf 4362543145)) (node (lf 1585320401457348688) (lf 1130537660042870852) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3506487))) (node (node (node (lf 4764852231) (lf 878294295977984016) (lf 4764852231) (lf 4764852231)) (node (lf 8486322021408760414342) (lf 8855193846986918133790) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1613893) (lf 1130511268005314572) (lf 1613893) (lf 1613893)) (node (lf 132506789388457) (lf 6789149491433807593480) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 112709673787525) (lf 864786796906020910) (lf 112709673787525) (lf 112709673787525)) (node (lf 1062952877763625100) (lf 819747496795750440) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1062970472097415308) (lf 1130504671606538262) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 7852679253) (lf 129753378816036) (lf 7852679253) (lf 7852679253))) (node (node (lf 1220629) (lf 6715326490739862650896) (lf 1220629) (lf 1220629)) (node (lf 134702859493557) (lf 98967723868206) (lf 134702859493557) (lf 134702859493557)) (node (lf 778333) (lf 1130511269750145062) (lf 778333) (lf 778333)) (node (lf 3227913) (lf 7969822193439333613606) (lf 3227913) (lf 3227913))) (node (node (lf 10478164980977407000588) (lf 6715326497336932417564) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 11584834534455200006170) (lf 918839882737614912) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1925349) (lf 1107994370387132486) (lf 1925349) (lf 1925349)) (lf 3342661)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359067) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 999903581552459926) (lf 6715389547731715719196) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4362575901) (lf 16107044948) (lf 4362575901) (lf 4362575901)) (node (lf 7315693637) (lf 1071975468972752984) (lf 7315693637) (lf 7315693637))) (node (node (lf 1188972292932182022) (lf 783715955829489692) (lf 1188972292932182022) (lf 1188972292932182022)) (node (lf 7046897705) (lf 8264952079822667284510) (lf 7046897705) (lf 7046897705)) (node (lf 14430036103) (lf 738675560569667598) (lf 14430036103) (lf 14430036103)) (node (lf 1080994218402152620) (lf 129751768203276) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 9961448974183116652550) (lf 12214362166) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 3154485265) (lf 123156577386536) (lf 3154485265) (lf 3154485265)) (node (lf 16309215443) (lf 13153894427) (lf 16309215443) (lf 16309215443)) (node (lf 135805928128694) (lf 17181376568) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 47832447049751) (lf 7527046280379342618640) (lf 47832447049751) (lf 47832447049751)) (node (lf 65424633258007) (lf 117659421818926) (lf 65424633258007) (lf 65424633258007)) (node (lf 9224371956932425629850) (lf 891813891691561016) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3440927) (lf 1153049060304551992) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1089541) (lf 3309929) (lf 1089541) (lf 1089541)) (node (lf 88255274414894044026257412) (lf 7896017197248293535772) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 516151) (lf 1130511267736879112) (lf 516151) (lf 516151)) (node (lf 7449944167) (lf 1130537662861443182) (lf 7449944167) (lf 7449944167))) (node (node (lf 1384585) (lf 107212987596830) (lf 1384585) (lf 1384585)) (node (lf 1044936279962452104) (lf 1080950779504394270) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 1044953874094915720) (lf 1071941932995690510) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 1080995317913796782) (lf 9003056020057410568204) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 11745353871) (lf 131948912214051) (lf 11745353871) (lf 11745353871)) (node (lf 7583637521) (lf 7084369473998944649260) (lf 7583637521) (lf 7583637521)) (node (lf 48934106488855) (lf 16846323828) (lf 48934106488855) (lf 48934106488855)) (node (lf 1693418338057388088) (lf 130856380121176) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 100615985488007) (lf 8264952072126085890064) (lf 100615985488007) (lf 100615985488007)) (node (lf 9076653869361651826838) (lf 105565196386356) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 778327) (lf 891820488761327684) (lf 778327) (lf 778327)) (node (lf 3244337) (lf 1153055659521900632) (lf 3244337) (lf 3244337)))) (node (node (node (lf 11074117765) (lf 3449251) (lf 11074117765) (lf 11074117765)) (node (lf 88859811120685952419553314) (lf 10469670940) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1153027620231151800) (lf 140754333794312) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16040911015) (lf 9127460872) (lf 16040911015) (lf 16040911015))) (node (node (lf 42333143932933) (lf 810742501865848876) (lf 42333143932933) (lf 42333143932933)) (node (lf 7315234829) (lf 7084333443002902364200) (lf 7315234829) (lf 7315234829)) (node (lf 100344237589254090412032012) (lf 85222083919892) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 132507124990184) (lf 135249997512726) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 79724123619464) (lf 6420169578360718196752) (lf 79724123619464) (lf 79724123619464)) (node (lf 31339638579237) (lf 1080958476085788716) (lf 31339638579237) (lf 31339638579237)) (node (lf 9076770979996205891734) (lf 1062939682415673380) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3162371) (lf 8560036937906308562980) (lf 3162371) (lf 3162371))) (node (node (lf 118759605059720) (lf 112159850332176) (lf 118759605059720) (lf 118759605059720)) (node (lf 106115288719529) (lf 8265006136212335362102) (lf 106115288719529) (lf 106115288719529)) (node (lf 141302345474265) (lf 140754334285892) (lf 141302345474265) (lf 141302345474265)) (lf 3506491))) (node (node (node (lf 9597689991) (lf 878297594512916496) (lf 9597689991) (lf 9597689991)) (node (lf 31338833174565) (lf 6715389548831227346974) (lf 31338833174565) (lf 31338833174565)) (node (lf 11953940565910645915652) (lf 972862741059141644) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7449960523) (lf 8560036922513145774088) (lf 7449960523) (lf 7449960523))) (node (node (lf 95118293049477) (lf 1080959579020197934) (lf 95118293049477) (lf 95118293049477)) (node (lf 7449468967) (lf 7527136365566029725736) (lf 7449468967) (lf 7449468967)) (node (lf 16040648847) (lf 1130512368188047382) (lf 16040648847) (lf 16040648847)) (node (lf 16443654324) (lf 101166210285606) (lf 16443654324) (lf 16443654324))) (node (node (lf 46731190509573) (lf 8264852992934283558928) (lf 46731190509573) (lf 46731190509573)) (node (lf 134702322458773) (lf 7896026214343152943150) (lf 134702322458773) (lf 134702322458773)) (node (lf 680011) (lf 137999850012710) (lf 680011) (lf 680011)) (node (lf 3244301) (lf 9076770953051996094502) (lf 3244301) (lf 3244301))) (node (node (lf 103914386137229) (lf 7895918118056491204636) (lf 103914386137229) (lf 103914386137229)) (node (lf 1548443) (lf 963875879145603136) (lf 1548443) (lf 1548443)) (node (lf 1925351) (lf 118757658394704) (lf 1925351) (lf 1925351)) (lf 3260743)))) (node (node (node (node (lf 1335429) (lf 3318163) (lf 1335429) (lf 1335429)) (node (lf 319523) (lf 7895981168451274506268) (lf 319523) (lf 319523)) (node (lf 12953559221) (lf 698134917183275016) (lf 12953559221) (lf 12953559221)) (node (lf 6778560549) (lf 1130538760896692312) (lf 6778560549) (lf 6778560549))) (node (node (lf 9731907719) (lf 1008895937198424092) (lf 9731907719) (lf 9731907719)) (node (lf 92919941079177) (lf 7527091324072197799966) (lf 92919941079177) (lf 92919941079177)) (node (lf 15637995717) (lf 1130504671069667342) (lf 15637995717) (lf 15637995717)) (node (lf 1080994217999302828) (lf 6789140486433576091660) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 87420906365063) (lf 12885426211) (lf 87420906365063) (lf 87420906365063)) (node (lf 7583686697) (lf 7527055302971760164908) (lf 7583686697) (lf 7583686697)) (node (lf 46734814781461) (lf 13288824902) (lf 46734814781461) (lf 46734814781461)) (node (lf 7986913385) (lf 17181474884) (lf 7986913385) (lf 7986913385))) (node (node (lf 10256777044238822162438) (lf 94567664025616) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 93696104703966975552176150) (lf 7084369478396991160372) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 6510321693) (lf 972878684984377400) (lf 6510321693) (lf 6510321693)) (node (lf 3195173) (lf 9076897071433748742214) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4630585349) (lf 3195245) (lf 4630585349) (lf 4630585349)) (node (lf 99517145063557) (lf 819740899725983772) (lf 99517145063557) (lf 99517145063557)) (node (lf 12953575607) (lf 972862740790706184) (lf 12953575607) (lf 12953575607)) (node (lf 7986864231) (lf 1130538762775740532) (lf 7986864231) (lf 7986864231))) (node (node (lf 5033271307) (lf 13087522846) (lf 5033271307) (lf 5033271307)) (node (lf 11745468587) (lf 123155906297886) (lf 11745468587) (lf 11745468587)) (node (lf 7181279307) (lf 1107970730014720014) (lf 7181279307) (lf 7181279307)) (node (lf 7584211053) (lf 130851414065166) (lf 7584211053) (lf 7584211053))) (node (node (lf 1140973581) (lf 1597524) (lf 1140973581) (lf 1140973581)) (node (lf 11216124835161132335120) (lf 100067101294636) (lf 11216124835161132335120) (lf 11216124835161132335120)) (node (lf 103367511432038939215151174) (lf 2097179) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 210014640652382) (lf 134155988795496) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 10134659209) (lf 7527091316375616405520) (lf 10134659209) (lf 10134659209)) (node (lf 31339772813353) (lf 963869282075836468) (lf 31339772813353) (lf 31339772813353)) (node (lf 1843423) (lf 972885282054144068) (lf 1843423) (lf 1843423)) (lf 3277107))) (node (node (node (lf 13221798021) (lf 3416479) (lf 13221798021) (lf 13221798021)) (node (lf 100617059377319) (lf 6346436652957855711262) (lf 100617059377319) (lf 100617059377319)) (node (lf 565315) (lf 698140415009931276) (lf 565315) (lf 565315)) (node (lf 9076870068535266164902) (lf 135249057988616) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 81000834017453136398098436) (lf 918828892922937388) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 103915460010125) (lf 95668786282536) (lf 103915460010125) (lf 103915460010125)) (node (lf 121509793800333) (lf 1071941933398343700) (lf 121509793800333) (lf 121509793800333)) (node (lf 1990771) (lf 9002902903167637831702) (lf 1990771) (lf 1990771))) (node (node (lf 1543675923) (lf 7526974222785304559632) (lf 1543675923) (lf 1543675923)) (node (lf 64324987297813) (lf 117659287601196) (lf 64324987297813) (lf 64324987297813)) (node (lf 53332287348821) (lf 1130537657895387172) (lf 53332287348821) (lf 53332287348821)) (node (lf 3227907) (lf 8707691955289546227748) (lf 3227907) (lf 3227907))) (node (node (lf 253979) (lf 8855401004873196158992) (lf 253979) (lf 253979)) (node (lf 12953526453) (lf 963870381587464246) (lf 12953526453) (lf 12953526453)) (node (lf 140752589652184) (lf 1044943975603830854) (lf 140752589652184) (lf 140752589652184)) (lf 3408193))) (node (node (node (lf 10134610055) (lf 107212048072720) (lf 10134610055) (lf 10134610055)) (node (lf 2751782921) (lf 8855211861385427648542) (lf 2751782921) (lf 2751782921)) (node (lf 15369543813) (lf 1062934733606715404) (lf 15369543813) (lf 15369543813)) (node (lf 16040943819) (lf 1153022668803866632) (lf 16040943819) (lf 16040943819))) (node (node (lf 6346382602072256233604) (lf 13087653934) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 131403384971431) (lf 8855301938875533361192) (lf 131403384971431) (lf 131403384971431)) (node (lf 130855441318030) (lf 1130531059885998102) (lf 130855441318030) (lf 130855441318030)) (node (lf 2023543) (lf 130853024677926) (lf 2023543) (lf 2023543))) (node (node (lf 10537312403) (lf 6641584550441164013584) (lf 10537312403) (lf 10537312403)) (node (lf 9002839869819446395028) (lf 864786791604420654) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1810635) (lf 1130531060959739942) (lf 1810635) (lf 1810635)) (node (lf 3490067) (lf 9076897053841562697766) (lf 3490067) (lf 3490067))) (node (node (lf 990895282651873428) (lf 6420223628153316507676) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1564827) (lf 8855446067257749012544) (lf 1564827) (lf 1564827)) (node (lf 1990891) (lf 129752774836304) (lf 1990891) (lf 1990891)) (lf 3375437)))) (node (node (node (node (lf 1335431) (lf 3490145) (lf 1335431) (lf 1335431)) (node (lf 1368227) (lf 7084333436405832597532) (lf 1368227) (lf 1368227)) (node (lf 12685058205) (lf 1130485978969063432) (lf 12685058205) (lf 12685058205)) (node (lf 15638241445) (lf 1071984265065775208) (lf 15638241445) (lf 15638241445))) (node (node (lf 92918464454789) (lf 774708756708950046) (lf 92918464454789) (lf 92918464454789)) (node (lf 128104447402121) (lf 100066161770526) (lf 128104447402121) (lf 128104447402121)) (node (lf 15637995657) (lf 1130512367651176462) (lf 15637995657) (lf 15637995657)) (node (lf 13503521126143666995246) (lf 7969822179145682452492) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 10671497359) (lf 112163272949836) (lf 10671497359) (lf 10671497359)) (node (lf 4362444841) (lf 6715425585324827770924) (lf 4362444841) (lf 4362444841)) (node (lf 51132995510293) (lf 14496235547) (lf 51132995510293) (lf 51132995510293)) (node (lf 7986815033) (lf 135253218738246) (lf 7986815033) (lf 7986815033))) (node (node (lf 14429642899) (lf 783705505637187600) (lf 14429642899) (lf 14429642899)) (node (lf 101717107859607) (lf 8264961099116549947444) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101305037) (lf 1130533261190987832) (lf 15101305037) (lf 15101305037)) (node (lf 3162407) (lf 140753326932048) (lf 3162407) (lf 3162407)))) (node (node (node (lf 2483200005) (lf 3162479) (lf 2483200005) (lf 2483200005)) (node (lf 6641602578041397330052) (lf 7896071240443822080028) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12819292319) (lf 1062934733338279944) (lf 12819292319) (lf 12819292319)) (node (lf 7986798631) (lf 9076428662987640897544) (lf 7986798631) (lf 7986798631))) (node (node (lf 7453250302387237781643) (lf 864783498371137576) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8633859947400709554314) (lf 6715389554328785485864) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1925323) (lf 738675560972320788) (lf 1925323) (lf 1925323)) (node (lf 62129722695761) (lf 107762072190996) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 5435957263) (lf 15033720928) (lf 5435957263) (lf 5435957263)) (node (lf 92487031301390908245950482) (lf 8855301941074556616748) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 119311441748167) (lf 1130494776941264932) (lf 119311441748167) (lf 119311441748167)) (node (lf 1720439936224313406) (lf 135255768875116) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 12416360585) (lf 100065222246416) (lf 12416360585) (lf 12416360585)) (node (lf 3825655849) (lf 8265105214304626065460) (lf 3825655849) (lf 3825655849)) (node (lf 1826975) (lf 1130533261996294212) (lf 1826975) (lf 1826975)) (lf 3522869))) (node (node (node (lf 2617319431) (lf 3441023) (lf 2617319431) (lf 2617319431)) (node (lf 127005875298439) (lf 7084306415907579953182) (lf 127005875298439) (lf 127005875298439)) (node (lf 1614019) (lf 1130494775330652172) (lf 1614019) (lf 1614019)) (node (lf 16175145191) (lf 7969732104954111623176) (lf 16175145191) (lf 16175145191))) (node (node (lf 95118293049483) (lf 11544059948) (lf 95118293049483) (lf 95118293049483)) (node (lf 1062952877763674276) (lf 8264952085320225423400) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 990904631520952460) (lf 140747891441684) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16577880243) (lf 91270471270436) (lf 16577880243) (lf 16577880243))) (node (node (lf 12013707411) (lf 6198817656675055681552) (lf 12013707411) (lf 12013707411)) (node (lf 93091568025198314593222676) (lf 7084360467899201519662) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 15101272279) (lf 140754334023716) (lf 15101272279) (lf 15101272279)) (node (lf 3514795) (lf 8707908128071660404772) (lf 3514795) (lf 3514795))) (node (node (lf 1269907) (lf 6198817663272125448220) (lf 1269907) (lf 1269907)) (node (lf 516157) (lf 8855401025763917086774) (lf 516157) (lf 516157)) (node (lf 876647) (lf 1071965573368102982) (lf 876647) (lf 876647)) (lf 3178821))) (node (node (node (lf 13355901063) (lf 1080971122617221136) (lf 13355901063) (lf 13355901063)) (node (lf 57727112241161) (lf 783713202218582046) (lf 57727112241161) (lf 57727112241161)) (node (lf 1468220762288046086) (lf 1098963530625744908) (lf 1468220762288046086) (lf 1468220762288046086)) (node (lf 13429734148749317144652) (lf 9076897037348888281096) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 7527046286980775231620) (lf 1008905283517022260) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 131404458745999) (lf 112161460944936) (lf 131404458745999) (lf 131404458745999)) (node (lf 62128917192781) (lf 1107970730551590934) (lf 62128917192781) (lf 62128917192781)) (node (lf 7986667575) (lf 107764488110136) (lf 7986667575) (lf 7986667575))) (node (node (lf 12147990677) (lf 756683907872915472) (lf 12147990677) (lf 12147990677)) (node (lf 31339772796967) (lf 105564793733166) (lf 31339772796967) (lf 31339772796967)) (node (lf 1827019) (lf 1130534359494672422) (lf 1827019) (lf 1827019)) (node (lf 3277079) (lf 1071957873766563896) (lf 3277079) (lf 3277079))) (node (node (lf 52228882882575) (lf 7527028272577902870556) (lf 52228882882575) (lf 52228882882575)) (node (lf 2056371) (lf 1080976068271833164) (lf 2056371) (lf 2056371)) (node (lf 1990819) (lf 134150821412944) (lf 1990819) (lf 1990819)) (lf 3293521))))) (node (node (node (node (node (lf 90119) (lf 3359063) (lf 90119) (lf 90119)) (node (lf 86441664369572064459407374) (lf 92369446043676) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1548349) (lf 1080981565829988436) (lf 1548349) (lf 1548349)) (node (lf 7047258181) (lf 17181925456) (lf 7047258181) (lf 7047258181))) (node (node (lf 1188959098322862084) (lf 878288799225069596) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 57728185999397) (lf 7527082316872943042590) (lf 57728185999397) (lf 57728185999397)) (node (lf 1892551) (lf 698140415144149006) (lf 1892551) (lf 1892551)) (node (lf 132507057627309) (lf 101164465455116) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 25840603750411) (lf 963877534855512118) (lf 25840603750411) (lf 25840603750411)) (node (lf 1071961176664227982) (lf 8855401018067335692328) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1513271053890756624) (lf 16845684774) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 135805189939383) (lf 130854232637496) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 30238650327059) (lf 6641602564839673528336) (lf 30238650327059) (lf 30238650327059)) (node (lf 65424767508519) (lf 1080959575597416494) (lf 65424767508519) (lf 65424767508519)) (node (lf 1728667) (lf 140754334040102) (lf 1728667) (lf 1728667)) (node (lf 3522845) (lf 8707908139066776682552) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1335443) (lf 3178857) (lf 1335443) (lf 1335443)) (node (lf 88253503491431971867082756) (lf 6715425576528734748700) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 532543) (lf 828747552714588168) (lf 532543) (lf 532543)) (node (lf 16443547813) (lf 1130534364192292972) (lf 16443547813) (lf 16443547813))) (node (node (lf 11342585993) (lf 864780749256523806) (lf 11342585993) (lf 11342585993)) (node (lf 1044936279962468516) (lf 7896125284738862252062) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 127557845958852) (lf 1130531059349127182) (lf 127557845958852) (lf 127557845958852)) (node (lf 16175194287) (lf 8560262104693537964044) (lf 16175194287) (lf 16175194287))) (node (node (lf 96217938911367) (lf 13691805772) (lf 96217938911367) (lf 96217938911367)) (node (lf 7583670289) (lf 8264952087519248678956) (lf 7583670289) (lf 7583670289)) (node (lf 1761367) (lf 15838961772) (lf 1761367) (lf 1761367)) (node (lf 7047159865) (lf 2097232) (lf 7047159865) (lf 7047159865))) (node (node (lf 14429642887) (lf 7084360451406527102992) (lf 14429642887) (lf 14429642887)) (node (lf 9076653869361651925158) (lf 7896071253637961613364) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510338135) (lf 1130538758749208632) (lf 6510338135) (lf 6510338135)) (node (lf 3244331) (lf 9076843038133824847960) (lf 3244331) (lf 3244331)))) (node (node (node (lf 11074084997) (lf 3252619) (lf 11074084997) (lf 11074084997)) (node (lf 1368103) (lf 963856087936303132) (lf 1368103) (lf 1368103)) (node (lf 141300197744825) (lf 1107970729612066824) (lf 141300197744825) (lf 141300197744825)) (node (lf 15638257831) (lf 90169080578056) (lf 15638257831) (lf 15638257831))) (node (node (lf 42333143965709) (lf 13087604776) (lf 42333143965709) (lf 42333143965709)) (node (lf 4094009381) (lf 8855211866882985787432) (lf 4094009381) (lf 4094009381)) (node (lf 44535388872717) (lf 1130511268542185492) (lf 44535388872717) (lf 44535388872717)) (node (lf 141303419363565) (lf 108861718052886) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 79724190736521) (lf 16107724912) (lf 79724190736521) (lf 79724190736521)) (node (lf 16308953267) (lf 112161729380396) (lf 16308953267) (lf 16308953267)) (node (lf 9076798002144061571270) (lf 972867689868099620) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 141303352131776) (lf 17181884534) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 118757323341960) (lf 918813494458548240) (lf 118757323341960) (lf 118757323341960)) (node (lf 106115288719541) (lf 7527136373262611120182) (lf 106115288719541) (lf 106115288719541)) (node (lf 1585320401457315920) (lf 1107993270875504708) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3522871))) (node (node (node (lf 2617434119) (lf 774708755769425936) (lf 2617434119) (lf 2617434119)) (node (lf 8486322024707295297670) (lf 92369580261406) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 11953940565911115702338) (lf 891797947766325260) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 16175145129) (lf 7305658325498614562824) (lf 16175145129) (lf 16175145129))) (node (node (lf 95118293082253) (lf 918829992434565166) (lf 95118293082253) (lf 95118293082253)) (node (lf 1433647) (lf 7896026211044618059816) (lf 1433647) (lf 1433647)) (node (lf 13624729743) (lf 882790749182656534) (lf 13624729743) (lf 13624729743)) (node (lf 7852433461) (lf 134151425392676) (lf 7852433461) (lf 7852433461))) (node (node (lf 29139004465171) (lf 7084261372214724771856) (lf 29139004465171) (lf 29139004465171)) (node (lf 101716973625493) (lf 7084369475098456277038) (lf 101716973625493) (lf 101716973625493)) (node (lf 761931) (lf 891803996086911014) (lf 761931) (lf 761931)) (node (lf 3293449) (lf 8560118003799113007142) (lf 3293449) (lf 3293449))) (node (node (lf 10478164998020038606868) (lf 7084261378811794538524) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1564861) (lf 7896125303430559924288) (lf 1564861) (lf 1564861)) (node (lf 1990885) (lf 1130538759688732742) (lf 1990885) (lf 1990885)) (lf 3162439)))) (node (node (node (node (lf 1106053) (lf 3391835) (lf 1106053) (lf 1106053)) (node (lf 999903581552459918) (lf 7084324429206577840156) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 4094074925) (lf 123159664394326) (lf 4094074925) (lf 4094074925)) (node (lf 7315693605) (lf 1130534362850115672) (lf 7315693605) (lf 7315693605))) (node (node (lf 1188972292932182020) (lf 878297595318222876) (lf 1188972292932182020) (lf 1188972292932182020)) (node (lf 7046766601) (lf 8855247890182446678046) (lf 7046766601) (lf 7046766601)) (node (lf 15503909063) (lf 747682759824424974) (lf 15503909063) (lf 15503909063)) (node (lf 8855504637150434525356) (lf 134149814779916) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 87420906365067) (lf 107215269298240) (lf 87420906365067) (lf 87420906365067)) (node (lf 7583686701) (lf 131952670539816) (lf 7583686701) (lf 7583686701)) (node (lf 14430134419) (lf 13154607172) (lf 14430134419) (lf 14430134419)) (node (lf 1112522164304265398) (lf 118760409858116) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 10256632915856606773254) (lf 774698306382430224) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 65424633159703) (lf 8855446057362144362542) (lf 65424633159703) (lf 65424633159703)) (node (lf 1810525) (lf 1130512370469748792) (lf 1810525) (lf 1810525)) (node (lf 3490079) (lf 9076897063737167347768) (lf 3490079) (lf 3490079)))) (node (node (node (lf 872488965) (lf 3342697) (lf 872488965) (lf 872488965)) (node (lf 99517413531813) (lf 8855247889082935050268) (lf 99517413531813) (lf 99517413531813)) (node (lf 4228243487) (lf 1130512367248523272) (lf 4228243487) (lf 4228243487)) (node (lf 7986815079) (lf 1108016360619688046) (lf 7986815079) (lf 7986815079))) (node (node (lf 1138699) (lf 963877533244899358) (lf 1138699) (lf 1138699)) (node (lf 1400875) (lf 10603888670) (lf 1400875) (lf 1400875)) (node (lf 127557845958792) (lf 1130534357884059662) (lf 127557845958792) (lf 127557845958792)) (node (lf 1974385) (lf 91268994875406) (lf 1974385) (lf 1974385))) (node (node (lf 6420178585566483398790) (lf 688163) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 7583834129) (lf 7527091331768779194412) (lf 7583834129) (lf 7583834129)) (node (lf 65426915254295) (lf 16509747227) (lf 65426915254295) (lf 65426915254295)) (node (lf 1693417238545760312) (lf 134154915053656) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 118208171532423) (lf 8855247882485865283600) (lf 118208171532423) (lf 118208171532423)) (node (lf 9076653868811560468630) (lf 918833285667848244) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6376054815) (lf 1130512371275055172) (lf 6376054815) (lf 6376054815)) (node (lf 3309873) (lf 8781713156148537688168) (lf 3309873) (lf 3309873)))) (node (node (node (lf 13221601413) (lf 3539321) (lf 13221601413) (lf 13221601413)) (node (lf 88859811084653856798556166) (lf 117658213859356) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 140750441922748) (lf 698136016963354636) (lf 140750441922748) (lf 140750441922748)) (node (lf 16577781959) (lf 118756383326216) (lf 16577781959) (lf 16577781959))) (node (node (lf 42334217805837) (lf 810742495423397932) (lf 42334217805837) (lf 42334217805837)) (node (lf 59926403915789) (lf 7527055300772736909352) (lf 59926403915789) (lf 59926403915789)) (node (lf 130305886871749) (lf 137998642053140) (lf 130305886871749) (lf 130305886871749)) (node (lf 140753663541484) (lf 17181098006) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 9731948684) (lf 6641530507245635469328) (lf 9731948684) (lf 9731948684)) (node (lf 31339638579221) (lf 11543412780) (lf 31339638579221) (lf 31339638579221)) (node (lf 9076798002144061472918) (lf 1071946881670430756) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3187075) (lf 9002758795676143108132) (lf 3187075) (lf 3187075))) (node (node (lf 118759605043336) (lf 963849490866536464) (lf 118759605043336) (lf 118759605043336)) (node (lf 12953526455) (lf 105565330604086) (lf 12953526455) (lf 12953526455)) (node (lf 123709958095064) (lf 108862053679174) (lf 123709958095064) (lf 123709958095064)) (lf 3522875))) (node (node (node (lf 10134560903) (lf 864780748316999696) (lf 10134560903) (lf 10134560903)) (node (lf 22542605918217) (lf 7084324430306089467934) (lf 22542605918217) (lf 22542605918217)) (node (lf 97926681115943859833552900) (lf 1130522263121756172) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7449960491) (lf 9002758780282980319240) (lf 7449960491) (lf 7449960491))) (node (node (lf 112710479093893) (lf 1080971124630487086) (lf 112710479093893) (lf 112710479093893)) (node (lf 7449468943) (lf 864783493069537320) (lf 7449468943) (lf 7449468943)) (node (lf 16040845455) (lf 85222218137622) (lf 16040845455) (lf 16040845455)) (node (lf 134706416615604) (lf 118758396592166) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 46732801187861) (lf 86871082516496) (lf 46732801187861) (lf 46732801187861)) (node (lf 6936804533563976614036) (lf 8855256906177794457646) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12765570287955020955674) (lf 972868789379727398) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 3162383) (lf 1153040263003439142) (lf 3162383) (lf 3162383))) (node (node (lf 121506572181645) (lf 8855148809891132719132) (lf 121506572181645) (lf 121506572181645)) (node (lf 2056381) (lf 1080969471202066496) (lf 2056381) (lf 2056381)) (node (lf 1990887) (lf 138003205521488) (lf 1990887) (lf 1990887)) (lf 3293511)))) (node (node (node (node (lf 1597573) (lf 3375457) (lf 1597573) (lf 1597573)) (node (lf 352291) (lf 8855211860285916020764) (lf 352291) (lf 352291)) (node (lf 12953559213) (lf 1130480481410842632) (lf 12953559213) (lf 12953559213)) (node (lf 15906709733) (lf 140751985139800) (lf 15906709733) (lf 15906709733))) (node (node (lf 11342520455) (lf 10940022812) (lf 11342520455) (lf 11342520455)) (node (lf 128104447402149) (lf 819741999237611550) (lf 128104447402149) (lf 128104447402149)) (node (lf 13356277897) (lf 882790748645785614) (lf 13356277897) (lf 13356277897)) (node (lf 1957999) (lf 7969732107153134878732) (lf 1957999) (lf 1957999))) (node (node (lf 96216999387271) (lf 12886237248) (lf 96216999387271) (lf 96216999387271)) (node (lf 4362461201) (lf 783720898799976492) (lf 4362461201) (lf 4362461201)) (node (lf 64327403610181) (lf 16845946950) (lf 64327403610181) (lf 64327403610181)) (node (lf 7986913369) (lf 118760544075846) (lf 7986913369) (lf 7986913369))) (node (node (lf 10256777044239291965446) (lf 6715398548333900709904) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 93696104730989123407757334) (lf 7527091336166825705524) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 6241820749) (lf 1130522266074546232) (lf 6241820749) (lf 6241820749)) (node (lf 3227941) (lf 1062977062656868432) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1409392645) (lf 3244397) (lf 1409392645) (lf 1409392645)) (node (lf 125905424130181) (lf 7896026204447548293148) (lf 125905424130181) (lf 125905424130181)) (node (lf 12953575599) (lf 1130522262853320712) (lf 12953575599) (lf 12953575599)) (node (lf 7449927751) (lf 140754334679156) (lf 7449927751) (lf 7449927751))) (node (node (lf 9597722763) (lf 774711505823563816) (lf 9597722763) (lf 9597722763)) (node (lf 11611234443) (lf 131951999451166) (lf 11611234443) (lf 11611234443)) (node (lf 12175328511995280900106) (lf 1130538755930636302) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 62129856913489) (lf 134149948997646) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 44531361898509) (lf 14362001443) (lf 44531361898509) (lf 44531361898509)) (node (lf 11216124835160998084624) (lf 7527136367765052981292) (lf 11216124835160998084624) (lf 11216124835160998084624)) (node (lf 103367511432038939215151126) (lf 2097307) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 210014640652350) (lf 135255500439656) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 12416376981) (lf 819734302656217104) (lf 12416376981) (lf 12416376981)) (node (lf 3825655861) (lf 1008905279020630068) (lf 3825655861) (lf 3825655861)) (node (lf 15101321375) (lf 1044942876092203076) (lf 15101321375) (lf 15101321375)) (lf 3375413))) (node (node (node (lf 1105927) (lf 3359103) (lf 1105927) (lf 1105927)) (node (lf 100616656707719) (lf 6420223629252828135454) (lf 100616656707719) (lf 100616656707719)) (node (lf 581699) (lf 10403020812) (lf 581699) (lf 581699)) (node (lf 1908841) (lf 17180983304) (lf 1908841) (lf 1908841))) (node (node (lf 86321394720907) (lf 918841537910636588) (lf 86321394720907) (lf 86321394720907)) (node (lf 130304812884133) (lf 7084360464600666636328) (lf 130304812884133) (lf 130304812884133)) (node (lf 130305886822541) (lf 1130534358286712852) (lf 130305886822541) (lf 130305886822541)) (node (lf 16577896691) (lf 9002983967960930648086) (lf 16577896691) (lf 16577896691))) (node (node (lf 3422740499) (lf 702640712344371216) (lf 3422740499) (lf 3422740499)) (node (lf 93089501971846011145191444) (lf 8855446056262632734764) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 5973401685) (lf 1107975678689460260) (lf 5973401685) (lf 5973401685)) (node (lf 3260675) (lf 1153022670682914852) (lf 3260675) (lf 3260675))) (node (node (lf 221203) (lf 117657408552976) (lf 221203) (lf 221203)) (node (lf 12416622761) (lf 1080963973643927606) (lf 12416622761) (lf 12416622761)) (node (lf 843877) (lf 1130531063107223622) (lf 843877) (lf 843877)) (lf 3506497))) (node (node (node (lf 11208351879) (lf 963877532305375248) (lf 11208351879) (lf 11208351879)) (node (lf 7046766631) (lf 94568603549726) (lf 7046766631) (lf 7046766631)) (node (lf 1026932878448541828) (lf 1130533258238197772) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 9224444023324234301610) (lf 140746615816200) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 7526974222789667537028) (lf 819754099167117364) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 105015105872015) (lf 105564391079976) (lf 105015105872015) (lf 105015105872015)) (node (lf 130856783528078) (lf 1130533258909286422) (lf 130856783528078) (lf 130856783528078)) (node (lf 974963) (lf 134151559610406) (lf 974963) (lf 974963))) (node (node (lf 12147925139) (lf 6715371526736136437776) (lf 12147925139) (lf 12147925139)) (node (lf 9002857884217955877012) (lf 7896071250339426730030) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 2056413) (lf 1062940781927301158) (lf 2056413) (lf 2056413)) (node (lf 3195157) (lf 1153056755678101542) (lf 3195157) (lf 3195157))) (node (node (lf 990895282651873420) (lf 6641584557038233780252) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 2056383) (lf 123158187999296) (lf 2056383) (lf 2056383)) (node (lf 1925315) (lf 138004547862608) (lf 1925315) (lf 1925315)) (lf 3178833)))) (node (node (node (node (lf 1597575) (lf 3514795) (lf 1597575) (lf 1597575)) (node (lf 1400995) (lf 783712102706954268) (lf 1400995) (lf 1400995)) (node (lf 12684992669) (lf 10402988040) (lf 12684992669) (lf 12684992669)) (node (lf 16443613413) (lf 1130534363923857512) (lf 16443613413) (lf 16443613413))) (node (node (lf 9731907717) (lf 878297595452440606) (lf 9731907717) (lf 9731907717)) (node (lf 101716168319113) (lf 7527136360068471586846) (lf 101716168319113) (lf 101716168319113)) (node (lf 15638143173) (lf 85221681266702) (lf 15638143173) (lf 15638143173)) (node (lf 16175194347) (lf 8560117989505461846028) (lf 16175194347) (lf 16175194347))) (node (node (lf 11745239183) (lf 963882483530252364) (lf 11745239183) (lf 11745239183)) (node (lf 3020234769) (lf 7084360466799689891884) (lf 3020234769) (lf 3020234769)) (node (lf 64327135043605) (lf 14496784472) (lf 64327135043605) (lf 64327135043605)) (node (lf 7986683961) (lf 17181491270) (lf 7986683961) (lf 7986683961))) (node (node (lf 10671546503) (lf 8264925050528321617936) (lf 10671546503) (lf 10671546503)) (node (lf 135802102669479) (lf 8855256909476329340980) (lf 135802102669479) (lf 135802102669479)) (node (lf 15101304989) (lf 1071957876786708536) (lf 15101304989) (lf 15101304989)) (node (lf 3211559) (lf 1108016358136594512) (lf 3211559) (lf 3211559)))) (node (node (node (lf 4630683653) (lf 3244399) (lf 4630683653) (lf 4630683653)) (node (lf 8412526040113757855906) (lf 105563585773596) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12819226783) (lf 1130533257969762312) (lf 12819226783) (lf 12819226783)) (node (lf 6912794663) (lf 1152998479547695112) (lf 6912794663) (lf 6912794663))) (node (node (lf 1155085) (lf 918841537642201128) (lf 1155085) (lf 1155085)) (node (lf 1417261) (lf 7084324435803647606824) (lf 1417261) (lf 1417261)) (node (lf 1663115) (lf 747682760227078164) (lf 1663115) (lf 1663115)) (node (lf 7584194665) (lf 118757188632596) (lf 7584194665) (lf 7584194665))) (node (node (lf 1140957193) (lf 15033172035) (lf 1140957193) (lf 1140957193)) (node (lf 12282405043) (lf 105564659515436) (lf 12282405043) (lf 12282405043)) (node (lf 135804250415303) (lf 828752501791981604) (lf 135804250415303) (lf 135804250415303)) (node (lf 141303419248833) (lf 135255903092846) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 14563844233) (lf 7527136352371890192400) (lf 14563844233) (lf 14563844233)) (node (lf 35737953542185) (lf 8855401024664405458996) (lf 35737953542185) (lf 35737953542185)) (node (lf 1843297) (lf 1071964473856475204) (lf 1843297) (lf 1843297)) (lf 3359031))) (node (node (node (lf 4764803079) (lf 3506559) (lf 4764803079) (lf 4764803079)) (node (lf 6715398561535624495238) (lf 756691604454309918) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1630403) (lf 828747552983023628) (lf 1630403) (lf 1630403)) (node (lf 132506789404841) (lf 8560027915313891016712) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 112710479093899) (lf 13087637548) (lf 112710479093899) (lf 112710479093899)) (node (lf 1062944631225090188) (lf 8855247895680004816936) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1062962225558880396) (lf 738675561106538518) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16309182643) (lf 11006509092) (lf 16309182643) (lf 16309182643))) (node (node (lf 14161191059) (lf 6346391609265000529936) (lf 14161191059) (lf 14161191059)) (node (lf 101716973740197) (lf 7527082325669036064814) (lf 101716973740197) (lf 101716973740197)) (node (lf 15101272279) (lf 828753601303609382) (lf 15101272279) (lf 15101272279)) (node (lf 3547567) (lf 8781695104366632828964) (lf 3547567) (lf 3547567))) (node (node (lf 1269899) (lf 6346391615862070296604) (lf 1269899) (lf 1269899)) (node (lf 499763) (lf 117659958689846) (lf 499763) (lf 499763)) (node (lf 843843) (lf 1130534361642156102) (lf 843843) (lf 843843)) (lf 3195205))) (node (node (node (lf 13356032135) (lf 10939924496) (lf 13356032135) (lf 13356032135)) (node (lf 3825541157) (lf 7895990176750040891422) (lf 3825541157) (lf 3825541157)) (node (lf 1468229558381068294) (lf 1130537656284774412) (lf 1468229558381068294) (lf 1468229558381068294)) (node (lf 110016382146554406048989228) (lf 1153056753664835592) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 7527046286980976582788) (lf 12080930868) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 855780147877691534) (lf 963862685006069800) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 53331750395921) (lf 1130538756467507222) (lf 53331750395921) (lf 53331750395921)) (node (lf 7986896983) (lf 108863999754296) (lf 7986896983) (lf 7986896983))) (node (node (lf 12147925125) (lf 7895963147455695224848) (lf 12147925125) (lf 12147925125)) (node (lf 31339772796951) (lf 918829987132964910) (lf 31339772796951) (lf 31339772796951)) (node (lf 2056415) (lf 1098969578946330662) (lf 2056415) (lf 2056415)) (node (lf 3375389) (lf 1107986671322398776) (lf 3375389) (lf 3375389))) (node (node (lf 10551816850382935736334) (lf 756690504942682140) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1400987) (lf 13690896460) (lf 1400987) (lf 1400987)) (node (lf 8929278100447367282850) (lf 138005084799056) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3375445))))) (node (node (node (node (node (lf 155655) (lf 3424599) (lf 155655) (lf 155655)) (node (lf 855771350710796430) (lf 6420241642551826022428) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 4362575925) (lf 14362001492) (lf 4362575925) (lf 4362575925)) (node (lf 7047258149) (lf 1130531064315183192) (lf 7047258149) (lf 7047258149))) (node (node (lf 9740061023700435124228) (lf 756694358065217564) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 57727112224777) (lf 810734799982854174) (lf 57727112224777) (lf 57727112224777)) (node (lf 1630343) (lf 1130485979371716622) (lf 1630343) (lf 1630343)) (node (lf 130307497500845) (lf 9395896332) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 25840603750407) (lf 1080963977066709046) (lf 25840603750407) (lf 25840603750407)) (node (lf 3154485289) (lf 117659019165736) (lf 3154485289) (lf 3154485289)) (node (lf 1728595) (lf 12349300792) (lf 1728595) (lf 1728595)) (node (lf 135805928259798) (lf 134152767569976) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 47830836371475) (lf 6715389541134645952528) (lf 47830836371475) (lf 47830836371475)) (node (lf 65424767508503) (lf 11677630510) (lf 65424767508503) (lf 65424767508503)) (node (lf 2056395) (lf 882806692436803640) (lf 2056395) (lf 2056395)) (node (lf 3359007) (lf 9003056044246666379320) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1597587) (lf 3211625) (lf 1597587) (lf 1597587)) (node (lf 88255274378863047984037892) (lf 7084360458003596869660) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4228309039) (lf 1130504670667014152) (lf 4228309039) (lf 4228309039)) (node (lf 15369543845) (lf 1130537662727225452) (lf 15369543845) (lf 15369543845))) (node (node (lf 1187977) (lf 878307491057238046) (lf 1187977) (lf 1187977)) (node (lf 1044928033423917192) (lf 112160789856286) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 118760544960648) (lf 1062934733740933134) (lf 118760544960648) (lf 118760544960648)) (node (lf 16040943791) (lf 8707836057283482812428) (lf 16040943791) (lf 16040943791))) (node (node (lf 10671480967) (lf 117660831105108) (lf 10671480967) (lf 10671480967)) (node (lf 4362412049) (lf 8855247897879028072492) (lf 4362412049) (lf 4362412049)) (node (lf 48934106587207) (lf 15973179502) (lf 48934106587207) (lf 48934106587207)) (node (lf 1693418338862825528) (lf 127557845188696) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 14429905047) (lf 7527082309176361648144) (lf 14429905047) (lf 14429905047)) (node (lf 9076653869361651925142) (lf 8265006135112823734324) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 794719) (lf 140749837656120) (lf 794719) (lf 794719)) (node (lf 3178801) (lf 9076870059731589120088) (lf 3178801) (lf 3178801)))) (node (node (node (lf 13221568645) (lf 3375481) (lf 13221568645) (lf 13221568645)) (node (lf 30239724216359) (lf 1008892084881096732) (lf 30239724216359) (lf 30239724216359)) (node (lf 141300197728441) (lf 1130538755527983112) (lf 141300197728441) (lf 141300197728441)) (node (lf 16577847527) (lf 91268592222216) (lf 16577847527) (lf 16577847527))) (node (node (lf 42334217707533) (lf 783720904101576748) (lf 42334217707533) (lf 42334217707533)) (node (lf 3020201997) (lf 94569274638376) (lf 3020201997) (lf 3020201997)) (node (lf 59928820162573) (lf 891797948303196180) (lf 59928820162573) (lf 59928820162573)) (node (lf 141303419363561) (lf 118757322850326) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 79724123619464) (lf 5829873768000938803216) (lf 79724123619464) (lf 79724123619464)) (node (lf 8929043885775664726162) (lf 963864884029325356) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8191327264458147414166) (lf 1044925283906158628) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 141303352131776) (lf 6789149506826970382372) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 118759605059732) (lf 7896125277042280857616) (lf 118759605059732) (lf 118759605059732)) (node (lf 101717107974313) (lf 864791189650931766) (lf 101717107974313) (lf 101717107974313)) (node (lf 1585320401323098192) (lf 1130538759554515012) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3359035))) (node (node (node (lf 4764917767) (lf 878296495001272336) (lf 4764917767) (lf 4764917767)) (node (lf 1384489) (lf 6420241643651337650206) (lf 1384489) (lf 1384489)) (node (lf 11953868503918561476612) (lf 1130512367516958732) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 1080992019110461608) (lf 747672310303211528) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 112710479126669) (lf 918841538044854318) (lf 112710479126669) (lf 112710479126669)) (node (lf 3154468903) (lf 8264961092519480180776) (lf 3154468903) (lf 3154468903)) (node (lf 16040681615) (lf 1130511268676403222) (lf 16040681615) (lf 16040681615)) (node (lf 16443654372) (lf 135250937036836) (lf 16443654372) (lf 16443654372))) (node (node (lf 46731190509587) (lf 7526983229984559317008) (lf 46731190509587) (lf 46731190509587)) (node (lf 134702591025317) (lf 7527091332868290822190) (lf 134702591025317) (lf 134702591025317)) (node (lf 778323) (lf 1130512369261789222) (lf 778323) (lf 778323)) (node (lf 3326217) (lf 9076626837863919976486) (lf 3326217) (lf 3326217))) (node (node (lf 10478164998020038606860) (lf 7526983236581629083676) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1548467) (lf 8855355995265201438784) (lf 1548467) (lf 1548467)) (node (lf 1876163) (lf 140750777180230) (lf 1876163) (lf 1876163)) (lf 3211591)))) (node (node (node (node (lf 1138821) (lf 3440987) (lf 1138821) (lf 1138821)) (node (lf 8191210140077751713934) (lf 7527046286976412385308) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4094074909) (lf 131955757547606) (lf 4094074909) (lf 4094074909)) (node (lf 7852564549) (lf 1130537661385048152) (lf 7852564549) (lf 7852564549))) (node (node (lf 9731907719) (lf 810737553593761820) (lf 9731907719) (lf 9731907719)) (node (lf 57728185999369) (lf 98966650126366) (lf 57728185999369) (lf 57728185999369)) (node (lf 14430036103) (lf 1130494775464869902) (lf 14430036103) (lf 14430036103)) (node (lf 1080994218401956012) (lf 135249326424076) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 96216999387275) (lf 963877535526600768) (lf 96216999387275) (lf 96216999387275)) (node (lf 4362461225) (lf 6641611587432091074604) (lf 4362461225) (lf 4362461225)) (node (lf 16309182611) (lf 16845930564) (lf 16309182611) (lf 16309182611)) (node (lf 135805122822326) (lf 134153572876356) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 10256777031044682629126) (lf 7895981161854204739600) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 93696104730989123407855654) (lf 123156980039726) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 6510321749) (lf 101165472284728) (lf 6510321749) (lf 6510321749)) (node (lf 3522847) (lf 8560262136579375169606) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1409359877) (lf 3391851) (lf 1409359877) (lf 1409359877)) (node (lf 95119098552453) (lf 98966515908636) (lf 95119098552453) (lf 95119098552453)) (node (lf 516143) (lf 85221278613512) (lf 516143) (lf 516143)) (node (lf 7047274567) (lf 1130538762373087342) (lf 7047274567) (lf 7047274567))) (node (node (lf 1006739467) (lf 10940039198) (lf 1006739467) (lf 1006739467)) (node (lf 3154485291) (lf 8855401012569777553438) (lf 3154485291) (lf 3154485291)) (node (lf 127557845942408) (lf 1098963530759962638) (lf 127557845942408) (lf 127557845942408)) (node (lf 62129856946281) (lf 9530114062) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1187857) (lf 1335380) (lf 1187857) (lf 1187857)) (node (lf 11216124835161132335144) (lf 819749695819005996) (lf 11216124835161132335144) (lf 11216124835161132335144)) (node (lf 65426781003799) (lf 16510050422) (lf 65426781003799) (lf 65426781003799)) (node (lf 2056435) (lf 135254426697816) (lf 2056435) (lf 2056435))) (node (node (lf 118209782210711) (lf 98965710602256) (lf 118209782210711) (lf 118209782210711)) (node (lf 1515577) (lf 7896125296833490157620) (lf 1515577) (lf 1515577)) (node (lf 778271) (lf 107762542051396) (lf 778271) (lf 778271)) (node (lf 3162419) (lf 9076897090125446414440) (lf 3162419) (lf 3162419)))) (node (node (node (lf 11074183301) (lf 3187075) (lf 11074183301) (lf 11074183301)) (node (lf 88859811120682653817520134) (lf 123155772080156) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 140750441922744) (lf 698139315498287116) (lf 140750441922744) (lf 140750441922744)) (node (lf 16577781927) (lf 127552476479496) (lf 16577781927) (lf 16577781927))) (node (node (lf 81000833945388945089052676) (lf 819749701120606252) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 95119232770189) (lf 8264925063722461151272) (lf 95119232770189) (lf 95119232770189)) (node (lf 130305886871693) (lf 1044920335634071572) (lf 130305886871693) (lf 130305886871693)) (node (lf 140753663541480) (lf 7305658333195195957270) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 9731948680) (lf 6715317483540607893520) (lf 9731948680) (lf 9731948680)) (node (lf 31339638464533) (lf 8265105209906579554348) (lf 31339638464533) (lf 31339638464533)) (node (lf 9076798001593970114710) (lf 1130534359360454692) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3195139) (lf 1153012775078117412) (lf 3195139) (lf 3195139))) (node (node (lf 1269787) (lf 1008885487811330064) (lf 1269787) (lf 1269787)) (node (lf 12416639145) (lf 918834385179476022) (lf 12416639145) (lf 12416639145)) (node (lf 140752589668572) (lf 138001997496390) (lf 140752589668572) (lf 140752589668572)) (lf 3350935))) (node (node (node (lf 11208302727) (lf 918813493921341456) (lf 11208302727) (lf 11208302727)) (node (lf 57727112241189) (lf 7527046288075924013086) (lf 57727112241189) (lf 57727112241189)) (node (lf 15369609413) (lf 1044920335097200652) (lf 15369609413) (lf 15369609413)) (node (lf 13355938164705535279146) (lf 1153012773199069192) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 112711552835717) (lf 11678277678) (lf 112711552835717) (lf 112711552835717)) (node (lf 61026049810471) (lf 7896071247040891846696) (lf 61026049810471) (lf 61026049810471)) (node (lf 130856783528134) (lf 137998776270870) (lf 130856783528134) (lf 130856783528134)) (node (lf 134706416615604) (lf 127554489745446) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 46732801122309) (lf 6346436645261274316816) (lf 46732801122309) (lf 46732801122309)) (node (lf 9002857885867424759972) (lf 100067235512366) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1827037) (lf 1130522264866586662) (lf 1827037) (lf 1827037)) (node (lf 3244303) (lf 9003056034351061729318) (lf 3244303) (lf 3244303))) (node (node (lf 846763051944411276) (lf 86871887822876) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1564851) (lf 12885590080) (lf 1564851) (lf 1564851)) (node (lf 1892547) (lf 127553751547984) (lf 1892547) (lf 1892547)) (lf 3342663)))) (node (node (node (node (lf 1138823) (lf 3408225) (lf 1138823) (lf 1138823)) (node (lf 417827) (lf 94568469331996) (lf 417827) (lf 417827)) (node (lf 12953559197) (lf 698139315229851656) (lf 12953559197) (lf 12953559197)) (node (lf 16443580645) (lf 1062977065811017832) (lf 16443580645) (lf 16443580645))) (node (node (lf 1122439) (lf 10469531676) (lf 1122439) (lf 1122439)) (node (lf 101716168335497) (lf 7896026205547059920926) (lf 101716168335497) (lf 101716168335497)) (node (lf 15638143175) (lf 1130511268139532302) (lf 15638143175) (lf 15638143175)) (node (lf 7584210991) (lf 9002749775282748817420) (lf 7584210991) (lf 7584210991))) (node (node (lf 9731956871) (lf 12885450816) (lf 9731956871) (lf 9731956871)) (node (lf 7583834159) (lf 8855220876281263800364) (lf 7583834159) (lf 7583834159)) (node (lf 48933972254741) (lf 1269840) (lf 48933972254741) (lf 48933972254741)) (node (lf 7986913337) (lf 127556637229126) (lf 7986913337) (lf 7986913337))) (node (node (lf 10671546515) (lf 7084333429808762830864) (lf 10671546515) (lf 10671546515)) (node (lf 101717107957927) (lf 819754093865517108) (lf 101717107957927) (lf 101717107957927)) (node (lf 6241820701) (lf 1044936279022436408) (lf 6241820701) (lf 6241820701)) (node (lf 3309861) (lf 1071984262045827152) (lf 3309861) (lf 3309861)))) (node (node (node (lf 2483134469) (lf 3309933) (lf 2483134469) (lf 2483134469)) (node (lf 99517413499013) (lf 100066027552796) (lf 99517413499013) (lf 99517413499013)) (node (lf 12953575583) (lf 1044920334828765192) (lf 12953575583) (lf 12953575583)) (node (lf 7449927719) (lf 140754334695542) (lf 7449927719) (lf 7449927719))) (node (node (lf 11476787339) (lf 878296496611885096) (lf 11476787339) (lf 11476787339)) (node (lf 15772000427) (lf 6420241649148895789096) (lf 15772000427) (lf 15772000427)) (node (lf 1679563) (lf 140754333843470) (lf 1679563) (lf 1679563)) (node (lf 7584211049) (lf 135249460641806) (lf 7584211049) (lf 7584211049))) (node (node (lf 1140973577) (lf 14362632278) (lf 1140973577) (lf 1140973577)) (node (lf 1466419) (lf 864785692092792876) (lf 1466419) (lf 1466419)) (node (lf 103367511432038939215052822) (lf 2097403) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 210014640521278) (lf 17181769832) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 12416376969) (lf 8264961079325340647440) (lf 12416376969) (lf 12416376969)) (node (lf 35737953558569) (lf 1080962874132299828) (lf 35737953558569) (lf 35737953558569)) (node (lf 1827031) (lf 1130531062973005892) (lf 1827031) (lf 1827031)) (lf 3391797))) (node (node (node (lf 1006706695) (lf 3383707) (lf 1006706695) (lf 1006706695)) (node (lf 100617059360903) (lf 6641584558137745408030) (lf 100617059360903) (lf 100617059360903)) (node (lf 614467) (lf 738675560435449868) (lf 614467) (lf 614467)) (node (lf 7584161833) (lf 6125057697579801018376) (lf 7584161833) (lf 7584161833))) (node (node (lf 95117487743115) (lf 94563637493795) (lf 95117487743115) (lf 95117487743115)) (node (lf 130303739076749) (lf 7527082322370501181480) (lf 130303739076749) (lf 130303739076749)) (node (lf 130306960629901) (lf 1107970730417373204) (lf 130306960629901) (lf 130306960629901)) (node (lf 16443662547) (lf 9076770944255903072278) (lf 16443662547) (lf 16443662547))) (node (node (lf 82814444134824463330082835) (lf 8855139796094808195088) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 93091568025198314593337380) (lf 123156845821996) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 6510288983) (lf 1130538757407031332) (lf 6510288983) (lf 6510288983)) (node (lf 3350935) (lf 8707836070477622345764) (lf 3350935) (lf 3350935))) (node (node (lf 1286299) (lf 123154966773776) (lf 1286299) (lf 1286299)) (node (lf 12953526441) (lf 12214501430) (lf 12953526441) (lf 12953526441)) (node (lf 942181) (lf 1062958374113345606) (lf 942181) (lf 942181)) (lf 3522881))) (node (node (node (lf 13355835527) (lf 1080943082922598416) (lf 13355835527) (lf 13355835527)) (node (lf 31338833174537) (lf 6715398556030482104350) (lf 31338833174537) (lf 31338833174537)) (node (lf 1630279) (lf 1071941932861472780) (lf 1630279) (lf 1630279)) (node (lf 1941613) (lf 1153040260990173192) (lf 1941613) (lf 1941613))) (node (node (lf 7527046280383705464964) (lf 864790088797028387) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 131404458746023) (lf 918826688598081576) (lf 131404458746023) (lf 131404458746023)) (node (lf 130856783495310) (lf 1130534358420930582) (lf 130856783495310) (lf 130856783495310)) (node (lf 974935) (lf 135251071254566) (lf 974935) (lf 974935))) (node (node (lf 99516339626131) (lf 7084306408210998558736) (lf 99516339626131) (lf 99516339626131)) (node (lf 9002857885867424645268) (lf 8265006131814288850990) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1810587) (lf 1130533259983028262) (lf 1810587) (lf 1810587)) (node (lf 3162391) (lf 882806687403638840) (lf 3162391) (lf 3162391))) (node (node (lf 8117414155484147122316) (lf 6715371533333206204444) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1466539) (lf 131954281152576) (lf 1466539) (lf 1466539)) (node (lf 1925283) (lf 130852286480464) (lf 1925283) (lf 1925283)) (lf 3211601)))) (node (node (node (node (lf 1204363) (lf 3539297) (lf 1204363) (lf 1204363)) (node (lf 1466531) (lf 7895990175650529263644) (lf 1466531) (lf 1466531)) (node (lf 1564735) (lf 738675560167014408) (lf 1564735) (lf 1564735)) (node (lf 15906676933) (lf 1130537662458789992) (lf 15906676933) (lf 15906676933))) (node (node (lf 11342520453) (lf 810737553727979550) (lf 11342520453) (lf 11342520453)) (node (lf 128105521160357) (lf 864777995511398430) (lf 128105521160357) (lf 128105521160357)) (node (lf 14564237449) (lf 137998239399950) (lf 14564237449) (lf 14564237449)) (node (lf 132507192090799) (lf 8707691942095406694412) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 96217938911371) (lf 1080976073842098252) (lf 96217938911371) (lf 96217938911371)) (node (lf 7583670313) (lf 7527082324569524437036) (lf 7583670313) (lf 7583670313)) (node (lf 102762974726248130400632900) (lf 16846094424) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7852597337) (lf 14496235600) (lf 7852597337) (lf 7852597337))) (node (node (lf 12282224791) (lf 8855220860888101011472) (lf 12282224791) (lf 12282224791)) (node (lf 135802102669463) (lf 100067638165556) (lf 135802102669463) (lf 135802102669463)) (node (lf 14832738461) (lf 1130534360702631992) (lf 14832738461) (lf 14832738461)) (node (lf 3227943) (lf 1108019656671526992) (lf 3227943) (lf 3227943)))) (node (node (node (lf 4630814725) (lf 3285391) (lf 4630814725) (lf 4630814725)) (node (lf 8412490009117514285188) (lf 7896125283639350624284) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 864796144030826654) (lf 1071941932593037320) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 16040927463) (lf 78074452492296) (lf 16040927463) (lf 16040927463))) (node (node (lf 24740957888523) (lf 107213658685480) (lf 24740957888523) (lf 24740957888523)) (node (lf 3020251173) (lf 7527046293573482151976) (lf 3020251173) (lf 3020251173)) (node (lf 1679437) (lf 1130494775867523092) (lf 1679437) (lf 1679437)) (node (lf 7584194641) (lf 134150351650836) (lf 7584194641) (lf 7584194641))) (node (node (lf 44531361882121) (lf 15033983072) (lf 44531361882121) (lf 44531361882121)) (node (lf 12148170899) (lf 918828887621337132) (lf 12148170899) (lf 12148170899)) (node (lf 119311441649815) (lf 882795697320525860) (lf 119311441649815) (lf 119311441649815)) (node (lf 17248944352) (lf 17181818990) (lf 17248944352) (lf 17248944352))) (node (node (lf 14564139157) (lf 864770298930003984) (lf 14564139157) (lf 14564139157)) (node (lf 4362543157) (lf 117659824472116) (lf 4362543157) (lf 4362543157)) (node (lf 12986944728738600517712) (lf 1130534361507938372) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3408183))) (node (node (node (lf 1543626759) (lf 3539327) (lf 1543626759) (lf 1543626759)) (node (lf 8486322024707362447522) (lf 7895963155152276619294) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1663171) (lf 1130504670935449612) (lf 1663171) (lf 1663171)) (node (lf 15638257833) (lf 9002749773083725561864) (lf 15638257833) (lf 15638257833))) (node (node (lf 86321394720901) (lf 810743601377476654) (lf 86321394720901) (lf 86321394720901)) (node (lf 1062952877763674252) (lf 98967321215016) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1062970472097464460) (lf 747682760361295894) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 9224480056519836713138) (lf 118758262374436) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14161207443) (lf 6420178585559972954128) (lf 14161207443) (lf 14161207443)) (node (lf 134702591025331) (lf 7896017207143898185774) (lf 134702591025331) (lf 134702591025331)) (node (lf 1777879) (lf 1130504672680280102) (lf 1777879) (lf 1777879)) (node (lf 3178761) (lf 9003056033251550101540) (lf 3178761) (lf 3178761))) (node (node (lf 1286173) (lf 6420178592157042720796) (lf 1286173) (lf 1286173)) (node (lf 516147) (lf 123157516910646) (lf 516147) (lf 516147)) (node (lf 106994141370981130044981282) (lf 1098987171132375110) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3227973))) (node (node (node (lf 7305658333200028598407) (lf 9664225296) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 2751766537) (lf 95668115193886) (lf 2751766537) (lf 2751766537)) (node (lf 12027736550504384708614) (lf 1107970729880502284) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 132507057873069) (lf 78074720927756) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1171471) (lf 13087703092) (lf 1171471) (lf 1171471)) (node (lf 1071961176664260774) (lf 1080956277062533160) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 62127843418129) (lf 11007123492) (lf 62127843418129) (lf 62127843418129)) (node (lf 7986798679) (lf 118759604551736) (lf 7986798679) (lf 7986798679))) (node (node (lf 99516339626117) (lf 8855193839290336739344) (lf 99516339626117) (lf 99516339626117)) (node (lf 65424767508531) (lf 8855355985369596788782) (lf 65424767508531) (lf 65424767508531)) (node (lf 1826971) (lf 1130537658029604902) (lf 1826971) (lf 1826971)) (node (lf 3391773) (lf 8560262128882793775160) (lf 3391773) (lf 3391773))) (node (node (lf 10551960965571011592206) (lf 7895963154052764991516) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 2056363) (lf 117661435084876) (lf 2056363) (lf 2056363)) (node (lf 1876069) (lf 135250333057104) (lf 1876069) (lf 1876069)) (lf 3391829))))))
set_option maxRecDepth 524288 in
private def p32460 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xda437650df8fce3e32842c21300b6023631d90848117022c000808ca1bb0e7413150db88a600cc23550d9817a054286bd0bb0d1143563bf8788a0cf419c3ee50d383d60602868c0332171433e109863d049d40f6322903ca0e7084c1c1907301154336174824ca1971d9c864c7cf0fde3e3231cc4550c7214a423f47eb8fd61e8a863c8130f4143163238ff7218717cc35550c1a0aa209285fc2eb049942f634590bb8be61b9a85cc4530c1e145423547eb8f9e1fbc23e454d88aa1fac23d454b8a9615e42a650b78a2e11aa85ac38d215942ce31c853108fd1d9641580890757204c3b243a987520fbc1d550b18082051438750ad842642b23b7c8450edd42be1098277049a41c404450ad8c6201941274377907e1dea1b9c37707ce0dca855c1d30b4e10c439b8fc7040142a62db84830a89404603e90108b9f16cc2e750a7880e102459446f19e863ba41a98ec28dd70864025823a8d2712dc278468f8de2179437545e38d26178c34750a58dca2fba851c4f709de02e409650a18c4e090a84fc0b501e53a96090802884cb10ec21e82649d4310e41d14e9d8bf600a274dcea51d363a8474e509d8bc23aae2f186aa9d5315f4278482d8f9e20b2752ceab1d521c847524eab8e4a1c8c7554ea18e3e3a82166c74d1049089e1088037059a089a84dc0b502591c3e05a80f68e171c2c2f6870e82bf07640af858aa133116c30f84d508e9425e2cd904ca12b10d480f50938ade15cc27745d388b6166c23a45d18ba615bc2e847cd90be0f8c3ec87cca1230e4442d87c190961f02847c45b0c4611d2106c43d041907d60eb81f4a11b16d42e6508b816a03d2844c1dd03ae03d2843c21d056a00a282fc05d20bd42161c2824ea10710d422447e58ebe1d363a687e508f9420600d85fc9f1b18f423ec45508f93e0e7c687210e3e3e0a7c6cf8d0e4a3ea283fc57f09e141f622a806908fd41ee22d804708e941e619e84029eff1c5c38a8f7ea0ef0fac1fe82d8a0eb086c32585fca0e7093c838cfd30ebd41be14b864b00de0982836c06b016d38ee0a081431c7541ae4d786e513a141a604387938f26419e42887608f5721143d550658cb20934831cfd310491fee40987faa0c3213c3d3485582823a32267c4cf10aa021a82fc45508fa4176043904f8fca2156427875e8ffb215442b87fca09737f4400c7131c011b5e15982fc8b93212c40044d18bfa1cbc36c858a899f1154109879b0fca093c37d847e899b18743628689099e134426684d50d1641743a0904f0b921bc437386d707e60ff4825505d8d8a1cfa82dc63f0ccd412e20a904b1fe9416610890070455212620584428eb31d64424446988a611a223cc45508f1415642787e49dc3415477782691dc1415614082751db540b62bb858909b5172e1088226899f4154362861d0d161a2439f85c90b96133c0ed81dd07e60ff42c484db01de1b9c2f685f90bf61aac014812905fa01f427844cf8d8a1cfc2e585c9205a187426790578dce1b5e39786d6a0ab1b1430e86890e7e166c82750539a5e347438c8d20a0a3114c3028468a09f1cfc826c5b30b99412e1b382d88daf1b5c2c540b7856602dc09640fd81fa05040998eae81fb39fc09d8e8681f303e400780fc9fab10ec7ea47338dee1cca824c81b103a1f52105c1d90415411e29a9045a01a1e2a228c219008a18941b3829d0481113e22883e5089d1d463b0874f80161d443a750438b86410639c903f9f8a205281ec21b07360a64131503b8c0e089a81cc64504c540de1a284029ec73d8c38c8f669ed71c9438d8f6aa06b0cf41d2503388b608640298028995b187c26884748eeb21443ba483b909e20ea655ccad1956162a3f0c8130fc140c64288792a05f1b5438647998a7a1c323abc7570f3102ee0ee80baa05b166c811c4b709b51e3e11780288ebb1e3c2e1875d103d1e1e8118786a0571a5418150298c9e098a813c21b04c940960958302a047215c40a50218be61ba280fc2b3060540761eb8ff4841b16ec0ec812b0419402e0eb900aa037086c3288264a0331f7c3b5c8450ed540260eb9008906b211441a50178daa1b9a80acc110d0a2d5a3ddc75d0f75404e42887dca0231944131480590ae2012807c77f102d202640e8808a01b1d64403500b8b3e402620b81f4a00f1f844098796a00b10547f74fb98b3e3ee23dcc7b910961e02801c7dd10a2209a800c6710d151ed642a88570f693ffe15982fe9ffb17843844ffb9ff61c7c3908efe9ff73c043918f269ff33c1c79687251e653fde32387089feb10542244ff387ae11227dfc3d31f7d3fc610e821f08053fbe15982de9fdb1c5c38a8efe9fd71c543898f269fd31f4c3bfc8530efd3f9e116841905b1057e0af820a8f6f214c3db4fe588be11842c54fe38aaa14242914fe18a1214d27efc0ef046e0b827eec33d1fb70acc20c84029fb3106c0bd81f29faf0ce41c84fd583b2067c1054fd3909e1e6a3ebc75d0fad20863a688210bbd3f460d181ca9f9f05640144fcd83b208327e5c7d11f93215c3c34fc790ba1e3640e878c9f8b215c42a4fc387ce0e927e0c3d11f7f104c2244fbd88320b6a7ddc85510ae1f427dcc1d701e210740fa475b8eb61e0a0f9c1d703e53ede0e88593081607922e3c1d30b52108c10045c5815607322b1c5c70ac617127dac67507fa162a7d9c4bb09dd) (ReplayFast.packedGroup 6 0x8fa8c7c045047546362db90eca31705ec20d859f03e5462601f86070cb2209c809903108d2172c25f82bd2161455e3189156a30f18c413d824ca30b16f43a344e380b609ec88f44dd89ba15cc27151838c7a01a417587a2a2bf00f48af51818ca20474130517f8d0a1b2a811d023096e15bc277517d85f2192c813485185f22142857d0af1ff145ee28786db02c111fe033847ea2f30f342245177897e1a228bac039098a42ca8b9c5c10f5e205a859c5030fee1fd480990552165437e03190e705da437a8b8c33d06d945be3278260a2db15fc2c484f08bd717ac344516b9ff213148815169a2aa40ea8b3c4370899406630580af00720b2c068901908d1459631f86150d86199a4e6c5570ab227328b1c4c320a145868289103a206140a8afc51708cd457630a8666a2b7187c23a5159886a112a8abc6050d8219644128fd320c944be23e86b5225d45564129153a0aa3e327fcc0391ff14546307846a8ef7093c3bd8480a29f0ba4126510fa21e042a8a6c41703e5452e21b8206a293086c014511d8686058242bc8571ea209d47a351138baa11a2887c76f0ea5440e3d987dea1ff35046a1858aa19b16ec10450c7898a11a2859d10308d142be801903aa0e740ec302803d104e404c235506580c20ba4318824ca077181432c4f5d8d821ae47ae4ffb8ef6433a7fcc4c520a13ed60318fb48f471e8c7c645798af216042784fdd81aa00a27dacf8d0c7a0ba43d14f7f8e7a113a7b5c5b51f993d8e2ce81f08f471fbc3d1824c90af0a2c1388f4a90a741342d9914090a3192c130484fa09a16cc7ee44cf8c76133a422c05b215d20fe13b9072905f18c483248238c02444a132c1d904c9133633884cc903b3dac7b1481b8e623ed2409cffb1ff1204602b911c901b1acc887480b80b643323fcc069218d1fc622a90b28fdb01a487f47d98e263dfa3e7c21120751cce2d5873283cb07440f241fd83a607f2101c1d3040508ae108822a844b08441124229842208a20f3c1d103cd07a60e881e883c707440f1446588a61192233c45308cd11b6229846c840b074c102420183a608020ffc1d303fd094610982508493084c124424d84260932125c2130495120622a84808f8b1f643e247858fb21e123d8c81d0f61055e40e81568f97207440d47678f9e1d9a25ac81309691f2640987ec8ee3204c3b8466f90a619ba3d7c8530f5d1e9642987a48adb215c2b647bd90ae1ef23aac83f0ea90ac642282b08f6721143fc433b90a20cea3b4c8510ed11dce42787728e97213c3a5466f905e19ba2efc8230bbd15b6405856c8f6320442b647af901a15b225ac7f109690f8e3e583e28f4b1f241f1433b8f620cea3b9c7af06751d563d9833a85631e9415841578ee6055a005c75500151d4e3a9800a8e971d2c00550bd8c3a42f2873c06321cd451e2ce908ca19f01a486750a184324282113c60d044d3e360348f8c9feb10d47fa4cad88b632b20b0c1db02c11b7e39786de8577087415d42618436098212fc21b04bd07be0eb81ee83e3075c0f841f783ae07da121c2190485090610c8240847b086411e423f843208fa12ec21b04b911d622d84748ceb1cc433a4347843e0d1a11dc219047508260ec8208841f0764107420783b2081a814c079205140f603c903ca03701f480d514587ee0fc41d25143805217bc13042e3832e00a216ec2dd07d20b8a8a0c57309e944fe35286caa27b058c0e342f38ada0f8c1798810a16f00f485b513b803e03ca832c27520c944e608e814ca0df15bc7eec57309e11e0e21c8fdc85ef1e0c1f182f3903a1f2a131c29700de086c837864b05e60bdc131513780de0a5c86e47a38f9e1e8a889c28b2225098e1318397872e100a89ac4b709bd44ce3238706a0cb084c17586b720c9418e83186588fd718bc3f551318c5e0b32821c5a7208540a610d83a12051099610d8265040d44be8608658a25b16042a7512b84360e74327825ea25316ec893c4b709dd437610d90dc8fff214c3ff50b788a6181485b447f88aa11fa817c64f073a40ba235c45308d5093e109824e8fcb18bc3f251258262021a891c61d202d4486317847ca023086c808511f805e022285fc123005111fe295847e9097084c85f480f8a66201e2b688071096203a808c39b2021447631890cca237181431586b70cb1446609e8086a1c31b5431190e0a1bb193c86e51178ce21a22416c767105a196288ac82d0ecd444e35e8658a22341c4041483389d2162a004c009021513de428883289e713cc2bd84f68edb213c3b6483d908a20f2887c2cb0c161324875510d8f360cc2421c69b0f461f3c421510b815a042a884c2cb099203423e3c8570f8e0f8a883c41906e9433610982732199441630a86710d861a32881c5d508f944063b387cf0fde11ee22a847aa1ff0e0c86750c980d2432486750fd8436404281cc21b207118e60348638a1f701a404690c9a1921e8a87cc47d21bf042c3b787e8a0c3190433347dd8fba214403490de8f3741843cd50f78c7a01a43f550f587d20bf2879c43307460f9c22450f1807a145c0a9846b03261f6c3bbc84f0eed43be2c085448c7318e43bd808ca197432c04450ed896e13d2046c213011943ae334867ca1d3149438550c788aa0e3485990cf0ef7431c3f6454d8ef620fc2a650e78c6a11f2872c5d520bd438e10d8262a1c3)) (q (ReplayFast.packedGroup 6 0x174914531f8bce117422d931f05962354990c4c9098e36ba98fcc6118ca315c305823f04ce0a4c14a8c1318de00cc02e86bd0c5e1d9432c531d98ee31cc30083eb07fa0b7c0ed83f303ba316417f82eb11920b2462b821900521174632931b80d220ba464c1db03ba23244638028a6330b2462b52098ca201f4904423d86ce08f298bc0cd03cd08d633282a7043200a411a85fc8ce71cc4339858aa62b087410d82fc835b06a40d680288ad70dac2b5531385720c0a988c45b08be1362987c5a7255240fc2e0530d887616e40d7820aa61717b42f086eca61310ec0cf8206a60f16e40d08208a60b16e40d0820a835710ec0d58206a607164c97753018b264bbc97fd00f0b814bf62c992ef25f7403c2e152f98cb6122425252f78b0215ec2a452f584064bce3c385c0a5e33f147e484310f76080c34a80ff09f144b62db912d09f142ae379818321554bbe20880c303cd4bb636282fea5d7094c18052e98d221b2a048c091029d4b1e21892c6a5cf15bc2b992b88ad718941214255879e095415143058ad613042904301860a0fc418052cf88364b3a972c11d0d4a0c0a3fec5ad086214242ca86e50ff9081607f8204a28b451417f52e3834a072a93dc61b0485496e39b925b077e49ea95bc6f7256d4b862ce8fd8a5bf039c0f852dd8e7a1742947c339251d097e327825ea5b705cc96cc50d02c14b5e21a8ff2a59316bc21887012591112e20983d308954b5603a825ca5a743f427947bb886216bc39c472d8f761cb21adc40d04460f041ad52d1897a02ea967c17b03dd4b3621a8fbea043408434650c38bda430a3e6c6f906721f3439b415b8db6056a965c72924b61cda964c18b0e764b1e7e38204a05703fc81552c580f20972961c6970e694b062a881cca57f163c2ac85bea57b039c80552bb8ab2148a95cc6a5023a13d295bc5090aaa14d23ddc7bb10994a6625e9298a56b095c750467f8d0619fc2fe52b381320542944c5ab25114ac637b9179884a1cda423c43322f11cae423872aa55f047417e52ad845a0cfc1b652ab9f8a4aa62d39252a54f107407281ef02e605e404780a5210e4a12952c5090ffb155437b85230ffa1cda951c59b0b994a6e070929aa5430cf494fc22d06d94a7634b8738a537035c0145299822202ea94bc7410ba14a56260851ea52716bc9295291848a0e3a947c4290b5a062c37d820507221e2e3e0878aa51b192c12f528b8d4a0bfa401c78510054a2637b8736a50b03940f782df05b205e4942528785b24a163108240a5070f5c04a81caa50305ec1b8527f845a0dba93ec41524b149ee3728728a4f3091c1c7527786721be4123838f0f82216c92952758ae24132939c55d209949c603a8028a4df123c0d2854aa4db0b9c1c745cf8b3a173a935c68501d20b7a1b4c3690d1d173e39e85cea4d316d47ea524d887a4932933c4310e6e49967e38202a4c73f1439b526187ae43f292fc37507ee0b6a92ec72924b71d6442d5259886a113292bc59d229949563808736a4a710ac37c8736a4a310342ca80cd249f05b40f4524d82323daa925c3d7089d2026404885ca4931d64396524785b2491615b8688a487187437485f30d114906027823aa47f060c37983a69d9f094c17e4e658b3a07d2721c433079a112a720cecf1c8601a40338e409c873b3c73280651c853b3e02c805b00ba3b3a827c05b0c7a02248278480a47b184c8df523b8c3648e6022823ea46f09f48df523580ae48ce09b8082a46346f43c9808aa45f00fc8ea900721713f3e0398fcea45b050c045522b8c7a0932914d1bf027a41a2913c5d5049948961d5808a82b7056c1a3522380ea45f2910c031027a41a48ff521f827a022a90ec6310c0e471290dc15112f1454628e91508ef714941bc877a90a301d44285219830a1d3a90bc02f233d4856025823ea4270d3c112521184fe18441a98083241f1e4c11451dd809e4772906c2950481482e0a780f8a1a7012486952098c4e014c8cb520780f20e6c8715205809e18941b58240a407120c4e952018b4a142440751ff8c0e46fa8fec62700a611d28fdc4331f7d47e63e98442a3ef1eac198482d8c5e00c4303882c85770aec20151f5806602228f9c6070c561adc8d291bea24b00b402b9124a3e300b4315813f0d6a20b64168086a3df12fc23451ed859e100a897c62b225d47ae309919ea3d3184c23485cb097e0af438751e780a646628f2c2c70661466614a919890671394419484b8c6e212a8f1c50323c31ecc3b151df858e03428eec29f0c36476e1b28240a3ab0d448ea51d9897e475e3098468a3ab184411450c78c26431a8e9c635005a04fc82f44b9897219d28e8c33d074d473e04390710499473603c9198a397194413051c98c6a0174016813f238f11f41b0d04f01090b4e1b082d2a38b1b0432c51c38f66140a8e0c469200619628dfc037058e172a8dec03d23770d3c11451b98a4a12028dbc0650706093a8dac625048146ce19e8439074d46c62b78548a35f10647f751ad833605828d5c2a1008a01bc8cc51a98c3608fa8d3c4351f81469681888270cb1468e01f8613233e0d3c3f1875704514686034863d1095467e28b846aa33b455432c519b8502466a169c2d30475466e30985cb200e11aa8ccc6450c36465e871826104821e0c11f51958c4e09028c9c41508920fc416f51918c4e) (ReplayFast.packedGroup 6 0x2224421860d0b961e543d588e706621acc35f8df6919b0ff41f9821105fe08d41f582df0b12076c2bb81dd2066138446688e7828604f463448cd83ba076c81982e50056239c58786b303ba076c81980870ec21d8c80987ab11992c3e63b8dbd0596132455f823304a60a4458f8b2d076a3672473c1dd03b640cc002808b0ec21d8c80987690f56239c63b91091b79239e35988cd86620b2c630860b266a11a2421c02b1112315c6a6813d0d660cc43d487ad0ed20eac041800501a220862638edc8423210c1088cfe8da74454043421191ce210c1088267265209fc14082610c8a30da108c2111086349c33488890d6618341138795106a19f426393350b1215fc277849323e637ba34cc5a925e9084647383eb07fa0b7c11a88431a4e1acc44485770afe16242c2881b0056315c609860d04fe172c3c88fd31876084462c805b1095084633486b318ae1834015827f0b961e5441a867d2062209c3c88c7318de191414c933518ba315c1088013002a0fac1fc80510c32313c1b685fd069e1b4c4668b0f0d322082639c62b0cb130ee1f583fd05be30ec5628ca718b1239e62a85770b1208d402384e107d60ff416f88431a4e1acc334888911ce31cc30682270f2a20d46a5d3350cf932ae1768133066131ce02381dd03b234fc2648b13157e0bb404d812d1915239e02386b304ce239c69f84c916262d0c1758ca71a71239e1338047050209a447384c91b6a219c6b048e796260c4404c898a9087210c69348678c8a0982421c1dd03b640cc11a804500560fac1fe82df0cd21acc43388e718c2304c305884318b20984328864518ca31bc02e828d225e31a2421c2731085239e4738c72994f098432286ca98e70b2c6148c3b1ac2098432886451b5636d402e8601051a47c46d74c3b85d609cc55b48678d6601140ee81db206600ac13388670596239c614813d18763584175863700b60cc43cd824c9877099c0ee81db20660a4414a8d871b6a18ac41188eda22a487a473c4c90c16223640688370fc211a2433c2670d6619a402281dd03b640cc0158c611826210c62c8291052a3174637862b104631a4413901322c5210e175863700b6210c126423587d60ff416f858903b60fcc2bb81dd046a219c10c822120664cdc01484e1194e2234165931f18ee316498e82ff0d660bac637866511d9223622e85770b1213841fe81d707e631cc7118db91bae30ec17f8d7505d6239c066888c987718d401c826705260a5461d8e17027a017404386b7222a40ea653cd2507d60ff416f85770b1207740ed88672066138446982190052088411a83f3263e0bfc8a48caa90cf08d41f583fd05be076c1f981dd26662224469886705fe086c014845b266a116c63993271b71219e44488d303b607740ec88c9195645247118d4b05d60bb401b8d75194e086c0968029025e17bc43382611c2e099c99251499192234c2c481db0afe07742638df709de0bac22e91491ad132ae46481db03ba31cc63b82eb18b2086c014845b26692226444931918e5222616382cb1a951d363a682ed05d235e23a6c5890afe15dc2c28c8d05d632aa11ac3eb07fa0b7c2c481db07e615dc0ee9321111208d417e874d26620864819802909c2117499f8c59189a3ed4632533f85964d0c464533187e60fac1fe82df264208d417e88890b12076c2bb81dd267e0b2c99888c90052116c270934391a613249a0cd6105d2325299fcc59189a315c17482c911914cc644482cb07d60ff416f8889046a4c843a688b50b1215fc2bb84df09e2234c99893348e9b4c842c485772676137c3a6533d88ba13c299bc1db03ba4cda99dc267267508d644483eb07fa0b7c99085890aee137c11a82670e9a4cee62c826904ea315c8d48c6e8e9b076c0ee82cb11a64cd426390331ad209a476e423589d6076c0ee82350596234c99a84c7206635a46e68edd0c7a01a4113874d0f2108d60ed81dd03b231a435f933b18ae0b24469933508b600a42fd85f10bee22d446c86a5046a02a4096533b89d6076c0ee81d9043240cc0149335117a247c3528665025a02a42545339815219942545337847e08642f3802891ab108c22148d383b6077446988d500514cd699a84c70986318299acc69099236ba994d32904d209fc61053299a7209cc60f4df39be60a0413a8d389be7351c1348d7091130fac1fe82df2642076c0ee8c731aea37cc01482191a960b1c13488b5265236e49988dd70c7a31cc10c8d4b058e22d40eb8889006e4ccc46980c510ca417c0548c3aa66716242bb84dea663125424982a6a6530fac1fe82df0432352c63982c70b1215dc23184e1264e234a6f9c3eb07fa0b7c9908c730b1215dc22d84e11b7237cc9948d4a9be735d422e8dd70c7a116c6dc80390bce08fc1338df31c2e0a8461d932f827a417a6f9c2671aea11746eb80690c7a116c6dc86051be61f2423e4df38c7a20ac8e28df2a657404c8a853218b12076c2bb81dd043600a422d845d0bce13849908c731b72375c01c932b1a9608fc1338293052a30ec70b813d265b18bc82f532b88b636e4994c2c711aa4c9e2628df2a64b116c6dc8613058e00e422e8dd7116e0a6c9918c3a90cf219c22e8dd705021f3c45b879701520eac61d805d010d4c862bb858908b6138498f85770b12116c27082c911aa4c8463084c318d14c8622d9320a647))) (q (q (ReplayFast.packedGroup 6 0x15ae027856a99af02bc87c4cb3819a260a657ce0b223636ca4e9d05d19ad23b682c8c1d051a32bc10881cf11ce23b46358c690d824064817847718ae181c0188dd70ec21d8c1d590130f6620ac32c862b0c5a31dc659853d092213ac63085050a06052c235858f098248044e948eda1be47c42c4857703ba076c86f903309b608443109059222e307447390df22121b040ee81db0432117401485890aee40cc26d9059051a08448978dbd11da18ac32c86031b8240840a8897ea0431884119822f204144260ee81db206637dc6d786b7225d437e60e90df19fd416660e828d195e08444739059005a44248f8932d22f947ce17c8d38a2fb0a3432a85890afe15dc2c290ff244247cc02d805700b2376c6b28c9919d221448be931987360aaa8ffcdab105a34fa8f8c65503b607748dfd033095144261088caf183a416486f910919fd452605f874aa213084460e8caf20b2442435688e7051a076c0ee9033225e36f431588ed0cb2180c6e0821103ba076c81991231b8a1c6c6c3913786ce1a3a897c28d11da446c8b58df6a2131ab486f845d005a0a340ed81dd0ce21b14324921f0ec20eac809882b1ab208643109033221217f46e48ff9207645443168dfb0daa37fa884c1db03ba08648198029009e332c7fc8cc2a1bf0a348ff87970756487a82cc8e70d5a0a346359019205e315c30380311bae1d848099031045241642488c60a0b30d2462b80310c0e11ac372868f18f540be146901908ba076c0ee82190c4240cc0148c610056013c6278dd70ec20eac809882b22a2446c81d8c7b18ee18b4318867118fe316436a9074a033076c0ee8c65203218bc02e903318c200cc369c6d32075406662b8c65105b01744164e9d810e01746894e238b1215fc2774e17815e04cc86f4db989d6052a6d0c28123fd35d629e902e995f08441fe81db07d607746ba8caf182630a430f903305b2307c14091f3187e19c462486c50d1532be146821103b60774392871f0e3236e48198cb3224631ec6d08d51244247cc02d80571c5235f4657839d22f932ce1468c7f1aaa48848f9805d00ae38b46f184eb1965375e045921f028631a26dccdc1224637126bac4630caa352e2a884ae99af01742404cc18ce241d2653cde32246377a5a0c1db03ba17e474e4b0f80ba263e1418088919b09dc04448398c7e190c27748318a2e2bda410c82120b211a2406c141098a262a270c34f157108461088d2481070164041423587d6075c1fc8a0f167e2afc0b68b1f07aa0db2108c23507d60ff416f85890aee08444068839059620c402384e1013a028c4668daf266a05044c548cd859613244c58abf06220cac58986a5168520c61f583fd05be08d440688311071210e057813301a120c616583eb07fa0b7c2c4857709be30bc2638141106120ee04d898b0282345a41cc02b0b1215dc6098047008a010c2708c611112315c41c8c6f266a128c6278c6118d6145c59f483985021f3c3cb87e122c631a240dd10308d1203662a880d042208d4015881b1072131c99a8def1b9a014c1468edd23fe1e5c1d584eb246a327241cc5890aee137c09e82cb01020fac1fe82df1061206e2c4857709be203409e82cb010208d41f583fd05be206c418c1511315206e02e813d098e4cd46f780530d7a0a344168edc901b084411a802b101a183413f9323005609fc30691bf0f2e0eac3ca876b027a0b2c9149125000a03442638c9d09d63732406c21105960fac1fe82df03b607744069033103520860eb8a0f02da2cfa40dc5770b12138499a8b44901b0b2c1f583fd05be20842c4857709be3b7435f8b430d8e3562236c469047b419c043422789924062108c235002600541f583fd05be16242bf83f30aee0fe42c2881b04220bfc113826708da09fc1468289106220346a68e1b047a3672418c3f90b0a315c6378c5d047b186c32290dd047920362bb8589046a0ff41f98211044e11b413f828d101a138418183eb05be04f499a82cb023a262a11ec5fd047a1b7a406c05318ae351c2498d4123923b72236c2270afe162411a846d101a118c5878281186e124c277480d88da304c16583eb07fa0b7c1f98211060616242bb84e11852132408e8c3b131511b61fe83f304220c0c08e8235008a22242bb8589008e13841f583fd05be0fcc10882ff044e349c0eb857f0b0a11b45878c61050209f46da8d87226e40f42518dc519ca36cc2a4852d14262d04062898e88db0ff41f98211046a011444485770b12011c2708043044e0bfc172802b07d60b7c2368c570992262c0a08edc88db1acc133827d266a182c33481d7141e19f44188837107220ec3f087570d3611b411586290c6605b48718cc1073a335a113c3fd04220b9411a802b07d60b7c4218227101a2c3c164860d0b961e5441a88cd187e011c6de48cd961e183416486690d6619f461d8047266920361f583fd05be0b9411385890aee118c270880d119a30ee6098141185d23360228cfe901b182c01582c90b961e5441a880d18ee30fc264809f157d203630584630cd21acc6a542278056233435982271826011c0228c611112315c30583310b961ea681887a8844f1acc16583310f5213dc818880d044e2c3e5878053008e307a587cc29008a34fa466c5890aee31dc61f82cb008e13846de84c9157e026c4c5484384220b9411a802b119a) (ReplayFast.packedGroup 6 0x63430a86710d861a2a058c8e7042223b4153818d0c2a076c0ee80b118ca0174069826704e609fc62c8c572066146c87c8c610d5a42ca069c05d03b607740698c57206643e463081cf810e1d8480990e508d1034e02e821107fa0fac110803105b2021c3b0875f0ec6404c82a87b323ae31842eb8c77220a15ac7c68c58816323b4153818d042216241fe83eb0aee00b4058822104fe20c416c80d309b636ac88291d31b79034e0f080b104fe0fac1fe822105b2239c15381cf11a6014411a80d3198d073e22d83eb07fa088416c88e703b60774238802902a22192058c02d11ce23b4153818d042216241fe83eb0afe15dc2c280b105b243fc02e81cf05120d8423341cf80ba00b447391d3010e35343af910520aa1762058c1e1005a239c10888ed054e063430a858903b615dc0ee903309b60ccc6d580b104ce0a5414f8d651b16016c04387610ebe404c7e98469011a183c65340b183ba076c10c81d701622afc4fd88bd0052013c11b8cc715ae05b457b40b183ba076c8198dab005a073c13982891aca362c322826121c640f48ee851b05ca0de46748cc70d5a02c2199c02d11ce23b4153818d0422017419987ef0ece021c3f8c2670fe11d3e6de874f19291fc62c4857f0ee74594277433380ba07740ed9033005a239c47682a7031a08441998289010e1d848098773052a1fc23b9c5890aee136c1538979029616242bf8f8d08fa175427784690e9f21446b0433380ba07740ed9033005a0ccc3a787730fe33e3423e91131ac11dce02e81dd03b640cc30a851b0d5a1b0c8ba91c91b791d3e02e87e30ece021228dc6450ccd0cce14a829f1f1a35720f0c21111da0a9c0c682c706661d7c82a81e10a36119a2ebc6b90a05119e2c4857f0aee161487f8d3d00ba175c14c903d21ba33743f88d5483c30ccc3af90551fa61d8416382bd005a084447682a7031a0a2423381e123a6146c6a691050bb340b42b585d79f1a34e22b5c45b03b6077410d84710051146e15e858903b615fc2bb81dd2066136c289d10509dd078680982c7057a16240ed81d70aee07746a0903309b636ac882845308d2376c2ec860f1096377c6b2856b052a331c4fd80bf03c1119e14488e711da0a9c0c6858903b615dc0ee805d00b635946a09033052a136c90d433391ce23b4153818d0666017402d80591aca33a481e8d8b0512022a199c02d11ce02120f0d0130e9e059c233418d98de30dc6e988e703b6077406991bf1a8d034e02e802d04fe02ce8729228816301640a980850ec21d7c3b190130ed21ddc3d5846908ce03440698193031a0ccc2eb85d90a36144c0b680b3016207842d684230ee60bca153c8ed054e3482418d1f120410a9e153821107fa0fac30a88310ce21b0c8b2829505b21a34249902c938f0a648b24831842218540ee81db08ba0a9c10d8029005619442c483fd07e615dc24984db10620a6480891cb092e43741819181182e239c4e386670d92380a4e3c9c71b7a36cc6e28ce50d7214b490186c91b91271e2bf85850a9230646358e11098a271a60ccc1918fe38b467d84c50d72016428191e1010930664e384c518ee314c35c852d24061b2464149c78dee271a60bc57f0b0a15242c4857709b6304c6178c29183230ec6198c45098a14b44e34831892607740ed845d054e086c0148211092e20c460b86c91906369c70a82891bae1d8482c90131c0637246ac84c5009e457c66d4c178b1215dc24984db054e1944108861507fa0fac60b48318b1215dc24984db04221854153865107fa0fac4188c178cce0a5416c85e2938b16bc93348318d923122153cc25138a30bc60982a70422185422e858903b615dc0ee8c3f0ce21b0c6b68219206600a426d8c29009e1a342628c17092e08bc4188c329adb08441538c3f0d8619c430a858907fa0fac2bb82d90926136c3464c3f984a27146108c2f054e0ff41f982ff187e0bac35c8493185e304c2c4857709b630a42628acd0cca2dfa612c9c5184230bc60982a7042216241fe81db07e615dc0ee826704e24ca4612903323ba125c26d8c29182e30cc262851722ca0bfc61f82eb16f92716153858903b615dc0ee88e71b7209cc144932918b235a46ae903323ba125c26d8d61197a35b4262851702a227126dcc8e7054e084430a845d0b120ff40ed83eb0aee077480c8c5900b636e426d90f9010e1d7c7e9884b23c631da8f2cdaf1a7e1ae48f2512f80b644ba80cc8e7054e084430a845d0b120ff40ed83eb0aee07746dc84db2032478e33886c30d1a0b6410c8029045e459280cc02d08ba076c0ee9019043200a402791e300b6021c3b0875f20263f4c4258df71b7a334c262915f092e382a8f1cd691af2358435c84c523c6022a80cc02d203235a46b08d39247a47c680390c6a03300b402d80870ec21d7c8188fd31096353491e8dbc9b73124c153c8ed07fa076c1f581dd18de30dc6f78d71027a09cc8f88e1b203236d481982d91a8e0a9c1638db912dd40668f88e1b00b609cc09e802d098a021c3b0875f20263f4c23485d5101640628f8c05b04e604f48bec02d225f44444254d978512365a884cc591af2359470b8c8ca1f300b40198c60933f267c86f8989061a270286fc309062e26424cfc983133e0c8c4cb505d8c6a417a82cc761206240846e4502f806200b462b502184fe48f280cc4eb1945)) (q (ReplayFast.packedGroup 6 0x4cc04e80450052034c1458d8f21ba11446ff87131bf5034e0538862813b028c63481e108ce026c4288c9d026602c410d8ad70b1215dc26d83fd07d6075c16c856b1dba0a0404e80d2813702c40f0821b15ae028c6d7860518d2084423386710b1215dc26d83fd03b60fac0ee8267052e0a4c6c782d90ad63b7491b9031104e026c014845d0bce3734346862f0d5a40ea04dcedd1b1e0fac0eb83f90086026c665836d10760d3c50480c51309028e05881e104362b5c0ed81dd18aa1d3c133829b0526028c3d48db51a8e20862628039058e184c406c5cb200e11a23d4c5890afe15dc2c286c10f523fe485787e30c5e1d5c6d090fe8f5336ac69f862f0f2b368430391a48e9f20343ca81e108ce192c13082e518aa050434a80b104362b5c12287a91b561d3c317806319ad1ea60ee81db03c2086c3d4802908ce214462a81410b1215dc0588ad709b613140a688708f531e54360821103c216242bb80b104362b5c26d846722ca31540a083fd07d6011416c916b0f5120363ca821103c216242bb80b104362b5c26d846722ca31540a083fd03b60fac0ee845d0052011416c87a91ff21f8c3ab8da119fd1ea602281d7182602723cac21103c216242bb80b104362b5c26d846722ca214462a83fd03b60fac0ee8db5098a00e48b6845d0052011402182d91a8e333c163861310411dc699e802888cf02c40f084670b1215fc277821b03b60774051c45d014600a2233c7710b1215dc05881e104362b5c26d83fd03b60fac0eb81dd08ce1ea46348df71bde1adc711845d239600a4172804505b23b741408da113e22afc3ca80c523ed1ea605881e1043616240ed857f03ba1ea402288e48f5302c40f0877108ce16242bb821b15ae136c1fe83eb07e60b6447380431c46472c1728303116e05043d4811d10191ea66da8d3f1b7a304c8f287a91b4122de45b8c60982736d41408d3e91cf16240ed857f03ba239601488d388ba13ba233c2bd1192119c2b548c9808a4cda233c21b15ae119c0ed81dd0166239422e80290056010c45b8141058e13146a38f5d22c122de62b8c6f18ee313c14086c10c5641cc28b849918d51dc62c480b10afe126c277456b98d20b1c76e44678ad63182002c4c500090d863648666854f33fc13e8d0683c302c41fe83eb07e607740ec82a705b207843b8836105fe388c0968467093637ca233c12f08ce234c62a4467982623221b0c1e1042202c468b82a707d60ff416c8361116e119a472c5890afe15dc2c28c65058e43fa3b8c1e106c20fac1fe82a705b2345c058821111ca22dc3b848e588ce1dc668182eb1a4d119e2c4857f0aee16142758c6521fe374c1638da10d821e5c3f08ff91b56379c56b86c511b107861f583fd054e0b6468b80b10422119c0f0874d0ee237cc44582c711ca36843cb87e111ce3fe49a048e78282011c4738ad691cb328c1748d70911734e41748c8a8ee316242bf9105205a124c27841e19a2e119c0a083f307fa0bf41b083eb054e0b640eb81e1118e222c16380cd017e350469c8c8b11ca0184816810b0ee21e842498d391be641946a341e181622b5c0f04c139306026c55b4ad783b6077422d80470051078668b846702820ff41b083eb054e0b6405882110b12076c0eb857f0aee077426d81e1005202746f988eda20a13d2233c3fd06c20fac15382d91a2e02c4108858903b615fc2bb81dd18ca31646268c5708ba09a427a84670052011c26d8c61220a455c63744679a2e0fcc1fe82fd18b2313409d82e9029a21a21b0c36108ee0fac1fe82a705b2345c05882110b1215dc2338e23116e2b5c26d8df30282075c476809d814602744a48979019a25ba476cdf30282076c0ee88ec95af37cc0a081db03ba011c476c02919fe0b1c473c0d301522192469c2c719fd22de10883eb07fa0a9c16c80b1220a1284816446798b2315c1348467205a22dc2508c6e916f09a42ecd1552439119e0ed81dd08ce318430f8047005217dc8c1868d18ee1b1464144678c7a460c63b910518de1b048b4436187d60ff415382d9042216242bb845b002a179c2fa84db0d1a1ab41b08c6118b24cec31e918318ee44148b48c6e86c30d842fa83eb07fa0a9c16c82110bce16242bb845b09b61a3468b80b107e64a2c233456b858e34fa233c5f50bce1a3422d84770b1215fc0ee81d9025a13bc88286c51be6372426280a911790d862c4847720fd0a9e68b81dd03b640cc2c4857709b602c462a81dd03b608640228029206634340a084c510e202a445e8d0304ea09c46908d070946477468e8cb90a2e246a0f0c45d1a2506361fe83f303ba076409684eb05fd034e0ed81dd116a22dc01440b388ee388a058c0b1185e0a9c6e6805d06c2239c63488ed031a16242bf84ef09e20ccc6b4885103c2099c0598edc8163084447682a7031a16241fe81db07d615fc0ee80b1097e034c473836109de13c488282d92066078423384c51b56144e1998d6088cf319462c83338c7a0cca1b0c1db03ba40bc81990f8866701748e340d3816212fc47682a7031a08442c483fd03b60fac2bf81dd18261314614903305b2144a058c21111da0a9c0c686150b12076c2bb81dd0162034c60f903309b6388c33882358d861a220f0c29510a1001601c850322ea1fdc002876901a1034e15385890afe13bc1f583fd04420b6410888ed054e) (ReplayFast.packedGroup 6 0x1f8c88d9151216e38a46ba8cae98ab34fc3038dbd0c561964624d22510550d4e360804d0286012c024845d054e349462a8d3f198632543038057010e1d841d59031105608a432c83530c5a18ac6e08dc5189236f262ac6c10286012c024845d01020a9c69281d70fc6414425f814f01f20af462b8761075640c441587cf223640ec65d862d22a2315262bc08700ae32223f1c7e30ece022a62acd4d1aaa3544624c6710daa187483a4c3b82860a9c04584f90fe2012c024804d002630a43ab82a7075620ac61d8c49075620ac3b0901308ba0a9c6928d610ee632f436086710c92454481d8d7d0c5a18746c086d50bf9312615383ab1056487261dcd3f1a72181436086310cb11fc6614875708ba13e41538d2503b6077456b8c3b097e13540a18c4918aa021c3b0875f20263f4c8288d3f1ac20864408802900ee1fc262ac1db03ba015402d8029043234e2624c4f9185230ec0a1875708ba2b5c1538c491a4a135425f82a70ec20eac809882b20a248746b04c3b8eae117456b8c2909f20a9c0eb81dd01f6422415e812f18761f3c3cb83ab1893021c622c05b1a0530ee844812f1a4a07740eb80fb05ae0af422e8ad7054e34e4360805b0c6202c40438d4d0ebe0eac7e9882b102240ec61d4c298eae117427c80811a4a00ac0198031005e2b5c84c8c28987713ac3f84c299a7e330c310834f05ae090c1b282a88eaf13e46928e230eae00ac0198031185230be26a8d0c9853075c0ee80fb05ae456c69f4757854e34940eb81dd185e30ec614812f01ea03cc61f82bd05ae1f8c3ab8edc985330ec6148dcc987f12fc8288876987730bc153814318761d8474e4c3b82860a9c692858903ae15fc2bb858503ba404c8188c3b1a1a414425f80fb057a0b5c3e78c2921fd30ee84c8d249867135423a4c2f9a4a19c4153800d009a012c61d8c2f097e038c619901320a236ac43b8d3f02861b044164c3b8096003415382bd01c230cc81887cf19fd30ce61987e72242344a619c1dd03b2017402d80571aca326417c812c985f012c024804d054e075c07c812f185e1d840454c2f854e34948188c2f198647fc69f86ad0c0e08a434683530c3a3702617d03120260a9c69286051852331c6a091510452377c1a4861d01161bb434683ab0daa1ab44158de30c5a40ea3abc7570f9d30a6153932c984b0af407d487789aa36ba3f8c1d703ba325464584d505ae03ea27cc2a7013613e43f8807510ee309462c8d651af2474c6b44c25854e026c3f8807510ee13e4612807300aa02743188c2921f200b40178c6518a630bc63b8c4f263620fc3018c5d21c231ea614c09b00aa027415380870ebe3f4c8c382eb054e18c404e905f1bb5309604d8055013a31bc6b8917d1c3521de04d87f100ea13e404e88771ba631bc6b8802d066521de04e82a710ee255e91287a090ef0a9c6128d250ce2026c02a809d10ee18bc82f847d21f200b43f4861f18d21ecc36091770a0521de15384f90fe2309443b8d25013601cc03a8d6519d242d46f186471192379a43bc09b00e601d402a82e5022a21dc6e98d651852461a43bc09b00aa027422a887718de35c4016863d239d21de04d8055013a02040eb8c331852461c62c8cdf0d8200b44bf887712ae021c15484ad0ebe1d8c0df87ab197a0cc40a991489853026c02a809d0f420eac6148086986731a46b4802d2222461a617cc5318b21fe463f4c25984a30a60168c54984b027404d84f90fe201d469286c51bce30941998d70984b18bc04e82a720bd306631e880a919319c436286aa9073322c8738d4c8fe313e48b647739ae235e488d8d60821332746768c691ad21dcc01680af05d204223b9d12518a913e6243809a854f349413382a70fe208443b9834f013601f413382a70fe21dcc1a7809b042201d43f885890afe13e433882a704ce0fe42c2821110720a3413f8dd31946351c02e81370c420d3c04d8c6f003a003401680af20ea09041b386df22560b94085876f0ec6021241cc28d1b2d0a9e2c4857f107230644648267069e026c00691a90c2a0a9c333868523fa121c2534c1984ce16242bf9165092e13ba1a7c04b069d2326153826726521914464836118912326153932904ce09fc3228d5906c318541b040098012064a3f8c2a718391dce67f82871a410d3e31082d7047d0a9e3b98d0300de0d3c133809b11920a9a3b9c34f04e2341a1a7c267038230641a790dd20a615fc2c4849b0ee50d3e3f8849b069d1fc63f8834e983f051404d4c1984ce01ac0378071069e15fc2c48c1891930b5c4644c19a2ca13e2179c00d0082026a0fdd067223d07e60fc81fb05e50426084875e982f09cc1748383246a41c41244c1387fa0fac0eb81dd01ea03e402582da8fbb1f748eb4ad783b6077410d807d0051239e309803f20d2172a472c58903ae15dc0ee80f901e6013426c48b781fe13c23a5c26d010d177602881808213084c3b68fd3049a092408485dd030a1d2a438c2e9133120ee2d782028f53180413d86588da71b4c6d7474f9bee212c6b4456b9f96110a233c07d23950d3e69082751a050846139828d1ae107862c4857f09e9034e88a882281630bac886884a814714ac827409d81363154099813d191201ac60e409b816208440f084670146026c6f7829b22c9026e05881e10436028c634846703b6077404d8851193a)))) (q (q (q (ReplayFast.packedGroup 6 0x1a43d145d7807e20321fccdaf027632521a9cedd0276322a0f0c03f0c26172a0e7c1d703ba03cc084c68501e902ce08480b31a250426084875706a60a9c22e8ad70926121c0e7818d025e3114686845d15ae07740ed80290432078401980870ebe3f4c42584eb07f107860f08d60839f11743ab8ad7039e016c02b8c8c839f11743ab8ad70fe207740ed8487005208645a0810906a6124c15381cf0bae32546b08d3f0062021c241875f1fa644cc8a7863b1b89175e10c8353092611743ab8ad7054e00cc04387610ebe404c7e981e10bae12fc8eb84691116489a2ebc2a70eae117456b8353092608640f08033010e1d7c7e9864303ae077407d82bd11ce120c445824d049218ec1bc870d1aa907860eb81dd1a7207843b988e6839f1fc41fc81cf1b5e1d3c019911087f3075c0ee8d4d1b7a00c44738087057a1d8407d901323b1073e0eb81dd0d72073c15e80fb097e078442591c30f3d078669c8d61006208f48eb41cf816234e44738d60821302cc3ab8d2506a60a9c2c4857f0136027408481cf07f201dc0f0907711d90fe615380b30136027402a8d2506a6319401680870ebe3f4c8b680751aca212c4088dda83c30a9c3ab80b30136027408481cf00aa00741a9808107fa0fcc56b807b00ee124c17e814b21f2021c3b081e107f231646298c4d182e31721fcc3f907e60e8c0ec85d71ac2337c6468453098a02bc4378967243226ca2ebc7dd0bae33943a68c8483c3349414f916503c11f766c38c910e9b131443845d787e60fe41d78383182e0e8c64a84c51365042602a801d1b9a2b5c03d80770211073e81684bf0136015404e80b306a60a9c692849318ca00b404387630f66073c31f89491bcd073e2eb8dda81671d5c1a981db03ae02cc016802f039e43e48178c4f093a47746358c5d03020dac3918c7a839f34941a98757016600c40198615039e30cc69f41cf9a4a1d5c059803303ae077416b8c2f01f502ce0e780b28a270a541a741cf8e9a11dc69283530c2a0a9c2bf86710d861a2434584bf09aa0af416b80e9039e1a4c6128513028635a43ee88768a2701744738512984b07740ec82f900ea04b23f8c1430fe1073e02e8edd1a7e050c0e74839803a42023a6c4771a4a0d4c04d874d102319c4361863f10211d3602e82a7013a021c3af90551fa634941a98615184a1d34322905f0baa18d463b922910720a5433386c91c611d3623b91090e9a48aa612c05d013a021c3af8fd3013601d4693884b1a0520462c4857f10221aaa4a4c5890afe2324408c12909e11dce25f8c248eaf1d5c71183530ee619143ab8d250b1215fc40882f909e11dce3b98757001a026c025804d005634941a982a707fa075c1f98d611a72359402e8e230c7e20446b482fd023a050c04388e70ec20af480991d901f11dce02d8757005634941a982a71c4618fc40882e50ee61e8c6f18dcd0c76050c8e747a38c7a1e8a3b9cd25054e1d5c1a98e230c7e004c30a80150ce217f4006809b0092013401586d50ee6050c68b477380b6021c19987611b56331c9958dde8eaf003404d83530eae125c02d864300960124026802b002600546928615054e1dcc4a48cbb1996050c04388e70ec21d7c15e90131fa6475c42584bf220a334a4a4c05b009600ac1538d25223e1d843af90131fa6212c4a481431852485c2348d451c1612fc47382bd220930a602582a71a4a1754309824d1a9a0b9440849499dba47ac6f548118ce21b0c355477380b60a9c6928cc31a7e36bc0a1911f225e48443af8dbd1b823f4c33885fd0daa371431d880b09d632523abcd0306a6190c006809b0096012402682a71a4a125c3b981430eae0a641b08e028ee70d4c006809b0096340c24b804d00560a9c3b988111852022c3b09013206225246c391eb1a792526006809b009a012402583eb07f20db40158d25129234fc8a8915f1aa212fc6ac86c9248525261538d251292484c8ea82bd1b82372461dc6c9217930a66d98d451b26271e30992309293184c8de4811801a0a9c69283fd03ae0fcc14c89c721fa119c181918112f625240b683c912e51dce006809b009232e23abcdaf19963b746c791a31bd51b4e10c804b00510d4e1a98d208c5b404c8f780fa89f3187c0268c3286a713e469281d703ba0d4c316802b006600c443b80fb05ae3b72316c3530eae13e431686d3187611743b946d389f21d5c1a9862d08ba1b4c3b9cad7009a36ba369c75706a618b440882a703b6077436990331dba37dc6b486070fc51b4e6b086d300b6325409b80870e9a1dca408c2a700aa01f4408462d86a61d5c153862d18520154408c077102235a2614c62d06a61d5c6148c3b9ad2016c15384eb1023327409b9111102130a6316860508c60d4c3ab82a70da61d34614805724661dce3af83ab1fa620ac8c38772985332346fb87e380b620ba369c18d1bee04bc31586b71ad2016c369462d86a61d5c27c862d185204bc22e8ad700960a9c69281d70fc6209c8099031187e03e415e87cf1db930a627587f1826e3272316c2a70eae117456b84f9009631241a980811a4a075c3168761202640c461f87e309d63b743e782bd241518b662480870c5a13ac3f1d11b1bed18b602b8c9c86a71d5c27c82a718521fc40268049009630ec0a186c106a613ac62a86051892446c81d8d4d19a618b49188e2d1b3a) (ReplayFast.packedGroup 6 0x67c6f987a29bef3da473782831e9d361e2dd820b1b0e3f326f9c3a70c9e098403a82069b9b10b46e64dd79a7e2fd41e98dd69bdf010416c4deb8de61cea6f1c073016d375e6eb8d3f17ea3fd46f14de785660bf47ff80ff0d2a372441d4de396160c445c74ddb80de438a6ebcd3f17ea47ec6eb8ab31a7e2fd45ef8ddb0e7e1be44e280ff02062e3c6efc4350d4a407a6edcd3f089e2fd26ebcd3f17ea10dc7e04d3f888234fa6e9c32d1821373634b8ccb1b933f1c3dd4dc58566369a648c6831921369e21e8da69b8303ac16c4dafa51a36ba6dec079225936e6078859f226936d62bc85469b67097c80d825d00f2152a6d7d01b25aa13ca6d5c7431a6d15a62b487369b4f1a948124d9d8de62d026cbc1271f9935c634a8d709b171be496142ef85de1cd269fcd3f1b15364e91184ee9a7f34fc1ea8327161534fe69f8743083605ec78583c307722c2c9508bde9b1f08b416e4d3f9a7e362e1908b569a7f1d0c69a8a4f08160c545c78d8b1a7e2f7a6c5c42507721be422187d11f8a4a245a08c0d041e2aca6c3c197024d16262c485469b03120c2534d7d84660db26bcc17d06d935d6205874e9ae303fc8764d6d80d601cc0e24d698372082a65dccbb10bd35963a186ce9ac3120c2794d5da1fa152a6acc48b0a9535565a08d519f8e08026a6cb41247e08026a3c5bb0d4a04ac8764d458f7640ac41d420f8342083a6a0cd351a7f34dc3c14d3d8b1a3f62665c5af19950f8645c8cba85c706741714127824e3a92177c3e105de0e3a69cc42d0405349609490be9a43076c19f8fda9a3b157c0e541258aa2072a08fc125023d345e11b908a9a27426c006870e85c31b9c1b7423988321a0c11c82e09a1b01e41304d078dce0dc2681c17702fe00a264cc665193133ee0cf820e997b199465e4ced8c4a1b9a08fc11f005133a60ba802899cb0dbc1b8804f047d19d625d867499bf10647ed8ff1068217f2472c77d1f92080a2c4c58109dd15de17f8cd70605137e2bb858911ca137a07bc1f301ee07d266ec04b213d336e03a90dc99af01d487140f7809203da669c3410805333e22d845d0949332e081820283fb062c0fe4ca7994e0dd2469c45f11a51b6636c85fc998f01bc12e4cc3864e0cb45844cbd84a602ac15444b9856e12e265dc7d7088532e60c585ad04011e7e20c822d0f3e0dd2657cc3f047e01142574ca787ee0b82651c69d0d4217f264ec41b03e532660558c95845a0aaa27ac5b709e9324620c82390d470acc16d469f8d3e1a8c2fe4c8d84fe48a2645c87b254d305e139912e8f53016c60b45658c621ea2182c5650609233602d88cc9913163c95d4c8585024882641c03f233531fe31791c498f70a548e6483f80b620fa63bc42f253920362d2880c98df0c5486f4831806220c212ac09504a9020e0178082844f04cc1134c6b88364a02634c41924fd20b6143882c98cb01f48c04c61806e431a62ec03d233d0756030914e82af07540ab4755842e1d5219dc21706750ac610a82b0896b115c25a4c1f8822307a5a0c5af168123b621588ec98b300fc8eb48c98c8e232262bc03d22a1315630d920c85a7012c1694c5384ea4192627c4371ed53136359863505da19a434d4c459f061c4c38d87191f01083e2dd820e8da7188436943538c460d4a56bc45d15ad30fe029919098670a8491d4c2f80a64282614c437260930962c884fb0b85307e2cc9316983b16642218fe9262d2d0621887369293094c75048ed8b56495245cc5af1f923f1410083870e6d1d3e2cc874e841f10f4095820e9117169c2e0487b81ca4b3a43bc5a50b261702438d047040121be1f282da90d716ec431c11b1f9920462e0903f0e6d20362a98fe08fe310e476747a3833e10ec1d1479f87ee0f9c11682da8ee70bfc18180b524e11d363a684f48ee3167c0fa47578eba080a3a7c0c503cd1d3684d807709dd1b4e02582d704850e5630e8cc087270e541ef839287f3016c8c342d58c420b5411f435380a211d2179c1db03ba1b4a153c53d0e15093630e90d6831b418c12640b38166063460e41cf87ae0a8a0c6c18d039e01ac60f41cf831a0a9c04982f30b12076c2bf81dd01521dc41f9821b262a22e468182e91911063617982a71a4a076c0eb81dd012e026c84480f30f3e12fc26a82bd031a086c014845d0eae1e8c14d835310c5063617981dd03ae025c04d80f3057a349484484d5097e1e7c15381d9039e426c0c682e50e9a175c3a741cf812e026c1798d250f3e422426a81dd03ae03cc15e84bf054e0ff40ed83f305fa0d4c0e7888b10d221ac01441cf854e3494179809701361e7c84484bf09aa07740eb80f3057a0d4c0e781db0ee6175c22e849b1b6a36bc01486c110f10d4e1fc85d706a51dce0ee81d701e60af484484bf054e175c3b94757a11234940ee81d701e60af425f879f039e0a9c3ab8d471b6a175e30985d68fbb03a434447a38b1215fc60f8c2509dd1e7e0eb81dd05ae03ca3b9cdab1ac23ed464a475783ae077407a84bf01e60af42c481db0afe15dc2c281d90eae00a43b986050bae43fc76e862f238a1b04412887b06a6426c8a991f309dd1dce2c4857f03b236ac6d78d3f0c5e1b04303865910f620941fc91532136358417c84ee8eaf076410d916d21360b943a686070bae1d3e6d5870d1ac11d362c4857f0aee161487f8d390e1b)) (q (ReplayFast.packedGroup 6 0x2592912d22b244a490c55e522b96222b2c18e8996a44f48ac91352b58bda178437352a784320b8610f82e0a5431a146dc529d8cc211d2948c55915594a06187898092bf257c9408315064e29524afc95f12ca0c3c4ad528194f20c4452d477181ce1dc2170c5fb0bd20b82533d28114ce0c544ae528186120c844af527f8b52108c3ab52778ab225a2938ca5b14da0c744b252678ad6080a932c42d0d31495652d83bb1521493e1dc8a6a884f109c93c5243860e0c2c4bb523f8ab2263291ec5910b1e2ff291dc559154548de0728150a46715c40b052318b52108c97a5227a44e260c18d8970a4570c8418a8327156d48a620489929a0f40b4683522786120c3c4b7522586220c1c4c44d459f8a3f2415984391a89488608d93068033006400681808ddb17e42f386eca43b02940a7521b887621aa90ccc112432486c93e8313171d486e90c8c11063e2d5a90cd24b1615485642c8d8aa4270f342274eaba0b618fc75551eb8dca47aa431c5bb086e218a8f9c33923e54846375924103dd138e1fc907109c5483631286e88dbb1b745e04839803620e42fe520b81d6480e0bc81eea403007c00c812c8db33f9436c858a907320e4011812ca3ff13ac252439188520e428bbc40f0b2e493a076c59f02f203b2714c19922ed330e0c5916a96ab0ecc21792768ad32d542b48cc296ab2d542b4927d1c51374e20791a4999710bc6654b5596aa15a66e991fe81db03b40f842ef9f8a15a4177407f891e01fa810c127204200a2268c64d09a147fe9258bf4a3ef1a3c7a151f3855e10343d24d5581fe13ca4a4c43904a610c42d789491aaa0e928b3c41722cd47c60b68ebea3df188434451eb881e1ee4895401b8042006c09647298df6155439446dd8dca30221a3c6dd0a1a0d1a89dc3b122492f2e5e5913b174d2f2e1df83b51795450612984391bcd0d5e19c8356a13315bc8a04ea384a610e47ff4e75884a426271ece750282050c71e4e759d4604f473a51e59caa050c79251e3826e39523dac01f002203d21aac7b506a9065639f927c8323101c8df4007832a001c0c851e1890612b2152c21904360a923dcc16d0f71476602080f4a3af178435551cd882a3fce21b8ff2a3970d0c1d351c7886e470e20a844ca37f10948be51bd8fa246d67e29288a34b1be48d248458c7a21128d2c42b076a0ce40e985af168227143e6885b01fe0ab43e0929105f9467e07f89c4a3372164944435982da1b941ac51958c8617f289dc3b91735434e024913b21a51b5636a930b0e1146465ab83251821451621c8253079646443c6885d16821eec3798695228946461e584310b5e20ec10080ff0306461e3f883f71291460635292eaa25f10e4897517d877e110a8bbc343129143ce0cf90f2a2d710ac380909111d944ce3109132a2d3095c17e516185663fbc16d91518096453e30d8240a2933f2441d5133808a0902897cfc91f8a35341fb8d448d9b1a94366512b881e165c0b681e4a24b10842214d458862351265cc4291971444e3bf81e48f17014c8ca4391831616b41c8878b0401444630b86e88f731ee41ac5007809646d2714ce29200e2b3a886c021002603d2884c04b00920db2748c0f91d212f6637c8bd8a1ff1ef43e850f98cca0aaa876c023002a03ca6bcc2331af1439e2d78431040122e621888b8907710c441d50d78cb612142544d3f8836435a25dc4bb1a7e2fd2872c4832259438683b804506d912ee1e984baa1bf35343e850d782f6411c96750c78c2e1b9c2f68666897712ec85fc413210542f635290ec9cdf09e473750b7890636d62db8db49fb704ac7ed50b58d2a03fc18050a1a5a60c023e2c7c51099426665d8738a1130ae49685081843a086c17f507f8f7610c42d79264a0ef0db4816823ea0d31a543dd5065a03201e417e438b885616bc5a0838b0401334e3978cd296ab2d54561832516112d5618e832b16a9406680c83028d9f199436750638daa3ff43735059901214ca6bec41b02fe35f26cbc5bb1fca365a829c371205a415a823d02d242a0db2817c695231935362d784311f923f146a6502d86da18941b84c6b8de6153a225cc6b07de112a3decfc516810bbe2138fc50f7a0bbc3e3502b85460aac32290269f97426c006909e9cd7130c62c4e638c9a1c2272bc5bb1fa9375e37d85090aaa062c29a475b8eb621723a8c751011112ee5c7830b1bae2d5a15dc4371f7d02e62c380b909760aea142ce631cae0a147354dff9bfe3f2c7244fe99fd2110a812c6fb0a1221c62d688709987330c578832b17e540860ce90cca0331aa487182fca023068c95a4d8b884e362a752c41906ba3a926e0c419046e37026f7c419046e37ba6aac6f3030635526f9c6411be61c22803c31106562e322bdc57b1fc3036c05d4fdb8d4a0c027e5c28d04e63d927c1c12721993e0637b89c48ea71a1436646758cfe19d42fe42b185621d4a7b5c4b71c353d7639f844e9aa310c42d78d510f752f6637b8bd89d9f1a9439f4de78862379a757c33d07453a9616884028213042416c4e9d883205fc07581ee9c63049c1034e2d984e0a2c61c4e2986320c445844e23816e426c16f4e1b890616dc2774e1582863aba2c4c5b70b11384642c88ec9c1719043844e038b5a10c4476818b1aa137fe6ff827904ee393a6ffceef051e391a6fdc42f251137ce2f286668f47) (ReplayFast.packedGroup 6 0x392a4a9c95312c638fc2d492fe939b16f46dc89cc9093108c42449cd8b7a27343a14e3fa3da3ecc60f917e939b273471f82a90172104c224881909e538fe2de8e3f0e85392e6ff8f489c7f27342438551017247ec85f84f32132119c7ec8dff24be188c7a44d39820634e24e6c4870172125c4e64e15887e100a6dcc3d30e85273636384f2903716dc2a34487a6a207b440d8e690826211c2568483090e3d1a40dc0b90d8e13cc31189cd1c9a206c78f47878f0e170a6cbc6510bf9259e2d4877d0efe3f2440b82030276170a33ad0290a89188e7258e151c7d14862fe82b70ce9141e2d3917888c72b1c190898086bb12f427841ed8b7602e42de8fcd086e1d0a05cc623083202e435286c70d8a03fc73481ed1e560f4c8fd8449232610dc05e8e2300e6070c0e581630aa2169c4b341ed883213ac6dc81ed08920fc49a782da83db36e491e81d7083213b427584e7088a0f141e8835d1d3a488c16d82dd07fe415c6cb8e8702c607b42c58507095a12a42a884630a41399e134827f1ccd148677085a70b8220542908816a0af423c2544fcb84324cfa6cbce9d03ae10641ae82db05ba3a1c1ff821d02ee07b46cb4d1788320b6c68b82de8c474d4405c84ed09ce1a9436386c501fe39a420991fb0892488c1f783f3086e0aa46ff800f20ee058c9a986231e563f2c99a93252491188e999859f187e0dbc3119056a6a7344c99289808a434bc43ff852114b94d461e98e68a69f47f4254534d884a410a9a5d30f14b14d262be858709dd4d1e4b689d51c0626ea9a2c5b711a5258e987896292a7164c2c88952a3db4c3c4c34c1d88223072716ce2d05120a346cc435d88320d741b28c9d03de15d48f653439a0607ca230c4610bf217bc384854ea683102c0f3533f843a0b6a99ec77f0fa64c2e2128442a4e325c46fd897c9ea349c498583271ea14c2e985895aa677188434853378cee02ca877c50d21dd283699b8a0d062a281a99bc3210616286a99ac5a70b82205440b8fc90efe4cd441d81e50822294a99ac83b13b549262ac897a9d5f069c7574ce58dce33928bfd30f136542ee30e90bb0d213b5e2d385c29ad3163c9874ca78b1e2fba272c6fb1dad02e605c86650d9603fc2729093095212b42a88e6907a20aac8fe84b709aa13bc2dd8fd91e563efc992841f0d3225b2272c0b90cca13947344819886610d480d44e587a20aa420991fb25ae406a137c053194d02e627280b904de206425486cb22fe456a40cce6904de106405c84e521261b2440c82bb1f7e0fc4222843505be388c05a80f500e612dc26c849d03952aa62ab85591551259e2e08815102e3f243bf883b03c64c3c4f1491b8b22163c48d48a38d324c3c451426f817213942de881912ce12a42568c3f0aa23cac3a18d690c3e47ec23a84b71c360f4c7df843525aa09ba6b4c6cb12cf02e440c909f09ca424c07f86c90cc244d423a84a70aa24c947348fbf086e169c7958966917741dc0e1833f0361206627290931fb1204645a8321117502e6272800d0172106411b8811095212b4026805105b20fdc1f880b706da16ec6b44811817208dc20c84e51022195436482dd05b6012402683f71d0e129c1b686e10aa20ebc40c4fb3a61e253a40ccf2b0b4e170492488188be70bac136870c8173139405c84a908e211cc02880531cd24ba42f986e707a60dca05cc5bd09ca196c33080b9259a1d0a4b3c5c1102a205c7e4877f1076259a05cc013002a003c0ec85bb09de3ecc2fe83410e86104c21b80b89023424c0bf8c9c84df09bc4088f49a61e25d2408c5a70b8220547e2881126022b1a408c9f31bf627fa3a6c5a71021139627484e51cd2104c1e98f490d92211c7df8437086a1d3499290fd1bfe26027a4c41307a64a9c241807708ba1b2c24b83d308260734423922b1e8d3ca62c9858f12a939a62de87429037124c40d80331e19206e35686c909263ca478684c30c16206a72dcf491cd209a472d4f4984fe09cc7a453338b3e1362998c4310d314cb671c88d4a657060c72c496792ce257277dc2191df5259e4a38c1f12cd4c9e471830b11a14bce979886906122192979c321062a231a071c0e30051497e2c98a04a4ab17a42fb8690a35b188491c50ef867e46b20ffc5a925e607fa725c1370276392a86bc5930b22290a7a8c95d063649c27a5c5911395003e007800d02593d1e0e681cb02ea06c2795c5930b1e292a782c557149933a60248ce89df7086c1514eeb8cca0aac15491fd21ae409a76fc77f183d3a1e20c925e9ce343bc2774e5d9e563bb476f8f1504d2460a724d25507860ee452c4c179dd639247828efb0066305a71cc40b0812285a098c1351d0e04c47254135826a04e471c47878f0e080272cc5a925e60802143c5a50b810a160e28365039509be72e8e711cb209bc14382849ce3397414782790509396672c827b1e8d397672e8e7104d60a0c1424e719eca09b47384e5d9ea23d2c13b8e5ca45705f40ba8126994f10640268051194d299e533922aa64b4c94743813d1c954c960a081431c714c8e2ab855917d54c860ba817d1a494c7e19f817502c14c760d0855f0a8d4c5e03980751d5d4c2e1908a52a5eb2664184898aa5a7164455352278812236a912d22724494b0e2c88be89de70bb41748ef2a5771f2c2e149cd89062732921c55913a148ae5368a790616))) (q (q (ReplayFast.packedGroup 6 0x314c650863900ca46dc4258c931b3e365423f84eb1b1918e6397857d0b06338c6438cf10c7233f465a8ceb0a8e01a4388884b0c8e33da65ac7310b0e10042be85750432117432684d10c1218843128ce719ea33e42328cee8c7333c41c286391b9532866508cb49b97092c67582eb09d633da65ac4991f1a33aa650c631236e12647c68d8c903b0a4c682448184ce0a4c14e88c9104e404c24086290c6242e46e5448184ce0a7492d8fd30e5e20746508c53049e0de465a84810c9a15062a18710890341541338fd31096093c1bc917f0e5e120438886471f1a3772240c5250a8212043928dd0a2ff1cbc6cf86470e2214942a184811b1932d6133925b1fa6212c14e8cb51926367c27591531b1932d6133925b1fa6212c82a808d196a38bc2758f8d1bc9328640e829324b64154650847d1acd3286149829d1abe099c4648827202632848be50b985261174398872f043218242fe8d630c4a35fc62b81b3197d328622e87310b0e10042be85750432193424c84d10c1235bc31086251ac635ac6bb84651afd207613382a105260a7492d88c9104e404c7e987310b0e1cbc200857d0aea0864000881d22fe117432684990a86134430487110c4a0de46508d6f1ac642e46bf4ca198a6092c175925f1942325c85c8cb0a4bf47fc694517f8526497a40ec293053a20748bf917d00d2499638d8de4a4bf34540348d04a2ff36340348d5e903b0a4c14e917f0932207424c926524be3692932c499070a1c94709517f85260a7492d8fd324ca45fc6298cb50e36324a932c29304ce496c7e9926504963412932c29324ca360c17584eb1c5d499614e849924bf1c6c38c8d94a4b7209414e82930542099c4648d228c131cc4397821908b6189c2fe44658c1214542618464a2af0ba42758ca491931cc42c384010afa15d410c88c908ba47a431384d122ad47a68f48d5f1b1218c48f6d03b0d8236428f4c45d0e62161c39784010afa15d410c91e909a217f432491ed0e36371a8f6d11b0e3638ba8f4c6210c4a47a431887211afd47a641191438e42389a464d14323d2372c46482e523da359c6b1860518fe35aa8f6c70d1b5a40ec3608dce9193372c4648d8d1b12181463f8d909b9718bc3188d6691931cc441191ed0c8e1aac356903b1b7623246e551ed8e36371c6f2860518fe38028f4c7310e5e086422d86270bfa191c8ab517f9abe45f638d8d82a2af455c39287191b49455e8ab849f1b29455e24f871b1c25450e8a18d8d1bba446c3928dad093e37428a1d1431b3e455c6df849f0e4a38328abc60518fe37e28a1d11b2286460c6b15143a306357c392849f1add44966b78c531941446630286031b8543ce16485ca831b018413a82e903193a561648e94a1e3276433c89caa1df105c0f7509980ce14c424050898986182c23e800108d10636318818ca0fb15642c7888aa0871a5c821500787724492730c5b5086e082a6fbc367200d1d96019828f0c5e1d9481d47938f2647523cdc6b9016109ae6fb827704d63982197c06905d6212c3cd832ea0ef0de47e990cea0af00b413991188e9700c43a5505380b609cc04350478c7a41f2446c2a1069d13262648039111908ae01f822a84c301bc1305041a1aa0802814c415108d3fa621892889fcb101c8be4fb38b4a155c2e04f49881e07927a3c07510cd14de37b85369e3f10bc3a64eeb879a43ca6ebc5ad1bad112e1e9844a997b0f3c65e4b0f80622c3a743c27522ad25ee205897a83fb10a40fe4e29879e38a2738c123211139361fe80b30cee0fac16f41f983a607e2725c03f23d11dce84087729bff16bc9784db98b564a923e6c42b0f99341e20e928499cb114c87844cf80d2133a64ac42524b52d962158b648bdb102c2f64c17902e222a4e6c11b029d254e2d390410b8116862db8e7089db4c3c51b43f38b2622620f6c41103cd02e60f686c70b7a254c05c83d50552488c8fd8742817316f46dc895303da13b427380b90222045c36285bd139a1d0c20c8fcb10f63efc8c983ef07e60fd407485a11fca33a482949cd92a602e408881170b7a1d0c2098fbf02a20fbc884904702ea4a9c01485f90bce33924bdc4111679254e0a780b89177086c8a148a38ab227a20f6c5bd03da1d0a2f6cfe903cd121e0ba90ee83db02e420983d310c605448fd814f016a045c0f681cd1e8e4a9c9a28ce883db104c05c815107a611241f79109029e045c1f880b523f6218c96681ed24d64a9c24390270abe17b436484d5055212a445d845d19d117b625b86cb093a125c84984d883db104c05c815107a611241f79109029e045c8fd92cd03da05ec43d8eeb20ed07b62a88413017205441e9844907de44240a78117083e02d48fd8863025e435c0f680fa8a7f28dc37d8a4c890f4a9c2f685ef19d2341a0f6d2a7221203fc05a88a319d240b4683836d08ea17b41168cd70d324d2c60b828904e2391a05cc5bd0e86254c0bd89cd0d4a1b1c24381ed01720f4c7ec91fb038641bc80d853f1bfe0aa431185a712ea256c4bd897d24e220246eb4953939a1a8435286c70d2a121c2a881ed017216f44a98c950b6e1a4c3a18f2b091e0f4c8fd90271bfe0aa49a58e3f8b52170440a8fc50f7532562de874303da47ec9a380b90c45258e081926492a716f43a189cd0d4a1b1c24381ed017247ec86b83d30aa2188c4a98c95251a) (ReplayFast.packedGroup 6 0x32846e146af8cd21abc33e47ed8e26310a3cccc4118460ffc1fa82ff04ea1e623f5c2190c3632d23ccc2eb159101a6397864d0f310186030806905220a5410c865d0c4a348c69587211a111dee3278d8d24ca3752030c0611a291d9601991628cbb1cc4397845d1b2d177e8a18d9a8a7b36246db87211b8512060a18502846713dc33d406184660184034829518720a44613872f09021c843738c42890301a414a8061046630e41488c270c4a1fb2119c23300d20a5469142cda2020222119c0690466182432782cd0e421c6c40e8e32859b01a411986090c9e0a4432e8da4846718bc02e80690522099c16684811b12368c2ef8233045a47b401988271056404c1d59051010e12fc097813d026e317c3878c9289030b3403482910a7a1b8c02e87650d5a120471a46e38e5e33b22efc72f241914f61668dc30c5e0174133847d0fde1f243b3882b0112487c411802f18c636ec662838786d61b4a166c06905220b343908d88859b099c03482910c5e0174166862f20761c843568386854f0a9c6b78ca11afe0b9c3898d8285cf1cbc17342a788ba1cc42c384010afa15d410c87191b06134431282a6873f15f422d82190c4e15d43988587080213446c18ca10e2635fa153c71f1afd01a60348d04849735ac6508d7f0c0631fc0a18c4883ab1cbc73140698a7a20947e9806100d2092c0ea82671942310c389871f188e30d41538379073e42b460d42a78e5e0a9c7fb8c2d2342310229ec06100d2092c0ea863104ce14f46508c430c06196229ec6c118610b9e326853d0e0d092e0ea82e70496016c3f544b38f924482125c2e71fa620943d083ab0f3a404c0ea863100d2099c39785df0966092c337c62708b61cc42c384010afa15d410c865f0c06378470784d10e3238ca259cca10965177e1738fd3104a0754318806904ce086465085df08b6189c32f86030922378232fd1c50e62161c200857d0aea373c6fe84d11001177e0348ca105ce3f4c41287a107561e7480981d504ce12ce88c86310cb212cc3608db0896718c432c805b0066414404384ff1b9e20bc09b8df909d6327a173c0690e5e092c69581d50ef6016c173882b0756099c4258631049e0de438991f50bbd0b9e88c826700b6212c318824f06f2197c32c86c11bfa1c4c2ef803308a60fe418c82e704ce016c4258631049e084c82987610756404c82884b321b5177e3978dc71fee36fa259c6e30bbe12cc337921499431cbc125477b80b60754318806904ce212c6508df90d82050c3bd836706ca38ac66a8603005e338e32c911520a51dee02d884b0c4e116c318824f06f21cc42c384010afa15d410c877b1c5e13446ee808b19c31d7c82a90e9208d1dee02d884b0e5e1c4c3bd4ca183aa1824133805b00d21cbc3238ca10fca415c6708ce30cbe1c4c6738cef0da6483463e4cef8e5e48347134ce78c4e1cc41b3822d1c4e31f426a869099c70754034805b22623282670d22d1c01328630486470c921cbc6f28713049637823bdd20d1c55197e35e856484970d9c90641d580d20a7c691408d857a182402d86491c3a023463882d71c3237c435981430161023630486491c3a0af402d813d01621ae46f840699942348c32f82190c3632d40348d0903aa18240468dad0066099c397824b0e0e069c3844383968216bc963424b9ace016c6f290850f420eac04381431b9d0236046824b04ce43ec33284811b09092e1338d830cca092c8c18e2e811b099c39783ed07ea1c1c384852506f2023433283831b0902367fd904680d332846848061043230e430d8cb5185a1dec611863d00d2099c1ff83f507f6190431f83a5188e0bfc620808d070a0bac3d086390f9246e23bdccb5185a308c6708c470c7a01a4133872f0e0e1dec3844ce1985a308c13390fa996b1cc4397845d2329328603086550551321e3988587080215f42ba8dc71b5a11742684905805a00bc62848c98e4237f240ec6270ff31cbc37347ed8e42310a388c6090c4e116c3988587080215f42ba821909a2192438d8e2f0d5e3cea32ec713256a368a1c3c4811b510a76016813f010d092e39886ab05ca1c320eac3fb07ea0e8c03082670afa160c154824b053a18a432e863f0c86153c0ea84811c6d075672083f507f60e8c0ea838707fe0fd417f8d671bba0e14388438787fe0fd417f87ed19c235ec1c385310c721a5c5ed47ed811a0e143d087c9213233dc388c2eb0c731bdc5b541d587fe0fd417f83fb0746357c6718d8d1b3e0e3429881d4853b08641fd83f507460184154861b04961cc439785fd055211741fd83f50746099c332829d090236142be858308ba153c71b83850a831bdc482448187da0fd41c1c4490e810a766af8ce31b1a1fe46d2424b8e5e382a124c5470e1507561758b6a80cb380438d8d9080c30a8424080651baa1264030406589020a8492d829322a635ca030c4810542099c92d8fd3053a36641498d7300ca33cc397824b194a0ba403081d50492023431483790a823882125c2a105260a74240849508ba099c92d8fd31b3235cc39883ff0b0e10042be83f50aea086427582ff1c3a18dc175824b07060e142688e20870738746db8e070c42189470c8e1f0a2a1acc3658b8480cb01943f683831096375412491571c39120692d90551fa60a74149826707ea0fec4648827202612041d1881d0c62)) (q (ReplayFast.packedGroup 6 0x208c03083ff07ea08640348dbb0d62188434a865d098e0bfc6b182eb159901a640087eb08ba1194411872f043200cc0348e190c4232d411e867f19ee197431486491ae63874127c2eb0cf901a62328033010220043f584af1046181482887db20263f4c41384c700d232d441b86ad18e501a6263880108ca176c6bb863100b6093c1bc86f900d23cea2edc8010432197431285da898f20043f5845d08ca208c3978219051a09cc70c8d73196a08f4328867e88cb019441180030432119430d87eb1b5a131c3578dd909864d24398872f0c7e17f448f86c71bd11abe00187eb104632d43648de8898f000c23287eb00ca208c35686bf196a3762232c0031a2a019441180610432119426386af187a30ac1a78621196a20dc60a865d0d5a18ac3f08c22906f1174032882300c21cc43978219069e188465a865d0bfa1ab4314864918f235ec3f0c275215d1ac622e87310e5e08646dd8dbf0c4219242fe46af89321174411872f04321b8c357871f0e32389c7198cb5047a193433f46af88ba1cc42c384010afa15d410c8e091c1e188438984d11c25131e232845d00ca208c030873107fe1cbc1fa82191c3236dc61c834f0c4231c432e85fd098a35cc32481411c3a0bfc17580a71331119626386af1a46343c24c84650d62086432e86251a551ac6232806509861aec33b88230d621b2c6258e0c8d631ac428a8d1e8d63018423386a517f5119603284c30d7619dc22e882300c21cc439782190d6219242fe862508ca35fc24c871f1add119613a863109861aec30086590932209c412882920263f4c3d984eb224a1194281813b19611ac66bd86cb04ea2be2357c4c708ba1cc439782191872310432485fd0c4a310c173c7130e3e311c1738c34898f01942638c2b098630e435886950cee208c03083ff07ea2b243658b7f15f220dc17f8e2d00ee437465087ed188d131e03286b10d2a19dc22e882300c20fb42ba8219008a01c457b86010d96131c26184c9093220dc3f086af18da189438f8c7c906f2be434a83ff07ea0c0c2338b7f05da323a263c60100e21ac434a845d07fe0fb41fa8575098e1f841818c9708ce06346b147e1828a02d4845802902e607ca263c67707fe0fb416f8c63098e0b2c5a146af8006086411a804500c208fc15e857d08ba08642ba87310b0e1004268860100ca130c35788370fc23fe464087190932306a57bc0650d6219dc6db84c31b6e1a5441186cb0932381c57b86251c3e312e28a8bfa95ef208c34a806107ea086432e8caf1ae63ffc1758b7e87f30bac1fc4ac985ca0bac2338c229003000c68a47f7a0ce414a33ec273027a016c8e745db9c4e1c4c1738f3a89ef09d468242359002321a032c0031b9e1fac6f882350006373c3f58df108ba1cc42c384010afa15d410c862509a23284032423d8e624cea11acdfd0e261c7c70082e71bd9000e68c8d0f047a208c03087310e5e086466684f70c3618fc2fe80152352090411a905b002a0ffc1f685750d5a1b1c16f867d0986000c65b88511592176c625467d802a15d463a88511aee09cc61e85db828a3f6484542358e6208d227bcccd047a11dc0308ca518a221446b9827304e230e457b8d988007182c031813b0a0642cc3fb87f5000613dc80990550eda422408585db060e19f2652cccd08ee161c2be84f1047a11dc0308851194a0a341458c2315ee357a652c2750479323e6528275191d32d639891ee98eb11dc628c5871d512bde0e084a4847b08f468748bf80c6448245ec8011b8d1fe631f9348847b208c030823d196a22f430d8c5100c21fe463a48bd847a314401e882300c222f431288bf15ee31d66788dfc95ef458c8018cd4917f37c470f84c30a3a2bda45ec23d1046018445e8cb51be122f645e823d1046018445f84c30d762be245fc62f047a314439786bd18e922f611e860b18a200f439786ad117a18bc32c9073104e14748099163117d22f6356823d0c16314401e882308ee018439782191be2130c45e846909521f7c0228835047e0af48758ca31c3908f662888230e621cbc11e8df50c421a243568cc51be218bc63ad0730a3a22fe3738dfc847b314441180610dc633cc67a8c750c1e147445f8cf71c3233b411e4cf780c21cc43978219069e188463885fd0cb61a2267ac061098a2bdc28e8e27199a459470f4cf38c5e33cc36090ae99e73144371806118ea33c628e8b0099cf41d49a44cd58c5e1aec81d4c7580c2389c1a78c7c847b018463a834f187a017401990db028608f2628cc511a3133163648e0498a301846289205104611dc3988cc50986131466a861b19ce33b434486c3269133b630d80610e621cbc10c8e2719da17f4322863f1aee33be8c18e2499db22fc25185151c11339e030861b0e621cbc10c8c75069e30f4019814320ba389431f88c50bf931d630d8731182a31d401986890d86050c82e8c7899ab13142618061240a33546738061240a0d3c6cd91431c31339e62f8c7d0e4231c266ac477037e1292666c47726913316030882315f531464118ccd18a2018457d4c5180c2130c2628cd1069e314265ac4c315f5327e38f87251b45324e2948d829893017488f4c31809e476a60dc7130ff2383a564c2731b09208e03085870aea136c1a784d8903b0bac568408d8fd60864313865d1ae6018461f82730119200638d87131b12) (q (ReplayFast.packedGroup 6 0x13f44544399a25220e21c2c605006611a48338384872f0e641cb438580ae04e4043424f80b2093a173c6070cb1093e018898e8497105c92c423d847a3b142968f1a847b14ac2948eca816302c475d85151d7d02c628c85171e1d01963068064811b181c1408c7e810719c48eb868880d300fc2354065859209f42e5406180a6000c56b9208800701a40328ded00061824030878b011a36441b38dfd0e3e1c54041408d8e3a1c94041ce010c8237c2034c08300ca01a46f84083893a000a034c06900ca364437188c880d30194001860900c21e2c1b380690c9e412c001860900d21914041406980ca000c3048069047a37c2034c06900ca01840018e010f160d9c3898dfc810701946f8406980c2000c3c583670006182432386410c9a01946e78dfd1ad637c46fc86032635019603480030c4e116c398872f092a339c0018069092a4d2400191fd00d2127c24a808300ca18240308c3f0afa160c3238545011a38246b78e130d0a1b0413a86f7160902362be80030c4e01a424a849f0b061824323854523fa020c0328061187e023412580b1240a30c464f408d8afa000c3138069092a127c2c186090c8e1514041806108b61cbc10c8ca30119092e2be80030c4e01a424a849f0b0615148fe808300ca018461f872f0a321b9c12540b19992334466c80b1197d092e6f08e271c6635fc058c6850d8214a413a8b04811b1b0457f8c0504ea324c6b3408380d2000c2508d2280d30194001862700c2092c0348c310162020c04680030c1218a40308dd91baa33241a7863f0c8a00bc6338ddd049e359a041c0b100c2000c313806918621e2c1b3824b00ca18243148c3f057a116c398872f04320b9c6ec8de119920d3c301802f18ce050c14686c1046a197c6b38829105641d43d583ab1bba0cc4655808305ca326c675839b25a90b9e10c80030c4e1974034839f00061824030878b01620864313828d028615f422d85750e62161c20084d100d20d9c12580650c52016c2328087075620ac248866e81630184001878b00d20d9c1258c2d18861fac1738c3880d3092c00186090c4e116c03087310b0e10042be83f50aea0fec10c8069185a309c3f5865d09a2192461c8c23074a311c1c2879880d3092c001860900d21914328877a80d3050c1258061000630fc15e860900d202346ea8d8d1ace18fc144805b0f363772034c1430496019400186090c52018432a8e2d090a0d3c0348c671b1a359c016867d0e360bac6f286471bb901a632a8143000618243148061187e0af4313845b0e62161c200857d0aea086426886490d8201a41ce80b11b3e093c6af40b1a2fa016c38d80b11c5d12160308003187e0af43048dd91b3635dc324871100b602c4712424b88ee1cc4001845b0e5e189c673824a854f16f439f424b8006182412582a7028601943148061090a18fc3238e191ae60d3c139839d20bd12160328061090a35dc6bd834f2392316a242c14300ca000c304806104e6460c7128e1d069e19042428e2f005a133a153c4770ff230e2125c24b054e308c620827523050a9e32a847700061824329806500c2017414682a7098e050c043802d090a0d3c67744c78ebe41dc6704485a30631e2153c06500c235dc6bd834f23a6316a125c0030c12191c153828d090a360c125871b1abd121600186090c8e0194232805d02861f9482944658caa000c3138061005e0e741a78f3b19a21c6c6188d9a873b000c3138061005a24146188068854f000c304864700c21e2c623871b184e0d9c3f6406580061824314862700c2161c2be82190cee0194153839d18721aec3008465185a13bc3258c2304ea4672232cc3907fe0fd432e864918461b2c62082ff04ea20721cec061000630fc33b83ff07da0b7c232839d00061824030878b00a6116c2c3857d07f6160c10c84f10d5201ac0a280b5025a40cc91582e302c111969a4839d892a000a153c0030c1208f63f587f880d331c4640871b18bd0196032808100061824034808d0ff212b2034c65500ca02040018609090a12b2032c14300ca1aec0018061051a01a461f867707fe0fb416f897f01d247f2032c061000601a430480650c8e192c248849d0abe37546b98e210d7e09cc5828701219101a600180650c4e116c39782191945019600184912691000e10c880100d219742ff80030fd61194032823d1b6e00cc261846902861afc881423d80c2000c2328065104608f4261828d15f508f610c880100d2197431287eb0a7a2004034806121fa0e7445e4069800620043f5846500ca01a435d8601047a358c0c6805b192e20bc2758dbe847b0194001846510021fac03486bb0eca404c4138565051a0a9c8f440699b6e35cc019860b0986050c3fb8468800720043f5846500ca000c6dd8e19006618140348d77046b09ec31881430d82338a034c00304321cbc398880108ba01a471286490bfa189471384651b7600cc3f58e1900ca018442884c71952050c02b80870ec2404c8688c571c1233440df85de80d3000c40087eb1c321194032806107fe0fd434a86b500d235dc23384c70d960c0c0a1811d12fd01a60018dbb10021fac70c86050fc61192001c06910021fac22e846500ca208c030872f04320d3c3108cb5047a19fc32e8649000613146388c7918b618143f140038432200431087eb000608d46db40699002) (ReplayFast.packedGroup 6 0x386c95889268b0f0e7c277812b08ba355441d44ef825a24fc2c784ef115515de2d392b088b713bc2bb439f802a1094096893f09de0e7c2a8855f0e9a116c91885778dee22b22a0c5311e291466205900689df04ac22e845f0b7613ba268c6f71929118608c9308802b00544868461114e10c4096893f0b1e0054095845d0ab21a6472c874d01fe060c37986f709a1118600a8461121e04b449f858f0aa6222c40a8fc511da395c48144d1a25a243a242c593111641240114399a4620bb44a9402388164c2a00ac399002a04b40118437090913262d38c76890b105439f844c88cb10bc821432f886a3ffa00ec559261d00560118415025617bc4238015086a0acc96b8576802b17bc2fc8023082a211c38485e7003a00548138399086e30a47f98fbf0a820904376858700461ab415e8441025611747c98fb11ee63d84134832e8733008c20a884708b604ac22e845f09de16dc1cc445b81fe04ac22e84f287e7039416c423f8b4e14620dec4d1255103de42b827d050209a47b240278aae4c02011c5ef0bce1174013801d002a17e422d802301ee06f495e80a7094e15442af84c908ca1b9c383823f029e03fc24283f30c1a22ec77585410b0e04ac22e8f731f623e4c7b085f31cf5121620987e50ca50fce096893f07e6009c00a818107320f340e1818309090e662a089c5116506f607b812b0bea17bc2f3845d0bf2116c34687e30b3e105c0f9839f037a12a433392d707311a36095845b01ee117434690ed20451a36096893f01ee117c22d859f082e4ccc7ec868d03e51a4622e845b0cca02ac254468d9266161c2f385f90dde117422d85591e863cb436481bd0951183608c921d086e04ac2f781190606452c18083e9240e112228ac77f182d0e661cc84f2899303dc2fa85e708be116c264868b09b11326095845d212512160ff88b2873b105c423439b8b4e4c0207bc0f7073604b439f439b8bea179c07b868d0736145207bc4c9073a005407b802301f61fdc24244c9802a008c07b80fb073620741ce8665094630cc76e860d0bea179c3488823099118362f785e708ba17e40db83cd07a61c24374854b0b0e15047cf44c98256116c7bc8e991ef63ddc30684c8904709f4462481d81ee220400a802301f64c923fcc60b099103de01187f9082e04ac22e909301ed1fe61cd80150bce119411f8edd02561174013801d0046424c279811d201222ec46290b11ccd0e6e095845d08be13bc2dd88b308ba04ac27980ff07361544096893f12364cc23fbc4a302a10e7609585f50bce4ba21cdc45b08ba129c2528c33025a24fc095845f123613bc70d84f30b7603fc3fb839b073a4cc23fbc12b08ba13cc22d84a7004e007400a8023023a02a445d87f71cb9100600182c91db90ffe1ff87f8825704ac49f812d8ac204b2095c401123604aa400c3cd1fe91fde2a884848fcb0fbc7df47338592175a2b1c605007e0a048e0440188be116c200856309b11c4607f907e8ac71634095c12b0d2a24cc35288f3085e15644a944018802158c44c871102561ccc42e878d1166220466586a511e51cce2d3812b0d2a1eec39c842f0d4a2272200c40102561a142b188990d8a459c46e8881064224622b1c12b0d861a142b1869511ba10442d3859308ba116c25285510b824c044a98817110210bc3bf88f303ce046433cc0bd0299158e2c9812b0d861a54459843112a6154466745159f36251446e86791249136e1eb87e0825725143fb85ef0bea1aac09585e708ba117c26d85b30a2a13c417d82f90d16379c45944db89b617bc2fa86ab02560e7c2a88695127e14043f2856289b71fdc2f785f50d560e7c34a812b0aa2136c43087bb0b5e21743e587330ac224fa399c5c10b1e21ca26dc12b08ba117c22d811d20de13c426d85b70b66039c49f85510e6610c41f989528e6722144568733207e21da3fbc39f0ac21fda2a0c6f90a811fe600182da8fef24fc48d85ef0bea1aac095839f0aa21a5471f88b28fdb029c0a747eb8e7e49623f2c8151f8a1eec459453d80060ffc1f682da8257117422f85bb025613c21cfc12d0bde179c22e845b094e12941cf893f0e7e14f479247e38bea179c22d90ed0d1613723f0c41708911eae82484428f373b7c40b47998006465a3c3c43b033e4742230c45d0b72068498684608ef7165c3b2c6e51fc51c4e99e81e48a4744ac40185228e23117c22d859f01ce136a371c0b11d791aee21286ba8daf167c96f46bb880e46f48df46b18776091c7b346af9e9a09cc72f467d87a6113a338c5311da919be2dc931c8cbf029c0e6465d885e254a329c375037e0dba324c4250e99146627e85c289a340fc2df448588ba116c242412d825a333c28c85d0825b19242d98ccf0bea179c22e801d002a117c22d8023209a129c278859d0b361a2407a84d1025a194c2f3801505ba46bc150824089a317d426885ef041a1aaa329c94511020c9446e4649999e17bc2f3845d08b6199c05484a68c7f08f476346098b62151a301c3f105b1180621a86d68bff183487945df8ade07ca2edc2c71d4d161e49986e511fd15962d484290f0d14f64a285011101146636384d08a2b166c98844d18b66234a267c3c91d5d131e10a82170f49121605384a688cb117422d93388803117422f85bb023613c21cfc0a90ccd0e762ab891d09fa029c43a439b90c2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x30166028e8b05960b247404c1b858e320a564c18b1591244620588d891c320ec85a87ba91b316a42c984430bda1f4405e8fc9040603fc0a548a18846108445046e98436087421e8c2a8d1b101c20488ca8d17169c39c45f58436087494542a59df60a9407980a90cca13da2b1c593261d13de27b8c1b10ca0c8c43c44f790da244419288d085c30b8446388e3064623aa170c2e111a20c5c46c42e186120c3448840f389ee0f4c10c80f307ca0b8427bc0f3086e22bc079843511de074c0798433083e13dc48488db23e623f227bc21b01e616bc42c841f0f12080c20f87390d2a3bca17bc2f724a1100615787cc81e717a42fd80f307da13dc37488db0802113439f86ad16fe17dc10d82191aa635fc16382c918fa389c92a868d097e135470f8dc30c62158a200c0f307da113446d84f70bd203cc2fb873d0d1617d44a086bf080117d62f485fb0dd22dfc71344f79f8203cc1f6844909ee0f142fa88c28ca71be448445f581e617ec2f887090bd2199c10d82190bea36141348d5a8beb17dc2f4821b043a0864363865305fe17d46a78d3b1aae0bac37c88e08beb086c1348d831aee1be416488ce89ef17d427b80f28beb0f4415244f79186073e10d821909ee17d46a440f3984630e420b841311b6073c5bf85e90bf61ba40098219004230d405380f29873236c0e7821d043e100c10c82c919fd30d616582c91d2d308e0e78c230432236c1648ee89847073c10e821f1846100c10c8cff0592236a611c4470826086c2fd8219184603dc888821904362dfc3574c23888e3bec46146af98461aba615c11905f9073e05981cf1fe1237e7af82751e991b0e7a982c71d3d073e20981cf04ce17c42f4821b043a086477086671856232c61a8ee30d860c1c17f88de986b232c10c821b1dc2004c10e802504d20b1c1838ef11d06237c36187729857086410d8ee104ce17c42f4821d0cce236c1118ee30d860c1c17f88ee839f073c461841708260f5c2fb821b002608742fd821900420a942278c2b22221a3407981451e063b8c7788f3905fa3ac41a882e911bd073e0e788c2985b43640f341cf843608640e74c2b8bee113c34685fb04323a2c7818ee3180a444446583511e71309e10e821f082a3f2c99b8402984709fc1348e6c82131054009821d043200840848fca98370c8419688d8982b029477d445d982a02ac22e4c1588ba305477d47178e2e3c2a60ac45d07963054097820d25e64c9a60ac45d0bd217ec1e386e9182a0f2c10d821d183610e417f86a50e823d0a60dc21b1dea04bc00d8eb525e60ba44714c1588ba0f1c5bf445d982a117445a4c15863a230a602c2cb058e3b8a5bfc8fd0dca24ba1d6c19f0e0e0eb222ec21b043a0c9c188832b11a2231c46c843525150c0e21c82b30606075c20e840306860d1422e80db01d600a2117c09f045e0a8a582c25320692be6878899295ef43f419743ff8606420408f436f867a038c397800307fe0e541b74acd83160ed437d84291fad2b262aa90248ad715ac10049d38b3203142f649999e123bfc38c8f00931f102c42c885d0efe1e340f381331075251617687ba927f046c8664933887a046410344f39b6a13cc493c1830d2a3542492c6e51b71185e30b9016923f156430646938b6e120c349490f882e1674732890f03e524762d2860c923714340d4854892333eec011490f9cc222ec627490d8b5234e2482c48310351176159845c92070acc80f845d85fa3fbc22e82d891ff0acc06d812325a123ce2e188e9902a23767e28fe88e27102c389469180060ffc68086910502348a291c59702da148a469c0310286274a464c0a1012e00a2462c57921512306139884a917b00cc02d846c917702d4024801491673f341f281f490df0acc4378ffe80d3184c28b8068915b314c838923486773c8c75b81391ca505560aa837d06761de40c9460d8b1e17021fdc3fb07da000c30648ab8332068c06c4015802a3f3a454c0152685148600a8520914f0054915489d802a4c8244cc01519d1221600a8d029103005481042e3802a0b8a43ac0151f0521ce00a8ca290c300547184857802a361a41cc0151a49049e00a8126823f005408f4837802a337a3b9c0150ee520b600a8cc0872b00541ca467f802a19fa34fc0150d3d06b600a81ac9053005494d4823802a322a40ec015210d1fde00a90748bfb00542fe4029802a00a22b4c73f0ad11f9609c905e8fc7013c8cc41fb83f6485a3c7d16f074e09723a5c03100b202222bec13b021509263eb913a83ab15f42c181d504911bb668483511a551a4639886150d111a3630a86538d921a2a306c36d0dd10a766309067053917e602d874a8beb0a041348d728be7050c4164401880237d22f7c0031a01179e13f905c82bf1784383415d82ba057c1f281f28b0f108c205859312ce079a277c01505be0b6c05a878e81c7005421c82b3067a1e0c69081dd1c9a4424014931722d1036600a80d901c5117e00a80df1fb9117600a862119810bce00a82f30135116e22d8e4f04e63bba22dc28d04ea391a1cfc17b253d04b61e491b282570ebc89740158256117427980ff073e3e041cf812b08be386c00a8425025a24fc22d84ef0aae1d321cfc45d02560e7c279845f1c361a4400a88c1064e0c3c43a811d11d10e7e2c3878d10ba0e7c096893f0b1e169c00a812b08be) (ReplayFast.packedGroup 6 0x124c78d45d98d6a176472946b59e4600c40a18332846b08d479145d98bb23c8a343c0310c0e1d7c3c88825010e172c19286588bb309a434385d91e691a468aa8c7e8d0f09a47da8eb70d223a3c0209153028a1e443ed8e4b0d0d1a4613488210d0f1284788436f8d820dba341c1430bf219ee83883c48cd31c847844233898619a435a862b0c0a19ec84482330fcd19ee33487df106a19ea2f7c7251e1111b624e84a31e22394c261860b006601740a1846c872b0f34385436f85021e52181c1db1052393217ed30905661fc41818a6508724c5415982fd04ae1bbc80f836f0fe22b7c86f8190860710e498a82b305fa095c37783950606393420184150fe22bd2181c439203e1a9421c931505660bf412b86ef072a20a40ed8403082a03a405e8303203e0dbc34a87f115ea17bc532924d15f62c345028b0b0b3213ec9a645ef95ea2bec56f8a0508460efc61343958a7a1cc421c901f05660bf439787f70d0e1a0c1f6869108721cbc29e901f05660bf41ca931506de1fc42f78ade8ddf10e41f38343068a20a4481436f88320dba376c3bf01ed14de2d585368d1307ac869468190f6341a1fdc72f07f517de2148ac88bdf1bb42f745f580061f8a2f4c16d0ef5175e00192088a43000c8f344b9800631ea1edc00323310f1602d88c0876f16e448d422b8c2608aa177c00323550bae34084b885c3106c45442a590e61482138c0031d4900de01b8c8c843b0a0c4e341e387aa35e20e7c5b7217904262c78b0081ef1eac2e0402586860664750401b876a0bba009c2a501ee004c20a8fcb043a086416c802501ca03c42fb85e90d1223bc10d81cf086e006c08486c51de630fa084cef905d23ae2012c2eb11de087410c841505b202f444a810901d224842cc82e103ce078c1ed83dd02c600941d783d1078a230c1db87c30f821e343e5885b04e10ede484865324f10bae47782eb0213042443e831912810bae44a88fd081e087410c841505b202f407489210b32079c170c77d0efe3f247e2881704e310543ee8fcb04e224ec39e81cf1886107c21986530e6909c67d9893710c622bc21685a90b82080c100855101fe060c85b4013854a087410c82711f963ef420e801284e303dc152891505d60f9420f83b7043a086416c80bd0d0a0b8410e821904e2248444a8c27075e23bc18786ee85d70edc17088ef043a086413882eb039d0ede1db85d711d6228443445d7862a0c5c43c43b78432087413887dd05d7106400942e191de0c5443e41cf8cee02cc7f8821b1a0a34dc17586c5187103de07b891505ca0a942fb85e90436087410c832f118a1054300853d05b20b841db81cf0d110ede462853d04360cbc08486c504950b8620a82e10fb9073e25f84d509d6073c10d8219076e1c3469d85d71ac50ede6a185d71b590b863628d3681ef0a9407b83b70dd217d421282e1075e1bbe60a88c285c3102c10c821d04e20b822fac219043a09c4374821b110e220c60a83d5075e223c203871085c3230c05282e111b222ba1dbc3b70bea21f419689408beb086c10c85f50d0a21ba2fac219043a443416c83e50be90ede07b841d076e101c46188fd07e70f5495343b7843a086420e82d901e23f2c2fb85e90d1210741db85f508720fcc1d792a711e90fce10d8710876f08746d388ae81ef0c9c43e821d043209c407b840b112903de37480f7115d09c620e83f281ef0ca410d82190dde1c441f28439075e0edc138827d1f9603dc48386c91e9d0a9607988d1054a22d4408830f10ca231c07988d1116a1ba4913889b04360f0c388cc2b11a91bbe10d821d05fe0bf434a871085df0ce48b542a585de0a92346c94510750bbe07988d1079e0f54467868d1196401c3e88fc50dde03cc46890070fa23f147e483390842311c61e82ef118d30f610d86e918791bbe07988d110ca4bcc27b86ef087a4a4c44d4c4781e623441d783b9119e117460a88649887086c1758ef88fbb17dc2f4821d04320b643ee8fca98830ce46614c3f9d660bac7564c3d91c2226a613c5990bd92dfe2b085d085df1be41774b05a5561f42497c5a9121a14043ae48f98b4e4bea462c435184d2286196831911c5227e207874e90232044193831d11a11c1e24188c48ddf04bc44f43df836e07042a443a5881616640f242e1804224ea0e7c41504ce086c19784351f96309c8b281ce804b087c10c841906d9004e47e80250026060444a8b7f0bd217ec37791f1125d008649785e90bf61b9c1d28021112a0b841e483df07aa0ebc205859708861f4c3bf81e502c62c1438343df883e4c1445042e1875e24bc20588fd225647ac3bf83df23f1008601082e1112923d61df83b911e90b8647e83bf084a102c22187d30efe23e2010c2e1074a4a9c1f28419113e086c95383e51d5e10642ae85b10be217a400985fb0432008438492730ae2166c373854901f60dcc0d9815085c34a9c1f2841908820b8261cc21d043e349c6948402960b087c10c910691f344ac49748db878e2c12170c21b043a0b8495784f6913f17d4979470791b60c6c46143a5912a30e421285fb0be21c1c10d821f187a0ebc1df83a9074a060c1f2843b254e227c47c92891f8e439a61ec425187930e644a8425187230f601187d11f8a4a2449b4c398772242261ac59b211930ae3e88fc91f8a2382437c6a510dd308e13482811edd)) (q (ReplayFast.packedGroup 6 0x2360168f110066191409c80870ec2404c7358f3b06c23d1201bc02d1e22184c0198283006e093c7a08761202640c473585cb1e760af4068408b9e46191410d802d1e2234bc0ac903d00f2343478485f505ca0a24773808b1d6e22ec4188e8e811700b4788803300ae04e414e80891d1e1d7c024876d221600a201bc24f05061e4a018c03123ba3b9c01b8f4710ce119c0378f1b1ca609fc0464037806200dc0dd8e52806f3c8c0168f11006247747738613007e40f476586451a5e34c402c808b1d6e335c178839704fe00dc0a1808711ce3a3c3b082bd016a01240f5862c81173c8c04080ff0272053c13f897d011a120c78d40318062394c784821b005a3c4469780cf1e36125c03e8f2f1e4617d41448ee70116208474788bb0395022e0168f11245e3d047298f231d6e0cec02b808b11ce1d8415e90131cd63cec068cc3b1e89033e0188e5300ba3c246978289019e01d442885f51e7a3b9c31a88d31e45033e78480311ca60a24046ce5300ba00b47888033067644040434031836601bc43382e50c8a376c21c8d2f05de3b9c0218f09043600b47888ecb074e0d0c01480ad09363c8c78d806700623adc05a8e8f04fa2082018c47b0fd21dbc2be402d80623cd401684a11ca500ee150847c8063033c773802d1ca63c8c24f8f2f00623c6c317803b011a209482a847f117e3b2c75b82351dee086c45d836f1d1d02360678ee71e4600c40468f1a819f00b4729803b019e3d040559204819f00b4729849f044100c601684951ca500b60698f350d6a00ec0698f3500623b9c8ee8f091a5e01441998ecb09723bdc13b805b04261274797821902c634b422a83511d6e22ec00a8e8f015a00b490f8751108a413c3b0875f0a4e1da47e990cf07020dec0ab91fd097e3c8c09f80cf01a2104415783e286a300c477380d31e6a34bc01d805106663b2c25c8ef723ba3c2413b8c19026e255a199c03b01a63cd424e80311dce4774040818303950b363918f408063034c79a86b504fe034c79a849d1e5e017423b8031066608f41664333846a3bdc10d803b01a63cd402e8333097e00c4040805102b240f403c8f0900522c3c05687610ebe1d8c3b490310eda1ecc79183511d6e0cec3f2810b0a06175418685ca86a3086c45d8e8f1c76477a199c0a30076034c79a849d1e5e124c78d83531e820ccc784903d1d9608f413f805d22021d2a199c61100622c3c1a88283241d034e1b48ef71e46034c1998f1b0d8217ca1b4c4d5097e0da43b187b31e461b0424044d5a3fa11f611a8ee686d309ec148d22d1e45034e773828d06663c6c317803b0c4e0a4478480d31d1e00b499740d39e360a3431784f91e463cec069922c85230a44618433389223cbc01d87250e3e3c241b48f4084431c7c79740a3846a3bda01dc221093e028c79a82211e5e00ec773833308a209a21fccf8d1ded0cce23e8f3484d31c7c7a0422186663adc0518ec11ca600bc11082691e36394c77b805b1e6a0a347918143010e1d7c7e983f90ddd09a672986870443028c79a826904423cf2134c2691e76028c79a803b1dce0ccc75b8ec110a20a44784877b051a18bc0698c4884d300ec77383331d6e028c79a82691e7a21441488f09099b1c84173cf45099a3d02134c0a31e6a08861468ec1005e00ec7738d2f1e46050c82e852080770ccc75b80a31e6a3b0401d826904423cec17388272062368427c8e8e85cf3cd42eb8f35050213ac2ec42219ca608d477b8f35050200ec11086bd0bfe1e5c81883ab104e0b9c3a5862b1d963cf44289319244509a679a84d52062209c13445d79e36023479142698502181c7918c7f04d113561408da10f9e17fc74782bd1e761354858433381463cd41998ee70c0e0a042eb8e53092a3c6c79188bf218231fa2ebc3331dce028c79a8057190a175c31b8e8e8bb33cf431586b705cd175e0518f3506663b9c1408ec1007617fc3cb83ab246912ce3608f228667028c79a8ec10666000401a802f1d1e394c2eb862700a634bc149806f00c20d3c3cc8f1b1e76192c79e8c4d09662102199c62700a6028c79a8d2f0666394c2ec829300de01843cc8f1b0c96018c79e91211c2e1fa4747883d069e313479d45d98666394c0518f350baf3bdc62987a10f92125445f8f1a8667028c79a828d1a5e22b477b83330a433c6c2eb8491052211f62f78f2e86670a3491a875f20aa015c89040a38d6a3c8c0518eb700c63b0409d84771a5e128424e8e531e5e00bc1998ef7010a1d843af903120aa11f423d85d5047a01e481e85211e123b9c13e91ba81473b04341807300d601dc03a8ecb1ca63c6c77b802f04e6028c2ec468389263c6c3418ee70942394c69785210d0f3bdc1398ec1005e016c86546839e46176411a8ef70aa23b0401d84a10926394c78d827f0286417479e88510532171231bc4f91e75176624e8f2e84d3125478d4235846a394c2ec8f1b04d2125478842699e461a1c75b85d91e361bbc3438eb7046a394c2ec8f1b04d218dc35c88211d1e4624341477b89d63c6a377c4eb1e791a1e11a8e530bb23c6c7918e870d07126c79a4235846a3cd43438f110c26016c1348f2302861a0c45e88e71e7a12fc26182bd220a3cea11ac6871e22184c01882348d0f016c2ec8f1b04d21bbc79a86310d0e212c6298f3d0e6b13ac75b46879fa61a1a377c5d90d6b) (ReplayFast.packedGroup 6 0x242201fc065007d020637d800080e301bc038842501e610ac480407181e61174212886d086210bc45286e911c501be15e801280d30c8400940658be2086c2fd821f08764c141d6405b8ab21a6202bc26b1ed23d541368e7280933db47ac826d1ced010e37c8000807f17c42fd87090ca6000201ec6f7000100ee0c18c6a80731584826403788360fca019d0fd0ce9001602f80af221d000602180011ca6001441583ab052100b62ef820a800b001479a84b300723cec01b8f2f0086001479a802d1e22446c79e80011ca600cc30286590c5e3c6c79181430076021c3b090131ff23a3c2668f09037e3b0462b8f4100b60124773403b80ae1cd201cc043000a3cd40168f1122363cf40008e530c0a1af432c862f1e363c8c26183850e6900de002802d1a96000679180011e7600e477b82351dce011410c80051e6a18c4021802d1e221b0485780371d0e3a3c78d8eb7028a02d436982d700e242c484f84d705c100060028f3500723bdc3188043005a3c4430286bd0cb2063441388251d6e404c8a98f1b1e46458c000882f0ddd00e602180051e6a00b47888d2f00de00e4314862f1e3612647918f2f007600f479d84c30e663b9c14987990c4a09a201ec0051e6a00e43178f1b09323cbc3158f3d000a3cd438f82e68073001479a84b30072010c0168f11000a3cd430286592382209425f90551e46130c8578f3b1d1e00f424c8f1b117e3adc8c490b105ae3b9a01ec02d1e22010c0028f350072181432c8f23215e3a3c8e084c1104e404c2358595206201bc79784a50e3e144462e86511e823b040328ee703c208a40d99189058a0afc7658eb704ca04ec05380ab0376256c784834b03f100e60028f35005a3c4401c803d007e3a3c7608ee7052648141a78f411e7601a433440438102010c7294081800a0a3479a4043800a3cd402180811e76022c77b806f010a3cf413380051e6a34bc698834f0c4201148d68e8f04821e6416a82d1051619447848f1b04e20e5c70b8cc705ea3ada045c00504ea3cd2042c267000a3cd46978d31051a09d4140828b1ca63bdc7738f09008a0b54131408184ce001479a802d1e220a3413a82810516394c77b8ee71e1201a474782270ff23adc4288f3c80d311447a080051e6a34bc69882d304c63cf40348f1b09320882034cf23000a3cd401682331e21016e1b386d28093404c8188c5903c212fc15e90ba80870a04773403b800a3cd40168f110082010c0228e8f1d823b9c28b8c1a806f001479a802d1e2218143484005800a3bdc23e80371ca6022c0248ec123ba00ea024cf23006e394c24d8f1b000a3bdc0168f111f1a1f9c809915f0986131479d888d1d1d00ee784803b240a0b3201dc0371ca6001401d8ef6806f001477b827300923c240168f11000a3bdc03480851d820234773829f006e016c0fd860b0101023602d861304da07ea042c0491e12001477b91dd08f902068b28f3a806f001477b82731e7a012478480051dee016c01b8ee723ba3b0433d911e80d301247848f2f000a3bdc24b8f1b00d200dc773829f04e60f1479e91651e7611b479140699e5e125c78d800521ee3bda024c0051dee00b4788803300921e841d588cc80cb00b4788846918ba130c2628ec11e760e1c7474049800a3bdc0168f110066019475b80490f523b2a024c0051dee016c13b802d1e2200cc032808100923c6c19d80870ebe1db47918eb7006e3b9c24b807b1e5e01a476081fb0baa202a034c219000a3bdc0278159005202b4174857c80cb012478d80051dee13ac1e28f3c8093001477b827700b600b4788803300921fbc3b38088809300141fc4037814600160168f11000a0a6c729803305323c2414a8ee704ce00dc3b0903100ca07848ea8f3b057a03447a04037806e3b040168f11000a0a6c729803305323c2414a8ee704ce086c91a824f1d6e3b2c45d8f2310423a3a01bc02d1e22001414d8e5305323c2414a8ee700920872018c07d07b500160028e53005a3c440188ec1007a3c8c02480371e120a2403488511e7a417478d8497039901a67918005009200dc7848e5300623b040168f11043a3b9c30d8d2f1d6e015c0e681c3092e12e478d851b00961ab48ba8e8e80933c8c0a18e52806f0014729903d1d9601640168f1100623b0401e80850ec2404c62b8f41006e3a3c6fb8ee71cd601a479d8f2f22ca125c79e85e71e3500de0168f1118c244dc7734005805a3c440188ec1007a34bc1778ee7006e001475b8e8f1e4600b478884c5058e210c3b587df18c1001601b8e8f1a5e0bbc77388511e7a3c8c163802d1e22050435c8005019d00de0168f111a5e0bbc773861300de219c3228ddb08720de40188ec1008200dc42882f10ee6126c78d84a303323cbc7658067009100de75b8037011a033e24d8f1a811b3b2c02f802d1e2234bc1778ee70c2619146ed837900623b0423b80490117128c7974049847a339201bcd2f05de3b9c0188ec1207a3c240168f1109463cbc13e91a2806300c401b8e530946126c79781b3047900de791802d1e2234bc040803301163b2c02c80371dce17d490280751e820cec30780850ec2404c23484c3098a3cec2898e8e806f09fc791808b1d9600dc7848059005a3c4401986451a5e34c414e8e8f0092023475b88511e8e335c1788f3d072e050c82e81eb11ce3c6c15e8c65213d))) (q (q (ReplayFast.packedGroup 6 0x4c141f793070342048407981f925b111b62ac8bee873f10741cf446b8df24244954405b885a040c02d4469886a1f82175c2eb007d117e0758028870f163c2c88bf886ef15645a3419383260ddc005422f93aa08bc2348b53064a0c746078b0707ae117c1858b8b086a0c7458383d70fc229341928c0f0b264c0c3bf8817070e2ac4218896688d308bc20a88470085117e7bf8c0c845f27545f88321062a0c9c5a98b8b160e08bc02192690872094c6f38ab0849343fc28c422f93aa2fc41908b53062a2e2c1598327160e09245ee8e29079e1fc41299141045e02145584249981a2fc44ea8327160e0c545c5832116a608345588249149a0cee2c9813284933ee45ff833b043e2efc40f8407049111761eb8f7e88b31be45e444578df22f6a22ac339076a47aa103c6f915c900b621e82b3083a0ffc0168207010a034c2bd8fcc805b065c0b9802c870f169c1c385c288a7167401c4451881e079a158c5590561109e2ac8c0680db01b40d843ed8e160fb400043ff883a482a1fcc0db0ae203cc069816087eb44fc62a832e86cf1be4598415d8b7603b42cf815d219a0d9c45943f3851e39ba1f6c6f90c710f8e2d4875d12190f160bc80eb21dd098e3528262875b1cbc81b422982c200a20d7c1af045100160d78004801706bc005406f887a07643428419056632448d78cd30a7a03bc0378d2107fd0eae25e8fe0872f1a5473a43938672109a1c5c0b90e7d0e1e27e8d4717fd0e168fd804380862f72099c5870266050493f4381882e1faa1bdd12f10290d6e32b835b07821cb21b7cfc51b390996038826480433a747ec92cf02f615c406d80d300420fbc0b080f286d310cc1e587e086cf03740694361a2561dfc40b891e86a310c40e98fc91f8a0e2c3e3434b867a0f1c4a44343856610e43c18de719a614f412c807080871c2c02143418f36309219dc41d045a1a8c1598dc11fce05ec1ea837306da0fbc19f83410c3a379c4168772866707ac901414b814a052a0e4c0a503910c0e2a882f085eb1bcc17842e98816062c2d6856a85a7108c2f641af85a60ba40d742f1a5ee13d2177c48f10350ba62ac893085c702d40e28d6d008200a2166c17b090e4b3c0f581a5011e0712149c7370e721bcc34a829282bb04840ae417f82fe021a0d7c2cd05a606bc49c89310b1e0b8c4588c29122d06be16984410b4e06bc22c84571262163c8b987431a650b9e247912c85c7116422b81d30b5245ca170c199034607aa16bc113021a00a216ac4370119081e21e8085040d06ae08981aa859b24c416682d3835e24f2166c2d30b1e0b32169c45308aa346c68884911a150b461238392859b116422a84570b561bdc40742b18dca3cb2138c183127d02061bc808083f305cc07941af83f209c408d81af0ab60a6e241884e835f06bc2128271127e060c49c85ab2512202414d427184e20ac416688b1228e225a166c271116221fc0d782b1059a30d449142cd9aea1dfc3e9851924d2242a162c6e50a4502063858080856306bc212855b0aa224e422c845505610afe37b905925110ac637b92890b564162152c7af23350a8684681a1053f15c448241af835e21fc0fc8863122d07e613888b0835f09c448b88b103f2398444b818303a224c42cb81af04e222c42da845908aa115c2cd92a324e6154449c85ab100e14da0d7c91704e222c40fc88971262165c0e88e61086e04bc49180c5053e248c458845308b2115c4a184ff09961fcc1068fc50ada23c46c585ab121606bc49c429f8e7a470c748429d8e7a470a14dc45908aa1bdc29c4295851203fc10189c50f1a1bcc42e90690527120c2d0428d9f921e343e8885d11aa1c748bc427184e224c4146855512710a362b0904d0ae2120c854884f0de6467a138c2711272158422a828c8523029c0a4428d89063c52144c48309e509c62d6845908aa1bdc299900d10b63fa2136c4f91e2508c61188663055509ae25d89d684d33e2c73c82771ee1099615983e706860b6c7f7804b0051098e21c825305fe1c441fb83af1291093e7e48fc50d1908d610f8233a01e227a114c21505820ac2113c17303d505762dd84b70b3e021c0ae83f507da082c00a81f282bb075c0ae858a84431a14802421f8b2208fa10ec373186607320fac41d03e9086e28092fc8027004c1814219802622ea109c013119107ee00988aa83f3004c48740e38026038a0f8c01309dd07ae009845e81b3004c06c4015802600520f0c01305c106b600982a4831b004c36c41578026229a09fc0131139049e0098898823f004c44240f380262202069c01305c503460098874819f004c43940a380262182046c01310ad022e0098838810f004c09340858026047a038c0130cfd01be009869e80d3004c0d64065802620a201fc0130bf900a60098028806f07bc0f883e5004315bc1054013807e0084009831b122900860108037004200fc10d8013057a13dc034886d06163f6c4714037807e004c3748915061223ba010c8c3004200dc01f821b122a22bc47e8407077e06442d787110fa239d44778fc90d2a3bcc41d4021804200fe03780f2804300fc0108914807f245401f80711186019460a806980d221f2032c3af07aa01944418893111e16a420384430faa1f2c48f889080cb01941ea83af010a23ec19c91eb125102162058065075e2c142214065879e) (ReplayFast.packedGroup 6 0xae1a482bd005608dc6f78ee91caa09fc112406388320b6c16f8d17046e03d475c80ad00c6042a264c48708324c1498383f11fbe021a261c0ff0d2508fe2af823e819f16dc0d680cf091a449a17cc1b71ca908fe17c86f31cd23cc402a806f000e120c11f8511075e06849838157038d0be67348f3100de120c2a581a10a2108fe26189190a0d05063268641095904ce1968315064e2b42037c5bd028204cc03786850e861b32037c2f9047e01ba099c5bd05f236ac0a0806f0b2604cc20580070e8e34d43c18aad09920cb48038a9889931f543e5907c847f164c099823f102e1dfc29b423f8b2604cc11f8aa682830be403785930266102c003841902820c5453d9007064e29dc52a833d078e08b4634836d0dc2058c7db87810efe172440b8c89096f159c48f42f985f2371417c806f02824c342de87430b26109425b86850ea61b4434a84c9268202f471e84a109b913263be8fc50d1512de20583150b2612dc27e88f90e9d12de8038b6687c34aa45eb414180de164c3e9877f26821f543e581411dad0be6106806f08164c3421282f9103e1f5c221832d062a0ee45b642f980de164c1f0888a85c71564525406f80aa01bc2be84b7102a0b8c17c86a51ed50be62938a2285c716f47e284c90e8e0b947b5869309060be478e82e31df101be2be800700aa14ec037857a89931324528457d8b7a01543a18f2509fa290a29dc055041a14ea2bdc315144514ee19683151441149e40a8fc9121a27ba26cc50109fa2902264c4c9144512de02a907d14950d962ac80f685332a7c541912b13c902262c9858f147102160b68712800f001c02a80890d0a12dc7b586a50d2603fc2de8f2b0d1e1d0c7a181f5053248c41b2808485331a3c2de87431e861a4c00792010302120c78e85250aa235b42938571120a069c14c44b7800e022434284b70b6e07642418f6b0d3a1a840d0855f0cde152c2b88583031a11bc26c45118b6e154493b8511124e11f222fc04b2115047e2af845e8113015429d8089102e047a29dce690a7615362af8f308a773c9427e855917f914e627e83e28a6f35d4553447b9f923f1423cc83b1ae21eea14cc7230e3e3c2c79b81b7036a0f6414c8e551d86099c77c802f209d0de623d8f8d08f2018c77c86351d72488c79f40898efe25644e8912b135d019e4a8912b1349001e2af800680bb011c02881c4800f1494241918500ba0de40d38f1d1d9a11f400380670a9901768c2848300aa149404489050a1a3c7402e83d90a6d0226241852503363cc478e805d07b23c2c38e87231e8a1b547a1405d84ce02ac72a805d08f61fbc3b38089223e00ac0c08ec28a6f072c0e380a10301149e84d91348a470f5464c4521895a129c30c84748a2f108c7f245118aa2117a0fbc41d07be20740bc81f6890316a43ab445f890612021f0c32d062a14421b2c31514fd0b8e193870c83ff199405591e083eb42945d5417f8a0213f45f340eb8ab226d2034c425102a0f8440f405580aa490c02a80691f724c1c2d3855f0b7a1d0c7a585c1102a3f247e2896d1682439c379818324de05dc0bf868f01d505fe20e817b090e117a0bbc5712361047e83e89d080d3120c03440858b4e170440a8fc9107625b2034c069010a0154921868f0b7a1d0c075d06b1f55021603485bd0e86015429292cf01b603ac08f848709720b8a034c5bd0e860154034868f03e901a607f855100aa3ee47a5817700d203ac06d85bd0e861074292811f03e602142b8856f18d501a602a818300d207fa042c517010a05fa08fc219023e3c74766806b00ea395477c863d208e20fc3f78f0b0ece0d942fc8ee882ef05dc34785bd0e8601540fad06b1e8505de20e81ef00aa3ee47a5855101fe07d42b8856f02ee05fc379854f030607fe0ff896c82ff169c2e0881524c610c4324896482ef05dc0bf45178c923c7c4cb45138b1e2742255d14f0f1612aa1f9c3f304d114462ac8b8489ff10942178b6480d3036c03444f78b02386a034c0eb00d102ee2b980ba89e74c3c5cf44ef8a161b7a26bc0db09711356203913a899b207c3eb8fe48973069425c44cb890611f222fc1f707bf036c22f43ab8e9a254c72c86990de61a540c180ff21c90b9e2db881b2156151202ac05505ce0ffc24392cf01b600a40d2848f0abe11f2173c3ff083a01542d48fb907560f7c2c6858f0b2207d40f98bad01b605cc20383bf032200a473a87d1034a1a547e48fc510762d0407f86f305cd0f7e02a83ab086216f43a1868f1e8616dc265855124621d344a98e5901fe1bcc34a8183225a14ec379871707be478a265c4310b520a52262c6f30d2a03fc896447d8a961bcc4e280ff1b690eae7dc92c307fe10c423e890d1076439c5bd80ff03060acc1d582890aa21d344a986f30d2a44b4247853b005205cc0b083ef203d11f67e48815043e2fa20efc5bd0e863c920d4d30f179902162dc843d1f9a082c0d48084831f156454f405588fa0ffc0ef85bd0a4a1314547817b090e4b3c3a18ec301b600a402a81a51d9a054c0c787790eea05c401780971ca913167dc8aa103221f543e5907d043e2a8a261c55912a913060d292828973066c01444b381b60b62251c48b094d127e372849da5521be41da925c8933066c0b981c6892f157c014821325c5120685181a50b1111fe16c82dd0c2a491223ec3ff0243)) (q (ReplayFast.packedGroup 6 0xf448ac45798d4a1b3a2b5cfc51f92439c47081831ab9159e532831d14e9153e21c90788a772f841918a6a8a6f04748504115821e0454014452786362b72077c00301dd14761918a0a8a23102c4f744f7823a4602278c11d0d4a428207dc14d029e010407d44dd8ab206f2265c3bb05a1131621791f28527217414944bd885e0eaa244c30b16b111f69878b328077120c7e28fc90b6e37fc8738b410b0200ea235c46b018a031c503446b9966252a22fc40916890cce215846a85d310a417441f980220cca094c17903f1016e094812f00b503d635f80f4889b1064956439f87aa0e7a21fc55312390206292808087eb001c117403195ae00c21edc43911b50ea6211856a81c71064071406b9ac201ac3238706868b3f141494303800e262a17cc593081603da17bc5a910b21e2440b8b410f76439c41d85c10de61a540c180ff06050bbe21884830b6e3f247e28203040203fc0c18d610af21a546f5854e854f268413fc321163109ee184899284430abc110426d8812401a132c0651fcd0896032814c844310440e8833905ed06f62d381bc825304a45bc8325162104a618c830b167502ee7e683f1017622ca02dc32d18de0c8458b405592f6079a003c00700b6015493e40b7886a0acc177881b044a406202ac00700b616f415380b700a903be1598264816f1054159868505b6088407786a5097a022c19786cb0252076c1ed4055800e016c15384350566105405b8055079a069c1ce83ad075201c413f8dde80ab001c153805b0b7a02dc3528055212902de05983451c9901ce05586650991016e02d80071852169c20a80b71c860fd417c8072816f02dc13686c708be001a136c007082a211c02d8c290b4e144c1368449083e0be42e088151f9225b4101895304f64c3c34a88191de62652136c007082a211c02d8c290b4e144c1eb82f9015a1704136881512e2093c4ad42f98906144213dc431000e30a402d85130a2239644a9874d0d32060c2624279988a3e8a05bc0b7000e10541538e43015a016c77c8c291302120c2af843f1e623cdc93b827904f611f417c8f0a84db09b40e0845a887f157c24185b7016e3aac27b802b805615140d38df287eb3ca47dc8f4a83e31a5c32e40b7854e492c00340738b824c3c4b68815049e2652035c48322da120c2db8d61069e15e4039405b800e07c493e83f503e2001c20a843f238e016c03580b71c4619f4899443f83e2479212ecf6b090609721fac00703e2492a02dc693000e07c402d8415089a10dc08fc5b7023d0de61bc854a86eb10fc33340fd897200aa02dc0fd03e2001c20a8c29001e492c1ba806b20da426c05b805b0cfa09021bac00703e203f49258c29001e13ac2af825d095a4a746c042fb8c3a0dd205bc0b705f509762af825c83e3001c20a81f105664b3424482a704421a1407782db07ea07c435282a689930f5c154426584ae09941798402897b3b3c84a448983e2122440080068913001c0f884890b7a12f402ac41525ae3fd496682b3086a01542db873f0d4a0cbc87e8cdb0a9e06e42a244bd882a4b5c84a86010c96376c31143a984b20ea213fc2b3082a09fa244c0b3013a0d1633b8c1284cb0d1412c826488df1b94556443f891219042a5428587ee058440e425d895a129c30c905a83e3001c07e82a703e201ac23741f1800e0a9c0f880fd050a30a421f825d08b61b1c22f425d897a097221fc4831ed61b1c2af84ac850b16dc96a930d087d03f62418007069e15e407e8623050a45340d9802a897b13f457d446f8b6e1054614811f0d8a388a22fc5b71852047a21fc46710a201d485143478bca3ff212ec10915a60f8c53241f1800e10541a38449086e0fc42db8483054e19941f9920104ba07c436290a287e702ac31143a98e0a0ea21bcc50b0e110ade1fb82b7074e1c0c01f434f890641ba09bceb5026e39421a3c3d7000d0bee84d82d8850b16dc34984f1097a476213fd00508be0b6a136cf2704ea3bb2134c047211d097e13483f31ce609ec7b4425d80ea01ac154423f856610549439004847317842f5422b8b0a0152112c4eb15ed077e3718f2d0a3a3c32085c0f51f2a1adc7cc40f58d661af47cb40cfa48e0b72056d01b25aa4a3412e825f1b7901ce33986aa80df426c0398d5880b70b7c31082d880ab160c1a384028057157c48240078056270c0378e690056001c35287531e4a13f45f440078056015402d8f2b015a169c00385c1102a3f147b586950f76254c2178a78800f001c734806f1a6a00ac20c8551031e132c34981a51bc6069c84d843f0472334c06740ad80b601bc34284c9000d016e015805521ae02b40ef84fd17c62dc402d8a9c815b015486b8e6900564c3479284fd17c600745e2406f805601bc05689bf0ab200ac02a8f291cd2001c2de8dab1a6a4c3c3c189b0815b39a401580ad1e4901be015806f138502b62808bf680df39a401580ad01ea0154795806f1ed6140434a865d16f103d679285010ab22fb2056ce69005605fc792406f9e562fdc2328b7a80c74be4038402b9cd200ac003823f1a6e34d47b584830d261aa4353812305f6121c2af8213106e11bc253402b800e08fc7348d371a6a1e0c15982e500de10641a480550a4a120c78e83790fce1fa4818876f0056018c056822d069e39c4243855f042612e414240ad857a3ba416c822b04d9) (q (ReplayFast.packedGroup 6 0x149453f85a916f6108c0b38a230b26102c17c85c12462396440a881700be1dfc7db934102a600d40578953035e05520b3c4230b52121c0bd8167259e21ec34180d501be07ac58c84b9011e10240e183af01ed059e00382a6813f164c04f40bf882207b405f81e5006a059a13dc22d02c645c2132c8e910ed09560c585f4846f15645c341af8cda06ba112c4090b1105860b0825504c9043601a800481a7281c1918a2080430084069810d16b630a40ffce5707d9043615d8b7a813f163c50e4021813e218c01080d31755027e04f83f5000e395c2d0409f813e00844d7409f83fe0b5472b800d021a0f5c04f9325009640aa086c021021a2b7a0ffc02101a6169c2dd81ff1742164427e8fd5174613745c941ff82ba07fc104c559174507fe58e9301144d044e517930116510436183831113090086069802110c6043408d9221127e48740c180a3085e169c39b885b0f824034089880d178e132c57641139792132c57740a38dee1162010c0d30042028c61481128147028c0108593085e0e9c0cec3f500b5028e0108593085e028c00385ea8147028c21785a70042164c0e8898908220abc0ce822f0dee155c6fd885910b61e9480685bb1faa1c2c4d8922507aa26fc2dd8509256e0a94299818306fa0e2425884770412364c7b3419d890e068498280d107de0f940ce40a3804210bc051815707e9028e2178021014608bc0abc593074d028e010842f0b26121c0d0922507aa07fc21d93090f0e028c0ab86f3013e4b043a641ff83fe2f1c59b92a90eb64c0a0ffc5a7044a158c2a881fe844b2cac2ac930080430aec01041ab8ab228e2010ca3d004205ec64e856f1faa06ac0fcc5a1045d06ae20d930502420fbc0cec1e32449044e11785570b26162a069c0d3022606745ae85910356488413d41ab8aee2d7a0cec27f04f5044e069811304f5065e2ab858a81e7046c2dd886b127e0f940cb819d03d607e405d80f28227046c49f921d032e06741128309061e2ae2069c27b01a6043491083ec81a709ec086811301a6488418481471426282c6fd86f70772216c3e0811b127e48740c182d113e1044e089870b00021bdc184814706cd044e11b8112821b10ec19e93090792067c3d181ab0219044e089930503420a440be83ef07ca19a42a883af0909115e37b84568bbf0c242ef42378832044c98280e1046e180a13fc11b127e065c0ce827e81a73f6496780df01aa034a148c11302fa044c0d08099038909fe06c829084f709fc13d89a084ff09ec13f83f50aae109437b874d0d07163c5c345778aee3eca13dc27b062a26ba2bbc57710291a062ab822e8083010484f45eb845e0e9e7d991b5102900764e8801d137509ee18a827b074e17aa2bbcfc50aed19fe38088ed101220321d3c52325010cde47689b485db16bc21682af081a307c3be8fc91f8a1f1c873883b066e060c1d386f305da1cea33dcacd0f8a1ca233ac417242108a604c81bb045119ce39f92188c6b06648e54149a53218d40a4466f88723532254d15b09511896008800d0361128e15a802887471e3c1d142b7856e18945c6830f16110ade5bb8bf306262bc212dc08f0abe128a0b0c3f10792069c24384cf056e096c40e40ad83460664032407f890e01fc047806480ff035c24384b9015a01fc0324127814e0542089d307090e0b5a069c0d30ae215bc105820907de044c16b812702c119a60e180a521c1043e08793128cc743fc01140858b2e021232ec6e50c85196626288588123054404880d88ca70b043e3419382a605ac002416782ce064a326c55f094d07f66eb904503f9192e0538d1c8c871bdc92e8dfa8c7b1c2c5ec8000821b04340528175038505560e98fc50f8e2d0437a8154822b0acc08a86808ad70f2431641478ad6046c0708099028d04661598118822b10741ff80e503de052c0b981148c6f05cc31b463981ca10740f7817307fe208c31bc147056a18d608b80288c6304743f6456b90d624fc1f88197033a034c032929886df0dbc2b54015802a072a1acc40f06b118be20791770dca1ee22dcd177100617a221ec3d50b8904664998461087a04640cb819d0b7201940a5462d867a34fa315c6fb1bae1554402872a80ff045c03f417582ea05f40144629879e461a312c329062e2b3a15ac2b5253118862af90b687230e441ee83a885d30ee4174461d8a1215541624217842a085c3e346138bd2200c92846118906424c939460f9f8e07f2005c7550015182e2ad84a48bb3074c2d685550a121762303c5951249024608b80908c0b1be41da85fd067249b2300cdc904050d0e20c834281830f0c06040cb849e1df2060c599084a309c06580c100461c4c3e88fc91f8a041e6fd8106854b142415245ff997645e22fec40f0f99041e873883b1682054c08386f9032517ee2ad8d8084931be412445f9895e190c25342fb819e0fdc17d45f588521bec43845f39366030c59645f184463a022f7cb5306122e2a2f5c317062a27622f3ca730636298a02dc05b133d177e18b8a148bb34a543d845d78572153a2eac989183e25422e5c7010e9916e608c906512651686385803c8127045c049458b8dee3c7a2c4c58f01ed161e2048407163d160e58290068b0327249778b428afb102420389848af702a40a841958b7a0652049c093029d05a60b48165000900ee01d881487a3) (ReplayFast.packedGroup 6 0x4c0459e417f841a159a03cc20d13de0e6c53a4059831e05fc0c780790a2601620dcc20d2521063e1938321158d05fe91f831b2491016602c83c3130105c6193832113e101e6220820d1ea100be017807907920f4c1d7820d02e215440c7817b1fb2462c0e285730b1a060c94881b9051e270c2b2817f0d4a386a0dcc5a907521024336418f831e05c4017807907a60ebc0dc825f0826270a0dcc5a90aa238e4211932d07521f440c18fc9040603fc85b418f82e201e41e9820d031e17b4190927682e300bc03c83d30b7a1d0c2a640598506118a017c34900f20f4c11783c9041a0b942de87430e16395400085571e6206e40df8ecd1d86054c02c8531005e3c7487e8ef9071a18ec128879d0eea05c42c982768273169409c8224878f1564571413982722b842fb8aec8273169408484231cb203dc0c58138844b296c52e8a5314b21084112428f8ab22f1a141c5a9084603dc193922884ef16947a885c1102a3f2465c83c684bf1564576413988122aea03cc5bd07a204e413b81cd02fa072c7988e551e16097c225828f00f104fe87e90e30c8a12b209cc277039a05ec0e585bd07a23cc472a844b0506260409c813f1d71112e0d3868087a342fc3a142838212169c76b88151f8a15641e8828325fa27f21d2c55914b90dee87e83a521c50a0e9548aba84ef154410690bf06f616f43a18e551e16392414181c30306112c13b828f1df201e603c8f36889704242188e58850716a40b1817d02f63cac2e08817103e1dfc3eb844b051e0a0c79b91a91dd1112e57a844b1f6e0c844ac437ba17e0dea23ec1dd0bad0dee3168551041a3cac7a885a906f6170223dc8ed17ad117e2ea89bc88972af455d851913e1104e18e832707c7156459b43d1a55225d21e3c9bb16660c7457443ab9c0628ca1d2c64f0a950e26889881680f301e481c438583da2d321bcc5250b41097e12f91a900ad0c0e208859303c90a561e3918685274adc519427b86f2151a11bc41307a1065e0c584e482c3216411b885c8183380c5eb407f88e2065a035c58f074d00760608385002b030400a83ed004201ac0b0801d0cfa47ec03f83d323f607ac2c8827b052319b423e427b8b520abc13d8c1f08221df43bf8351102e247c5eb427b8b2208c617184ec803b0fb42c8802102c214e48fd801c845b120c10cc6650959078e97f8c1e82c347ec0b0407f890e02e404c808f014a01fa0b0c59115364a44987406b81820f4c2de8f5c802b030400a806b0cfa029c05c406b87da05840f1821921ae01aa10ccfd90b1a01ae4e5842d0b5201aa0f1d18b1e56001c2db821903c60bdc3bf866d2606490a10ccf2b085a16a44ac806b9a72258c3c685510525005606083ed04320a4460183d303d60a4486b81f107a615440c280a7002a01aa0f5c48702f64b3c06a80df03d612e404781c28433058406083ed0042086411690d7000e08c44e4830d060508c62d48d3907c624bc3c484d90efe1602116c1610c020fb210cc0070b7a3f648c58573259e344c27a90c3213a1cfc373844a83c716a423d85c082c30304010816105224b4c8fd8a9324764c3a0cec21903950586553918b0b12001c4b68a7513de4c0c3bf9291182d0306060819d07da0584265830f0a462c1a0b0c0c117e101fe03f84a2818309ec1d583ed033a0a541c483a507ea164425e855905c6078c0b0892d01822c020f1c24917ad05861e4833d0832121c11680a50462078c0b043a58d06164425e4389890e0e942c88539248610ea14ac27b07560fb41c4845f0b520fb4216858b0aa20a522c5d0d70875117e2c5817b085a16a4243845f247a0c544e582cd259e15440f580f7011e06941d781c287570e241f6827b258610b45f785590755162e43d83f484f700841f6838904f617ba1d2cfd9259e07ac08b848f20dd09ee55392d30b1627bc1848a7508324a44445930f090a205c54d83af07861dfc532827b0749162e22c80070b1517be0108aa0871319a42fa819d07da1a1c2f7822f085a16a449a8c07149a15641c482f916a60f0c34280e91b1e2c1a2f7d2a10bdd1a1e3348bf08d070c24336c559169919a61f685f50c0310b42d486931ed603fc34a860088f711ec40a4603923e2fba2fac3ed004217d45584091814a02422fac4870bea0fd4153c55f054d17d62c58aa08bdb1564538458b861229d22c4c5930b1e27a2238c58f155910ee2168398833b0fb421d819d08e2162418b858b0bd71564605458b885a29442c983988b132fdc2368588854f120c0538693094e045c08882a68b130fb451e859303e1158e2ac8a4889bb164c528443b80420fb421d8aa084bb029c12e447188b211c45f844cb86122d4a238c317181d11662af82cc88770c5c55a43ed82ce2d8a05fc05f017d0e2621185930b52156448f923105f2396440b805f07721dfc05f437d8b260d9e4748fb285c30cf420d817b259e0b8433441938b26108c2d48815102e3f243bf8192854f11c401441938b8e080c7db819326810a4605383d3030a1a4c2af801582fa044400a41858abe197a0b3c021030a059a11bc7ff0bb1061653f85a923f62dbc954885d0f96247c5c34167846e059a086c5a91f9222e42e382030bda1c4c0c2810c835f1df438e87bc82cf00840b381af16f62e2c21183a70b1a164c7ec8a22835f29e453e8425074e163c53d41678042))))) (q (q (q (ReplayFast.packedGroup 6 0x34c09586290a3a2f82095c12b13e1048611985c281e71aec4c4404b929a1aec4a84037876a0ce4199402781e6009c1068021006e10dc614822f0b76395c10581830037006c5eb4037804e03cc4e88027041a2e1c18a8bee804f03cc013802f0b7a05741068021030e08bc61481a10d1e1d0c0908179006e012c37841878042154c72b8187035613f4112cb8104be2f420d5c5530b4e163c2df88151f8a23b46fd8b6e830f26ec476885b0eb2061a0aec15d004d03ce0798026833f44ac3bf88170ab212dc16241878dca09b2013c1870356009c614820d033e169c1128b3716e64c0c980842f04fe1df2112c321062a2c520cfc20d004e30a40c3819f1336263418489be804f06ac0c3819f044a08bc72b802701022cba013c5a7004d08961068021035607440c3819f13362754141898c8357061c0cf8955142208341858a1c830f06ac2d38361030d008e212840b03a2205440b881f1f8a1dfc3eb850703ce008c1bf8652844300bc21f8815102e3f143bf912b11da268c1908b1a8357395c1108225185228c40d58d68844b16ec110820d0b1e067c2d38225086e3c1410585c1030620547e28805045e23b414942258b1e28c411784ff0aa6172a110c5bb1faa08340108441033e28342128225045e163c4a785a709aa08843e8827f8aa20d12112c58f0b4a154c110c407088203dc50683b1129d083e4768a24833f486c107820d033e218c910802104422d1c5c1830917d508860e8822504422cbc1848b68844323b47dd84d4841f0834010819f243628cc10792211489083e476885f0fae1354110419f8b1e083401082872256103c3be877f1f8a1f4c40b827f041e10fc010858f0582109414784431faa067c1d785a30b82154414a42c1a60a107c0d0930708860ebc2d3917911161bcc2a883b70396026416b4295814e072a147c4d516d60c24598428790c60834910921b050e28ec50f830914250896106921b16e62f1c1128e108443218c51c420f90c600bc147820f041a21ac910921b083e2f9459c8b7504422f22107c021041e2e92147c1d10b4a154c284818702da486c49f81830cfe2f1459592510efa1e043bf856d0b92205c18285be850f24fc0c1867f141628641848a308507395c4da8659066d09b61da872884bf1b941da8642844b2cdc2628bc681a7177c0694187841a008206cc0d9256600a20b3c18b0cfd04e612f896c820b380c5e6400b885a39640c38699020a002c78f402f869200bc010801d0b4a04e423885251552059c2e04139827234f479541bf82063e020b3c8151f8a37ec0b3400b8dfa002a09cc349005e00740b3812d885a0e9a095c3230636280a075c41b07aa04ac001917080f320547e28a9b11da2ac2017c079037e3f642b78573257201e40df812d01d61104017820d0b7a1d24112845915522ac41368e4902720ca42f3426d825a0f54785924f04da14ea112c7d50f9611642388aa9050e2ac20dfc20d005e03ac53a81a9864225b2095c3d508360cf4714847d202235f401440eb805e08349668aa0808707340e18551265500be03c802f00864b9c7ec402f805e469c2de87430af2010e03c812b01d61a04021812d87920b82021c557008503ae095812d0aa201e4166802f069606a4204858317c20cb407541a982564b34236412d8aa201e40bd8225059a10f4017412b80f204ac2d482370b820a440df881482574b340968d3d084610242d485c101ee0a0c0958814825b16a465385c1102a3f24218874d21ce1bcc0c1812d03510a0e20485a90b8201a41918be0846f163c5a642258aae0dda10ac367167106be2118c1f035e30720c9c33b084610442c985a903a6170440b84c7032504362c9833b0846043410a8350837f0cf41e4866e83733fa44ea41558b1e156421184090b52170491880f71cb2207c191831b01fe0ebc0c187d71406461c8038be080f3083403c815514e905fe40a8069225e282a0aac0791e56285c9668b3d12f619b421185a90b8203dc40a80bf80d20ebc8978b3280f3083405f89ef0822074405f80791e5608349668aa1111619242428425102a205c379831b0efe29940f683db05822a6c1bf87c6817f01e479580bf0b52170440f87d7102a3f249668a3d081248c42e3831b01fe060c5028295200e28da005c5a90b82205c40a81d31cb21a6426387c700be002a05fcf2b00f24b340aa80bf17dd05562d485c1102e1dfc0f68411102a3f241a4842324620be42e382c100be3f149448154817f4b342d485c1102e1dfc40a8fc51f92244c218930f21ce20ec94480be80f306e403c9243023a15442ac85570512301a03cc12f00f206fc09785bd005e08940bf80ab071608da112c12f005e16f411282830e8615e2141c0ab017208da112c12f005e08942de873f046e0a0a112c12f0d0206fc795822485070c8451e42778fa216a417741bf825e08349488079805e06fc03c82770b524c0479585c1102a3f1421a8fe9045e13b412984ce84ef3cac03c802f06960a420dfc0790b5209dc19081be84ef16a40df833b142d097e98089ee84a3439c002883a82ff0f8c19d80598ab22842017c17f00b200bc9669323090e028410984830b6e022c1ae4225a6061dfc17b417f80b205fc96689c282ff0164017817f044a4b3465381a8844b05ec20d833d079243820bfc05902fe16a496681bf947a) (ReplayFast.packedGroup 6 0x10c410b82508047102c1d4852d0cc5002e01780fb004601a4005805914722cdc04483050efa3f247e2828921ce2d042968bea8113155c3498bea80b31564005c02317de008c005802f00d216a404485c1102e1dfc02c88151f8a3f2407d843121ce1eec3a681830d2a1bcc17892891475002e01180690b5202242e088170efe032c895802300d216a404485c1102e1dfc40a80270015032e2d480890b8220547e284310f761a540b54069804e00bc1704059860a0cca011c0fb0046034c02c810f00d2102c211805f877e029c46c40098816164c21185a9225605b43be877f01961c4c7e4810d102e0ef42e38203087e0cc402f80090f4d01a62c98423005e2c8403483ed0ab20e62034c02f164215642058593084616a401782f90b820ebc40a8069225e2c6a087c0590846043c0cf816902960c240aa812f035e108c0c9415582aa2df20a5c5930d5a108c2d4812f097e0c2435d8fe502961f420d5c309030d064e16082e50b261ab421185a91f923f142e387370a5a3f940a5c7d502964aea0c3c40b09aa04343e841698816164c21185a903a60be42e08815102e1dfc0f281e7069a194a087c059005e2ee42ac810e8297102c7e4810d030d043e184819280b3052c86b810f00b200bc14a8a08825716a4376410f8296435c087812b052a155c1448a44825716a4087815d123d043e21185a9005e28a4087818304023f24095410f805e28a40b4810f06120fb20b4c43f0c4228aa087c02f021d052e211814b02d2163c1608fc5084616a435d8739205e29120b4c1690296108c2d485c103560b0421185a91f923f142e3873708f214b42db8a44835716a40b4891e830f108c2d485c7049e080a0b4c14b02bb108c266414b8b5200bc514812b1f923f140c3855308f216dc515412b902a247a087c409103e1f5c18d89f50c52401c51240d3804603ec06990d70256043c0a5815d169644ac3be877f1f92205c2e3843f030642dc5a8415d881616a4097815d167e235c61284fb102a205c93f83171f921dfc0b485c682bb16a4895877d0efe3f243e98817062e0ca42e384d5184a2c4c55f81830c522cb20a5c0fb0046034c86b812b021e108c191814b17f605561df8c1c829704ac86b819f021f102c2d4802f02962c7c593810f1849052e2d4802f02ba17041918559176d04ae2d4825f0296283c50a8c25102a207c7e487d70652171c26a812a8297435c12f82830646158a069c02301f6034c0aa81ab04da067c5a5840b0b260a3c3be81e7065202f40a58ac0851f108c2d48fc91f8a171c28387390a5a1a548c68b4684db008c06980fb02aa06ac136812f06460a3c1848b84851f24ac2058593084616a4172828f0fa21f4c7e4877f0b8e080c0b4c1e502d2079a147c8d5063613541d78aff17aa09fe4a483f70fe109b62c984bf084616a4097912b0aa61df43bf8fc90fa6205c18483230b8e080c26a85c3049f017c28187f500131db43bb80088357055401781ab1642154c3498b228393155c5d941ab805e06ac1918bb6835705541918553005e1a4c5de415d8816164c017810f902a205c40f8fc90efe1f5c2e381e511aa060c0b183af0392043a0aac40b0b26108c2d482f91cb217041d78183102e1dfc89e81e4821f043c59383291571043e191852681a7008c08780d31422154c3498a1281a7034c1918a4881a7008c0aa80d28257060c095410f84be0a0c2c784dd06462842011c02702ba06ac1278023021e009c1368a7115460c242128a7b183a0c6c1d88a5d09ee2a52136c19f021f009c0178559150d008e2c4810f0045093e01388a3004e00bc14789e08357009c13681ab033e2aac1918a708357009c16689ec82bb009c017815d04fe06ac127819f14e20a4c1848a7a852742f42db8aa884ff009c149802282bb05740138693155106ae4f485530355093e54385530d262a220aec02702ba09b20d5c69313d50576013858904fe057453885152255057613f819f06462aaa07dc027005e15440ae90d7035603ec16b85a90b82205c3bf833681f706ac0ae90d70aa2009c4f285a90b82205407d824f143503ee0d5815d0aa2435c01389e50b52170440a8fc51f920bbc21889530d2a03ec29b4337860a2cdc199d12b16390c1660f830317c605b45d042ef91c2094c9548a308357057486b855105de16a421185c1103e1f5c7f281aa85df05742a880270046435c2a88232821f067c2d38aa30b82207c3c28c1f14e103ee07d8439021d0b864f282d79506067c54f42cd804e0c8c4ee415d8aa2009c16680890b4e170440a88171f8a1dfc005815d0f7610c434a816b050f44ac5f7416b81124634143400b9f8a3f24044812f005e2a0c5d18a27163a23dc3dd883b21ce0c0c0f684110d2a054c0b58005231a0abc5d2835100150b362a881ab05263cac14a42c18fa23f9214ac4230b52101c3764293804e0a3e2c48233880e169c21286ec8357154401380230b52061c2c98232830f108c2d4802f145228242c7860d081201a41cc80f703562052011c02f13c21624534888b084a0c24011818712a50a1e1d38a3a8507108c2d484071cb203dc0c183b1077a04aa13fc9dd064627b2119c5c1102e1dfc119426d805e2a341918a6884bf00bc5168323141108ce33c934083570fb41d7912f1449061e18d83ed15021a549758a5682bb27948958a9e8257)) (q (ReplayFast.packedGroup 6 0x3fa437b8db910b2216c42e816f0ffe40343e5851f256e14cc95f8189216503ee01389ee81ef3cac5df85a5151e032e47485c080b300bc0978027019603dc07d819f00b2302a07dca4b149a009c01780cb00d603de556819f13dd032e5478069825e01a2064cb95150a2eb40b38bae80d710c40354069945e01645e14067945228ac0b38a2480130024033846c8013019c017868f03ea3cb42af8067005e0024013806915410026033800917d101a65f88bef17561b943478068817f12a436540898dca0ed433d40698b2216f43a18fa102c23fa2025c40d0446012a033c06900ce00240178089017e164421185a90cda00bc85386ec817f00bc59440898b0e2c7c59f858f011101a60338027001229bc2c885ed005e08cc5344067819616a4064859100ce03dc0178069081202fc28b84230fa23f2410180ff0b8e060c7e28551077e39d4283869505e901a619083230b5226b407d87d50f9601a207dc4090612401c18d83ed134632f44b940f78192019c01780cb01ee102421185a901f60efc46a87d11f92080c07f921c81f71644204831b01122c0207bc591084616a4204831b15be03ec5dc8559246203dc07f8309075e0ee41f69187173d03ee0c181a707520ee45cf40f38ab22ee2065c067004e00bc5478aad0d1e4a44372855f1e590326017802700122a9c204923d17622ff4044c4230b52022205fc409084604aa033c32100ce08bc0048f4b0aed019e0138009005e019c0648387180e156405f40c9805e009c00480670192155c05f40c98b1e164435d8bac817f48c407f87ec80cf169c9698aa90b82207c3eb857703222a22004c0270012019c2d380c90c0602fc35685a7097e205440b8fc91f8a2a840e98d391076439c5a087bb01fe040434a863301ce329c3d7852f0195039e335869b096a210205fc5a7017e259421888151f923f1441d87bb251203fc34a80cba31a08ba064c0670b7a1d1c01781f523ed02fe48f89be80cf03240338027005e02fc06585a901e608dc073828d0b8103ce203907d1641039e2d482370b86108c09d8202819729c42c785ed111502fe0648067004e20547e48a75121a207c3eb8815005e429c58c80bf11a903260338009004e25744c685a90846032491f860c819300bc266898480d3247c4d440678642019c004802f00d2032c13b80c88197108c2d488151f92130c10140c98b5200bc48f8191135101a611788dd102a10fc35d89a880cf002401381a880b7169c21280f680970ecc1ab400980121dc41f486d702e603b4073929904260522005d1490ef90026025800b0012019c07f805a80cf002c034405b805e20ec3c4877f050e2eaa025c00b1479008e32e8a388017012c011800b0b52002407f842304063f2419d802f019226ba025c023004e299c0058027005e012c53480670096009c02d8a73004625740178a6909aa29ac65e832714a5016e011804b00b5019e3e9877f225629c202dc027065a2572025c0230016009c01783210195008e00480230b5203fc21182031f921f4408e804b1fca3f2440a85a9005e247c590404b88460c247f283ec8047009c53a8023004e0c2453f4023823a0022005c00901fe00bc00580230b52108c1018fc90fa2012c204832111aa0efc4a64023804e27740058321128d002e004800b0b5203fc21182031f921f44017811d0046012e7f28a0880470c240c883ec8017002401389dd023a0c244ef4009804e00bc00580090046164c025805b14da262459a8b1d0b5213f4090405b804e002c0048023009603e4017805b0b52019c06192fd1cfe13f409a8ba101560284575823b0be1019e2d4859308be1df43bf8fc5102e17042a88fe9051208ba02dc02f1506259411a8a9c8097008c2c98009004e00bc0258a6d163a019c02d82f680cf164c10a404b804e00242d380230b26002c025806701a74bbc980877f05ee1a02033c02700160024011804b0b2600bc1be822f05ee26fc3bf80668097169c4b2804b2601016e3bf912b166d012e3498680804728f4004c04b00120cec013800b07e63d42004c04b0b26002c06985a9005e00244c2815d0b82154414480f313a9002602d800b0012034c025802f0046102c2c9831b035603ec9a08c1f0be64bd413189788047164c4d380fb183d0026069804b001600bc02d86ad00462614004898c8047164c017810d0612008c07d912b133503ee2d4877d0efe3f247e2881705ee171c28380fb0b81008e017810d0b52073c4ea810f075e008c242410f8356032489782211369043618d830912e60fb435281cf25d6275470189a281f714b44ea405b81a6012c005802f00b626144c88317030e260c4c38329021a25ba02dc02f01f606ac02d831b064625fc4dc810d879e09fa07dc3231359034e025800b01a5012e005802701f6012c07c810d084600bc1908a09141e101c2c884fd0a72087c9a68481140e05c4098869506020a5c0bf410d86422772025c00b005e009c4a3804b045e157c14440fb81f6002c0178153021e282418a8a07039e04320a9c0fb021e0cb450a414b8a5a08ba087c32101f5043635d822e81f7009c00589470b5200bc2be894d009608bc1df83972319034e013802f019725840cf896881931df489589d081130efc1b240598b52164c2e081f1102a3f2487388170efe164c208830303da03240a98fc903a6) (ReplayFast.packedGroup 6 0x29c2c9819f00ce0e9c5f5855f0906360417384ad0c32142c32d81ac80cf0efc4884035802a164c004806700f20fb401a8a8e80cf002400a819f028e2ab201ac42f01f5008e0cf8bee800b169c2c984311cb21a6498785c1074e205440b801d0efe00141f681f1173900167e28fc90b26074420784511e92085c057803502ca041c0024015801218e400480a702a2038406b80f701fa051c07487ed01fe00544f38f81147d00562c88009002a029c0a880e101ae03dc07e803b028e1fb407f8069004602b451e902900e6019a056c9e113ca01ce05c867c804716440048015014e054407080e90fda008c33280ad205201cc80e8819244602fa056c009002a051c05387ed01fe00ec0a880e101ae03dc07e859100d2008c4f786650b7a286c51d8d651bf61a5442c92c90ffe02b45184023802a029c00487ed01fe051c01d815101c2035c07b80fd00d2169c07280232052032c50f89ff16aa28d2065c4310aae4a2442d87c1159a27dc1e080cb1465008e50d8a3b13f2155c1e0802281cb277c0728b5513b501a608989ef2462043c0344113884a169c20383bf24ce27ac07989e8821b0f540ba844c81cb279481489e281c70f24071403b85661a9408e92e5243a10e48504015821a002420a8015104603940f783c50c6d0056004810d205228dc01d8015021a00242de873f238e492c089403b8076288a089c9ef140a16a45aa403b801206540864037806e00ec0de40fd8a1a03f2087c5570039043608686390011043651e8a51002a043c795810d062e288a086c009022613ec08641138b52101c93f85c301fe0ca440f87d711aa13541d782fd146d043e004814713dd005600a8a5081f70e9c00e401581f600542c884fb021e11941f6410f8b52309440a8591001235141184015945e043c1f680151e563c140f8410f8012043652180e9227103ee004807913dd02b61e780ad147103de093809300c902b63b28163038602b409340f38aaa1342075c17b01d50056292801481bf0fb45b0401d86920072069c0d7056901e608c802080d33e04515403b8306049200dc2131fa200a2004c01b169a006c004858f00760e74148403b805e2ca40cf8a16804f103c034401b805e002401d801b004e2ee42d481d300f20e74064c40d170e10045eb4079881a10d41ce91a517ad009e01d8027155901662d488f2803700ec00d8027155a0164035cf2b0b52034c52540598036274401dc009004e00bc3478059007601ac03c855f056101e62af84170b1e2a3c2d48559123e258c40a83ed25ae0e741b7406b805e002400d803b135e490c064403b80b200ec035855f005e1a3c158406b804e00bc54785a90ab2044a02cc01b0012009c017822f00b214242a9807900d6154c06f4079951e09541ce8b9e80b3006c0178009004e016411785a50aa64c042c78a2f027210fc4b180791029016601789af033e256201dc01b00b216a448f88151f8a00ec0dc40598036009c017805881bf0e7408640c9a0d612741ce89ba80f3288c06483cd225d01a62c7816d00d101664b0819f128d015e02b82cb1d29015e2ed8f56808749048c781cc80370024017801b0aa2010c02c92bd073a03cc05387ed01be05440e4804907ae19d403c80570aae2bf202cc00900361544013802f01e6029c3f6815101fe02f402483cd07ae01e4375805900ae2c0202ccf2b14522a1c5cb85a9085223941c24057844639141398eda8093029c0ce865e8087006c2f5800900860f5c00d8559063e2c02021c01b0bd6006c2a88009014e072c0c18043082e420c01785bd0e7e01249258e430cea4b1401b8057078d012618683ec8087002400d85510092016407b80f305c6010c1e683d701f5010e053864b0086069c2148bd681f716a407d8bd515fe2d545c284351ba503ee05385a9081a0d0407d830d04ba2df207dc59306de1df461640438b2616a402181cb02c6060c820830281ef0164024801b0012009c07980a7081a154407b864b038a0ebc1e683d702c62a541d283392552088c1aa40f78306069c01b8a9481e7156400d40598036155c2134049803600bc079401b8012006c0248059257a037e053855f0fda054405a80df09720714113825b091611d433084ac80f301d409f40698b520e242e040598012016400d81a7079a192a02cc02700b203dc795802f09e5012600d8009005e16f4034841707021cfc9258e430cea16f439f80a70abe36cc0248b0d061a2b4a034c0090b7a1cfc909802f00f201a407bc5a91e5603242e0819f102a3f141f040c99496127c51b4079801216f439f802724260166017810d151d006e004802f00b201e4064839d01ee006c603849f17b9006e07d8bd70316006a07dc5a90b2203ea07bcbb9177e059c5cf40c9805e009c02c8079019203dc2d48591149a292c07dc6e51fd2216442e87ff0f9617642df4079801201642c88027005e03ec1ce85a700f21702086caad093e2a6a07dc0f713de2ab43098ab081971b940448643143103262d4859103c501660978009004e00bc02c92bd01961ab41ce80c9154e2ffc91e810d17f9032e0048059257a2ffc00492bd005e032c5fe80090b7a105c95e873f0496390c11240cba57a2ec202cc027005e03dc02c819f180e3cac2d280cb155901665258a4d005e009c02c80f70d5a3cac09780fb021b14242d286e50862))) (q (q (ReplayFast.packedGroup 6 0x12ec03392e1005a005c01380eb0ad500b6002806725c2106c00b82b3005a01ac25d80278692009c02c406788a6019a04fcbc3151e2ee456f8b9f0cae18aa03cc5551771019e002807900ce2e6c37d8017041a2a2c2d68429013e105c8418bb50dba0ebc2aa92ca813f00145cd8a8b031616b437d8ba717960e42033c00500f20e745d3800500f226ac03383211649019e00b8067000a01e44d5808d800a15a203cc0790a4a0226002863c80f30e7403c4087884a17fa03cc0050d762fd200bc01700f24b845b180870a4a01e493485a0810f021c03c92e1002e06fc547408780f24b8400b89ae80ff00141354079800a005c03c80df00b6267203cc079005f00140174079802e00141358005135606fc5454073800a302202dc0050975016600289ce804f009c00284bb12d617dc4db4027800a2e6c2fb8a8a802f005c0138005002e00be2928e570c79009e9348378804716ac0794021800a2f6200bc6bb000a005c01080230b9e2e3a011c0170042173c00289d71566040c0028c0903fa0e745ef4021802e00842cf900b1f7203b48a680dd02c605cc0148023004e2e445c38a7f16321554372808906b62dbc56981a30ac24a0a013c02712da0c6455a402780423ee401380211f723734244402793b20c344c94023800a00847dc919113ad008600b802124ae058c0118b8714fe1ff45c04023802e008492b8163085e008c55386071559008e01180170042495c0b180271b9a302a013c42f0aaa1b946dc86430b2a0f04112836915f5008e00b802124ae058c4e8896d0ffa272a010c00513ae304418c8b8e802f00142298bf4801300145fa4007a432001600b820d000e005c9668021000a164c00480230aee02045484023800e00bc00b92cd0b7a36ac071400986fa0082002c023001227bc003802f002e1ab4010800500460b947018027097e1a1429e80e3129e02bc1d5402781720082004c02313de001c0178017259a008c2de80211c061d146a08a36800f00140048021000e016c0048059004e008c00b8bab010e3714547405b882a211c2d040598b4e009c02c807300b626a45db821b015a2c82039c0590b26169c2e088151f8a009c004802111da01cc20a8847173d01ce01380590b26169c2e088151f8a00844768073102e1dfc011801719f609944b08a8d065a0a62039cb9313460cb45ce405b8aa6008202cc027004628a400b8023004e169c2c7894d145a14042e188151f8a00841078cfb00b22782013c0270aae0082013c0231e56009c2d385c1102a205c7e2877f00b60084895847a80b7008c79584ed004f008c79585a70b82205c3bf80732256103c00b8009004e01e4212805b12a60ef434a8ea3160101e60118f2b0b4e170440b877f050e01ce0118f2b002e002403c8407084a016c4a983bd0d2a3a8c03940798012008c00b8801147901ce0118a04804f005c40080088047008c03c802680d7075c0354027804e109400b8009005a4b4c1d3802080d705ec1e491710006153a013c027002e0024016802100d6020454d406b8012019c00b4027802e002401680271541008e03c802100d616442c78e03179e008c0358017001245040848327073a4b0c035c3670041019e20e81d711fe1a941598439075a3ffc12c80ef00e20b6a013c1950011008e0028017001200b4010896d0862144c1d34017802e00860028066802f005c013852503fd005e01380170012395c035812f07ea30a42d04017802e01ac097800907ea009c01086bb025e00241fa8027004228f40118bee80d7005c217800500e6002200bc017004f0014035802714fd01ae004806b07e901ce04683f480d701fc013c073017e02ec013809f00d62c5204fc431013e0fd2013c06707da009c51140bf934202ee03980091e5604b41fa407380f201cc11780b9a47a0d9a04fc09f074d02be21885a903a6163c2a985090e9a1a644a991730dfe040407340ad8aae0fd2046cf29074d021e4d7833b145d009e2a98026802f005c00440799f720022039c007001101a67f5800080cf0fd4004401780d205cc0948067002e0f7a034c3ff011a0fbc20e81ef07f207ca033c5bb02f205cc09480870175017e18c832506562ada01bc3b3072500d625c92db0051008e28485570589002e00582a6800b18c4002401d8cca454200ac01f0219001600480232052001401a83ed085a00542c98009074e007406980f70fda004407f80fd138a1be45cc4005800a16a400a859308621fb409380ff017a080c86a84508017004407e4005800a002401190290016029c00a85930b4e034c43180f7024e004407480fd154a2abc53e8a9709f62d5401b83d714bd001600a8009004640a4005812f0aae001400480232052017c217842b10c629da02fc0090046155c2d280150016029c2c9928910b221743ff87cb0bd216fc0a880e910c62aac27d8aa28047002c00a8593006a008c1f68067003a017c5d4820903e1017e18b8bc2804700d4218805f0046005202fc015081e017a033c43100d1002e05380150b26002401a85a900ce40a40a8814f017a03fc00583ed085a080c34c878d0aae217400e92a9173d002e005845080cf00d400a843100ce01cc0ab801d175501ce01a806707da10c4053801512220f0c0ab801d002a029c2c9843b0aa215640e4822d15b101a60ab801480cf00d421880150012) (ReplayFast.packedGroup 6 0x464243810b0122044e18380ea821b0aec0728dd700e5042e09483d300c607ac06b8411019a16640f481630309041e0e883390bfa0e3c15682c3048a4bb479d408981a60222080c063017a031416f8131025103f6278812c81ef146c197408f811e04e2032cf3b0d660192079c5e502bd03be3728c0a8093158409380a70092053a076c0ed04fa0a2c7ad40ed9f0a0a047a940e9825e001a063c0c5018e285a070c30900c5034e61480d30aba00b407080d30aba016a070d22101a6157403540d385424884059cc29000d029620c82dd05f60b6204ec5f90ccd026e37b82068133119c7a384ac80f3008c0fa407782ee49ca03ac5550a120afa032c6bf1f3900ee00086f7045d008604d82f307fa0fac0598677004100361f58435089204741eb83d3016619dc0ed81dd04260ff41f581d701fe0034014807500ee00ec03282db213e0274444896e80cb0f5c1e683d3075e076c0ee821303b212ac2af856101ca03bc117403ba652453c1088c3704ea3082006c0b30cee0ff41f5800d01360bcc010cc1305b6137a00bc1db0afe16140ee8029097201dc2a340159852218c009c017045d001e03f802c800b001c00a863900f210640a380a7000e001406987ed012603dc093811d02ea004c19f81c306e20db4816819907f60b3c70a4015800a192c0698020800f034c00380150043069425c819b0131005600380050c95001e20a8005210640a4010870b000e099c6d781210d6204b2003d029024204bc002844120520084385844f0e7e1ab40038863076a00ec0a780ff022e019405280f3002a044a052c3b50b5e0294086860f24a5029600a80ea807702940754007857a3df419a87ad0ff60492002c0e1028e0014003902907ae0e546d780eb0042048407281190b5e10c40c5812d075e091c1688ed10f8606dc3c68205029d001e002863901c201e41ea83c91b5e051c3a180210e1603a47ba8273014e39f2002c03b01da038400280a507ae48dc03c400581c203b400281150e7e001c01180dc800b032c00240f581ea042c35c86c11f5903be080928f01dd03b61ea83d30fda047400240e9820e03a407980ef05d203b2070c0a701a605440a780e1022e03f40144139836e08a2002c005056d04d600286dc8263001480a412d800a2e3a095c005182104a60028c00824b00142824121800a2f7a08dc005169d04660028c0c82270014545410f800a2c92086c005177504260028b48820f00145814101800a2b6a07dc005158503ce0028a6081df001457340ed800a2bc2075c005161503a60028a0081cf00145c440e5800a2aca038c597131d01a6034807081c716747ec80668173156c05c40dd81ca039c5f880e301ba2a82071c0e501c6039e002857117ea0d3c2ad8905215203fc08d81830de60e0c55040e5800a00e45fa40e397e200145fa86f70b5a2fbc2848555014e15842298a3d1682216442d87ff201a17a46eb853517562f340c183c9039503760028bf517de15542849269179a1bec2d580dd10b64034138853481bb00145fa926911da2f3201fc72f0e6200fa06dc313061e2702064c0c913e2031c4fd40c98186031455f4095825e009c00b83d5073e05ec117833f259e0ffc06d83df097202540e140858d860b241658e9280f30024011c023010a2efa011c005004601e406480dd08c218f206ec00506122e3a064c005017e03242d580f3148d032600283bf0dee0372011c0e300f20394934802303a249342d580f30191008e926830900462872072c0e300f249341848b6281c701e435d86f706362a3c56f919f2439037e11e85410001026604c806480f301e405f8005181a00142d580f3181103763318ab281af001452740bf800a2f0203cc0bf177e035c51781d1084a4a2442d900d0b561bdc03c8bb9151e16cc2848597054a14cc25889c508ee22da06bc147165102fe06b8b53084a16ac94480f310b61f0405f8a11084a4a2442f87d7077e212453a40bfa4d2493458a8a11017e2cba06bc0d7010b29341df8085180d035e0a385ab01e6292c2d580f30dee0efc3318aac80cb01940a840bf83a2181205dc46f151d02e62d892a2816f394479984e31de902b60568279188a3e1c38e8fae815b1b843ec8c451f4a1c8c7c440719e5a3ccc38c800080c700145ab402780ce0f1400b822f083a009c159843525ae0e74115823f01b612e405d80b6804f114c013403596021b9456f4027800a02fc05d807100ce0f147dc8017045e10741ce86d51b660d1c23a82410dba032c03191c307de0fc416c80db004e00d2031c0d7078a107422280b9015a03740b9819b22f60a1403182da81bb107440e83df05b1035e1e2841d09321f8424b83f10965032e0028672803f007c07e40b9800a02e404b86af161502fe05d807100ce005c117836907ae492c26086d509320f7c8c9873f0d92204a057cf2102863942038c067078a005c117841d0d1e02ec057817300e202fc1ef881d201205dc0da9287232502fe05d801724de08ba038c017045e02bc0b984db07ae492c1f7873f09de13041ef9009232615c42b78071091a151205dc0170abe08ba05cc48b012e12aa057c3ff083a07cc0f784d702ed02b620e85710a1a07dc115406b800a275a033c02d00b3167400b9273045d00b6002868f0dba1d0c7a14027891e025c3264017802e0834002806725c2)) (q (ReplayFast.packedGroup 6 0x1fc7288137027a01bc746403d806600f404b4035802a001c96e4033802a001c96e800d000e0d1c6f990170066204c1e9844500fe3d0a019c05f082a3efc224807f005a02ba014cfed1e0e1c7479640198002266438e871b1e4d003600680070032171400a84351f7e1a3c2248ff51efe0164003812f0d12023c033832500523a143918e888053031c84b8b448033005421a8fbf0d1e003422483e91fea3dfc02c8007025e010c03e807f1e0e3b9413e80190d123a3405c80c880333c1c0218ee504fa071c0e6906500823afc04a8e8c801b016400a84351f7e0b9400383d7005a020420a82b3053a03dc03e85b104561a3c00681c50066116c01a80b71d7d003620a82b3086a08ac1eb81b50032152480c815b03aa0034014408187ae00b402c84351f7e1a3c0408015000e04bc728813d1d1a425c07c408187ae00547df8035065601cc0334059802a04bc02c407f806a0cac0334015811a0024074807f012245140408014812303a4077809080ff00bc0724015821a03a2003c561025e001c097855f0026158407780b1002a01fc096830b014502c6059812f0abe004c2b0807f01de02c4051c1090146285a059c55f012d02c618e812f0abe004c2b080ef0162039c65e80ea816304bc095822f064a042450b807f01471874087409f8dee025e097822e811f2154790402f825e034c117802f24d2149403e4087825e04cc068405f80be021c58b831d15a1021e1858311158900be097802f016608ba040c30b025901f609781f880d302ac01640618906182a016c02d00fa01cc04b80a107a606dc1e681c1010201841bd80670d1e01dc1a38b0d06ea090407d4061805a01f40408395014e01cc1e981b7038208bc033868f010e018424d8068810f03543388fa8810300b403e80870102029c1e981b7079a070404783950cae3984117868f013e0cac0808faf1db23ea424d852b00c1027e05d86e50181023e016807d012e02841e981b7079a07041bd927500ee18241a3849b04823b82043c1b7005a01f47308a65010200b403e80a7036e0f340e083af15d23104083822e810301f401683d300e62f0c03e81b7005a070404081070729020635680a700fa0f4c0db802d079a0ebc7308077013e08ba03ec0870102023c01681b7038206ec1d780a7022a49d406d821300fa047415c811b0792038c2ba859b023202c4831835f06c6000403b84030146040429f841f022d038e01c802c80fb070401680a7010e02040db849501c608bc03e870b07921a3c07e411d814e0204043895e82371a3c0588aac823327a454f8119152902c605881de823310844b6811793a62a9a08ac1dd03b6084a089c0f320c103f605d8f2d01fa3b22040c08f005a07040538113045e045408b8081075e038451b86bb079228ba08bc22f01e23e0407f810310a61a945bd411583824a5c0164113805a06dc0e08107853e4132071c5b1092a49d42a340dba63e44741ec40d58a5614a476c408f805a038c0dd859d03e60f9c7b181c101aa49d40474087837607040db802d0142021a068c0d1020e25dc06d8996820f041c18c8aca81a32bcc08389d8810f16d410583ef209a48cc068405b8b561bdc043402d80b60f341e4802c80b7016c053806a81f7308c46f40098d5a002202dc05b01de03ec004410d81de018a02dc05b07b101de2ae807680eb109403a40db8622036a020c1450081042e09780e281e303744e140df83a20bb205ac0d3023d00fe01f818c812b0b1c270407d81be18fa030cf931f223b4c2a5814a80530acc20a84350805000e0148003092a01840a7806a80c3189c02985b30ba612442e640318ba649ca014c03109f201842bd8061000647f401484e909221734035403180a600c4030800323fa00a4248807d09d21732014c59b09a600a203ec4eb0d9603d409540298af601aa001c495264a04bc030805315ae194403e86270006042c05a8029012a134c0788cdd1066143c27582ea81e3014c030810b012a134c03e80b501e207846174095825e1c3c04a908a821712543114107864e0cac1888b78813b02742574005800a01aa07dc325065603ea080c6f713a903f62958f1881df001481480ee81ef10548b091650c2a03da077c06b01cf0024356808c81c31bdc33140738e7a2dfa033c0ef178500de09680278226018a00ac0e70616046a004c037025e002400a807f017d005609781210692019c06b845500e50026090801501ca10a400483d7006e1be42d7873710ba1e340138ccb0259009e21a90bf0fc202fc6e980d6802b002409581211852005421b91cd2496046406b8fbf00c61bec2d581d1017e17f4476870b08560ed4157885b025a1f040834009806e04bc03f8037001203ac09083bb025e02fc19c8091057a105401380d701c20acc080862f00e50386075831102590246075831d00c500260758327001100de01b804b80d618c4004812d000a038201bc06b0242024405f803702320ed419c916b1882060c49f80e4806f048403580910256042c1eb81210df202fc090800500c603ac01b87bf0f6e012a01bc0eb006e0482025c135009500de01b80fc821730a4072842903a6024405f83b506720014031840d0b5e1be439b87cd10b20abc3db812d08d2035c1ac80728123001403192cd1f7e0aec096841f01ca16bc37c873710b2216c3bf900d021a) (q (ReplayFast.packedGroup 6 0x18940088cad0d1e007601584eb01ea115c00e402b812e009c00f800500061fb404087b500b20052011c01f000a07340e5805102b201ec16a81b0803f000425740098bc603e44c9803f003e1c7401e4001800200ac002800907ae008a004c027005a000c000802b009600140048011006e148404e8043009a014c16e8014805b000430c84a6805700140798395094e0734028807c80030014001849300020e5438580f3039a072c1d0809d205247ec0274001800a0004011c0490075008603f801e8003124c00183d7079a431c04e90fd0c360014000809b0d5e1c5472d401d80ca019c3578b0c802b003c07c9324800b000c00a801d07ae00ac0028090803b0054001802b00de00c200cc3d700590056037806123c1003e0318014800f010400380c70186290a003c0350081001682d8619011d000e00c807300062a84023800300e6001c5f480050dee00bc0628599001e03fc081800500e62dec3528b41020a216421c877f203e0152007cf810009001e0028073005e024c51e8003803201cc002802f012601ac193800714ca02ac3328057095e000c1d78020800f01ac00383af001e02ac332802300ad003e00e800e800f001c019800501c2003a019c06b0156199402b83cf0047000c2574007800a00bc039809300d6001c055866500ae12bc00183d50046016c002402387ba102c2038cc314490086288805a801f01cc002802f012604bc1938007001e0c544f986bb0872379c4fa825700420d0a00ec019000a00bc1938a65064e2c040388fe88033006472b85a1000b00641178023003208bc024800507920072002c01900e608bc09380bd00920ebc0028ab100662934117859705a60372019c00517d62f4c1248a44805f017c00e8049079200642d04023814e273200ec069024e02f403587ed014e01cc00c868f007200dc019802300f218c401780990d5e00748fe84ae80d3049c03580a70fda199402b84af09d613e4365405f80be015c23b807301e216ac03a89d080bf01cc07880190026256420589810786016a02bc06b0156086200fc2dd003d011e0358026803f015c4c9401980d6006400f8031839a120c25684a700a200c200fc06b012a012c050801f08ee206c0d3805f008d0066035809f00d201ac0d391e100e6199400c83d880ff15544e8407d80fe004203bc0cf088e10641ec406180e600ac050801f08ee01bc03e80950a8e069c023c07d008e0254252807f068e1512015c0ab003e11dc037807d012a00aa01ec2bd0bc603e4042401f815601bc03e801f012a00b4030849b0a8a185c78a803d1df9017e3638090803f007c24a802d1df9007e25084951e2e1c9403e806f092a12847c7808d04d21c847c8401989060064037807d012a021c2a280330c2e017c25091fd0062010c026826f264a007a02fc07d00de02542a2805f068e01f403780950a8a185c320807700be006438486db014a129c016837306e2106491c40a587aa1e7c10e407780de01f40be80950a8e06cc25380318c3200c202fc06f034e025440d40038552000c155401980de012c043803300be02bc00c80a31b01017e0438019014601bc25781bb036601dc891806f10250066043803300de012c05280af00be01bc05280692246006202fc0a500d201bc0e380870066017c02580af01521292057c6c9047202ac8ae40a98a8602b2052c06f23c2023c0438cad0086187c27c803323fa01bc0e683af038a0684025809500fa195424986c90a8a178c3799061014a0f5c992847f138641ac2028727109a1f5c46a896c81470144656400588a60012030c0610009027e083800480e701cc002409796fe0012024c049000901de03b8004806300c40024095a4ea0012049c10b000902463088004811f17ec002403980720012046d2a30009022692b8004810f49cc002408190a6001203fc5d3000901f62d8800480df156c002406b8ac20012031c73d0009012e2e88004808f173400240378b3a0012019c59b0009009e84b8004802b040401f4011a09a001600280cb0095002e2198fc3108d002611c915c800b002402591fb008e0054025806b0c6204b42198005004e035c05f800b01ca018c09480df079600da005c00b009610cc00a806b0c6200141e6809308920f9c037811101b200440cc8635074603cc121803280df48740a681fb0745002e00a800b00d5009e00a804b00d618c4096800506d2009a005c6930222002a025c0150095001600a8004808f395c0444043808e010a027c2a30552013c93d405f8c3e41ea02cd1fd05ba187c88b4043809a0542020c9cb12b203344c9403f95f2178c79d403d8e463c6201ac0c7168900ce05490f8805f2bb457789f90b722b52014c1590bb9007e6028992802f0f9487a400f831e2bd418e8b3c800f04bc0178007002a00a4019801f010e003c2d9870b068e005c05a84e70c8e1a7401f85d323fe1b1c5bf401f806600a400a80070e16048c00f80352649007e050801f042500d638584830b6205042fd827b009a12e2019c0150052001c14d870a805300540039275215201f2006c015000e00cc00683d7006a00f40148000807b117486286110e1500d601a9063000100d6019800d000e027c1eb84c10d1e4ad481380ab0b8a0dac1514033801a001c0198001006a00f40208019218e00a2020c007005e04bc1e9802d0d1e) (ReplayFast.packedGroup 4 0x100061d0404b400180d6001400080a70026000c11780070012002c42384151326276401389cb01f201fc744830d08d5002e00480030002029c00389d9000a0064227822f00261c2c0808027001a1054224843712da01fc0058fa70106464c3da806d032e26ea005c6b70d663e940578f3a8013000400c80a7000e3fd4002844f0012002c013800c801710d4000801908920fa417f80171fea001c00280a7045e004c001800b004a03cc80080270116011400840098002029c00380191fea42fc002844f0026000c01385e315f20034129918f1302002408980ec801b1c2c0074007804e001c0028001014e004c07c8415108e0032003c001014200040558015000e00340008019000647ec3478e9b20c2146c0054007800a00040538019089e004c0018007082a464c42380af049a1c2c0564015801a0014000801901e6178405584330c6a002c00d8e7104c1004607c80208003007c00083cd23f60e740e68029039500060008015002212b49308022802b00143854011800212b400f8027002a07141a9805d0002132401183d30f1600140018011006e028c00e8180802b007c00084c900460f4c3c58027000a000c0da80890056218c16a804d0096005423980768057008c0da808900f6007c00084c907a61e2c00280030362)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32460 : (runProg 6 (evenMask 217) (s32460,get4 s32460 0) p32460).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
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
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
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
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4657 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4665 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4685 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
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
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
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
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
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
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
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
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  intro h16 h24 h60 h62 h63 h64 h76 h80 h88 h100 h103 h104 h106 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s32460 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3710,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z747 u16 16),Z5083,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1498 93),(R (R Z5809 u62 62) u126 126),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2523 49),(R Z6624 u104 104),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z141,(R (R Z4044 u62 62) u126 126),Z141,Z141⟩,⟨(R u24 Z1002 24),Z5235,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R Z1791 u39 39),Z6096,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2770,(R (R Z6932 u16 16) u80 80),Z2770,Z2770⟩⟩,⟨⟨Z302,Z4470,Z302,Z302⟩,⟨(R Z1197 u88 88),(R (R (R Z5401 u62 62) u106 106) u126 126),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2050,(R (R Z6296 u16 16) u80 80),Z2050,Z2050⟩,⟨(R u63 Z3018 63),(R (R Z7438 u16 16) u80 80),(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨(R Z510 u106 106),(R (R Z4797 u62 62) u126 126),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1365,(R (R Z5557 u62 62) u126 126),Z1365,Z1365⟩,⟨(R u109 Z2322 109),Z6442,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3454,Z7715,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3765,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z883,Z5111,Z883,Z883⟩,⟨(R u29 Z1554 29),Z5978,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2555 113),Z6668,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u100 (R u76 Z182 76) 100),Z4206,(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,⟨Z1031,(R (R Z5266 u62 62) u126 126),Z1031,Z1031⟩,⟨(R u100 Z1860 100),Z6144,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u103 Z2819 103),Z6989,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R u103 Z341 103),(R (R Z4614 u62 62) u126 126),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u24 Z1215 24),(R Z5436 u106 106),(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨Z2158,(R (R Z6326 u16 16) u80 80),Z2158,Z2158⟩,⟨(R u60 Z3067 60),(R (R (R Z7465 u16 16) u80 80) u104 104),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R u76 Z545 76),(R (R Z4824 u62 62) u126 126),(R u76 Z545 76),(R u76 Z545 76)⟩,⟨Z1406,Z5599,Z1406,Z1406⟩,⟨(R (R Z2381 u106 106) u126 126),Z6522,(R (R Z2381 u106 106) u126 126),(R (R Z2381 u106 106) u126 126)⟩,⟨Z3505,(R (R Z7816 u64 64) u104 104),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3824,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z933,Z5161,Z933,Z933⟩,⟨Z1606,Z6016,Z1606,Z1606⟩,⟨(R u113 Z2603 113),Z6766,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z256,Z4292,Z256,Z256⟩,⟨(R u24 Z1098 24),(R Z5320 u106 106),(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨Z1925,Z6190,Z1925,Z1925⟩,⟨(R u24 Z2859 24),(R (R Z7200 u16 16) u80 80),(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨(R u24 Z369 24),(R (R Z4714 u62 62) u126 126),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R u93 Z1287 93),Z5475,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2225,Z6366,Z2225,Z2225⟩,⟨(R (R (R Z3312 u124 124) u126 126) u127 127),(R (R Z7486 u16 16) u80 80),(R (R (R Z3312 u124 124) u126 126) u127 127),(R (R (R Z3312 u124 124) u126 126) u127 127)⟩⟩,⟨⟨(R u76 Z611 76),Z4855,(R u76 Z611 76),(R u76 Z611 76)⟩,⟨(R u60 Z1428 60),(R (R Z5645 u62 62) u126 126),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6558,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3575⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3984,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z985,Z5203,Z985,Z985⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6062,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u100 Z2666 100),(R Z6805 u64 64),(R u100 Z2666 100),(R u100 Z2666 100)⟩⟩,⟨⟨Z285,Z4374,Z285,Z285⟩,⟨Z1146,Z5352,Z1146,Z1146⟩,⟨Z1975,Z6244,Z1975,Z1975⟩,⟨Z2946,(R (R Z7405 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨Z455,Z4771,Z455,Z455⟩,⟨Z1344,Z5516,Z1344,Z1344⟩,⟨(R u100 (R u76 Z2286 76) 100),Z6410,(R u100 (R u76 Z2286 76) 100),(R u100 (R u76 Z2286 76) 100)⟩,⟨Z3352,Z7564,Z3352,Z3352⟩⟩,⟨⟨Z688,Z5060,Z688,Z688⟩,⟨(R u29 Z1477 29),(R (R Z5703 u62 62) u126 126),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 Z2506 113),Z6592,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3722,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z772 u80 80),Z5089,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u29 Z1502 29),(R (R (R Z5845 u62 62) u106 106) u126 126),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2527 49),Z6636,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R (R Z165 u12 12) u36 36),Z4130,(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨(R u24 Z1006 24),Z5241,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R u100 Z1799 100),(R (R Z6110 u16 16) u80 80),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R Z2781 u126 126),(R (R Z6939 u16 16) u80 80),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨Z321,(R (R Z4506 u62 62) u126 126),Z321,Z321⟩,⟨(R u24 Z1203 24),Z5408,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u45 Z2084 45),(R (R Z6308 u16 16) u80 80),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R (R Z3047 u124 124) u127 127),(R (R Z7442 u16 16) u80 80),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z530,Z4802,Z530,Z530⟩,⟨Z1374,Z5572,Z1374,Z1374⟩,⟨(R u109 Z2326 109),Z6496,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3462,Z7721,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3795,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z907,(R Z5120 u106 106),Z907,Z907⟩,⟨(R u29 Z1565 29),Z5990,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2575,Z6690,Z2575,Z2575⟩⟩,⟨⟨(R u100 Z186 100),Z4220,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨(R Z1040 u88 88),(R Z5292 u106 106),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R (R u100 Z1867 100) u104 104),Z6152,(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨(R u103 Z2832 103),Z7019,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u103 Z345 103),(R Z4654 u106 106),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u24 Z1219 24),(R (R Z5441 u62 62) u126 126),(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨Z2197,(R (R Z6336 u16 16) u80 80),Z2197,Z2197⟩,⟨(R (R u60 Z3075 60) u64 64),(R (R Z7469 u16 16) u80 80),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨Z551,(R Z4831 u106 106),Z551,Z551⟩,⟨Z1410,Z5604,Z1410,Z1410⟩,⟨(R u45 Z2386 45),(R Z6532 u64 64),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3546,Z7830,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3860,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z957,(R Z5174 u106 106),Z957,Z957⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z6026 u64 64),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2613 113),(R (R Z6782 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z264,Z4316,Z264,Z264⟩,⟨(R u24 Z1108 24),Z5328,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1943,Z6200,Z1943,Z1943⟩,⟨Z2877,(R (R Z7304 u16 16) u80 80),Z2877,Z2877⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z4752,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z1307,(R Z5489 u106 106),Z1307,Z1307⟩,⟨Z2238,Z6380,Z2238,Z2238⟩,⟨(R (R Z3316 u124 124) u126 126),Z7494,(R (R Z3316 u124 124) u126 126),(R (R Z3316 u124 124) u126 126)⟩⟩,⟨⟨(R u76 Z615 76),Z4872,(R u76 Z615 76),(R u76 Z615 76)⟩,⟨(R u76 Z1442 76),Z5657,(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨Z2467,(R Z6566 u64 64),Z2467,Z2467⟩,Z3591⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3994,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u24 Z990 24),Z5209,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R Z1735 u36 36),(R Z6070 u104 104),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u49 Z2682 49),Z6811,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z289,Z4400,Z289,Z289⟩,⟨(R u24 Z1154 24),(R (R Z5361 u62 62) u126 126),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u103 Z2021 103),Z6258,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R (R Z2994 u124 124) u126 126),(R (R (R Z7410 u16 16) u64 64) u80 80),(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨Z476,(R Z4777 u106 106),Z476,Z476⟩,⟨Z1349,(R Z5525 u106 106),Z1349,Z1349⟩,⟨(R u45 Z2305 45),(R Z6418 u104 104),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3373,(R Z7587 u64 64),Z3373,Z3373⟩⟩,⟨⟨Z696,(R Z5066 u106 106),Z696,Z696⟩,⟨(R u93 Z1486 93),(R (R Z5723 u62 62) u126 126),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2510 113),(R Z6600 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3739,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z5095 u106 106),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1508 29),(R (R Z5864 u62 62) u126 126),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2531 49),Z6646,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z173,(R Z4162 u106 106),Z173,Z173⟩,⟨Z1017,Z5247,Z1017,Z1017⟩,⟨(R u100 Z1846 100),Z6126,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R Z2785 u126 126),(R (R (R Z6945 u16 16) u64 64) u80 80),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u103 Z330 103),Z4538,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨(R u24 Z1207 24),Z5420,(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨Z2138,(R (R Z6313 u16 16) u80 80),Z2138,Z2138⟩,⟨(R Z3051 u127 127),(R (R Z7451 u16 16) u80 80),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨(R Z535 u12 12),Z4809,(R Z535 u12 12),(R Z535 u12 12)⟩,⟨Z1383,(R (R Z5582 u62 62) u126 126),Z1383,Z1383⟩,⟨(R u45 Z2331 45),(R Z6504 u104 104),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3488,Z7779,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3810,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z922,Z5127,Z922,Z922⟩,⟨(R u63 (R u29 Z1569 29) 63),(R Z6000 u104 104),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u49 Z2579 49),(R Z6698 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z4247 u62 62) u126 126),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1065,(R (R Z5301 u62 62) u126 126),Z1065,Z1065⟩,⟨Z1871,Z6160,Z1871,Z1871⟩,⟨Z2843,(R (R Z7077 u16 16) u80 80),Z2843,Z2843⟩⟩,⟨⟨Z354,(R (R (R Z4667 u62 62) u106 106) u126 126),Z354,Z354⟩,⟨(R u24 Z1224 24),Z5448,(R u24 Z1224 24),(R u24 Z1224 24)⟩,⟨Z2209,(R (R Z6344 u16 16) u80 80),Z2209,Z2209⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R (R Z7473 u16 16) u64 64) u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z564,Z4838,Z564,Z564⟩,⟨Z1414,(R (R Z5623 u62 62) u126 126),Z1414,Z1414⟩,⟨(R u109 Z2409 109),(R Z6540 u104 104),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3555,Z7849,Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3868,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z962,(R (R Z5188 u62 62) u126 126),Z962,Z962⟩,⟨(R (R Z1658 u80 80) u88 88),Z6036,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2617 113),(R (R Z6790 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z270,Z4326,Z270,Z270⟩,⟨Z1128,Z5336,Z1128,Z1128⟩,⟨Z1967,Z6216,Z1967,Z1967⟩,⟨(R (R Z2892 u88 88) u104 104),Z7330,(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),Z4757,(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨Z1322,Z5495,Z1322,Z1322⟩,⟨Z2242,Z6390,Z2242,Z2242⟩,⟨Z3320,Z7516,Z3320,Z3320⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R (R Z4887 u62 62) u106 106) u126 126),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1450,(R (R Z5678 u62 62) u126 126),Z1450,Z1450⟩,⟨(R (R Z2486 u80 80) u104 104),Z6576,(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4016,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u24 Z994 24),(R Z5215 u106 106),(R u24 Z994 24),(R u24 Z994 24)⟩,⟨(R u100 Z1751 100),Z6080,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u113 Z2708 113),Z6833,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z293,(R (R Z4415 u62 62) u126 126),Z293,Z293⟩,⟨Z1186,Z5368,Z1186,Z1186⟩,⟨(R (R u103 Z2025 103) u104 104),Z6268,(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨(R (R (R Z2998 u106 106) u124 124) u126 126),(R (R Z7418 u16 16) u80 80),(R (R (R Z2998 u106 106) u124 124) u126 126),(R (R (R Z2998 u106 106) u124 124) u126 126)⟩⟩,⟨⟨(R Z480 u12 12),Z4785,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1356,Z5533,Z1356,Z1356⟩,⟨(R u109 Z2314 109),Z6426,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3388,(R Z7622 u64 64),Z3388,Z3388⟩⟩,⟨⟨(R Z719 u80 80),Z5073,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1490 93),(R (R Z5741 u62 62) u126 126),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2514 113),(R Z6608 u104 104),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3668⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3760,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z5103,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1531 93),Z5966,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2551 113),Z6656,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u76 Z178 76),(R (R Z4184 u62 62) u126 126),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1024,Z5254,Z1024,Z1024⟩,⟨(R u100 Z1853 100),Z6134,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u63 Z2805 63),(R Z6984 u104 104),(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨Z334,(R (R Z4548 u62 62) u126 126),Z334,Z334⟩,⟨(R u24 Z1211 24),(R (R Z5429 u62 62) u126 126),(R u24 Z1211 24),(R u24 Z1211 24)⟩,⟨Z2152,(R (R (R Z6320 u16 16) u80 80) u104 104),Z2152,Z2152⟩,⟨(R u60 Z3060 60),(R (R Z7458 u16 16) u80 80),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R u76 Z541 76),Z4817,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨Z1391,Z5592,Z1391,Z1391⟩,⟨(R u45 Z2338 45),Z6512,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3496,(R Z7808 u104 104),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3817,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z927,(R Z5141 u106 106),Z927,Z927⟩,⟨(R u93 Z1590 93),Z6008,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2589 49),(R (R Z6716 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u65 Z233 65),Z4258,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1082 93),Z5314,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u109 Z1905 109),(R (R Z6174 u16 16) u80 80),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u24 Z2850 24),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩,⟨⟨Z360,(R (R Z4687 u62 62) u126 126),Z360,Z360⟩,⟨(R u29 Z1255 29),Z5458,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2215,Z6350,Z2215,Z2215⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R Z7480 u16 16) u80 80),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u76 Z601 76),Z4845,(R u76 Z601 76),(R u76 Z601 76)⟩,⟨(R u60 Z1420 60),(R (R (R Z5636 u62 62) u106 106) u126 126),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u109 Z2421 109),Z6550,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3566⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3882,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z980,Z5196,Z980,Z980⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6050,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2651 u36 36),Z6795,(R Z2651 u36 36),(R Z2651 u36 36)⟩⟩,⟨⟨Z277,Z4354,Z277,Z277⟩,⟨(R Z1142 u88 88),(R Z5345 u106 106),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R Z1971 u104 104),Z6228,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u113 Z2933 113),Z7395,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4766 u62 62) u126 126),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1330,(R (R Z5504 u62 62) u126 126),Z1330,Z1330⟩,⟨(R u60 Z2254 60),(R Z6398 u64 64),(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨Z3333,(R Z7551 u64 64),Z3333,Z3333⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4899 u62 62) u126 126),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R Z1461 u124 124),Z5693,(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u49 Z2494 49),Z6584,(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4034,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z998,Z5224,Z998,Z998⟩,⟨(R (R Z1786 u36 36) u39 39),Z6088,(R (R Z1786 u36 36) u39 39),(R (R Z1786 u36 36) u39 39)⟩,⟨Z2750,(R Z6873 u64 64),Z2750,Z2750⟩⟩,⟨⟨Z297,Z4446,Z297,Z297⟩,⟨Z1193,Z5386,Z1193,Z1193⟩,⟨(R u103 Z2029 103),Z6284,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u63 (R u60 Z3006 60) 63),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨(R u76 Z496 76),Z4790,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1360,Z5538,Z1360,Z1360⟩,⟨(R u109 Z2318 109),Z6434,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3424,(R Z7707 u104 104),Z3424,Z3424⟩⟩,⟨⟨Z741,Z5077,Z741,Z741⟩,⟨(R u93 Z1494 93),(R Z5796 u106 106),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2518 113),(R Z6616 u104 104),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3715,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z748 u16 16),Z5084,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1499 93),(R (R Z5812 u62 62) u126 126),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2524 49),(R (R Z6626 u64 64) u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R Z162 u12 12),Z4122,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1003,Z5236,Z1003,Z1003⟩,⟨(R u103 (R u100 Z1796 100) 103),(R Z6098 u64 64),(R u103 (R u100 Z1796 100) 103),(R u103 (R u100 Z1796 100) 103)⟩,⟨Z2773,(R (R Z6933 u16 16) u80 80),Z2773,Z2773⟩⟩,⟨⟨Z308,Z4472,Z308,Z308⟩,⟨(R Z1198 u88 88),Z5403,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R (R Z2053 u36 36) u39 39),(R (R Z6298 u16 16) u80 80),(R (R Z2053 u36 36) u39 39),(R (R Z2053 u36 36) u39 39)⟩,⟨Z3041,(R (R Z7439 u16 16) u80 80),Z3041,Z3041⟩⟩,⟨⟨Z512,Z4799,Z512,Z512⟩,⟨Z1368,(R Z5566 u106 106),Z1368,Z1368⟩,⟨(R u109 Z2323 109),Z6444,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3456,Z7716,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3773,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z894,(R (R Z5113 u62 62) u126 126),Z894,Z894⟩,⟨(R u29 Z1556 29),Z5980,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2556 113),Z6674,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u100 Z183 100),Z4208,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨(R Z1036 u88 88),(R Z5278 u106 106),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u100 Z1864 100),Z6146,(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨Z2820,(R (R Z7015 u64 64) u104 104),Z2820,Z2820⟩⟩,⟨⟨(R u103 Z342 103),(R (R Z4615 u62 62) u126 126),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u24 Z1216 24),Z5437,(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨Z2159,(R (R Z6328 u16 16) u80 80),Z2159,Z2159⟩,⟨(R u60 Z3068 60),(R (R (R Z7466 u16 16) u80 80) u104 104),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R u76 Z546 76),Z4826,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨Z1407,(R Z5601 u106 106),Z1407,Z1407⟩,⟨Z2382,Z6524,Z2382,Z2382⟩,⟨Z3506,Z7820,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3825,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z934,(R (R Z5163 u62 62) u126 126),Z934,Z934⟩,⟨(R (R Z1629 u16 16) u64 64),Z6020,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2604 113),Z6770,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z261,(R (R Z4306 u62 62) u126 126),Z261,Z261⟩,⟨(R u24 Z1099 24),Z5322,(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨Z1936,Z6194,Z1936,Z1936⟩,⟨Z2867,(R (R (R Z7201 u16 16) u64 64) u80 80),Z2867,Z2867⟩⟩,⟨⟨(R u24 Z372 24),(R (R Z4715 u62 62) u126 126),(R u24 Z372 24),(R u24 Z372 24)⟩,⟨(R u93 Z1292 93),Z5477,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2235,Z6368,Z2235,Z2235⟩,⟨(R (R (R Z3313 u124 124) u126 126) u127 127),(R (R (R Z7487 u16 16) u64 64) u80 80),(R (R (R Z3313 u124 124) u126 126) u127 127),(R (R (R Z3313 u124 124) u126 126) u127 127)⟩⟩,⟨⟨(R (R u76 Z612 76) u80 80),(R (R Z4857 u62 62) u126 126),(R (R u76 Z612 76) u80 80),(R (R u76 Z612 76) u80 80)⟩,⟨(R u60 Z1431 60),(R (R Z5648 u62 62) u126 126),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6560,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3578⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3988,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z986,Z5204,Z986,Z986⟩,⟨Z1712,Z6064,Z1712,Z1712⟩,⟨Z2667,Z6807,Z2667,Z2667⟩⟩,⟨⟨Z286,Z4378,Z286,Z286⟩,⟨(R Z1147 u88 88),(R Z5356 u106 106),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R Z1976 u104 104),Z6252,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u60 Z2949 60),(R (R Z7406 u16 16) u80 80),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨Z459,Z4772,Z459,Z459⟩,⟨Z1346,(R (R Z5519 u62 62) u126 126),Z1346,Z1346⟩,⟨(R u45 Z2297 45),Z6412,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3353,Z7581,Z3353,Z3353⟩⟩,⟨⟨(R Z693 u16 16),Z5061,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R (R u29 Z1483 29) u61 61),(R Z5718 u106 106),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u113 Z2507 113),Z6594,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3733,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z773 u80 80),Z5090,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u29 Z1503 29),(R (R (R Z5848 u62 62) u106 106) u126 126),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2528 49),Z6638,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R (R Z166 u12 12) u36 36),Z4134,(R (R Z166 u12 12) u36 36),(R (R Z166 u12 12) u36 36)⟩,⟨(R u24 Z1007 24),Z5242,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨(R u100 Z1800 100),Z6114,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R Z2782 u126 126),(R (R Z6941 u16 16) u80 80),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R Z323 u39 39),(R (R Z4507 u62 62) u126 126),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u24 Z1204 24),(R (R Z5410 u62 62) u126 126),(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨(R u109 Z2121 109),(R (R Z6309 u16 16) u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R (R Z3048 u124 124) u127 127),(R (R (R Z7443 u16 16) u64 64) u80 80),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨Z531,Z4804,Z531,Z531⟩,⟨Z1376,(R (R Z5575 u62 62) u126 126),Z1376,Z1376⟩,⟨(R u109 Z2328 109),Z6498,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3463,(R Z7722 u64 64),Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z35,Z3799,Z35,Z35⟩,⟨Z908,Z5121,Z908,Z908⟩,⟨(R u63 (R u29 Z1566 29) 63),Z5992,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u49 Z2576 49),Z6692,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u100 (R u76 Z187 76) 100),(R Z4228 u106 106),(R u100 (R u76 Z187 76) 100),(R u100 (R u76 Z187 76) 100)⟩,⟨(R Z1041 u88 88),(R Z5294 u106 106),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u100 Z1868 100),Z6154,(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R Z2835 u127 127),Z7024,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R u103 Z346 103),(R Z4657 u106 106),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u24 Z1220 24),Z5443,(R u24 Z1220 24),(R u24 Z1220 24)⟩,⟨Z2198,(R (R Z6340 u16 16) u80 80),Z2198,Z2198⟩,⟨(R (R u60 Z3077 60) u64 64),(R (R Z7470 u16 16) u80 80),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨Z555,Z4833,Z555,Z555⟩,⟨Z1411,(R (R Z5606 u62 62) u126 126),Z1411,Z1411⟩,⟨(R u63 (R u45 Z2394 45) 63),Z6534,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3547,(R Z7831 u64 64),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3861,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z958,(R (R (R Z5176 u62 62) u106 106) u126 126),Z958,Z958⟩,⟨(R Z1655 u80 80),(R Z6028 u64 64),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2614 113),(R (R (R Z6785 u16 16) u80 80) u104 104),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z265,Z4318,Z265,Z265⟩,⟨(R u24 Z1111 24),Z5329,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1946,(R Z6202 u104 104),Z1946,Z1946⟩,⟨(R (R Z2889 u88 88) u104 104),(R (R Z7305 u16 16) u80 80),(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4754,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1309,(R Z5490 u106 106),Z1309,Z1309⟩,⟨Z2239,Z6382,Z2239,Z2239⟩,⟨Z3317,Z7495,Z3317,Z3317⟩⟩,⟨⟨(R (R u76 Z616 76) u80 80),(R (R Z4874 u62 62) u126 126),(R (R u76 Z616 76) u80 80),(R (R u76 Z616 76) u80 80)⟩,⟨Z1444,Z5658,Z1444,Z1444⟩,⟨Z2473,(R Z6568 u64 64),Z2473,Z2473⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3996,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z991,Z5210,Z991,Z991⟩,⟨(R Z1736 u36 36),Z6074,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2693 49),Z6812,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z290,Z4406,Z290,Z290⟩,⟨(R u24 Z1155 24),Z5364,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u103 Z2022 103),Z6260,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R (R (R Z2995 u106 106) u124 124) u126 126),(R (R Z7412 u16 16) u80 80),(R (R (R Z2995 u106 106) u124 124) u126 126),(R (R (R Z2995 u106 106) u124 124) u126 126)⟩⟩,⟨⟨Z477,Z4779,Z477,Z477⟩,⟨Z1353,Z5526,Z1353,Z1353⟩,⟨(R u45 Z2306 45),(R Z6420 u104 104),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3375,Z7616,Z3375,Z3375⟩⟩,⟨⟨Z714,Z5067,Z714,Z714⟩,⟨(R u93 Z1487 93),(R Z5732 u106 106),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2511 113),(R Z6602 u104 104),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3756,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z5096,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1527 93),Z5954,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2532 49),Z6648,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u100 Z174 100),Z4170,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨Z1018,Z5249,Z1018,Z1018⟩,⟨(R u100 Z1847 100),Z6128,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R Z2786 u126 126),Z6948,(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨Z331,(R (R Z4545 u62 62) u126 126),Z331,Z331⟩,⟨(R u24 Z1208 24),Z5422,(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨Z2145,(R (R Z6314 u16 16) u80 80),Z2145,Z2145⟩,⟨(R u60 Z3054 60),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R Z536 u12 12),(R (R Z4811 u62 62) u126 126),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1384,Z5587,Z1384,Z1384⟩,⟨(R u45 Z2333 45),Z6506,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3489,Z7794,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3811,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z923,(R Z5131 u106 106),Z923,Z923⟩,⟨(R u93 Z1580 93),Z6002,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2586 49),Z6704,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u1 Z201 1),(R (R Z4248 u62 62) u126 126),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u93 Z1070 93),(R (R Z5305 u62 62) u126 126),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u45 Z1879 45),Z6162,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u24 Z2844 24),(R (R Z7078 u16 16) u80 80),(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨(R u24 Z356 24),(R (R (R Z4668 u62 62) u106 106) u126 126),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R u24 Z1225 24),(R (R Z5452 u62 62) u126 126),(R u24 Z1225 24),(R u24 Z1225 24)⟩,⟨Z2210,(R (R (R Z6345 u16 16) u64 64) u80 80),Z2210,Z2210⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R Z7476 u16 16) u80 80),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u76 Z593 76),Z4840,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1415,(R Z5632 u106 106),Z1415,Z1415⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6542,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3559⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3875,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z967,Z5193,Z967,Z967⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6038,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2626,(R (R Z6791 u16 16) u80 80),Z2626,Z2626⟩⟩,⟨⟨Z273,Z4334,Z273,Z273⟩,⟨Z1138,(R (R Z5338 u62 62) u126 126),Z1138,Z1138⟩,⟨Z1968,Z6218,Z1968,Z1968⟩,⟨Z2893,Z7367,Z2893,Z2893⟩⟩,⟨⟨(R u1 Z408 1),Z4759,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1327,(R (R Z5497 u62 62) u126 126),Z1327,Z1327⟩,⟨Z2243,Z6392,Z2243,Z2243⟩,⟨Z3321,Z7517,Z3321,Z3321⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4890,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u76 Z1451 76),(R Z5687 u106 106),(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R (R Z2487 u80 80) u104 104),Z6578,(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4024 u106 106),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u24 Z995 24),Z5218,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R u100 Z1754 100),Z6082,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u113 Z2719 113),(R Z6838 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z294,(R (R Z4416 u62 62) u126 126),Z294,Z294⟩,⟨Z1187,Z5369,Z1187,Z1187⟩,⟨(R (R u103 Z2026 103) u104 104),Z6272,(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨Z2999,(R (R Z7419 u16 16) u80 80),Z2999,Z2999⟩⟩,⟨⟨(R u76 Z486 76),Z4786,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1357,(R Z5535 u106 106),Z1357,Z1357⟩,⟨(R u109 Z2315 109),Z6428,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3408,Z7630,Z3408,Z3408⟩⟩,⟨⟨(R Z720 u80 80),Z5074,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1491 93),Z5743,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2515 113),(R Z6610 u104 104),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3671⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3762,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z5104,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1532 93),Z5968,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2552 113),Z6658,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z179,Z4194,Z179,Z179⟩,⟨Z1025,(R (R Z5256 u62 62) u126 126),Z1025,Z1025⟩,⟨(R u100 Z1854 100),Z6136,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R Z2810 u39 39),Z6985,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u103 Z335 103),(R Z4596 u106 106),(R u103 Z335 103),(R u103 Z335 103)⟩,⟨(R u24 Z1212 24),Z5431,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨Z2154,(R (R Z6321 u16 16) u80 80),Z2154,Z2154⟩,⟨(R u60 Z3061 60),(R (R Z7459 u16 16) u80 80),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R u76 Z542 76),(R Z4819 u106 106),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨Z1394,Z5593,Z1394,Z1394⟩,⟨(R u109 Z2357 109),Z6516,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3498,(R (R Z7811 u64 64) u104 104),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3818,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z930,Z5142,Z930,Z930⟩,⟨(R u93 Z1591 93),Z6010,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2590 49),Z6729,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z244,Z4270,Z244,Z244⟩,⟨Z1091,Z5315,Z1091,Z1091⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6178,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2852,(R (R Z7192 u16 16) u80 80),Z2852,Z2852⟩⟩,⟨⟨(R u24 Z363 24),(R (R Z4702 u62 62) u126 126),(R u24 Z363 24),(R u24 Z363 24)⟩,⟨Z1278,Z5460,Z1278,Z1278⟩,⟨Z2217,Z6352,Z2217,Z2217⟩,⟨(R u63 (R Z3237 u61 61) 63),(R (R Z7481 u16 16) u80 80),(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨(R u76 Z605 76),(R (R Z4847 u62 62) u126 126),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u60 Z1422 60),Z5638,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6552,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3570⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3883,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z982,Z5197,Z982,Z982⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6052,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u100 Z2660 100),Z6799,(R u100 Z2660 100),(R u100 Z2660 100)⟩⟩,⟨⟨Z281,(R (R Z4362 u62 62) u126 126),Z281,Z281⟩,⟨(R Z1143 u88 88),Z5347,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R Z1972 u104 104),(R Z6230 u64 64),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u113 Z2934 113),(R (R Z7398 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4768,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1333,Z5510,Z1333,Z1333⟩,⟨(R u100 Z2273 100),(R Z6400 u64 64),(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨Z3337,Z7552,Z3337,Z3337⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5057,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1468 29),Z5694,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u49 Z2495 49),Z6586,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4036,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z999,(R Z5228 u106 106),Z999,Z999⟩,⟨(R (R Z1787 u36 36) u39 39),Z6090,(R (R Z1787 u36 36) u39 39),(R (R Z1787 u36 36) u39 39)⟩,⟨(R Z2755 u62 62),Z6881,(R Z2755 u62 62),(R Z2755 u62 62)⟩⟩,⟨⟨Z298,Z4450,Z298,Z298⟩,⟨Z1194,(R (R Z5388 u62 62) u126 126),Z1194,Z1194⟩,⟨Z2044,Z6286,Z2044,Z2044⟩,⟨(R u60 Z3009 60),(R (R Z7434 u16 16) u80 80),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R u76 Z497 76),(R Z4792 u106 106),(R u76 Z497 76),(R u76 Z497 76)⟩,⟨Z1362,(R (R Z5540 u62 62) u126 126),Z1362,Z1362⟩,⟨(R u109 Z2319 109),Z6436,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3427,(R Z7708 u104 104),Z3427,Z3427⟩⟩,⟨⟨Z742,Z5079,Z742,Z742⟩,⟨(R u93 Z1495 93),(R Z5798 u106 106),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2519 113),(R Z6618 u104 104),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3694⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3716,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z750,(R (R Z5086 u62 62) u126 126),Z750,Z750⟩,⟨Z1500,(R Z5839 u106 106),Z1500,Z1500⟩,⟨(R u49 Z2525 49),(R (R Z6628 u64 64) u104 104),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R (R Z163 u12 12) u36 36),Z4124,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨Z1004,Z5238,Z1004,Z1004⟩,⟨(R u103 (R u100 Z1797 100) 103),Z6106,(R u103 (R u100 Z1797 100) 103),(R u103 (R u100 Z1797 100) 103)⟩,⟨Z2776,(R (R Z6935 u16 16) u80 80),Z2776,Z2776⟩⟩,⟨⟨Z314,Z4492,Z314,Z314⟩,⟨(R Z1199 u88 88),Z5404,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R (R Z2055 u36 36) u39 39),(R (R Z6300 u16 16) u80 80),(R (R Z2055 u36 36) u39 39),(R (R Z2055 u36 36) u39 39)⟩,⟨Z3045,(R (R Z7440 u16 16) u80 80),Z3045,Z3045⟩⟩,⟨⟨Z524,Z4800,Z524,Z524⟩,⟨Z1369,(R Z5568 u106 106),Z1369,Z1369⟩,⟨(R u109 Z2324 109),(R Z6448 u64 64),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3458,Z7718,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3793,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z904,Z5115,Z904,Z904⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5986,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u113 Z2557 113),Z6676,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u76 Z184 76),Z4210,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨(R Z1037 u88 88),Z5279,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R (R u100 Z1865 100) u104 104),Z6148,(R (R u100 Z1865 100) u104 104),(R (R u100 Z1865 100) u104 104)⟩,⟨(R u103 Z2823 103),Z7016,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z343,(R (R Z4616 u62 62) u126 126),Z343,Z343⟩,⟨(R u24 Z1217 24),Z5438,(R u24 Z1217 24),(R u24 Z1217 24)⟩,⟨Z2189,(R (R Z6330 u16 16) u80 80),Z2189,Z2189⟩,⟨(R u60 Z3072 60),(R (R (R (R Z7467 u16 16) u64 64) u80 80) u104 104),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R u76 Z547 76),Z4827,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨Z1408,Z5602,Z1408,Z1408⟩,⟨(R u45 Z2383 45),Z6528,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3521,Z7821,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3854,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z936,(R Z5172 u106 106),Z936,Z936⟩,⟨Z1639,Z6022,Z1639,Z1639⟩,⟨(R u113 Z2605 113),(R (R Z6779 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z262,(R (R Z4308 u62 62) u126 126),Z262,Z262⟩,⟨(R u24 Z1106 24),Z5323,(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨Z1937,Z6196,Z1937,Z1937⟩,⟨Z2868,(R (R Z7298 u16 16) u80 80),Z2868,Z2868⟩⟩,⟨⟨Z380,(R (R Z4716 u62 62) u126 126),Z380,Z380⟩,⟨(R u93 Z1293 93),(R (R Z5479 u62 62) u126 126),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2236,Z6374,Z2236,Z2236⟩,⟨(R (R Z3314 u126 126) u127 127),(R (R (R Z7488 u16 16) u64 64) u80 80),(R (R Z3314 u126 126) u127 127),(R (R Z3314 u126 126) u127 127)⟩⟩,⟨⟨(R (R u76 Z613 76) u80 80),(R Z4869 u106 106),(R (R u76 Z613 76) u80 80),(R (R u76 Z613 76) u80 80)⟩,⟨Z1440,Z5654,Z1440,Z1440⟩,⟨(R (R Z2460 u16 16) u64 64),Z6562,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3579⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3990,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z988,(R (R Z5206 u62 62) u126 126),Z988,Z988⟩,⟨(R Z1733 u36 36),Z6066,(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u100 Z2673 100),Z6809,(R u100 Z2673 100),(R u100 Z2673 100)⟩⟩,⟨⟨Z287,Z4386,Z287,Z287⟩,⟨Z1148,Z5357,Z1148,Z1148⟩,⟨(R u103 Z2016 103),Z6254,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u60 Z2962 60),(R (R Z7408 u16 16) u80 80),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z465,Z4773,Z465,Z465⟩,⟨Z1347,Z5521,Z1347,Z1347⟩,⟨(R u45 Z2299 45),Z6414,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3357,Z7582,Z3357,Z3357⟩⟩,⟨⟨(R Z694 u16 16),Z5062,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1484 93),Z5719,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2508 113),Z6596,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3735,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z774 u80 80),Z5091,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u29 Z1505 29),(R (R Z5855 u62 62) u126 126),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2529 49),Z6640,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R (R Z167 u12 12) u36 36),Z4136,(R (R Z167 u12 12) u36 36),(R (R Z167 u12 12) u36 36)⟩,⟨(R u24 Z1008 24),Z5243,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R u103 Z1808 103),Z6118,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2783,(R (R Z6943 u16 16) u80 80),Z2783,Z2783⟩⟩,⟨⟨Z328,(R Z4528 u106 106),Z328,Z328⟩,⟨(R u24 Z1205 24),(R (R Z5413 u62 62) u126 126),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨(R u109 Z2122 109),(R (R Z6310 u16 16) u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z3049 u124 124),(R (R Z7446 u16 16) u80 80),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R Z533 u12 12),(R Z4806 u106 106),(R Z533 u12 12),(R Z533 u12 12)⟩,⟨Z1380,Z5577,Z1380,Z1380⟩,⟨Z2329,Z6500,Z2329,Z2329⟩,⟨Z3465,Z7730,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3800,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z920,Z5123,Z920,Z920⟩,⟨(R u29 Z1567 29),Z5996,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2577 49),Z6694,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z194,Z4232,Z194,Z194⟩,⟨Z1042,(R (R (R Z5296 u62 62) u106 106) u126 126),Z1042,Z1042⟩,⟨(R (R u100 Z1869 100) u104 104),Z6156,(R (R u100 Z1869 100) u104 104),(R (R u100 Z1869 100) u104 104)⟩,⟨Z2840,(R (R Z7069 u16 16) u80 80),Z2840,Z2840⟩⟩,⟨⟨Z347,(R (R (R Z4665 u62 62) u106 106) u126 126),Z347,Z347⟩,⟨(R u24 Z1221 24),Z5445,(R u24 Z1221 24),(R u24 Z1221 24)⟩,⟨Z2199,(R (R Z6341 u16 16) u80 80),Z2199,Z2199⟩,⟨(R (R u60 Z3078 60) u64 64),(R (R Z7471 u16 16) u80 80),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨Z556,Z4834,Z556,Z556⟩,⟨Z1412,(R Z5618 u106 106),Z1412,Z1412⟩,⟨(R u45 Z2395 45),Z6536,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3550,Z7833,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3864,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z959,(R (R Z5181 u62 62) u126 126),Z959,Z959⟩,⟨(R (R Z1656 u80 80) u88 88),Z6030,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2615 113),(R (R Z6786 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z267,Z4319,Z267,Z267⟩,⟨Z1114,Z5331,Z1114,Z1114⟩,⟨Z1956,(R Z6204 u104 104),Z1956,Z1956⟩,⟨(R (R Z2890 u88 88) u104 104),(R (R (R Z7306 u16 16) u64 64) u80 80),(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),Z4755,(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨Z1310,(R (R (R Z5492 u62 62) u106 106) u126 126),Z1310,Z1310⟩,⟨Z2240,Z6386,Z2240,Z2240⟩,⟨Z3318,Z7498,Z3318,Z3318⟩⟩,⟨⟨(R (R u76 Z617 76) u80 80),(R Z4883 u106 106),(R (R u76 Z617 76) u80 80),(R (R u76 Z617 76) u80 80)⟩,⟨(R u76 Z1445 76),(R (R Z5661 u62 62) u126 126),(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨(R (R Z2483 u80 80) u104 104),(R Z6570 u104 104),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4006,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z992,Z5211,Z992,Z992⟩,⟨Z1737,Z6076,Z1737,Z1737⟩,⟨(R u49 Z2694 49),Z6815,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z291,Z4408,Z291,Z291⟩,⟨(R u24 Z1158 24),(R Z5366 u106 106),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u103 Z2023 103),(R Z6262 u104 104),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R (R Z2996 u106 106) u124 124),(R (R Z7416 u16 16) u80 80),(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨Z478,(R (R Z4782 u62 62) u126 126),Z478,Z478⟩,⟨Z1354,Z5528,Z1354,Z1354⟩,⟨(R (R u45 Z2312 45) u61 61),Z6422,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3382,(R Z7617 u64 64),Z3382,Z3382⟩⟩,⟨⟨Z715,Z5069,Z715,Z715⟩,⟨(R u93 Z1488 93),(R Z5734 u106 106),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2512 113),(R Z6604 u104 104),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3758,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z5098,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1528 93),Z5956,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2549 113),(R Z6650 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u76 Z175 76),(R (R Z4182 u62 62) u126 126),(R u76 Z175 76),(R u76 Z175 76)⟩,⟨Z1019,(R Z5251 u106 106),Z1019,Z1019⟩,⟨(R u100 Z1848 100),Z6130,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2787,Z6952,Z2787,Z2787⟩⟩,⟨⟨Z332,(R (R Z4546 u62 62) u126 126),Z332,Z332⟩,⟨(R u24 Z1209 24),(R Z5424 u106 106),(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨Z2150,(R (R Z6316 u16 16) u80 80),Z2150,Z2150⟩,⟨(R u60 Z3055 60),(R (R Z7454 u16 16) u80 80),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R Z537 u12 12),Z4814,(R Z537 u12 12),(R Z537 u12 12)⟩,⟨Z1385,Z5589,Z1385,Z1385⟩,⟨(R u45 Z2334 45),Z6508,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3491,(R Z7803 u104 104),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3813,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z925,Z5132,Z925,Z925⟩,⟨(R u93 Z1581 93),Z6004,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2587 49),(R Z6708 u64 64),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u65 Z221 65),Z4254,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1076 93),(R (R Z5308 u62 62) u126 126),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1894 u39 39),Z6164,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z2846,(R (R Z7079 u16 16) u80 80),Z2846,Z2846⟩⟩,⟨⟨Z357,(R (R Z4685 u62 62) u126 126),Z357,Z357⟩,⟨(R u24 Z1227 24),Z5455,(R u24 Z1227 24),(R u24 Z1227 24)⟩,⟨Z2212,(R (R (R Z6346 u16 16) u64 64) u80 80),Z2212,Z2212⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R Z7477 u16 16) u80 80),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u76 Z594 76),(R Z4842 u106 106),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u60 Z1417 60),(R Z5633 u106 106),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u109 Z2412 109),Z6546,(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3563⟩⟩,⟨⟨⟨Z88,Z3880,Z88,Z88⟩,⟨Z970,Z5194,Z970,Z970⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6042 u16 16) u80 80),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2628,(R (R (R Z6792 u16 16) u64 64) u80 80),Z2628,Z2628⟩⟩,⟨⟨Z275,Z4336,Z275,Z275⟩,⟨Z1139,Z5341,Z1139,Z1139⟩,⟨Z1969,Z6220,Z1969,Z1969⟩,⟨(R u113 Z2921 113),Z7380,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u1 Z420 1),(R Z4761 u106 106),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1328,Z5499,Z1328,Z1328⟩,⟨(R u60 Z2245 60),Z6394,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨Z3323,(R Z7521 u64 64),Z3323,Z3323⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z4892 u62 62) u126 126),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u76 Z1453 76),(R Z5689 u106 106),(R u76 Z1453 76),(R u76 Z1453 76)⟩,⟨(R u49 Z2490 49),Z6580,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4028,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u24 Z996 24),(R (R Z5220 u62 62) u126 126),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R Z1763 u106 106),Z6084,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2731,(R (R Z6862 u64 64) u104 104),Z2731,Z2731⟩⟩,⟨⟨Z295,Z4422,Z295,Z295⟩,⟨Z1191,(R (R Z5371 u62 62) u126 126),Z1191,Z1191⟩,⟨(R (R u103 Z2027 103) u104 104),Z6276,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨(R u63 (R u60 Z3000 60) 63),(R (R Z7420 u16 16) u80 80),(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨(R u76 Z488 76),Z4787,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1358,Z5536,Z1358,Z1358⟩,⟨(R u109 Z2316 109),Z6430,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3413,(R Z7632 u64 64),Z3413,Z3413⟩⟩,⟨⟨(R Z721 u80 80),Z5075,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1492 93),(R (R Z5745 u62 62) u126 126),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2516 113),(R Z6612 u104 104),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3763,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z5108 u106 106),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1534 93),(R (R Z5970 u16 16) u80 80),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2553 113),Z6660,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u100 Z180 100),Z4200,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨Z1029,Z5259,Z1029,Z1029⟩,⟨(R u100 Z1858 100),(R Z6138 u104 104),(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R u103 Z2816 103),Z6986,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R u103 Z336 103),Z4600,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R u24 Z1213 24),Z5432,(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨Z2156,(R (R Z6322 u16 16) u80 80),Z2156,Z2156⟩,⟨(R u60 Z3062 60),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨(R u76 Z543 76),Z4821,(R u76 Z543 76),(R u76 Z543 76)⟩,⟨Z1395,Z5594,Z1395,Z1395⟩,⟨(R u109 Z2359 109),Z6518,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3500,(R Z7813 u104 104),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3821,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z931,(R (R Z5146 u62 62) u126 126),Z931,Z931⟩,⟨(R u93 Z1593 93),Z6012,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2591 49),(R Z6730 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z247,Z4280,Z247,Z247⟩,⟨Z1095,Z5316,Z1095,Z1095⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6182,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u24 Z2853 24),(R (R Z7195 u16 16) u80 80),(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨(R u24 Z365 24),(R (R Z4703 u62 62) u126 126),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R u93 Z1281 93),(R (R Z5462 u62 62) u126 126),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2223,Z6358,Z2223,Z2223⟩,⟨Z3310,(R (R Z7484 u16 16) u80 80),Z3310,Z3310⟩⟩,⟨⟨(R u76 Z606 76),Z4850,(R u76 Z606 76),(R u76 Z606 76)⟩,⟨Z1424,Z5639,Z1424,Z1424⟩,⟨Z2435,Z6554,Z2435,Z2435⟩,Z3572⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3885,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z983,(R Z5201 u106 106),Z983,Z983⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6058,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2661,Z6800,Z2661,Z2661⟩⟩,⟨⟨Z282,(R (R Z4364 u62 62) u126 126),Z282,Z282⟩,⟨(R Z1144 u88 88),Z5348,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R Z1973 u104 104),Z6238,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u113 Z2939 113),(R (R (R Z7403 u16 16) u80 80) u104 104),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u65 Z441 65),Z4769,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1335,Z5512,Z1335,Z1335⟩,⟨(R u76 Z2275 76),Z6406,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3339,Z7553,Z3339,Z3339⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5058,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1469 29),(R (R Z5696 u62 62) u126 126),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u49 Z2497 49),Z6588,(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4042 u62 62) u126 126),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u24 Z1000 24),Z5229,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R (R Z1788 u36 36) u39 39),Z6092,(R (R Z1788 u36 36) u39 39),(R (R Z1788 u36 36) u39 39)⟩,⟨Z2757,(R Z6883 u64 64),Z2757,Z2757⟩⟩,⟨⟨Z299,(R (R Z4462 u62 62) u126 126),Z299,Z299⟩,⟨(R Z1195 u88 88),(R Z5397 u106 106),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2045,Z6288,Z2045,Z2045⟩,⟨(R u63 Z3011 63),(R (R Z7435 u16 16) u80 80),(R u63 Z3011 63),(R u63 Z3011 63)⟩⟩,⟨⟨(R u76 Z499 76),Z4793,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1363,(R Z5552 u106 106),Z1363,Z1363⟩,⟨(R u109 Z2320 109),Z6438,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3451,(R Z7710 u104 104),Z3451,Z3451⟩⟩,⟨⟨(R Z745 u16 16),(R Z5081 u106 106),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1496 93),(R (R (R Z5800 u62 62) u106 106) u126 126),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2521 113),(R Z6620 u104 104),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3719,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z771 u80 80),Z5088,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1501 29),(R (R (R Z5841 u62 62) u106 106) u126 126),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2526 49),Z6632,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R Z164 u36 36),Z4126,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1005,(R Z5240 u106 106),Z1005,Z1005⟩,⟨(R u103 (R u100 Z1798 100) 103),Z6108,(R u103 (R u100 Z1798 100) 103),(R u103 (R u100 Z1798 100) 103)⟩,⟨Z2779,(R (R (R Z6938 u16 16) u80 80) u104 104),Z2779,Z2779⟩⟩,⟨⟨Z317,Z4498,Z317,Z317⟩,⟨(R u24 Z1202 24),(R (R Z5406 u62 62) u126 126),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2083,(R (R Z6306 u16 16) u80 80),Z2083,Z2083⟩,⟨(R (R Z3046 u124 124) u127 127),(R (R Z7441 u16 16) u80 80),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z525,Z4801,Z525,Z525⟩,⟨Z1370,(R (R (R Z5570 u62 62) u106 106) u126 126),Z1370,Z1370⟩,⟨(R u109 Z2325 109),Z6494,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3460,Z7720,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3794,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z906,Z5116,Z906,Z906⟩,⟨(R u29 Z1564 29),Z5988,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2558 113),Z6680,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u100 (R u76 Z185 76) 100),Z4212,(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,⟨(R Z1038 u88 88),(R (R Z5283 u62 62) u126 126),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R (R u100 Z1866 100) u104 104),Z6150,(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,⟨(R u103 Z2829 103),Z7017,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u103 Z344 103),(R Z4652 u106 106),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u24 Z1218 24),Z5439,(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨Z2191,(R (R Z6334 u16 16) u80 80),Z2191,Z2191⟩,⟨(R (R u60 Z3074 60) u64 64),(R (R Z7468 u16 16) u80 80),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨(R u76 Z548 76),Z4829,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨Z1409,Z5603,Z1409,Z1409⟩,⟨(R u63 (R u45 Z2385 45) 63),(R Z6530 u64 64),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3545,Z7828,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3858,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z941,(R Z5173 u106 106),Z941,Z941⟩,⟨Z1645,Z6024,Z1645,Z1645⟩,⟨(R u113 Z2612 113),(R (R Z6780 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z263,Z4314,Z263,Z263⟩,⟨(R u24 Z1107 24),(R (R Z5325 u62 62) u126 126),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1940,Z6198,Z1940,Z1940⟩,⟨Z2871,(R (R Z7300 u16 16) u80 80),Z2871,Z2871⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4751,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1304,(R Z5488 u106 106),Z1304,Z1304⟩,⟨Z2237,Z6378,Z2237,Z2237⟩,⟨(R (R Z3315 u124 124) u127 127),Z7490,(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩,⟨⟨(R (R u76 Z614 76) u80 80),Z4870,(R (R u76 Z614 76) u80 80),(R (R u76 Z614 76) u80 80)⟩,⟨Z1441,(R Z5656 u106 106),Z1441,Z1441⟩,⟨(R (R Z2461 u16 16) u64 64),Z6564,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3992,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z989,Z5208,Z989,Z989⟩,⟨(R Z1734 u36 36),Z6068,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R Z2676 u124 124),(R Z6810 u104 104),(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨Z288,Z4388,Z288,Z288⟩,⟨(R u24 Z1149 24),Z5358,(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨(R u103 Z2019 103),Z6256,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R (R (R Z2993 u106 106) u124 124) u126 126),(R (R Z7409 u16 16) u80 80),(R (R (R Z2993 u106 106) u124 124) u126 126),(R (R (R Z2993 u106 106) u124 124) u126 126)⟩⟩,⟨⟨Z466,Z4775,Z466,Z466⟩,⟨Z1348,Z5523,Z1348,Z1348⟩,⟨(R u45 Z2302 45),Z6416,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3359,Z7586,Z3359,Z3359⟩⟩,⟨⟨(R Z695 u16 16),Z5064,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1485 93),Z5721,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2509 113),(R Z6598 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3737,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z776,Z5093,Z776,Z776⟩,⟨(R u29 Z1506 29),(R (R Z5858 u62 62) u126 126),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2530 49),Z6644,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u76 Z172 76),Z4138,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1009,(R (R Z5245 u62 62) u126 126),Z1009,Z1009⟩,⟨(R u103 Z1809 103),Z6120,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R Z2784 u126 126),(R (R Z6944 u16 16) u80 80),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨Z329,Z4532,Z329,Z329⟩,⟨(R u24 Z1206 24),Z5418,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R u109 Z2128 109),(R (R Z6312 u16 16) u80 80),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R (R Z3050 u124 124) u127 127),(R (R Z7450 u16 16) u80 80),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨(R Z534 u12 12),Z4807,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨Z1382,(R (R Z5579 u62 62) u126 126),Z1382,Z1382⟩,⟨(R u45 Z2330 45),(R Z6502 u104 104),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3467,Z7776,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3803,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z921,(R (R Z5125 u62 62) u126 126),Z921,Z921⟩,⟨(R u63 (R u29 Z1568 29) 63),(R Z5998 u104 104),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u49 Z2578 49),Z6696,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4246 u62 62) u126 126),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u29 Z1044 29),Z5299,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R (R u100 Z1870 100) u104 104),Z6158,(R (R u100 Z1870 100) u104 104),(R (R u100 Z1870 100) u104 104)⟩,⟨Z2841,(R (R (R Z7074 u16 16) u80 80) u104 104),Z2841,Z2841⟩⟩,⟨⟨Z353,(R (R (R Z4666 u62 62) u106 106) u126 126),Z353,Z353⟩,⟨(R u24 Z1223 24),(R Z5447 u106 106),(R u24 Z1223 24),(R u24 Z1223 24)⟩,⟨Z2205,(R (R Z6342 u16 16) u80 80),Z2205,Z2205⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7472 u16 16) u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z557,(R (R Z4836 u62 62) u126 126),Z557,Z557⟩,⟨Z1413,Z5619,Z1413,Z1413⟩,⟨(R u63 (R u45 Z2398 45) 63),(R Z6538 u104 104),(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3553,Z7840,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3866,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z960,(R (R Z5185 u62 62) u126 126),Z960,Z960⟩,⟨(R (R Z1657 u80 80) u88 88),Z6034,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2616 113),(R (R Z6787 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z269,Z4322,Z269,Z269⟩,⟨Z1127,Z5335,Z1127,Z1127⟩,⟨Z1960,Z6210,Z1960,Z1960⟩,⟨(R (R Z2891 u88 88) u104 104),Z7323,(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),Z4756,(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨Z1321,Z5494,Z1321,Z1321⟩,⟨Z2241,Z6388,Z2241,Z2241⟩,⟨Z3319,(R Z7500 u64 64),Z3319,Z3319⟩⟩,⟨⟨Z618,(R Z4884 u106 106),Z618,Z618⟩,⟨(R u76 Z1447 76),(R Z5673 u106 106),(R u76 Z1447 76),(R u76 Z1447 76)⟩,⟨(R (R Z2485 u80 80) u104 104),(R Z6572 u104 104),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4013,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z993,Z5213,Z993,Z993⟩,⟨(R u100 Z1750 100),Z6078,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R Z2705 u61 61),(R Z6817 u64 64),(R Z2705 u61 61),(R Z2705 u61 61)⟩⟩,⟨⟨Z292,(R (R Z4414 u62 62) u126 126),Z292,Z292⟩,⟨Z1161,Z5367,Z1161,Z1161⟩,⟨(R (R u103 Z2024 103) u104 104),(R Z6264 u104 104),(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨(R (R Z2997 u106 106) u126 126),(R (R Z7417 u16 16) u80 80),(R (R Z2997 u106 106) u126 126),(R (R Z2997 u106 106) u126 126)⟩⟩,⟨⟨Z479,Z4784,Z479,Z479⟩,⟨Z1355,(R (R Z5530 u62 62) u126 126),Z1355,Z1355⟩,⟨(R u109 Z2313 109),Z6424,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3385,Z7620,Z3385,Z3385⟩⟩,⟨⟨(R Z718 u80 80),(R (R Z5071 u62 62) u126 126),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1489 93),(R (R (R Z5736 u62 62) u106 106) u126 126),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2513 113),(R Z6606 u104 104),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3759,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z5100 u62 62) u126 126),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1529 93),Z5962,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2550 113),Z6654,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u100 (R u76 Z176 76) 100),(R (R Z4183 u62 62) u126 126),(R u100 (R u76 Z176 76) 100),(R u100 (R u76 Z176 76) 100)⟩,⟨Z1023,Z5252,Z1023,Z1023⟩,⟨(R u100 Z1852 100),Z6132,(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R u63 Z2796 63),Z6956,(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨(R u103 Z333 103),(R (R Z4547 u62 62) u126 126),(R u103 Z333 103),(R u103 Z333 103)⟩,⟨(R u24 Z1210 24),Z5427,(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨Z2151,(R (R (R Z6318 u16 16) u80 80) u104 104),Z2151,Z2151⟩,⟨(R u60 Z3056 60),(R (R Z7455 u16 16) u80 80),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R u76 Z539 76),Z4815,(R u76 Z539 76),(R u76 Z539 76)⟩,⟨Z1388,(R Z5591 u106 106),Z1388,Z1388⟩,⟨(R u45 Z2336 45),Z6510,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3495,(R Z7804 u104 104),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3816,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z926,(R (R Z5136 u62 62) u126 126),Z926,Z926⟩,⟨(R u93 Z1582 93),Z6006,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2588 49),(R Z6712 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u65 Z232 65),Z4256,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1077 93),Z5313,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z6168 u64 64),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u24 Z2847 24),(R (R Z7080 u16 16) u80 80),(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨(R u24 Z359 24),(R (R Z4686 u62 62) u126 126),(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1254,(R Z5457 u106 106),Z1254,Z1254⟩,⟨Z2214,(R (R (R Z6348 u16 16) u64 64) u80 80),Z2214,Z2214⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R (R Z7478 u16 16) u64 64) u80 80),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u76 Z599 76),Z4844,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1418,(R Z5634 u106 106),Z1418,Z1418⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6548,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3564⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3881,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z979,Z5195,Z979,Z979⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6046,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u60 Z2646 60),Z6793,(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨Z276,(R Z4341 u106 106),Z276,Z276⟩,⟨Z1140,Z5343,Z1140,Z1140⟩,⟨Z1970,Z6226,Z1970,Z1970⟩,⟨(R u113 Z2927 113),Z7381,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z429,Z4764,Z429,Z429⟩,⟨Z1329,(R (R Z5501 u62 62) u126 126),Z1329,Z1329⟩,⟨(R u60 Z2248 60),Z6396,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z3328,Z7547,Z3328,Z3328⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4896 u62 62) u126 126),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u76 Z1456 76),(R (R (R Z5691 u62 62) u106 106) u126 126),(R u76 Z1456 76),(R u76 Z1456 76)⟩,⟨(R u49 Z2492 49),Z6582,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4033,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z997,Z5223,Z997,Z997⟩,⟨Z1765,Z6086,Z1765,Z1765⟩,⟨Z2734,(R Z6868 u64 64),Z2734,Z2734⟩⟩,⟨⟨Z296,Z4425,Z296,Z296⟩,⟨Z1192,(R Z5383 u106 106),Z1192,Z1192⟩,⟨(R (R u103 Z2028 103) u104 104),Z6280,(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨(R u63 (R u60 Z3005 60) 63),(R (R Z7421 u16 16) u80 80),(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨Z491,Z4788,Z491,Z491⟩,⟨Z1359,Z5537,Z1359,Z1359⟩,⟨(R u109 Z2317 109),Z6432,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3422,(R Z7689 u104 104),Z3422,Z3422⟩⟩,⟨⟨Z722,Z5076,Z722,Z722⟩,⟨(R u93 Z1493 93),(R (R Z5748 u62 62) u126 126),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2517 113),(R Z6614 u104 104),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3764,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z5109,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1553,Z5974,Z1553,Z1553⟩,⟨(R u113 Z2554 113),Z6664,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u76 Z181 76),Z4202,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1030,(R Z5261 u106 106),Z1030,Z1030⟩,⟨(R u100 Z1859 100),(R Z6140 u104 104),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2817,Z6987,Z2817,Z2817⟩⟩,⟨⟨Z340,Z4608,Z340,Z340⟩,⟨(R u24 Z1214 24),Z5434,(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨Z2157,(R (R Z6324 u16 16) u80 80),Z2157,Z2157⟩,⟨(R u60 Z3066 60),(R (R (R Z7461 u16 16) u80 80) u104 104),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R u76 Z544 76),Z4822,(R u76 Z544 76),(R u76 Z544 76)⟩,⟨Z1396,(R (R Z5596 u62 62) u126 126),Z1396,Z1396⟩,⟨(R u109 Z2364 109),Z6520,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3501,(R Z7815 u104 104),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3823,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z932,Z5159,Z932,Z932⟩,⟨(R Z1604 u127 127),Z6014,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u113 Z2602 113),(R (R Z6733 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z255,(R Z4288 u106 106),Z255,Z255⟩,⟨(R u24 Z1096 24),Z5318,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1924,Z6184,Z1924,Z1924⟩,⟨(R u24 Z2856 24),(R (R Z7199 u16 16) u80 80),(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩,⟨⟨Z366,(R (R Z4704 u62 62) u126 126),Z366,Z366⟩,⟨(R u93 Z1286 93),(R Z5474 u106 106),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2224,Z6362,Z2224,Z2224⟩,⟨(R (R (R Z3311 u124 124) u126 126) u127 127),(R (R (R Z7485 u16 16) u64 64) u80 80),(R (R (R Z3311 u124 124) u126 126) u127 127),(R (R (R Z3311 u124 124) u126 126) u127 127)⟩⟩,⟨⟨(R u76 Z607 76),(R Z4852 u106 106),(R u76 Z607 76),(R u76 Z607 76)⟩,⟨(R u60 Z1426 60),(R (R Z5641 u62 62) u126 126),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R Z2456 u64 64),Z6556,(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3574⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3886,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z984,Z5202,Z984,Z984⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6060,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u100 Z2664 100),Z6803,(R u100 Z2664 100),(R u100 Z2664 100)⟩⟩,⟨⟨Z284,Z4370,Z284,Z284⟩,⟨(R Z1145 u88 88),(R (R Z5350 u62 62) u126 126),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R Z1974 u104 104),Z6242,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2942,(R (R Z7404 u16 16) u80 80),Z2942,Z2942⟩⟩,⟨⟨(R u65 Z447 65),Z4770,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1337,Z5515,Z1337,Z1337⟩,⟨(R u100 (R u76 Z2277 76) 100),Z6408,(R u100 (R u76 Z2277 76) 100),(R u100 (R u76 Z2277 76) 100)⟩,⟨Z3351,Z7554,Z3351,Z3351⟩⟩,⟨⟨Z671,Z5059,Z671,Z671⟩,⟨(R u29 Z1473 29),(R (R Z5700 u62 62) u126 126),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u49 Z2505 49),Z6590,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3635⟩⟩,⟨⟨⟨Z139,(R (R Z4043 u62 62) u126 126),Z139,Z139⟩,⟨(R u24 Z1001 24),(R (R Z5233 u62 62) u126 126),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R Z1789 u36 36),Z6094,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2764,(R (R Z6886 u16 16) u80 80),Z2764,Z2764⟩⟩,⟨⟨Z300,(R (R Z4464 u62 62) u126 126),Z300,Z300⟩,⟨(R Z1196 u88 88),(R Z5399 u106 106),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2046,(R (R Z6294 u16 16) u80 80),Z2046,Z2046⟩,⟨(R u63 Z3016 63),(R (R Z7437 u16 16) u80 80),(R u63 Z3016 63),(R u63 Z3016 63)⟩⟩,⟨⟨Z502,Z4795,Z502,Z502⟩,⟨Z1364,Z5555,Z1364,Z1364⟩,⟨(R u109 Z2321 109),Z6440,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3452,Z7712,Z3452,Z3452⟩⟩,⟨⟨(R Z746 u16 16),Z5082,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1497 93),(R (R Z5805 u62 62) u126 126),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2522,(R Z6622 u104 104),Z2522,Z2522⟩,Z3708⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32460 ok32460)
