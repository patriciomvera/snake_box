import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s31896 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211591) (lf 738672805482364950) (lf 57349)) (node (lf 990878240020267148) (lf 1008901980485435408) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 516147) (lf 105564659515436) (lf 516147) (lf 516147)) (node (lf 1585320401457348696) (lf 1071965573368102982) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 40134926016521) (lf 107214597963792) (lf 134152767569976) (lf 40134926016521)) (node (lf 31339370061863) (lf 100065759117336) (lf 31339370061863) (lf 31339370061863)) (node (lf 1630403) (lf 100060793208886) (lf 1630403) (lf 1630403)) (node (lf 15638257863) (lf 891787497708060680) (lf 15638257863) (lf 15638257863))) (node (node (lf 44531361898509) (lf 1008900885470511148) (lf 1107976775717486630) (lf 44531361898509)) (node (lf 61026184060967) (lf 954848888547246108) (lf 61026184060967) (lf 61026184060967)) (node (lf 102158438002440724053245970) (lf 698139315498287116) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16443547861) (lf 8707601870102859120652) (lf 16443547861) (lf 16443547861))) (node (node (lf 87421443301511) (lf 14362894422) (lf 140753059217512) (lf 87421443301511)) (node (lf 65424633159703) (lf 6420241649148895789096) (lf 65424633159703) (lf 65424633159703)) (node (lf 53332287332425) (lf 13288562758) (lf 53332287332425) (lf 53332287332425)) (node (lf 3178773) (lf 828740400520232974) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1597579) (lf 3244369) (lf 9002902903167637831702) (lf 1597579)) (node (lf 319523) (lf 1008911876090232848) (lf 319523) (lf 319523)) (node (lf 4362575925) (lf 123156845821996) (lf 4362575925) (lf 4362575925)) (node (lf 1153045214430691536) (lf 1099009161364930670) (lf 1153045214430691536) (lf 1153045214430691536))) (node (node (lf 1006739467) (lf 1008913529116033048) (lf 134153707094086) (lf 1006739467)) (node (lf 89464347826477860678565896) (lf 8265096191712208519192) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 1035945575395639430) (lf 1008911876090331200) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15906726091) (lf 7674737322161552801800) (lf 15906726091) (lf 15906726091))) (node (node (lf 14161191059) (lf 13087653934) (lf 108864805060656) (lf 14161191059)) (node (lf 26941189333009) (lf 6420223629252828135454) (lf 26941189333009) (lf 26941189333009)) (node (lf 121510599237781) (lf 1098963530625744908) (lf 121510599237781) (lf 121510599237781)) (node (lf 7986913369) (lf 1062957273595084812) (lf 7986913369) (lf 7986913369))) (node (node (lf 7896026202252887867526) (lf 756690501989793808) (lf 9076897071433748742214) (lf 7896026202252887867526)) (node (lf 7010591510958326464662) (lf 98967321215016) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 119311374647448) (lf 107763146645540) (lf 119311374647448) (lf 119311374647448)) (node (lf 3490077) (lf 8560181040999756775438) (lf 3490077) (lf 3490077)))) (node (node (node (lf 11074117765) (lf 3408225) (lf 118758262374436) (lf 11074117765)) (node (lf 125906229469349) (lf 702645109988229144) (lf 125906229469349) (lf 125906229469349)) (node (lf 1564735) (lf 11677532206) (lf 1564735) (lf 1564735)) (node (lf 1925315) (lf 8559928836122088685576) (lf 1925315) (lf 1925315))) (node (node (lf 80999653353768227677749252) (lf 10469531676) (lf 134155988795496) (lf 80999653353768227677749252)) (node (lf 1044936279962452104) (lf 756690504405811228) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 5302214667) (lf 14362001480) (lf 5302214667) (lf 5302214667)) (node (lf 15906676909) (lf 1153056753664835592) (lf 15906676909) (lf 15906676909))) (node (node (lf 99516071190675) (lf 105564055650368) (lf 140753461166128) (lf 99516071190675)) (node (lf 1482805) (lf 783713201681711134) (lf 1482805) (lf 1482805)) (node (lf 65426781003847) (lf 1098963530759962638) (lf 65426781003847) (lf 65426781003847)) (node (lf 140753864720572) (lf 1153002877996924942) (lf 140753864720572) (lf 140753864720572))) (node (node (lf 10330573028832560988168) (lf 864777994168942608) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 3825655833) (lf 11274911784) (lf 3825655833) (lf 3825655833)) (node (lf 1826971) (lf 1098969578946330662) (lf 1826971) (lf 1826971)) (node (lf 3309863) (lf 118757188632596) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4765048839) (lf 3252619) (lf 13288128560) (lf 4765048839)) (node (lf 96218610196615) (lf 7084324427007554584600) (lf 96218610196615) (lf 96218610196615)) (node (lf 11806208975238779568176) (lf 98961147363380) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15906676933) (lf 129751499767816) (lf 15906676933) (lf 15906676933))) (node (node (lf 43432789794827) (lf 864783498371137576) (lf 972867685371478052) (lf 43432789794827)) (node (lf 59926403915789) (lf 810733700068573212) (lf 59926403915789) (lf 59926403915789)) (node (lf 1712209) (lf 698134917183275016) (lf 1712209) (lf 1712209)) (node (lf 130857723298000) (lf 91268860657676) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 7822230220957683957892) (lf 123151745384515) (lf 972886384317235270) (lf 7822230220957683957892)) (node (lf 134702591025317) (lf 8265006123018195828766) (lf 134702591025317) (lf 134702591025317)) (node (lf 8191327264458147414166) (lf 891797948437413910) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3178761) (lf 130851414065166) (lf 3178761) (lf 3178761))) (node (node (lf 972878684850667656) (lf 810742494416699408) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 106115288719513) (lf 810742495758942252) (lf 106115288719513) (lf 106115288719513)) (node (lf 14832803997) (lf 1044936279022436408) (lf 14832803997) (lf 14832803997)) (node (lf 3424567) (lf 1153030366190682132) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375433) (lf 7969732112650693017622) (lf 77978150488493595035746308)) (node (lf 1302559) (lf 98960878764048) (lf 1302559) (lf 1302559)) (node (lf 94905178124558540946620442) (lf 94563235102764) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 123710025179345) (lf 972891879123910736) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 79791760605864921497911300) (lf 548880) (lf 13960249424) (lf 79791760605864921497911300)) (node (lf 57728185999399) (lf 83568118792216) (lf 57728185999399) (lf 57728185999399)) (node (lf 116561454579844) (lf 12214435894) (lf 116561454579844) (lf 116561454579844)) (node (lf 16040911015) (lf 882806691161636872) (lf 16040911015) (lf 16040911015))) (node (node (lf 26939175837705) (lf 13087637548) (lf 140750643052582) (lf 26939175837705)) (node (lf 96218744414351) (lf 963856087936237596) (lf 96218744414351) (lf 96218744414351)) (node (lf 16309215443) (lf 9396248588) (lf 16309215443) (lf 16309215443)) (node (lf 2023543) (lf 8707610877302113878028) (lf 2023543) (lf 2023543))) (node (node (lf 118207768879239) (lf 711652306021711888) (lf 8560226107782356140102) (lf 118207768879239)) (node (lf 101717107957927) (lf 774711499716657192) (lf 101717107957927) (lf 101717107957927)) (node (lf 48933972287513) (lf 14496522328) (lf 48933972287513) (lf 48933972287513)) (node (lf 3211543) (lf 972855590743572494) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1089541) (lf 3473749) (lf 8560262110191096102934) (lf 1089541)) (node (lf 1466531) (lf 116553870278672) (lf 1466531) (lf 1466531)) (node (lf 4094074909) (lf 819750794927980590) (lf 4094074909) (lf 4094074909)) (node (lf 942147) (lf 630578717843881992) (lf 942147) (lf 942147))) (node (node (lf 13624254603) (lf 878294296783290396) (lf 127557308317776) (lf 13624254603)) (node (lf 101716168335497) (lf 6198817663272125448220) (lf 101716168335497) (lf 101716168335497)) (node (lf 44535120453641) (lf 12885540928) (lf 44535120453641) (lf 44535120453641)) (node (lf 1071986469458493610) (lf 1153030365385375752) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 1220629) (lf 12080930868) (lf 17181474864) (lf 1220629)) (node (lf 35737416605713) (lf 756691604051656734) (lf 35737416605713) (lf 35737416605713)) (node (lf 121510330671253) (lf 698140415144149006) (lf 121510330671253) (lf 121510330671253)) (node (lf 7986683961) (lf 8707754992490189996044) (lf 7986683961) (lf 7986683961))) (node (node (lf 13745439023113) (lf 819740897712504848) (lf 1153040265822011472) (lf 13745439023113)) (node (lf 9076653869361651826838) (lf 100066832859176) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 761939) (lf 1062939682415673380) (lf 761939) (lf 761939)) (node (lf 3440927) (lf 1153035863346249742) (lf 3440927) (lf 3440927)))) (node (node (node (lf 13221798021) (lf 3514795) (lf 135250937036836) (lf 13221798021)) (node (lf 6641602578041397330052) (lf 85772107743256) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 4228309039) (lf 1008901980485697582) (lf 4228309039) (lf 4228309039)) (node (lf 8929278100447367282850) (lf 6789077433839769534472) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 95118293049477) (lf 783715955963707422) (lf 17181802604) (lf 95118293049477)) (node (lf 11611234443) (lf 6715389547731715719196) (lf 11611234443) (lf 11611234443)) (node (lf 12249124504285802504266) (lf 963886874261880908) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 131407344877742) (lf 7305550241306580729868) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 86321931657349) (lf 1008913531800387648) (lf 1044942878038360120) (lf 86321931657349)) (node (lf 64324987297813) (lf 95668115193886) (lf 64324987297813) (lf 64324987297813)) (node (lf 103366625961301253300994070) (lf 738675560972320788) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 2105537) (lf 7969669057857863204878) (lf 2105537) (lf 2105537))) (node (node (lf 119307280507029) (lf 10603446288) (lf 119307280507029) (lf 119307280507029)) (node (lf 31339638497305) (lf 116559507521576) (lf 31339638497305) (lf 31339638497305)) (node (lf 999920077649821850) (lf 13154607152) (lf 999920077649821850) (lf 999920077649821850)) (node (lf 3375405) (lf 1153012774004375572) (lf 3375405) (lf 3375405)))) (node (node (node (lf 13355786375) (lf 3449251) (lf 15838576688) (lf 13355786375)) (node (lf 100617059360903) (lf 8264916047727113371672) (lf 100617059360903) (lf 100617059360903)) (node (lf 1441187618913452080) (lf 963869282075770932) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 15369543845) (lf 6125057697579801018376) (lf 15369543845) (lf 15369543845))) (node (node (lf 81605370723237347941498886) (lf 783720896249823267) (lf 891820489365307428) (lf 81605370723237347941498886)) (node (lf 90673421238059478307602444) (lf 819740899189112860) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 53331750412361) (lf 738675560167014408) (lf 53331750412361) (lf 53331750412361)) (node (lf 7986896979) (lf 108861046964236) (lf 7986896979) (lf 7986896979))) (node (node (lf 30238650343447) (lf 117653516173379) (lf 1107994373138595910) (lf 30238650343447)) (node (lf 9002857885867424759972) (lf 10603790366) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9076798001593970114710) (lf 1071941933532561430) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3293449) (lf 6125057700878335901710) (lf 3293449) (lf 3293449))) (node (node (lf 1286299) (lf 94563100622864) (lf 1286299) (lf 1286299)) (node (lf 101716973658265) (lf 8264952087519248678956) (lf 101716973658265) (lf 101716973658265)) (node (lf 6510338127) (lf 108864805756998) (lf 6510338127) (lf 6510338127)) (node (lf 3391803) (lf 90170020102166) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1335429) (lf 3391821) (lf 1107967979624464406) (lf 1335429)) (node (lf 10551960982613777399822) (lf 864791188308672528) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1548443) (lf 11543347244) (lf 1548443) (lf 1548443)) (node (lf 141302345474265) (lf 1107999867945271376) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 92919001325703) (lf 810737553325326360) (lf 15973515374) (lf 92919001325703)) (node (lf 57727649128485) (lf 83568118824984) (lf 57727649128485) (lf 57727649128485)) (node (lf 1630279) (lf 117659958689846) (lf 1630279) (lf 1630279)) (node (lf 1908841) (lf 8560117987306438590472) (lf 1908841) (lf 1908841))) (node (node (lf 10035244958226898321416) (lf 95668450951214) (lf 8560262118987189125158) (lf 10035244958226898321416)) (node (lf 1071952929991475342) (lf 1008892084881047580) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 12544308438262711230546) (lf 828747552983023628) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 13798700558169410289718) (lf 936825693676109836) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 118209782145171) (lf 819738698689216528) (lf 8560262136579375169606) (lf 118209782145171)) (node (lf 105015777091735) (lf 8264916056523206393896) (lf 105015777091735) (lf 105015777091735)) (node (lf 6510288921) (lf 16375832692) (lf 6510288921) (lf 6510288921)) (node (lf 3375385) (lf 7969822180245194080270) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1409392645) (lf 3424599) (lf 1153049058022850582) (lf 1409392645)) (node (lf 88255274414894044227608610) (lf 638992) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 12953559197) (lf 864786790799114286) (lf 12953559197) (lf 12953559197)) (node (lf 1990885) (lf 8559919828922833928200) (lf 1990885) (lf 1990885))) (node (node (lf 7453250302387237781643) (lf 864780749122306076) (lf 135253889826896) (lf 7453250302387237781643)) (node (lf 128105521160357) (lf 7822131141761518780444) (lf 128105521160357) (lf 128105521160357)) (node (lf 57730333810761) (lf 117660629778496) (lf 57730333810761) (lf 57730333810761)) (node (lf 1639370194860933164) (lf 1153035862943596552) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 46731190509587) (lf 864791194952532022) (lf 140750776483888) (lf 46731190509587)) (node (lf 1466419) (lf 6420241643651337650206) (lf 1466419) (lf 1466419)) (node (lf 9003002018649834406036) (lf 85221681004558) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1693418338862694456) (lf 1153035863212032012) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 48929945346057) (lf 954848888546885648) (lf 1153056758496673872) (lf 48929945346057)) (node (lf 31339772813353) (lf 8265006128515753967656) (lf 31339772813353) (lf 31339772813353)) (node (lf 1007711) (lf 140748495478820) (lf 1007711) (lf 1007711)) (node (lf 3195173) (lf 9076842997451894620174) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1543577607) (lf 3211625) (lf 114360350015526) (lf 1543577607)) (node (lf 8412526040113556504708) (lf 8264852997332330070040) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12953575599) (lf 117659421818926) (lf 12953575599) (lf 12953575599)) (node (lf 7047258149) (lf 91268592222216) (lf 7047258149) (lf 7047258149))) (node (node (lf 94568470126730) (lf 89620801503262) (lf 17181884534) (lf 94568470126730)) (node (lf 15771984011) (lf 7895981168451274506268) (lf 15771984011) (lf 15771984011)) (node (lf 61028331806791) (lf 15033172044) (lf 61028331806791) (lf 61028331806791)) (node (lf 17248936169) (lf 81373255860236) (lf 17248936169) (lf 17248936169))) (node (node (lf 117110136316053) (lf 13086851144) (lf 8560181064089500958776) (lf 117110136316053)) (node (lf 93091568007182266614972436) (lf 8264952079822667284510) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 122610110881991) (lf 936833944576983060) (lf 122610110881991) (lf 122610110881991)) (node (lf 3195139) (lf 91268994875406) (lf 3195139) (lf 3195139))) (node (node (lf 101715094446217) (lf 819747494782369808) (lf 101715094446217) (lf 101715094446217)) (node (lf 4362543145) (lf 7084333445201925619756) (lf 4362543145) (lf 4362543145)) (node (lf 6510321693) (lf 127553751547952) (lf 6510321693) (lf 6510321693)) (node (lf 3359023) (lf 972858889278455828) (lf 3359023) (lf 3359023)))) (node (node (node (lf 11208417415) (lf 3416479) (lf 2097200) (lf 11208417415)) (node (lf 8486285992611741450374) (lf 6715425574329711493144) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1153027620231151800) (lf 12080234548) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7047274567) (lf 8560027915313891016712) (lf 7047274567) (lf 7047274567))) (node (node (lf 783713206178758790) (lf 810742501865848876) (lf 8560181053094384680996) (lf 783713206178758790)) (node (lf 846771849111306380) (lf 100066027552796) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 44535388905489) (lf 891797947497889800) (lf 44535388905489) (lf 44535388905489)) (node (lf 16577880275) (lf 134149814779916) (lf 16577880275) (lf 16577880275))) (node (node (lf 47830836371475) (lf 639043) (lf 1098992671441977424) (lf 47830836371475)) (node (lf 9002857885867424645268) (lf 1008893184392658974) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 5973401685) (lf 11141079078) (lf 5973401685) (lf 5973401685)) (node (lf 3244301) (lf 8560027918612425900046) (lf 3244301) (lf 3244301))) (node (node (lf 1286173) (lf 11543085072) (lf 1286173) (lf 1286173)) (node (lf 864792845495992472) (lf 819749695416352812) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 6375989279) (lf 129755526684780) (lf 6375989279) (lf 6375989279)) (node (lf 3375425) (lf 13154566166) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1335431) (lf 3359055) (lf 891820488425783318) (lf 1335431)) (node (lf 999903581552459926) (lf 12214255632) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1466539) (lf 7896161321232462676012) (lf 1466539) (lf 1466539)) (node (lf 1013431976714764496) (lf 1071984265065775208) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 92368171745412) (lf 107212584845336) (lf 118760544075846) (lf 92368171745412)) (node (lf 31339370061833) (lf 10201169944) (lf 31339370061833) (lf 31339370061833)) (node (lf 98531217821732469624815622) (lf 1008911876090298432) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638241449) (lf 936856483760046088) (lf 15638241449) (lf 15638241449))) (node (node (lf 10035389090457605734408) (lf 107214061289518) (lf 107764488011824) (lf 10035389090457605734408)) (node (lf 26941189365801) (lf 116558702215196) (lf 26941189365801) (lf 26941189365801)) (node (lf 119311307530437) (lf 972862741059141644) (lf 119311307530437) (lf 119311307530437)) (node (lf 135805928259766) (lf 140746883989516) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 118209782145159) (lf 83568118398992) (lf 1153040265150922822) (lf 118209782145159)) (node (lf 135802102669463) (lf 8264925063722461151272) (lf 135802102669463) (lf 135802102669463)) (node (lf 123709622509721) (lf 2097307) (lf 123709622509721) (lf 123709622509721)) (node (lf 3375389) (lf 972885281181728782) (lf 3375389) (lf 3375389)))) (node (node (node (lf 10000343173) (lf 3391835) (lf 101166076067876) (lf 10000343173)) (node (lf 99517413531813) (lf 5829873772398985314328) (lf 99517413531813) (lf 99517413531813)) (node (lf 1548469) (lf 8265006131814288850990) (lf 1548469) (lf 1548469)) (node (lf 1990887) (lf 6124958618387998687240) (lf 1990887) (lf 1990887))) (node (node (lf 42333143965709) (lf 89620667285532) (lf 130856380121176) (lf 42333143965709)) (node (lf 1044936279962468516) (lf 6346436651858344083484) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 12101460473106039095304) (lf 622664) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 15906726061) (lf 9003056017858387312648) (lf 15906726061) (lf 15906726061))) (node (node (lf 46731190509573) (lf 12214255651) (lf 1044953867785797680) (lf 46731190509573)) (node (lf 16308936883) (lf 7895981169550786134046) (lf 16308936883) (lf 16308936883)) (node (lf 1761367) (lf 936833944174329870) (lf 1761367) (lf 1761367)) (node (lf 17248985325) (lf 1153051256375050252) (lf 17248985325) (lf 17248985325))) (node (node (lf 48932092846101) (lf 774706000279355408) (lf 1153055660595642472) (lf 48932092846101)) (node (lf 35737953558553) (lf 1008898681950765096) (lf 35737953558553) (lf 35737953558553)) (node (lf 1810643) (lf 936839992360697894) (lf 1810643) (lf 1810643)) (node (lf 3162407) (lf 90169885884436) (lf 3162407) (lf 3162407)))) (node (node (node (lf 2617368583) (lf 3244397) (lf 135251071254566) (lf 2617368583)) (node (lf 88859811084653856798556166) (lf 7084306412609045069848) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12819226783) (lf 100067638165556) (lf 12819226783) (lf 12819226783)) (node (lf 16443580645) (lf 108860778528776) (lf 16443580645) (lf 16443580645))) (node (node (lf 25840603766799) (lf 13087522846) (lf 7969741127546529169444) (lf 25840603766799)) (node (lf 33538393350181) (lf 7895990175650529263644) (lf 33538393350181) (lf 33538393350181)) (node (lf 61028197523471) (lf 15033172046) (lf 61028197523471) (lf 61028197523471)) (node (lf 15906709713) (lf 7674512144379207122956) (lf 15906709713) (lf 15906709713))) (node (node (lf 6641530511650192507012) (lf 589891) (lf 9076770962947600744504) (lf 6641530511650192507012)) (node (lf 134702322573477) (lf 8264961087021922041886) (lf 134702322573477) (lf 134702322573477)) (node (lf 135804116164807) (lf 738675561106538518) (lf 135804116164807) (lf 135804116164807)) (node (lf 3449251) (lf 108861181181966) (lf 3449251) (lf 3449251))) (node (node (lf 828746454143238280) (lf 92364211552272) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 106115288719541) (lf 7895990184446622285868) (lf 106115288719541) (lf 106115288719541)) (node (lf 15101305045) (lf 17181138992) (lf 15101305045) (lf 15101305045)) (node (lf 3309873) (lf 882806691966943252) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1122313) (lf 94562496643088) (lf 118759604551736) (lf 1122313)) (node (lf 26940786663461) (lf 8264952076524132401176) (lf 26940786663461) (lf 26940786663461)) (node (lf 581699) (lf 123157382692916) (lf 581699) (lf 581699)) (node (lf 7986798663) (lf 7969741112153366380552) (lf 7986798663) (lf 7986798663))) (node (node (lf 95668115988614) (lf 94568939356204) (lf 8707836070477622345764) (lf 95668115988614)) (node (lf 8707709974640019669132) (lf 8265006121918684200988) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12396644407632502259728) (lf 1071941932593037320) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2007157) (lf 882795696313630732) (lf 2007157) (lf 2007157))) (node (node (lf 84023517546404981246148614) (lf 1008922871206674499) (lf 1108004268743245912) (lf 84023517546404981246148614)) (node (lf 65424767508503) (lf 7896161313535881281566) (lf 65424767508503) (lf 65424767508503)) (node (lf 53332287348761) (lf 12349038648) (lf 53332287348761) (lf 53332287348761)) (node (lf 3408145) (lf 1153011674090078222) (lf 3408145) (lf 3408145))) (node (node (lf 10478164998020038606860) (lf 95662343831568) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 516157) (lf 864785691690139692) (lf 516157) (lf 516157)) (node (lf 1843297) (lf 17181474971) (lf 1843297) (lf 1843297)) (node (lf 3506497) (lf 127553416003606) (lf 3506497) (lf 3506497)))))) (node (node (node (node (node (lf 90119) (lf 3227975) (lf 6789140491931134230550) (lf 90119)) (node (lf 990895282651873428) (lf 11677319184) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 516139) (lf 94563100852268) (lf 516139) (lf 516139)) (node (lf 1585320401457348688) (lf 1098987171132375110) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 40134926082057) (lf 10939334672) (lf 135252279214136) (lf 40134926082057)) (node (lf 26940786663433) (lf 864774696573861912) (lf 26940786663433) (lf 26940786663433)) (node (lf 1663171) (lf 12214403126) (lf 1663171) (lf 1663171)) (node (lf 15638257831) (lf 972852292208689160) (lf 15638257831) (lf 15638257831))) (node (node (lf 26939175854089) (lf 11543085091) (lf 140748628820006) (lf 26939175854089)) (node (lf 61026184060943) (lf 1008892084880998428) (lf 61026184060943) (lf 61026184060943)) (node (lf 14430150867) (lf 698140415009931276) (lf 14430150867) (lf 14430150867)) (node (lf 16443547829) (lf 1153011673955860492) (lf 16443547829) (lf 16443547829))) (node (node (lf 100615985504407) (lf 15033172035) (lf 140753461870702) (lf 100615985504407)) (node (lf 93696104730989123407855638) (lf 6641602578033813061672) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6510288981) (lf 13959913552) (lf 6510288981) (lf 6510288981)) (node (lf 3195157) (lf 107761669373966) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1335443) (lf 3195219) (lf 1153030366324899862) (lf 1335443)) (node (lf 1351843) (lf 12885426192) (lf 1351843) (lf 1351843)) (node (lf 4362575917) (lf 810743595539005486) (lf 4362575917) (lf 4362575917)) (node (lf 843877) (lf 1108016360619688046) (lf 843877) (lf 843877))) (node (node (lf 80396297311661228071944203) (lf 10939990040) (lf 135253218738246) (lf 80396297311661228071944203)) (node (lf 101716168335525) (lf 116558433779736) (lf 101716168335525) (lf 101716168335525)) (node (lf 1035945575395639430) (lf 12885524544) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15906726059) (lf 7969885227341442498568) (lf 15906726059) (lf 15906726059))) (node (node (lf 12013723795) (lf 819754099167117364) (lf 114362363281456) (lf 12013723795)) (node (lf 35737416622097) (lf 6715371534432717832222) (lf 35737416622097) (lf 35737416622097)) (node (lf 134704738771141) (lf 1107970729880502284) (lf 134704738771141) (lf 134704738771141)) (node (lf 7986913337) (lf 140750642839564) (lf 7986913337) (lf 7986913337))) (node (node (lf 7896026205551489900678) (lf 774704900767711248) (lf 1153055658313941062) (lf 7896026205551489900678)) (node (lf 9076653869361651925158) (lf 7084369471799921393704) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123159866687640) (lf 891802896575283236) (lf 123159866687640) (lf 123159866687640)) (node (lf 3522845) (lf 9076689875064563744782) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13221601413) (lf 3440993) (lf 127554355527716) (lf 13221601413)) (node (lf 125905424130181) (lf 7822122132363240767512) (lf 125905424130181) (lf 125905424130181)) (node (lf 4362592311) (lf 1008901980485681198) (lf 4362592311) (lf 4362592311)) (node (lf 1925283) (lf 1152999579059339272) (lf 1925283) (lf 1925283))) (node (node (lf 81000834017446539126980612) (lf 13087506460) (lf 135255500439656) (lf 81000834017446539126980612)) (node (lf 1400875) (lf 7822176177757792567324) (lf 1400875) (lf 1400875)) (node (lf 15772246155) (lf 15033172040) (lf 15772246155) (lf 15772246155)) (node (lf 1957999) (lf 78074720927756) (lf 1957999) (lf 1957999))) (node (node (lf 117108257235091) (lf 963875879145439267) (lf 891820490707484728) (lf 117108257235091)) (node (lf 31339638464533) (lf 783713201815928862) (lf 31339638464533) (lf 31339638464533)) (node (lf 47834326425623) (lf 1107970730014720014) (lf 47834326425623) (lf 47834326425623)) (node (lf 140753327849660) (lf 82472901722126) (lf 140753327849660) (lf 140753327849660))) (node (node (lf 10330573028832560971784) (lf 86866250678288) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 35737953542185) (lf 1008898681950814248) (lf 35737953542185) (lf 35737953542185)) (node (lf 1728715) (lf 1107976778201088038) (lf 1728715) (lf 1728715)) (node (lf 3326247) (lf 134150351650836) (lf 3326247) (lf 3326247)))) (node (node (node (lf 9597689991) (lf 3309943) (lf 13959299120) (lf 9597689991)) (node (lf 127005338443943) (lf 774702703892070424) (lf 127005338443943) (lf 127005338443943)) (node (lf 1441187619047702584) (lf 954862082686779444) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15906676901) (lf 134149546344456) (lf 15906676901) (lf 15906676901))) (node (node (lf 43432789794823) (lf 11274616867) (lf 1044925280483147812) (lf 43432789794823)) (node (lf 90671650296583557193433100) (lf 8264952078723155656732) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 44535523156041) (lf 698136016694919176) (lf 44535523156041) (lf 44535523156041)) (node (lf 140753462198480) (lf 9395634188) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 7822230220957885309060) (lf 622659) (lf 1044943978355294278) (lf 7822230220957885309060)) (node (lf 134702591025301) (lf 105563719991326) (lf 134702591025301) (lf 134702591025301)) (node (lf 9076798002144061571222) (lf 936833944711200790) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3211529) (lf 134149948997646) (lf 3211529) (lf 3211529))) (node (node (lf 972878684850651272) (lf 819749693805658128) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 101717107875993) (lf 810742496027377708) (lf 101717107875993) (lf 101717107875993)) (node (lf 1810589) (lf 1071957876786708536) (lf 1810589) (lf 1810589)) (node (lf 3506487) (lf 8707800032884510294036) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1106053) (lf 3408201) (lf 8560027923010472411158) (lf 1106053)) (node (lf 10551816850382935736334) (lf 98961281417232) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1564861) (lf 954857684640301100) (lf 1564861) (lf 1564861)) (node (lf 141302345490649) (lf 1044949473161969744) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 79791760605869319544422404) (lf 1597456) (lf 14497120344) (lf 79791760605869319544422404)) (node (lf 57727112241161) (lf 954846689523990552) (lf 57727112241161) (lf 57727112241161)) (node (lf 125357547602052) (lf 1008906378532208694) (lf 125357547602052) (lf 125357547602052)) (node (lf 16577781959) (lf 7305739390291907379208) (lf 16577781959) (lf 16577781959))) (node (node (lf 44531361882121) (lf 810743601377476654) (lf 8560181054193896308774) (lf 44531361882121)) (node (lf 131403384938639) (lf 1008892084881031196) (lf 131403384938639) (lf 131403384938639)) (node (lf 14430134419) (lf 738675560435449868) (lf 14430134419) (lf 14430134419)) (node (lf 7986896983) (lf 1153012773467504652) (lf 7986896983) (lf 7986896983))) (node (node (lf 118209782161559) (lf 774702701744422928) (lf 9002947965552190685254) (lf 118209782161559)) (node (lf 101717107957911) (lf 774711499985092648) (lf 101717107957911) (lf 101717107957911)) (node (lf 5973385241) (lf 15570526312) (lf 5973385241) (lf 5973385241)) (node (lf 3277079) (lf 1044913185855242254) (lf 3277079) (lf 3277079)))) (node (node (node (lf 872488965) (lf 3539285) (lf 9002983967960930648086) (lf 872488965)) (node (lf 1351717) (lf 589840) (lf 1351717) (lf 1351717)) (node (lf 4094009373) (lf 7896026214343152943150) (lf 4094009373) (lf 4094009373)) (node (lf 106994141370981130044981282) (lf 7305541231908302716936) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 11476787339) (lf 774708756574732316) (lf 129756331606096) (lf 11476787339)) (node (lf 128105521160359) (lf 6346391615862070296604) (lf 128105521160359) (lf 128105521160359)) (node (lf 57730333745223) (lf 8265096213702441074752) (lf 57730333745223) (lf 57730333745223)) (node (lf 1941613) (lf 7969930263337716285448) (lf 1941613) (lf 1941613))) (node (node (lf 15944596496403) (lf 12080144436) (lf 972886377069330480) (lf 15944596496403)) (node (lf 35737416572945) (lf 7822176178857304195102) (lf 35737416572945) (lf 35737416572945)) (node (lf 134704470204565) (lf 10403037198) (lf 134704470204565) (lf 134704470204565)) (node (lf 7852597337) (lf 1153030365653811212) (lf 7852597337) (lf 7852597337))) (node (node (lf 31337759301653) (lf 864776894657298448) (lf 9003056057440805912656) (lf 31337759301653)) (node (lf 9076653868811560468630) (lf 864783492532666408) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1007709) (lf 1071946881670430756) (lf 1007709) (lf 1007709)) (node (lf 3473695) (lf 8560262105793049591822) (lf 3473695) (lf 3473695)))) (node (node (node (lf 7231862348606289805445) (lf 3539297) (lf 17181212708) (lf 7231862348606289805445)) (node (lf 8412526040113757855906) (lf 6346391613663047041048) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 4228309023) (lf 11677581358) (lf 4228309023) (lf 4228309023)) (node (lf 1876069) (lf 7969669054559328321544) (lf 1876069) (lf 1876069))) (node (node (lf 774704907278172292) (lf 810737553727979550) (lf 135255903092846) (lf 774704907278172292)) (node (lf 15772000427) (lf 774704902646890524) (lf 15772000427) (lf 15772000427)) (node (lf 12249052440094493458444) (lf 1008922871206674508) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 16040960233) (lf 7969633027961332547596) (lf 16040960233) (lf 16040960233))) (node (node (lf 99516339658901) (lf 12885426211) (lf 1107993272821661752) (lf 99516339658901)) (node (lf 93089501971846011145191444) (lf 810734799177547806) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 103367511432038939215151126) (lf 85222083657748) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 17248821441) (lf 9076473702282449567758) (lf 17248821441) (lf 17248821441))) (node (node (lf 101715094462601) (lf 774711497837576208) (lf 101715094462601) (lf 101715094462601)) (node (lf 3825639465) (lf 117659019165736) (lf 3825639465) (lf 3825639465)) (node (lf 1810525) (lf 108862053597232) (lf 1810525) (lf 1810525)) (node (lf 3391789) (lf 828743699055116308) (lf 3391789) (lf 3391789)))) (node (node (node (lf 10134610055) (lf 3539321) (lf 15972810800) (lf 10134610055)) (node (lf 127005875364007) (lf 94568200896536) (lf 127005875364007) (lf 127005875364007)) (node (lf 141300197744825) (lf 1008905279020564532) (lf 141300197744825) (lf 141300197744825)) (node (lf 9003074085041038983332) (lf 6789140484234552836104) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 81605370723245044590043142) (lf 783720904101576748) (lf 972885282658123812) (lf 81605370723245044590043142)) (node (lf 95119232770189) (lf 819740899323330588) (lf 95119232770189) (lf 95119232770189)) (node (lf 44535523123217) (lf 747682759421771784) (lf 44535523123217) (lf 44535523123217)) (node (lf 16577896691) (lf 114358605185036) (lf 16577896691) (lf 16577896691))) (node (node (lf 47830836387863) (lf 117660831105102) (lf 140750777516102) (lf 47830836387863)) (node (lf 9002857885867424759956) (lf 86866653708318) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1777753) (lf 1107970730551590934) (lf 1777753) (lf 1777753)) (node (lf 3326217) (lf 738668407435853838) (lf 3326217) (lf 3326217))) (node (node (lf 1302683) (lf 94563234840592) (lf 1302683) (lf 1302683)) (node (lf 106115288604825) (lf 98967589650476) (lf 106115288604825) (lf 106115288604825)) (node (lf 6510338079) (lf 114362363895888) (lf 6510338079) (lf 6510338079)) (node (lf 3440955) (lf 91269531746326) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1597573) (lf 3440973) (lf 7305739397988488773654) (lf 1597573)) (node (lf 86441664369572064459407374) (lf 100060658843664) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1564851) (lf 954857684640317484) (lf 1564851) (lf 1564851)) (node (lf 141302345474257) (lf 140751448268880) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 92919001325701) (lf 819744752580083736) (lf 16510386294) (lf 92919001325701)) (node (lf 31338833158153) (lf 954846689524023320) (lf 31338833158153) (lf 31338833158153)) (node (lf 47834058006599) (lf 123157516910646) (lf 47834058006599) (lf 47834058006599)) (node (lf 7047028777) (lf 9076626821371245559816) (lf 7047028777) (lf 7047028777))) (node (node (lf 10035389073414974177288) (lf 95662612267043) (lf 9076770953051996094502) (lf 10035389073414974177288)) (node (lf 1071961176664260750) (lf 10469621788) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 12544200349672429731860) (lf 107762542542860) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 135805995245751) (lf 972854491231944716) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 100615985488007) (lf 864774695634010128) (lf 8781623065464292442182) (lf 100615985488007)) (node (lf 135802505339063) (lf 94569274638376) (lf 135802505339063) (lf 135802505339063)) (node (lf 5973286937) (lf 16509747227) (lf 5973286937) (lf 5973286937)) (node (lf 3408153) (lf 8560117990604973473806) (lf 3408153) (lf 3408153)))) (node (node (node (lf 2483134469) (lf 3473751) (lf 9076897045045469675542) (lf 2483134469)) (node (lf 88255274378863047984037892) (lf 14227767312) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1581245) (lf 864786791201767470) (lf 1581245) (lf 1581245)) (node (lf 1876163) (lf 1152998479547695112) (lf 1876163) (lf 1876163))) (node (node (lf 1155085) (lf 107212853280796) (lf 17181573200) (lf 1155085)) (node (lf 128104447385737) (lf 7895918118056491204636) (lf 128104447385737) (lf 128104447385737)) (node (lf 48933703852041) (lf 123158187999296) (lf 48933703852041) (lf 48933703852041)) (node (lf 13429720636300764741676) (lf 8560262102494514708488) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 29139004497941) (lf 107214598111286) (lf 1062963868517138480) (lf 29139004497941)) (node (lf 3691421747) (lf 7084324430306089467934) (lf 3691421747) (lf 3691421747)) (node (lf 9002984002601856041108) (lf 828747553117241358) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1693418338057388088) (lf 8707836057283482812428) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 48932092846103) (lf 1008892084880637968) (lf 9076843038133824847960) (lf 48932092846103)) (node (lf 31339772813337) (lf 105564391079976) (lf 31339772813337) (lf 31339772813337)) (node (lf 680011) (lf 91269867372582) (lf 680011) (lf 680011)) (node (lf 3227941) (lf 1153049057485979662) (lf 3227941) (lf 3227941)))) (node (node (node (lf 2617319431) (lf 3309929) (lf 127554489745446) (lf 2617319431)) (node (lf 1368103) (lf 86871619387416) (lf 1368103) (lf 1368103)) (node (lf 12953575583) (lf 123156980039726) (lf 12953575583) (lf 12953575583)) (node (lf 7315693605) (lf 9127198728) (lf 7315693605) (lf 7315693605))) (node (node (lf 774704907278172292) (lf 107212987547678) (lf 747687701318516772) (lf 774704907278172292)) (node (lf 8633859947400709554314) (lf 8264916049926136627228) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 44535523106831) (lf 1008922871206674510) (lf 44535523106831) (lf 44535523106831)) (node (lf 16040927441) (lf 6051198665889813790732) (lf 16040927441) (lf 16040927441))) (node (node (lf 99516339626117) (lf 116561319460936) (lf 9076689898154307928120) (lf 99516339626117)) (node (lf 93091568025198314593222676) (lf 98966650126366) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 122610110881943) (lf 1044920335634071572) (lf 122610110881943) (lf 122610110881943)) (node (lf 3219847) (lf 9529851918) (lf 3219847) (lf 3219847))) (node (node (lf 119307280490633) (lf 864783491727163408) (lf 119307280490633) (lf 119307280490633)) (node (lf 4362543129) (lf 783720898263105580) (lf 4362543129) (lf 4362543129)) (node (lf 6241820749) (lf 130852286480432) (lf 6241820749) (lf 6241820749)) (node (lf 3178801) (lf 1044916484390125588) (lf 3178801) (lf 3178801)))) (node (node (node (lf 13355901063) (lf 3383707) (lf 13154844728) (lf 13355901063)) (node (lf 8486322021408760414342) (lf 7084360455804573614104) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 140750441922748) (lf 8265096207105371308084) (lf 140750441922748) (lf 140750441922748)) (node (lf 7047274535) (lf 1153011673687425032) (lf 7047274535) (lf 7047274535))) (node (node (lf 86871016292486) (lf 864785697394393132) (lf 8707755005684329529380) (lf 86871016292486)) (node (lf 1062952877763674276) (lf 864776895597117468) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 53331750395921) (lf 936833943771676680) (lf 53331750395921) (lf 53331750395921)) (node (lf 16577880243) (lf 135249326424076) (lf 16577880243) (lf 16577880243))) (node (node (lf 47832446984211) (lf 1597518) (lf 140751448604752) (lf 47832446984211)) (node (lf 1499191) (lf 10603823134) (lf 1499191) (lf 1499191)) (node (lf 48934106603545) (lf 1269808) (lf 48934106603545) (lf 48934106603545)) (node (lf 3162383) (lf 8781388847497343172622) (lf 3162383) (lf 3162383))) (node (node (lf 10478020865789331144716) (lf 810743593928343568) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 833265998702641304) (lf 8264961094718503436332) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 15101321431) (lf 130855038312558) (lf 15101321431) (lf 15101321431)) (node (lf 3408193) (lf 108861718052886) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1597575) (lf 3408207) (lf 972885281718599702) (lf 1597575)) (node (lf 999903581552459918) (lf 105557948629008) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1466523) (lf 8265096202707324796972) (lf 1466523) (lf 1466523)) (node (lf 1153045214564942040) (lf 1099005862830047336) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 756688309476966532) (lf 107212584878104) (lf 127556637229126) (lf 756688309476966532)) (node (lf 57728186064937) (lf 963853888912998424) (lf 57728186064937) (lf 57728186064937)) (node (lf 126458200121538) (lf 12885491776) (lf 126458200121538) (lf 126458200121538)) (node (lf 128108541542568) (lf 972885280779075592) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 1543675923) (lf 1008901984982138926) (lf 936849882931986480) (lf 1543675923)) (node (lf 35737416622125) (lf 117658213859356) (lf 35737416622125) (lf 35737416622125)) (node (lf 134704738771155) (lf 1044920335097200652) (lf 134704738771155) (lf 134704738771155)) (node (lf 135805928128694) (lf 891820487754694668) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 6715326495144419672198) (lf 954846689523597328) (lf 9003056051943247773766) (lf 6715326495144419672198)) (node (lf 100617327796375) (lf 95668786282536) (lf 100617327796375) (lf 100617327796375)) (node (lf 123709622493337) (lf 747687708499165220) (lf 123709622493337) (lf 123709622493337)) (node (lf 3391773) (lf 1044942875219787790) (lf 3391773) (lf 3391773)))) (node (node (node (lf 11074084997) (lf 3473755) (lf 13154680868) (lf 11074084997)) (node (lf 95119098552453) (lf 6346382606463792283672) (lf 95119098552453) (lf 95119098552453)) (node (lf 12684992669) (lf 105564793733166) (lf 12684992669) (lf 12684992669)) (node (lf 1892547) (lf 639585917098639368) (lf 1892547) (lf 1892547))) (node (node (lf 42334217707533) (lf 954870333855924252) (lf 134154915053656) (lf 42334217707533)) (node (lf 1044928033423917192) (lf 6420223628153316507676) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 99135754527527676485877768) (lf 117653516173384) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1941733) (lf 9076842994153359736840) (lf 1941733) (lf 1941733))) (node (node (lf 46732801187861) (lf 12215148598) (lf 1062968266563715120) (lf 46732801187861)) (node (lf 12282388627) (lf 8264916051025648255006) (lf 12282388627) (lf 12282388627)) (node (lf 65426915254343) (lf 972862741193359374) (lf 65426915254343) (lf 65426915254343)) (node (lf 16443613373) (lf 1153056753933271052) (lf 16443613373) (lf 16443613373))) (node (node (lf 48932092846089) (lf 783713199668314128) (lf 48932092846089) (lf 48932092846089)) (node (lf 4362543159) (lf 11274879016) (lf 4362543159) (lf 4362543159)) (node (lf 1810587) (lf 972868789379727398) (lf 1810587) (lf 1810587)) (node (lf 3211559) (lf 9932505108) (lf 3211559) (lf 3211559)))) (node (node (node (lf 4764852231) (lf 3285391) (lf 17181229094) (lf 4764852231)) (node (lf 88859811120682653817520134) (lf 756688305114120216) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 864796144030826654) (lf 864790089736650804) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15638241477) (lf 114358336749576) (lf 15638241477) (lf 15638241477))) (node (node (lf 43432789811215) (lf 774711505823563816) (lf 8560036937906308562980) (lf 43432789811215)) (node (lf 26941055082509) (lf 8264925057125391384604) (lf 26941055082509) (lf 26941055082509)) (node (lf 100948774286038799349235726) (lf 117661971955796) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 17248919761) (lf 82472767504396) (lf 17248919761) (lf 17248919761))) (node (node (lf 7822122132367603810436) (lf 1597512) (lf 1153049060304551992) (lf 7822122132367603810436)) (node (lf 134702322573461) (lf 100066161770526) (lf 134702322573461) (lf 134702322573461)) (node (lf 135804653068487) (lf 747682760361295894) (lf 135804653068487) (lf 135804653068487)) (node (lf 3482023) (lf 114358739402766) (lf 3482023) (lf 3482023))) (node (node (lf 972861642219094152) (lf 1008898681950502928) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 101717107974313) (lf 8264925065921484406828) (lf 101717107974313) (lf 101717107974313)) (node (lf 1843421) (lf 107764488822840) (lf 1843421) (lf 1843421)) (node (lf 3391797) (lf 936856484565352468) (lf 3391797) (lf 3391797)))) (node (node (node (lf 13745036271623) (lf 107213926793232) (lf 127555697705016) (lf 13745036271623)) (node (lf 31338833174565) (lf 98966247473176) (lf 31338833174565) (lf 31338833174565)) (node (lf 614467) (lf 7822284278442500816950) (lf 614467) (lf 614467)) (node (lf 6912794663) (lf 8560036922513145774088) (lf 6912794663) (lf 6912794663))) (node (node (lf 783713206178758790) (lf 107213927055404) (lf 1153049058962374692) (lf 783713206178758790)) (node (lf 1062952877763625100) (lf 105563585773596) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1835217) (lf 1098963530357309448) (lf 1835217) (lf 1835217)) (node (lf 7852433461) (lf 7305649320498383061004) (lf 7852433461) (lf 7852433461))) (node (node (lf 87421443301523) (lf 14227767363) (lf 140751985475672) (lf 87421443301523)) (node (lf 30239992635415) (lf 116558836432926) (lf 30239992635415) (lf 30239992635415)) (node (lf 5973401673) (lf 1605787) (lf 5973401673) (lf 5973401673)) (node (lf 3457297) (lf 747675606690611214) (lf 3457297) (lf 3457297))) (node (node (lf 85837127663780156267462668) (lf 95662612267024) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 499763) (lf 7822284272944942678060) (lf 499763) (lf 499763)) (node (lf 53332555800657) (lf 936857584546742342) (lf 53332555800657) (lf 53332555800657)) (node (lf 3522881) (lf 135249997512726) (lf 3522881) (lf 3522881)))))) (node (node (node (node (node (lf 548871) (lf 3293511) (lf 882795696984719382) (lf 548871)) (node (lf 990895282651873420) (lf 819754091852234768) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 516123) (lf 94563235069996) (lf 516123) (lf 516123)) (node (lf 1585320401457315920) (lf 1107994370387132486) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 79790579942186610048679940) (lf 13086818320) (lf 17181376568) (lf 79790579942186610048679940)) (node (lf 57727649128487) (lf 8265006119719660945432) (lf 57727649128487) (lf 57727649128487)) (node (lf 1728707) (lf 963870381587398710) (lf 1728707) (lf 1728707)) (node (lf 16577847527) (lf 1044909887320358920) (lf 16577847527) (lf 16577847527))) (node (node (lf 44531361898505) (lf 11544059948) (lf 8560118003799113007142) (lf 44531361898505)) (node (lf 61026049777679) (lf 10469572636) (lf 61026049777679) (lf 61026049777679)) (node (lf 16309199059) (lf 9395462156) (lf 16309199059) (lf 16309199059)) (node (lf 16443416757) (lf 747674507178983436) (lf 16443416757) (lf 16443416757))) (node (node (lf 118208171548823) (lf 15033983072) (lf 140753998741622) (lf 118208171548823)) (node (lf 93696104703966975552176150) (lf 6715389554328785485864) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 53332287332377) (lf 14496235547) (lf 53332287332377) (lf 53332287332377)) (node (lf 3277077) (lf 891790796242944014) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1597587) (lf 3391829) (lf 7969930271034297679894) (lf 1597587)) (node (lf 1368227) (lf 5100863504) (lf 1368227) (lf 1368227)) (node (lf 4362575901) (lf 8264952088618760306734) (lf 4362575901) (lf 4362575901)) (node (lf 876647) (lf 140753461534830) (lf 876647) (lf 876647))) (node (node (lf 9597722763) (lf 10201096216) (lf 17181491270) (lf 9597722763)) (node (lf 92919941079177) (lf 117657945423896) (lf 92919941079177) (lf 92919941079177)) (node (lf 48933703852103) (lf 954868679756595264) (lf 48933703852103) (lf 48933703852103)) (node (lf 16040943819) (lf 8560181037701221892104) (lf 16040943819) (lf 16040943819))) (node (node (lf 14161207443) (lf 864790095440904244) (lf 118760409858096) (lf 14161207443)) (node (lf 35737416605737) (lf 7084306415907579953182) (lf 35737416605737) (lf 35737416605737)) (node (lf 119311307415701) (lf 140747891376140) (lf 119311307415701) (lf 119311307415701)) (node (lf 7986815065) (lf 7674737324360576057356) (lf 7986815065) (lf 7986815065))) (node (node (lf 7896026205551422750854) (lf 783712100156669968) (lf 1153056757825585222) (lf 7896026205551422750854)) (node (lf 9076653869361651925142) (lf 819747495990444072) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123159866671256) (lf 972867689868099620) (lf 123159866671256) (lf 123159866671256)) (node (lf 3359007) (lf 1153030365788028942) (lf 3359007) (lf 3359007)))) (node (node (node (lf 11074183301) (lf 3473761) (lf 129753378816036) (lf 11074183301)) (node (lf 99517413499013) (lf 7895909108658213191704) (lf 99517413499013) (lf 99517413499013)) (node (lf 4362592303) (lf 11677564974) (lf 4362592303) (lf 4362592303)) (node (lf 1990851) (lf 81372987424776) (lf 1990851) (lf 1990851))) (node (node (lf 81000834017453136398098436) (lf 774708756708950046) (lf 17181769832) (lf 81000834017453136398098436)) (node (lf 3154485291) (lf 8264898035527627112476) (lf 3154485291) (lf 3154485291)) (node (lf 128656485138570) (lf 123151745400908) (lf 128656485138570) (lf 128656485138570)) (node (lf 16040943791) (lf 6051171644292049518604) (lf 16040943791) (lf 16040943791))) (node (node (lf 99516339626131) (lf 963875879145463872) (lf 936856486981271608) (lf 99516339626131)) (node (lf 64325255864357) (lf 7895990176750040891422) (lf 64325255864357) (lf 64325255864357)) (node (lf 65426780905495) (lf 140747891392526) (lf 65426780905495) (lf 65426780905495)) (node (lf 134156258083004) (lf 675618012652552206) (lf 134156258083004) (lf 134156258083004))) (node (node (lf 84122774184073) (lf 86866519113744) (lf 84122774184073) (lf 84122774184073)) (node (lf 35737953542169) (lf 11274928168) (lf 35737953542169) (lf 35737953542169)) (node (lf 1728667) (lf 140748629696550) (lf 1728667) (lf 1728667)) (node (lf 3424553) (lf 135249863294996) (lf 3424553) (lf 3424553)))) (node (node (node (lf 10134560903) (lf 3342711) (lf 14496235568) (lf 10134560903)) (node (lf 100616656707719) (lf 774702704026288152) (lf 100616656707719) (lf 100616656707719)) (node (lf 1441187619047702576) (lf 12080185396) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 16443547845) (lf 135249057988616) (lf 16443547845) (lf 16443547845))) (node (node (lf 43433863667727) (lf 11275624488) (lf 140748494602276) (lf 43433863667727)) (node (lf 90673421238059478307651620) (lf 98966515908636) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 53331750412365) (lf 10402988040) (lf 53331750412365) (lf 53331750412365)) (node (lf 140753462165712) (lf 101164465455116) (lf 140753462165712) (lf 140753462165712))) (node (node (lf 1237015) (lf 1597516) (lf 1062958376864809030) (lf 1237015)) (node (lf 134702322458773) (lf 86866519457822) (lf 134702322458773) (lf 134702322458773)) (node (lf 9076770979996205891734) (lf 972862741730230294) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3227913) (lf 135249460641806) (lf 3227913) (lf 3227913))) (node (node (lf 237595) (lf 864785690750451728) (lf 237595) (lf 237595)) (node (lf 106115288703145) (lf 810742496161595436) (lf 106115288703145) (lf 106115288703145)) (node (lf 1826911) (lf 1098979474550980664) (lf 1826911) (lf 1826911)) (node (lf 3277113) (lf 1153035863748902932) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 1138821) (lf 3457353) (lf 747680004737122326) (lf 1138821)) (node (lf 10551960965571011592206) (lf 954862082686615568) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1548467) (lf 963864884029259820) (lf 1548467) (lf 1548467)) (node (lf 141302345490641) (lf 1071971070926241872) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 79791760605869320014209030) (lf 756694357796782104) (lf 15570862184) (lf 79791760605869320014209030)) (node (lf 31339370061861) (lf 963853888912949272) (lf 31339370061861) (lf 31339370061861)) (node (lf 1026937276495052932) (lf 12214452278) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16577781927) (lf 7674674271766769500168) (lf 16577781927) (lf 16577781927))) (node (node (lf 44533509398541) (lf 819750800632234030) (lf 1153030367398641702) (lf 44533509398541)) (node (lf 855780147877691534) (lf 10469605404) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 8929188018558074372242) (lf 747682759690207244) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7986798679) (lf 828739301008605196) (lf 7986798679) (lf 7986798679))) (node (node (lf 100615985488019) (lf 783709901133381648) (lf 9076734941847163109446) (lf 100615985488019)) (node (lf 135802102669491) (lf 774711500119310376) (lf 135802102669491) (lf 135802102669491)) (node (lf 6510288969) (lf 15838961772) (lf 6510288969) (lf 6510288969)) (node (lf 3293463) (lf 140747018207246) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1409359877) (lf 3359063) (lf 9076770944255903072278) (lf 1409359877)) (node (lf 29140078370853) (lf 123151745384464) (lf 29140078370853) (lf 29140078370853)) (node (lf 12953559221) (lf 8264961095818015064110) (lf 12953559221) (lf 12953559221)) (node (lf 1892581) (lf 7674476113383164837896) (lf 1892581) (lf 1892581))) (node (node (lf 13624270987) (lf 878296495806578716) (lf 130855843250256) (lf 13624270987)) (node (lf 128104447402121) (lf 7084261378811794538524) (lf 128104447402121) (lf 128104447402121)) (node (lf 48933166964745) (lf 116561118134336) (lf 48933166964745) (lf 48933166964745)) (node (lf 59930564993069) (lf 8560226073697495678984) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 29138736029715) (lf 13087703092) (lf 1044943972181000240) (lf 29138736029715)) (node (lf 11215908654132681343016) (lf 8264898036627138740254) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 9003002018649834406084) (lf 738675560569667598) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 7852597305) (lf 7969930265536739541004) (lf 7852597305) (lf 7852597305))) (node (node (lf 48929945346069) (lf 85766739034128) (lf 1153049061915164752) (lf 48929945346069)) (node (lf 1515577) (lf 864783492666884136) (lf 1515577) (lf 1515577)) (node (lf 778323) (lf 1098968479434702884) (lf 778323) (lf 778323)) (node (lf 3522847) (lf 8781623034677966864398) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1105927) (lf 3162467) (lf 11140464678) (lf 1105927)) (node (lf 8412490009117514285188) (lf 711652309108768792) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 4228243487) (lf 8265096203806836424750) (lf 4228243487) (lf 4228243487)) (node (lf 7315726437) (lf 8559964864919107715080) (lf 7315726437) (lf 7315726437))) (node (node (lf 85771370446980) (lf 86866250981406) (lf 17181818990) (lf 85771370446980)) (node (lf 11745452171) (lf 774704902915325980) (lf 11745452171) (lf 11745452171)) (node (lf 100344827939109294114947084) (lf 14227767372) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 17248936173) (lf 8707502790911056789516) (lf 17248936173) (lf 17248936173))) (node (node (lf 117108525703317) (lf 12885450816) (lf 140750643200056) (lf 117108525703317)) (node (lf 93091568025198314593337380) (lf 810734799445983262) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 119311441748167) (lf 107762542608404) (lf 119311441748167) (lf 119311441748167)) (node (lf 17248821441) (lf 1153003977508569102) (lf 17248821441) (lf 17248821441))) (node (node (lf 119307280507017) (lf 783718697226534928) (lf 119307280507017) (lf 119307280507017)) (node (lf 3825639449) (lf 123156577386536) (lf 3825639449) (lf 3825639449)) (node (lf 6510321749) (lf 114359611818032) (lf 6510321749) (lf 6510321749)) (node (lf 3440941) (lf 107762072027156) (lf 3440941) (lf 3440941)))) (node (node (node (lf 11208351879) (lf 3187075) (lf 16375513136) (lf 11208351879)) (node (lf 6715398561535624495238) (lf 8264925054926368129048) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 106115624304824) (lf 12080218164) (lf 106115624304824) (lf 106115624304824)) (node (lf 7449944167) (lf 7305649318299359805448) (lf 7449944167) (lf 7449944167))) (node (node (lf 96217938911371) (lf 783720897659125804) (lf 1044942876696182820) (lf 96217938911371)) (node (lf 130303739125901) (lf 7822239228152575868956) (lf 130303739125901) (lf 130303739125901)) (node (lf 53331750412305) (lf 85221278351368) (lf 53331750412305) (lf 53331750412305)) (node (lf 16443662547) (lf 118756651761676) (lf 16443662547) (lf 16443662547))) (node (node (lf 47832447000599) (lf 123156241842254) (lf 972891881875374160) (lf 47832447000599)) (node (lf 9002839869819446395028) (lf 954849988058906654) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 53332287348821) (lf 11007123492) (lf 53332287348821) (lf 53332287348821)) (node (lf 3457291) (lf 882795696447848462) (lf 3457291) (lf 3457291))) (node (node (lf 1269907) (lf 954857684640038928) (lf 1269907) (lf 1269907)) (node (lf 7084382990303170461848) (lf 7084369473998944649260) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 6376054863) (lf 118760410407000) (lf 6376054863) (lf 6376054863)) (node (lf 3473723) (lf 10066722838) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 1138823) (lf 3457357) (lf 7969822184643240591382) (lf 1138823)) (node (lf 855771350710796430) (lf 954863182198259728) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1564843) (lf 1008900880974069804) (lf 1564843) (lf 1564843)) (node (lf 141302345441489) (lf 1044953871208480856) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 756688309476966532) (lf 864780748853870616) (lf 2097348) (lf 756688309476966532)) (node (lf 57728185999397) (lf 963853888912982040) (lf 57728185999397) (lf 57728185999397)) (node (lf 56630687899719) (lf 105558351347776) (lf 56630687899719) (lf 56630687899719)) (node (lf 13282128667113555558440) (lf 1153022668803866632) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 10035389090457605750796) (lf 95662612439086) (lf 1153049059096592422) (lf 10035389090457605750796)) (node (lf 1071961176664227982) (lf 7896161312436369653788) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 102762974726248130400632852) (lf 891797947766325260) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 135805189939383) (lf 1044912086343614476) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 118208171532423) (lf 83567715745808) (lf 9002983994349209714758) (lf 118208171532423)) (node (lf 101717107859607) (lf 7084333443002902364200) (lf 101717107859607) (lf 101717107859607)) (node (lf 123709622509781) (lf 16510050422) (lf 123709622509781) (lf 123709622509781)) (node (lf 3424537) (lf 9076626824669780443150) (lf 3424537) (lf 3424537)))) (node (node (node (lf 2483200005) (lf 3490135) (lf 91270471270436) (lf 2483200005)) (node (lf 88255274414891845003001860) (lf 14362001424) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12685058221) (lf 7822284274044454305838) (lf 12685058221) (lf 12685058221)) (node (lf 1876131) (lf 78074452492296) (lf 1876131) (lf 1876131))) (node (node (lf 24740957888523) (lf 89620667269148) (lf 127557845188696) (lf 24740957888523)) (node (lf 128105521160329) (lf 8264852999531353325596) (lf 128105521160329) (lf 128105521160329)) (node (lf 57729796874249) (lf 5235114056) (lf 57729796874249) (lf 57729796874249)) (node (lf 1941739) (lf 9076770936559321677832) (lf 1941739) (lf 1941739))) (node (node (lf 46731190542357) (lf 100066497511478) (lf 1107999865461932080) (lf 46731190542357)) (node (lf 12282405043) (lf 774706002426953758) (lf 12282405043) (lf 12282405043)) (node (lf 9003002017000365523092) (lf 107762542559246) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1693417238545760312) (lf 1153040261258608652) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 31337759285257) (lf 10469212176) (lf 1153049062452035672) (lf 31337759285257)) (node (lf 3825655861) (lf 92364211814440) (lf 3825655861) (lf 3825655861)) (node (lf 104576584825608356753915930) (lf 107763280863270) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3260709) (lf 1153052356020912142) (lf 3260709) (lf 3260709)))) (node (node (node (lf 4764803079) (lf 3342697) (lf 130853024677926) (lf 4764803079)) (node (lf 30239724216359) (lf 6641584554839210524696) (lf 30239724216359) (lf 30239724216359)) (node (lf 12819292335) (lf 7084369478396991160372) (lf 12819292335) (lf 12819292335)) (node (lf 7852564517) (lf 101164197019656) (lf 7852564517) (lf 7852564517))) (node (node (lf 94568470126724) (lf 10940039198) (lf 6789149506826970382372) (lf 94568470126724)) (node (lf 1417261) (lf 94568469331996) (lf 1417261) (lf 1417261)) (node (lf 61028331806735) (lf 14227767374) (lf 61028331806735) (lf 61028331806735)) (node (lf 17248936145) (lf 666609713886167052) (lf 17248936145) (lf 17248936145))) (node (node (lf 117108525670533) (lf 117653516124227) (lf 1153030368606601272) (lf 117108525670533)) (node (lf 101716973740197) (lf 7084369466302363254814) (lf 101716973740197) (lf 101716973740197)) (node (lf 135804250415303) (lf 1071941933398343700) (lf 135804250415303) (lf 135804250415303)) (node (lf 3227907) (lf 101164599672846) (lf 3227907) (lf 3227907))) (node (node (lf 119309428007061) (lf 92363808899088) (lf 119309428007061) (lf 119309428007061)) (node (lf 3825541145) (lf 783720898397323308) (lf 3825541145) (lf 3825541145)) (node (lf 6241820701) (lf 134150821412912) (lf 6241820701) (lf 6241820701)) (node (lf 3211569) (lf 1098959680723877908) (lf 3211569) (lf 3211569)))) (node (node (node (lf 13356032135) (lf 107213658325008) (lf 108863999754296) (lf 13356032135)) (node (lf 8486322024707295297670) (lf 810731500642664472) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 140750441922744) (lf 116560312827956) (lf 140750441922744) (lf 140750441922744)) (node (lf 7449927751) (lf 6789149491433807593480) (lf 7449927751) (lf 7449927751))) (node (node (lf 95667109314694) (lf 94568939323436) (lf 1153030367264423972) (lf 95667109314694)) (node (lf 1062944631225090188) (lf 7822284264148849655836) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 53331750363153) (lf 972862740790706184) (lf 53331750363153) (lf 53331750363153)) (node (lf 16309182643) (lf 17181016076) (lf 16309182643) (lf 16309182643))) (node (node (lf 47832447049751) (lf 963886874261880899) (lf 1044953873959944280) (lf 47832447049751)) (node (lf 31339772698647) (lf 1008893184392675358) (lf 31339772698647) (lf 31339772698647)) (node (lf 53332287348809) (lf 12348489755) (lf 53332287348809) (lf 53332287348809)) (node (lf 3244303) (lf 9002749776382260445198) (lf 3244303) (lf 3244303))) (node (node (lf 10478164980977407000588) (lf 819750793317302288) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 864792845495894168) (lf 100067101294636) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 15101321375) (lf 134153573195892) (lf 15101321375) (lf 15101321375)) (node (lf 3440961) (lf 114359276273686) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1204363) (lf 3457359) (lf 1107993270539960342) (lf 1204363)) (node (lf 8191210140077751713934) (lf 105558351282192) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1400987) (lf 116559775957036) (lf 1400987) (lf 1400987)) (node (lf 1153045214564942032) (lf 1108013062084804712) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 92369178402950) (lf 954870333587488792) (lf 129755660517446) (lf 92369178402950)) (node (lf 57727649128457) (lf 10201186328) (lf 57727649128457) (lf 57727649128457)) (node (lf 117661100425350) (lf 105558351380544) (lf 117661100425350) (lf 117661100425350)) (node (lf 7449976939) (lf 1044942874817134600) (lf 7449976939) (lf 7449976939))) (node (node (lf 10134659219) (lf 11678277678) (lf 1044936275599491120) (lf 10134659219)) (node (lf 26941189365777) (lf 123155772080156) (lf 26941189365777) (lf 26941189365777)) (node (lf 119311307530389) (lf 1062934733606715404) (lf 119311307530389) (lf 119311307530389)) (node (lf 135805122822326) (lf 972885281047511052) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 7895918115861830975622) (lf 10200743952) (lf 9076843028238220197958) (lf 7895918115861830975622)) (node (lf 105015642742935) (lf 7084360464600666636328) (lf 105015642742935) (lf 105015642742935)) (node (lf 123159866687700) (lf 90170355744804) (lf 123159866687700) (lf 123159866687700)) (node (lf 3440925) (lf 140750642855950) (lf 3440925) (lf 3440925)))) (node (node (node (lf 13221568645) (lf 3318163) (lf 108862657576996) (lf 13221568645)) (node (lf 125905692598437) (lf 702645109585575960) (lf 125905692598437) (lf 125905692598437)) (node (lf 1548461) (lf 95662746697774) (lf 1548461) (lf 1548461)) (node (lf 1892515) (lf 6789041405042750504968) (lf 1892515) (lf 1892515))) (node (node (lf 24740957888517) (lf 1008895937198424092) (lf 135254426697816) (lf 24740957888517)) (node (lf 8560118005452542083208) (lf 6715371533333206204444) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1663051) (lf 639048) (lf 1663051) (lf 1663051)) (node (lf 15906676909) (lf 1153049057083326472) (lf 15906676909) (lf 15906676909))) (node (node (lf 83418980840614172431630340) (lf 12214362166) (lf 1108004263508508720) (lf 83418980840614172431630340)) (node (lf 16308953267) (lf 94568603549726) (lf 16308953267) (lf 16308953267)) (node (lf 48934106488855) (lf 1044920335231418382) (lf 48934106488855) (lf 48934106488855)) (node (lf 140753864851676) (lf 81373390077966) (lf 140753864851676) (lf 140753864851676))) (node (node (lf 10330428896601853558792) (lf 810734797835190288) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 31339772715033) (lf 954855485617045544) (lf 31339772715033) (lf 31339772715033)) (node (lf 1827027) (lf 1044926383417786406) (lf 1827027) (lf 1827027)) (node (lf 3227943) (lf 101165002326036) (lf 3227943) (lf 3227943)))) (node (node (node (lf 2617434119) (lf 3482023) (lf 12348489776) (lf 2617434119)) (node (lf 88859811120685952352403462) (lf 8264898033328603856920) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1581121) (lf 8265006135112823734324) (lf 1581121) (lf 1581121)) (node (lf 15638241445) (lf 118756383326216) (lf 15638241445) (lf 15638241445))) (node (node (lf 43433863553039) (lf 878296496611885096) (lf 828752495148138532) (lf 43433863553039)) (node (lf 59926672416805) (lf 95667980976156) (lf 59926672416805) (lf 59926672416805)) (node (lf 100949364644900102929465358) (lf 123159530176596) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 17248886993) (lf 882787999732121612) (lf 17248886993) (lf 17248886993))) (node (node (lf 7822230220957885309074) (lf 116553870311491) (lf 1153055657374416952) (lf 7822230220957885309074)) (node (lf 103916265447589) (lf 864777995108745246) (lf 103916265447589) (lf 103916265447589)) (node (lf 135804116066455) (lf 85222217875478) (lf 135804116066455) (lf 135804116066455)) (node (lf 3514795) (lf 118756785979406) (lf 3514795) (lf 3514795))) (node (node (lf 972878684850667668) (lf 11274616848) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 101717107974297) (lf 95669054717996) (lf 101717107974297) (lf 101717107974297)) (node (lf 15101304989) (lf 891813891691561016) (lf 15101304989) (lf 15101304989)) (node (lf 3424565) (lf 140750642905108) (lf 3424565) (lf 3424565)))) (node (node (node (lf 22541666230281) (lf 95668450738192) (lf 129754720993336) (lf 22541666230281)) (node (lf 22542605918217) (lf 7084369463003828371480) (lf 22542605918217) (lf 22542605918217)) (node (lf 680003) (lf 8265006136212335362102) (lf 680003) (lf 680003)) (node (lf 16040927463) (lf 1153012773199069192) (lf 16040927463) (lf 16040927463))) (node (node (lf 9346855575561) (lf 94568939372588) (lf 828753594659766310) (lf 9346855575561)) (node (lf 1433647) (lf 85767007830044) (lf 1433647) (lf 1433647)) (node (lf 1728595) (lf 140747891343368) (lf 1728595) (lf 1728595)) (node (lf 16443662549) (lf 7674584201973245181964) (lf 16443662549) (lf 16443662549))) (node (node (lf 100615582834835) (lf 14228676692) (lf 1062977068562481256) (lf 100615582834835)) (node (lf 65424633258007) (lf 117658348077086) (lf 65424633258007) (lf 65424633258007)) (node (lf 48934106505241) (lf 1605755) (lf 48934106505241) (lf 48934106505241)) (node (lf 3490065) (lf 8560036925811680657422) (lf 3490065) (lf 3490065))) (node (node (lf 103914386137229) (lf 95662746484752) (lf 103914386137229) (lf 103914386137229)) (node (lf 499739) (lf 7896071249239915102252) (lf 499739) (lf 499739)) (node (lf 12986944728738600517712) (lf 972886381565771846) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3547567) (lf 17181098006) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 548883) (lf 3342663) (lf 7305649325995941199894) (lf 548883)) (node (lf 8117414155484147122316) (lf 864790088797028368) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1007679) (lf 11543314476) (lf 1007679) (lf 1007679)) (node (lf 1585320401323098192) (lf 140750777180230) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 79791760533807327459983364) (lf 1335312) (lf 13289160774) (lf 79791760533807327459983364)) (node (lf 31338833174537) (lf 105563317338136) (lf 31338833174537) (lf 31338833174537)) (node (lf 125358554259650) (lf 1008906378532192310) (lf 125358554259650) (lf 125358554259650)) (node (lf 16040911047) (lf 140746615554056) (lf 16040911047) (lf 16040911047))) (node (node (lf 44533509398543) (lf 11543273516) (lf 1153022670817132582) (lf 44533509398543)) (node (lf 91276186993368266130636814) (lf 954848888547278876) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 14295916691) (lf 10403020812) (lf 14295916691) (lf 14295916691)) (node (lf 1103514964915290292) (lf 7305658327697637818380) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 100615582834823) (lf 702645106632753168) (lf 7969930297422576746566) (lf 100615582834823)) (node (lf 93696104730989123407757334) (lf 7084324435803647606824) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 5973385289) (lf 14496784472) (lf 5973385289) (lf 5973385289)) (node (lf 3162391) (lf 936826793187737614) (lf 3162391) (lf 3162391)))) (node (node (node (lf 7158066364012550996100) (lf 3424597) (lf 1153035863883120662) (lf 7158066364012550996100)) (node (lf 1400995) (lf 5235081232) (lf 1400995) (lf 1400995)) (node (lf 4094074925) (lf 98967723868206) (lf 4094074925) (lf 4094074925)) (node (lf 843843) (lf 76974940848136) (lf 843843) (lf 843843))) (node (node (lf 11476770955) (lf 13087473688) (lf 118761215164496) (lf 11476770955)) (node (lf 128104447402149) (lf 123155503644696) (lf 128104447402149) (lf 128104447402149)) (node (lf 57729796874311) (lf 1008911876090347584) (lf 57729796874311) (lf 57729796874311)) (node (lf 15772246187) (lf 9076689871766028861448) (lf 15772246187) (lf 15772246187))) (node (node (lf 7748434236364146507923) (lf 963869282075697204) (lf 127556503011376) (lf 7748434236364146507923)) (node (lf 26941055115281) (lf 756691603649003550) (lf 26941055115281) (lf 26941055115281)) (node (lf 134704738771093) (lf 698139315632504846) (lf 134704738771093) (lf 134704738771093)) (node (lf 7986815033) (lf 7969885229540465754124) (lf 7986815033) (lf 7986815033))) (node (node (lf 1253401) (lf 810733698323546128) (lf 8560262142076933308496) (lf 1253401)) (node (lf 9076626847213796245654) (lf 8264961092519480180776) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 778333) (lf 1044925283906158628) (lf 778333) (lf 778333)) (node (lf 3408159) (lf 7969930266636251168782) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13221666949) (lf 3490145) (lf 134151425392676) (lf 13221666949)) (node (lf 125906229502117) (lf 8264843990133075312664) (lf 125906229502117) (lf 125906229502117)) (node (lf 4362592287) (lf 963865983540903982) (lf 4362592287) (lf 4362592287)) (node (lf 1990819) (lf 82472499068936) (lf 1990819) (lf 1990819))) (node (node (lf 95118293049483) (lf 878296495940796446) (lf 135255768875116) (lf 95118293049483)) (node (lf 11745468587) (lf 92369446043676) (lf 11745468587) (lf 11745468587)) (node (lf 59928820162573) (lf 639052) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040911023) (lf 882783601685544972) (lf 16040911023) (lf 16040911023))) (node (node (lf 117108525670547) (lf 1008911880586788928) (lf 972885284000301112) (lf 117108525670547)) (node (lf 64325255864341) (lf 8264925058224903012382) (lf 64325255864341) (lf 64325255864341)) (node (lf 103367511432038939215151174) (lf 140747018821646) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2105569) (lf 7305586271203111387150) (lf 2105569) (lf 2105569))) (node (node (lf 101715094462613) (lf 954849988058529808) (lf 101715094462613) (lf 101715094462613)) (node (lf 4362543157) (lf 8265096200508301541416) (lf 4362543157) (lf 4362543157)) (node (lf 1663131) (lf 101165472088112) (lf 1663131) (lf 1663131)) (node (lf 3457321) (lf 17181081620) (lf 3457321) (lf 3457321)))) (node (node (node (lf 11208302727) (lf 3424633) (lf 15570108464) (lf 11208302727)) (node (lf 127004935774343) (lf 7895981166252251250712) (lf 127004935774343) (lf 127004935774343)) (node (lf 1441187619047669808) (lf 98961281613876) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 16443547813) (lf 17180983304) (lf 16443547813) (lf 16443547813))) (node (node (lf 81604190059559036492267526) (lf 13087604776) (lf 8560118002699601379364) (lf 81604190059559036492267526)) (node (lf 90673421238059478307651596) (lf 7084369465202851627036) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 44535523155985) (lf 9127813128) (lf 44535523155985) (lf 44535523155985)) (node (lf 140753327947984) (lf 13154484236) (lf 140753327947984) (lf 140753327947984))) (node (node (lf 17044108140563) (lf 116561319460942) (lf 1098987173883838534) (lf 17044108140563)) (node (lf 6936804533563976614036) (lf 86866653675550) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9076798002144061472918) (lf 1044920335768289302) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3260681) (lf 17181032462) (lf 3260681) (lf 3260681))) (node (node (lf 253979) (lf 94562832187408) (lf 253979) (lf 253979)) (node (lf 106115288703129) (lf 7822230229749414133804) (lf 106115288703129) (lf 106115288703129)) (node (lf 6510338135) (lf 140749837656120) (lf 6510338135) (lf 6510338135)) (node (lf 3359035) (lf 1153049057888632852) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1204357) (lf 3539273) (lf 828744798566744086) (lf 1204357)) (node (lf 10551960982613777399830) (lf 12080021520) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1548459) (lf 1008900880974053420) (lf 1548459) (lf 1548459)) (node (lf 123709890961617) (lf 1098992668690514000) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 79791760605869320014209028) (lf 774708756306296856) (lf 15839297644) (lf 79791760605869320014209028)) (node (lf 26940786647049) (lf 10201137176) (lf 26940786647049) (lf 26940786647049)) (node (lf 1026937276495052932) (lf 116560447045686) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15503777959) (lf 7969822176946659196936) (lf 15503777959) (lf 15503777959))) (node (node (lf 44533509398537) (lf 864786796906020910) (lf 1153035864956862502) (lf 44533509398537)) (node (lf 1071961176664260774) (lf 954848888547295260) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1744981) (lf 85221546786828) (lf 1744981) (lf 1744981)) (node (lf 7986667575) (lf 891789696731316236) (lf 7986667575) (lf 7986667575))) (node (node (lf 118208171532435) (lf 810731499300257808) (lf 1153035867104346182) (lf 118208171532435)) (node (lf 105015777091751) (lf 7895981175048344272936) (lf 105015777091751) (lf 105015777091751)) (node (lf 53332287234073) (lf 15973179502) (lf 53332287234073) (lf 53332287234073)) (node (lf 3326231) (lf 7674674275065304383502) (lf 3326231) (lf 3326231)))) (node (node (node (lf 2483101701) (lf 3408215) (lf 9076843001849941131286) (lf 2483101701)) (node (lf 88253503491431971867082756) (lf 622608) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12953559213) (lf 100067235512366) (lf 12953559213) (lf 12953559213)) (node (lf 1925349) (lf 7969624018563054534664) (lf 1925349) (lf 1925349))) (node (node (lf 13624500363) (lf 783715955829489692) (lf 134154378182736) (lf 13624500363)) (node (lf 101716168319113) (lf 711654508132024348) (lf 101716168319113) (lf 101716168319113)) (node (lf 57729259986953) (lf 8265105220901695832128) (lf 57729259986953) (lf 57729259986953)) (node (lf 59930162339885) (lf 9076734907762302648328) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 29139004465171) (lf 864791188308672547) (lf 1062958370958917680) (lf 29139004465171)) (node (lf 11215841098488869093392) (lf 92369580261406) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 8117540287063797563540) (lf 747682759824424974) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 7047159865) (lf 8707800028486463782924) (lf 7047159865) (lf 7047159865))) (node (node (lf 31337759301641) (lf 85767141687312) (lf 1153055658985029712) (lf 31337759301641)) (node (lf 35737953558581) (lf 7822284270745919422504) (lf 35737953558581) (lf 35737953558581)) (node (lf 778315) (lf 1107975678689460260) (lf 778315) (lf 778315)) (node (lf 3178789) (lf 9076770939857856561166) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1006706695) (lf 3178857) (lf 101166210285606) (lf 1006706695)) (node (lf 8412526037914533249156) (lf 711652309242986520) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12953575607) (lf 116559910174766) (lf 12953575607) (lf 12953575607)) (node (lf 7852597349) (lf 90169080578056) (lf 7852597349) (lf 7852597349))) (node (node (lf 94567463469188) (lf 107212987498526) (lf 135256305746036) (lf 94567463469188)) (node (lf 15772016811) (lf 7822194192156302082076) (lf 15772016811) (lf 15772016811)) (node (lf 12249124504285601153036) (lf 14362001484) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16040960209) (lf 1152999579327774732) (lf 16040960209) (lf 16040960209))) (node (node (lf 99516071190661) (lf 13087801408) (lf 7969885253729721565240) (lf 99516071190661)) (node (lf 93091568025198314593337364) (lf 810734799580200990) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 119311441748119) (lf 891797948303196180) (lf 119311441748119) (lf 119311441748119)) (node (lf 3162371) (lf 90169483231246) (lf 3162371) (lf 3162371))) (node (node (lf 119309428007063) (lf 810740295393411088) (lf 119309428007063) (lf 119309428007063)) (node (lf 35737953443865) (lf 6641611587432091074604) (lf 35737953443865) (lf 35737953443865)) (node (lf 6510321741) (lf 118757658394672) (lf 6510321741) (lf 6510321741)) (node (lf 3457325) (lf 936830091722620948) (lf 3457325) (lf 3457325)))) (node (node (node (lf 13355835527) (lf 3219847) (lf 16509747248) (lf 13355835527)) (node (lf 8486322024707362447522) (lf 95667712540696) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1153027620231151800) (lf 1008905279020580916) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7986815079) (lf 7969732104954111623176) (lf 7986815079) (lf 7986815079))) (node (node (lf 96217938911367) (lf 878297596391964716) (lf 140750643036196) (lf 96217938911367)) (node (lf 130303739076749) (lf 8264961085922410414108) (lf 130303739076749) (lf 130303739076749)) (node (lf 53331750395977) (lf 107762542510088) (lf 53331750395977) (lf 53331750395977)) (node (lf 16443662515) (lf 129751768203276) (lf 16443662515) (lf 16443662515))) (node (node (lf 30238650327059) (lf 1335374) (lf 1044949475913433168) (lf 30238650327059)) (node (lf 9002857884217955877012) (lf 963857187447865374) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 48934106603593) (lf 11141341222) (lf 48934106603593) (lf 48934106603593)) (node (lf 3195149) (lf 7305649321597894688782) (lf 3195149) (lf 3195149))) (node (node (lf 1269899) (lf 1008900880973791248) (lf 1269899) (lf 1269899)) (node (lf 864792845495992488) (lf 819749695282135084) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 6376054815) (lf 127556503429224) (lf 6376054815) (lf 6376054815)) (node (lf 3350935) (lf 101165136543766) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1204359) (lf 3539277) (lf 9076626829067826954262) (lf 1204359)) (node (lf 999886538786652302) (lf 1008906378532012048) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1564827) (lf 11543363628) (lf 1564827) (lf 1564827)) (node (lf 9445746397716005191888) (lf 1071975468972752984) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 83572078723204) (lf 83567716098072) (lf 114362497499206) (lf 83572078723204)) (node (lf 57727112224777) (lf 1008889885857775640) (lf 57727112224777) (lf 57727112224777)) (node (lf 98531217785703672605851654) (lf 954868679756546112) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15638257833) (lf 891820487486259208) (lf 15638257833) (lf 15638257833))) (node (node (lf 10035389090457605750792) (lf 95668451000366) (lf 1153052357631524902) (lf 10035389090457605750792)) (node (lf 8781505959233624260750) (lf 8265096193911231774748) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12544308438262711230484) (lf 936833944040112140) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 135805928259798) (lf 1071933684510490636) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 118209782210711) (lf 83567984181264) (lf 9076770970644182138950) (lf 118209782210711)) (node (lf 135802102669479) (lf 783718699374067752) (lf 135802102669479) (lf 135802102669479)) (node (lf 119311441764505) (lf 16509788278) (lf 119311441764505) (lf 119311441764505)) (node (lf 3522841) (lf 891820487888912398) (lf 3522841) (lf 3522841)))) (node (node (node (lf 9463472261) (lf 3359067) (lf 11006246948) (lf 9463472261)) (node (lf 88255274414894044026257412) (lf 15033171984) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12685058205) (lf 7896071250339426730030) (lf 12685058205) (lf 12685058205)) (node (lf 1925351) (lf 6051171642093026263048) (lf 1925351) (lf 1925351))) (node (node (lf 24740957921293) (lf 107212853313564) (lf 129756868477016) (lf 24740957921293)) (node (lf 828755251310133384) (lf 86871887822876) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 57730333745161) (lf 116553870311496) (lf 57730333745161) (lf 57730333745161)) (node (lf 15906726061) (lf 1153040260990173192) (lf 15906726061) (lf 15906726061))) (node (node (lf 46732801155093) (lf 963870381587324982) (lf 140751447654448) (lf 46732801155093)) (node (lf 12148170899) (lf 7822194193255813709854) (lf 12148170899) (lf 12148170899)) (node (lf 9003002018649834291348) (lf 891797947900542990) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1007731) (lf 1153049057351761932) (lf 1007731) (lf 1007731))) (node (node (lf 48929945329673) (lf 756691601501437968) (lf 9076897081329353392216) (lf 48929945329673)) (node (lf 35737953558569) (lf 963862685005971496) (lf 35737953558569) (lf 35737953558569)) (node (lf 1827037) (lf 891803996086911014) (lf 1827037) (lf 1827037)) (node (lf 3309861) (lf 82473304375316) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1543626759) (lf 3195245) (lf 134151559610406) (lf 1543626759)) (node (lf 88858040197222780681601030) (lf 6715371531134182948888) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12819292319) (lf 8264961099116549947444) (lf 12819292319) (lf 12819292319)) (node (lf 15906709733) (lf 13154451464) (lf 15906709733) (lf 15906709733))) (node (node (lf 1171471) (lf 10603749406) (lf 7305658340891777351716) (lf 1171471)) (node (lf 26941055131685) (lf 783712102170083356) (lf 26941055131685) (lf 26941055131685)) (node (lf 61028197556295) (lf 14362001486) (lf 61028197556295) (lf 61028197556295)) (node (lf 17248919785) (lf 7305577262904345001996) (lf 17248919785) (lf 17248919785))) (node (node (lf 117110136348821) (lf 117660831105096) (lf 1153035866164822072) (lf 117110136348821)) (node (lf 99517816152213) (lf 819741998700740638) (lf 99517816152213) (lf 99517816152213)) (node (lf 119311441649815) (lf 10067337238) (lf 119311441649815) (lf 119311441649815)) (node (lf 3260675) (lf 13154500622) (lf 3260675) (lf 3260675))) (node (node (lf 119309428007049) (lf 92364077334544) (lf 119309428007049) (lf 119309428007049)) (node (lf 94298575369917379513745432) (lf 7822203208151649861676) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 6241755165) (lf 135250333057072) (lf 6241755165) (lf 6241755165)) (node (lf 3244337) (lf 140747420860436) (lf 3244337) (lf 3244337)))) (node (node (node (lf 7305658333200028598407) (lf 94568939094032) (lf 114361557975096) (lf 7305658333200028598407)) (node (lf 1384489) (lf 810731501045317656) (lf 1384489) (lf 1384489)) (node (lf 140750441906360) (lf 117659824472116) (lf 140750441906360) (lf 140750441906360)) (node (lf 7449927719) (lf 7305658325498614562824) (lf 7449927719) (lf 7449927719))) (node (node (lf 95668115988618) (lf 107213927022636) (lf 8560262117887677497380) (lf 95668115988618)) (node (lf 1062952877763674252) (lf 7896071240443822080028) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 12396576851988690042896) (lf 1044920334828765192) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1108019665060905138) (lf 738667307924226060) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 84022336846697872777953286) (lf 963886881576763476) (lf 1062968272469459032) (lf 84022336846697872777953286)) (node (lf 65424767508519) (lf 10603839518) (lf 65424767508519) (lf 65424767508519)) (node (lf 6510288983) (lf 12349300792) (lf 6510288983) (lf 6510288983)) (node (lf 3375377) (lf 9076536752677232869390) (lf 3375377) (lf 3375377))) (node (node (lf 10478164998020038606868) (lf 864786790262095888) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 864792845361676440) (lf 864785691555921964) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 14967038111) (lf 135253084823670) (lf 14967038111) (lf 14967038111)) (node (lf 3473729) (lf 118757322850326) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1335435) (lf 3178833) (lf 8560181045397803286550) (lf 1335435)) (node (lf 303139) (lf 954868679756480528) (lf 303139) (lf 303139)) (node (lf 855787295240175770) (lf 117659287601196) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1153045214564909264) (lf 140753058881640) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 92369178402948) (lf 963853888912908312) (lf 130855172161606) (lf 92369178402948)) (node (lf 57728185999369) (lf 7896161310237346398232) (lf 57728185999369) (lf 57728185999369)) (node (lf 126457193447558) (lf 954868679756578880) (lf 126457193447558) (lf 126457193447558)) (node (lf 16040960235) (lf 140750642806792) (lf 16040960235) (lf 16040960235))) (node (node (lf 12013707411) (lf 11677491246) (lf 1107986671322202160) (lf 12013707411)) (node (lf 35737416622121) (lf 6346436652957855711262) (lf 35737416622121) (lf 35737416622121)) (node (lf 117112149942421) (lf 1071941932861472780) (lf 117112149942421) (lf 117112149942421)) (node (lf 7986913385) (lf 1044942875085570060) (lf 7986913385) (lf 7986913385))) (node (node (lf 7896026205551489900690) (lf 711654505045000208) (lf 1153049061244076102) (lf 7896026205551489900690)) (node (lf 135801968320663) (lf 8264952085320225423400) (lf 135801968320663) (lf 135801968320663)) (node (lf 1008925627905638552) (lf 828752501791981604) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3473693) (lf 7969885230639977381902) (lf 3473693) (lf 3473693)))) (node (node (node (lf 10000375941) (lf 3375457) (lf 114360215797796) (lf 10000375941)) (node (lf 99517145063557) (lf 702645109854011416) (lf 99517145063557) (lf 99517145063557)) (node (lf 1548445) (lf 963865983540854830) (lf 1548445) (lf 1548445)) (node (lf 1990891) (lf 7969633025762309292040) (lf 1990891) (lf 1990891))) (node (node (lf 42334217805837) (lf 10940022812) (lf 17181638744) (lf 42334217805837)) (node (lf 1044936279962468488) (lf 7084306414808068325404) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 5302231115) (lf 14227767368) (lf 5302231115) (lf 5302231115)) (node (lf 1941677) (lf 1153055654153191432) (lf 1941677) (lf 1941677))) (node (node (lf 86321931657363) (lf 13087719478) (lf 140753058463792) (lf 86321931657363)) (node (lf 8929043885775664726162) (lf 7084333437505344225310) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 65426915254295) (lf 1071941932995690510) (lf 65426915254295) (lf 65426915254295)) (node (lf 140753864851644) (lf 666610813397794830) (lf 140753864851644) (lf 140753864851644))) (node (node (lf 10330573028832560988180) (lf 819741997224149008) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 3825655849) (lf 1008898681950797864) (lf 3825655849) (lf 3825655849)) (node (lf 1827019) (lf 1071947981182058534) (lf 1827019) (lf 1827019)) (node (lf 3260711) (lf 13154549780) (lf 3260711) (lf 3260711)))) (node (node (node (lf 4764917767) (lf 3211639) (lf 1605680) (lf 4764917767)) (node (lf 100617059377319) (lf 92369177608216) (lf 100617059377319) (lf 100617059377319)) (node (lf 11806208975238779568176) (lf 105565196386356) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 16443613413) (lf 127552476479496) (lf 16443613413) (lf 16443613413))) (node (node (lf 25840603750411) (lf 819747494782369827) (lf 891802890870849572) (lf 25840603750411)) (node (lf 59926672416781) (lf 810733699665920028) (lf 59926672416781) (lf 59926672416781)) (node (lf 100949364644900102929432590) (lf 123159664394326) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 140753462198504) (lf 90169349013516) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 7822230218758660702340) (lf 116561319460940) (lf 936857587298205766) (lf 7822230218758660702340)) (node (lf 101716973625493) (lf 7822284265248361283614) (lf 101716973625493) (lf 101716973625493)) (node (lf 9076798002144061571270) (lf 107762542624790) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3547567) (lf 127552879132686) (lf 3547567) (lf 3547567))) (node (node (lf 7969822186296669536392) (lf 783720896249823248) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 106115288719529) (lf 7084360466799689891884) (lf 106115288719529) (lf 106115288719529)) (node (lf 1810645) (lf 936849887965347896) (lf 1810645) (lf 1810645)) (node (lf 3359031) (lf 8560181044298291658772) (lf 3359031) (lf 3359031)))) (node (node (node (lf 40133852274697) (lf 107214061027344) (lf 130854232637496) (lf 40133852274697)) (node (lf 57727112241189) (lf 8264961083723387158552) (lf 57727112241189) (lf 57727112241189)) (node (lf 1614019) (lf 105565330604086) (lf 1614019) (lf 1614019)) (node (lf 16577798375) (lf 828737101985349640) (lf 16577798375) (lf 16577798375))) (node (node (lf 26939175854093) (lf 107213927071788) (lf 1044926379994775590) (lf 26939175854093)) (node (lf 26941189316623) (lf 85767142047772) (lf 26941189316623) (lf 26941189316623)) (node (lf 5839167571) (lf 698136016963354636) (lf 5839167571) (lf 5839167571)) (node (lf 16443662517) (lf 7969732107153134878732) (lf 16443662517) (lf 16443662517))) (node (node (lf 118207768879251) (lf 14362001475) (lf 1099005865581510760) (lf 118207768879251)) (node (lf 34638307581975) (lf 123155906297886) (lf 34638307581975) (lf 34638307581975)) (node (lf 5973401625) (lf 13288824902) (lf 5973401625) (lf 5973401625)) (node (lf 3522833) (lf 1153012773601722382) (lf 3522833) (lf 3522833))) (node (node (lf 846763051944411276) (lf 954858784151683088) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1007677) (lf 8265006130714777223212) (lf 1007677) (lf 1007677)) (node (lf 12986944728738600517712) (lf 1044943975603830854) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3162439) (lf 6125057705276382412822) (lf 3162439) (lf 3162439)))))))
set_option maxRecDepth 524288 in
private def p31896 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xbf407d53098016006c332852309194c1e293836302bd4c1641e87c0a60718fc36445538aa6153c2e44567860209622b2c5650b7a159a980c07524894bfe2818562a5fb1bac3328648a5f719942919296a3b711fc8ed405d8702017277ec02f00563bf297cc6790a8a126297bc83d0ed112860e6806501350ea6345806909410e9e1d3841307514bd601b871ca5e7196434d5287843e4a1a02ec22100b91ef63de877590c21dd2978c00f0016066a977c00b03390176339805d04b5126e240849aa5db05e43df92eb90b61e2a974c2b501390dc6037849e86db0dc4206836ca5cf17642f98618a44b01d491252e5830a17dc2b152e38aaa126a0d1c1a31f7a06dc83c41a3836a06ec7e0419f8346005c0cf52e1a5c24b8c821829320f54b8e14b829f20714b8672f8e55052a393a96fc2230082092296ec4470bd649ca96dc3c907620f0c53e52d987aa0f4453947cf90ba1f3a96bc201023a478a96ac66904a14b4e28f85c887270294065421b8822102c2fa821a871b0e4c1c6841ea5a311541d052cf823a067242ac7ef10a908ce10f803305c208ca966c11d02bd4b2e0ab836aa593029407a52c5814a03c238ec0a5019d1c6e38d86390e39051e0a392c484eb1a3413a523588a248d2310c0f50592029417c461f8c4216dc30f47e190d21f82963c70f1501123e23f8665091e17842958468a58b178423452c385e60bec16480cca5830e642b0420583d2081295fc0a501994af60f781e901994aee05280f2a573089c1648026a53f015494f52b788a211b295ac67b092f11e424b52b388f2018424c52b1866a107a957c411083a0bc2956c2250d121922955c0f90ec14aa6092854f0a194a9e154868900ce09c2952c0890f631ec443787628faf21843eb52a381f2213a950c86d0fa54a7e23c849701121ffe3ff886d0ec14a7600b801d01e54a6e163830ca533134c513482790d2209a94bc47f007a1232857c71f215d4a562228460a52721043004867884a118a3acc75910cd4a4643687fea51f4a3c948905304f2410a948c291050a40d2947d03720ce09fc826528d843e08ca945c065012d36566ca8d870e4a362a944c6ed0b914a1e1a18651006a08d2942c2c7015603c2941d283021a03fc7ad52839d86041c77552818e0a1d0293fc11d02b549f625f85cf099503560c285f704390346068800d01a9477622b91dca4e749cc300527b83ce112c0b4820ea4f3079c22680e5042149de38086fd0c9149d6301927388ca49c642388490ff108660f5821888ef152c23ac8310f51058e3a087430dd6197c324415d82ba003c0b1409f88ee102c23a409d813e002c04e4753808e12223a8c0090ea61d42937c6a509891e5605480ce894701cc251455d90d21e52251c4810aba1a2c251526d8cb6121a933c225072a0aac139506180aa04249339060a4d7194411952678212014c0269266a4d312049285267a48a4132932c5270b3d498e19e841e9f63120434084a09f2b0cd41d14f93808e057a7c8c11d03411ca63948fb11f5e1cbc7ca47298e523eac3938f908e531ca43928f928fcb216c3f2449d89021272930c47f04460124013525f8cc2121a92ec2c705e11e0e4378782a4b734fc2e452598cd20124245525790de1ec292ac3af14a912762ab849ca4a71a0492552518aae1282927c04506ca057a058c1ef01614936240849ca497120424f52498d1e0c3a922c481248948e690d8d308f5b08ec013475f8f5a180c3af884a8f4b48e43d2524789b61d6c3d552458d1e127a921c68d04e549061128274a47f048c0cd523d823a066a8e3c5dd238d48ee21d8202a47321cc41f523782aa051c0135235858e0c4a101c5e1040548ce24084a2a463120434784a2a45f08943478274a45b10c4239477190c21dc2915c43308e5488e0f49222903321cc40c478590b61e1242cc86110b148a62ed922788721d0a912c68f04e520d641f882d90e620b240ec79b10811d6e3ad881c8f9721c43e548318eb220c23f1c83510921f8a90cc1e92431488e2188204a44310bc903521f8fba21a43ce521d830a078290cc5e32431486e0f581ef01e5486621f8204a42f0b1c187434d86620d3290ac6850e31484e217846ca4230fac236520f87ce4722906c3ab2417106418b5209844e08a420f5207858e0bda902c7210e3e42d2901c06301320034079520180d603ca8ffc75b0ef604528fec7f30f3721c43cd477d8ff204543aec75d0ef947ee1f8905ca3f308e421a82f0a3ef03bc10d51f58fe61f6e43887daa3e7120c24285c8a3e30ccc1a751ef8ae213fc28a51ed8b1641e28f5c4ff0a9547a619a91e7858e10d420f51e5886e052c23451e3840a080421b815ea3c30f8c0f051df82a2078a8eec1eb030608628edc665091947663d780f990da1ee207bc0f7002a03e23fdc75f0ff5475e1f18091030e07823e8c8730fa1475608e8026a3a707ac10d51d18a0614c28e7c7f1239b21cc3d251cb87ca4726216846c909b10d4179462b8c56213c436884ca38f10ec10247a1888a10940f2831b08ca02dc3fc81f90eba1e828e2c1e5016e07e408a91c38f3621c43bc51c18bd2180a8dfc63f0c5e10fc2f1846904061d140a58706840707a40a6820288d307a4101446788d20fe423351bd83ca174421281f68c0f079c2f58447041d181630385a70c0946ee1dc844308cd) (ReplayFast.packedGroup 6 0x4a640eb92fb06da483432d848d0b3640f47dc9039208e134c1a38c6f09ea282a94cd38927090a6e14d90e721aa0a1486e4775a53240ea3aac7750ea941067f4903d2082134c29e8cbaa5333d3c9c49298a6db17d410b5299a07e4df49b692992079476e29591daa71301a4926538780d23ec29c2d26b207d4e0e4ec84e913b54db6906930d807a49f632d848aa41b40fc986806924f943b66d185c8a1d31154906486f88320eaa1cfc86f00ca43a47d8839f006e4e0c81f486f80ca43a47d8839f007a003c81f886f039a06740d0845726da474a874d0ed207e0e7c01e803721d24e0e9be8a271e9e4e06269903ca6fb4df47a750e980ca43a29bec10702023bda876c065249943a692690ed21d10e7e032839f26fa025a9bfc0a924dd4df60e59038a61b4c3481f4a8d8aee1644546535d8ce2125a9aac05905fe19cc12c4f6f8d0e48ca3decf71094e3dba075c05905fe09643de80ea873f01949aa839ea60b4ad4982930ea5af1ee412b439fa07e4b5c032924d20823d3c935903d09a632ec29d904926ba2ed41cf903526d70a0481b535d84ee0ab498352d780ca4b5c9aac1cd012d4c36926927ca1db129c87653079e9e40f481a903700b64bf633d82ff10e721cc95a52f98cc2122a96bd0410e5e410a93ed043094e40f2935d041094a40f28fbd37b0cf60bfc43951e38e9a027a8e2c45721d717d48e950e38bba08027b9c4d309a23dca439c8070f86096214dc29b21c60a0486d429b85120a6c86948718d1209c2437d0eb094a43a227cc4f90bf2168a436d1f326b921a60f492d690c307a48f1485d88564712424c64d26d519e602f8678908f0754983483d809e4d5241dc053261920e623f92fc906f11e497c4823843e49aa410c4e524f907de0f281f68417079c105421183ce0842118c21f046108de10f8236845f087c1174235843e08d20fcc1e503f107ee0f281fa83e707940f941f583ca07d2109c1e70425083e0f3820e841b079c106425d8442097212bc22104ad126623c849884b3088412c47fd88b247da3d1c7fd0f451e5e3fe87968eff1ff43bf47ef9092211a3b5c7ef0ed5201641e88048f1b20f43c640a390ba028a40ac85d1029203642e880c8f8f21743e3477b90ba1dea3eec8690fb91f1643487c48fd321c43f4475790e21d5a408c87110211fae43987ea8fbf21cc3ef47ed90c22082280c86f0a011dbe437876e8e9f21b43a745b5907616d23f5c8370b691fa641c85b48a03208c28044098fd610223b6c7ed08111d5e3f4840881471db405140098eae00223aac75500111d3e3a78008a6f719ec03084d3092d4cc60f49330a6f31a1c24d534180b64d02973c59525cd4c3e030930e875312041d4437189020dc296ac22325a94a9e11292a68467194c11952a9890a4aa295ac061256903560f580d4a4df120c93752798be249e2943c295250d1d4e23f8752a4271144909449d80e6127292fc47f24bd49b623f926ca4d301cc93451c783d2471a093c1ed024d0b4e11382d284e30894138426f844a09ba262c483098907fe0f481fe840307a4100420783d2081a128c22304a1093e111824e8497088c125424d84460932136c22504d9122623f8488867f08a419f450d890a1432124c2230491085e0f58216843b07ac10e421583d60852245c47f0915121e23f8486873f01c41cf526780e2499a917c075245d496623f9258a6ef009c31d827085f705ec01342f585ea103c17d537582b20074065537380d24dc6343924aa6df198498f536d8bea168a8f4c45523d11f0e3f787c2a6d70a6c34a53038b72157a951c389083d485634293032429490e9518694894300f42504865815a03d23c7c8650f1d0e7e112839f24854da611283970d1a09ba98cc22526314b8e34592e2a6cf14449b2c841104b21c44125363868204f29b0d1fd08bd4d7e0399230a6bb4a242e481250a194b4e03a9230824304842e445298a524b4a12dc22104b54d6e21c841ea6b30e6438d535781fa022213ac071044a0e7c13a5225844a48922b3c2210acd48961ca9224a6ab19cc9865353815217229a8c06f24654c663469318a4a31204347925090ab1dac42a8694a69f21543b5455ba55602122acc55b0ab11da63b4832f107a1f6228ec51d0b914d36340849f890201a424f534b856e1a6a9a4c681090201d424f485790de215a3b9c86d0ee54bb602a81a902364bb29a3c7b9065d4d1607d82fd065d4bb61c0854525da4c3a988c65b10b7149498847e790e61f9c204478b8f16216c3b3530d84420a0c9865343872e1c6a9a0c67509b2125a99fc039012d4cf63758718a67708949125339838a026a29bc5270b4914ce29985b90a6d4cde1a3898e891b11fc2465335892e4cce074877510054cc62f08200a543106418647b9a5421ee2997c40f06194cb634d86310e2d4cae22783a1081a11b2994c683055a02323c3c86d0f0d4c7e23f931ea64f0d8c2938706a64b046c0bc53238c7618f4013532185fa03d2982d30510094c7e021848a8ab315642e4531d8d061a6a98dc6ef083d21963f788648cf319e423c92f90a8a2014388883d10c509ce1128272811f1a04046c65b0d3500060468001011d4c661cb82729f23071c7c8531188fe4c4298bc79b0f4d4c56167841ea6271bac38b5311808e1232987c2210cf6096a933c68324cd4c3617f8258a617)) (q (ReplayFast.packedGroup 6 0xc42a3ac265074d18ae31586948d431a842625473887e1d02a38c4ff0ae61452a22c5e3288951be3f98460a8c3178ca30546d82960db2a33c4230636519aa35c66704a151a62f191e4862b0f8c13282b686230c5420a8310a8cf0b14173546584be0e9aa05c3c72815518e2ee91e4a8c310fc234545f8be6166430c543d8bb650f2a2ec50b024d516e2289210a8b300e404c545788661d2c260545588661d0aa29c06d04d9514625192310745513e228920ea87b1d2c3a146f18de2143291ec39500e248f2174c42706660ec4116834b287a0ba2a26c66304954f7e2ec93dea897097c18754498e92027aa23c6670cc61d12a22c43f0e85510e35d879527ed510621f8202a87f0b9c1a7943d8fba1f32a1dc401069d50e60948512899b12fc26654378be61872a1ac5270b4150ce13492d0a8631af4a17c6b70c9132062278c80a85b0f7c2365403887a500aa15c23906cd50a619a836aa84f198424654258bb61d02a11c7e10f5150862cc861ea807176ca01541f8cca122aa0ec68904dd506e0368312a8330ceca0bc507024d20ae3d1882a90d71fec43554038e8e500aa0ac2f10cc6093aa09c23928221ce4179541184720da2a07c42f27dd50362818560a8171bec39854098be6166430d540782a20daaa02c06d004d500e35f8742a80317d48ee53ff88664fba9fec5770c094fee345849aa7f31d2c23953f7a5121c1a9fac13303ed4fce20c82f2a7e3055c23453ef88a211ca9f6c57b232d4fae2288312a7d3177497e53e782da0e0a9efc5f327bd4f769ee84caa7cb04ec0fd53e387d6027a9f0d3dd03f54f7e2ca861aa7bb20543cf53db8d16127a9ecc66704954f5e26285c8a7ab1e6c3c953cf8e964f3a9e9c5310a5a4f4602392f8a393113c1ec91c8a79f113c91553cd808a09229e5c1650e120e929e4c25f0619400632e824a931b177491149898bba08123b6c0732499130622783e108e10dfe3bd87aa85b326644c680e513110b5e0278103010905ce08e81c9007e4002051c21f08f21d8c3b0925701f24a44946930f092e126416c82d706fe0dec0b9876d0ea2130405151d580d647529adc707066a4d6a952d33302124a929e3c06d10e14f160178109254a4eba830c08b20c200029e1c6510d294f0603793708a4301b429053bf886211b29dec04104994eee1a1822ea7730a3c32a8349010a1ec411a539b808a4e6a9dbc5f723a54ed6005824e8ddf1bbc19f53b380e20e5413953b1808612229d7c65126654e9633493a4a75b19c4257802f275719449d153a98c7e18bc38353a78ca219b48209332a6af00ac0279356a74b012424653a390aa02229d0c5510a9a17223c2c78504694e7e2928752a73b196c98f51db808e476a2dac4cd102a16d22b3c6770acd4e6e158865d27330d7c12753978cee20ea9cac6750056042c268929ea7270cd41d253918d020dc23c2c78502794e3e33b8053020a0c1404492ab04b14e3632e869a8fff19d402a802b09a2042c3ff8496a703013c9a087ff8ffe021a9bec4a70d294dae0e6928aa66f01648ec87bc9f73018c0528fb8a66700cc16d928ca643199c1275307866a11541d253058b6e158a97ac62d24954a66316824ca41b05448e851f782fa4ae2821c65d0499410692b88510d2940f62de8618a07713944cc500b8cd2093a0b3c1670e9d401e20a82f6a00b19a412647b5807609223c2c7850f69400e01e8098a003149c0af4fff85aa4bd27f4c67305160962439c67b00c20c0426888729f7319ec03080f926420962438c30b0d124902290c30b10e11476290851c99030f8423646a38d4632027bbc44f08dd3dd630087e910813dc602d934106064cca7b6c33506cd32ee16786489903029c1694bb788a611ca544d1e907e9296e2ed873c900b1e6c8de4803871606823bac43b040d13e602c91f6873f1a7c41c43479e9e296c1a38805207e0e7c1a3877514b613e40339231151240f227cc06709f2026c01e900489f3402c0339231200e19c402d84d3092e200c3f682a92006400408384f894b73d3c52d8347073e1dd47f48a89a07e134c5db8a8894b7296c9c3903c976f32ec0b6816b19024e2c5b34a5b94b63d3a5d2c16d0931296e81f839f0eea4e245db83471eda4a3c5d2938b14b53db69c48775207e4e0413b9306976f401c2698ffe94b7296c5db816b164d2e9652d8bb702da2e923dec2ff04b11dd63ba9299207e1ef49868f6c8f7b1ef47b88f6d07524bec7bb871f1ee92016156809c8eab102c1d540e98eaa03a23bac347013a40fc1cf920d068e4a643ba8107206d1dd67f482b520764bec988836d20723ee482381ab266d03ae08380ea8c9719fc34d43479e9e41049c483470eea00dc1cf864b03ae40fc9be903d09a63fa481c903526d64c12325c037207a2014033805b207e134c04c8277208619c424b9291109e1a54325903a900b075c40252fd886211a2804c4530429192e325848aa0074024801872f201541067a79389068e0e7c8204fff9ffe0164803900b20020a1497e5041a08240fa402d03f1fd240e481a837510094e2e22b8214900b40e48219035051219cc02c825b0f8220149bd903ca60b0dd49825385866e049a1a3c34720754cb633f932c868f0d1c7a74c29988e05d4614537d855a019c04c526b8cfe4c4a1a3d03f27120d1c0e9926a868f4e243ba8037207e) (ReplayFast.packedGroup 6 0x370636d8cfc9b5b028407f84d91ee133ee14893ae8e5f04ac397872b19f51cbe6b9829d025607b40f7872f0e561c94a6f92611a4638946908de51b5a4f149d38053009e38846e08d41072e21c2691c29d1a4636bc9e293a700a6013c7118dc32996350a712c1ef03da498423f829d0e7234946d893c5274e014c71254e1800241840878d16a9bf37d439c8df899f733ec39c8cfca9bb537434486851b855376711868d1b7d536e02a84989c4b197c37587391c4a371434f92aca9ab09fc6ce54b183da07ac2ab819ca7470914178522580aa014c0288dcb1b6648946ae539984ee0a7c14b8dc727323672991c1ed03de4c8a9c6c3051b6532de2dd85c5196e31843828534a63b1b5c6ec49e98cb64c723d8c7b1010904ae6b9812b1b1923162aa923090ab01440d480848cfb028407f80c2825723140958ce5007a35ea33bc689296209c2095cd070cee231401481090cfa27a40958771243634f23b8c0550c9a0a742578671274504ae02a847902120b7c01480a110aa37bc02480471b4e354c10f828f04661ebc3d987b70e9e1dc497b80c10256021242ac64d053a12bc338885526ad27a6014937102120b7c6ff829d13d21d8c3dd87d5065e0bf46f480471a9e535c69b935505ae36dc0d481b50d1249046b083951bb927a62e381ed0b8216ec2e281ef24ae08cc87688ffa4c237a233ec67d0cee2314a6a88ff02120b7c208841d05ee27a26f3cde71bf612cc6fe4de7895212b470448ff805223fc02384c7051e194c99987b725ee49b429186d31aa238240db906105ae12b469c93c11bf519f633b82df118a104420e82f703da07bc33e938d24c208fc1588de711ff1b4c47f4de797c6104420b86d108de2fdc1e38de6a9ab10442dd8744a99707bc0f5830b01f54e3608482df271919f633b810905be19f49c6c6d30822107417b903f098e27a233ec67d2719530e2a28c0ca97b03cc189534fa4ae1f5233bc41d082e19dc992d21b06254bc61ca92f090931a3c1b846778cee21246b64d1d8bd651fa5c4cce904ee534414e82710d06369a424c8490cee2e2413b94d1051e0a44138868319ed2e265c486771b1e347411987b30fae37c40f781eb01f634aa5c4c8490822107417b88c50cee363c68e80291a163384329828f251a1ebc07c8b89264a34340298566a64b342c3298029051e4a3492b88510f5e1e1c9928d1b0556344c6888d0b0822106c0238d0106ce0d0c5f553258cda1a5425784b71a26345468c804724a248c49178d011a0614e41b98da980a206a49924b898822107417b81ef03d636a45c048499a0e231401e86771b1e34740f781eb10922e2411987b30fae37c40788d349be30c0c07f832e971300f46d04849807a368413b803d052209e46f788491b6923be07d925a8cef19dc6c748498d0609c233bc1ef03da4984462803b0822107417b86771a260b7c67788491b6a09c434786831bd237bc257829d171121261808283170119de022803b03de07b4930802904ee231c16f8cef1a9a04244248db5060219dc029832f0f720962424c27703de07b493082a3054e376c6f781b50cda23bc424934f20c123be20b841b095e12dc6f48ded245e48c434792690aaa0e92463c1ef03da52fa462c1ed03de23bc93094d5118a37c416f8d12918b3634208841d05ee07bc0f688ef0446009ca6a822b118a105ca61830f118d23be4628411083a0bdc0f6841703de532c477830f044a009c23f8d7a91df3474463c8ef03de07ac07d81ed03de5364112802708fe231a6d4c30301f633fa68ecda9297a34726d4c2db05be36a2a6cd4d906060bfc6df54d98b8e17042dd85c51a5e0c0492d54d783de07ac07d48c5918a532e0f681ef29963722a6ac1ed03de49846e454c99b6a0bfc69a54c583da07bca6248c5a99207b40f788c505ba0b7ca6054cda5560222a62c24d044618cc01348c58822107417b94c5299a486c46254d3888e118a47fcdeb098e344a462c41d03da105c0f781eb061a23bc463802711fa534c46248c783d623fc46394d381ca34d2a68d4d104f20a3c67554d19b360a0c67454cfa99e0a441428d9aa99f369c13c8dbca99b07bc0f694cb88fe009c31a848aa99307b40f794c9004e18d42458df0a98b07b40f78225004e11fca628df0a99311fc6f854c588fe530c16e88fb298a344aa63d0411045531623f84c71bd611fc36a8df8a98718cc240847f1a260b7c6d08de9049a0a941538cef1bde12bc47b54c19a1652fe9308d1291df07b40f788ef11d6009aa5ec2dd1a1552ee0f781eb05ae03cc67f54b982d60832940c5df08724a02a5bc361049552d605f81f8a967097c1f182bea9631b1c92554af8d4a1722a56c227044a0c32a55c5e1015a1722a54c5d127e9529e90c803f28c106560c78195004d51ae1b2946aa94b0b3418954a38d761ad432446af8dfe1c0c32446ad864e01f408c462b8d5e1ab431554a188ae17dc0cb8218a93f179c658549d8c7218b4383549ba432178c21f8469007e123424786bb0e8952662e8947aa92f115c0c18214a92b17dc0c28216a927136c3ad8832a92317dc0c28218a91f115c0c98214a91b1744a3d948b903a1802a44c4ed0bd2521e2e8947b290b2074301548381b613b410887a50c09520630281150eff1dfc425547f842251f63d28600a8f710ac05b81f8a8f317ac5b1547784be))) (q (q (ReplayFast.packedGroup 6 0x207e3658d1e8cfb207c33e8411083a08ac1788c0290031954701467d903e35cc67181671b821f5c09585c7083a10442e085bb0b8a19f417890ed100209dca6888ed24ce4c646ac8569298636ba400d3951b8519f66e0867d03de07b447f467d99c607bc0f69261103e00ac6b98e2500aa23bc40088070ede1dac33e808904ee0a0c65a84d1171337cc6cd8d3491df0154671881f005635cc71281671b821f5c0958b89053202249ca87630ede19f44eb82a711dd366e2908db4971307bc0f692611712366c6cf92b51b69367e26884d311df1b2c2e3841d0b82105c2dd85c503de07ac18788ee9b374e6c0f781ed24c2499c36587ff9be635346af81a90ffd2e260f781ed24c2376a27bc4d109ed207e6b98ce31c4a04ac0b38dc10fae0b6c40f87610eca4a443f68b891b361b2c0f781ed24c237cc27b84d11bd1366e2e385c10b7617148768d9f00aa366c15592672632356441b8dae971335cc16d8ce30256059c6e087d705322e249ca8ddd1b85366e6cd937b1b7537769ca81ed03de498465bc6cb1be52e2616d81ed03de23fc6d1481f9ae60b6c16a8ce31c4a059c6e087d7103e015402980511b6e368c6b082a7298a499c0228ddd1a9e0a640da8000903f35cc16d802b19c638940b38dc10fae022404382830532207c6db8da31bba499c9cd8d610352353a40fcd7305320b6c6718e2502ce37043eb812b03da07bc5c484f7103e4a4424b8675196e49846e1c6cb1b552e266b9829905060b6c0f681ef09a2134c65b92611b3636ac5c4830b1a5932de6b982db02ce338c6e087d702561b2c65b8dab1bc64e6c6aa4cb7825207a457e8135026632da3ebcd1b19ee382c6ff8e2500aa12a401581ed03de07ac6f792611b4e0a3c16d8089254a1d9431187d7253e134c9a28d3c9b83059c9298d8a9b4b192c2b14cfd8dae33f26a4cd51036a377a2adc0530ab6159a671c16719c6362a691c1ed03d201141af81d502b1348614c8de099c71b640954c239a1a36fc6db8dad1a5d2f3e18794d6957700ac68948ed851e0a646cf48e9805e00ac6854879808a51aa0b3c12b11d21b3c0b3472799de12bc6c34167825623a434f87271ae610740f68411083617140f7891508fe198493082f102ce33846748cf305b6129c258810d19e233d43438f6f0aaa21dc32484870dfa1bda0b3c411083a07bc0f68727122a498417888e91ae607ac25b829d096a12bc7128e091a2e3bf481f8dfb043e0b6c9d793c11ede1ebc3db8d390aae4bdc43c89b90142013c6b1816705ad23a639381ed03de23a44769261122b33bc25a8dea91db23a43938d7303de07ac4768ce119f233a467982db05224ebc08687b30fae37c4197930b19c523b60f681ef096e0a7425a84af1c4a37ac7048d171dfa383481f8dfb08fe0b6c9d787b30f6e1f5c97b832f060236e41129251004e358c02388551aa123a63938d7302561074208924905e2370425b84af11d234646858d131a2a00bc33093d1090e418468085231b8633fc690804f2772069c0d493ac91d34e9c6c79061053a24544748da511da34ea48acda111da34d2474d061053a104420d866125f2011c243852306de23a46a48d2711db0b6c9d7934f1be123a620e841720c20c4c084802b053a1a440f488e905b634b4050804f0606244c05f8c2311da04cc7b849139a462aea476c0bf025e244c48a875091d30424015829d28a21dbc92b8cfb1a5a02840278303018223a44768bcf025e1d42a28c10900561d8c3ea88551be20cbc694925129b14e9e084802b053a171c2e085bb0b8a43b46f48e011bfa0b6c9d7866125f2011c24387b30f6e353c29187d725ee380c19788550e3e0bf41808d611c0a09d46db4dc19b8204aa924c1ef03da498409586db1bf1418620e841703de07ac07d924906e13dc63b180849c2f4d0469a4d87a6e237a2691d2450575231e291848690e3165c919472fa962357a393cd7319ca0a743978d871c4a231c01587271a4621c43388e21253e40fc2698dbba43634b2438c29d0d22171c2e085bb0b8a43b49e293a700a6013c0288e011b6e34dc6b0852110e20e541604d238056389414e81ed03de49846f48deb0ce24a7c26988c5a43634d2393cce51ae61cbc6c388c703da07bc39388c51b4a49846f648c5853a4f149d38053009e385c6dd94cb1a751c9e6b9872f19ca361c4638e251a4635b46c3812b1ae6339439788c71ee23894240802b053a07b40f7822324c2009c0228df31a9a41846af805110aa1d8407c85671b6a07bc0f692611ae63394712829d118a37dc3938ddb05462752830c1ed082e106c0f594b1039e155ca2881a49ee3389469181ed03de1b346d892611bf1348e015829d05b64ebc9e287b30f6e013c02887d725ee0cbc83082fd034e52c4a6b8d28918f389414e8d191ee2231c6858651005e52ec97b88530d2a19b43378d1f1a4615547b754bba97602240d38051275b52c46814f7183da07bca5f8e229c4b043c0848d169b0f33946b98d871c4a04246834e2582561b6c3678d73053a171c2e085bb0b8a37947118e2521da4e9c7004e25853a38846d84e239a163454710c055275937960f781ed24c235ea6c3cd7319ca0a743978d8702561b3c90d8d73083a104420b841b0626370c4ea89f929b21a3c920923124d215541d282a307be0bc450d831b13cd370e081810919fd) (ReplayFast.packedGroup 6 0x3162e0841d082e0c5c2e285611aca34a46ad8d611ad235ac29d83050189026e01b809a90030bbc4004d018a8a311a67cd4cf1ba253546d94cf184ee02723c2c65506921e1216bc02b26ae02840b7876084af0a0c17f81af06ea0b5c955825699df19944634ce980864af2671c41d082207a40f780cd01a201041794ce1806e026265bc1ed03de089403a8026844309f404440c383da07bc061416f84421dcc07c825904ae039c313816f0e9d2f562cc849a979f09f425a867327552e3e326828b0d292e266e68e0d0ace36e24fdcdd9050637124f5cdd3050636fa4f0d1cf08c5275e6e884af1b95246625b8dec92231f3c3fb48ff9ae6362c1428d6e91eb23d46d9829d1b7923d6141828b1ba123be3668d9891db07ac4db85c7083a170420b85bb0b8a0c4c4ec89cd01ca34c469c925b29b2134403a8d36903f388c68d47d999f61d969a7832e8cef2c7c0728b8c82570c049a38566818b136462340c1800635cc68380ff021234ac0318ce4800704ac00186db1b31000e00187d9018204aa001c003018a08943b28d73083a07b420881e9083607bc683810d0cee09dc15682a9054a0bc440f8481004e00e4049836701f635344d1898b0266278240fcdef11da37a46d086710fff33ec32890408cef000c06282250eca1ffc33b881f11db129c6f4481f8cee1ffc06287d90d1209c417e8d731a0e04343618003044a1d941298de9171219c402d80a109a64cd233bc0c50cee1f623ffc12b018a000c11287650fb21b2c6f747d98006031411287651a2635cc00180c5044a1d943ec82a501f635cc00180c5044a1d943ec8411083a0a941788deb248a043440f89ea8fb3360c00180c5083a105c0f781eb0fb200ec99194bd04e11f666b98003018a1f643ff82250eca107420882f1248a207c5c68def0522368240fcde909a237ca3ffc2d50ffe200601d94c48fff08943b280fb81f6344a3ebc6830fad1f66062868300060ab409587d78cae1a6a27bcd6d051a35da062c4f7054e13dc06293c11afd1ec62e385c10b76171468a82db21d913de0018d73025613dc0b394c88cfb34f417f8dbc89ef360c6b9867d021a105c20e830d09ed1d960f681ef08fe00f4013467d882e10741868d831ae6343467f810705fe13de4fd89fd09c627e2062cd831ae6107420b84f7061a03146868cff020e134c17f89fc818b105c20e84f7061a03142088de505e2360c0018d7302561d9420b841d061a19f40f681ef007a4c8c013864312221b24a6c476f89a634b233ec1ed03de1d9401e80270cfa1b2ca6c88eb122e0b6c7b947659b4234d46da82db09a60bfc5ea44f7818a104420e8de505e2360c0018d730256341c15384f70eca1dbc2538dee8edf04340f48a25135a02fc4f347699342275c05f89ca8ecb07b40f7803d004e19f447a82db1ad919f6208841b094e1294a138da71c2a148c29282db1c36354c1b7834911e113de365812a854f107420b8bce82cf198401e848a818b486c06240fb85b63682062c41d08fe360c6b98417061a532448c84d31a69030e111803b004d03063668e12800735cc20e841703de07ac6718dc1000633cc6fd8e2509ee3834060830f1b7203ec1808d3909b227f2060cce3000633cc6e08dfb00aa20046b98e251a2e059c3eb841d03da10440f782250182030c178903f05b6031415582a70cfa009c23f8dea8cfb011c6f542a79bbe35446a4822f8f624eea062d03f05b637ec06086830b8217140629267263215a46b18e110a8a2e3a062d03f05b6104420d8ddf25e6383c1b483451705030e6b98ce302ce37043eb868309ee107420b82a7264a09c2060c1ed03de0a3c81f92611bd5000e33e88011ae6059c6718dc10fae04ac3ff80031bd2134465b4003818619f440087ff09c635cc6718e2502ce37043eb812b0b8e10740f685c1082e16ec2e281ef03d611fc93086cb0eca1da48768e01051e0b6c06284d50faa1f6469b876f24ae4bdc07d822f011253841878003044a03040138133008e353a3b4c5c70b8216ec2e281ef03d6015426884d31b56496c14782db01f6022417e87688ecb1d9468a480183da07bc474926115751ffe33e8dc10ffe34542548d7319c6389409581670fae200433a881e9003015494f849705060a3c14c88071a1a342c688876b2736499c0438d010352340a3ffc67d1ae6059c6718dc10fae04ac4008de909521b2c6f9939505060a3c14c8db51b42376c9cd92670ffd200633e8d7319c6059c6e087d7025610740f6841103de498417886cb03de07b49308e250cae171c2e085bb0b8a23b48768e01051e0b6c0628c050faa379c92b84872666148c40048ed8dae07bc0f692610952301416d8db08cfb35cc0b38ce31b821f5c67e812a818707b40f780c30cfa33a49308cee8cfb104420e822b05e2030c6708d7305b604ac0b38ce31b821f5c365867c8fdb0fa415b467d99e233e42688c0889ef35cc095816719c6370436587d6818704ac6b9816719c637043eb85c703da17042dd85c503de389427b84a91bce34546f4931124c2353c876828f05b6030c06286cb1c0103160f781eb1be20cbc9858d36818700ac3ea87d90ede495c97b80c3018a08bc0018133010913de6b98ce31c4a059c6e087d703da07bc33e8d1509ee0a3ca60476589a2347a27bc1ed03de530402a812b005e02243b287ed09ee)) (q (ReplayFast.packedGroup 6 0x39e014802f005a32dc9b78da11a9a198c06282ef04a20d7c15f40c38056030c338808703d24af406880290086010416a8da10ca2531a061cce91bd10176005921a805700ac02e8003083a105c036830f018501766c6800300ba002c3668e070cfa030451540c383d603da015c05d0056000c0058d8d25f237a2015cd8d01860174001804d0016030404380e7095e19c410f82670056022494f876125ee4a44429839f05ae34fc97c8e1685af01340388d29106e350c3388d8d0cc6006c04386c30d3e0b5c956880126f90e7e00180711b1a134c26c82d71ac61b3c6b442d78ce2013424c8539003220dc16b825329ba36346f58e0d1c221a7c41c8e0f0e5a4d0c6ef42d78016363497c86cf1be5099e6c692f91a25087e001800b1b1a087c97c8aba843f000c257804d0182021c6c685c70b8216ec2e280890ec203e410f8d311a5e159c92d86cd1a89087e257867100060134060808701121d8494880f9253e36349a084d313f619c404384af253e134c6c6935518461b3c6dc41718cf620ea073cd8d1ba234f468d8003001619f46d68e190d9a387a061c05d0006013406080871b1a107420b81eb255e23a416b80890ec61d8492b929104ce11e406182fd061a09a4038826101ce37446d38d1b1a7a359c10f92a505b602843a88623163e05c424c40e788f20304001804d010e23a404487610ee64a443388499073e34b46858d590142039c0b8817511be1d3a1cfc0c1010e3882133cdff1b961ec44118da28187000c06180c1009a021c4748d8d00ba0b5c04487612522099c338929f073e388420d439f810e36343678e210ede40fa133c00300f20aec13380710182013404388e91b1a017416b80890ec24a4400c8dd11b4e346c69e8d67254a36b441b8def0caa386470e839f1c350b5e001800b13ae19f46ff8d15096a12dc6fd86cf274d030e47492af00ba000c00580c1010e36340f580c305ae125c33e87b11a6e19dc5c0467d895e4be46f74497810e030402e88e90186171c2e08003009a16ec2e280890ec24a444e68497083643b224bc0c111d20b5c9578003009a03040f5881f278a0b6c33b8d3c883734b49a08daa85af275c6e58d311ba2374c336816f89b24a7a061c0c301f71b3c6c640c38182000c04380fb1b190176060800300f2021c6c6807500de017415d80c301f723bc47640c380f2000c03a805d0576105c037841d061a002c0438d8d0d9e4be46da8df3255e34d41828b8101f6372202ec00300de01d403980c100f2363406182bf00ba1b3c92c8dc9010e05bc69a84970ec203e46da883d272e38620b7c08724b22aec69a8def123236d46af8d23107a35343e092f710a9017603c800300ea030c15f841700de10741868073009a002c060841b00ba05bc69e84b51a7105be03c80871b1a0b5c25a8915096e358c68b8db9284e382401580a105fe14940b78d510ec2215216bcd1b1ace36f433e8e0b00560284259816f1c2a1d8469188551aa50176037807300ea0134043805d1a36359c69e8dbd0cfa0b5a02ec07500de0174a6c89f880bb00646c6869f0cc6006c343864900de01cc03a804d010e1dac6978d2919fe19cc01580890ec24bdc07c885300ba1a546a188018c9e1bac6a0476b80ea021c24b876101f24d546b74497a6ae341a20dc00300de01d40398019010e36346d98d311ba2343c6ae8dcd0ce600ac25a938f26ae374c3b092f70d3e1a1c07c885300ba37246eb88391baa193c34a40c3818649646e440c38006105c037841d00ea0c340608087018653644e640c391de3632043cd8d04ee106c06188f50ed60314001807504ee106c061876b018a000c47f88f500da01c420e85c1082e1714043829d1bfe359c69e89fd092e20041898e190ad238741818d0093fb37fc26c84d31c321b3c70540878836030c47a82770ed60314001806d00e2372c698808709b2134c4fdcdd313d71b3c6e6476b8ed6374414b8d9c8ed70a741478da68187030c6724497883609dc47a868911fe4ecc043829d051e369c92c8dee810f106c47f827713ae35746e58dd1244a0a5c3388d9d092e198c062880700060304687876b001600ac04393990352352a47fc8ff053e0a746e348ff9a42374220dc41b04ee195c325441b8836030c13b88ff018a3394001807100e601ac36589eb13fa27ec6e582831b6d27f669882831a5d27ee001806b082e01c420e830d018213644fe94d92719106e36b80c319ca106c34189fa883723fc13b80c50006002c8218657049e006c0618ce5082e106c5a183a518521b5c4fd4c29883a105c036826f0d960c4a5a1c2230cae106c2e283610dee50ba062c041018923fe0618cfd11fe1b5c6d848ff851e4c72400c41d082e4da4a0d93188faf53446d98d9d04fa33b227bc18b03b9031633182ef0499030e0628d6f00ce030c13b8d730006200427b40c5818635dc1408d72818709dc67881d71686030c98c87d71b29030e67881cb03ae09dc2e085c5018a030c32b8da5270d030e5a180c50902030c67c40c59686486c678827711fe195c0e585c10b8a075c2b0841d082e106c0624b4399e2072c0eb827700c6019c03488ff0b8217142b0841d082e106c32b80c58d96192c18b83ab018a35bc5a18d371c0a38046fe8305070214fc6154b439b1e07ac5a18d3b1a8614f41c08c9096870c1426c8c291685) (q (ReplayFast.packedGroup 6 0x376e114837a9a5f35cc8f447d18596107a183c1e7239a1f4418387e685f71fcc3cd8d2e8303060417d4dd980c602626ebc7f308c9375621a841f06ce091495c4dd3a3fe1eaa6e6c4eb0926136a6e5c0f71ea50a8604086930541372622682109b8f07b419b91e69b4703bc6d14d3f81b2113469f4dc5a8ce370e3e7879e84eb09d415e4d5f81ee357c7aa4dc1848a4afa6dfd1d3014a35626dec14502a6009a6ddc3d3077629fa6dcd1fd08c936de8e784649b6b111c1e989e10cf936ce53483d31dc936c621b92ca9b5f473c1084dad87a20f4c52e4dab87a629b26d3c16d037d369620c840f083a32ea6d1c0ed004d368619c86f69b3f0da41b58d9d808a09321bdc337004d0c1e183837b04150316062836e9b37098407783109b330cac1948b908ebb1d743fc4d87861e361c1894cbba41232ec20f4d95888e110c5ac4d8f86460ca45ed4d8b80820e4a6b3c4451acd361e03682729b070814234803f0e3935fe8fe84669adf0954190904c9adb08e415d4d6ba5063b8c83181011ea535a694292c523f1359e2218c2c9acb042c7714d638672107a665cb1705ae332a6b0c33906dd0be617c836e9a8b10d46a24d5f9abe312406d8b469abf036406e8b749abb278493d4d5b859203d26acc21923a601ac07a4d5580c618826a9c0430919354600e81a09a9f0cac1918b989a9b394c8268d4b80ce09b26a4c0db0be208426a2c2f306ab0d5420f4d4382ae081a462c5e1118935061e99084899b139c2664d3f8bde084269ec0d902d2082a69dc457083d34e611c841b06cd34de16586a8979f10dc5e74d3582ea17bc1074d33886a08e420d836e9a631fec3b74d2f85ae3342696c32b06460ca45e68c53184208e4694c2c71099349e1e7846685f3106417c4d239a1e1b7a690c43708d1347e06e8cd89a2f10d41238d15858e0bca688c0bb0d59343e36286c70c9134361958bcc9a170a3c952455b8506156a12bc05304ad2e3e3398b8e9a0707a4a554d018bd2520a67fc67126f91956332848681cf1954073431581220c5267ec5ef29712156016885499f310a49fa4cf1886a504265bc035277530ae14b8e209007048c4014a8d8b1a2a323dec0590f79140623e8500922b10ac48a4c298cce52da611c1c724792f3e2f093f097130a149aa4b4389024b8a55dc45321d51ff60f587fc86b710c4101423586b608d24fec049200927ee219943c93d7178ca3949d780924b5248cc453292124562eb94b49227175c9b094b491ff17d42cd861a91df175c23191fd296923b62e884290b22180440e94a891d349649b782f091bf0814a5380ce918b11a410280a5246d214e0aa8206907b10e40a8870506d520ee12f92d09073108c194845e906f1754a3d42d78bae0b5a40fc81f0c920ce48f3481f84c61b1c90b48018bd615dc0ba854b0c0e16a4a3e47b182d2181a3b9c5e70ba218023b7c3d308cd11de23b820e8ed70edc233472f84220dfc08b4727886e080a33ec5ef02d6083a33bc5790c0919d63a4922a8cdb17d42e3c74d0c39126622a93c8892f060c22b83a088371064206823905e50e7e1878313014a50121c3c43527e60da21c2c53b1e910d26270811485af02e40fc42a7870e10041c242678bda13fca498548846b047c377421f80a63fa20b7c16f043e0a741458f7a843f3e2c1418f7c82df38e471d82851c8104be71c82791c6d03ee7b58f7b04fa38ea073c3490469030e005924a81134c249254087a486096202ec3eb056d00ae04b809903ae0ae2000c00119ca36340b38d7a8003363400092f91af500a603692ba800335cc0058003008600a400080871b1a107420b802b01121a0c07d80c300ba0c4c13882ab1bd2039c09781b51be634d40819380825f002c001803f005235541338d270cea05ba073cde31a6619d407340fb80021b2c6c640898112002c00180431b69039e081816e811300ac6c68001010e030c36c86cb04a600a400582a7011234dc69c88731a7d02260298253020602243b080f92522159c5c4937b1c01030e005800300861b646f484a91bd50216042898f026a269a042c13b026e261a015c00b24a6000603c80871b1a10740f48417005600049b78dc91b1612bc48c8de9257a002c014803f00821c9c6a68da11be6418418986511a6a013c08183031226030c042855b0ec61d846da92570f0e1a3c918922f046a49a429c8373025e05e46af40c3834e06a439740019b1600ac03c8d8d01861204073821f018600ac6c6839f000203ec1cf8481092232dc0218d86800300ac061839f0902021c16b8cb7008600fc0208dc90002040c46242d780560e7c0438d8d26de36d490d80531b9234d408180891b92536416b439f80164af207dc6cf1b72014c1cf808701f6486c69c8103299a20f21cfc9eb1b190bbe081808885af1d8407c8fe91b69099e6a581031a4d087e061802b010e087c133800b008600fc02082d705de0e7ca65800183d636846a686511be619b434a885110a6495c97b9287000221546ed81a725e2357a1cfc00b00860bbc020803f0902021c6c68da11a9a34d4328804f01121d8c97b925710a608d434a83490cde19b46fa8df71be61a7c375865f25590bbe0f5810f020a4aec69842d784ce002c16b810f020a48e216bc02b04ce0104021821f1b4236d40298bce84cf4af4015421f8186120401580791b1a) (ReplayFast.packedGroup 6 0xa5614a90fe989b11345bf4a6d963a02dc61048599cea39a414a8e7a8e733dcc72a904f051641ea11bc237063a0c845c8423797320c9c5ed411d886a08dc2f1811d0e071afc3a2411d846e2a2421a811d04721c0c68a8739046e07a48f48e0719660bec6dd90848e071c0c3828237023a1afc70080c9091a2a2442c411589ce037408a4859a0be372c42c8705064629b46268dab0b4a47b242cc23710b22a261b1946090b31afc42c42378d7e047411b8239086a34cc5448e00846f1afc11b4949884a118c3f9879b03f2175466e4237886a047411c8d15046d216621a811d04720bcc20a8948846f216408e8d0d07b6359c1d687051b962c7421282371a5f47f42314d0d9a1a047242cc7051c0e372c08e8239086a2a1457c8cab10b232842c585d520fe1e742ae8e011a1a0bcc96183ad07b6105400581bf18fa05940b48d6916c1343611c8435152f106c7008367151300fc9614a7f8e1e13fc23bc5ef08ed21665428a9715f11ece9ea81c28533175414c4237884a29fc2ea8cca823b08dc6e5811d1c0e1ecc355800115111ece11b82c71b9604747038d4508aa0fd211bc6bf023a10d411b85e328c20d8c3a242379c0e353c6e5811d075a10d468682370e8a172c2ef84670fe61e6c53f8b17148e162c6d642379c0e353c08e8dcb07ea0dcc834843505aa0d041b186ff0e060d847dd9037006a194c11b87af0f6603e442c8d2e9b5b16948324d2fa0d240dc32982f305960bd416a86b10c4a1a74961906b002600dc9568e53209a09f4029825a9a1b372c08e8e07086a2ec45428af900fa394c68687451942177c05c8cab1dc604d404d803721da3eea686c3630e0a3eec54bc135195529fe2128ccb03ee0b5c09a8a96866f0cdc53f8bb099cb17542128299826a07da08ece07023a38346e590611a1a47a46978d7719ca0a646d68bb09a1b04747068dcb20c2381c6868bb1150a3fa463e5061858e41848f5c06300ce0c32706c11d0826116422a8dcb1c1a343619b8d0d20b938367038bb1150a31f47068b609b97381c6b7c2fb196532be0c39432823b381c6a78caf023a417417d8dac86b310641ac82f2995f381c6a7905d195e36b45d883d5150932be7038d4f20ba32bc22b82fb18722d8406c8dca995f32bc17d8336995f353c5d88c3918fa32bc6b74d4f9a9e2ec41908c389c0f10d470383e508da0f9421a8413082a504c04f4d45886a351417985bb06c21d12703ce070ce9419e09a94709c0f419c20a846b0d7e10d4703873ea0cf484c8334e1f886a091470f51e7886a091472050ed802e056a53fc3bf07aa29fa833d0672392324a833c37320ce09bca0e86830e921afc36f507f817207d2706c07d02d20ef47f78e0d1ca902c62df80c70161419e5e68d6f18a5416e12a905a9ce73af41488e72a0c310d404d90609cfb39f474382851d7941869d18094a0a70cd41d0503580fe164c0e05005843201ac8e94e17886a054c06481fe9bab025404d803903fd35ce8268f53060a41aa6b4d2c90429353694292c505ed252621a846d1965047608e843508da30e44a48bb1064241746b98caf066a107c6a683a50d1a09c4036948f1ea603645b04d4da0ba32bc19a807104e21a0c8338295053e40dc729824523ee3832657c25304de3534341829f20cd047621a846d1872251c4a48dd504720adc15c8caf18fa0cd41d183a119e20d9c33f811d00ca1bac32c8039004e19240f787d0995f10d42368c391baa08e415c82b7195e2a141e0905d209e0bfc1808f5520fe1b2c0318e011aab00dc04b4caf886a11b461c8dd504720ae415b89490126024464c8caf16c235a406c8f531ea23d5418083751ec23d0c365811d1c2d32be61c9491195e4e1c65380dd09d6124c7ac90970db235526eac43508da25245d883211ade41746b9904d18fa0a1c19a83a11ca60194706817d1ba93fa603e83bd1ca93e2e0318099001a03c27becf7d05260a1c81a4f7d9ca209ec7274f739ee60a241438e5e9ee7414c14f8e509ee320aca384f6f8fbe1e62706c43500ca02541228e0c9dfb01940d04e41806e0bc26eac435083e37540a792b8848f091c1c34e3b801e068271cc45308d938de03382729c4b3c4c74180fd1f11388e198836e9c4311648f34d178d7a345a70fc0c905e138762b991ea9c37059410e4e1982d20e0a70bd2b905e5384e03f85930385350e2f08d429c231154163843504720f6c12f82f3242e1b2c15c4e0f88860ee4231472f81b617c43974e0d80720d9a19bc337079e0ee45d3433794fe0edc52e411d866e04741b34dfb884637ea703c36105e538169b081f288371afc20d4e038166380611c82f49bff0b1405b8323084a11943d087f30b961f2c3a28dfd8d560b9a6fdc367083e08ac16182e29bef352406d8dd285f751a417d45b19222519a183d1cd01b20c1c2d882109beb35e46ba87569b7336e416b4df3a62e0b5a6f8c0b71dc537be11f83669bd708ac1b44d2da6c20b5a17dcdeb07ba0bec6968b1d184202dc1948ded81a23b8a17dc2fb1bd534b68f480010d5634b46b942fb963a0cd417d883d18a6308466e85d50f410bee58e84250d7e314c696844505f611926f5cc9308862c7421283bb05f6118a569c45f107210945694de9884a0b5a1a4c0d70691379e0e782189bc7111c6a44de1a60215926efc7a7041537763cd83291bad))))) (q (q (q (ReplayFast.packedGroup 6 0x1cb48d653e79dc6394c07e8f529fab00dc95f42d3801a0b4a78ac00d001603ca782c34506863f52714cf051c520a2c78a53e58de60cfa87fc44b21fd4f562ef8742a4a310a492853ada8c204fc9d69496a7a308b45d852518baa4f926f5c17d24a106f60de8deb0415440e145910290a7178421d80c910a52c5e0998b16a79317dc97f53c5845a412a9ddd04b27734f64a26873e860b0c1488153b388420d3a9d7c42108462fa29d6d4a71b454eae90c94a711be1c74a5253a79c7235529d1c4f10231386609b94708fc31ea43f08e18a7330faca244e1986660ecc70c5397801a00740af5395a8c2529c0af538f887e2eda9c6c43108dd37ce6f98d489b87007c00c8dc2a70f10f420f538184be0f8c24b51c3a38604529bec3c708cd4dee11e82f4a6eb04ec7e151ff816647fa9b4c42920d648aa9abc01f003203c29aac70f0ae21cc28f6c01d002e03d21c1c3b30705369e2bf8da6881304cc21481e523da0d2c2d58408a43f487c67c51ed885204cc8f68cf8a69f1afc1b1873ea53f4d3c94f8c5ca69f0f1c1da8c7ca68f097c22a9216a68b3d9c0818e66a5db3ac47f2910f2362463c9769026a683007400780cca66b0ecc1a5532b889e50b2992c3231b7310946dc4b17826e2c5a991d1fd24554c861e28d2f19f1137625f84e709b941ae09d906aa63b057409a8fbca63300dc066521188a6484298bc33b07494c2e22992e3885e11ca96ac44319251df63be8466a597036c67e52c38082094295ec5d709994abe90f81f2862f09ac18b446f889e0f7c23752ad82761bec1a752a58ae2502a94fc3bb18ad4a1e1e3845e9ad3115c6b452858dd6527438c528388a619d2204c7dd0811499e9338498a4ff0c3c1f19267883220ea6cfcd9f0f3949861e38462a4b700fc9ba5251867620ea924c3df013d49160c1932aa48709a4186523d87360c3291cc2f324630104917c65d049d48ae21485d5027607da912c44308c5486e01c81589a6b112c69a51ff85860bda8fbc79b03ed402e024900aa3db1e743ee834aa1ff05d42f783832846083a1d8c3b118ae0f0c63e43b187620edc62e507b88a211ba835d21f069d3fa6007801701290d8e17b82f3066f01049904237803e0044066411d823a08dc21c8337066a11541b181e90bc641aa6ddc041007e0d9a2d8c55320c90d8e7f485b106c535be6498a6d8e1e337a19bcfe9066e48641b1c11d14da41ec77143379ade3fa46dd85b1066e08dc08e907b294e51842f1843920ba1a8c1b187450d9a1b6c38e831120c63d4c15490ed820a394a83dccb31bdf0ca461043379ade3fa408e8def07ea0cda835c41f20c30b3446f4fe9846e3dce22886749adf35bca2782369cf7108c1724e3b9c7238ec0674e7588460b9a734c00b02b50dfe21c837f0e8936ce93f8db280530c4c014830e9c73005400580ce9c37008400980ca9c1b10e438285df0e89381e6d9803b06cd0cde19b905c9b77381c6dd8c7c9c0f32cc1dc8aa69bff10b495b4dfb8886117a6fac65d0cb20db26f7cd991bbe2ffa6f5c55d0f51377e1938bb09b97089c112830e9b8703cca564db386ce34ec1264d7580c64aea6afc26306210c2618492d08eaf1d5c6ef4193832606340134d4588963522544c03f00820db2534c313061a1a2413942d3801603d211bc2d3023a08dc534921914da3b8a534c2d3023a08dc2d88bcf2936417a351ca8913d516c608e80d0846f08dc1f28948889316c4626437d81ae386a183c70f27cd0bee9b7853485a70c1c17d85e3086e07a408e94612432529c0a2837d066a115ca509209083e1a8c053874505a61bfc3208637004e1c5c0c983a486fb351417d9219016651840948bcf28d2357c08e8949086e314c22482c51966108c6268dbb0fe61fd46ba8d791bea15743ac8a690df22a9c6498cdd0b1606fc1be87309aef10dc0a98dee9abf35dc183c3071ade2a9c65983d31abd31362118464860f2dfc62982fb28c204a45e785e323ca2a9c66e858b2392324c18383c102d21e440df4307989a47341838b7e9b631c146d84dad8f52367e2ae81be9b1f1be409494709aef0bec21b8e389a7b34ec9de83669a770d9c333836a9997204441284cb0b661442621c3351a7529a63e58a690ead25266c78ccb1871198e094946086ff0da43318d9e860f34f4649411186fe044217dcb1d18860c1c629811d199610e417d80b7058a252419a84491bfe32ca665c323063a2ffa621c439060e1d24940873f0d56310c6a2842b016e0c741628ccb1a3f370c1734c43860e10e43a487410b961cfc3559281023a2f6c62180b719961e7c40a84cd18912526215836906d608ac094894895a70f5403e81c294d30cc46f582e2929334cc0f94307860e2c7217dc11d01a22ffc60782fb017236ca183c70508720c1c08e8c5314d202dc18e8d6f1a3e32cc2228949066a372c5698d771dca3d546d687f30726115c3e5803f1bf5372e65983d3154d347e68f8c52929302dc6dd894894d304746298bff18360bec2128d8f088a29a423291fd053136b67728f55258a002c1c94dab87aa07026b4c5f7032e0872183c42d1c720c1a224c44919250c1e6a28c530e0a10b43a4846f163a113c62682c5063a10ac665879916fe0c1c6494ccb885620dc665454b8e1e13fc2b881750a95359e34687189a8b04746104d339b860b8a686c453241d) (ReplayFast.packedGroup 6 0x103c21c8a1b14120c9418d89d513f20aec36286c7061a21e493b93c11dae04ec5144c3182063ba49e08ec28a43034436a93011e561b540688f190daa1b3c36980d12a5a3cdc257867100aa13843618ed302061484777864d0d2a213c948935d29b6206c194831d1d860c2c8f18c308a433bbc08184af0ce20154361864d0d2a213c948935d29b6206c76282a30a423b0a40dc5ed18062b2c25f85d709ba206c40884ca9d8b0ca416e831d1d8a4f1c185852107be30c2769c4af18562754a9782a31e021dc40168ef91da6176c8ed873caa5f01e416092591e4554b679b829d1dc5021e3398086a47b106491e552ba4e24892a94c1351b3e0a62a93c4470bd649d2a92c0db09da524aa91c3bb244954862fa845304310d860b4927b076636b219bc361066d4ce6032803926711ee603083010ace1ee4196551f80c6025a110c02f04414ace33d92b2aa3b40e4827827d1ca94c8e991845eaa3717cca0655198b7a185aa8bd4e719c139a600b8e68aa2b16f430d551388661cfaa88c5910c09543e0b4844b21b154363a58740a3a317642ca91d0a7f310cc9fc5407866a0f74a03550b885e3202a84c46324e21812a83c5d1136954161d78460aa071a0424d5501a94226a2a6ed4dd27f953fe2109260a9fb179c2bb8600a76b10a40fb426f84de09b431693b4a9f70924125800b0c5a09ca922c3e12489152e2f7854aa0ff175c83f42138896084a6f5c3e31bd523fe2ec88fe81cf00d407354a9885252a220ec41d00021aac20882f681470184051439f9b960e7a400c70f1001244e2158912a9e71094a7942478cb2091aa7cc445088630baa7bc42b03f125de2f58b2e92af102c1d245758aea255c2b689528aeb15d42c08976a6ef08949bb54f58b062ac2a79cd2f03f153c62f585e716f951ce06c9472a9d717ac4e4467d888e19f2433c44710cd372606c8dc8a9cf005400580caa1c3438430153e78bd61e643cd91cd108208440838602a1ef4f9c87b8e3502123b0aa66ce39040952b62f1946106ca539a765c5910b1a2a3a712ce2529d638fc0848eca8b0b53342c250dba1b652b471a810f1eb553be8549063053a396a168c2d10d510be617c8488a9db51fc74d54b5a96a14d2a75c0ff020638baa74c42b03ed539e21c8744a9cb0c7460054e386460ca45ee43698826102c1b454e1970e523455f54df8c0a53769388466a9b3007400780cea957088ca554dc1886a0bcc6e082f6a9af178c3a254d588320cd46c34afd89e613d457e4d43886e350a621c1eb188523be21588ee932b1afc70645858b0a2652a68c4850c8a18ec38c8568a99f10940fc547fa8fe45d2a55c22705e551fe2579160993f173c2e68c9e986f523455649b7a8fe26dc19594aa936f30dc4db54cd8b1e16044cd54cb945e13bc51554c995121c72a63c58d15f93cbe16e82db1e5d53162f18d828cbb196432e8368a8d751ac24454c3a39e3132a60cafb194602e451154bfa91a3002a5ec9f114060c6c51154bb8ba22c1e2e785cd160d0be602482f896f315dc2c18b7886b310d41ac54b98aee160c66d54b788721abc3a2546b886e054c02181fe9acb51ac6b24ddb886e376c1b58369044636f28d3c223234d52d692c836c955702e4555487d8bd61d7c1064877a96221f418d8876a9630ca419188eaa8fb17aca3e820ca95b436c08181071cb552ae4dc832528fd52964128510a34f089415b4eaba30e469c2578eaa9aa719846a951118826102c1b74b5596aa0f441dd8b22a1ef040c07f8e26a1db000c2e450e79eaa41dc0808ee48217042c87390ed1dd50d762c8835ca1db03f472d50e78202041471350e18f4a083a085cf5b1d86042c71a50db9ea643b483150d98bd651f41074e79817602dc5574a9f888e36ba1aec5770b062a7a1aac35d06a939c65f68a11291a2b9a42cca5707762962143c287051239c413f829710b10a26143829f05122162738ce6b05164352143c2871ce209ec14988589ce3441413e8e90850f439c86d82871ce139be8708e6f04fe0a5c73c4e6f9cde0a2c86c50e1a1ee3acc13e911085f310d4021804705f12e568708b94a8d751ac77581091cb551ae086810f1c4d35968318d651ca5514691986398c721432829c06b00da414a61bc329163d279618e8c3693bf277c4f2437ba4120dec20f505586060bfc82a4bd18b0616345144b9596662cfc18e89c093cb2e544f2946b170d2e565e88b95064e27da4efd45113bd1fb611c87ec937726eca52832306562c824ddc9bb13820c7c4db54a5967e0c8459250e1a1c22cc419189b8a1c30c6c19489ba9e273c4c17090e0a92717ac22394838c061e94108547f964a2ccc19389c0a8e7113468e4b55964a0efc5aa54718176520264bc58d0b06325aa35c319063a274aa17c5eb088e51fa4e8c3cf077227424efd42f13be0c944e6545186520c8c1958b808e6716443994991877626422c2c5851451151e2f38546a87b0f045084d51802a3542a17c31b063e272a4f2c32106322792a16c01700160582109c5ef02ea084aa13c91523fa3132a11c6450c661c1aa0ec44716fd506e1f0809ea827113c23954118bbe49dc3a053698df64da2a05c57f02d636b433e4207883e0e24186414d829a081a3f0c44b0fc150161e081c0a7eb178410253f380d606721d8c3b1174e2e7c1d78bb0829303240a481fea7e3)) (q (ReplayFast.packedGroup 6 0x386c9cc88dd10ea22a405b8f778e923bd279cc0f306213b4e0098021019e48624a8c4d91eb5191632086008c771644300448388623202069c611130a24847bb90ab2892184431d864508663ce436b895108de1c6413b932701a63be47bb8001090200940098483056a0fac15583e52846168c0ac85df0aa64bb24a8ced31e71034e009802101a625447984f778d5618cc3a486e2915b0b8416d913290f722b443d4f398c663c2e3a486e49cd7129c25a8e9692cb17d422b82188c6718cc308898492bf435486e82831cd524fe87e827f2239222e4b288c30172222a473c3e1242518ce31988e70da224fa490c92112c924fe618895a91cf2594473892189ca25ca473d0b30c6718cc320c5e912e518ce320894f0c661b54367895f0da63c2c420884b0f361fec79c88e7088e111422188d9124224fc0f591e891cf253ca2288c3084a07e423180b307a238044734f3992ca242448a944511853c2e27085fd1e16256a320c633085a1902781c42d1eed18ce36a86cf12ca18cc0098021288a4f5406988c304a2242405f8f191e720b74781495fa88a22da320c6d50c8218ec9f786c8925b257ca5448a792e6230c453892d0bd2501aa9ac327045a3bdaa99c9eb0a4e5182a98c44508c9201e191948084bb0974403552fa90a2452a96c5830c0954ae6e982109a4b19f48e794d298633494618551d8ba21094a9348bb8ba2173445d5515895e3a623d9c299026a1eca9f0c57927c219f2a86d46124ca42faa6dc421026e50ee37d943b08c5508e2d28ef8a4e349c423153d5887a1cfc35f93d5284553462728602913b16442c1889ca8ff174442e48d38bd217ac46954078bfe2074a5453e18f4a17fa4b3c133037d226e2f58169078249ec3d491cd0aba20fc0df85ff026a226c2728966916f17442e788b6a64f1d244f586330c8a518404f93271e554f7624085f7030a5284a6851ef8df647ba9e3c5e3087e4edca22473f887a1afc39f53b78d7e237a415d22b1056145229ac53522914d7631986450e0e4ace2ef92a38e924a6e35f9454a5231afc68a528d8e924a028f9c3e5013d3dde1ec8f76a25f1c3c80b4ff3885a3fca87fc43906d514d674484af2285121623f84850e0a177c29a50e1a10e151484950df86660ed438790fea0830f9c04f502b8a8a40aa801c47f090a177c2974ff3866a0f641b5495f903a18124a8c8b312a202fc47b489b92be04d444d4f7d9efa54722e0c5c10c353cde2f9855e9e6b27e47fb4f338be61582795cef912b522862c6859311413c8e22993b69e4344bc86f82e11e1d3c1e228929a9df33be479084a51e463b147834f239df23c8425586b308fe1b748464f2188fe12048434f0b88fe3c2c25591809e17120423f916a9e1317d42ee861a8a43194c2904f07890211fc78391630962457a783c4ab094a45ba780c45929213bfe2db84689df311fc8454ed785b63cca769c63b0c661a6a767d3650a253b36a3f84ad096e458a47dce9709563a72456c8ad017223ea764c5eb08964382689d52b0c0918464ad8d13090211fc84a90871af61294308908a9d8b11fc84a86dd21113496240847f210e129c8464d1b88b2086267ec0d719f9346605c93dc9a2730c4359847f0c1a184c6bd91f2986311fc84446118c22182c8f94ba58f3a209c2894b8f885a11ca4b5c5e90bce25aa359c47f21290e3e1c792a28c4b1ef431286b284b703e49488ba504b52b2e21893ee945317d430d4a27a0ca39740818f5c944b1c14a034885910a42d485384a7213127e64fc8ff30a7e428a4fcc53d0a763fea4f3c52f283e14c2442c885215212ac84b48858962129484d48838bb2186240dc43308d919362ed864c8f8701ac95d425d8f8609723d1c06f01e91dc66df8d648d8b1a2c1b846738c5a1c5a326c4332a19016e36a86d301a2016c79b41fb80ce0aa404c405b83f6034436a805b1c6508c61428061010d016e36986d50ee2016c068806304623c8a290c2dd251908c692c803d0916122480186c5012e19942ec82b903a25454298405b8ee24dcc06885210d9e1b5402d93731e5612ac773803d0916122431785d91a4a3cd430486c50a32172400a84c480b70344270805b0522194432686730f461a54766885105ba495c118464d8ca20a447848f0705ba19c4820823080b7016c78092591e41016e326805b1e0e3b243d1c0590f45016e767864d00b63c2c3d1c28505fe021a3b8d37301a2148436786d50f461dc47958f030ce2034427082910ca21a54428925704620b7479c423198062b2c6028231251a12fc2eb8429006a4f8426547718ee212ac79547718ee23cd240bc2dd1dfd1e8e033803b054a02623b8c771007a3c8a3b8c067012e166c2448f228d8b00f404b859b0911148636a8f1883f7034436a8f190a42034436986cf0daa138436186c500aa220c442829d03f6040c777881b1dc107ee14e807901a2279c5138a25135a275425f842b057649642eb84cb1e42205c3b887a3005a07ea40dc64d171e021c427831d2522301440d92b2910b1b5436980d11e6d220e2578f368d8b034436986d50d8a3cac34393710936005400585f324de221468d88831e3d221625b88850c1e16542448d13274122162f98f1d1a32220e244848b0a5221e633291d08d8b148403c80d10da61b3c36a8c31110622144f389ad0bb61d0c4fd873d0816) (ReplayFast.packedGroup 6 0xf5e9ab80110452088c00f836728c2032c76f8ee51d863b441a188ca8753236c99386350022089c323801f11d6032c683935b0752148c77343a9a64e004400f88db11d6032c68382270c8e18d41b98095116208a411283a307424d6c7728ee104463b7c13b8eed11e23b441a181b911e6062c0f183a91dd24c3c3dd87bf24ae1f9465b935d07ad23ce382889091e314ac77348eb83d2089c114843f083d236e45893270022089c00c82290446007c7788d912102411c06592091b0a41b446d841f03fa3f0c1a188f10652249246dc22520ae115c22a935710ee3d8a465c8cb01b2242a43bc87705fe243a458c011003e4c9c04a83db07be0f8c06792190022008c0ac8ed1111e236c458935d1129236e9ae8924916304cc9ae88b0911f23c4447813311550256008801f11d6236c47980cb012923ce47588db241223cc195904ca6bb0ca477148eb91d62392904c1e92411234606c80dd11a14d462f585f119b14c9e48280b70166486445f5069953e119a822c2e1208a0b6c83442e185c20b7c81b5307a43222d2922c40b074148262278431241123ae193904c812b09dc1128011044e0064111928f209a0cac190930711e623ac22b9245061e02543698d64a09b08948268223206e09dc008801904fa0264729530786560c8447988eb08a2370a1c1c33307054836382920ca5df1a049a84f9584be3e52976c0bb01722b526e5c3131b9632ea1cfc6cd073d4ae600a800b019949de22993f894ff15c453f49e193c2083a921c335286548de19a83dd06d547562eb80b929e5470624993ec8b67132c2d98512a327111418d94269b6f111c1918db71b91450622c90ea89bf17b4275849309bd44ce27a8604a23b173c27995269e57116479551058b0e174c28b5101812e395286ec31b252943562bc86009f5b10c42ee89891f5a11a285cc5e71b494246094905b8df6145282ac5790ee5400e77e800f26d53eb6a908dd71575377621280b71bba53da7c9c56d09fe17fc9b285148ebb1d7408c4f8da39a181a795c5f521d6004c10c4ef9888e36b66d6820e9da710e43a04ec59a5e0a62415c5d5027620aa70dc37906ea44021bbd01106ee40326edc2830acd375e052803f002536f68e9840b040935fe1948d7f28f50bbe2ed85f5087e11a44c494a721d60864052801282c71a143a1869f02c5013e02782ee9b7701bc9264da58b9a18026a9c0431aa6123433287449b4702a42624013802647526c2c0131bb535ce00994b686f7004c1bd4d2580265042691c0131b79064e00981928303004c0c04d0f80264eb265dc0131b4530c60098cba94ab004c6d248c5802623121cfc013073d207e009881e930b004ca1849818026343a4bec0131a450656009819492e7004ca5146af80261aba4b5c013246d256e00992b892a7004c93b41638026058a324c0130c91009e009802692a3492c31b84c4929f494c49fc00b24f911863fb8460926724cc7d684d3232524ce26884d51f3d24862928f92921300f424448f7a7b6158246ec683055a38da110c05304412366316848a91a719c49e148cfa6020aea461c67f0e2d1f6607f87d8917700e403288b7838a025a459c40b08d122a627691c0914f111c21285d103f21e6c9f38dd691430f14692489d8a061654296489b826a07d23d6c01305ee0bcc05287ac9133004c22a82c7066a47a46e381ef083a36ec01390532485222e20c840f06cd1f6614882db0fb122067f78e5503523ef243ac87514b20f1c52a4875879a0f4c5ce46b3801e4bba322d1771e3a131c8b6463387861846192846689af052ca15448187ba4c1a23fc3d107b30cac23342958a8a4262009c95b1df215ac009829511b2111c308898511a625cc2748605107e47341088633090211fc84384d921210a561ec84d7052a26142cd8f2a852b004c44082950ba2135c32288410f3646f409483d92006165c4c08881052a17442fc88750d652206461887590ea135a359c8c3130a1acc40e87728d67230c359801290ff1fec43dc4252a4515d622b818307ba4e4a26bc87b07b218444c293dd0902135c2ba909889af0f649ee89810c22261443d897d07b24f744b586330b9a15b427f90b91b1236147ba84d712e521ee30883d927ba1672409c827102521d6a2083d8900b42b44a890968d67109444581f88c832014420448588420f1423143d992b61acc3088ef9284626142ef892107b210fca3085370e8a3b1436d8c3087b318444c289212846228445b8ec518621b6c70688a6860b5184a1a89ea8027004c4a740d381ae034a010c44f00410a6e7c68305228109ee228921681a741546b9401381a6004c3a4873f20824d72069c0130c22261499386bf0e92515445b93d50bbe3c0ca11930b1166226444e88cf113624ca012c77f0bfd004e4848611130a09ec2e8802501a6004c993829b10821e6c21581f70252400c242856b09c2229a14dc0d309c218444c28605052b15ac795428d8f362104a88427ba64e230a012c611002609ec012942312a509ee308801328462262012c611130a4c9c45d80d309c21904009889d0bfe21043cd9423116623dc215829880430f649c9401b8536006c146829104f2441200dc93f04f60a52009ced3118621d470d9399004a006c009802108663dcc3a49377098221fc454887b1de921fe43f905b110122a605b8ef490eb))) (q (q (ReplayFast.packedGroup 6 0x9e4030802b0066028c73284a92162424c9ce8ef305b60424369812b2195028e849930d005500ce015806104f200cc73284f92162424c0b3939d218e3bcc11980a30f5d00ce015806102e23bcc01981090ca6088486386cb219505c6015939d2125028e07c856701171b4c865402ba18600ac33d87ff011500ae861867b04f208ac12984af0956399484990bd011600f40158cfb00c61ebc7b280f90f79022e861822b04a63bcc04584af0956399484990bd006e00ac95c8e392762178421d852508d1022e77986510cf6018413c8d931b2e213c732802f0d2a03e40b8821f1eca0bf405280f500d63fec12d80a301151a563288694909f194433d827910e61a56427869490e703e47dc8b891ec913e633d827909f23d9443990c30ca233fc3ff884f1f723bca439c27910e6432c36890d0911b148436590c684430884955888c91cb4d7c2ab90bc91c3002c92648db887e535a46ac6590cae1cf2465c3e10e352326007800b034122fe08d8379035605e23ffc2910ffd22f65d08ac7179a2f2c52f94a9103a415245cc42524e522be1e380d2915b10943f887f3239a1e6c30381ad03ed22864568f1088930c6c22445c189da170244ec597241918f6225863c9137108445048958baa226a448c1eb1c41223e209923c86eb17641ba488d80a6376a177c8eb05dd221e2ec889c903f10e451247bf882a2952051c27901451bde68b881e840f115410346479aa238ea224c44508910be692f82f88c87104ca6a430787820c1a24bc3c11b4d116e2f68dcc806700cc685437b979e51aa123c657048d0a261d682888603113c33a4237867a1bda114c5cf1781089e1e3906884470f1ca6e40d3a4e21802011c2291f6a0bfc88b401f81a60c02001c003110d00661d783332765000e001843f0bc6007c46f86bf2955004621284470bd6547423281011b5d000e1118019012a008c001845b0022007c0658947117a24041948df0812b10f49484019846e000c0118227012a00641bd86430bd2037448788af121a52c422184968c87250447e88b9126a110c2e88ddc86f7246c06e896c8033089c00c801f06f603d47614227844e088c4654003803e000c3a484330bc64a6c46f43019ea23d841808f528c6b02e446445c1863a0374a3f44978ba2109493a8ddd09da23f222dc905117e52244b7441788520b5a011c01f0bb6008c21f940311bd0dee2e08496844b1464954405d88aa0eaa011c003280608dc0088023012a105c112837b02b201741f88ee51f7a223c05b80bb260d0896a0180950e8e176c00c801f08161d0c32182250022006411186d9012e4a3c15d888d11c20fd46a0441780061d1ca0182370bb6006400f84170c6a1cf422d86438c3a17d444a445b844a089c00c801f0d9e0c3c07a845a8c6b08dc001841706f61d1ca018635044a0064323801f0e0e23fc0798dc308b722fc2e087be86f7500c00882270032007c21c889106f5105ea0180950e8e176c32182250032007c20587430e82131420b845901e6234430e845b0c3d2346367831088b718246b54417882e006400f80f508b64db4a4a85f511fe21b2001c2370005232e21e82f08007089c111843305e2000a464c8b101b2374a0e7c1cf07e909fe73b827f1d4922de0e581d70ac5228e21285d703ed170605b80b911f116ee2dd85c0912713fc41543d787b63e52170d0451dde0b841eb8ede8eaf15fc38787308c7b05d453f4617884a3b122dac5831b490dde18d891286eb17cc2ca8616868b15fc2da43438b1654a20e2c0b703e503c62f1820080bb0d144918931078a224a001c0f100ba000c228844f08a618f400c80230c8e1c6448288d5123a0d0c0e2819b06330f9ca2441c5844a07141f283e711ca0c644514343863a221a18cc25502d240320e2c1c506320ddc80743198702386c87e41c5a23e386c80840f18006113c49d405d8006114c46a800308a2113c22982250032088c00f8929120a24ec48e87570632239402e83eb01e2221c06c831d1ed63dec7c083751e8a0d0c0e28f3e86330894111831904aa08b486947578006114448e8905058a24a4213844f12760ccc0f3845308820064011819b114605a445b88c901ae355c3ab48c988a22474227893b114605a4011801908a6066c1128feb05fe3d0a45bc44f1276228c0b480230032114c0cd8fec916b08b418c90e4916317ac6e442298d860a6c18183011efd000e4758011003e006411382290866000c20f48ab92be39fc13e90fc80bb0894111805c912b03cc6b548918022006400f81e90007032c001487781e643da3f2c6f9069d16d62f7816b1df10ea60f385f10751125e45580bb11690ea625f85b486d310a49904345868a0ecc1d78894868b22441dc8924812b089400880190452088c45883a90df202541b483a1068a22dc1b643d785ba3b8a1a2c34512510da61a283a90df222c4111836912510d1604a88b1044a004400c8229003e025c24b80f3116208a411283a9012a004400c8097092e0d1422a822706190d161119357068a234446480db122d0d167aa83451e9d025604a88b1234d0ea64588095264e236c1d4844f08ae11549ab840b07ae18f431a822504461f949a582bc8fcb08940088019003e025c10187e487af4d5c20583d70c6a089400880190c8e007c38391a7012e052c3f2c0cb0f7f3b8476188771dc5) (ReplayFast.packedGroup 6 0x4794452493b8be624c2479c479034e164c47949358166132a498c5db0e96186a48ec7971299242e485897e8f2f1e5c4b148f98e8e4a020fdc5f303f517b60ba8d3508ea15221bec8a512e224f44ac94a108ae25fc2f6847d08f211ec2be84b91012206441684db06fa1522407c49b249a18b4005848a8f2f1e5c3a3861f0e8e1e5c4078f0911f1203e270880f111123e647c8958901f235c4b88447101d1b1636285608def10ec8e380c708d2032437b480b8bb6202a47cc88911f22302487c489090e002c97a48f380fe39748458923213122ce2c3897a901f036c479480b8e8e186a2c3c58712b11e5e23e847b0ad6202c4bf890f11821e5c4bd85d3101e235c48e88a528c624ac37d85110e8e511490c88290d5602cc267480f8f2e243c460880b0bea25fc2d0946323ba5184a4d892b127a1c6c0ea83c70e1e452a3cbc90f11821774405897f12b215ac2cd88a5123a0f4c46b85f5111213c425c880f0f2e40d47098165025222cc10c490f92b2222447cc4f111f112e623c807f097123c60f48469040a4dfc28e480b8b3222942ca856b08f211ec4ac897b111201fc27885d3121e12e4460880b0e8e23c4a2249298c5e1312492c48724be199439e4923807a01a404b44c98992204c288491d8bde239423a867c91c3238424448f18d5623c248dd43908d1245e2ee843b238e000c234482b8df620aa487c47d0baa04d45d28ce4921b0fec183490b927a094e38d8252920b0c8c94a44cf902a133a47ec8fd11ad24063a692e291ff17d42ee861c91fb1ac446048f988f637a42eb8d1891e711e423d85f1248e0842478c811099123ae23c847b09b6036c44448e588fa11e40b5854891b31be432648d38bee5032462c3d3037e4f2c39848a1847a1a6416048998c920872446c59115051dfe2c894de8d5b18143bf86ac818b383438280c490e70cd4a14836f07b64ef242ec2c7081a0cec17992070082009a42dd181095e45aa428c33521fd1e9606d820d0f4a4ff2427c81d082d0e0e67c8f6f0705212621081331a5e07ca411c43f0bc64eaa3ffc3bb07820ed453947d98bb61d123decf2f11411eee2fa819304311ede30286030bd6160c5bd47af864649d23d6c43f29891e0e2eb885c8ecb14fc29d90128ec7009c0ac815f018e4fd23b0c43b04090976209920a80c3018412e92b48e6f404c80b853b20291cae3958737147a04ec5454737826604dc580472b95be29d409a8c628007000c6eb41638006058a37bc0031e551ac60018fac8d5f000c44c469f80061eb2009c00300251a760018d728d2b000c69246718006348a0c9c0030325060600181808ca3000c6874649800632ea311c0031189159e00186f68ac7000c4c2455b80062602299c00312f90656001819489f3000c4b9445b80061aba1cec00312d50e6e00189528563000c32440278006009a12dd31b0e81096625f845a825f04bc141828f1ed1095e2ee945e84a71c3c01542338bea23fc2cd86dd110508be05f8dc5122908862769274843f0f4c41c41fb8a0616542b1417188b24e1a0b3c23d1a2904ae0d981af1cb903a64fe80450a65028e372869f0dcd022e1ce839b083d016639b871080ab015c05080e880a753649ca404f9dfe0862024c33b28b900be0e690028057424c015802f218600ce023927c805f00ac9cf802b23b6433c39590bc805741bc02c802f1eca01248618fc5006a0a44019802b10a2495c67d88231de60b54021871c8057399486182910056013c851402b8056212482c404f895e234a019c02b20b2430c148803d009e495c4288849214600cc84182a91bb1013e1488cfb10463ffc779402fa4b2412401590590092430c1488fc5006a00bc17e830321960154863852124ae21440298e650206013a029c04921864a9c8418053006719c49e184ab0065013e02490c324b241241488fc5006a14843db92f7005641640278855185612dc7fd88e52145015692c90490056416402490c31f8a00d4017830321961a2417e82910cc24dbc77980ff19f61edc97b848b001600f413892411cca0b0442a83951ff500be0178e6502060154863936f0fb23bca02ac2910a420b743b2402f8fb200bc7794053a602428a017c03d0056416498f81fb0cca00ba024cfc500a63d94837805521464d34732802d02064d2482c802b050641240249253274a01cc2878ffb0352046c12b885521061d8c158878326c648ba02ad06f1f8a4e74779808b20b2496402a9048811700ac02c405380a6016692c904880a73f14029905920de4e749c88ef32146015616d803526523994147810900aa27a41559083045e06ec0da90bd26223f12029c02b20dd00be0179082806742f497d802f8e5a433a015c02f1cca00ac8519093269a430c328937302ce432c86382dd0d3a00cc7b28b890f76215c3584033805e399401590a3212600f446c8370805f424c029802b214609e401990c3005e159c5c490cb27823d92017c02f0f76495c67d85211de64dbc8634033805e014c13c803300b23d9417f804f0ec61d8492b80f90a420964863862326de4ccc779405980564e4485140338056428c01993911ec900ce02c90bd096600cc8584059820600ac851865b0d0200bc13c885b24d23f147fd885503521d8c2ad9257111a432a019c02b21464e447b28279269a4e7487b8ef305b6022c02c812a8057)) (q (ReplayFast.packedGroup 6 0x2d1248fc43b0bd9242e21693ee91af0b1418e82e6919b01fc9d148bf96fa3d9c06c80db188d22de21b85ec9167111462848a5858e10ec22c81eb1a2e358c70f855b1b8e372a224c0bb0891227e19481a0912f22a466b487f86463142431c4ed034120a64148b1a906729b4015482f8bd22a6a414ccd72912307a3f0c32117951eee2768cd68f2f17a466b478f87723572008c8a7002203fc08694928ecf0ca44f2462986ba167c8324627a8a609b40389008860b17d44058747060917b62ee898908d200fc22b87bb014a43aa2b7c56310b9152622783df277d151e2f192a2899f1a8c04f44b98fc249ea23ec13720b511ee2cf90be88f30b6c82541a187a61dfa091c12303410df61e980d2834301c40d043798ab60c4a133c3bb01a50796223831b298649e2074c24927b203a202cc55b0051001e3a68aca800b0df44148007116600144a6897b123e24ac25c837d0ba211f42da87970a92210409483ad0776209449e856f0a21001e1be800700b212e4002894d084a0df42e881e508fa11ec7ba86010a92212c20383d307761fec49d88a480b320a41be402190fe212a002c021000a235c48c897f105e12e41be85d103ca11f423c847b0aee242c7ba94971b763602010c02109720df4452805912f604d4414879680b30df441484b906fa23b44958e0d099e258a010c89706f900161be85eb09721744010800500b220cc300840707fe20fc42090d9239a1e6c0fb812904ce165c4528cf924f606ac495893d0a921c147f9894c84cf12e41be85d100b23624419405986fa001e2c68958800b12e41be85d100b200141ff800680b312e41be85d1080e001e4598832800b22cc010837d0bd612e42e8826708f220cc3008d1d21b221043cd81f903ee36246c085510aaa15342d285391b2e01646bc84791b02001c00281a7116e339c07e837902f20e049808d7086f311e46c086290c4e1e3497588630ece1c4442a8373070209dc99d8d7080b300143138379117e1e3c02c4021913e00842a3456f8df221422a3c37d119a25342b7897e80430df42f5889f097217444668833080e43640b28601107e20b423e847912fe17b42a3870912f624f448f80211255227e25c837d0ba2249c44f883304ce168c6c4489f86fa16442bb889e924f0df42f584b90ba225044a38945124e15242c68954924f0eec1e38937103e249a4a3c94106fa17ac2bb85ed09721744419840707fe53f442587fb1277253449e9261127525061be85eb12fe15dc2f68907127924ee40f892a920f10cc640482f905e0df2267c4b906fa174423d86ab0d7e241c05f8915099e1e7a48fc4b908fa20aa48ec5091b41246e222932491fb04cc1e691f08973099c25c898291e702cc09480f091cb024c6f58091004d188e0fe8155106a000c311806f11a5236629f9168918347d400c44b98972230232cc4212a4512e647288d90971195e32c865711b523ae101840b2921239625c9441112f16442c6889691b3160c4bd48cd8aee2332417c5e7105d23362c18974906b17dc28185e103d2085c6de935303291e5e23e85cd1d9e369217dc5030bc21c14706815705f6350a25cc26713061e5c25c88c108fa11ec41a888911ae079c2f58f7528c236249cf8d7c911317dc7918453243251840018218906b253446088350bc622241e98940906b20d4444c8290a9120d61e3892a897312e44bf483388fa11ec0f385eb1ee920be2f48968905317a44b848138a16063c0a293848a2717a426d44b9918212e4a20881306fa25eca30812908fa144c4148815243202cc4b8882112c5204e133881312f2174c4b048138b9a173c4ae45ed88fa11e42f6480988b2192410a456f92f6179c23e85cd0b6a15bc2a488410e46529225cc8a5097223022a4c47d08f61804409883f07fe0ff43f544b98a9205ac25c897b11ae05b40b2893d271610fca30862300de2022409c47d08f6034c20284071ee9202623c90870a4a42622a4c37d0bce11e423e85491062210c30087978b9e258a2f2c39d2661161e2f18d5301e2011c8ed848d0cc2236a25cc4b9118115be23e84790a8e20d485c44c984aa0a9a25cc47d0bc610fc1be85e70b9a246c412929286fb260c133c4c904ce12e448e837d118217744c692fd016604a44b1847d08f6204a264c58706f9099e49d82670bde13242b785e502d622922f2c91d04ce13242f7856f02ea515c49e456f86fa175448e847d08f21524417882511b113262b8837c84cf0df426488cd0ae2099a264c37d0ade235c133c4b9123a0df423c847b1576548406b816504ce25c225cc95912e2138c4b1437d8f2e25342f2897b11820df425c859b114a1d2c32692810a4e148c49581331f7d12e63a5861e86fb2564264897f0bb20df4452859b0af61d2ca2b8a290e3624f446b89710e1e05d48e0876d20590df61be895911e622221bec4c9034e138430484b910122064444890b06e60df44b888eb11ad12e64ac84c912fe15f427084b91111179649d897b0e960d6c21885dd03e211e423d95330c36187c47e88a512b21794270857d11ca25c4419875b09b603949f7891e927725fc264c93b0b2a25ec4a389630be6176c26484e10c39251e3a5891c9027174c265c4cb1026144a264c5d3123a24ec2b5847d08f627ec32686ab0df2132246cc8d90a2123ae2f888ea92771e5c49d894c9283) (q (ReplayFast.packedGroup 6 0x1bf42e4868b0e320e6c6b484c30f452a0e4a885c894ff22a4654485b90b63a7a0cac4f509da13cc65a40c98192065253ad3012782485a536c03901e1007600e850b27ad135e1f4841b09ad29562c18ccc92fb2f144be83d110961fec1ec476b86561daa3d7c4210f5d2616425897f8ff653fa4b4c0c712d1145e2c18ca482e71afc903411f83d205cc2f5811f0a2e25fc5e787b7100e50bc30080d91086212c2ae87fb130a0f4c23381030cc6070a4c2ca6f23d22a041dd83d90c7e297a4bfc44712fe173c54c85911a02331a4bfc4470bd654944bf860110961feca7f8c7092ff54944b6c5911539201e2c185911545145e21d82030f6e51a428b47b78b9a25fa28bc43b040605cc08f84470bd6549466a8c710b060d4621088ae823f05cc2f581e9194613cc2e78603107e473440c88b118760b1c28b8a8724f6164463f91e908aa317c08f83cd06a20fdc9a384990d86035c26e8ca88a2f05cc2f58ca30b9e13cc301883f239a22c461d8841104a07a428b91e918fe351465445178876080c65685831946173c62f86fb28c204a428b477f86764e1a08fc1e928c2047c9ca41738f6e05cc5b18a5316e60f4c2c884f30efe1814191832b10962d2459787fb100e18fc5a94807858e0f4c21d81e908421214912844116b61afc9a3926302ce156a31fc23901290d4621d85e108d241e42938a2882e71edc2fb8351002605cc70b89e528c2486409480b3018e065410b80d70c7e0f4c4be8843109615743fd8e1308ce0c8c620463f95322a8c53784f30b06201a0b9c7b700260d44a50863f29420fc400985f707a6164483c86bf28c24864a5388db12e2031c0b989e5130918fe54c8aa3150229ec2798583075e10846894013a94217dc21d81e90a0617845e7814710a625b468184690ec6004c03785c90ad2131431f86370e3128f62798a9094531afc46d4351a9421edc2fc8a87194631fc27983c106a232b45e783f1144b13ec83b4351950e164465184f30c0a210c3ac855d10821f6ca5085f706a2317c4098e1713d21afca56884c86a32a1c63f83c106820ccc09b86fb07e22b4c0e1873506a22ecc03c869104560b024f4c415200a256a4f2c5f708b2474c10c818f0c91261607a8216930713b42798c9c9303160c5af495f8b9a173c5b647b78876080c4af8b6316e62dec27985cf0f6e210442587db0ff65184a34812916a60f1c210943a92bf17dca48946912bd25f64be85e9115216d44bfc5cf199925f66638cd509e654b24afc4150876080c4af497b80d215924b6c8531069257e21d81eb0d7e178c90c88db237e0bcc0638667098a4fda26bc43b09ad18d64bc80b108661afc39f895f0c6a481c83d8337012918d651a897b12be0d3458d8ccf16fa31445e583210c69257e4bd80b12546177c4bc86bf069a257c2198a3508de4b8c20a82f304722c6c4be84f312d925f66428c690fc233224b6c96d0f6d25ee058930b12f31d24058496d90821e6c20b8c76869b02c43a48f7312da0d324bad41307e525ce1358310871f0e3c931855b061d098e13182ba92e3005c005815e822322c406c8110823f047c9c3496f86ba337a4b6c5e30162488c97e845303d210cc3a492a3278e1eb471c8471014e402420f838b1f211bde1ae90a6816302c451a94030dee24ec06887471de91bde0589403146a32c44b686f680bb09ac02e496d8e8e500c784830528c21eb44b5c1c926d9258e1e281331c0925861e3883726d21e6c200946e924f1bec39a48bf81b641a2453c45905dd048e091830c816302c466f489793d6236c36688229053470c6f4434d917e28d20a4c583183102c61a68cb1146a225c4148897146a05240588ccf19ae258c5be40b1887e080c3288cd7183e52e445389370162249a0a4c149087e080c4598cd7183e52e445389278bd2108c9394897946a258466785cf19ae225ca92884b16fa1feca34804f18ee22cca7f48a78b9a173c664487f81a21eee49d8ef4869b28d4658834d154a333c60f84f3113d0d366588a35087a1afc1a6896b0f76481c05988a68f7728d43dd887f124d25ae35f843d03d625ac04a82c7240e1164020841f257e033410a888f1aa125ae4b58a34869b1eec35f843d03d2236c5528ccf19ae1be42e788a903420f4ca92884110fe2df43ed8095058e229422c822b18ee107c210834c914f2c6c4538b7c92d7333c58d891b18a125a6064802692c3257c6678b1b1bd21e6c4208896924f249c4af89612a3a36e45b7496195b2258455949638b9e54924b0c0d9292500260bc92eb001111f62c5847c92bf17442e78b0892bb1bec09b93b292b30fac8f140b18162307a3b3c455289505263b381488fc30ccc1da93688dc31f84628417b89f61b820a4cbd906462ff2058c3291961013e22c82c70876052402788090c92060405891d2809f05ec09f804e90ff21fc6584955a3ea4eca4a9c42903f118d62798634929b4ae495d4947881636fa472c69911ca52ca0a4c43b029125168298d5a92830b1c36a86db1b0e0bcc316824e917f03dc45f493d8b1a30fa49dc93b017602e4568493b981a02dc584475f8bd61d7c458492b8782405a37bc6f7183e0ca44958c4c926f110c648492b8fe22df48e68d4919ad1bde2238b7c80ab177437b4005800a0152315c0050c55002600280088e9f00143a74751800a1d42493c447088a) (ReplayFast.packedGroup 6 0x2d7691c82f6967f06bc7224ae1858e10bca0a92208347068c7228e550372397254dc2c723d6026401d8e40952f436c6b58a4fa5723552051c6e501461b2250eca6f01b203745274a0b81b6312a4c1c4b71d31227624884da823f164454340d581ca1ec2008c0d5132a00445118011023e260c64b889c93772a6c5d9489d8c0a21044088afb0b0b328c4de8ca884cf177c44e4245848a16145ae424581b6037459f401184ce004406a811f086a05cc04a8239048a1afc4ca82c72572338c95f91e914d211045704267823e0044a8380d5143a15ac35f89bb143a15ac08f801104cd26eea758a0b0c022a5c42589dd0ff60f4423389bb063e534c21289a4952f10d411c83db152d282ea7595071415099ea5094f904cd282e505860093eb110c22289f4974b16345154ae197a2099a50ec0d5132a17e427d801117a2532c8534267aa0e26d45188a19084a17a41334a0b90961fec5054a15886a34e2505c9b510f628622b3c5030abe01cc97f401181aa265400844658bf213ec0ca90b2830b164454c40118ace035421a8465030a1744008809502e61afc11c80b319c647a45048b5529e528262218b5a92fb16b42da456788ca06142e88011084a159c4d78b488acf174400887f30f3637a45b94465830a174406a843508ca22a4420879b299e02cc0b98185084a174423288a910961fec4d788410f3637a4622446583d6035421a811f08ca0b1c22c8d171ac6156c1898dc10d6e159c4be4465830a109450284650fe61e6c6f48cc6940b1114625446588ca0c8c6254945999a04d454c4185830a047ca5d9525156e047c06a843503d62514163845913ef345c6b1855b062627ce35f8dc0928b061408f94bb1152212c3fd80d5128a119c1918adc928b10d41d689f31886115c4a28d6893e70eec57849cf8b9a2c3a4dfc583161d136e2f484bf09ca136a4d8c583136126f605c8820935f0c8ca9849ad89da31c24d3c58301a525fe2c18b1889bb1b0c26e4185823e2c4a06ac11f0bf20614a83897f1436281c4d58a1d085213a42f48603107e21048e6879b03f248ac0598a1f087a03544e0817313ed25fe0c294cb023e0614a83897f0bd6111c301884b0ff653fca8385eb0c06212c3fd949301ae111c1048a09134e282c2c68ba5084a039406989bf13e60f441638499139d25fe0c289c9135a047c0c2897f0bf2035408f8bd10c0a2104425879b0ff648aca508a14935b047c0c2897f141226f42c6860510961fec43d94a1140925fea8389a7133e26b44d78421078e16342f480d3088654020c2c11f030a25fc27684f5192a2d9c3d18afe92ff047c4bf8ae10bd610f457d85d10c0620fc42091cd0f3622c45fe842903f202cc0b98c3a97fb25fc62f4ae192fe06145b1497f823e2ff422387a3181a1814680884b12fe2b82606c7a3088e163457f8adf1a92473ca7f4bfd823e061421e8ab70ba210945fe86051082212c3cd87fb03f202cc0b98b5324c211145a44bfd8b1a2da257ac58d16cd1e8e2e880108e2317442e68af48b0b03646194185832a161408f85f901ab07ac35f85df087a1d143888597030a03543d1491b882a35622c2c195023e161464b860510821e6c6568c5f24562bea2c2c11f17fa161406ac43d08b202540b9891b01a9266e19583231735161608f899b0b092ff62fc871189f61c425ecd3a505e91b160c285f70d8a4b92388d4a10e2105c61638170974b53fc43d89a69237010495f40858bf216940424585a976161448d8ba50c0a180427985ad10562c325e5cca318be105c57d4ba590961fec420879b0b0a246c9158ba515b9266e2c6899a92372b94636891b184d2e9622294fe942b287c4d8887b14292c26843908d095e395a506c03d008e076a4cdcc9b188232e448d8b048b0b333458c8cad1236313a042c15d0b0a3f0404289b1133604cc50649f793ee49e450e49bf942228144df8993888e53fa4c8c9911325217e1e9943c8fff10ec23447b18bd6520a0bfc18902fe2c22388c40507e241da35cc6b92752236a374c6a5097b02b42624405897a1ffc20244bd8ffe12f20ccc1990322009a337c3f12109140611c884c897b0f4c1e38a70880b29f41e68c54825b0f045d1411f823e288c3d88a2f087628a4096859104062672096c2fb141e0f1c21085cf025a53ac4e4844701a504b617d8a0f0df2140c28785e303d214e42fb82030b92267425e8a31078e10842e785e929a2034c42088430802101420384430fb61d641a787e90e621cd409686e90a0219bc42f87108f63047c5e887b0968b0f4418f84668f6328a437c811f146628bc2e78a2303d228c42f494d1107e210c42591cd0eb21fec5a289c9088e49e4a7f8a03141e47a450c87b10776267439a84d716bf27743498a2a968b047c51885e9145e173ca68884b0ff6288c2fb8b45133a51a4a488a0f088253fa5a2ca310bd228bc2e794d110961fec42087db14460f4c5a294db141d2d165178a3109ca288c0d083d3097e17a42e785e303d21afc4528a03088a0c7c06989dd07fe0ff411c8e011eea213406384fd05964f5a584c96924312c0681d899695b317a45184ad18b724c1255dc583143d271e2c189c695670cd41d54a9b86560c8461d4a919952037461d42f98caa0be2545d16f2a2a457a064c0c70191226622c889891a70ee41e28c588f4717dc28193c911a6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2ada496c92d14dd30fe54e8b770b2217aca878601191a21042278f030f3648b46388cf91625306697689b5017e27c2496cc1915ba3c0c4968c2698671a9c20f4c2b8bd22b8260ccc2f2a1e2d22606d1cd14de2a7493c8a528c8306ac320408597fa0212176c04705d925761e9895c90930f14424478386521e0a062c439018922b62e888ac95c3173ca68412f8bce2b8207dc12f01f523f621488fc976b15b485c40618cf60182504c447141105ce21e81728c6b004c31a4b6780c6026a594c2c709310f5e22a83d695c317347c949e1888e27823abc3c10ead1e1601a87848d5f10d43574ad78bde4f8254bc5d10bfd1c0e21e8702952711142238b4894db111450140118846004453542cb94da331c53682cb09d232e2536c2cb09de139465e49f5988a06140728d1c9333108c1be497b884a0df62c8837c92830654a654921888a3112478c5d1084a034a445c43908b61d021c6ca49122a29aa165c88b071a111c1658a6f0ec6108c0088bdc918b17442e78ad6871b0b2c1c68b4891170b2c61d46958bd22dda17dc425237a06aca6942cb91e21a5422282cb0b9e17443db8b0d0ec60bec2108c6c8d6f222c37c812911890b2e34a88f1071a0b2c2f4860300261ada165c44516ee06842c88763063e0c6ca8790d908422f1460b8c8d02ca0b2c63846959242173c651439b8d2a0e6c36688da924324841c694790c0620fc8e69279195124861c68b6291e323c41c3c5cf15310b2e35f83350a0208e41ed841505960e1c1d2871508b523c6543838d14a6524c0728a9c81ab113406a4377888a292454c837714d523a62e785cd1525213630288410f36328c3fec91518011f4621287638b220f4ca844719863e349a35bc84b0ff61adc344c4450d111ade4f8832309e91a2618d8c4c8cd702ec18e8114871b52841c6456f8846437227ac1a114d50e36009838d2996288ca5e89f509ea17a42b785cf145d15be93a86030846212c698898a89eb06844cc438d832a004c1c684c3a9c611b6a728c3a871b0e34235c11f15223004a388ca2871b0e342e7846583422a621c6d4f9071a17a445492751096108c3fd8a6b23762fd21c6c1a115390b4626182d0871319c4078435582123952022c251008a010407842f7806e29b2121c2430cd600f415d4029858e00a2175c0010ade1072042ca0313920394518401380224acc0088355010a41040098011010a0d5421784c10a8e28cc50789b50fc22862042c355002210bc971809f082a02148f986bf05d60bda042c0110026151c04243558e92004219fc29721c90cde92c88e905e50a7614e828322290cb614e828f21f50a6e758902703523f92011c02305350bae35f873f066e2132009c01308c90a8e28185df0b9109ee1758564849f1c6499e8d60831f1a64158404d8e3e46ba014c26908da379420f4013802600a400888e7009900a600880130ee20134a27891908a20b1c217945b031e3c5494e8ae1005223c419f8631049e1b34179418f885e516ca2782c708a248d47838a690d1238dc005894121b50136008801308a20b1c2178771009a484ca5091c907be063c78a8ae1071a0e3c014802b0d7a1b543688363032a1d8a0c7cf07071223c202cc26b08d5013600880130ee21144163842f2426063c0ca804d06aa358c68b805924b901369098451058e0bf4217845d05aa0fcc13b84f5253a107c3e893e500561adc151827b0d9a1b5434f90631fea4144026832d07024b5a35bc2c724ba3454366802889eb0b1c21792351e0e1b3415182f2831f004c00892130ee21144163842f1e4627940c791cb114a0d546e08d6323ce345c92e86cd0d6e1b5c36d82b1008609ec3478b09032a53bc5dd418f8bee114410c818f1e461ff490982c7085e0fcc34f86cd04f6065427a48f188a20b1c9c347d180d648fa3b8c001018215be3558ce289eb0b1c1518d150db623a4844446d867a09ac2b742819ace15a2088c0dd1651004e2fc84fb0022044407b84530bee004c236877084f302b435041118bf213ec00880130fa2027448c8079085e32046b58d4b016609e427684f5100e2d9c61e8321022109e66b590631eb6414417f8b9b050209e41429077207e42a41f39230900f13b427a8bb48a5f3e3c88d81031d1911b67c589190139004e0088013085e11b422980f70bf2065427d852e8fa317e43dcc4fb21b514be5fe8f5a88d71c541d342eb8a121c6211bc50305d608dc04b42eda5f2476c3a242eb807a00e4297423780ca01a4a0642318b22294a0a3c509028d064698093db074d01260c88048828f1c4c11b40138bf213ec0088013046211ac1f5814700220f941f582eb0b6e0bb23b1d0af21510bb66b590db006e025c00b8a97032a4bf4490908885d7004486d83eb055209dc217845d05aa35ac86d8037012e01a454b81950bc223c4831909720a21ee48564231802600441f585f90b49004e2fc84fb002211ac1f58013028f0b4c07b85f7200a36fc04b8d648027004c00883eb152d004e008842f03d211ac1f283eb0bf2201c2f08853028e004c23482050ec6031c27d801107ca0f7c217897b27ca1f4420f82eb05da03dc26290db0ab20aa415a8885032a418c81f90ab0ca63d6c84b905121520bfc118480780220fac2fc819509f6201c853497b81ee436c45d897a97fb2ff4505c0d914152ff65bb80dd1691) (ReplayFast.packedGroup 6 0x313a173cb49083a47a2153c60110961fec42187590aba0cd421a84450e3225ec55b8ac708ae310c11c83db0d6e33c2146c335163606cc5be828d11223142146c28d09ca335a146c4450fa109662e782590bce15e430088410f36283ca5489b484b3173c63b8b1b19f21e6c4208c2b19ad06fe2e7844502f6179c2bc860110961fec242897b15c905ee63b83691635021e1e783d880f71064207836a804b173c008828d016215e4a4f8a2309e617fc42187590aba21143bd88410f3620fc41687df037e30043fe8d11176600940bd82fd04b231fc0b6870f07821d5c81a81c1054e1ccc327807b010d096619a83db07ae20ec6d8870902ca3874656417b851a288c27981bf08da11aa012c28d037e300462f8427144613cc2e78011016215e4a4f85ff10821e6c3fe88430eb2209440885f9079a00941e68a23017632a426686ab11b61be470c8735195a1a4438086fd0ab605ea012c4f30b9e15e42ff88450ef6300468880bb10821e6c3fe88430eb21f2c4a58c3b08da0b1401282e70d56236c37c87310e6a1c34385862a837f173c008828d016215e4a4f8a2309e617fc42088250f361afc0df8995195a13fc12c88db0df2144212ccafb298222520dfc6bf0b9e15e4a4f84f30bfe210c3ac855d108220443cd883f103247345e58c5f11b61be41e687570e6231fc385882119522a4425f825909b619e40df8129126a03c2410c43b240e031c16382f308aa1d8c0148b6319fa0c3223dd28108f5204e19a83db1aee064c41d4763858e115c21d81e9240e0bcc0638029083e0c34077885c8d5b15e400885f928c2499427d90a68c83168c85f428d851a0044320834c8ce31c3c5d4428d802219c43b180d1183213cc409828d16362b542bc86ad158e1d248f9428d851a245444a928d1839204e27985f910262c6c56a85790d5a22f4219874908de2bc438d870f1e75204e2e7828d19291d8e31a8579002217e43a492b308f519c62e78011136a28d482a88410f3624544f88011146a26d482a8841104a1d24959873f14661be483346418af217e42a0c7492a1a27aa27ec25316b513d6a5392cd28c111960b6816b16b50ffe2a087ea87fb3dcc57d438f8bce1e5a127c443191108fe2e680d2841b111c5b94011802608340088a2f182225041948464843b108c2108be2841b2b840088ca2836710942e885eb088e06cc30080d30c8243620c2d07b0ee2114441f8841239a1f2c93d8c891e064e341c78c6d17820b0c2138327045a0b9208fca63132e521c51f40118022047c0c2820d13ca08744ce9489294e292210ec11f153908360098a6a823f250408f820d113e047c4b6801317ea0ee4221884d087e178c1068011030a13d42c88763065618141ff83fd08422e4c41f884110862fac408855d103216442fb81eb0b9e305c2f484bf0fd613f42e4821d02ca07040848820843b204c2fb8459043a226444480ed0ce208fc0a9868d049d22262fb821d0ad2035c44e420d823e004c4b689f11432108c106484d823e004c4b688ec823f25044268013002222246008a23023e181442088110176208465446cd8d9a1a72426c013030a3dcc42646718dd219c4262496da9420042476c96d084623b24b6cad517ea1094106484d95f6164442648ed8b221d8c3028443193908362218762802300441068a528cc319843329512915b0ca4211911c8023061457085eb041a2a1c4b68011088e20fc42591cd0ff6181c10894d32a46059406b83ad07a22a049338a5e86970f9483d42bd8d8e357a118c15d1da1087e12f82bc841b08c4009820d15c227242798b3d113e2d8a106c0130b9e2b8410684f306950836570883f239a17ac93d821f03d2004c2e781850bc610fc90c88df014e0d2c106887318fe227c5fa487388aa4ac2106c84b0ff6173c4568c5f023e30041e6820d19510d2e2f58a2313e2111c4cc420d884e02ec2f588450ef6210440887db107e47342e78d0101b613342009481041a044c16e81a906950bee4cf80bf1371087e10f82318c7617aca7584f30461087e00988410f36311c42587fb10821e6c41f91cd002621cc223860705f626d410f8ad490e72b84420879b00261ff2437c5cf152e23b2118c2310c0919c6167830e88b7097c4378498871307a421f8455066a107c16693150bc609ac134869d08b60e2433886bb10e522b622384850bd626645f541b3884a332445694d30f3206cc7c64cc9a37a109445681b929a532ee2ef87028ffb1ff457d4cb790ea0f2496c4cb58daa0c4264ec8410f3631a2570cf73030925b62e7860115c225b231dc5cf0c75325667c891517d530fe67c8c58952f13945bb481d903a2a5a4fac5e9182d23360b483c11b5914de48a80bf1a3d00962c7802511990b2e2e88b0c830b14dc62282cb0a6e061494189f4830b1d242e881850f6e2c34a9990be93eb14dc6638b73089a27d2619c0e5198d2aae05d8aaa925b17a440e8ae091db1a5430145a59866131229bcecb0596169427787490bf214dc94187490b9e2c145478b692a1e17ac64188ed1e0631922d2c2cb0e9216942fc85368b4b24b4165860510821e6c41f91cd0e92173c2fc9283217e16949598c4724f230fa496c2cb0e9217e449685378bc627ac97e8537217d24b616587490b9e4a0c4964c6995e224545fa4c63962649e455b4c4d879a259a623cb3d122a)) (q (ReplayFast.packedGroup 6 0x178ca23804488eb0f742808239142a0c5618a82c9004d084e2a5847504251c6636294948e1b1be4381470b8fb61fcc2b743fb87f649e235bc6bb0e0d18ae212862a89931c3c1df81750a961f8c26446ad88524ab2343c42924a21bec83541dd8b3a0772013c141029e009a33cc3e324cd193e1dd88ee8b8f0f445cf436f8bb6171a117caa7280608bc1b78aa68c77034431d436f8bfe0dbc54c463b8e9a3bd21b7c64f06de18ea327c2090c76263454e80850166193c5358a6f133a139c2f88441063a54aa327c74d245918ee4fd8a6b14de267452486ab08560b1418e8536876f18ec1db92548c77295c1e18a708a63176429844d98d260204718422f954e500c553822f09b22a62319c40f20c1136626c8a868c2f3c54a8f44d994d6108c32787470bb6267405d83290c66034452486790c2e294c31d87831e22035c02d82bd153a366c78b924b09b23c3a319c32908461d1c453944514a61ad4223863307721a1c22f4633888e1d1c343883907760f1c5408a7b07ae1c5431946878fe247346f18a9c8c9f29ac32780b08cef1bfc27c464f933a02ec19486771bd9185e48a879f0f9e108c52f83b91226100c73a86170d5608b43274679949226742238df3153919de19480bb114e294c22385ef0c7654ac06d8a9c8c77139c54e437789f21d0a182c683062108be5538a9914de2a1c182863b060a1d1c2ed8a4906ee08bc1e386ab0c9f489c53d43058c9e17d42ee81e90e8e3c2418293c724321eb40548553042d193e535899d0e8e02eca2286ab28ce30343e4463b86fa262c5328a3b064620a2319c5db111518ae91583c326c1185e05f8d33122918461f882c08bff1d2c9ff45798056481485d87252181150621e87451c1a0d8a1acc35906c5059e21e86c102cd14462f9923289bb0b1c22a877e88ef53b476688fa883b1a1c980831087730f4452f439d90ea0f2c96c437d86fa02ec05c8a3a86fb261c05f898a86df1ac4529436b90a60e74a0c8026849f0ee467c41b382da05ac5ab4185a9b238e40ce408789da1e92012c0250366021c3db81850586328c0088ccf179e31b412787f90fde25049fe4185804a06cc04387b70022333c2bc85a90bf22dcc0b582e5030a3222172c44b0e1e11da0c2cccf018a31b444d85411945021e0088025199e06cc1be883f109647343ef87fb030a328c33e8b73049e31b41e9836b08ce3224517808706520c8c5e08c111c223112127c3c5090a119c490824f04b230441948a2e830b06cc2f1874928aa1aec355843f004a151c6088011199e0df42bc85e7058628bc5b99473030a3112161c749271d06ce01282cb004a2c340088025083a10940d98ccf06fa2104425879b0f961fec8de8cf91c1e04a45b98c6d128a322421c8e0d132a1c1419a8c430d563044428836f05860f6c11582e5064a2f0220ec02505961072236c6ab11ad11ae50980b717dd1076012841d08d6328c00885f90af211b223dc2cd004d11b63a4847a88d70df4420879b161a33e4636441d8022009466743fba39e15ba1fcc3c512cd0ee60998d9e86fb179c86a436b88862434a9142a780fa36aa0dfc3f905ad031619a81571a8636c41ed80c481ab139406a417b879a281a012c011004a11740df84f3016219dc41f884b0fbe1fec153817b07a6119c1948bf508862434912417b854e05ec1b5837d086e07a42f188df07370b34439437d804a0f4c01281bf0022117405884f30cee212c3fd82a7060e0dac04388410fb605ec2338463065210045c98beb12ba0df460e436b854e00940df84f329c60682153c025002211740df80b109e605ec2f186ad0e0506fe0128011037e0a9a183c42308422faa153c5cf06d611740588a190bce15e41dc860101a620fc1fd87df060d06fe0bd80250b9e00440df82a7086e0e6c51a85e70af2180441f884b239a1fec33e89c913e2310c166881313ba0f3c308439b837e173c1cd85e70af2180442587fb13e21a24501439b8b9e307c459879713310a9e008802502f606fc2e78a350bce15e4300884110961f6c3fd82a71406283c4f88633090a2774200895d14660df63d682e784be10fc24c8311057a0b3c1cd42a7888a1a242428bea851b2cf43448b48837f173c21d8a350bce15e4300883f1082212c8e688250ff619f40df89c9179e28cc14689dd0e322294501428d866a0f6c11c83671b1e33c20dfca350b9e179c2bc8601107e473433e81bf1392096635f8762837f28d42e785e70af2180442587fb141e29b4242417b804a11742e7801104b213cc05886771082212c3cd87fb1bd2021c563828d037e05ec173863f15b90a3660c80d126ba2b520dfc45d016213cc33b88410f3637a442587fb010e2b1c2e78ad7107e20642bc85e7051a2b7415381be851b2ca49a38b1301ae137212cc9b5004a004412c828d0b9e179c2bc860110821e6c48a89f0851b2c6c60f8797122a1e6c420863a84b3173c12c828d0bce26d44bd836b88862862173c5e70af2180441f87df088a0b9c1fd8425060e2bc2173c44506f90a362e7817b163624dc64883b90c2e265466d417b91a605ec2f385790c0221043cd828d088630fc578428d8c02212c3fd848501a61094572417b926e05ea12cc5cf04b20cd414685e70af2180441f8841239a1e6c33e82a705ce2adc4488adc85cf0cd421281f9053202cc1738891132a) (ReplayFast.packedGroup 6 0x47c2e78603107e0ffc54e4123858e27ca065c4390682038401288c50e9214dc2f3853908b2474c10a85b7024623246a888910196047c1be8eeb0db61a7470682bd0b210ffe40c85e701a2047c1be84bf09b6341468483fe88f711ec53448c59602231451e469d8db61b5434e82cf859e0c4a462c4ed160121fe813915703563f92403c42b0ba207da1edc3db24cd16461fa85908def17e42cf86f68bf745e42a2901a8b2323246d981238832048a216c5f9100e4e0c4ea427b84f615821a5c42d069514de0088590870f10ac29b42d9943a0b62172cd3502ea473441f93fd29fa16a42fd82e480ef2d0c03b40e182620024012812f14a615dc1c3947313390026004831901c11d7e43f8a3481c303842c8c0251549145ea45891481c3002418c80108013002405840d5804a2a52004c0e10a2e04c40088591001218d413385cf01aa235c09c91930b06304a2c8c0e1026200240088267297629542268c331a39145e00882670262038464f8c9711890a36279875e81c304bc09880e10022099c004895f051a145c35f84450b21145e222888d0b060c6c5b6942715610a3600882670012257c22286950c02212c3fd828d0d7e145a47dc58313d923b62c18c1c91af17ac300884b0ff61a24a1788d381ca305a462c44d117b34740728ca8911b160c59b45918d2a145e55b8b7b0b6a10942c1884b01a61fec1e883bb051a2cbc23a8b5a83f317442e68ab0827326fc13385911481038e44682670a2d03860978b62801351a40084005884a174422385eb0b0616d4002942f01a6436442080e301c20eec3cd800903f102d622385d10bd6160c2da942f11e24364420805707761e6c05a41319166309a002c5d1088e17ac41f8841239a1e6c3038211237a533c09c8131000922ce2248319089222f44698267116522f60978b49089222f4a3488c4917b30ec22385eb0892180442587fb28d2235c47686bf185e11d445e48ed8bd61804420879b15ba2f7448a8c44917b2b7445e8b9a91af21ec56e40b5885653dc05a800983ee00c400448d38aee24f245ec3d111e122e60ba82e49167160c627423f884608fa44fc1751d91095607b80851ea504be0978255113e309c6868c3a913f112412ad28304a9227638d802b0e1e316244dcd8b1ac9095612a812f18bd2266a448c70912b0b4ca8f488b80da523a2c2d0431ef9095612a812f1a1a161243ac70f143117062f38577291a1e822c2ca230b8221d431a85d129fa210440885848b83170443a488997da160ca4645c19802170465448759a1a51a457d484d804a2922313c70f191909560978025150e114c8e585f914be4724540862704aa0044552871b0aee1c3c2d19112908b1c6c0158c2f0e1e3142417c91514cd20b62bb858316291e8660f870f17e917a62f48b128c53179c41741a189de2bfa097c12f184e04bc501812f034218d422494690d7e2b742bb85d10ee62104425879b0ff6533c23f80b31c022e6a110d4851bd106860d0946917ba088456e41a197ba29bc19481a109da312a224c02514dd08862e8884c825f0884507822108922b9421f87a10c6a18a4a308203145204a409747a184421124572843f064611743d09461040648640948829016215dc09789eb11b61b6c43a906503a6436a097c6f918e231d4276812e90531eb4a4a47a1844218a61918a7b135a0682224c425105a26bc31a87f90aee1fbc3b9422184421124314845d002602c4a3495070d7e53f4420884b0f361fec5a289b513ba380ca674629889251a4222845d0c522b64a5e841a8c5311742bb85830162099c5194449804a267220dd507104249cc21189a286cf15dc0584221844218d420d94690646111422485e70aee20844ca94dd075a0f4458c8367158d112619185e7088a15dc4108afc8837088419180130bf22654314436788360d9a110c44928d20884191844508ba207c13380b10bce15dc4108afd29ba4ff41dd884515d62ba4564877b0cd50886a5d8323088a08843d0882124e6108c56a47a18bd220a2110c323088a160c58c84250f4227d41108c1290c716342c18cbe8893112419184451111112622e80110162179c0128323088a218c70685770d56208451d8449147d218e19188631116212c3fd8689135e119c21283d31475218e2e885cd1486218c587488b915220a2444c025179e23a4008845d016215dc2f3802524e6108c535487585a61c72429c545214919062fc8a8d0c8121366ee9489140920ce3f78bb4905b174421287a1135e1fe43f788a917c920a658987a1182d0d9e11c843506ce33c409486f9025d20862e888b88b1f163c89948138b2e13da3f1d44d20021b7a3efc17d262d1f463e48e9a8eab10343aa47c98f92260c8b747c9896212cc74e47a59f823edc0d88e448f2f3ab475584ab1d4114d6023848a850f0a1c29a477f834e1dfa380c00b02b11b06360870111b51e3e20a841907c60e823c1c5df0dfa1c0a2a0c5df0a811c662cb85030e311b8e2ef873d0dc61c0437e855a8ec71074925433b881a49120a1c33b0286505a29ac535177112e62c5892686c349ec25c83610f4e1c843b1434382d20f041a1477f8afe25ba3b1c7db11f91d5e221878e8e671c6c4198c928e6309ac9894009826200222e3c3c70b8d0d161e983448e4b0b1434489111cf5116e22a845a8a974a841d54045887e))) (q (q (ReplayFast.packedGroup 6 0x52c22581390e22053c6524139818a00b421c8177024e078c2c1814b03120d9c2f587a306520eec83480db0271052e0a587a315d906261dc87a30283160c5674127818a51a4062944f03c617ac11f948d018a0624016843902ee049c0a08e7108963404579423f83c62b542f587a3297d078e062802d087205dc08f824d03f22d5459e8b631afe2ada0c4c0c5005a10e40bb811f03c617ac11f948d049a02c40c48127824e0f441df8e70847f078c062802d087205dc08f823f049b0f9c95b423f8162062411f8773176a2b3a11fc5eb107e212c8e687fb1a6a11ac1e88e7082ef0cd41ee817683c7047c0fc823f039e02c42f3948d03c62aa41e88aac847f047c59c8b1f29fa212c3fd847f039e2cca114c7ef1282180a0e7d44f018905de1408e0681fb0cac1948b8c81c70cac1948ab880a32aac73c8b34805b031407e83e7005a099c0bb81cf1576014406280fd07ce0f74016826702ee073c0a5844b28d21c440a780e2839f031407e83e702ee288c06280fd07ce51a40bb80510bd652fc57d417780a217ac062802d04ce51a407e83dd07ce0eb422381410ad605dc47d842308c627843f981650f36076c09491bd136105de02880c5005a099ca3487a3160e03f41d680c507ce0f74016946900a205043d195250271050622385eb11e205044d1841b064a26820a0c5eb088e23c406282671a02273c478860101a6212c21187fb08d61dac5644051818a00b4133946901fa0f9c1d6811f136e07e402881e30282119ca3c4141823e0314133946903f21a743f94051a9ea26044468d7f138d00b606280fd07ce047c0588577018a51a41f380b10bce0f741d68189005a01440a0824d1ce105062f3844711e2050411489a920d2394c08294dc828334d43d48831100101462f3814129c2274a016c1510a1e0f9c05883dd034e0d044db90651f76394c0e7802d1fda046c028813d0f021e1c12981768313179c0c481e3047e1c44300883f239a34d463d86f7142108fe2f38447047e08a423388f10ff220cc57641e3936e07e4300884b0ff6119c5998c37138106262f381e3031109362258175117216a486c423f888e179c69a8175239a43644f087f10b9a108c1ec89ec84530cac19289e283c705045d1863d175d05062f38229088e43640698175028106265928b2b163e2c8c221823e829f13b406d87b08297160c63d414188462e1207ec11f018a03f40f081e30282053c0a58439050209340c4853704e618b43418d9d25c1052e06280fd03c6047c21c82811ee603140f1814b0452477c411829f05260dfc4ee84ed137e1e8c071429f92ee0a7c300437f92ee160c4ee8b93290e2b0a14fc83f239a2022149c58316550a0619a8caf03de009a126c1a50aea01c42c240fd8ad6047c0628dff073651a41408165049a4a04733908501a252ec5aa8ef521b251f422580fd143109360628281039205942b58dff073651a4411859703120a7c062811f1bfe51a41268df50da21a6c3418f7d06223c54821424da5c21ce441782730c5a09340208f1521ee541c50d89c314124362140c0c5023e15ac6ff839b28d207640948151029e0a04733908529762d542f586011082212c3cd87fb052611ac4038126850303140ec814f02a237fc1cd946910460a7c21c82810da2410c7be86830c860d9632e869a85034b8439c83651b3a0d5c99d837f0c6216e42db8280853f10b41c64293853e0a4c862904320950e6e08f80c5066a32bc21c81ef004e21447b68d3b0dfe156c22a8de5186209ac79c41ef83de0e6a404cb2f175227746a28bc48aeb4b8439c8071034a09cc0079298824f2af41dd8abe823f0314a348459018a047c19a81830aea0f7465792d104d652448ee94970b7a03b401381d9024e202401d931306d920be970873913fa4cec584411f823e116406294911047032c05847fd8ffa328a37bc88915cd17062e68bb509fe4d9a235cb87170a21ec55c43b98b062fea1c6c8630c0a21043cd8b9313ba5264563411f88b2483c06240d5817211aa065c71b00561c3c57885c1143103161a080e1018a032c17591e88197031431a8025023d031676580cb077203141c640cb81960ee45e780d48773004406594f1004a23a41a080e106ba1bdc5438601107e212c8e687fb14a62a945358447285e436469a842301ae059454094d307b60ee237bc01106ba0d04070838d07ff1d24565438d8022032ca78802507fe1804420879b071a2a62366c45504d22aca34ec79b156e2724a3d8b3c8c832b9c4038bec81ab00941ff801129e21804012883f108247343cd864101aa2a6469a8c6881ab004406a882f148919065268a39122a292a0fac5d1291607d22c8d29d27e514de2c2873887ff17442e78a3e871347dc420437da352409c29e918e867f12a48c8432d867e0cb4739433fa27e0cfc743429d9cfa0a74881913e824706ac59f40cb8a6e14e40658640823f14e438d92c70055032e29b81eb0682038406591e902461eb401288c50bce17e4068811f06fa13ec7754123868203840f580cb23d2009429b85e708b2474c09185b707122314068811f06fa3baa1c4c6d512e61a72091c43703d6116419a9315114a178c1c483110d8e1b32065c5370a720d0407080cb114a2f3c0128459118a1bdc36a882281970d040708025118a14dc2f385390e3600ac06580d70246) (ReplayFast.packedGroup 6 0x174408f85eb027a05844c28603185613bc61e9193180905862e88cb9198e088c622413d800a079409840cb800a17a41138ab6817b090455b94cf0f361fcc42080bd10de0834a7f40bd969a30ac5a7402183c602f40b0813d0042032a09ec4470312163409e8cb8831310942e884470bd6180496e88f121b2210419283af02ca1e6c48a820e82c300145f581610b1a31920b0c5d10bd61804420879b031102f60f180bd0b9e2c3205ec0bd0bd60584a6381dd0c0630ac0d041e3814209040a8869503c6180c3008af509ca13a45b241e39082078c59e40cb888e032a129c58d15bd079663881e517d5032e2f580ca844f2b5456e8ae516260c6c0728226823f1a5459e8b4916d2163408f424d8ba253f2120c5d10b9e2aba11fc0a11679088e22680e509d21ec2107cbc10cf232220fcc5eb115d07762238984831324546364161888e17ac1a8415181422ada090c16103da0482025c04b20022c22050c151014206240ee835b123203444bc87ba83bb05440588719014106260508151146a165c28189191446001450783c703121b146b4418995b2246447589b5144628642218ba511e1054605094411282179c0a881890ba200144f88c1117d6073e427860283132b540a8c5e702a2521c2e8952f145d0546941800515ca05444da4177800a2faa0a8cafb02970ca41114149983228ba08fc445023d04f61e388ee823f0c6c41040cb878e23c2050c0cb243202cca308129029204bc09e8c4f02960d3405094a1023d052e0a5813d019633540a48c4f01ba307418e84ed243202cc2bb9480829704f45194149819600140a0c45903d651842f18651087e04fc46f82cd083e1bbc44b413d819620a4065834d28c204a409e812f0ada179c2e68941027217f209ec4ff0ada179c2e689410bfa2104412845928c2178ca539219087e04a409f88df0a2a0b3437c89eb073e236a08fcc1d023e323a09cd36523dd047e162831b08420ebc385856f00321fcc37c87cb1bfa236a06fd22b0f3621042c1897d1055015e37d80568197037c065811f183a522466a411f819628ca06fcb190197032c08f800501be1e6c4208bb5027217340a080b112f2506c09e4141923229fc511413d800a037c3cd8841176a1f84648413998be246463b411f819610942e6800501be047c3cd8841027222a460b832912c104e656c8bd11b49047e0028a0f11322faa06fd22b141e20dc5f540cb81be2bec48c890701962c6a06fc11f01be111456e412787c6519208fc5cd1e0220b41fe8ad5000a2b94780838f0c02212c3fd89b506524df206fc12f084217a42e680d3878e269a05ec00515c902d605f8333076a1a1a050ccad1232336a02cc70f15e1015e1da93548063173c165402d8f7e1aa2004c02514a500161a08005025e00b40628031103e002429c84fc805b0d04002800900ae15dc016405786820314018872701423834355881f0e0a10e400288b3089a079c0a880090a7216ac2e8805700b20b14344831b08461c943f887e70456388a02cc2e5159100b61a080c500621c9c050881f000a22cc226850f0012179c29c81a71a3a180486c80df107e21044258175239a1e6c3fd80590d122b9c32094f7017a00b202cc0c500621c9c40f805915910286062803107ce20f4209881a8063001401880c528d22c1c1a08009116614e441685e7025e180441f91cd18c500c61a08005001214e4097803116f21dcc420879b02ee0d04002812f167900c61a08005001215dc1a080c50062174400280090ee621043cd94e9025217e429c88b3089a43640b280a110961fec34488bc81430f9c0ee4031868200140048539006222cc22685d111a6347202cc341000a0024459844d0ba243640ba8d1d01ca2fc202bcae705ca2bda016c211041e015c08d813d0f021d3c4978175128500862c68c06800b001402c8d43018a1c140a8802d07d2008441e807b08260ce4a64837880b303140028267103e4a34411402187d20904a364005818a51a408f8059167a01640108005028100c62bb8148800b0164010857705fa03140d3814b0f46307448180048043016456a8059087202d421285eb0ba2180442587fb29a60eb4420879b237a533c018942f014220fc8e68607023604a40b28057018a069c01080d30a7206245fa40d382f21e244818750816b01640e78c0080b302d4093811f016a07e4069823f023e034c5bc8059027108fe08f813900b253c4300884103c71e6c0bbc91516e50166062843907ba0a0491b86ff066a34ec7b68caf08aa062c02c8de5186104e65048b5b0c9e2dca093c11f156d034e062944f16c502d605a897f016a2c6405a8139088e108c2f585cd1b4a4b74a1780d321b2210419280d702ca1e6c1d68ac7161a0eec9338c68816b02d443185d10bd61804420879b122a333205ac1270b06111c21585d10bd610e406281a70c024b74a1780d321b2210419280d7075a05943cd94e9122a04a41dd8177016a14e46448189866a115491b84810e620e820bbc8e307b624e20a5c12702730314a278afa824f049c062944f1959049e2c185d10bd61804420879b018a513c3fe402d818a00b421c8177024e099c94085df12f247940654127824e0314a348bd1024e047c4e49507136a17ac30089f110821e6c48a8a2e824f0314a3480c508720934062812703c600b421c81770b06)) (q (ReplayFast.packedGroup 6 0x2a644ce8629023d037e004812f004218d42f380e101be4acc01040e180424acc51140df95f6530465185d103ba254a050c01100a6002409780a11546292454c899d0c520d74279837e8143002409780210c6a028405e842f190200240108635025e01662f394bb002252e438d86010056210402c879b08520b5c13940bd8bce2bec65694c1027615b40fa40a1801204bc51980df1369014e0048053030e04bc008834d0bce2a644ce85cf09e602841618a86814311143d74053801204bc00887b7069a099c3db8011069a179c4a086031082209405e8009025e0d0490c85470142014a05ec011069a1edc5438cad0bc65184010856d09fe04a43868514801302f400480e901c22adc4e48a5316a652a43cd88410b1e2da2074c0210c6a002405e89c9156e2dcc2e885e709e6180c4208811137a2dda004c0bd001203a405e80210c6a179c5b985cf09e6180c42587fb004202f42a38b6308fe090459784d716a503a64e480bd81d202f409881a10c6a04e40be41a182fa4acc01081a082fb280c56e87a3187504e63a480110ebd04c60988021044504c605e80e90c6a4acc4ca844d0bd604c445891cd107e04e46db87a308422b9209cc24d15f504c64da8a2304a6283a05ec0e9017a1124010835b0c6a04f40988c451876173c0be40bd827222c48e687f1017a03a4111802106b626546368993194504e6074822300420d6c31a8995145e288c50785cf04cd03a61118139004218d41cf838f026203a40fc8c4e871f008431a94bb071d0e7e010863502720e7c09889ff03f226921cfd4bb089a008435f843d0c6a28cc4da8bb50ada07e442590d9141e1fec0ba8a1908ea27745a28c81144504e609c8223804a2a6453780bd133904e62f180210e061be4008834d0bd61edca5c860110961fec11194730271088e008834d044628ca09cc131048230ec1ad92fd0272313a1cdc35b0bc64bf45198139825204e21c7c57728e507e62b681f8830f48ec01041398b9a04e42da401387c61f7c4b4818728e9004600880130041012e0f385e701b6053c02584bf09b6101c2a187e8871b0fcc04f4389818a263a1bfc81d2455021e97193e3082a021a1bcc4fb0dc505362f0814c86cf112c1acc4291be50d462108dfa86734f4c39e4303881a255a165c6fd09f108361068b3c854313fc2bb882a853f1c3c63f4293a49a1db403782148343009454c857714920684535417d884205f2133c42104cd0a364209461104a4242139d22b1999099e222817c84a710a42e8817c849747f44334241952653fa11fc3dd0d5d08a635f854082a308b40a8422787ba0a02111c56d0b8107b61e684b883c7111c22f419588320d620c4c421031104f6223813c82ef07b426e417183d605c20b0c131184903861a080e0804b069c01240b5884a2582043c43d269d00760f6801c8097179c0434021804202d4025835b02c217442e78acc82c3012c603802102ee10cc05a85df009600147b986750e920584220874327c641c427787b103c642cc36786d9219a43141818291170105de025823e81d32c3405e8adc8097012c07481770bd628ac0ca94868097012c9cc8020841f1ef481f404b81d202d4002804b02ee00842e885eb0b1a1804420879b29ee1d2423c907081d300849cc80e883c710cc3a493ba81d3008405a835b0142001421987491ee64ee4107825303c5012e96f93cd13ae092412587b501d2012c005862d10e108361168b2e82ef008405a835b0142001421987490bbe3dcc04f93e30e8230a40bb858d041a2d2a0bbc1e3169222d459740b5816a05dc60e41dd89e652120bbc177243202cca308129016a30440ee8c0682ef02d40bb80df016a2b520fcc42903f1087e3a48661090d07e62e6813b03f10846108821d9e260b7c40b4211a1f23b5c89d40b590c602d2106d3c5164d07e62f583890c0102d601080a1000a10cc7b987491902027c9f193b903f2078c05a820d0342083e56e88b5158d08369e28ac101be2ef205ac0b516e5078e63681e316a502d655b8b7b016a2d6a0fcd46103aa42fa0f1cae5034317ac2e785168043068460080212882068464b81e3000a028401081a1193e51e4300884103f232b427980bb18be1bec66541f9904a281c50f8a1b0df613bc88288f31995078e65181a18042078c22385eb0342510410685cf03f2108447688ae83f306840f1802128820834a309219016604a40fc420d800a08745f18c0b0b9a034a0fcc00517ce07745f041e3847e06860f185eb0342173c00281f9132608a43fc41f9915a283a0f2c18b23c1078e0109461243202cc0949441034202845bd8b6903bb173c277858103ba21042fe85af0b5a132a0eec811104a16ca069c44701a50686010944103ba00142118c6d14aa1edc0d041dd81422dca0e7c8c1031105f62f3817c8343111c0fc4189888654120bec577115d054619383cb0541032e1f1821e80430084065413d889a30ea05ec5cf0519008609e802102a202f20b0cc0917a6088c60141518bd6035c2238211239a1fc43d385d1292600140a894ff17c613945f24151888e1e6c002891529fe319c2748c60817b04f411f80a1000a02f405f8b72828705f40a1413d8042054406b85eb088e08448e687f1000a53fc572411f89e6073a069c5eb01a5008601080cb8ffa328c4968ca8804300840508a930196) (q (ReplayFast.packedGroup 6 0x144c98c78802751a400980d300ae14e43a381871139068622a8269254232ba0c3c4550bba07a421f944113d6511432f870724c605f6163863280af015c009800701a5015e0be81870342034c00981a52882229ca018b3d16b60ca402b41a5914e27220d0c187078e108429c80d302fa1c6ca20940324321d1c71c89eb293a48cc3a385ef0056214c4f0418782fa0a7c29c817482fb004c069845502f9060637986c70e2d05f62ee81e9087e5104a0187470c66096c4f586b7288905d638d802a80af2dec02b886b0311034e0a680050a72034c3994167800a2f320a7c00516fd034e24180d28283001461040e984be49fa069c01301a6013c0a040d3800a04bc0698cb316fe30841e3941d1072037e3f891cd1bc63362069c005002607a421d82c716fe28a435f809502e6437c1b1823d018e00a464940138026053ca318c27029e518c00980df141e0d6c358946309062d4c63a80d318b1037e0b38013029e03a40ba83230a72053ca0080130e36518ca30944118ea31642b8870f0776037a0bad463141d059e0a7801302e903a60a7801302ce05d40be814f28c6004c5a9830701d105f60a78013238e02cca318b53064611142f780d92a5631b42788c6482eb518c62f4167829e518c0098a0e829f004ca34814d800a31e208ec0050239052e9b682190273102c6c140878bba17d4871894708d100960028c9280270094043800518a6004c0128087868217742fa81e928824864a538747280627aca219444802704e40438005004a510422e8421068214e4009814b01424a7c48287f50eb200149528cdc82971eb4a4b4013800a518409494410bc60c8c21083410a721c0c37c949d039e4c4c64980050bc61c0c37c94a72432031c0c09461027e25a409484210682115c44580130756171c19889551209021e012808728c210fc2f18d83017a114c3a49009038e11c209cc025025e17d42ee843f28c2500c4058d8312d5047e00280db01b23122050c0051add0096012811f0142500c07b845d17fa130c7a94025804a04c60028c52823f280c012c11f01421d1ca01944124325184a2280b302521aac012832304a9009651789f11466519c2e98024823f0284097800516fe0c8c2228421023d04be0028a36823f34fc8e687f1250d03a62f78db681c300145cc8a0117b630b419382e881bf44f40ea911e81a7036410940c5800a3362050c0a1018a10c407b83410a724864a3094a7027e1d249cc85470982092471c81a5010a3de47a680d302ea0832069cbf5045a2ea2062c0f72432510405980bd0e8e51143558a2316c632b4651808509fe174c2738d47075102f60028cb28143021c65484310a7248643a487ad29b238e426081a5010a2ddc64681751e99021e2a38053800a500c65940258f9a209c8f74021800a329a004c749001100462f1870304b208d40b840098632021a002c011004200940048005058e11640f5843513ed009601285d10042031402985e70012513c0508b7313922d8c27982208143008400282eb004a17440108005018a0024a278053058e10d41a080d323d21e8c08f40258042031402980050022002455b823f05ca2bc2010c0211ee60022010c0250ba200845078c5f18e222a4420879b1bd231b2012c01115ca0086010802480b3066c13d4021804215dc029404b8b3e3f02010c021004b009400880e08043012c00480210ba2014c3b988410f36254c059817280970044025884d002226d401080a1109601643fd8af10cb24acc57d40a180222bf4302405980b2008400889b510961fec008800908fe2b1c0b393470f06156a02cc009004200444738afa80970044a5d80250012038401080530bce037c300884b0ff6012c05e8659014205cc04a804108fe4afc59480588143004457882a1191d01660088ac705422f22025c011004a03840298021087a320402c4011804a04bc0748a990b9e0284008862909e6180c42587fb069a012c52980c514f6002432c8a8104b2052c535412f81d200247b98a86809703a40508011069a2a642e785eb09e6180c41f88411032173c0258a9c81d303a40048021009e2dcc07480090042013c02985cf0bce0284279860310861d640978b6310961fec21d81e90bc6025438181730cce031c23f8029165e2d6c31f865916a504be010804f289e0d6c2418b5316f6015c5ad40e9814203a42e780210876014c00487b7029a1b04063812f05ca3222097c021087607a401440e981d2549402982e5001207a4010843b02e6031c04a85e30e06199c6468029858e1154931855b0051047e6518c7f09e6227a074c11f01d100a6163845524c6485c13580290ac60bca08fc1e700a6053c27680db1152101c225887d107e047c25f8ca30906322208fc8190bce1fac2a1851281d300247b98ca8814302841c4843f03d200240108053058e013c069c009141e272443982e5143102860508ad9133a0e6c02940a18142061c4ce40a1801226745198a2300421734210804f01a62722018c3cd1c250026012800900a600c453740538c6a0082004c05300622b74004812f1406174462588a910821e6c20b8c4480a700c4029818714dd014e0188009025e313c2e68bb509fe15b41464031804a014c004812f00620384010863504ce028206fca33054226d2050c009025e014c07080df0141038601880111492) (ReplayFast.packedGroup 6 0x27c1d692b302ba1cfc37c8f730d7e04bc29b85430ada15c420b813308521e743ee835304560bd495c83190c4203747a040d581aa0bac1ad812f1ee60b1206ac1f101a204bc0d382310a6e150c23c80d5082e175c09984290f3e1e743bd88150fba0c64266866b0d5615c4a89809f06f21be41d6815d06a60b7476a423183e204bc11884db0892105c97685d70f3e1e7440a87dd11fa1be4a8986ab099a11aa118c14d085607c40a480d10866069c19983b3026607cc3ce87dd069e1be43a085df04610b1623884ff09de13cc27e8583058a0c7405d8427288a27aca30833307661aac37c8129287d0bae20e8f73025e0bac0b4802485d7009422583c10416351406c82ea87830f043d4855d206a069220ec41d0b9e0f1c0d3866e883b08243a4841d0a5e16342cf811d0a8612143f891cd1bc60c6220ec0bd025e04740a6842126a21d5a1e5c0ad0a390c2620c8308875f10cc99543a9883a127a1cdc465258d0cfe31f8641067e190c75141b38c0606cc64242e38c6219ca16ac14d0796059a116c4550a9505461e3822102a212fc1cd839e82a308841e382d507360e241168329084e02ec1d4815105c61f1c201846087531f343e283c705aa0e6c0a8c221071205441d7439b8bae35fa16ac2d50442034405d83b907361ed480084d909b90e6e11080bb05aa07d40e380d11ded05260a48575017e0e6a0a4c0bb016e0ea207dc2d501f6052232bc58b197d1946443804723a1193e2ee891711bd063e34b818e8b0b4c0c30d416182c20c8c25f44c1826a13022c0d469044111162128131029a144c191844526450d7611a8de905290d4625f83b50a5e1f8428a431f8b5216042c2831f06b90a5e3a98489007a077a145d1fd06a106a68188ebd03523f9a13ec28b221609f4878428b852e0a2c86b46438c82129c75946418c7e0cfc25884a51d490cfe25a84b3067d18fe3cb8eab096e12b48c4463d8b7240f231ac3f70c6904b61e9812c8c6b32dc440448da5ce1232319c3b725b629ca314c76522a5181e29d853d205d17e62fc8e6b151518169d094508c0706cc0b48b6e8c0306ec7fb41ad8f4a06b40d481b71fed06b672e81ad1c8d17f633287d88bf32a2c74e84a922c517be568945e8bd710944b145e98be6166449845e78bb63b4a2f0c29f1961174e3878c82871b2e3c1c645d1a4be2f62140c28128510d6e1618234850b04cc95785d084073ef472a8fe9243506d64408e47036a3eda07dcc19016e2c32070c7d701c2002c6f240e58e9a4fba070c7d7245e23d467b8ceb050a33b200fc4310e92007c2e9835b12e9007e00f830107e5007e21885e30e921d0c35a87410d560114161820307c24864a3087ad016638e4a4e812903a209b4364816701f6039400f80e08ba710c42f1874127d2262401f94d9272a211c009861b0be60d322e8c33302664cd2072c2a109de03940b043c7817a173c1e3814c8b9f0474097418388aa097c0c1938124ce1e3c19e80ed289623942ad45cd90aa1e2c6d445c7a16a14f484d45c1834e07c498e45b5884a36d2002c005162d08be002822e8b67001439943b1800a0ec22d7c005283916ae00292d48b5300146a7459f800a36522c7c00514a116360028a168b0b00145004583800a2d1a2c0c005144115de0028cc48aeb00145164571800a30b22b6c00515dd150e0028c568a6f0014643452f800a31f228bc005154114560028caa8a27001466e44ff800a2ad227ec00516e113ce0028b5889df00145a844ed800a2d82274c005150913960028ca089bb001464c44db800a2fa226bc00518d5132e0028a788983001463944bf800a317225cc005154d12060028a4688f300145f94471800a2cea235c005182911260028c0e885b00145ff441b800a306a203c00514b90ff60028b9e87b700145c843d9800a2cb21ddc005174d0ee60028bb0876b001457c43af800a2c0a1d4c00516150e7e0028ae2873700144d9438f800a2f1a1c4c00515890dfe0028bbe86bb00144ed4355800a2c4218dc00519a50c660028c8a862b00145e14307800a2b6a175c00518910ba60028c3885cb00145ba42a1800a31ba14ac00519a1071621581c4851b15cc3d9428783523f1a13dc6bd26f509ce95c8ce084d717748f2822084d327441de8a1084cf099c55c80bb1581099e05b80b9171508e611c843523f20c547b64255a0ba0d5477242538816401a126d2c521b5092607b8d6a84831774690423d93f20a540154235800a2c7209cc013069a525409c9490844717c445f42218442004c1a685f30b32202a110d4412936037c05e812f03ce417a109c0051b3108363e887c922ea12d48b641f9800a317437d8caa83eb00145ff93d118b9079e0028dee82ff05fc002894883bb00145968bc326a222fa0e7c005275d071e0028bff1bbe28820d2c0051985061e2978107021e38f20bfc005144227bc18d8a008037001400d8bcc827f436c09740df8a8e013a069c14f26a2119c0a787f1239a034a02bcd370561013ea018057017a04bc027800516fe001463c800501be264a02bd219018e10ec10186b900260d3409780bd098a04fc02b814e827f00145149461027e48644b4843b0406526c0bf85e303d252842fb9495253e4a14944806f00da018c2b2870703aa195c33388a1050d015e9a880d3239a1fc402b40d3800a378c6e48c4880af))))) (q (q (q (ReplayFast.packedGroup 6 0x173a14ac49300c105260a480d11eed00c606a8133052a4ed43ce855d0062018214ac5cb2545085643a8a34840b178419487a083e33c840f88efb05ba3ca20f8c2db05be43ca096c12d07aa0f441df8a7c825b04b442c419390be26420c6c06110b649641964083810601820c1c33f00c1022e3bf84b880a72c24030404587c6060a00dc0092936014c90c801b008a031c1b5404580a6486400d80430012115c38e82148037010c0048457087e07ac2e7818d032e064c4b480a7008a107c0458803091e236c4f586d703e2006a029c43f0bc6081400480b31c72096409783c7052a014c09880c506460374273877c851717e403041a588ee01820b2c11d05a902d62c98061816a018464d40b789a6427a030c1a500c249dc5b44061834a1d2c14580b7160a500c1178061251a301c2158cbf06863c0c641406198ca01840d2874b06820a9c14580b702ba06940b28fc6854f4f7c0d2429981724af2145c0610bd2069205bc0b705862da421881a50e9a11cc2278c8308824fa409485dd00c232f4a0493df0be208bc32b88cc822b3d4c3278fec816f326c05aca2b08ba069405b8b0504d608bc1e980b5034a310465c8299180e108c05d856f0fee1f3c3a3846d288902de5158cb9034a500c6f4879f0ef602e405a8c4129c6045465e40b5997202d422382a7016e13845158cbd065202ec6fb40b7834a1d1c2ed943700c102d60d2806116d21164a488a8f054e28ac19485db114e2c143a383d3016a319421c87430d5632e44898403070d02d605b832900c2108c0d281330bd602d40f9828b197e1e7c6b483750ef60d22153cc070533500c0d2426d8bda0fb472a416582524fa4395406199820a9c5478061160a09b464d82f705f60a6463282f7034a16d45b4857f0f3a15741fc849702ca2594641429985ee06942ed842508720c1c9408741197e1be42ea8f7105310c1e3a381a485f7228c65c42f7834a04cc09a8c6511f232fa136c061160a33041538a8f0afe06941368c65026610a41e682f716d205aca058c4d08021e4c3ed87e50c990bde93b81a484db472413642a7854e09b4a2b81a4854f018458281a519361094136940116d2111c5158cbd1be632e2030c26d05ee326c24181a50bba4bf416183730a9228ac6608a8f0afe2da40b58129177602741ea807d054e502c7238791089a4b3c0398071239a396472892cb00c10bde0d28cc1087e17b45b482f700262a3a17bc663068906d62dc951880a3014417d89c4835b06b411741239102048c0da426984d2274a175c3bd18a90b9617283cf079212fa172c3b9078a0ff2002c0050902132c09d8516800b0014260839e85af131c7ed404fa8c6013a167c4c50d4a0b3a164c48b10f21222145c443190509b60ba85d3198103a622a80e88427542c00441518bba438c2348d5500c6086a06fc5d506d1007e2cc81da8023378c1aa4009802212e40978019003e00240978019023a007c06f86bf087a0ec40f38151063e05cc04a82c701664ae49a080410a820d8c95f847b0e0611042e5835129e60cac1c441e7839e12fc212839e839f108421483b482a30064097811d003e037c0a883b107fa0eec1bf838907720a2c16b4151803204bc08e83b1003e037c35f81cf02a20bd20e7c3b10d7e10f495c81cf012a0bcc13682c926320fbc45541cf8762054680583ef2231007e08e8151003e08841d881c7039e079c0688149042654d43da900129f638a2109c42d08f2112456a84431a59007e08e82130892136c00f8ad508f210cc3a48bb708e2112c1ac846a8427047400f8151064e0b120a8c11d07b60dfc0a8801f071210cc3a483bb07fa2edc1ec844b06b20c5200fc7491596007c04f41e789ae054426d41cf839e0ed421484be82c3111411a411f864604c2012c11f004a160a00cc1e70031009606e82e4803304bc0b0811d27320bac0128173058a084c00c82f70b3e0ca4238844908d60d6456a42f789da1394010836707690bae097939905d6009608e814d004a02f2175c12f01a21afc21e92b902c24aec1758d15055e1ee2175d39905d64ae495d83c71eaa41740838a2485d70bac0b980f709f635aa175d399050b0f1c0c441e7a73216020c4c0d102923b920b0c12f03ce05841a08221017a0f1c2d5829523aa08d2012c5ab078e0a540128189064647541834189831208ee3f9879b06b9079e0b083c7023a150c26b84bf0442110c8ea839e82c310cc9084011802204ba06ac11d0299004600880d5017a04740a6811d078a069c8fd401181aa0bac00880a1017a0cac191816103ce13cc2b8823b0775058608e84ef02c20ff411dc23b0129079e22186bf087a0a1411581e709fe0e24183823b847627942d9428588861afc04a82f5060e02cc42441e786660ecc214840923fe0a12008c0110143079c05e4019897e0ca426d40118bc61c0c37c801901420bdc008946085ef04740b040a18682178c38181a728c248642d980a1002247b49ca85270c45006627684f30b3e518408e812909de00648fa8484815f02bc20f40a1878e51840d383f105ee02c4050871b24ca15fc8ac42f7a94e17dc41a84f5042d084e297832908f1071e10981c6858b03447718149a5da052422441f1856e0bdc04b40d58e92173c17580d50a8e1cfc95186f90b9607c498584ff09de08c690f88fc83e303542a38433034e) (ReplayFast.packedGroup 6 0x1d9c24c86d31135033633b8354814b034407b90f681231fb411f823908ea099436c824c809301240138035078e02441f1800881333d641dd8f5e8123228412a931f20e5012601380350b9e05fc1e3800907c6097ca598255056e1a649614027806a012404885990132009c73180a51caa03344ef87230e5a00ac72f82470c9503362228439050102962cc80cc804f02640488599019a0264048859904d6012401a802f004e18546b290db15120e4c21a8445050203da013c103021200bc7b38ef50f8602940ec802701ee490c22240cd87ba111204cc09104d616642cd8049006a15ac04c80cd0102398a066cba1013202c40668baf11262afa04cc0990156033437d8bae819b500c1948b9281572e74194940317050266195832701321beca018bde81330c9c195940317f5024602481c719760f1c2e78221009200d40488e63210202040ea838f07fa4dd41c4409183f20cac1c786fb07f90126216859904d6166c01a802f2806277c222845501220122049cf1521ed024619a83dd195e10e40f782271a7a21da024d49d25e61d1c24d80490e761b7c373805f81f6016a024c7470bb61d0c3b8892501a213e414590f70dda096c19e860901560cca01ac049006a017ca0189de80bf01242ed826b0b32166c01a81d7039a00bc02f95170182480c22281a11ad6115404c8609001a003c16785c90de2143437a83a480bf10f454d84550889012601a81c7063e10f454d8455001100d60668035078e060201ac3c70a7209dc0eb81cd03a6069c7f78fbd0032046c1b9804901221c542aa871320ea017c27c817920fa1e243c692570f824c3c82782a5207200d429040918126024409383a702fe0a9421e86bf12b60bca0c0c1d703a63ef40e68fef023603340d3859d0a1e09dc83992fb21021e1492c9038819b02440c084490c12183c2cc80b104d6166c04981cd0ee224247ab8ff101fe3b9c06693410152172430286f121c111260c0859b121242240838f5688870c6414a9096830300bc0e681d70b3203dc10280ed81d2049c0c0883a805f03b42219401089a11742cc802f2a42112218ec31d06520c8c5eb431d97f60c7461a444d88ba113422194010bea03b42cc8de708a6112222ec4430bea202a226c44323c61134a0080ed089111362cc921c88931c6c422802b06461782223ce5d02123bb2190c84500560c84338444381da110c0988323042602f2221c0ed02820c7409840ed9ee6110c076845929225004222c0b10e3600ac2f0832b0ce1110e0768459292250044ac8205a8061c6c102802a885b02f4077c32b02cd03b678080ed008a16ca076cf010b66525c07780ed1ee6071c35f885d02e110ae05292bb13ca03d20dac1b51e6510a675c91ab0762466a213c737084e453c2a29158884f14f431444258ace492a16ece5520f206c47f741d183a20b72206c08100fe101a1fcc5dd002650241a643e9834e027403f8e2687b7186c36a861883a30fe481591b68397044c0e880110396075c3a6861f082e4e241ed861b0b7a10344fd86d9037d0f6e2ed8010822700441ed811307d2500ca8b89b700a23b8a20fcad1281106fe0df908c883b0ef41ecc295213106fe84583b7210d044e0df93890226072c0eb841d05c6192c0588b5f07b110760e581d7047a02c20dfc01103ae06fa089c01103ae06fc0894417a8120f562dc8ad127b63cca0dfc5f31015044e05882090396075c9c49203047a044c7ae8f590a7a3d0a089c70901b62f141de833f07a902e605c80db09ce044c3bb8779239a1e6c0df8d48881b00f424484098bb2279a107c39f22e107c61078211070e07c2201c5f30c7a23dc1b443f98a7a14ec81943f3a24a0edc89043ed8bf645821f4c26b00210f6e0e5801126da37640e580110bea086422c82d326d90f662e38ff887a3378c062401182ce00241ee83e104420f4409794a109f600441da84ed09ca008405c83cf01b63bac7ea8f5a802311fc3f887f3239a1e6c0088de909fa378c2bb43d180120f84058812f03ae0f4405e43d5a16a4cb401543d1877a059c19590648023004427f406189760182040c08100c10f3e27880608793138c03043c1896601821dfc57d00c10ef62bd8060877712bc03043b9895a01821dbc4ab00c10ec62548060873f129c0304387894a01821c1c49500c10dfe25b806086f312d4030436b8962018219fc69300c10cbe197833e81f7306407d43698b3217ba11cc3e904710d8e9d885d081c309dc0704361834e32da140c3dd05010656206819486bb23e42e7435b8cb64a5a1aac5e70b9d0d461db863314b10b5e7f182d71db10d3e9c4950304190d2600b8700837306e4322424f8b120182118c133089605a411885a706c108c61e68231049e1c841c1434592f25154058432f8c0e40a42a291b2847b08f479a42dda342465481085650a7e193405840f985ba194c17f832f0faa1f4c42b80f90c490d0e117859b24d90cfe80f91910a7e4672199c5a50b910446199811116410cce06c80db172d0cb62f9858480ff01fc030431989d6018218ac4df00c101d634780750a21061e0c3905c81f703ec608417b87a605ea183c2fb17160ca45d542fb864e0cac5fb42d5807a0b520cec0651dfa47140ce41ad83b606b217bc88500c10b6e22783f2838315fc1e981c0841b083403042d5a5f217f424542a78bb6)) (q (ReplayFast.packedGroup 6 0x378c150922b0635037e5bd922b09dd00160f38235000a02f42d780e316f6163c06f84ee81c7092c0e281f703e6169c2ea80b3083605cc0128132819f02f4097822128c20f1c9cb80af02e205342d7842108c61fcc412814f1b6e169c2d6822f08fa144a057c43f0bc64eda055d125101e44aa04dc5d90a4a146429194b480fb02bc1994071825e1d342674055810a02aa027cf0d223604047c04027825e02742068e5480430b0c0108027009e177409c402780420b0c088812e8043009c2e78020804f00841208145116e10dc4c4822f058609ac03e809b00aa25a4063807126da035ca29802720ba394c0d78114804f009c0678e55209e02a614189dc80e3015413582c3000601c40548027019e3d5482782ff139a0a0c72a40cf93a209a2054c2c3025a417204dc07d04d600841208153116e10dc4c485dd045e0b0c0f4826d0296033c323905d1ca602a40dd85b080fb008445b825a804308bc071807d00fe09ac16180211ca501f6004822f05860b94071921904e6026c72a807d02cd026e5b3948f013509ce16183f681c7038c11782c307ee09cc82e426d93be1c748a040e3851e08bc161812f04d60a6421d891f04da27440714299825e0b0c45389de851f08bc146c08313b90a0614789dc84e70b0c1b0414b8bba17d40a5426b84d6019499c809b21c509ae2fa936d0432018c2058dd484b70b0c1fa40d581aa08d212ac2ad061d09368bb917d076e4592123c0b505b108fe0e686b326d508e68b68e990772457a114c5510935089e0c48615037d088e26a84d11eb108163168929002a492a101ce0906f238520f7d14d1d2a455c1d8837922aa023c8ad41d9a112395c1bc908c83ab451474483792291074e9fd93790eda43a20e7d16b07623a7a057c0af0b9107261dd8e5a838f39741db8e58834346d41bc91a8832b45ec8b983c11d3d06062db85b903010626844908d073e421a0c0d2c10abd05e61de833f0e6904ce54f886681ab04cc06a4171825e51140b88749014251143a480bd029e04bc1e38223018905c646d843f03d2002490c80c7026200a604a86670051050e1f991268283102c997413580f6084c162412787c6046e1e3905c82230474110410981a602f202bc56300ad040e22a82c723d500be017832906562e4a017cbb3064e3002010c02708ae0084084802f02060c9c08882ef15aa04d42c58ad30f261e6c83f8306820704240108103004e046c0938055157e07ac2ed8171087a47a45ce922b0f3e20540a081950e89049e08d802f021200845c38127157e04d441b879f0f3a20542ae85db0e8e162c0a1836102ef01fc0e1414388721d0c0a0cbab0d560a645d641278212229c081411b86522e4c088d403021100be017822e821300bc0848407065613a2084c5cf038e00842878103005e009c172810904b20e241fb85c08213173c195807d097e09640e783b529420a340584021820600bc0138021065604240e385cf09d2096417284bf00fa0ed409983f70405042601083270656009c22b802f28062fec530835d00fa0bbc5ef836107ee2b54099820280432ecc1948b932806040c0e38021071d040e4cd89ba815702ac081853f0a8a3e7a081c3851e8d02ae7d18faf0a7a3d2a013c02707ea02aa077d3910da60c42055c027045e01fc07780ab1ca903f683a907707623952077c0270259038e1a880e317460ecc5ce40e3a5b60baa055c027013902963688310804f009c05580a5005e480c6b540ab81c6009e017802700f6012413580a50156044472b8109020603bc07e93911d8d04460558111021203bc1bf8f1e822302ac3a38e9e81fb04241dc8f1a81df042478e40e3805e480c013807b009209ac05580fd13be03bc1d480e281fb500c03d40ab8bb61d1c055892481df277c4db831101de099c02d40e391ba06fa055c35d280626dc07780ab02220ca450480fd01c60d645c54111975a2afc5d18367175503be195832705f602045fc80b915a9029603d804904d600bc4a6807b009209ac13980a481db3e647cb83b71f350296076807b009209ac01780ef020603440528e5681df0444195824481db01ec024826b004e38d495c80d981b23e641dc837f1f2e494c7cd40d9a73a4c7c316924b01b23eac1dd8f9e81b30ee41bf8fa0814b0b1c19b92b9081629a2049cf1f1e3a0edc78d404980f625640244091a4b20ae2024c07b0bd201ec049809106420122049c07b0bd21c6a048c5ff00f700241808019805e009c00c817f0b52047c27682e901b2002421e86bf23ae0f8c1e38d4d1ea900660048019078e173c1108027028602448eb83e300f60622048c019038e0086163822880330f1c01785cf012200642768515097e4da491584010f3247346a48020803303bc00c8329004e475c6f5814100f70b1c03d8b288123173c1108027076a0ca41958ad507120b1c004849923ae05dc03dc43d0d7e1a7a013c0270602002401391e30b32009c1f583e10092232c2ff8320809325e404f93f907d61144370401380260d3201ad2e3085e10545ae4027804e01242cc8204804f01242cc859b004e00d41f1807b057e0b0496993a500a501ee0248035004e01ec01780910126185407b9344812703dc86d40918d320f8c12f82b70122500c12840918082024a03dc69707c61664135802f0122029407683d704be072498982b700f6) (ReplayFast.packedGroup 6 0x391401e8fbe815f00e4023807f1cad029e00884b901aa0f1c7de80a7007201fc72a40a7802204741e384b901aa3ef41a4807f2201006e00d800880230474008401986fe44b2008c00900220064093401180320f1c05e80110012006c0ee4011817a02bc11081e700320f1c00280a708be177c38187f500121be43ac801102f202c2057c0bd0032088405783ef0036079c1e380a708be1fc48e683d1029d02be1108284814f16bc00d85aa81434a740ac4045808a392a03dc07905ba06bc300404f88621d24239844f00121d24a228431013e1a8c2f1874128c20fe40278527272e02ba027c74907f20b0c2188473089e151c90c89310be60d340cf8e390e36493411e4029887e002490c85e303d21eb446f80a7009e0bf40148170809f04bc1e3817f021100a635d845524c613e42ad8316804748642f1843f03d20f1c09780c70e0600a409880bd0646034a00fc7950aa5004600884fb009d004600f804f031617cc2cc86130022035c0c884f7281a3ccc01c80a10b860484a2b82208023007c02786130b3200440c581e103b60f741f086dd0442008ca16807b24961c542bc407b8b32076c2f98f33034a170c5068120804716640c581e107c20f7411080b503b607942f9801103f6546c32888870e2a492c00a92b901be030407089dc803f007c9ef812f00f641c200fc18b004602e42cc83f92812107c00f81e103020a9c38a942d2495008e0c580230173506c00240b5872e3782027c04f284202d40278011000a140c2cb85df067102d6a0d804f809e16642cb80b8809f03a40c580b50aca013c0c187150022140ca0685b70a5a196c0f2869a81d3062c05a804f03c20f840c0945f0009038e1e083871d2d013e0c58403009e04bc03d801b01ae02d40c58011028e038c07b80251f0e3e141c38f8881c703a412f86d10ab60ae43348142809f038c080844f01ae4efc109801b025e480ca8b807b02ca013a080c0e30036035c00885cf025e0f1c00282212406204c2ef90e728b21c0ca7340e38316100a05ac18b016a064406bc3e3039502d60c59301016a1d54568836903b60bb4106868101ad037e3a9848b125214a205ac715249602d406bc371027d02d60c5825728be4b9c0ed82a72859017e02f80b51c160dfc67940b587820dac67b405f840633d2008c0110e8e017a008c18b025e01ec05a859701ae0f1c82e801103b614ac82f40d78e92017a05ac05f0e920012008c3e30021017e0c5805f016a0f841f18113000a165c0ed852b212902d602f80b5017103160e791728173241c00240b580be062c2cb80b526021594a0687130e2a16dc097807b06ee10cc08d40b58b2e062c1d3833b0e261c5405a940d0b6e0dda05ac18b0b2e06440f040a1854e502415383dd031606442cc945f0dba0a5c1134071a04614fc8d2405f8bb65022011c599082d001e27d874d0046012c003807101ae282c05080b5013a017c9f58311081e0aa483d40b5800e0284068804b00e2035c87b40a189f6012c062807189f602849e780708143008c117804b00fe112c0b4820b0f5215740504071800e008c117804b00fe2bc464480b91919001e27d8023045e012c03f874d041210c44c693e9000e478c239812901ee0eb4220844f141638d40de809d1aaa05a40b583e512e24f7c648404b809602d427d863b016a13ec011822f0e9a177421893e900e2237c8f1847302524e5c1d6844127be502c51a40cf8e360854015404b809602d6a0184fa809713ec059898d01f500d601a89ca804713ec05a874d07f2008c07d4035817e2682011c0b5016613ec8f1895903960f841f3874d04122404217940f006a105419b80f705e209bc011816f13ba01247c1402389f625648f183e10e9a503c1f380b5016610bc480841505e209bc12986cf041203dc01a81cb018a012c01189cc816b13ec8f1895903960f9c3a680b5019e00d402589dc806b1b6401a40cf89f61d348f1895907f203440e58e3309f6478c4ac874d07f203441f3805b0fc63b8c05a82811dbd02d627d91e307c21d341fc8049016a37b4062c74d0412503c5fe40b589f6478c1f080490e9a082405a8901085e503c20a833701ee3e0a05ac4fb23c60f84024874d07f2034478c40a182d202d4a024031a60200c204ac0831c9e397c1488e528117122c029407d858e29d4186404b831a4c0414e4031a4b2069200dc01b058604bc09a801b058608d4097804b006208ba025c01b025e0b0c0a4401b8036069c22b94a10162031405a82930b460f6200dc22f017a04bc00d804b00f60f1c11d846680972f3c110404582563a3a00dc00508ae19d2002c5cf029a02f402284b90a26002402285cf000a04dc00d815d294202c42b9804a80370014004812f003601f412c80a080fb04bc08f801b878a119c3fa855d000a144c09b800908ae011404585f7078a119c3fa87590aba1fcc3ed813703d6006c2f1843f09f625742c581ed0662070c348807d00f20a2c2a6820c81170114097808b02ed011600480bd0b9e04bc1108045078e0582022c5cf025e088411a807b000a011404a814d0a26059c915862b07861e7420087dd0d59025600280450b9e088411a84bf0a2a48ac3ce87dd046a14542e784bf0276079c1e381f906a608ac04a81f4800b173c06781e7046a04bc1e3800500f602f42d7845f0fe21fcc8e6879b01be))) (q (q (ReplayFast.packedGroup 6 0x592051c0bf008a0e9c18180670e861d0435d949d0e0e0cf41d2845501460ab4138419d818e02c438d819d0055079611993f103c9092605f80c48483031c10d950303b1067606784430c4d0336066819c81cb0114120843301ca09220a4c063017205220b3c5050dd6059a0e2c1c507620de484d426d84fe39b20e4d097039242a2135ce9f06f24602134c2ad0c2e0c42132ce8b0a8a3a4a12dc1e1198e0f3c51840438086011c078425987363ff2125c0bf0495095e78a84888497092c24e84a10405094e04185a0849f10a485083bb1cc503f609680fc849712740c44241a546034211dc49d03e908de7268ebb26b23a42041c0d30106034c04e82371cad08e60508e66810708bc041807f13b908de05f809a846b03040f493310ffe172402187948137148c08f809a838b397c1cf8e588137026c06b85190a4603040c8874125f210440e241ef87ea04b40f74203846e080c11a83b11d7908de8d6918f07763ac204dc0d301364a041fb4235873e080a04dc0d3013a026c1ce81ee846745148a4839f2285089e11382331cc20ec48554227844e4272119ce61044e08cc84e83b9216d08ce05090c8844b01ec06b85c902de08943188486845701ec06b8489090e0034318862f044a4f5a113cd8d211e0816102880e84434764073420581c2243c06085030b920814245800d0016254210dc0d3018e2382109d24d0936005c31c420f813a3f3c7e983871f9a0ad41598fd125f600f481b8fcb06da547c7828f3f09a63f5c53b80b907a6316a013c0271d4e0de48c641ed83da4be2105c045068908261048ea7076e3aea104c3b906fe4672101d19f06f23aa20e3c1c704063aa41c38eb084070f041dc918e838f46a475b83b12331006600c81c682df030406b85190b9104960e6854f024a05ba0ddd301093e0aea0dbc48903e901f6980807c836306ec1dc81b703620dfc8a88fdf1846407a00cc20307720062101ce81076e3a120fdc0e1054507e606b807b001a002c26290ec83ef395c846837f211507ce2e281f283eb42948c083bb1d3d07ce28d886c815703040558dd11d0a44e41dc81f3225902ae06080ab1d0633b41db8e8103e7492c407807301c2156497f40ab81820dfc1dd8dcf015644ac0708559084906a603c829b06f206a20f8c5070b4107b600686a083cb07948b3839f22fd079e07883cb0bc907968d5820f2315071600681c483a307ac080821900de36ec22c88652741071e89c8e83077644aa0dcceb523660eec8cb41b58d664a2a0d7c6b3035906361f6818d0a7614f480e418d91b240620bbc1c706fe0eec84c405783c20634071822f03ba02740e88699016206bc07081db02ee06d404b806502fe15842b285c30a1219fc36b86d100ae00b40f2831c836b038c01b818d013a0acc11781b5016a1b5c0f882f5182106d607180370072063404e82b5036a06e436b80b4837306e416b417783ce08ba02fc94f0186203c28180e10182017c2e48205091614d40058176818749b42438909091218b4061818283cf038c0c6809d03b60ad40da81e507a6287a0f2c24f22d9078618c83c9145d077605c80b483b70384060823683a30efc14a9186835f06bc89240e38472038c74d8239076245820e5c08501ee1ca2016c2b10ab600b20a3c65b028d05de060817700be003454141c58d4217220ded10905063a7a0dad147228a0e1c8a14035806a422a0d7d123070e44820d3c0bf016906360c680b482970ef414a833f232100160a58004833b48a4002419194b600120c6c2270009026e04d800483170f6c002418187aa00120bfc1b5000905e60e8800482ef10240024173923e001203ac075000905c61a1800482df0674002416985aa00120b3c53100090596a12800482c316ec0024151865a00120a7c2c9000905360a88004829350dc00240e581ca00120a3c48d000904fe31e8004827709040024087810e001209cc36f000904d647f80048267202c002413184660012097c375000904ae8a08004824f3c2400241219106001202dc05b0009047e3268004823b19b4002411b97aa001208ac9890009044e4c68004822343ac0024109a7be0012080d36d000903a610d800481c317cc00240df8c16001206bc609000903562ca800481a7166c00240c78b320012060c5d9000902fe3a38004817b17d400240b98e96001205ac61f000902be30e800481431854002407b8c1e0012034c60d0009018e2ee8004808b176c0024035a1120e1c843402f8d024c041b8831080533cdc0024027873e0eec7574025805e28bc4f88035064a02fc4d540238162067c38d84268037500c002401180f60112002c005025d002649f8fb0800b00141808008800b0014008811d0142008c013802907e202bc03182e7004602bc0318069004e00a415a801b004a3d7c7ac839f09f63d6a057c011004600140508097001a002c01b85e480530f1c27d90770046004400d83c70c2e3d54083905c804f0f1c008811d07ee009a011c011023a12e41e3807f1caa0fc4050801b004600a2053c2c105760fc412f826525910286008801b023a12e406a80a707e20fdc05780b50172028487b925b165201fc0128e348143004408e80af0972006c06a80a1016902e600884b901aa047405780b506924cfa05ac07f1c8a547c7dd8f3d01fe293c76840af802212e405780d500fe) (ReplayFast.packedGroup 6 0x405e822f013a00ea01bc01300f6000405e81eb0b92009400e822f0da61b6401b802d0077020c2d092a92942346c1fa82d302b6048a016c013004a02f434b8699005a063c35482d1123500962848024805b02f40f58013005900de05e81eb0026027444a86970d3200b668d802d0aa6009628285a0801b02840008013001a02b425e86e90d4218bc31b86a70dbe1a6c11c889508b20952008c4051ca9003600080e9001a028403d86d90e85003600080bd042e127405080110dbe07b43508053001a4daa008c001017a085c24e812b0b8601ec0f58013295e4dfc93786c903f2005431680970115001e941800180960004228800707fe02e4009822f281e4fbc0688051004a2724207807f0626185c71940018022000401b8043034a1b7401d40438022000401b804b03ee4c04077403b8002425200ec50b03e100460518001800207a401b804b0026010ca4d848b003618bc007801d0a3e004407081fb008e1e5408a40118002526c00980370096006c007801d0a3e010c245862f0162004408a803b008f102c031817d03d2062c2e484bd062500ee01b800101620044009822f077e003c021927d25f2122c113862d0036526c92c85bf0156087422389f08023004c11783bf101e012c00d800f003a010c93e806302fa07a438e81fd1c724b3c0088a27040e012200ec043029e03c40c281ac801f526c06b939f0a3208d2000c037003a1aac97c925f0002003400786a102dd00760099259006e012c117803b009e011c244848b0182020c317805901c2053c04a801d02b234a4068816505c20fa44e540598162203c1df81772169011e01b803b001e028403d80831249003e78a80470016003c0258013045e06b40d186b303364bc41cc8cb502c208140a8404f80261b74936803324fa026c08481ae8077496401b803b273a49f417a82e11e2a43dc4f8403b809600dc0099259045e098c16082bb0376097c02780a100761b7a027c177216a06c472f403b8daa004c06683f0806f012c009809d0c2e00ec01b80a1009e00f4079848b26d602c4171802b08b60962027c03b014600da01dc013013a012c3698268806f012c0098617075200dc01e80f30916025c058866505c601940bc802b0e3e0cba01bc04b0026185c04e83a9045e03b40a1804f01620efc01b809704c20194468803b0206499c9d382af012603fc065403b8e36063201bc013045e013c05883bf0096027430b83a9028603b401b803b0d66024c07f80cb0d9e2344a3b82a90e36064c213404f8096004c04e86170752050c07682bd009e025c6aa800f0126016407f825f165227c446882df0499013e009809d075209840328311028206042b286d502c5012e025804f01b2006c5ca404b813210c405c8473082a044c02580b3002608bc03f80f70026390c9d383371f3902ce5fe804a809f026402780d916c6041406c8013045e012c03f809909c203ec0e680dd018e091c23380630fee1fd43bd855d0232070c05980bb02521dd459840fb8096004c117807f09c203ea082c0d916ed03ee08b877b0fee1dba06cc013045e012c03f84e1000e04f45fe801b09861cbc08b8ca91896305c3bd84230fee26ba025c9c9002608bc0258a23003627c45188a0307a60fea04cc085013203dc69582051ead026606c810501ee004c7ac8099146a0a5451840999eb203cc71a8099077249b406a8f5c81e7242406a81da81b303640598105002603cc04e803d091609ec07d40d9820a03dc0988013045e04cc76192b9276233a498f862f1b4605bc0fd80d9146a0efc71f41338026293c761413181ee004c117807f1d86293c71a410581ee3d5a079c013045e01fc07b8e3480bf083402f818280b3038402c40c787a60912039c075246601cc1d540199c9604147a440138026069c06380190db2082c0d380190db204cc92c939d01e60ef406540f3803204cc93e800d24da04c400580f3273a4c341de8e2482670ef40d380190dba45ea065c2f5032100660638019101e4e240fb4019837e031c00c803d09161994171857880330064040c0bd0265012638d887503710066063814b010202c44838049003102061de8081052a05dc8c8408182960ef40408bc5034a496406381df0372032c313408181020cfc759414b834a49640638a3502ce06e40e581e5029628c20e5c0c7146a21d4065c0cb07c6072a0dcc2090371059e10880c7146a079438481a524b20b8c29a848702ce1c5c34681d71cde0a241db853d077208da108c0c7034a077e92c82e30e3614d406583e304ea077a0f2c0c7146a10744ec41d784fa09b20e6cb6b01ba2d020e4c1c9039a3c941dc8e2c839b0f041c38e2a83933cb479383b11c5d069e00981a6838b059c461419d81c64e740c14191842227c20c4c03f0855031e06380e10265059613387688237006c46a80cd04a24d2a069c1c50391004e00980d3018e059408d821b249a084c1208637002a35ec06b807b27ad059605f816501a6497c32a819082cb004c05182488027004c06989090147028484a405b8e361a1438b86f307410096028805a8027031c0eb94490162073400980d3008a02fc00d9389124a096c05180cd01a2425c7f881891dd6151433f8697004a44d2051c0bf008a034c49280c72712075ca2481cd033a028c0b286e70dca079439d816282cb4cb493582ad0676)) (q (ReplayFast.packedGroup 6 0x2741598004802f09dc009809c8013000402180090d22080c00b80491d3e1a441018013008e16842aa8ec124964c2401f404986f245cc5a191b10e3e02248d74047825e126a00bc0090d22080c021868b008e0de48b991b1002e0132023c69104061a2c7608e9f002e00fe38f8ebe802f18b44634009802e3af4758803f1d52002474f403f8922009c01f81ce802f010c00b91ad22e64c4414d8170802f010c7fe80470092005c18c800e802f03140098681045237e400783c92602494ca818b4306e2442400b8539025e15348c28f9d070213548c186cb044e44a40de85cd01f23f748778e6912e24e6c9278063086e0d5c48e8365295e063a024c013045e3ff40219311050d011e021801304d608bc9cf81a880870004020c1c7032a00240208043235a0f0475e404386fe0dac7584041838e065400481a11d6d00fe097926c801349b4097800880770d344bc8349250239a2013c0010026009c04e822f00620d340588979146a293c00d8433250624ec0b4846f033e3b740d983cf1e61009e01384910002004c01d80e3003e168434b803101820d141658038807700ec013865b263e124400081c900620d3451a801b127500ee013926d0a4600c401cc11f0161009e12d800121521244000828b24b200040c180130b420a2c291824f003e0b0415d871f2686009a01bc221261d00c614a800e805b0c4422a830f08320b34900805c804b0004785401f8026094a00ec071233100469c482f6801f02fc008801d19aa003c6388f03191a007c66b809f171e242c1f2845318962f142648b76803f038400880010271003e0078341002202fc009801f05b6027a00fc6750021003e00f801d00260d040088001001e16840a4815d162633541178137079a3f641ef8c8d04624a0c5bb401f8022087c00ec011000202fc09780c1023a003c0418b7719ae007463890df2492323200ec0130022000405f812f045e030408e8b7719ae05ac00780831e060d2c38d8627033e03dc0428f4a802300740088a30803b2c4c6548013045e0f4c66385d70036305c6bf8a30802302fc00d8001026a004c117807f1952331c12d8c1716ee0f4c05d842306521d740f1400f817e003600080b4800f0e7c8da4005807a025c03380910139000e01981fe8003004400e80a1001a01e400781f5001e0014000800308ae001c00e800d00f207ac009925919de4e7c11591110c22020a007c0010006001400e801308ae028484a926d24fa035446440058002000c22c801d01420404169800524fa4252002c0010006116422b801d0142001438d921501aa003c36f40058002116408082d308ae004400e8013045e003403f80bd0056085406a85690912170c0024011803a01ec00080bd093a0742007c6d900020074050800d00f202f492f800504f208ec10b4005803a004c2d0807b001a01e400081eb2742014a001c0010222003c13c801d0002028400180bd04321274006807903d60012007c003003a000405e8219093a0444050800d00f207ac36f86e9000b08940fa4003803a000405e90050222001c0508003002608bc006807f0da600dc25e80ad0c5e18dc35380f50d360c3c3b382ab10be0014936914c800b0074009822f001a01fc06a80ce8007003403c80010026008416180110006049c36e802d007e0fc2001c01100020b0c0318013045e003403f80a1001e05ec00280250006103c6c140058586044422b801e8007004400082c3002608bc006807f02f6003c050802100f20094002849d000645340fa82d307e21b4c3b3400380020034009822f00fe0044050800f058605ec0128005017a07ac38e800301e10096161801302e6007e1f8914c8023000403180bd00262f3c09d814502a6218400885a113ca007c6df8101000a10540c4806d0085004621b80010276054c0a2802100c602f409380390db6360c4f48500801b000405e8013001a018c01082c3004a0044093818b0dba00b401d8031007f00b405e8457294208643b68395034a496415d403b858600840318087027605f43b383f0802300fc0098001001a0094161802100c6028400880870ffe080409d817d0e3a010405386d30ece00ea008c0130002003401282c3008e054c0aa85a129420fc40084047807e004c000800d004a0b0c03180bd03d6000c0e88d1b043200148f6841508ae1d844b4806d00860fc40af840501aa3924058871b04c9010e00080210026009428086d91ad9000e031806b0006079c434403f8026000400680250586018c05e812b020236f4088808708ae00fc01c80a1003e16840ab803b87e2101474a401f80c607ac064801e8073000408884570256021c00980250586008409386dd005a00c61f8837b06be233c0d2402d858200c415f4025829a00e445d951f02010036006801d81020002006c001017a07ac009807b001a1724012801d042e049424e82252552020c02986d30db200b200ec07b000207ac00680a1000e004c01b801d0076225416992f900864e840fa4043803a001c006803700760b4c97c8013112a02846dd81f48077000405080bd03d6346c1129094803b001c03d8001017a07ac00685c9007600dc0098025003a028436f80431a3614cc324830b0aa607cc12140438142001c00680370dbe4f04009807b000202f40f585c9112a0b4c0db851903e900ee0098025003a) (q (ReplayFast.packedGroup 5 0x38405880bd1b7608bc1df802b1eba02140e9839b10ea0064812400d800e038400093fb0305001e000800b01c202c400392ef047a038400392ef01c600cc0e2400781c2003400793fb016a1b44003400d8016038405880bd001a0fd415586970062126c00e80a500a9003607080b10016038405e80030d2e116c24d80548017038405e86b3033e0e441c583990016003400a801700d249f407140178002038405e86b30016067c1c8838b0732003405a801581be035c93e80c4801b0384340807280170384005876d0002060a005c0df01ae12741014003801a3dcc0014007900a088c05b8f608007000c009809d0002017c0018001016a04fc009809d001a1b4401780e3011a19fc3418029000e02f409080c2800f003401680168007004c04e800d0002007c0018007004209240698f15011a1b1c18240078006007c009809d000252841fa80fc8007007c070800d0aae346c0018013003e155c5a19301000e020c04e800d0002006c00a800b29ce01bc012810b045a27740968739011e41ca00dd2530ec6095c0ec400780260274000801b00464dc4929800703b1008e0418013013a00041b182488037007c009809d0016006c010c00101a6051c124401b80160054006801f00260274000807d2602155c0378413004a008c0c38e55209e02a482e4003887e006c03194cd0026027400780010042017c9298057033a000a010c013013a008400680010106007c2c38115257600dc980937124a62d0c2ab825d21d2009c1fa81d4806f020c2c38013013a000412440178026005a013c00d00260eb4968812c804b007c006801307ea0fdc0cc80770d99008e0068013075a50cc096401787ea04b4011400d801a000400980170172114c05a838d2942007a00bc00d017e004c04e80010082001400f819703dd003607b800f0002004c117809d03c2436c1468e5a801300040ee40078002092c0418025002608bc9cf82f90c69001684a8013000a00240008017007a027449180972a3e019c00382b5007200349cf803700020024491817f004d00e6004803d283d00de8c7919f06d64662006c00d21ea3f848868fa52346467c01b9130801b00341cf8fa91fca443c8d7903f226e00de1108b88801b46e47d9911521f63f9c89f80e70cf64cda003c009007a025c033809d000a0004003812f06b60ae2003c007001200f404b80672a3e248c0028001002e3ff41a3800d25f600e4117887f02da05ac01b8f411fc23f2414a8383073e03ac1074037835645548ae8037220d001e004803d012e248c00080f3045e49f49cf90a500760efc003837c800b00240028013055e0272002c0130012) (ReplayFast.packedGroup 4 0x30002011405f80ae8007001c06b8009000a004c07080bd00060ebc0cf8175019e0e6c7fa8fed020e043c0868f431c8e35d476d4009800a038405e8a35069a0392003c009000b004c00280e1017a000c00a800b01ee164400384550022097c02d400b81c202c4117800f0016288c2bf800d25961eac406801901b600040b58005002e006c7a487291f4e128c499401b81be3d9a00cc69100fe0c6414a8060802f002c007822f001a03840588a2325961eac3ad80db0d860c52005c0150006003411780e1016205ac00280bd0b6e19f43d4855d07a6070400b800b00f21acc2c8800704be0af415f86d102350056006822f01c202c40b58005017a067c38d8015002f0f4c7f7401598fe0a7c495400d800a038405880bd16c608bc4e483d30016003422a80e1017a0004001800704be004402d8591036a061a008c00304be115407080bd28ca0e8c2c8888e801b08bc05e80e1033e1c6c5ad816d225d002e05e80f7010a3d52003c00301c202f4a3b87670b220c22002c00101c200142d08007006a49b417b400781c223841a740058002001c00280e125d20042002c00701c202f406f823f0009001e005800701be0012003c00b000e01a40024007801a001c005818300ea)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31896 : (runProg 6 (evenMask 217) (s31896,get4 s31896 0) p31896).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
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
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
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
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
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
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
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
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4309 := (m.poolC true [19, 62] [16] 0 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [12] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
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
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6167 := (m.poolC false [6, 63] [60] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6235 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6299 := (m.poolC false [15, 18] [60] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [12] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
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
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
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
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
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
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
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
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  intro h16 h34 h60 h63 h64 h72 h80 h88 h100 h102 h103 h120 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s31896 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3644,(R Z7308 u88 88),(R u1 Z3 1)⟩,⟨(R Z719 u80 80),(R Z4821 u72 72),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1473 29),(R (R Z5463 u63 63) u127 127),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6586,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z160,(R Z4004 u72 72),(R (R Z7441 u16 16) u80 80),Z160⟩,⟨Z994,(R (R Z5001 u63 63) u127 127),Z994,Z994⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5664 u100 100) u103 103),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2604 113),(R Z6820 u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z357,Z4350,(R Z7576 u88 88),Z357⟩,⟨Z1155,(R Z5150 u100 100),Z1155,Z1155⟩,⟨Z2107,Z6034,Z2107,Z2107⟩,⟨(R u126 Z2989 126),Z6954,(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨Z543,(R (R Z4692 u63 63) u127 127),(R (R Z7758 u34 34) u64 64),Z543⟩,⟨Z1380,Z5313,Z1380,Z1380⟩,⟨Z2253,(R (R Z6315 u16 16) u80 80),Z2253,Z2253⟩,⟨Z3412,(R Z7107 u88 88),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3691,Z7367,(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4854 u72 72),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1501 29),(R (R Z5502 u63 63) u127 127),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R Z2487 u80 80),Z6690,(R Z2487 u80 80),(R Z2487 u80 80)⟩⟩,⟨⟨(R u1 Z195 1),Z4104,(R (R Z7458 u16 16) u80 80),(R u1 Z195 1)⟩,⟨Z1015,Z5037,Z1015,Z1015⟩,⟨(R Z1815 u100 100),(R Z5720 u102 102),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2713 113),Z6848,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4420 u63 63) u127 127),(R (R Z7643 u34 34) u88 88),(R u65 Z441 65)⟩,⟨Z1207,Z5194,Z1207,Z1207⟩,⟨Z2175,Z6090,Z2175,Z2175⟩,⟨(R u60 Z3055 60),(R Z6996 u34 34),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z562,(R Z4752 u72 72),Z7794,Z562⟩,⟨Z1407,(R (R Z5351 u63 63) u127 127),Z1407,Z1407⟩,⟨(R (R Z2292 u100 100) u124 124),(R Z6362 u34 34),(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩,⟨Z3456,Z7139,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3759,(R (R Z7404 u16 16) u80 80),(R u65 Z67 65)⟩,⟨Z924,(R Z4913 u103 103),Z924,Z924⟩,⟨Z1553,(R (R (R Z5550 u63 63) u100 100) u127 127),Z1553,Z1553⟩,⟨(R u113 Z2516 113),Z6742,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z268,(R (R Z4187 u63 63) u127 127),(R (R Z7476 u16 16) u80 80),Z268⟩,⟨(R Z1041 u88 88),(R Z5079 u102 102),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u45 Z1886 45),(R (R (R Z5778 u63 63) u100 100) u127 127),(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R u126 Z2778 126),(R Z6883 u64 64),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨Z488,(R Z4522 u103 103),(R (R Z7684 u64 64) u88 88),Z488⟩,⟨Z1307,(R Z5226 u102 102),Z1307,Z1307⟩,⟨Z2203,Z6158,Z2203,Z2203⟩,⟨(R u126 (R Z3207 u125 125) 126),(R Z7052 u64 64),(R u126 (R Z3207 u125 125) 126),(R u126 (R Z3207 u125 125) 126)⟩⟩,⟨⟨(R Z590 u16 16),(R Z4773 u72 72),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u60 Z1423 60),(R (R (R Z5389 u63 63) u102 102) u127 127),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u109 Z2321 109),Z6438,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3505,(R (R Z7195 u16 16) u80 80),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3854,(R (R (R Z7425 u16 16) u80 80) u88 88),(R u1 Z104 1)⟩,⟨Z968,Z4955,Z968,Z968⟩,⟨(R Z1628 u64 64),(R (R Z5608 u100 100) u102 102),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2554 113),(R (R Z6788 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z315,Z4270,(R Z7505 u88 88),Z315⟩,⟨Z1114,(R Z5119 u103 103),Z1114,Z1114⟩,⟨Z2030,Z5954,Z2030,Z2030⟩,⟨(R u120 (R Z2889 u88 88) 120),(R (R Z6933 u16 16) u80 80),(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩,⟨⟨Z510,(R Z4603 u102 102),(R Z7734 u34 34),Z510⟩,⟨Z1348,Z5263,Z1348,Z1348⟩,⟨Z2237,Z6258,Z2237,Z2237⟩,⟨Z3351,(R (R Z7078 u16 16) u80 80),Z3351,Z3351⟩⟩,⟨⟨(R Z616 u80 80),(R Z4800 u72 72),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1445,(R Z5433 u100 100),Z1445,Z1445⟩,⟨(R u109 Z2362 109),Z6510,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3575,(R Z7264 u64 64),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3652,Z7313,(R u1 Z18 1)⟩,⟨Z724,(R (R Z4828 u72 72) u100 100),Z724,Z724⟩,⟨(R u29 Z1483 29),(R (R Z5473 u102 102) u103 103),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2466,Z6602,Z2466,Z2466⟩⟩,⟨⟨Z164,(R (R (R Z4047 u63 63) u72 72) u127 127),(R (R (R Z7445 u16 16) u34 34) u80 80),Z164⟩,⟨Z998,(R (R Z5013 u100 100) u103 103),Z998,Z998⟩,⟨(R (R Z1760 u100 100) u102 102),(R (R (R Z5679 u63 63) u102 102) u127 127),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u113 Z2614 113),(R Z6829 u34 34),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z365,(R (R Z4368 u63 63) u127 127),(R (R Z7596 u34 34) u64 64),Z365⟩,⟨Z1186,(R Z5159 u102 102),Z1186,Z1186⟩,⟨(R u109 Z2121 109),(R (R Z6043 u16 16) u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2999,Z6966,Z2999,Z2999⟩⟩,⟨⟨Z547,(R Z4734 u72 72),Z7770,Z547⟩,⟨Z1388,(R Z5317 u100 100),Z1388,Z1388⟩,⟨Z2257,(R (R Z6323 u16 16) u80 80),Z2257,Z2257⟩,⟨Z3424,(R Z7111 u88 88),Z3424,Z3424⟩⟩⟩,⟨⟨⟨Z35,Z3712,Z7377,Z35⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4861 u72 72) u100 100),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1506 29),(R Z5524 u103 103),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2502 49),(R Z6719 u88 88),(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨(R u65 Z227 65),Z4128,(R (R Z7462 u16 16) u80 80),(R u65 Z227 65)⟩,⟨Z1023,Z5057,Z1023,Z1023⟩,⟨Z1825,(R (R (R Z5731 u63 63) u103 103) u127 127),Z1825,Z1825⟩,⟨(R Z2731 u125 125),(R Z6855 u64 64),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z459,(R (R Z4466 u63 63) u127 127),(R (R (R Z7651 u34 34) u64 64) u88 88),Z459⟩,⟨Z1215,(R Z5200 u103 103),Z1215,Z1215⟩,⟨Z2180,Z6106,Z2180,Z2180⟩,⟨(R u60 Z3062 60),Z7004,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z567,(R Z4756 u72 72),(R Z7802 u64 64),Z567⟩,⟨Z1411,(R (R Z5362 u63 63) u127 127),Z1411,Z1411⟩,⟨(R u45 Z2298 45),Z6382,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3463,(R Z7151 u64 64),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3763,(R (R Z7409 u16 16) u80 80),(R u65 Z71 65)⟩,⟨Z930,(R (R Z4920 u63 63) u127 127),Z930,Z930⟩,⟨(R u29 Z1564 29),(R Z5561 u103 103),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2521 113),Z6768,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z290,Z4198,(R (R (R Z7482 u16 16) u64 64) u80 80),Z290⟩,⟨(R u93 Z1076 93),Z5090,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1945 u34 34),(R Z5796 u102 102),(R Z1945 u34 34),(R Z1945 u34 34)⟩,⟨(R (R Z2839 u103 103) u127 127),Z6892,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z496,Z4536,(R Z7691 u34 34),Z496⟩,⟨Z1327,(R (R Z5234 u63 63) u127 127),Z1327,Z1327⟩,⟨Z2211,Z6178,Z2211,Z2211⟩,⟨(R u126 (R u120 Z3305 120) 126),Z7061,(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨Z595,(R (R (R Z4783 u63 63) u72 72) u127 127),Z595,Z595⟩,⟨Z1427,(R (R Z5402 u63 63) u127 127),Z1427,Z1427⟩,⟨(R (R u109 Z2328 109) u125 125),(R (R Z6454 u34 34) u88 88),(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,⟨Z3527,(R Z7226 u64 64),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3861,(R (R (R Z7429 u16 16) u80 80) u88 88),(R u65 Z118 65)⟩,⟨Z979,Z4961,Z979,Z979⟩,⟨(R (R Z1632 u16 16) u64 64),(R Z5619 u102 102),(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u113 Z2558 113),Z6793,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z323,Z4313,(R Z7522 u34 34),Z323⟩,⟨Z1121,(R Z5129 u102 102),Z1121,Z1121⟩,⟨Z2035,Z5974,Z2035,Z2035⟩,⟨(R u49 Z2907 49),(R (R Z6937 u16 16) u80 80),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z518,(R Z4627 u103 103),(R Z7739 u34 34),Z518⟩,⟨Z1355,(R (R (R Z5276 u63 63) u100 100) u127 127),Z1355,Z1355⟩,⟨Z2241,Z6278,Z2241,Z2241⟩,⟨Z3357,Z7082,Z3357,Z3357⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4804 u72 72) u102 102),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1453,Z5438,Z1453,Z1453⟩,⟨(R u45 Z2384 45),(R Z6534 u34 34),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3591,(R (R Z7293 u16 16) u80 80),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3672,(R Z7341 u88 88),(R u65 Z22 65)⟩,⟨(R Z748 u16 16),(R Z4838 u72 72),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1487 93),(R (R (R Z5480 u63 63) u102 102) u127 127),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2473,Z6622,Z2473,Z2473⟩⟩,⟨⟨Z175,Z4070,(R (R (R Z7449 u16 16) u34 34) u80 80),Z175⟩,⟨Z1002,(R (R Z5021 u102 102) u103 103),Z1002,Z1002⟩,⟨Z1765,(R (R Z5697 u63 63) u127 127),Z1765,Z1765⟩,⟨Z2628,Z6833,Z2628,Z2628⟩⟩,⟨⟨(R Z374 u16 16),(R Z4382 u100 100),Z7612,(R Z374 u16 16)⟩,⟨(R Z1197 u88 88),(R Z5167 u103 103),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R Z2157 u34 34),Z6058,(R Z2157 u34 34),(R Z2157 u34 34)⟩,⟨(R Z3025 u63 63),(R Z6974 u88 88),(R Z3025 u63 63),(R Z3025 u63 63)⟩⟩,⟨⟨Z554,(R Z4739 u72 72),Z7776,Z554⟩,⟨Z1392,Z5322,Z1392,Z1392⟩,⟨(R u60 Z2261 60),(R (R Z6338 u16 16) u80 80),(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨Z3432,Z7121,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3719,(R Z7387 u64 64),(R u1 Z40 1)⟩,⟨Z905,(R (R (R (R Z4882 u63 63) u72 72) u103 103) u127 127),Z905,Z905⟩,⟨(R u93 Z1529 93),(R Z5532 u100 100),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2508 113),Z6725,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z244,Z4146,(R (R Z7466 u16 16) u80 80),Z244⟩,⟨Z1030,Z5066,Z1030,Z1030⟩,⟨Z1835,(R (R Z5742 u63 63) u127 127),Z1835,Z1835⟩,⟨(R (R Z2756 u56 56) u62 62),(R Z6862 u64 64),(R (R Z2756 u56 56) u62 62),(R (R Z2756 u56 56) u62 62)⟩⟩,⟨⟨Z466,Z4470,(R (R Z7659 u64 64) u88 88),Z466⟩,⟨Z1254,Z5208,Z1254,Z1254⟩,⟨Z2185,(R Z6122 u88 88),Z2185,Z2185⟩,⟨(R (R u60 Z3075 60) u64 64),(R Z7015 u64 64),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨Z574,(R Z4761 u72 72),(R Z7817 u64 64),Z574⟩,⟨Z1415,Z5368,Z1415,Z1415⟩,⟨(R u45 Z2304 45),(R Z6398 u64 64),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3489,Z7161,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3794,(R (R Z7415 u16 16) u80 80),(R u1 Z90 1)⟩,⟨Z934,Z4932,Z934,Z934⟩,⟨(R u93 Z1581 93),(R (R Z5576 u63 63) u127 127),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2526 49),(R (R Z6780 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),(R Z4222 u103 103),(R (R (R Z7488 u16 16) u64 64) u80 80),(R (R Z297 u72 72) u102 102)⟩,⟨(R u93 Z1088 93),Z5096,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1983,(R (R (R Z5810 u63 63) u102 102) u127 127),Z1983,Z1983⟩,⟨(R u120 Z2871 120),(R (R Z6902 u16 16) u80 80),(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨Z501,(R (R Z4556 u100 100) u102 102),Z7699,Z501⟩,⟨Z1331,Z5242,Z1331,Z1331⟩,⟨Z2220,Z6202,Z2220,Z2220⟩,⟨Z3319,(R (R Z7069 u16 16) u80 80),Z3319,Z3319⟩⟩,⟨⟨Z605,(R Z4787 u72 72),Z605,Z605⟩,⟨(R u60 Z1431 60),Z5420,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u45 Z2333 45),(R Z6470 u88 88),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3536,(R Z7231 u88 88),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3875,(R (R (R (R Z7433 u16 16) u64 64) u80 80) u88 88),(R u65 Z128 65)⟩,⟨Z985,Z4979,Z985,Z985⟩,⟨(R Z1655 u80 80),(R (R (R Z5631 u63 63) u103 103) u127 127),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2578 49),Z6800,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z347 u72 72),Z4318,Z7533,(R Z347 u72 72)⟩,⟨(R Z1142 u88 88),(R (R Z5137 u63 63) u127 127),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2043,Z5994,Z2043,Z2043⟩,⟨(R u113 Z2933 113),(R (R Z6943 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z525,(R (R (R Z4647 u63 63) u103 103) u127 127),(R Z7745 u34 34),Z525⟩,⟨Z1359,(R Z5280 u102 102),Z1359,Z1359⟩,⟨(R u60 Z2245 60),(R (R Z6299 u16 16) u80 80),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨Z3375,Z7089,Z3375,Z3375⟩⟩,⟨⟨Z671,(R (R (R Z4812 u63 63) u72 72) u127 127),Z671,Z671⟩,⟨(R Z1462 u124 124),(R Z5446 u103 103),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u45 Z2397 45),(R Z6550 u34 34),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3614,(R (R (R Z7297 u16 16) u34 34) u80 80),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3680,(R Z7353 u34 34),(R u65 Z26 65)⟩,⟨(R Z773 u80 80),(R (R (R Z4848 u63 63) u72 72) u127 127),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1493 93),Z5488,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R Z2483 u80 80),Z6658,(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨(R (R Z190 u72 72) u100 100),(R Z4084 u100 100),(R (R Z7454 u16 16) u80 80),(R (R Z190 u72 72) u100 100)⟩,⟨Z1006,(R (R (R Z5028 u63 63) u102 102) u127 127),Z1006,Z1006⟩,⟨Z1789,(R Z5712 u100 100),Z1789,Z1789⟩,⟨(R u120 Z2667 120),(R Z6840 u34 34),(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨(R Z379 u16 16),(R Z4392 u103 103),(R (R Z7633 u34 34) u88 88),(R Z379 u16 16)⟩,⟨Z1202,(R (R Z5177 u63 63) u127 127),Z1202,Z1202⟩,⟨Z2164,Z6074,Z2164,Z2164⟩,⟨(R (R Z3047 u124 124) u127 127),(R (R Z6981 u64 64) u88 88),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z558,(R (R Z4743 u72 72) u103 103),(R Z7781 u64 64),Z558⟩,⟨Z1396,Z5335,Z1396,Z1396⟩,⟨Z2275,(R (R (R Z6346 u16 16) u64 64) u80 80),Z2275,Z2275⟩,⟨Z3451,(R Z7130 u34 34),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3735,(R (R Z7400 u16 16) u80 80),(R u65 Z63 65)⟩,⟨Z920,Z4904,Z920,Z920⟩,⟨(R u126 (R u93 Z1533 93) 126),Z5537,(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R u113 Z2512 113),Z6735,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z262,(R Z4158 u103 103),(R (R Z7470 u16 16) u80 80),Z262⟩,⟨(R Z1037 u88 88),Z5073,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R Z1840 u34 34),(R (R (R (R Z5760 u63 63) u100 100) u102 102) u127 127),(R Z1840 u34 34),(R Z1840 u34 34)⟩,⟨(R u126 Z2769 126),Z6871,(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨Z477,(R (R Z4509 u63 63) u127 127),(R Z7667 u88 88),Z477⟩,⟨(R u93 Z1287 93),Z5216,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2189,Z6138,Z2189,Z2189⟩,⟨(R u126 Z3195 126),(R Z7030 u64 64),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z581,(R Z4769 u72 72),(R Z7841 u64 64),Z581⟩,⟨Z1419,(R Z5377 u100 100),Z1419,Z1419⟩,⟨(R u109 Z2314 109),Z6418,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3498,(R (R Z7188 u16 16) u80 80),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3813,(R (R Z7421 u16 16) u80 80),(R u1 Z100 1)⟩,⟨Z959,Z4941,Z959,Z959⟩,⟨(R u93 Z1593 93),(R (R Z5597 u63 63) u127 127),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2550 113),(R (R Z6784 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z308,(R (R Z4252 u63 63) u127 127),Z7494,Z308⟩,⟨Z1106,Z5109,Z1106,Z1106⟩,⟨Z1996,(R (R (R Z5831 u63 63) u103 103) u127 127),Z1996,Z1996⟩,⟨(R u120 Z2878 120),Z6909,(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨Z506,(R (R (R Z4587 u63 63) u100 100) u127 127),Z7716,Z506⟩,⟨Z1342,Z5253,Z1342,Z1342⟩,⟨Z2229,Z6238,Z2229,Z2229⟩,⟨Z3333,(R (R Z7073 u16 16) u80 80),Z3333,Z3333⟩⟩,⟨⟨(R Z612 u80 80),(R (R Z4791 u72 72) u103 103),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1440,Z5425,Z1440,Z1440⟩,⟨(R u109 Z2356 109),(R (R Z6490 u64 64) u88 88),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3550,(R Z7238 u34 34),Z3550,Z3550⟩⟩⟩,⟨⟨⟨Z141,(R Z3991 u72 72),(R (R Z7437 u16 16) u80 80),Z141⟩,⟨Z990,Z4986,Z990,Z990⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5646 u63 63) u127 127),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2589 49),Z6811,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R Z4334 u102 102),Z7547,(R (R Z351 u72 72) u103 103)⟩,⟨Z1146,Z5143,Z1146,Z1146⟩,⟨(R Z2055 u56 56),Z6014,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨Z2946,(R Z6949 u34 34),Z2946,Z2946⟩⟩,⟨⟨Z536,Z4655,(R Z7752 u34 34),Z536⟩,⟨Z1370,Z5292,Z1370,Z1370⟩,⟨Z2249,(R (R Z6307 u16 16) u80 80),Z2249,Z2249⟩,⟨Z3393,(R Z7094 u64 64),Z3393,Z3393⟩⟩,⟨⟨(R Z695 u16 16),(R (R Z4816 u72 72) u100 100),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1468 29),(R Z5456 u103 103),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2435,(R (R Z6566 u34 34) u64 64),Z2435,Z2435⟩,⟨Z3618,(R (R Z7301 u16 16) u80 80),Z3618,Z3618⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3645,Z7309,(R u1 Z8 1)⟩,⟨(R Z720 u80 80),(R (R (R Z4825 u63 63) u72 72) u127 127),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1474 29),(R (R Z5464 u100 100) u102 102),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6590,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z161,(R (R Z4010 u72 72) u100 100),(R (R Z7442 u16 16) u80 80),Z161⟩,⟨Z995,(R Z5004 u103 103),Z995,Z995⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z5671 u63 63) u100 100) u127 127),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2605 113),(R Z6822 u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z359,(R (R Z4365 u63 63) u127 127),(R (R Z7577 u64 64) u88 88),Z359⟩,⟨Z1158,(R Z5152 u100 100),Z1158,Z1158⟩,⟨(R u109 Z2110 109),Z6038,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u126 Z2990 126),(R Z6958 u64 64),(R u126 Z2990 126),(R u126 Z2990 126)⟩⟩,⟨⟨Z544,(R (R Z4707 u63 63) u127 127),(R (R Z7765 u34 34) u64 64),Z544⟩,⟨Z1383,Z5314,Z1383,Z1383⟩,⟨(R u60 Z2254 60),(R (R Z6318 u16 16) u80 80),(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨Z3413,(R (R Z7108 u34 34) u88 88),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3699,(R Z7369 u64 64),(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z4858 u63 63) u72 72) u127 127),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1502 29),(R Z5512 u102 102),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2490 49),Z6694,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z218,(R (R Z4118 u63 63) u127 127),(R (R Z7459 u16 16) u80 80),Z218⟩,⟨Z1017,(R (R Z5041 u63 63) u127 127),Z1017,Z1017⟩,⟨(R Z1817 u103 103),(R (R (R Z5724 u63 63) u102 102) u127 127),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2714 113),Z6849,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z446 65),Z4422,(R (R Z7644 u34 34) u88 88),(R u65 Z446 65)⟩,⟨Z1209,Z5196,Z1209,Z1209⟩,⟨Z2176,Z6094,Z2176,Z2176⟩,⟨(R u60 Z3056 60),(R (R Z7000 u34 34) u64 64),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z563,(R Z4753 u72 72),(R Z7795 u64 64),Z563⟩,⟨Z1408,Z5352,Z1408,Z1408⟩,⟨(R (R Z2293 u100 100) u124 124),Z6366,(R (R Z2293 u100 100) u124 124),(R (R Z2293 u100 100) u124 124)⟩,⟨Z3458,Z7143,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3760,(R (R Z7405 u16 16) u80 80),(R u65 Z68 65)⟩,⟨Z925,Z4914,Z925,Z925⟩,⟨(R u29 Z1554 29),(R Z5554 u102 102),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2517 113),(R Z6747 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z270,(R (R Z4188 u63 63) u127 127),(R (R Z7477 u16 16) u80 80),Z270⟩,⟨Z1042,Z5081,Z1042,Z1042⟩,⟨(R u109 Z1917 109),(R (R (R Z5782 u63 63) u100 100) u127 127),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2787,(R (R Z6886 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨Z489,Z4529,(R Z7688 u34 34),Z489⟩,⟨Z1321,(R Z5227 u103 103),Z1321,Z1321⟩,⟨Z2204,Z6162,Z2204,Z2204⟩,⟨(R u126 (R Z3208 u125 125) 126),(R (R Z7053 u16 16) u80 80),(R u126 (R Z3208 u125 125) 126),(R u126 (R Z3208 u125 125) 126)⟩⟩,⟨⟨(R Z591 u16 16),(R (R Z4774 u72 72) u100 100),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1424,(R Z5392 u103 103),Z1424,Z1424⟩,⟨(R u109 Z2322 109),Z6442,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3506,(R (R Z7199 u16 16) u80 80),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3856,(R (R (R Z7426 u16 16) u80 80) u88 88),(R u65 Z115 65)⟩,⟨Z969,(R Z4957 u102 102),Z969,Z969⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z5610 u100 100),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2555 113),(R (R Z6790 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z318,(R (R Z4309 u63 63) u127 127),(R Z7506 u88 88),Z318⟩,⟨Z1116,Z5122,Z1116,Z1116⟩,⟨Z2031,Z5958,Z2031,Z2031⟩,⟨(R u120 (R Z2890 u88 88) 120),(R (R (R Z6934 u16 16) u80 80) u88 88),(R u120 (R Z2890 u88 88) 120),(R u120 (R Z2890 u88 88) 120)⟩⟩,⟨⟨Z511,(R (R (R Z4619 u63 63) u102 102) u127 127),(R Z7735 u34 34),Z511⟩,⟨Z1349,(R (R Z5267 u63 63) u127 127),Z1349,Z1349⟩,⟨Z2238,Z6262,Z2238,Z2238⟩,⟨Z3352,(R (R Z7079 u16 16) u80 80),Z3352,Z3352⟩⟩,⟨⟨(R Z617 u80 80),(R Z4801 u72 72),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1447,(R Z5434 u102 102),Z1447,Z1447⟩,⟨(R u126 (R u109 Z2365 109) 126),Z6518,(R u126 (R u109 Z2365 109) 126),(R u126 (R u109 Z2365 109) 126)⟩,⟨Z3578,Z7267,Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3653,Z7314,(R u65 Z19 65)⟩,⟨(R Z745 u16 16),(R (R Z4830 u72 72) u103 103),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1484 93),(R Z5474 u102 102),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2467,Z6606,Z2467,Z2467⟩⟩,⟨⟨Z165,(R (R (R Z4048 u63 63) u72 72) u127 127),(R (R (R Z7446 u16 16) u34 34) u80 80),Z165⟩,⟨Z999,(R Z5014 u100 100),Z999,Z999⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z5682 u103 103),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u113 Z2615 113),Z6830,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z366,Z4370,Z7599,Z366⟩,⟨Z1193,(R Z5160 u102 102),Z1193,Z1193⟩,⟨(R u109 Z2122 109),Z6046,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u60 Z3002 60),(R Z6970 u64 64),(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩,⟨⟨Z548,(R Z4736 u72 72),Z7773,Z548⟩,⟨Z1389,(R Z5318 u102 102),Z1389,Z1389⟩,⟨(R u60 Z2258 60),(R (R Z6326 u16 16) u80 80),(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨Z3427,(R Z7112 u88 88),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3715,Z7380,(R u1 Z36 1)⟩,⟨Z883,(R (R (R (R Z4867 u63 63) u72 72) u100 100) u127 127),Z883,Z883⟩,⟨(R u29 Z1508 29),Z5526,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2505 49),Z6722,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u65 Z232 65),Z4130,(R (R Z7463 u16 16) u80 80),(R u65 Z232 65)⟩,⟨Z1024,Z5058,Z1024,Z1024⟩,⟨Z1826,Z5733,Z1826,Z1826⟩,⟨Z2734,Z6856,Z2734,Z2734⟩⟩,⟨⟨Z460,(R (R Z4467 u63 63) u127 127),(R Z7653 u88 88),Z460⟩,⟨Z1218,Z5201,Z1218,Z1218⟩,⟨Z2182,(R (R Z6110 u16 16) u80 80),Z2182,Z2182⟩,⟨(R u60 Z3066 60),(R Z7008 u64 64),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨Z568,(R Z4757 u72 72),Z7805,Z568⟩,⟨Z1412,(R Z5364 u102 102),Z1412,Z1412⟩,⟨(R u45 Z2300 45),Z6386,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3464,Z7152,Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z87,Z3764,(R (R (R Z7410 u16 16) u64 64) u80 80),Z87⟩,⟨Z931,Z4922,Z931,Z931⟩,⟨(R u29 Z1565 29),(R (R (R Z5565 u63 63) u103 103) u127 127),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2522,Z6772,Z2522,Z2522⟩⟩,⟨⟨(R Z294 u72 72),Z4202,(R (R Z7484 u16 16) u80 80),(R Z294 u72 72)⟩,⟨(R u93 Z1077 93),(R Z5092 u100 100),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1946 u34 34),(R Z5797 u102 102),(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨(R u120 Z2867 120),Z6894,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z497,(R (R Z4549 u63 63) u127 127),(R Z7695 u34 34),Z497⟩,⟨Z1328,(R Z5237 u100 100),Z1328,Z1328⟩,⟨Z2212,(R Z6186 u88 88),Z2212,Z2212⟩,⟨(R u126 Z3306 126),Z7066,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z599,(R Z4784 u72 72),Z599,Z599⟩,⟨(R u60 Z1428 60),(R (R Z5407 u63 63) u127 127),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨Z2329,(R Z6458 u88 88),Z2329,Z2329⟩,⟨Z3528,(R Z7227 u88 88),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3864,(R (R (R Z7430 u16 16) u80 80) u88 88),(R u65 Z125 65)⟩,⟨Z980,(R (R Z4965 u63 63) u127 127),Z980,Z980⟩,⟨Z1639,(R Z5620 u102 102),Z1639,Z1639⟩,⟨Z2574,Z6795,Z2574,Z2574⟩⟩,⟨⟨Z325,Z4314,(R Z7524 u34 34),Z325⟩,⟨Z1127,(R Z5130 u103 103),Z1127,Z1127⟩,⟨Z2037,Z5978,Z2037,Z2037⟩,⟨(R u113 Z2921 113),(R (R Z6938 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z519,(R Z4628 u103 103),(R (R Z7740 u34 34) u64 64),Z519⟩,⟨Z1356,(R (R Z5277 u102 102) u103 103),Z1356,Z1356⟩,⟨Z2242,Z6286,Z2242,Z2242⟩,⟨Z3359,(R Z7083 u88 88),Z3359,Z3359⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4805 u72 72) u103 103),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1456,(R (R Z5442 u63 63) u127 127),Z1456,Z1456⟩,⟨(R u45 Z2386 45),(R Z6538 u34 34),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3593,(R (R Z7294 u16 16) u80 80),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3674,Z7344,(R u65 Z23 65)⟩,⟨Z750,(R (R Z4840 u72 72) u102 102),Z750,Z750⟩,⟨(R u93 Z1489 93),(R Z5481 u103 103),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2475,(R Z6626 u64 64),Z2475,Z2475⟩⟩,⟨⟨Z181,Z4074,(R (R (R Z7451 u16 16) u34 34) u80 80),Z181⟩,⟨Z1003,(R Z5022 u102 102),Z1003,Z1003⟩,⟨Z1770,(R (R Z5701 u63 63) u127 127),Z1770,Z1770⟩,⟨(R u60 Z2648 60),Z6837,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R Z375 u16 16),(R Z4385 u102 102),Z7616,(R Z375 u16 16)⟩,⟨(R Z1198 u88 88),(R (R (R Z5171 u63 63) u103 103) u127 127),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R Z2158 u34 34),(R Z6062 u34 34),(R Z2158 u34 34),(R Z2158 u34 34)⟩,⟨Z3041,(R Z6975 u88 88),Z3041,Z3041⟩⟩,⟨⟨Z555,(R Z4740 u72 72),Z7778,Z555⟩,⟨Z1393,(R (R Z5326 u63 63) u127 127),Z1393,Z1393⟩,⟨(R u60 Z2262 60),(R (R Z6341 u16 16) u80 80),(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨Z3433,Z7122,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3721,Z7395,(R u1 Z41 1)⟩,⟨Z906,(R (R (R Z4888 u63 63) u72 72) u127 127),Z906,Z906⟩,⟨(R u126 (R u93 Z1530 93) 126),(R Z5534 u103 103),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R u113 Z2509 113),(R Z6730 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z247,(R Z4152 u100 100),(R (R (R Z7467 u16 16) u64 64) u80 80),Z247⟩,⟨Z1031,Z5067,Z1031,Z1031⟩,⟨Z1836,(R (R Z5746 u63 63) u127 127),Z1836,Z1836⟩,⟨(R Z2757 u56 56),Z6863,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z471,(R Z4476 u100 100),(R Z7662 u88 88),Z471⟩,⟨(R u29 Z1255 29),Z5211,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2186,Z6126,Z2186,Z2186⟩,⟨(R (R u60 Z3077 60) u64 64),Z7017,(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨Z575,(R Z4763 u72 72),Z7821,Z575⟩,⟨Z1416,(R (R Z5372 u63 63) u127 127),Z1416,Z1416⟩,⟨(R u45 Z2306 45),(R Z6402 u88 88),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3491,(R Z7162 u64 64),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3799,(R (R Z7417 u16 16) u80 80),(R u1 Z91 1)⟩,⟨Z936,(R (R Z4936 u63 63) u127 127),Z936,Z936⟩,⟨(R u93 Z1582 93),(R (R Z5580 u63 63) u127 127),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2529 49),(R (R (R Z6781 u16 16) u80 80) u88 88),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z298 u102 102),(R Z4224 u103 103),(R Z7489 u88 88),(R Z298 u102 102)⟩,⟨Z1091,Z5097,Z1091,Z1091⟩,⟨Z1984,(R Z5818 u103 103),Z1984,Z1984⟩,⟨(R u120 Z2872 120),Z6903,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨Z502,(R Z4564 u100 100),Z7703,Z502⟩,⟨Z1333,(R (R Z5246 u63 63) u127 127),Z1333,Z1333⟩,⟨Z2222,Z6210,Z2222,Z2222⟩,⟨Z3320,(R (R (R Z7070 u16 16) u80 80) u88 88),Z3320,Z3320⟩⟩,⟨⟨Z606,(R Z4788 u72 72),Z606,Z606⟩,⟨(R u60 Z1432 60),(R Z5422 u102 102),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u45 Z2334 45),(R Z6478 u88 88),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3545,(R Z7232 u88 88),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3881,(R (R (R Z7434 u16 16) u34 34) u80 80),(R u65 Z129 65)⟩,⟨Z986,Z4980,Z986,Z986⟩,⟨(R (R Z1656 u80 80) u88 88),Z5633,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u49 Z2579 49),(R Z6805 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z4326,Z7534,(R (R Z348 u72 72) u103 103)⟩,⟨(R Z1143 u88 88),(R Z5140 u103 103),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2045,Z5998,Z2045,Z2045⟩,⟨(R u113 Z2934 113),(R (R Z6944 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z528,(R (R (R Z4648 u63 63) u103 103) u127 127),(R (R Z7747 u34 34) u64 64),Z528⟩,⟨Z1360,(R (R (R Z5284 u63 63) u102 102) u127 127),Z1360,Z1360⟩,⟨Z2246,(R (R (R Z6302 u16 16) u80 80) u88 88),Z2246,Z2246⟩,⟨Z3382,Z7091,Z3382,Z3382⟩⟩,⟨⟨(R Z692 u16 16),(R Z4813 u72 72),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R Z1463 u124 124),Z5449,(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u109 Z2409 109),(R Z6554 u34 34),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3615,(R (R Z7298 u16 16) u80 80),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3682,(R Z7355 u34 34),(R u65 Z27 65)⟩,⟨(R Z774 u80 80),(R (R Z4849 u72 72) u100 100),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1494 93),Z5489,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R Z2484 u80 80),Z6662,(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨(R Z191 u100 100),(R Z4088 u102 102),(R (R Z7455 u16 16) u80 80),(R Z191 u100 100)⟩,⟨Z1007,(R Z5030 u103 103),Z1007,Z1007⟩,⟨(R (R Z1812 u100 100) u103 103),(R (R (R Z5716 u63 63) u100 100) u127 127),(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R (R Z2678 u100 100) u124 124),(R Z6841 u34 34),(R (R Z2678 u100 100) u124 124),(R (R Z2678 u100 100) u124 124)⟩⟩,⟨⟨(R u1 Z408 1),Z4402,(R Z7635 u88 88),(R u1 Z408 1)⟩,⟨Z1203,(R (R Z5182 u63 63) u127 127),Z1203,Z1203⟩,⟨Z2165,Z6078,Z2165,Z2165⟩,⟨(R (R Z3048 u124 124) u127 127),(R Z6992 u34 34),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨Z559,(R Z4744 u72 72),Z7784,Z559⟩,⟨Z1400,(R (R Z5339 u63 63) u127 127),Z1400,Z1400⟩,⟨Z2281,Z6350,Z2281,Z2281⟩,⟨Z3452,(R Z7131 u34 34),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3738,(R (R (R Z7401 u16 16) u34 34) u80 80),(R u65 Z64 65)⟩,⟨Z921,Z4906,Z921,Z921⟩,⟨(R u93 Z1534 93),(R (R Z5541 u63 63) u127 127),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2513 113),(R Z6736 u88 88),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z263,Z4164,(R (R Z7471 u16 16) u80 80),Z263⟩,⟨(R Z1038 u88 88),Z5074,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1843,(R (R Z5762 u100 100) u103 103),Z1843,Z1843⟩,⟨(R u126 (R u120 Z2771 120) 126),Z6872,(R u126 (R u120 Z2771 120) 126),(R u126 (R u120 Z2771 120) 126)⟩⟩,⟨⟨Z478,(R (R Z4510 u63 63) u127 127),(R Z7668 u88 88),Z478⟩,⟨(R u93 Z1292 93),Z5217,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2197,Z6142,Z2197,Z2197⟩,⟨(R u126 Z3202 126),(R Z7036 u64 64),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z585,(R Z4770 u72 72),Z585,Z585⟩,⟨(R u60 Z1420 60),(R (R (R Z5381 u63 63) u100 100) u127 127),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u109 Z2317 109),Z6422,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3500,(R (R (R Z7190 u16 16) u80 80) u88 88),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3823,(R (R (R Z7422 u16 16) u64 64) u80 80),(R u1 Z101 1)⟩,⟨Z960,(R Z4942 u100 100),Z960,Z960⟩,⟨(R Z1604 u127 127),(R Z5600 u103 103),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u113 Z2551 113),(R (R Z6785 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z309,Z4254,Z7495,Z309⟩,⟨Z1107,Z5110,Z1107,Z1107⟩,⟨Z1999,(R (R Z5842 u63 63) u127 127),Z1999,Z1999⟩,⟨(R u120 Z2880 120),(R (R Z6917 u16 16) u80 80),(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨Z507,(R (R (R Z4588 u63 63) u100 100) u127 127),(R Z7722 u64 64),Z507⟩,⟨Z1343,(R (R Z5257 u63 63) u127 127),Z1343,Z1343⟩,⟨Z2232,Z6242,Z2232,Z2232⟩,⟨Z3335,(R (R Z7074 u16 16) u80 80),Z3335,Z3335⟩⟩,⟨⟨(R Z613 u80 80),(R Z4794 u72 72),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1441,Z5426,Z1441,Z1441⟩,⟨(R u126 (R u109 Z2358 109) 126),(R Z6494 u34 34),(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩,⟨Z3564,(R Z7249 u34 34),Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z146,(R Z3992 u72 72),(R (R Z7438 u16 16) u80 80),Z146⟩,⟨Z991,(R (R Z4990 u63 63) u127 127),Z991,Z991⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5656,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2591 49),Z6812,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z352 u103 103),(R Z4336 u102 102),(R Z7556 u64 64),(R Z352 u103 103)⟩,⟨(R Z1147 u88 88),(R (R Z5147 u63 63) u127 127),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R (R (R (R Z2078 u72 72) u100 100) u102 102) u103 103),Z6018,(R (R (R (R Z2078 u72 72) u100 100) u102 102) u103 103),(R (R (R (R Z2078 u72 72) u100 100) u102 102) u103 103)⟩,⟨(R u60 Z2962 60),Z6950,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z539,(R (R Z4671 u63 63) u127 127),(R (R Z7753 u34 34) u64 64),Z539⟩,⟨Z1374,(R (R Z5297 u63 63) u127 127),Z1374,Z1374⟩,⟨(R u60 Z2250 60),(R (R (R Z6310 u16 16) u34 34) u80 80),(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨Z3395,(R Z7095 u88 88),Z3395,Z3395⟩⟩,⟨⟨Z696,(R (R Z4817 u72 72) u102 102),Z696,Z696⟩,⟨(R u29 Z1469 29),Z5457,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2446,Z6570,Z2446,Z2446⟩,⟨Z3619,(R (R Z7305 u16 16) u80 80),Z3619,Z3619⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3649,(R Z7310 u34 34),(R u1 Z11 1)⟩,⟨(R Z721 u80 80),(R Z4826 u72 72),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1475 29),(R (R Z5465 u100 100) u103 103),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6594,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨Z162,(R (R Z4012 u72 72) u100 100),(R (R (R Z7443 u16 16) u64 64) u80 80),Z162⟩,⟨Z996,Z5007,Z996,Z996⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5674 u102 102),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2612 113),(R Z6823 u88 88),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z360,(R (R Z4366 u63 63) u127 127),Z7582,Z360⟩,⟨Z1167,(R (R (R Z5156 u63 63) u100 100) u127 127),Z1167,Z1167⟩,⟨(R u109 Z2115 109),(R (R Z6041 u16 16) u80 80),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u126 Z2991 126),(R Z6959 u88 88),(R u126 Z2991 126),(R u126 Z2991 126)⟩⟩,⟨⟨Z545,(R (R Z4708 u63 63) u127 127),(R (R Z7768 u34 34) u64 64),Z545⟩,⟨Z1384,Z5315,Z1384,Z1384⟩,⟨Z2255,(R (R Z6321 u16 16) u80 80),Z2255,Z2255⟩,⟨Z3417,(R Z7109 u88 88),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3708,Z7370,(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z4859 u72 72) u100 100) u102 102),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1503 29),Z5516,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2495 49),(R Z6698 u64 64),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4119 u63 63) u127 127),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u65 Z221 65)⟩,⟨Z1018,(R (R Z5046 u63 63) u127 127),Z1018,Z1018⟩,⟨Z1823,(R Z5725 u103 103),Z1823,Z1823⟩,⟨(R u113 Z2719 113),Z6850,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z447 65),Z4426,(R (R Z7645 u34 34) u88 88),(R u65 Z447 65)⟩,⟨Z1212,Z5197,Z1212,Z1212⟩,⟨Z2177,(R Z6098 u64 64),Z2177,Z2177⟩,⟨(R u60 Z3060 60),Z7001,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z564,(R Z4754 u72 72),(R Z7796 u64 64),Z564⟩,⟨Z1409,(R Z5353 u100 100),Z1409,Z1409⟩,⟨(R (R Z2294 u100 100) u124 124),Z6374,(R (R Z2294 u100 100) u124 124),(R (R Z2294 u100 100) u124 124)⟩,⟨Z3460,(R Z7144 u64 64),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3761,(R (R Z7406 u16 16) u80 80),(R u65 Z69 65)⟩,⟨Z926,Z4915,Z926,Z926⟩,⟨(R u29 Z1555 29),(R (R (R Z5558 u63 63) u102 102) u127 127),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2518 113),(R (R Z6749 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z273,Z4194,(R (R (R Z7478 u16 16) u64 64) u80 80),Z273⟩,⟨(R u29 Z1044 29),Z5083,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R (R Z1920 u102 102) u103 103),(R (R Z5791 u102 102) u103 103),(R (R Z1920 u102 102) u103 103),(R (R Z1920 u102 102) u103 103)⟩,⟨(R u120 Z2817 120),Z6887,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z491,Z4531,(R Z7689 u34 34),Z491⟩,⟨Z1322,Z5229,Z1322,Z1322⟩,⟨Z2209,(R Z6166 u64 64),Z2209,Z2209⟩,⟨(R u126 (R Z3209 u125 125) 126),(R Z7056 u88 88),(R u126 (R Z3209 u125 125) 126),(R u126 (R Z3209 u125 125) 126)⟩⟩,⟨⟨Z593,(R (R Z4775 u72 72) u102 102),Z593,Z593⟩,⟨Z1425,(R (R (R Z5396 u63 63) u103 103) u127 127),Z1425,Z1425⟩,⟨(R u109 Z2324 109),(R Z6446 u64 64),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3510,(R (R Z7200 u16 16) u80 80),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3857,(R (R (R Z7427 u16 16) u80 80) u88 88),(R u65 Z116 65)⟩,⟨Z970,(R Z4958 u103 103),Z970,Z970⟩,⟨(R (R Z1630 u16 16) u64 64),(R (R (R Z5616 u63 63) u100 100) u127 127),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u113 Z2556 113),(R (R Z6791 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z320,(R (R Z4310 u63 63) u127 127),(R (R Z7511 u64 64) u88 88),Z320⟩,⟨Z1117,(R (R Z5126 u63 63) u127 127),Z1117,Z1117⟩,⟨Z2032,(R (R Z5970 u16 16) u80 80),Z2032,Z2032⟩,⟨(R u120 (R Z2891 u88 88) 120),(R (R Z6935 u16 16) u80 80),(R u120 (R Z2891 u88 88) 120),(R u120 (R Z2891 u88 88) 120)⟩⟩,⟨⟨Z512,(R (R (R Z4620 u63 63) u102 102) u127 127),(R Z7736 u34 34),Z512⟩,⟨Z1353,(R (R Z5268 u100 100) u102 102),Z1353,Z1353⟩,⟨Z2239,Z6266,Z2239,Z2239⟩,⟨Z3353,(R (R Z7080 u16 16) u80 80),Z3353,Z3353⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4802 u72 72),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1450,(R Z5435 u103 103),Z1450,Z1450⟩,⟨Z2382,Z6522,Z2382,Z2382⟩,⟨Z3585,(R Z7271 u64 64),Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3656,(R Z7320 u88 88),(R u65 Z20 65)⟩,⟨(R Z746 u16 16),(R Z4831 u72 72),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1485 93),(R Z5475 u102 102),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2469,Z6614,Z2469,Z2469⟩⟩,⟨⟨Z166,Z4058,(R (R (R Z7447 u16 16) u34 34) u80 80),Z166⟩,⟨Z1000,(R Z5015 u100 100),Z1000,Z1000⟩,⟨(R Z1762 u100 100),(R (R (R Z5686 u63 63) u103 103) u127 127),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2616 113),Z6831,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z369,Z4374,(R Z7604 u64 64),Z369⟩,⟨(R Z1195 u88 88),(R (R (R Z5164 u63 63) u102 102) u127 127),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2133,Z6050,Z2133,Z2133⟩,⟨(R u60 Z3007 60),(R Z6971 u88 88),(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩,⟨⟨Z550,(R Z4737 u72 72),Z7774,Z550⟩,⟨Z1390,(R Z5319 u103 103),Z1390,Z1390⟩,⟨(R u60 Z2259 60),(R (R Z6330 u16 16) u80 80),(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨Z3428,(R (R Z7117 u64 64) u88 88),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3716,Z7381,(R u1 Z37 1)⟩,⟨Z894,(R (R Z4871 u72 72) u102 102),Z894,Z894⟩,⟨(R u93 Z1527 93),Z5527,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2506 113),Z6723,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u65 Z233 65),Z4132,(R (R Z7464 u16 16) u80 80),(R u65 Z233 65)⟩,⟨Z1025,Z5062,Z1025,Z1025⟩,⟨Z1827,(R (R Z5737 u63 63) u127 127),Z1827,Z1827⟩,⟨Z2744,Z6857,Z2744,Z2744⟩⟩,⟨⟨Z462,(R (R Z4468 u63 63) u127 127),(R Z7654 u88 88),Z462⟩,⟨(R Z1223 u56 56),Z5203,(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨Z2183,Z6114,Z2183,Z2183⟩,⟨(R u60 Z3067 60),Z7009,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z569,(R (R Z4758 u72 72) u100 100),(R Z7807 u64 64),Z569⟩,⟨Z1413,(R Z5365 u103 103),Z1413,Z1413⟩,⟨(R u45 Z2302 45),Z6390,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3467,Z7154,Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z88,Z3765,(R (R (R Z7411 u16 16) u80 80) u88 88),Z88⟩,⟨Z932,(R Z4928 u102 102),Z932,Z932⟩,⟨(R u29 Z1567 29),Z5567,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2523 49),Z6773,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),(R Z4215 u100 100),(R (R (R Z7485 u16 16) u64 64) u80 80),(R (R Z295 u72 72) u102 102)⟩,⟨(R u93 Z1082 93),(R Z5093 u102 102),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1948,(R (R (R Z5801 u63 63) u102 102) u127 127),Z1948,Z1948⟩,⟨(R u120 Z2868 120),Z6896,(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨Z498,(R (R Z4551 u63 63) u127 127),(R (R Z7696 u34 34) u64 64),Z498⟩,⟨Z1329,(R Z5238 u102 102),Z1329,Z1329⟩,⟨Z2217,(R Z6194 u34 34),Z2217,Z2217⟩,⟨(R u120 Z3310 120),(R Z7067 u64 64),(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩,⟨⟨Z600,(R Z4785 u72 72),Z600,Z600⟩,⟨(R u60 Z1429 60),(R (R Z5411 u63 63) u127 127),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u45 Z2330 45),(R Z6462 u88 88),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3530,(R (R Z7228 u34 34) u88 88),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3866,(R (R (R Z7431 u16 16) u80 80) u88 88),(R u65 Z126 65)⟩,⟨Z983,Z4974,Z983,Z983⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R (R Z5624 u63 63) u102 102) u127 127),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u49 Z2576 49),Z6797,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z340,Z4315,(R Z7525 u34 34),Z340⟩,⟨Z1131,Z5131,Z1131,Z1131⟩,⟨Z2039,(R Z5982 u88 88),Z2039,Z2039⟩,⟨(R u113 Z2927 113),(R (R Z6939 u16 16) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z522,(R Z4630 u103 103),(R Z7741 u34 34),Z522⟩,⟨Z1357,(R Z5278 u102 102),Z1357,Z1357⟩,⟨Z2243,(R (R Z6294 u16 16) u80 80),Z2243,Z2243⟩,⟨Z3366,(R Z7085 u34 34),Z3366,Z3366⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4806 u72 72),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1460,Z5443,Z1460,Z1460⟩,⟨(R u45 Z2393 45),(R Z6542 u34 34),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3594,(R (R (R Z7295 u16 16) u80 80) u88 88),Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3675,Z7346,(R u65 Z24 65)⟩,⟨(R Z771 u80 80),(R Z4842 u72 72),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1490 93),(R Z5483 u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2478,Z6630,Z2478,Z2478⟩⟩,⟨⟨(R Z188 u72 72),Z4078,(R (R (R (R Z7452 u16 16) u34 34) u64 64) u80 80),(R Z188 u72 72)⟩,⟨Z1004,(R Z5023 u102 102),Z1004,Z1004⟩,⟨Z1773,(R (R Z5709 u100 100) u103 103),Z1773,Z1773⟩,⟨(R Z2651 u56 56),(R Z6838 u64 64),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨(R Z377 u16 16),(R Z4387 u102 102),(R Z7622 u64 64),(R Z377 u16 16)⟩,⟨(R Z1199 u88 88),Z5172,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2159,Z6066,Z2159,Z2159⟩,⟨Z3045,(R Z6976 u88 88),Z3045,Z3045⟩⟩,⟨⟨Z556,(R (R Z4741 u72 72) u100 100),Z7779,Z556⟩,⟨Z1394,Z5329,Z1394,Z1394⟩,⟨Z2269,(R (R Z6342 u16 16) u80 80),Z2269,Z2269⟩,⟨Z3434,Z7126,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3722,(R (R Z7398 u16 16) u80 80),(R u1 Z43 1)⟩,⟨Z907,(R (R (R Z4893 u63 63) u72 72) u127 127),Z907,Z907⟩,⟨(R u93 Z1531 93),Z5535,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2510 113),(R (R Z6733 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z255,(R Z4154 u102 102),(R (R Z7468 u16 16) u80 80),Z255⟩,⟨Z1035,Z5068,Z1035,Z1035⟩,⟨Z1837,(R (R (R Z5753 u100 100) u102 102) u103 103),Z1837,Z1837⟩,⟨(R u126 (R u120 Z2762 120) 126),Z6867,(R u126 (R u120 Z2762 120) 126),(R u126 (R u120 Z2762 120) 126)⟩⟩,⟨⟨Z472,(R Z4482 u103 103),(R Z7665 u88 88),Z472⟩,⟨(R u93 Z1281 93),(R Z5213 u102 102),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2187,(R Z6130 u34 34),Z2187,Z2187⟩,⟨(R (R u60 Z3078 60) u64 64),(R Z7021 u64 64),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨Z579,(R (R (R Z4767 u63 63) u72 72) u127 127),(R Z7822 u64 64),Z579⟩,⟨(R u60 Z1417 60),(R (R Z5374 u100 100) u103 103),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u45 Z2312 45),(R Z6410 u34 34),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3493,(R Z7169 u64 64),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3800,(R (R Z7419 u16 16) u80 80),(R u1 Z92 1)⟩,⟨Z941,Z4939,Z941,Z941⟩,⟨(R u93 Z1590 93),Z5587,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2531 49),(R (R Z6782 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R (R Z299 u72 72) u102 102),(R (R Z4250 u63 63) u127 127),Z7490,(R (R Z299 u72 72) u102 102)⟩,⟨Z1095,(R (R Z5101 u63 63) u127 127),Z1095,Z1095⟩,⟨Z1987,(R (R (R Z5822 u63 63) u103 103) u127 127),Z1987,Z1987⟩,⟨(R u120 Z2874 120),(R Z6905 u88 88),(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨Z503,(R Z4567 u100 100),(R Z7704 u64 64),Z503⟩,⟨Z1335,Z5247,Z1335,Z1335⟩,⟨Z2223,Z6218,Z2223,Z2223⟩,⟨Z3321,(R (R Z7071 u16 16) u80 80),Z3321,Z3321⟩⟩,⟨⟨Z607,(R (R Z4789 u72 72) u100 100),Z607,Z607⟩,⟨(R u60 Z1433 60),(R Z5423 u103 103),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u45 Z2336 45),(R Z6482 u88 88),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3546,(R Z7235 u88 88),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3988 u72 72),(R (R Z7435 u16 16) u80 80),(R u65 Z130 65)⟩,⟨Z988,(R Z4981 u100 100),Z988,Z988⟩,⟨(R (R Z1657 u80 80) u88 88),(R (R Z5637 u63 63) u127 127),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u49 Z2587 49),Z6807,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R Z4330 u100 100),(R Z7538 u64 64),(R (R Z349 u72 72) u103 103)⟩,⟨(R Z1144 u88 88),Z5141,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2048,Z6002,Z2048,Z2048⟩,⟨(R u113 Z2939 113),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z531,Z4651,(R Z7748 u34 34),Z531⟩,⟨Z1368,(R Z5287 u103 103),Z1368,Z1368⟩,⟨Z2247,(R (R Z6305 u16 16) u80 80),Z2247,Z2247⟩,⟨Z3385,Z7092,Z3385,Z3385⟩⟩,⟨⟨(R Z693 u16 16),(R Z4814 u72 72),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R Z1464 u124 124),(R (R Z5453 u63 63) u127 127),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u109 Z2412 109),(R Z6558 u34 34),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3616,(R (R Z7299 u16 16) u80 80),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3684,(R Z7360 u34 34),(R u65 Z28 65)⟩,⟨Z776,(R (R Z4851 u72 72) u103 103),Z776,Z776⟩,⟨(R u93 Z1496 93),(R (R Z5493 u63 63) u127 127),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R Z2485 u80 80),Z6666,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨(R (R Z192 u72 72) u100 100),Z4096,(R (R Z7456 u16 16) u80 80),(R (R Z192 u72 72) u100 100)⟩,⟨Z1008,(R (R (R Z5035 u63 63) u103 103) u127 127),Z1008,Z1008⟩,⟨(R (R Z1813 u100 100) u103 103),(R (R Z5717 u102 102) u103 103),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u49 Z2682 49),(R Z6842 u34 34),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4418 u63 63) u127 127),(R Z7637 u88 88),(R u65 Z434 65)⟩,⟨Z1204,(R (R Z5186 u63 63) u127 127),Z1204,Z1204⟩,⟨Z2166,Z6082,Z2166,Z2166⟩,⟨(R (R Z3050 u124 124) u127 127),(R Z6994 u34 34),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨Z560,(R (R (R Z4750 u63 63) u72 72) u127 127),Z7785,Z560⟩,⟨Z1403,Z5341,Z1403,Z1403⟩,⟨(R (R Z2289 u100 100) u124 124),(R Z6354 u88 88),(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,⟨Z3454,(R (R Z7136 u34 34) u64 64),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3756,(R (R Z7402 u16 16) u80 80),(R u65 Z65 65)⟩,⟨Z922,(R Z4911 u100 100),Z922,Z922⟩,⟨(R u126 (R u93 Z1535 93) 126),(R (R Z5543 u100 100) u103 103),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u113 Z2514 113),Z6737,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z264,Z4170,(R (R Z7472 u16 16) u80 80),Z264⟩,⟨Z1039,Z5076,Z1039,Z1039⟩,⟨Z1871,(R (R (R (R Z5767 u63 63) u100 100) u103 103) u127 127),Z1871,Z1871⟩,⟨(R u120 Z2773 120),(R Z6873 u64 64),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z483,(R (R Z4511 u63 63) u127 127),(R Z7671 u88 88),Z483⟩,⟨(R u93 Z1293 93),(R (R Z5221 u63 63) u127 127),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2198,Z6146,Z2198,Z2198⟩,⟨(R u126 (R Z3205 u125 125) 126),(R (R Z7038 u16 16) u80 80),(R u126 (R Z3205 u125 125) 126),(R u126 (R Z3205 u125 125) 126)⟩⟩,⟨⟨(R Z586 u16 16),(R Z4771 u72 72),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1421,(R Z5383 u102 102),Z1421,Z1421⟩,⟨(R u109 Z2318 109),Z6426,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3501,(R (R Z7191 u16 16) u80 80),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3830,(R (R (R Z7423 u16 16) u80 80) u88 88),(R u1 Z102 1)⟩,⟨Z962,Z4947,Z962,Z962⟩,⟨Z1606,Z5603,Z1606,Z1606⟩,⟨(R u113 Z2552 113),(R (R Z6786 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z310,Z4256,(R Z7501 u88 88),Z310⟩,⟨Z1108,(R (R Z5114 u63 63) u127 127),Z1108,Z1108⟩,⟨Z2001,(R (R Z5846 u63 63) u127 127),Z2001,Z2001⟩,⟨(R u120 Z2883 120),(R Z6922 u34 34),(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩,⟨⟨Z508,(R Z4595 u102 102),(R Z7731 u64 64),Z508⟩,⟨Z1344,(R Z5260 u103 103),Z1344,Z1344⟩,⟨Z2235,(R Z6246 u88 88),Z2235,Z2235⟩,⟨Z3337,(R (R Z7075 u16 16) u80 80),Z3337,Z3337⟩⟩,⟨⟨(R Z614 u80 80),(R (R (R Z4798 u63 63) u72 72) u127 127),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1442,(R (R Z5430 u63 63) u127 127),Z1442,Z1442⟩,⟨(R u109 Z2359 109),Z6498,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3566,(R (R Z7256 u34 34) u64 64),Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z158,(R Z3994 u72 72),(R (R Z7439 u16 16) u80 80),Z158⟩,⟨Z992,Z4991,Z992,Z992⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5658,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2602 113),(R Z6817 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z354,(R Z4338 u103 103),(R Z7567 u88 88),Z354⟩,⟨Z1148,(R (R Z5148 u100 100) u102 102),Z1148,Z1148⟩,⟨Z2083,(R Z6026 u64 64),Z2083,Z2083⟩,⟨(R u126 Z2978 126),Z6951,(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨Z541,(R (R Z4672 u63 63) u127 127),(R Z7754 u34 34),Z541⟩,⟨Z1376,(R (R Z5302 u63 63) u127 127),Z1376,Z1376⟩,⟨Z2251,(R (R (R Z6311 u16 16) u34 34) u80 80),Z2251,Z2251⟩,⟨Z3397,Z7101,Z3397,Z3397⟩⟩,⟨⟨Z714,(R (R Z4818 u72 72) u103 103),Z714,Z714⟩,⟨(R u29 Z1471 29),Z5458,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R Z2456 u64 64),Z6574,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3620,(R (R (R Z7306 u16 16) u64 64) u80 80),Z3620,Z3620⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3651,Z7311,(R u1 Z16 1)⟩,⟨Z722,(R Z4827 u72 72),Z722,Z722⟩,⟨(R u29 Z1476 29),(R (R (R Z5472 u63 63) u100 100) u127 127),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R (R Z2461 u16 16) u64 64),(R Z6598 u64 64),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩⟩,⟨⟨Z163,(R (R (R Z4046 u63 63) u72 72) u127 127),(R (R (R Z7444 u16 16) u34 34) u80 80),Z163⟩,⟨Z997,(R (R Z5011 u63 63) u127 127),Z997,Z997⟩,⟨(R (R Z1759 u100 100) u102 102),(R Z5675 u102 102),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u113 Z2613 113),(R (R Z6828 u64 64) u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z363,(R (R Z4367 u63 63) u127 127),(R Z7587 u64 64),Z363⟩,⟨Z1169,(R Z5158 u102 102),Z1169,Z1169⟩,⟨(R u109 Z2116 109),(R (R Z6042 u16 16) u80 80),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R Z2996 u124 124),Z6962,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z546,(R Z4733 u72 72),Z7769,Z546⟩,⟨Z1385,Z5316,Z1385,Z1385⟩,⟨(R u60 Z2256 60),(R (R Z6322 u16 16) u80 80),(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨Z3422,(R Z7110 u88 88),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3710,(R Z7376 u64 64),(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z4860 u72 72) u100 100) u103 103),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1505 29),(R (R Z5520 u63 63) u127 127),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2497 49),(R (R Z6716 u16 16) u80 80),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4120 u63 63) u127 127),(R (R Z7461 u16 16) u80 80),(R u65 Z226 65)⟩,⟨Z1019,(R (R Z5050 u63 63) u127 127),Z1019,Z1019⟩,⟨Z1824,(R Z5727 u103 103),Z1824,Z1824⟩,⟨(R u113 Z2726 113),Z6854,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z455,Z4447,(R (R Z7646 u34 34) u88 88),Z455⟩,⟨Z1213,(R Z5198 u100 100),Z1213,Z1213⟩,⟨Z2178,Z6102,Z2178,Z2178⟩,⟨(R u60 Z3061 60),Z7002,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z565,(R Z4755 u72 72),Z7797,Z565⟩,⟨Z1410,Z5358,Z1410,Z1410⟩,⟨(R u45 Z2297 45),Z6378,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3462,Z7145,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3762,(R (R Z7408 u16 16) u80 80),(R u65 Z70 65)⟩,⟨Z927,Z4916,Z927,Z927⟩,⟨(R u29 Z1556 29),(R Z5560 u103 103),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2519 113),(R (R Z6764 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z281,Z4196,(R (R Z7481 u16 16) u80 80),Z281⟩,⟨(R u93 Z1070 93),(R (R Z5087 u63 63) u127 127),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1940,(R (R (R (R Z5795 u63 63) u102 102) u103 103) u127 127),Z1940,Z1940⟩,⟨(R u120 Z2820 120),(R Z6891 u34 34),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z492,Z4534,(R Z7690 u34 34),Z492⟩,⟨Z1323,Z5230,Z1323,Z1323⟩,⟨Z2210,(R Z6167 u64 64),Z2210,Z2210⟩,⟨(R u126 (R u120 Z3304 120) 126),Z7059,(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨Z594,(R Z4777 u72 72),Z594,Z594⟩,⟨(R u60 Z1426 60),Z5398,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 Z2326 109),(R Z6450 u88 88),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3512,(R (R (R Z7201 u16 16) u64 64) u80 80),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3860,(R (R (R Z7428 u16 16) u80 80) u88 88),(R u65 Z117 65)⟩,⟨Z972,Z4960,Z972,Z972⟩,⟨(R (R Z1631 u16 16) u64 64),(R (R Z5617 u102 102) u103 103),(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u113 Z2557 113),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z321,(R (R Z4312 u63 63) u127 127),Z7516,Z321⟩,⟨Z1119,Z5127,Z1119,Z1119⟩,⟨Z2034,(R (R Z5971 u16 16) u80 80),Z2034,Z2034⟩,⟨(R u120 (R Z2892 u88 88) 120),(R (R (R Z6936 u16 16) u34 34) u80 80),(R u120 (R Z2892 u88 88) 120),(R u120 (R Z2892 u88 88) 120)⟩⟩,⟨⟨Z513,(R Z4624 u103 103),(R Z7738 u34 34),Z513⟩,⟨Z1354,(R (R Z5269 u100 100) u103 103),Z1354,Z1354⟩,⟨Z2240,Z6270,Z2240,Z2240⟩,⟨Z3355,(R (R (R Z7081 u16 16) u64 64) u80 80),Z3355,Z3355⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4803 u72 72) u100 100),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1451,Z5436,Z1451,Z1451⟩,⟨(R u45 Z2383 45),(R Z6530 u64 64),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3589,(R Z7282 u64 64),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3660,(R Z7332 u88 88),(R u65 Z21 65)⟩,⟨(R Z747 u16 16),(R (R (R Z4837 u63 63) u72 72) u127 127),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1486 93),(R Z5476 u102 102),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2472,Z6618,Z2472,Z2472⟩⟩,⟨⟨Z167,Z4062,(R (R (R Z7448 u16 16) u34 34) u80 80),Z167⟩,⟨Z1001,(R (R (R Z5020 u63 63) u100 100) u127 127),Z1001,Z1001⟩,⟨(R Z1763 u102 102),(R (R Z5692 u63 63) u127 127),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2617 113),Z6832,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z372,Z4378,(R Z7611 u64 64),Z372⟩,⟨(R Z1196 u88 88),(R Z5165 u103 103),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2136,(R Z6054 u88 88),Z2136,Z2136⟩,⟨(R u60 Z3009 60),(R Z6973 u88 88),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z551,(R Z4738 u72 72),(R Z7775 u64 64),Z551⟩,⟨Z1391,Z5321,Z1391,Z1391⟩,⟨Z2260,(R (R Z6334 u16 16) u80 80),Z2260,Z2260⟩,⟨Z3430,Z7120,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3718,Z7386,(R u1 Z38 1)⟩,⟨Z904,(R (R (R (R Z4875 u63 63) u72 72) u102 102) u127 127),Z904,Z904⟩,⟨(R u93 Z1528 93),(R (R Z5531 u63 63) u127 127),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2507 113),Z6724,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u65 Z239 65),Z4134,(R (R Z7465 u16 16) u80 80),(R u65 Z239 65)⟩,⟨Z1029,(R Z5064 u102 102),Z1029,Z1029⟩,⟨Z1828,Z5738,Z1828,Z1828⟩,⟨Z2753,Z6861,Z2753,Z2753⟩⟩,⟨⟨Z465,Z4469,(R Z7655 u88 88),Z465⟩,⟨(R Z1224 u56 56),(R (R Z5207 u63 63) u127 127),(R Z1224 u56 56),(R Z1224 u56 56)⟩,⟨Z2184,Z6118,Z2184,Z2184⟩,⟨(R u60 Z3072 60),Z7011,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨Z573,(R (R Z4760 u72 72) u103 103),(R Z7816 u64 64),Z573⟩,⟨Z1414,Z5366,Z1414,Z1414⟩,⟨(R u45 Z2303 45),Z6394,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3488,Z7156,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3793,(R (R Z7412 u16 16) u80 80),(R u1 Z89 1)⟩,⟨Z933,(R Z4929 u103 103),Z933,Z933⟩,⟨(R u93 Z1580 93),(R (R Z5571 u63 63) u127 127),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2524 49),(R (R Z6779 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),(R Z4216 u100 100),(R (R Z7486 u16 16) u80 80),(R (R Z296 u72 72) u102 102)⟩,⟨(R u93 Z1083 93),Z5095,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1949 u34 34),(R (R (R Z5806 u63 63) u102 102) u127 127),(R Z1949 u34 34),(R Z1949 u34 34)⟩,⟨(R u120 Z2869 120),(R Z6900 u64 64),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨Z499,(R (R Z4552 u63 63) u127 127),Z7698,Z499⟩,⟨Z1330,(R Z5239 u103 103),Z1330,Z1330⟩,⟨Z2219,Z6198,Z2219,Z2219⟩,⟨Z3317,(R (R Z7068 u16 16) u80 80),Z3317,Z3317⟩⟩,⟨⟨Z601,(R Z4786 u72 72),Z601,Z601⟩,⟨Z1430,Z5418,Z1430,Z1430⟩,⟨(R u45 Z2331 45),(R Z6466 u88 88),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3531,(R Z7230 u88 88),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3868,(R (R (R Z7432 u16 16) u80 80) u88 88),(R u65 Z127 65)⟩,⟨Z984,(R (R Z4978 u63 63) u127 127),Z984,Z984⟩,⟨(R Z1654 u88 88),(R Z5627 u103 103),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2577 49),Z6799,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z343,Z4316,(R (R Z7530 u34 34) u64 64),Z343⟩,⟨Z1140,Z5133,Z1140,Z1140⟩,⟨Z2041,(R Z5990 u34 34),Z2041,Z2041⟩,⟨(R u113 Z2928 113),(R (R Z6941 u16 16) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z524,(R (R (R Z4646 u63 63) u103 103) u127 127),(R Z7742 u34 34),Z524⟩,⟨Z1358,(R Z5279 u102 102),Z1358,Z1358⟩,⟨Z2244,(R (R Z6298 u16 16) u80 80),Z2244,Z2244⟩,⟨Z3373,Z7086,Z3373,Z3373⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4808 u72 72),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1461 u124 124),(R Z5445 u102 102),(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u45 Z2395 45),(R Z6546 u34 34),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3613,(R (R Z7296 u16 16) u80 80),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3679,Z7351,(R u65 Z25 65)⟩,⟨(R Z772 u80 80),(R Z4844 u72 72),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1491 93),(R (R (R Z5487 u63 63) u103 103) u127 127),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2482,Z6638,Z2482,Z2482⟩⟩,⟨⟨(R (R Z189 u72 72) u100 100),(R Z4083 u100 100),(R (R Z7453 u16 16) u80 80),(R (R Z189 u72 72) u100 100)⟩,⟨Z1005,(R Z5024 u102 102),Z1005,Z1005⟩,⟨Z1788,(R Z5710 u100 100),Z1788,Z1788⟩,⟨(R u120 Z2661 120),(R Z6839 u34 34),(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨(R Z378 u16 16),(R Z4390 u103 103),(R Z7629 u64 64),(R Z378 u16 16)⟩,⟨Z1200,Z5173,Z1200,Z1200⟩,⟨(R Z2162 u34 34),Z6070,(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨(R (R Z3046 u124 124) u127 127),(R Z6978 u88 88),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z557,(R (R Z4742 u72 72) u102 102),Z7780,Z557⟩,⟨Z1395,(R Z5332 u103 103),Z1395,Z1395⟩,⟨Z2272,(R (R Z6343 u16 16) u80 80),Z2272,Z2272⟩,⟨Z3439,(R Z7128 u34 34),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3733,(R (R (R Z7399 u16 16) u80 80) u88 88),(R u65 Z62 65)⟩,⟨Z908,(R (R (R Z4897 u63 63) u72 72) u127 127),Z908,Z908⟩,⟨(R u93 Z1532 93),Z5536,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2511 113),Z6734,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z261,(R Z4156 u102 102),(R (R Z7469 u16 16) u80 80),Z261⟩,⟨(R Z1036 u88 88),(R (R Z5072 u63 63) u127 127),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1838,(R (R Z5754 u100 100) u102 102),Z1838,Z1838⟩,⟨(R u120 Z2764 120),(R Z6868 u64 64),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z475,Z4491,(R (R Z7666 u64 64) u88 88),Z475⟩,⟨(R u93 Z1286 93),Z5215,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2188,Z6134,Z2188,Z2188⟩,⟨(R u45 (R u29 Z3124 29) 45),(R Z7026 u64 64),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨Z580,(R Z4768 u72 72),Z7830,Z580⟩,⟨Z1418,(R Z5376 u100 100),Z1418,Z1418⟩,⟨(R u109 Z2313 109),Z6414,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3495,(R (R Z7173 u16 16) u80 80),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3811,(R (R Z7420 u16 16) u80 80),(R u1 Z99 1)⟩,⟨Z957,Z4940,Z957,Z957⟩,⟨(R u93 Z1591 93),Z5593,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2549 113),(R (R (R Z6783 u16 16) u34 34) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z300,(R (R Z4251 u63 63) u127 127),Z7492,Z300⟩,⟨Z1096,(R Z5106 u102 102),Z1096,Z1096⟩,⟨Z1989,(R (R (R Z5827 u63 63) u103 103) u127 127),Z1989,Z1989⟩,⟨(R u120 Z2877 120),Z6908,(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨Z504,(R Z4568 u100 100),(R Z7711 u64 64),Z504⟩,⟨Z1341,(R Z5249 u102 102),Z1341,Z1341⟩,⟨Z2224,(R (R Z6235 u16 16) u80 80),Z2224,Z2224⟩,⟨Z3323,(R (R (R Z7072 u16 16) u34 34) u80 80),Z3323,Z3323⟩⟩,⟨⟨Z611,(R (R Z4790 u72 72) u102 102),Z611,Z611⟩,⟨Z1434,Z5424,Z1434,Z1434⟩,⟨(R u45 Z2338 45),(R Z6486 u88 88),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3547,(R (R Z7237 u64 64) u88 88),Z3547,Z3547⟩⟩⟩,⟨⟨⟨Z139,(R Z3990 u72 72),(R (R Z7436 u16 16) u80 80),Z139⟩,⟨Z989,(R Z4983 u103 103),Z989,Z989⟩,⟨(R (R Z1658 u80 80) u88 88),(R (R Z5642 u63 63) u127 127),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u49 Z2588 49),Z6809,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R Z4332 u100 100),Z7546,(R (R Z350 u72 72) u103 103)⟩,⟨(R Z1145 u88 88),Z5142,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R Z2053 u56 56),Z6006,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R Z2942 u125 125),(R Z6947 u88 88),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨Z533,Z4652,(R Z7749 u34 34),Z533⟩,⟨Z1369,(R (R (R Z5291 u63 63) u103 103) u127 127),Z1369,Z1369⟩,⟨(R u60 Z2248 60),(R (R Z6306 u16 16) u80 80),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z3392,Z7093,Z3392,Z3392⟩⟩,⟨⟨(R Z694 u16 16),(R Z4815 u72 72),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R Z1465 u124 124),(R Z5455 u102 102),(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u109 Z2421 109),(R Z6562 u34 34),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3617,(R (R Z7300 u16 16) u80 80),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3689,Z7364,(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4852 u72 72),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R u93 Z1499 93) u125 125),(R (R Z5498 u63 63) u127 127),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R Z2486 u80 80),(R Z6670 u64 64),(R Z2486 u80 80),(R Z2486 u80 80)⟩⟩,⟨⟨(R (R Z193 u72 72) u100 100),Z4099,(R (R Z7457 u16 16) u80 80),(R (R Z193 u72 72) u100 100)⟩,⟨Z1009,Z5036,Z1009,Z1009⟩,⟨(R (R Z1814 u100 100) u103 103),(R Z5718 u102 102),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u113 Z2708 113),(R (R Z6847 u34 34) u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4419 u63 63) u127 127),(R Z7641 u88 88),(R u65 Z440 65)⟩,⟨Z1206,Z5193,Z1206,Z1206⟩,⟨Z2171,Z6086,Z2171,Z2171⟩,⟨(R u60 Z3054 60),(R Z6995 u34 34),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z561,(R Z4751 u72 72),(R Z7786 u64 64),Z561⟩,⟨Z1406,Z5347,Z1406,Z1406⟩,⟨(R Z2291 u124 124),Z6358,(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨Z3455,Z7138,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3758,(R (R Z7403 u16 16) u80 80),(R u65 Z66 65)⟩,⟨Z923,(R Z4912 u102 102),Z923,Z923⟩,⟨(R u126 (R u93 Z1536 93) 126),(R Z5545 u100 100),(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R u113 Z2515 113),Z6741,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z267,(R (R Z4186 u63 63) u127 127),(R (R (R Z7473 u16 16) u64 64) u80 80),Z267⟩,⟨(R Z1040 u88 88),Z5077,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u45 Z1873 45),(R (R (R Z5773 u63 63) u100 100) u127 127),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u126 (R u120 Z2775 120) 126),(R Z6882 u64 64),(R u126 (R u120 Z2775 120) 126),(R u126 (R u120 Z2775 120) 126)⟩⟩,⟨⟨Z486,(R (R Z4512 u63 63) u127 127),(R (R Z7677 u64 64) u88 88),Z486⟩,⟨Z1304,Z5224,Z1304,Z1304⟩,⟨Z2199,Z6154,Z2199,Z2199⟩,⟨(R u126 (R Z3206 u125 125) 126),(R Z7041 u88 88),(R u126 (R Z3206 u125 125) 126),(R u126 (R Z3206 u125 125) 126)⟩⟩,⟨⟨(R Z588 u16 16),(R Z4772 u72 72),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u60 Z1422 60),(R Z5385 u102 102),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u109 Z2319 109),Z6434,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3503,(R (R (R Z7192 u16 16) u34 34) u80 80),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3852,(R (R (R (R Z7424 u16 16) u34 34) u80 80) u88 88),(R u1 Z103 1)⟩,⟨Z967,(R (R Z4951 u63 63) u127 127),Z967,Z967⟩,⟨(R Z1627 u16 16),(R (R Z5607 u63 63) u127 127),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2553 113),(R (R Z6787 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z314,Z4265,(R Z7503 u88 88),Z314⟩,⟨Z1111,(R Z5117 u100 100),Z1111,Z1111⟩,⟨Z2002,(R (R Z5856 u63 63) u127 127),Z2002,Z2002⟩,⟨(R u120 (R Z2888 u88 88) 120),(R (R Z6932 u16 16) u80 80),(R u120 (R Z2888 u88 88) 120),(R u120 (R Z2888 u88 88) 120)⟩⟩,⟨⟨Z509,(R Z4596 u102 102),(R Z7733 u34 34),Z509⟩,⟨Z1347,Z5261,Z1347,Z1347⟩,⟨Z2236,(R Z6254 u34 34),Z2236,Z2236⟩,⟨Z3339,(R (R Z7076 u16 16) u80 80),Z3339,Z3339⟩⟩,⟨⟨Z615,(R Z4799 u72 72),Z615,Z615⟩,⟨Z1444,Z5432,Z1444,Z1444⟩,⟨(R u126 (R u109 Z2361 109) 126),Z6502,(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩,⟨Z3572,Z7259,Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z159,(R Z3996 u72 72),(R (R Z7440 u16 16) u80 80),Z159⟩,⟨Z993,Z4997,Z993,Z993⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5662 u63 63) u127 127),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2603 113),(R Z6818 u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z356,(R Z4340 u103 103),(R Z7572 u88 88),Z356⟩,⟨Z1154,(R (R Z5149 u100 100) u103 103),Z1154,Z1154⟩,⟨(R u45 Z2084 45),Z6030,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u126 Z2979 126),Z6952,(R u126 Z2979 126),(R u126 Z2979 126)⟩⟩,⟨⟨Z542,(R (R Z4691 u63 63) u127 127),(R Z7756 u34 34),Z542⟩,⟨Z1377,(R (R Z5306 u63 63) u127 127),Z1377,Z1377⟩,⟨(R u60 Z2252 60),(R (R Z6314 u16 16) u80 80),(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨Z3399,(R Z7106 u64 64),Z3399,Z3399⟩⟩,⟨⟨(R Z718 u80 80),(R Z4819 u72 72),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1472 29),Z5459,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R Z2457 u16 16),Z6578,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3642,Z7307,Z3642,Z3642⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31896 ok31896)
