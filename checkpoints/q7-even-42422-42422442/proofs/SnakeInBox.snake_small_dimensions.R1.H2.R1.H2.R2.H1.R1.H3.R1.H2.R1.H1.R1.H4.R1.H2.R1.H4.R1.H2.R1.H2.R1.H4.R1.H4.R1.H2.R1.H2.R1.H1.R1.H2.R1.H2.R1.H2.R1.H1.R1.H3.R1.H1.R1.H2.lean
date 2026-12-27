import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s21091 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 1008906378532118582) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 105564995960976) (lf 1008923970718318632) (lf 105564995960976) (lf 105564995960976)) (node (lf 12544308438262509879364) (lf 15839395948) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 17248985325)) (node (node (lf 17043571204103) (lf 7084324422609508073488) (lf 17043571204103) (lf 17043571204103)) (node (lf 3825655833) (lf 8264961099116549947444) (lf 3825655833) (lf 3825655833)) (node (lf 977398781112287384) (lf 1153030369411907652) (lf 977398781112287384) (lf 977398781112287384)) (lf 3391797)) (node (node (lf 6715326495144419672198) (lf 7084324427007554584600) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 106115624272048) (lf 14496522328) (lf 106115624272048) (lf 106115624272048)) (lf 7047258149) (lf 3260771)) (node (node (lf 31338833174537) (lf 7084360459103108497438) (lf 31338833174537) (lf 31338833174537)) (node (lf 114912455598217) (lf 101165136543766) (lf 114912455598217) (lf 114912455598217)) (lf 15906676909) (lf 963877532842246168))) (node (node (node (lf 2617319431) (lf 954873077803057219) (lf 2617319431) (lf 2617319431)) (node (lf 11363464596172608782372) (lf 8264961094718503436332) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 103367511432038939215151174) (lf 17181818990) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 135255903944894)) (node (node (lf 783713206178758790) (lf 8264952072126085890064) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 864792845495992472) (lf 8265105214304626065460) (lf 864792845495992472) (lf 864792845495992472)) (lf 6510321749) (lf 3473729)) (node (node (lf 14564139161) (lf 7527082313574408159256) (lf 14564139161) (lf 14564139161)) (node (lf 97926681115943859833552900) (lf 127552476479496) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 7986815079) (lf 3449251)) (node (node (lf 15772016811) (lf 7896071241543333707806) (lf 15772016811) (lf 15772016811)) (node (lf 15772262603) (lf 11812503588) (lf 15772262603) (lf 15772262603)) (lf 24696946792) (lf 878307491057238046))) (node (node (node (lf 1122313) (lf 1008923975214694486) (lf 1122313) (lf 1122313)) (node (lf 65424633159703) (lf 1008900880974069804) (lf 65424633159703) (lf 65424633159703)) (node (lf 9076798002144061472918) (lf 114361021808678) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3211529)) (node (node (lf 14295441555) (lf 8265060158517142978576) (lf 14295441555) (lf 14295441555)) (node (lf 1564843) (lf 8265105215404137693238) (lf 1564843) (lf 1564843)) (lf 1843297) (lf 3440973)) (node (node (lf 319523) (lf 8265006119719660945432) (lf 319523) (lf 319523)) (node (lf 118210990497927) (lf 882802293115224072) (lf 118210990497927) (lf 118210990497927)) (lf 15503777959) (lf 864780748316999696)) (node (node (lf 1062946280693907620) (lf 954857684640038952) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1062963875027697860) (lf 13288996934) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 16443547861) (lf 123156241842216))) (node (node (node (lf 1138699) (lf 6715326490739862650896) (lf 1138699) (lf 1138699)) (node (lf 7010591510958326464662) (lf 7822284274044454305838) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510288969) (lf 1044943977013116998) (lf 6510288969) (lf 6510288969)) (lf 3195173)) (node (node (lf 47832447049751) (lf 7822131139562495524888) (lf 47832447049751) (lf 47832447049751)) (node (lf 1581247) (lf 1008916274136858696) (lf 1581247) (lf 1581247)) (lf 1990885) (lf 3277145)) (node (node (lf 125356406513826) (lf 918821190502776862) (lf 125356406513826) (lf 125356406513826)) (node (lf 57729259970569) (lf 1153049057083326472) (lf 57729259970569) (lf 57729259970569)) (lf 15906726059) (lf 810731500307120152)) (node (node (lf 131403519221927) (lf 918839882200645672) (lf 131403519221927) (lf 131403519221927)) (node (lf 1008921229187940496) (lf 135252279214136) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 7986913385) (lf 963865983540813870)))) (node (node (node (node (lf 1597575) (lf 918839882200670272) (lf 1597575) (lf 1597575)) (node (lf 7717953587) (lf 783720898397323308) (lf 7717953587) (lf 7717953587)) (node (lf 14295916741) (lf 2097360) (lf 14295916741) (lf 14295916741)) (lf 2097388)) (node (node (lf 43432789794827) (lf 8264916043329066860560) (lf 43432789794827) (lf 43432789794827)) (node (lf 31339638497305) (lf 7822284277342989189172) (lf 31339638497305) (lf 31339638497305)) (node (lf 761939) (lf 1044949476047650886) (lf 761939) (lf 761939)) (lf 3359031)) (node (node (lf 1253401) (lf 7895981166252251250712) (lf 1253401) (lf 1253401)) (node (lf 565315) (lf 82472499068936) (lf 565315) (lf 565315)) (lf 6778560549) (lf 3285391)) (node (node (lf 57728185999397) (lf 7896017198347805163550) (lf 57728185999397) (lf 57728185999397)) (node (lf 128107668971721) (lf 127553416003606) (lf 128107668971721) (lf 128107668971721)) (lf 1957999) (lf 89620801191966))) (node (node (node (lf 4765048839) (lf 963882476215304259) (lf 4765048839) (lf 4765048839)) (node (lf 101716973740197) (lf 7822284272944942678060) (lf 101716973740197) (lf 101716973740197)) (node (lf 135804250415315) (lf 6789149506826970382372) (lf 135804250415315) (lf 135804250415315)) (lf 17248821441)) (node (node (lf 11879456911) (lf 7896026197850478526480) (lf 11879456911) (lf 11879456911)) (node (lf 516157) (lf 7822284278442500816950) (lf 516157) (lf 516157)) (lf 6510338135) (lf 3178821)) (node (node (lf 1302559) (lf 8264952076524132401176) (lf 1302559) (lf 1302559)) (node (lf 125908377247941) (lf 6125057697579801018376) (lf 125908377247941) (lf 125908377247941)) (lf 7449927719) (lf 3416479)) (node (node (lf 1351112876580225060) (lf 7822338308443889827870) (lf 1351112876580225060) (lf 1351112876580225060)) (node (lf 1679437) (lf 127554355527716) (lf 1679437) (lf 1679437)) (lf 16577896691) (lf 86866653634590))) (node (node (node (lf 79790579942186610048679940) (lf 6420151563962208682000) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 93696104703966975552176150) (lf 6715425586424339398702) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 48934106603593) (lf 1044949473900167206) (lf 48934106603593) (lf 48934106603593)) (lf 3490065)) (node (node (lf 1745049) (lf 7896161305839299887120) (lf 1745049) (lf 1745049)) (node (lf 4362575917) (lf 918839882334961728) (lf 4362575917) (lf 4362575917)) (lf 193520556818524) (lf 3457359)) (node (node (lf 1400995) (lf 7822338305145354944536) (lf 1400995) (lf 1400995)) (node (lf 1035937878814244998) (lf 1044931879700856840) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 860233) (lf 107212048023568)) (node (node (lf 61027123585063) (lf 963865983540641832) (lf 61027123585063) (lf 61027123585063)) (node (lf 12322848423038629232654) (lf 15839133804) (lf 12322848423038629232654) (lf 12322848423038629232654)) (lf 2023543) (lf 94568939372588))) (node (node (node (lf 13624270987) (lf 7895918111459421437968) (lf 13624270987) (lf 13624270987)) (node (lf 9076653869361651826838) (lf 7822338317239982850094) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 103971162662587912732344344) (lf 1044953872617767000) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 3211559)) (node (node (lf 100615985504407) (lf 783709901133512728) (lf 100615985504407) (lf 100615985504407)) (node (lf 12819226783) (lf 963882476215320652) (lf 12819226783) (lf 12819226783)) (lf 1990887) (lf 3473755)) (node (node (lf 88859811084653856798556166) (lf 1008893184392364062) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 114912455614661) (lf 130851414065166) (lf 114912455614661) (lf 114912455614661)) (lf 1941613) (lf 878301993096364056)) (node (node (lf 131403384938639) (lf 1008911876090232872) (lf 131403384938639) (lf 131403384938639)) (node (lf 5704933395) (lf 118760409858116) (lf 5704933395) (lf 5704933395)) (lf 7986815033) (lf 878307492533633076)))) (node (node (node (node (lf 1335443) (lf 954868679756505152) (lf 1335443) (lf 1335443)) (node (lf 16308936883) (lf 7527082324569524437036) (lf 16308936883) (lf 16308936883)) (node (lf 16443416773) (lf 135254426697816) (lf 16443416773) (lf 16443416773)) (lf 17249001663)) (node (node (lf 96217938927759) (lf 7822203192758487072784) (lf 96217938927759) (lf 96217938927759)) (node (lf 4362543145) (lf 8265042163909842763828) (lf 4362543145) (lf 4362543145)) (node (lf 778323) (lf 8781623065464292442182) (lf 778323) (lf 778323)) (lf 3359035)) (node (node (lf 48932092846089) (lf 7084333434206809341976) (lf 48932092846089) (lf 48932092846089)) (node (lf 1614019) (lf 90169080578056) (lf 1614019) (lf 1614019)) (lf 15638241445) (lf 3482023)) (node (node (lf 1400875) (lf 7527091324072197799966) (lf 1400875) (lf 1400875)) (node (lf 8560262142083443769540) (lf 8560036930209727168534) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 16040943791) (lf 783715955963707422))) (node (node (node (lf 13355786375) (lf 117653516173379) (lf 13355786375) (lf 13355786375)) (node (lf 16443154611) (lf 7896107278036934131756) (lf 16443154611) (lf 16443154611)) (node (lf 119311441649815) (lf 972874287541846052) (lf 119311441649815) (lf 119311441649815)) (lf 3293443)) (node (node (lf 114910844559503) (lf 864770298527350800) (lf 114910844559503) (lf 114910844559503)) (node (lf 516147) (lf 900819986267308086) (lf 516147) (lf 516147)) (lf 6376054815) (lf 3342661)) (node (node (lf 10551960982613777399822) (lf 819738700300075032) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1026937276696404162) (lf 8560027915313891016712) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 16577798375) (lf 734173610343907344)) (node (node (lf 97318390292645) (lf 963857187447881758) (lf 97318390292645) (lf 97318390292645)) (node (lf 1495254456089550916) (lf 11812519974) (lf 1495254456089550916) (lf 1495254456089550916)) (lf 16577880243) (lf 963877533244899358))) (node (node (node (lf 84122371432583) (lf 7526956208386795044880) (lf 84122371432583) (lf 84122371432583)) (node (lf 105015777091751) (lf 7896017207143898185774) (lf 105015777091751) (lf 105015777091751)) (node (lf 53332287348761) (lf 114361558761528) (lf 53332287348761) (lf 53332287348761)) (lf 3473689)) (node (node (lf 1237015) (lf 6346391613663047041048) (lf 1237015) (lf 1237015)) (node (lf 4362592303) (lf 954868679756595264) (lf 4362592303) (lf 4362592303)) (lf 141302345441489) (lf 3424597)) (node (node (lf 55528894341157) (lf 963853888912998424) (lf 55528894341157) (lf 55528894341157)) (node (lf 48933166964805) (lf 936856483759947784) (lf 48933166964805) (lf 48933166964805)) (lf 128108541542600) (lf 1008895936393117712)) (node (node (lf 11142328842320922066958) (lf 1008905279020367912) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 123709085556937) (lf 107764488110136) (lf 123709085556937) (lf 123709085556937)) (lf 7986667575) (lf 1008913530458210348))) (node (node (node (lf 1679499) (lf 864770297587630096) (lf 1679499) (lf 1679499)) (node (lf 31339772813353) (lf 963865983540903982) (lf 31339772813353) (lf 31339772813353)) (node (lf 123709622509769) (lf 936856486981173304) (lf 123709622509769) (lf 123709622509769)) (lf 3391789)) (node (node (lf 118209782161559) (lf 900803493189976088) (lf 118209782161559) (lf 118209782161559)) (node (lf 1441187619047702584) (lf 963886874261880910) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 1925315) (lf 3375457)) (node (node (lf 127005875298439) (lf 7822194193255813709854) (lf 127005875298439) (lf 127005875298439)) (node (lf 119311039013063) (lf 140749300678670) (lf 119311039013063) (lf 119311039013063)) (lf 7315693645) (lf 900827138058944536)) (node (node (lf 8781505959233624260750) (lf 954875276826345512) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14430134419) (lf 13960265798) (lf 14430134419) (lf 14430134419)) (lf 7852466233) (lf 1008905279020490804)))) (node (node (node (node (lf 4630585349) (lf 1008911880586788928) (lf 4630585349) (lf 4630585349)) (node (lf 1482805) (lf 8264952087519248678956) (lf 1482805) (lf 1482805)) (node (lf 48934106488855) (lf 17181769832) (lf 48934106488855) (lf 48934106488855)) (lf 140753999085790)) (node (node (lf 711647915559436422) (lf 7527082309176361648144) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 101717107974297) (lf 954862082686828596) (lf 101717107974297) (lf 101717107974297)) (node (lf 1827027) (lf 1044953874765250648) (lf 1827027) (lf 1827027)) (lf 3350935)) (node (node (lf 12416393367) (lf 7895990173451506008088) (lf 12416393367) (lf 12416393367)) (node (lf 46734412161093) (lf 107761266884616) (lf 46734412161093) (lf 46734412161093)) (lf 16443547845) (lf 3277175)) (node (node (lf 7181033515) (lf 7379562407478526738462) (lf 7181033515) (lf 7181033515)) (node (lf 8560262142083443769480) (lf 140751448227862) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 202317522370664) (lf 878301993499017246))) (node (node (node (lf 11208417415) (lf 123158389325902) (lf 11208417415) (lf 11208417415)) (node (lf 16443154597) (lf 7896125292435443646508) (lf 16443154597) (lf 16443154597)) (node (lf 9076798002144061571270) (lf 8560262117887677497380) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3482023)) (node (node (lf 1466515) (lf 7822320286348798918672) (lf 1466515) (lf 1466515)) (node (lf 417835) (lf 954863182198456374) (lf 417835) (lf 417835)) (lf 15101321375) (lf 3342663)) (node (node (lf 122058542669974) (lf 7527136356769936703512) (lf 122058542669974) (lf 122058542669974)) (node (lf 98530627489893313900199942) (lf 7969741112153366380552) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 16040911047) (lf 107212047712272)) (node (node (lf 11879686309) (lf 8265105202209998159902) (lf 11879686309) (lf 11879686309)) (node (lf 130306155323589) (lf 135251071254566) (lf 130306155323589) (lf 130306155323589)) (lf 7852679221) (lf 94568939094056))) (node (node (node (lf 900803498022609030) (lf 8264825971336519286800) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 100617327796375) (lf 8264961095818015064110) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332287332377) (lf 140749837828152) (lf 53332287332377) (lf 53332287332377)) (lf 3473695)) (node (node (lf 47830433718279) (lf 7084261376612771282968) (lf 47830433718279) (lf 47830433718279)) (node (lf 4228243487) (lf 8265096213702441074752) (lf 4228243487) (lf 4228243487)) (lf 942181) (lf 3359063)) (node (node (lf 125906229502117) (lf 8265105198911463276568) (lf 125906229502117) (lf 125906229502117)) (node (lf 48933166964745) (lf 1044949471886901256) (lf 48933166964745) (lf 48933166964745)) (lf 7449976939) (lf 711652308504789016)) (node (node (lf 97318524510351) (lf 954863182198259752) (lf 97318524510351) (lf 97318524510351)) (node (lf 123159329734856) (lf 127555697705016) (lf 123159329734856) (lf 123159329734856)) (lf 16577781975) (lf 864786790463569966))) (node (node (node (lf 13758734481) (lf 963849490866176016) (lf 13758734481) (lf 13758734481)) (node (lf 35737953558553) (lf 7084369478396991160372) (lf 35737953558553) (lf 35737953558553)) (node (lf 123709622493337) (lf 1153049060304551992) (lf 123709622493337) (lf 123709622493337)) (lf 3359023)) (node (node (lf 100615985488007) (lf 963853888912687128) (lf 100615985488007) (lf 100615985488007)) (node (lf 175926223028280) (lf 9530466318) (lf 175926223028280) (lf 175926223028280)) (lf 1597603) (lf 3490145)) (node (node (lf 1035927981061849222) (lf 7822203200455068467230) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 119310502125705) (lf 1071971070053826574) (lf 119310502125705) (lf 119310502125705)) (lf 15906726093) (lf 83568118751256)) (node (node (lf 106114751766673) (lf 117653516173352) (lf 106114751766673) (lf 106114751766673)) (node (lf 102762974726248130400632900) (lf 135253218738246) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 1693418338057388088) (lf 954863182198366262))))) (node (node (node (node (node (lf 1138823) (lf 1008913531129298998) (lf 1138823) (lf 1138823)) (node (lf 105564995944592) (lf 6641611587432091074604) (lf 105564995944592) (lf 105564995944592)) (node (lf 12544308438262711230532) (lf 15973613678) (lf 12544308438262711230532) (lf 12544308438262711230532)) (lf 17181868268)) (node (node (lf 25840603766799) (lf 7527046280379342618640) (lf 25840603766799) (lf 25840603766799)) (node (lf 35737953542185) (lf 7379562419573154644020) (lf 35737953542185) (lf 35737953542185)) (node (lf 1008925627905540248) (lf 972891881875374148) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 3424565)) (node (node (lf 7895918115861830975622) (lf 7527046284777389129752) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 140750441922744) (lf 16509747227) (lf 140750441922744) (lf 140750441922744)) (lf 7315693637) (lf 3309923)) (node (node (lf 57728185999399) (lf 7527082316872943042590) (lf 57728185999399) (lf 57728185999399)) (node (lf 128107668906181) (lf 108861718052886) (lf 128107668906181) (lf 128107668906181)) (lf 130307497500845) (lf 1008895936929988632))) (node (node (node (lf 4764803079) (lf 963880284506996808) (lf 4764803079) (lf 4764803079)) (node (lf 93091568025198314593337380) (lf 7379562415175108132908) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 103366625961301253300994070) (lf 135256305746036) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 2105569)) (node (node (lf 1187857) (lf 7084369458605781860368) (lf 1187857) (lf 1187857)) (node (lf 101717040857240) (lf 7379562420672666271798) (lf 101717040857240) (lf 101717040857240)) (lf 6510321741) (lf 3506497)) (node (node (lf 119309428007049) (lf 810731501045317656) (lf 119309428007049) (lf 119309428007049)) (node (lf 117111747322053) (lf 130851011411976) (lf 117111747322053) (lf 117111747322053)) (lf 7047274567) (lf 3539321)) (node (node (lf 8633859947400709554314) (lf 8265006123018195828766) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 13758980235) (lf 101166076067876) (lf 13758980235) (lf 13758980235)) (lf 7986913395) (lf 918823944785068062))) (node (node (node (lf 13745036271623) (lf 1008923970718318659) (lf 13745036271623) (lf 13745036271623)) (node (lf 93694038668630720082395158) (lf 7896161321232462676012) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 9076798001593970114710) (lf 1044931881714122790) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3293449)) (node (node (lf 1482899) (lf 954842291477528592) (lf 1482899) (lf 1482899)) (node (lf 1466539) (lf 7527172407557188288576) (lf 1466539) (lf 1466539)) (lf 1585320401457348696) (lf 3457357)) (node (node (lf 352291) (lf 7822320290746845429784) (lf 352291) (lf 352291)) (node (lf 127008023044231) (lf 891809492369981448) (lf 127008023044231) (lf 127008023044231)) (lf 1908841) (lf 864770297789153296)) (node (node (lf 1433647) (lf 1008900880973791272) (lf 1433647) (lf 1433647)) (node (lf 43435743043599) (lf 1704112) (lf 43435743043599) (lf 43435743043599)) (lf 16443547829) (lf 123158389325864))) (node (node (node (lf 1171595) (lf 7084261372214724771856) (lf 1171595) (lf 1171595)) (node (lf 9076653869361651925158) (lf 7896071250339426730030) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332287234073) (lf 127557308907624) (lf 53332287234073) (lf 53332287234073)) (lf 3309861)) (node (node (lf 87421443301523) (lf 7895918115857467949080) (lf 87421443301523) (lf 87421443301523)) (node (lf 12819292335) (lf 8265096218100487585864) (lf 12819292335) (lf 12819292335)) (lf 1876163) (lf 3359067)) (node (node (lf 1368103) (lf 86866653413406) (lf 1368103) (lf 1368103)) (node (lf 57730333745161) (lf 91268994875406) (lf 57730333745161) (lf 57730333745161)) (lf 16040943819) (lf 878300893584719896)) (node (node (lf 131404458762415) (lf 105558351282216) (lf 131404458762415) (lf 131404458762415)) (node (lf 1728595) (lf 17181376568) (lf 1728595) (lf 1728595)) (lf 7986913369) (lf 1008901984982138926)))) (node (node (node (node (lf 1204363) (lf 105564055650368) (lf 1204363) (lf 1204363)) (node (lf 7717969971) (lf 8264925065921484406828) (lf 7717969971) (lf 7717969971)) (node (lf 134704738771141) (lf 127557845188696) (lf 134704738771141) (lf 134704738771141)) (lf 1999084)) (node (node (lf 43433863667727) (lf 6641611572038928285712) (lf 43433863667727) (lf 43433863667727)) (node (lf 3825639465) (lf 7896071253637961613364) (lf 3825639465) (lf 3825639465)) (node (lf 761931) (lf 140751448621126) (lf 761931) (lf 761931)) (lf 3408183)) (node (node (lf 31337759301641) (lf 8264916047727113371672) (lf 31337759301641) (lf 31337759301641)) (node (lf 581699) (lf 7231799291609604079624) (lf 581699) (lf 581699)) (lf 15906709733) (lf 3375473)) (node (node (lf 57727112224777) (lf 8264952079822667284510) (lf 57727112224777) (lf 57727112224777)) (node (lf 119311039013001) (lf 135249997512726) (lf 119311039013001) (lf 119311039013001)) (lf 7449960495) (lf 86865915215902))) (node (node (node (lf 9597689991) (lf 1008918473160097859) (lf 9597689991) (lf 9597689991)) (node (lf 12416622771) (lf 7896071249239915102252) (lf 12416622771) (lf 12416622771)) (node (lf 119311441748119) (lf 7969741127546529169444) (lf 119311441748119) (lf 119311441748119)) (lf 3187075)) (node (node (lf 14026940559) (lf 8264961079325340647440) (lf 14026940559) (lf 14026940559)) (node (lf 499755) (lf 7896071254737473241142) (lf 499755) (lf 499755)) (lf 6510338127) (lf 3195205)) (node (node (lf 10551816850382935736334) (lf 7084369463003828371480) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 8412670172896167502018) (lf 792723703497785352) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 7986798663) (lf 3383707)) (node (node (lf 1351139264859291684) (lf 7896125284738862252062) (lf 1351139264859291684) (lf 1351139264859291684)) (node (lf 1495245658989871172) (lf 130852890460196) (lf 1495245658989871172) (lf 1495245658989871172)) (lf 16443662547) (lf 107212987547678))) (node (node (node (lf 79791760533807327459983364) (lf 6641512492847125954576) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 93696104730989123407757334) (lf 7084360467899201519662) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 5973401685) (lf 8560262118987189125158) (lf 5973401685) (lf 5973401685)) (lf 3522833)) (node (node (lf 14295670937) (lf 8265096187314162008080) (lf 14295670937) (lf 14295670937)) (node (lf 4094074925) (lf 7822338327135587500096) (lf 4094074925) (lf 4094074925)) (lf 193520556818520) (lf 3539279)) (node (node (lf 1466531) (lf 7896125281440327368728) (lf 1466531) (lf 1466531)) (node (lf 8486466154191170060422) (lf 936849886690082824) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 860201) (lf 954842291477438480)) (node (node (lf 61026049777679) (lf 864790088797028392) (lf 61026049777679) (lf 61026049777679)) (node (lf 12322920480632667160590) (lf 15973351534) (lf 12322920480632667160590) (lf 12322920480632667160590)) (lf 7986896951) (lf 963864884029186092))) (node (node (node (lf 1187979) (lf 8264852992934283558928) (lf 1187979) (lf 1187979)) (node (lf 9076653868811560468630) (lf 7896125293534955274286) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123709622509781) (lf 1108004267401068632) (lf 123709622509781) (lf 123709622509781)) (lf 3309863)) (node (node (lf 118208171548823) (lf 810731499300388888) (lf 118208171548823) (lf 118208171548823)) (node (lf 1564847) (lf 1008918473160114252) (lf 1564847) (lf 1564847)) (lf 1892547) (lf 3490139)) (node (node (lf 88859811120682653817520134) (lf 6641602572536254922782) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 119310502125765) (lf 134149948997646) (lf 119310502125765) (lf 119310502125765)) (lf 7315742797) (lf 864774695835664408)) (node (node (lf 7010555477762724118670) (lf 963880277192015912) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14430150867) (lf 127556503011396) (lf 14430150867) (lf 14430150867)) (lf 7986683961) (lf 954862082686738484)))) (node (node (node (node (lf 1597587) (lf 954870336271843392) (lf 1597587) (lf 1597587)) (node (lf 12282388627) (lf 810742496161595436) (lf 12282388627) (lf 12282388627)) (node (lf 1098997070630109380) (lf 17181638744) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 17248936159)) (node (node (lf 96217938911371) (lf 7895990169053459496976) (lf 96217938911371) (lf 96217938911371)) (node (lf 4362543129) (lf 7822338320538517733428) (lf 4362543129) (lf 4362543129)) (node (lf 778315) (lf 9002983994349209714758) (lf 778315) (lf 778315)) (lf 3391803)) (node (node (lf 1261056277933662230) (lf 7379481339386699038744) (lf 1261056277933662230) (lf 1261056277933662230)) (node (lf 1630403) (lf 91268592222216) (lf 1630403) (lf 1630403)) (lf 16443613413) (lf 3506547)) (node (node (lf 3154485291) (lf 7822239229252087496734) (lf 3154485291) (lf 3154485291)) (node (lf 7969930299079227113608) (lf 140749300744214) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 16040911023) (lf 783713201077731358))) (node (node (node (lf 10134610055) (lf 117660831105102) (lf 10134610055) (lf 10134610055)) (node (lf 12416622757) (lf 8265042159511796252716) (lf 12416622757) (lf 12416622757)) (node (lf 135804116164807) (lf 1044931881579905060) (lf 135804116164807) (lf 135804116164807)) (lf 3326211)) (node (node (lf 14027202705) (lf 7822284257551779889168) (lf 14027202705) (lf 14027202705)) (node (lf 516139) (lf 8265042165009354391606) (lf 516139) (lf 516139)) (lf 6375989279) (lf 3162439)) (node (node (lf 86441664369572064459407374) (lf 7896026202248525037592) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1026937276964839618) (lf 792724803009429512) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 15638257863) (lf 711647910458277904)) (node (node (lf 11879686315) (lf 1008893184392675358) (lf 11879686315) (lf 11879686315)) (node (lf 114912724082885) (lf 118758396592166) (lf 114912724082885) (lf 114912724082885)) (lf 1108019665060905138) (lf 1008895937332641822))) (node (node (node (lf 110511187370119) (lf 684626313432203280) (lf 110511187370119) (lf 110511187370119)) (node (lf 135802505339063) (lf 8264952088618760306734) (lf 135802505339063) (lf 135802505339063)) (node (lf 5973401625) (lf 972878686393663544) (lf 5973401625) (lf 5973401625)) (lf 3359007)) (node (node (lf 47830433718291) (lf 6420178589958019465240) (lf 47830433718291) (lf 47830433718291)) (node (lf 4362592287) (lf 963875879145553984) (lf 4362592287) (lf 4362592287)) (lf 123709958062288) (lf 3473749)) (node (node (lf 88255274378863047984037892) (lf 1008889885857792024) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 57729259987013) (lf 9076680864566774104072) (lf 57729259987013) (lf 57729259987013)) (lf 128108541542600) (lf 1008885487811190800)) (node (node (lf 11142328850567594852366) (lf 864791188308672552) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 114912724066449) (lf 108863999754296) (lf 114912724066449) (lf 114912724066449)) (lf 13798700558169410289718) (lf 819750800632234030))) (node (node (node (lf 13758734475) (lf 900799095143464976) (lf 13758734475) (lf 13758734475)) (node (lf 31339772813337) (lf 1008901980485697582) (lf 31339772813337) (lf 31339772813337)) (node (lf 123709622509721) (lf 972891881070067768) (lf 123709622509721) (lf 123709622509721)) (lf 3440941)) (node (node (lf 100615985488019) (lf 918817891967893528) (lf 100615985488019) (lf 100615985488019)) (node (lf 1441187619047702584) (lf 1008922871206674510) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 1925283) (lf 3408225)) (node (node (lf 819750800901554310) (lf 8264916051025648255006) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 128107132035271) (lf 1153022669206519822) (lf 128107132035271) (lf 128107132035271)) (lf 7315693613) (lf 918817891968114712)) (node (node (lf 106114751783085) (lf 963882476215304232) (lf 106114751783085) (lf 106114751783085)) (node (lf 8929188018558074372242) (lf 118760544075846) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 7047159865) (lf 1008913530995081268)))) (node (node (node (node (lf 4630814725) (lf 1008911876090257472) (lf 4630814725) (lf 4630814725)) (node (lf 31339638579237) (lf 7084369473998944649260) (lf 31339638579237) (lf 31339638579237)) (node (lf 65426915254295) (lf 135255768875116) (lf 65426915254295) (lf 65426915254295)) (lf 140753999085758)) (node (node (lf 783705509597364358) (lf 810727102998806544) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 106115288719513) (lf 963869282075787316) (lf 106115288719513) (lf 106115288719513)) (node (lf 1827019) (lf 140751985573976) (lf 1827019) (lf 1827019)) (lf 3375425)) (node (node (lf 119307280507017) (lf 8264925054926368129048) (lf 119307280507017) (lf 119307280507017)) (node (lf 46734412128261) (lf 108860778528776) (lf 46734412128261) (lf 46734412128261)) (lf 16443547813) (lf 3309943)) (node (node (lf 11745468587) (lf 7527136360068471586846) (lf 11745468587) (lf 11745468587)) (node (lf 8560262142083443753096) (lf 1153040261929697302) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 202317522370664) (lf 864777994168983582))) (node (node (node (lf 13355901063) (lf 963886874261880899) (lf 13355901063) (lf 13355901063)) (node (lf 1098979476296319140) (lf 8265060173910305767468) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 8191327264458147414166) (lf 9076843009546522525732) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3514795)) (node (node (lf 1728659) (lf 8265042144118633463824) (lf 1728659) (lf 1728659)) (node (lf 1007659) (lf 963870381587415094) (lf 1007659) (lf 1007659)) (lf 1827031) (lf 3457353)) (node (node (lf 122058542669966) (lf 864774696573861912) (lf 122058542669966) (lf 122058542669966)) (node (lf 98531217785703672605851654) (lf 8560036922513145774088) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 16040911015) (lf 783715955024183312)) (node (node (lf 130304007577765) (lf 810742494416699432) (lf 130304007577765) (lf 130304007577765)) (node (lf 14027432133) (lf 17181229094) (lf 14027432133) (lf 14027432133)) (lf 7852433461) (lf 98960543219752))) (node (node (node (lf 109960827576454) (lf 6346391609265000529936) (lf 109960827576454) (lf 109960827576454)) (node (lf 135801968418983) (lf 7379562416274619760686) (lf 135801968418983) (lf 135801968418983)) (node (lf 5973385289) (lf 972885283463430212) (lf 5973385289) (lf 5973385289)) (lf 3490079)) (node (node (lf 47832447000599) (lf 7379409281792660979736) (lf 47832447000599) (lf 47832447000599)) (node (lf 12953575607) (lf 8265105220901695832128) (lf 12953575607) (lf 12953575607)) (lf 106994141370981130044981282) (lf 3408215)) (node (node (lf 98967590576290) (lf 774706000279437342) (lf 98967590576290) (lf 98967590576290)) (node (lf 57729259986953) (lf 140751448113160) (lf 57729259986953) (lf 57729259986953)) (lf 109412288176133265261412394) (lf 878288798956634136)) (node (node (lf 131403519221931) (lf 963870381587218472) (lf 131403519221931) (lf 131403519221931)) (node (lf 114912656949392) (lf 129754720993336) (lf 114912656949392) (lf 114912656949392)) (lf 16577781943) (lf 918829992434565166))) (node (node (node (lf 1679533) (lf 1008885487810969616) (lf 1679533) (lf 1679533)) (node (lf 4362543159) (lf 7379517383576880857140) (lf 4362543159) (lf 4362543159)) (node (lf 123709622395033) (lf 1153052358839484472) (lf 123709622395033) (lf 123709622395033)) (lf 3457327)) (node (node (lf 118208171532423) (lf 1008889885857480728) (lf 118208171532423) (lf 118208171532423)) (node (lf 175926223011896) (lf 114358739755022) (lf 175926223011896) (lf 175926223011896)) (lf 8929278100447367282850) (lf 3514795)) (node (node (lf 31338833174565) (lf 7895990176750040891422) (lf 31338833174565) (lf 31338833174565)) (node (lf 128106595147913) (lf 1098992667818098702) (lf 128106595147913) (lf 128106595147913)) (lf 15906726061) (lf 107212584894488)) (node (node (lf 105564995961004) (lf 123151745400872) (lf 105564995961004) (lf 105564995961004)) (node (lf 12544200349672429731908) (lf 17181491270) (lf 12544200349672429731908) (lf 12544200349672429731908)) (lf 1693417238545760312) (lf 963870381587324982))))) (node (node (node (node (node (lf 1204359) (lf 900825483422752832) (lf 1204359) (lf 1204359)) (node (lf 1466419) (lf 7084333445201925619756) (lf 1466419) (lf 1466419)) (node (lf 119311307530437) (lf 16376266868) (lf 119311307530437) (lf 119311307530437)) (lf 17181868268)) (node (node (lf 43432789811215) (lf 7822194185559232315408) (lf 43432789811215) (lf 43432789811215)) (node (lf 35737953542169) (lf 7527136372163099492404) (lf 35737953542169) (lf 35737953542169)) (node (lf 1008925627771322520) (lf 1044949475913433156) (lf 1008925627771322520) (lf 1008925627771322520)) (lf 3473717)) (node (node (lf 7896026205551489900690) (lf 774702704026288152) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 140750441922736) (lf 16509788278) (lf 140750441922736) (lf 140750441922736)) (lf 7852564549) (lf 3391851)) (node (node (lf 57727112241161) (lf 810734799580200990) (lf 57727112241161) (lf 57727112241161)) (node (lf 119310502109321) (lf 13959872534) (lf 119310502109321) (lf 119310502109321)) (lf 15906480301) (lf 1008889885857701912))) (node (node (node (lf 4764852231) (lf 1008916274136809539) (lf 4764852231) (lf 4764852231)) (node (lf 11363716799950966136882) (lf 7527136367765052981292) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 103367511432038939215151126) (lf 17181884534) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 2105537)) (node (node (lf 18253750286) (lf 7379517363785671557136) (lf 18253750286) (lf 18253750286)) (node (lf 105565532897432) (lf 7527136373262611120182) (lf 105565532897432) (lf 105565532897432)) (lf 6241820749) (lf 3522881)) (node (node (lf 972878684850667656) (lf 7822230218754297856024) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 125907840344261) (lf 135249057988616) (lf 125907840344261) (lf 125907840344261)) (lf 7047274535) (lf 3187075)) (node (node (lf 1417261) (lf 7822320294045380313118) (lf 1417261) (lf 1417261)) (node (lf 15772246155) (lf 13959987236) (lf 15772246155) (lf 15772246155)) (lf 7852679219) (lf 918821190502998046))) (node (node (node (lf 22541666230281) (lf 1008923977362178134) (lf 22541666230281) (lf 22541666230281)) (node (lf 93696104730989123407855654) (lf 8265096202707324796972) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1777753) (lf 8560118003799113007142) (lf 1777753) (lf 1777753)) (lf 3326217)) (node (node (lf 1745043) (lf 963849490866487312) (lf 1745043) (lf 1745043)) (node (lf 12752142506) (lf 7822320312737077985344) (lf 12752142506) (lf 12752142506)) (lf 1585320401457348696) (lf 3539277)) (node (node (lf 1351843) (lf 8265042148516679974936) (lf 1351843) (lf 1351843)) (node (lf 1035945575462789314) (lf 114361021562888) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 860263) (lf 878307490117713936)) (node (node (lf 25841409253391) (lf 810743593928343592) (lf 25841409253391) (lf 25841409253391)) (node (lf 61028197523471) (lf 14496956504) (lf 61028197523471) (lf 61028197523471)) (lf 16443416757) (lf 819749701120606252))) (node (node (node (lf 1400971) (lf 711647911196475408) (lf 1400971) (lf 1400971)) (node (lf 9076653869361651925142) (lf 8265006131814288850990) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510288921) (lf 129756332163180) (lf 6510288921) (lf 6510288921)) (lf 3326245)) (node (node (lf 100615582834835) (lf 8264852997332330070040) (lf 100615582834835) (lf 100615582834835)) (node (lf 12819292319) (lf 8265105225299742343240) (lf 12819292319) (lf 12819292319)) (lf 1876131) (lf 3391835)) (node (node (lf 30239724216359) (lf 954849988058611742) (lf 30239724216359) (lf 30239724216359)) (node (lf 12101532535098123534404) (lf 11812323342) (lf 12101532535098123534404) (lf 12101532535098123534404)) (lf 16040943787) (lf 819744752580083736)) (node (node (lf 131403519221903) (lf 954868679756480552) (lf 131403519221903) (lf 131403519221903)) (node (lf 5839167571) (lf 108864805060676) (lf 5839167571) (lf 5839167571)) (lf 7986913337) (lf 1008913530592428078)))) (node (node (node (node (lf 1335435) (lf 105558351306816) (lf 1335435) (lf 1335435)) (node (lf 12282405043) (lf 7084360466799689891884) (lf 12282405043) (lf 12282405043)) (node (lf 14564368581) (lf 129756868477016) (lf 14564368581) (lf 14564368581)) (lf 17249001711)) (node (node (lf 87420906365067) (lf 6715398548333900709904) (lf 87420906365067) (lf 87420906365067)) (node (lf 3825639449) (lf 8265006135112823734324) (lf 3825639449) (lf 3825639449)) (node (lf 1007709) (lf 8560262136579375169606) (lf 1007709) (lf 1007709)) (lf 3424567)) (node (node (lf 48929945346057) (lf 6641611576436974796824) (lf 48929945346057) (lf 48929945346057)) (node (lf 614467) (lf 7969669054559328321544) (lf 614467) (lf 614467)) (lf 16443580645) (lf 3408241)) (node (node (lf 57728185999369) (lf 7084369466302363254814) (lf 57728185999369) (lf 57728185999369)) (node (lf 128107132035209) (lf 17181098006) (lf 128107132035209) (lf 128107132035209)) (lf 7449927727) (lf 107212987236382))) (node (node (node (lf 10134560903) (lf 116559171977294) (lf 10134560903) (lf 10134560903)) (node (lf 12148170917) (lf 8265006130714777223212) (lf 12148170917) (lf 12148170917)) (node (lf 122610110881943) (lf 8560036937906308562980) (lf 122610110881943) (lf 122610110881943)) (lf 3195139)) (node (node (lf 97316511015049) (lf 7379562399781945344016) (lf 97316511015049) (lf 97316511015049)) (node (lf 499739) (lf 8265006136212335362102) (lf 499739) (lf 499739)) (lf 6510338079) (lf 3260741)) (node (node (lf 10551960965571011592206) (lf 7379517368183718068248) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 954875284611965122) (lf 6789140484234552836104) (lf 954875284611965122) (lf 954875284611965122)) (lf 6912794663) (lf 734170311808974864)) (node (node (lf 1351139265865949226) (lf 8265060166213724373022) (lf 1351139265865949226) (lf 1351139265865949226)) (node (lf 1495254455082893380) (lf 135250937036836) (lf 1495254455082893380) (lf 1495254455082893380)) (lf 16443662515) (lf 954849988058832926))) (node (node (node (lf 79791760605864921497911300) (lf 7084234350616960499728) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 101717107957927) (lf 810743595673223214) (lf 101717107957927) (lf 101717107957927)) (node (lf 48934106603545) (lf 9076843010646034153510) (lf 48934106603545) (lf 48934106603545)) (lf 3375385)) (node (node (lf 1745077) (lf 8265105194513416765456) (lf 1745077) (lf 1745077)) (node (lf 1564735) (lf 7896125303430559924288) (lf 1564735) (lf 1564735)) (lf 193520556802136) (lf 3375445)) (node (node (lf 29140078370853) (lf 8265060162915189489688) (lf 29140078370853) (lf 29140078370853)) (node (lf 1035945575395639430) (lf 8560117987306438590472) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 128108541542600) (lf 963849490866397200)) (node (node (lf 11142112669538808283150) (lf 918833285130780712) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 12322920488879339945998) (lf 16510222454) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 7986798679) (lf 1008900885470511148))) (node (node (node (lf 11611021451) (lf 774698303698042896) (lf 11611021451) (lf 11611021451)) (node (lf 1515577) (lf 8265060175009817395246) (lf 1515577) (lf 1515577)) (node (lf 119311441764553) (lf 140751985311832) (lf 119311441764553) (lf 119311441764553)) (lf 3326247)) (node (node (lf 100615582834823) (lf 819738698689347608) (lf 100615582834823) (lf 100615582834823)) (node (lf 1564831) (lf 7896161338824648720460) (lf 1564831) (lf 1564831)) (lf 1892515) (lf 3539291)) (node (node (lf 100617059360903) (lf 7084324430306089467934) (lf 100617059360903) (lf 100617059360903)) (node (lf 128106595147973) (lf 135249460641806) (lf 128106595147973) (lf 128106595147973)) (lf 7315742765) (lf 878307490654584856)) (node (node (lf 8781505959783715651750) (lf 1008916274136809512) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 16309199059) (lf 135253084520516) (lf 16309199059) (lf 16309199059)) (lf 7852597337) (lf 963869282075697204)))) (node (node (node (node (lf 873787397950750854) (lf 963875879145463872) (lf 873787397950750854) (lf 873787397950750854)) (node (lf 16308953267) (lf 7822230229749414133804) (lf 16308953267) (lf 16308953267)) (node (lf 1761367) (lf 134155988795496) (lf 1761367) (lf 1761367)) (lf 17248936127)) (node (node (lf 96217938911367) (lf 8264925050528321617936) (lf 96217938911367) (lf 96217938911367)) (node (lf 3825541145) (lf 7896125296833490157620) (lf 3825541145) (lf 3825541145)) (node (lf 680011) (lf 1153040265150922822) (lf 680011) (lf 680011)) (lf 3506491)) (node (node (lf 1261056277933662216) (lf 7527055291976643887128) (lf 1261056277933662216) (lf 1261056277933662216)) (node (lf 1663171) (lf 11812274184) (lf 1663171) (lf 1663171)) (lf 15906676933) (lf 3539315)) (node (node (lf 3020251147) (lf 7896026205547059920926) (lf 3020251147) (lf 3020251147)) (node (lf 8560226109437932765320) (lf 7231952421693516349462) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 131407344877742) (lf 810734798842003486))) (node (node (node (lf 11208351879) (lf 123156241842254) (lf 11208351879) (lf 11208351879)) (node (lf 134702591025317) (lf 918828887218683948) (lf 134702591025317) (lf 134702591025317)) (node (lf 135804116164759) (lf 140749300858916) (lf 135804116164759) (lf 135804116164759)) (lf 3350935)) (node (node (lf 114910844559497) (lf 7896071233846752313360) (lf 114910844559497) (lf 114910844559497)) (node (lf 516123) (lf 7896125297933001785398) (lf 516123) (lf 516123)) (lf 15101321431) (lf 3211591)) (node (node (lf 104464276177038) (lf 8264961083723387158552) (lf 104464276177038) (lf 104464276177038)) (node (lf 1630279) (lf 6789149491433807593480) (lf 1630279) (lf 1630279)) (lf 15638257831) (lf 878288798419763216)) (node (node (lf 11611234469) (lf 7896161313535881281566) (lf 11611234469) (lf 11611234469)) (node (lf 14027432139) (lf 127554489745446) (lf 14027432139) (lf 14027432139)) (lf 2007157) (lf 1008893184392585246))) (node (node (node (lf 110511187435657) (lf 7822104113566684741648) (lf 110511187435657) (lf 110511187435657)) (node (lf 101717107859607) (lf 7084369475098456277038) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332287332425) (lf 1044936280431722552) (lf 53332287332425) (lf 53332287332425)) (lf 3408159)) (node (node (lf 30238650343447) (lf 6641539518842936737816) (lf 30238650343447) (lf 30238650343447)) (node (lf 4228309039) (lf 1008911876090347584) (lf 4228309039) (lf 4228309039)) (lf 140752589668568) (lf 3490133)) (node (node (lf 88255274414891845003001860) (lf 7896161310237346398232) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 40136939708425) (lf 936857583271591944) (lf 40136939708425) (lf 40136939708425)) (lf 15638249672) (lf 1008913528579162128)) (node (node (lf 11142328850567594819598) (lf 918834384642424872) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 123709085556881) (lf 13960151096) (lf 123709085556881) (lf 123709085556881)) (lf 16577880279) (lf 864786790262095907))) (node (node (node (lf 1417361) (lf 918813493921382416) (lf 1417361) (lf 1417361)) (node (lf 3825655861) (lf 8265096203806836424750) (lf 3825655861) (lf 3825655861)) (node (lf 119311441666201) (lf 1044949475108126776) (lf 119311441666201) (lf 119311441666201)) (lf 3457325)) (node (node (lf 118208171532435) (lf 83568118530072) (lf 118208171532435) (lf 118208171532435)) (node (lf 1441187619047702584) (lf 1008923970718318670) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 1990851) (lf 3440993)) (node (node (lf 1035927981531652258) (lf 6641611579735509680158) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 114912455614601) (lf 972891878251495438) (lf 114912455614601) (lf 114912455614601)) (lf 7315497005) (lf 918841536568459288)) (node (node (lf 97318524526737) (lf 1008918473160097832) (lf 97318524526737) (lf 97318524526737)) (node (lf 1744981) (lf 127556637229126) (lf 1744981) (lf 1744981)) (lf 1693418338862825560) (lf 864791188510081078)))) (node (node (node (node (lf 1006706695) (lf 1008913531800387648) (lf 1006706695) (lf 1006706695)) (node (lf 33538930286629) (lf 7379517379178834346028) (lf 33538930286629) (lf 33538930286629)) (node (lf 47834326425623) (lf 17181802604) (lf 47834326425623) (lf 47834326425623)) (lf 140753998954686)) (node (node (lf 783713206245908618) (lf 7822230214356251344912) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 106115288703129) (lf 1008905279020580916) (lf 106115288703129) (lf 106115288703129)) (node (lf 1728715) (lf 140753461969006) (lf 1728715) (lf 1728715)) (lf 3408193)) (node (node (lf 12416393353) (lf 6715425574329711493144) (lf 12416393353) (lf 12416393353)) (node (lf 97926681079912863791333380) (lf 13959757832) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 15369543845) (lf 3408249)) (node (node (lf 15772000427) (lf 864777995108745246) (lf 15772000427) (lf 15772000427)) (node (lf 5302231115) (lf 1153052356557783062) (lf 5302231115) (lf 5302231115)) (lf 24696963180) (lf 864780749256523806))) (node (node (node (lf 13356032135) (lf 963886881576763476) (lf 13356032135) (lf 13356032135)) (node (lf 1499191) (lf 954857684640317484) (lf 1499191) (lf 1499191)) (node (lf 9076798002144061571222) (lf 1153049058962374692) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3547567)) (node (node (lf 12013723795) (lf 7822338300747308433424) (lf 12013723795) (lf 12013723795)) (node (lf 94905178124558540946620442) (lf 1008906378532208694) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (lf 14967038111) (lf 3375437)) (node (node (lf 999903581552427150) (lf 7822284261949826400280) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 98531217821732469624815622) (lf 1153012773199069192) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 16577781959) (lf 819744752043212816)) (node (node (lf 15906250925) (lf 864785690750451752) (lf 15906250925) (lf 15906250925)) (node (lf 15906513101) (lf 12349472824) (lf 15906513101) (lf 15906513101)) (lf 16443662549) (lf 105564055535656))) (node (node (node (lf 109961364447366) (lf 6420178585559972954128) (lf 109961364447366) (lf 109961364447366)) (node (lf 135801968418967) (lf 7527136368864564609070) (lf 135801968418967) (lf 135801968418967)) (node (lf 48933972287513) (lf 1044942877501489220) (lf 48933972287513) (lf 48933972287513)) (lf 3522847)) (node (node (lf 30238650327059) (lf 7526983234382605828120) (lf 30238650327059) (lf 30238650327059)) (node (lf 12953575599) (lf 7822338331533634011208) (lf 12953575599) (lf 12953575599)) (lf 1892581) (lf 3424599)) (node (node (lf 1026919682631049378) (lf 810734797835272222) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 57730333745221) (lf 8560262102494514708488) (lf 57730333745221) (lf 57730333745221)) (lf 16040960235) (lf 83567380332568)) (node (node (lf 105015240155303) (lf 1008906378532012072) (lf 105015240155303) (lf 105015240155303)) (node (lf 123159329734800) (lf 130854232637496) (lf 123159329734800) (lf 123159329734800)) (lf 16577650871) (lf 95668451000366))) (node (node (node (lf 112161729937546) (lf 6641602564839673528336) (lf 112161729937546) (lf 112161729937546)) (node (lf 31339772715033) (lf 7527091336166825705524) (lf 31339772715033) (lf 31339772715033)) (node (lf 1008925627905638600) (lf 936857587298123844) (lf 1008925627905638600) (lf 1008925627905638600)) (lf 3506479)) (node (node (lf 118209782210711) (lf 6641602569237720039448) (lf 118209782210711) (lf 118209782210711)) (node (lf 141300197744817) (lf 13154345028) (lf 141300197744817) (lf 141300197744817)) (lf 7315726437) (lf 3539297)) (node (node (lf 22542605918217) (lf 8264925058224903012382) (lf 22542605918217) (lf 22542605918217)) (node (lf 119311039013061) (lf 140751448162318) (lf 119311039013061) (lf 119311039013061)) (lf 130307900154029) (lf 954846689523949592)) (node (node (lf 97318457409680) (lf 963886874261880872) (lf 97318457409680) (lf 97318457409680)) (node (lf 12544308438262711230546) (lf 14497218648) (lf 12544308438262711230546) (lf 12544308438262711230546)) (lf 1007731) (lf 963877534855512118))))) (node (node (node (node (node (lf 1335431) (lf 900827140743299136) (lf 1335431) (lf 1335431)) (node (lf 3691421747) (lf 7527055302971760164908) (lf 3691421747) (lf 3691421747)) (node (lf 14564368595) (lf 16510484598) (lf 14564368595) (lf 14564368595)) (lf 2097396)) (node (node (lf 43433863553039) (lf 7895981161854204739600) (lf 43433863553039) (lf 43433863553039)) (node (lf 4362543157) (lf 864790089736650804) (lf 4362543157) (lf 4362543157)) (node (lf 778333) (lf 972891882009591878) (lf 778333) (lf 778333)) (lf 3522869)) (node (node (lf 7896026205551489900678) (lf 7822194189957278826520) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 140750441873584) (lf 140750642700356) (lf 140750441873584) (lf 140750441873584)) (lf 7852564517) (lf 3342701)) (node (node (lf 31338833158153) (lf 7822230222052832739358) (lf 31338833158153) (lf 31338833158153)) (node (lf 128106595131529) (lf 118757322850326) (lf 128106595131529) (lf 128106595131529)) (lf 1067481769849749676) (lf 1008913529116033048))) (node (node (node (lf 4764917767) (lf 954875276826345539) (lf 4764917767) (lf 4764917767)) (node (lf 11363716799950966136868) (lf 864785691690139692) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 119311441748167) (lf 792724804888477732) (lf 119311441748167) (lf 119311441748167)) (lf 17248821441)) (node (node (lf 18253750280) (lf 7822239221555506102288) (lf 18253750280) (lf 18253750280)) (node (lf 105565532881048) (lf 864791189248278582) (lf 105565532881048) (lf 105565532881048)) (lf 1826911) (lf 3547567)) (node (node (lf 253979) (lf 7896017195049270280216) (lf 253979) (lf 253979)) (node (lf 125908377215173) (lf 17180983304) (lf 125908377215173) (lf 125908377215173)) (lf 7449927751) (lf 3219847)) (node (node (lf 59926403964965) (lf 8265042151815214858270) (lf 59926403964965) (lf 59926403964965)) (node (lf 1053954476615417994) (lf 118758262374436) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 111830139851395719213236274) (lf 89620801503262))) (node (node (node (lf 40133852274697) (lf 5829855753602429288464) (lf 40133852274697) (lf 40133852274697)) (node (lf 93696104730989123407855638) (lf 8265105209906579554348) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 53332287348821) (lf 1153022670817132582) (lf 53332287348821) (lf 53332287348821)) (lf 3457297)) (node (node (lf 1482905) (lf 1008885487811280912) (lf 1482905) (lf 1482905)) (node (lf 4362575925) (lf 8265042170506912530496) (lf 4362575925) (lf 4362575925)) (lf 1585320401457348696) (lf 3359055)) (node (node (lf 1368227) (lf 918817892102406168) (lf 1368227) (lf 1368227)) (node (lf 963880284776317062) (lf 972874285662797832) (lf 963880284776317062) (lf 963880284776317062)) (lf 860261) (lf 918823943845543952)) (node (node (lf 34637770711055) (lf 864786790262095912) (lf 34637770711055) (lf 34637770711055)) (node (lf 12322920488879339946054) (lf 15570698344) (lf 12322920488879339946054) (lf 12322920488879339946054)) (lf 1103514964915290292) (lf 900827139401121836))) (node (node (node (lf 1663115) (lf 7822131135164449013776) (lf 1663115) (lf 1663115)) (node (lf 9076626847213796245654) (lf 8265042160611307880494) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 5973286937) (lf 130855843790958) (lf 5973286937) (lf 5973286937)) (lf 3162407)) (node (node (lf 118207768879251) (lf 774702701744554008) (lf 118207768879251) (lf 118207768879251)) (node (lf 1564855) (lf 954875276826361932) (lf 1564855) (lf 1564855)) (lf 1925351) (lf 3440987)) (node (node (lf 88858040197222780681601030) (lf 963857187447570462) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12101460469257547055112) (lf 13959806990) (lf 12101460469257547055112) (lf 12101460469257547055112)) (lf 1071986469458493610) (lf 819738699561877528)) (node (node (lf 131403384971431) (lf 963875879145439272) (lf 131403384971431) (lf 131403384971431)) (node (lf 7718215763) (lf 13960249412) (lf 7718215763) (lf 7718215763)) (lf 7986815065) (lf 864790088998453300)))) (node (node (node (node (lf 1597579) (lf 107215269249088) (lf 1597579) (lf 1597579)) (node (lf 12148170899) (lf 7379508371979579588652) (lf 12148170899) (lf 12148170899)) (node (lf 16443449557) (lf 134154915053656) (lf 16443449557) (lf 16443449557)) (lf 17249001695)) (node (node (lf 96216999387271) (lf 7084333429808762830864) (lf 96216999387271) (lf 96216999387271)) (node (lf 35737953443865) (lf 7896107282434980642868) (lf 35737953443865) (lf 35737953443865)) (node (lf 761883) (lf 8707836089169320017990) (lf 761883) (lf 761883)) (lf 3522871)) (node (node (lf 48932092846103) (lf 6715398552731947221016) (lf 48932092846103) (lf 48932092846103)) (node (lf 680003) (lf 8559964864919107715080) (lf 680003) (lf 680003)) (lf 15638241477) (lf 3457393)) (node (node (lf 10920940896786378440740) (lf 7379517371482252951582) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 128107668906121) (lf 8560027923010472411158) (lf 128107668906121) (lf 128107668906121)) (lf 7449731119) (lf 774708756708950046))) (node (node (node (lf 11208302727) (lf 116553870327875) (lf 11208302727) (lf 11208302727)) (node (lf 134702322573477) (lf 7822320301741961707564) (lf 134702322573477) (lf 134702322573477)) (node (lf 135804250415303) (lf 828759099465728036) (lf 135804250415303) (lf 135804250415303)) (lf 3219847)) (node (node (lf 114908697059465) (lf 7527136352371890192400) (lf 114908697059465) (lf 114908697059465)) (node (lf 1007677) (lf 7527172402059630149686) (lf 1007677) (lf 1007677)) (lf 6376054863) (lf 3293509)) (node (node (lf 10551960982613777399830) (lf 7527091320773662916632) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1026932878649893058) (lf 7969732104954111623176) (lf 1026932878649893058) (lf 1026932878649893058)) (lf 16040927463) (lf 878285499884830736)) (node (node (lf 1351139265865949220) (lf 954849988058923038) (lf 1351139265865949220) (lf 1351139265865949220)) (node (lf 1495254456089550922) (lf 17181212708) (lf 1495254456089550922) (lf 1495254456089550922)) (lf 16577880275) (lf 963857187447791646))) (node (node (node (lf 79791760605869319544422404) (lf 7379382255796850196496) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 135802102669491) (lf 7822230230848925761582) (lf 135802102669491) (lf 135802102669491)) (node (lf 6510288983) (lf 1153049059096592422) (lf 6510288983) (lf 6510288983)) (lf 3424537)) (node (node (lf 116560313385106) (lf 711652306692849688) (lf 116560313385106) (lf 116560313385106)) (node (lf 4362592311) (lf 8265060184905422045248) (lf 4362592311) (lf 4362592311)) (lf 123710025179345) (lf 3391829)) (node (node (lf 29140078338053) (lf 954846689524039704) (lf 29140078338053) (lf 29140078338053)) (node (lf 1646665) (lf 1153022668803866632) (lf 1646665) (lf 1646665)) (lf 15638249700) (lf 963877532305375248)) (node (node (lf 11142328850567594852390) (lf 98961281417256) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 12322920488879339913230) (lf 2097328) (lf 12322920488879339913230) (lf 12322920488879339913230)) (lf 7986798647) (lf 1008900880973979692))) (node (node (node (lf 1417355) (lf 810727101253877776) (lf 1417355) (lf 1417355)) (node (lf 35737953558581) (lf 954858784151945262) (lf 35737953558581) (lf 35737953558581)) (node (lf 119311441764505) (lf 1108013063494090856) (lf 119311441764505) (lf 119311441764505)) (lf 3375401)) (node (node (lf 118207768879239) (lf 864774695634141208) (lf 118207768879239) (lf 118207768879239)) (node (lf 1581121) (lf 8265105227498765598796) (lf 1581121) (lf 1581121)) (lf 1990891) (lf 3318163)) (node (node (lf 127005875364007) (lf 7527046288075924013086) (lf 127005875364007) (lf 127005875364007)) (node (lf 110514274869385) (lf 17181032462) (lf 110514274869385) (lf 110514274869385)) (lf 59930564993069) (lf 900803493190197272)) (node (node (lf 8781505959783715651726) (lf 112155421147176) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 16309215443) (lf 17181474884) (lf 16309215443) (lf 16309215443)) (lf 7852597305) (lf 1008905283517022260)))) (node (node (node (node (lf 2483101701) (lf 963877535526600768) (lf 2483101701) (lf 2483101701)) (node (lf 8929043885775664726162) (lf 7896017206044386557996) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 65426915254343) (lf 135255500439656) (lf 65426915254343) (lf 65426915254343)) (lf 16577847487)) (node (node (lf 6420178585566483398790) (lf 7084360451406527102992) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 106115288719541) (lf 8265060178308352278580) (lf 106115288719541) (lf 106115288719541)) (node (lf 104576584825608356753915930) (lf 1153056757825585222) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3522875)) (node (node (lf 10268893321) (lf 783709903281045528) (lf 10268893321) (lf 10268893321)) (node (lf 1728707) (lf 101164197019656) (lf 1728707) (lf 1728707)) (lf 15906676901) (lf 3162487)) (node (node (lf 7181017131) (lf 8264961087021922041886) (lf 7181017131) (lf 7181017131)) (node (lf 8560262138234951729288) (lf 1153022669743390742) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 7449976937) (lf 819744752982736926))) (node (node (node (lf 13355835527) (lf 123151745400899) (lf 13355835527) (lf 13355835527)) (node (lf 16443187381) (lf 7822338316140471222316) (lf 16443187381) (lf 16443187381)) (node (lf 135804653068487) (lf 8560118002699601379364) (lf 135804653068487) (lf 135804653068487)) (lf 3449251)) (node (node (lf 1237139) (lf 8265006115321614434320) (lf 1237139) (lf 1237139)) (node (lf 1007679) (lf 8265060179407863906358) (lf 1007679) (lf 1007679)) (lf 1843423) (lf 3293511)) (node (node (lf 122056462221454) (lf 7379562404179991855128) (lf 122056462221454) (lf 122056462221454)) (node (lf 47834058006599) (lf 936839991085285384) (lf 47834058006599) (lf 47834058006599)) (lf 16577847527) (lf 89619861667856)) (node (node (lf 15906218155) (lf 8265096195010743402526) (lf 15906218155) (lf 15906218155)) (node (lf 15906480331) (lf 130853024677926) (lf 15906480331) (lf 15906480331)) (lf 7852679253) (lf 1008913529518686238))) (node (node (node (lf 83572548509830) (lf 7895891089861657165840) (lf 83572548509830) (lf 83572548509830)) (node (lf 135802102669479) (lf 7379517380278345973806) (lf 135802102669479) (lf 135802102669479)) (node (lf 6510288981) (lf 1107986675215024184) (lf 6510288981) (lf 6510288981)) (lf 3440927)) (node (node (lf 47830836387863) (lf 6715326495137909162008) (lf 47830836387863) (lf 47830836387863)) (node (lf 4228309023) (lf 7896161332227578953792) (lf 4228309023) (lf 4228309023)) (lf 140752589668560) (lf 3539285)) (node (node (lf 88255274414894044026257412) (lf 8265096191712208519192) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 57730333745223) (lf 972891877848842248) (lf 57730333745223) (lf 57730333745223)) (lf 15638233288) (lf 734173610880778264)) (node (node (lf 97318524510375) (lf 100060793061416) (lf 97318524510375) (lf 97318524510375)) (node (lf 123709085524113) (lf 118759604551736) (lf 123709085524113) (lf 123709085524113)) (lf 16577880247) (lf 864786796906020910))) (node (node (node (lf 1679505) (lf 954842291477217296) (lf 1679505) (lf 1679505)) (node (lf 35737953558569) (lf 8265105211006091182126) (lf 35737953558569) (lf 35737953558569)) (node (lf 123709622493385) (lf 1098992670636671032) (lf 123709622493385) (lf 123709622493385)) (lf 3522861)) (node (node (lf 118209782145171) (lf 954846689523728408) (lf 118209782145171) (lf 118209782145171)) (node (lf 175926223028284) (lf 8265105231896812109908) (lf 175926223028284) (lf 175926223028284)) (lf 1990819) (lf 3473761)) (node (node (lf 1035923583015338118) (lf 7084333437505344225310) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 128107668906183) (lf 1044949472289554446) (lf 128107668906183) (lf 128107668906183)) (lf 13429720636300764741676) (lf 89620398850072)) (node (node (lf 106114751783057) (lf 116553870327848) (lf 106114751783057) (lf 106114751783057)) (node (lf 64327403610181) (lf 134153707094086) (lf 64327403610181) (lf 64327403610181)) (lf 1693418338862694456) (lf 100066497511478)))) (node (node (node (node (lf 1543577607) (lf 918844288233209928) (lf 1543577607) (lf 1543577607)) (node (lf 64325255864357) (lf 7527091331768779194412) (lf 64325255864357) (lf 64325255864357)) (node (lf 65426780905495) (lf 135255903092846) (lf 65426780905495) (lf 65426780905495)) (lf 140753462083774)) (node (node (lf 783713206245908614) (lf 7896017190651223769104) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 105565532897460) (lf 8265096207105371308084) (lf 105565532897460) (lf 105565532897460)) (lf 14899888330) (lf 3440961)) (node (node (lf 14563877001) (lf 7084360455804573614104) (lf 14563877001) (lf 14563877001)) (node (lf 97926681115941660810297348) (lf 118756383326216) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 7449944167) (lf 3424633)) (node (node (lf 11745452171) (lf 7822284265248361283614) (lf 11745452171) (lf 11745452171)) (node (lf 7181295691) (lf 91270471270436) (lf 7181295691) (lf 7181295691)) (lf 24696963176) (lf 864777994370547742))) (node (node (node (lf 7305658333200028598407) (lf 1008922871206674499) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 34638441930791) (lf 963864884029276204) (lf 34638441930791) (lf 34638441930791)) (node (lf 9076770979996205891734) (lf 828759099599945766) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3178761)) (node (node (lf 1253523) (lf 7896125277042280857616) (lf 1253523) (lf 1253523)) (node (lf 1564851) (lf 8265096208204882935862) (lf 1564851) (lf 1564851)) (lf 1826975) (lf 3391821)) (node (node (lf 303139) (lf 7896071238244798824472) (lf 303139) (lf 303139)) (node (lf 127008023060679) (lf 828759097586679816) (lf 127008023060679) (lf 127008023060679)) (lf 16577781927) (lf 864770297587589136)) (node (node (lf 15906218149) (lf 918828887084204072) (lf 15906218149) (lf 15906218149)) (node (lf 15906480325) (lf 13154779204) (lf 15906480325) (lf 15906480325)) (lf 16443662517) (lf 13086867496))) (node (node (node (lf 109961364504713) (lf 6641539514444890226704) (lf 109961364504713) (lf 109961364504713)) (node (lf 135802505322663) (lf 864786791201767470) (lf 135802505322663) (lf 135802505322663)) (node (lf 5973385241) (lf 972886382975057990) (lf 5973385241) (lf 5973385241)) (lf 3178789)) (node (node (lf 30238650327047) (lf 711652309242986520) (lf 30238650327047) (lf 30238650327047)) (node (lf 12953575583) (lf 954873077803106376) (lf 12953575583) (lf 12953575583)) (lf 1925349) (lf 3539287)) (node (node (lf 125355869642914) (lf 864777994169024542) (lf 125355869642914) (lf 125355869642914)) (node (lf 48933166948361) (lf 9076842994153359736840) (lf 48933166948361) (lf 48933166948361)) (lf 15906726091) (lf 783715955561054232)) (node (node (lf 97318524477583) (lf 900825483422728232) (lf 97318524477583) (lf 97318524477583)) (node (lf 123159329702032) (lf 134152767569976) (lf 123159329702032) (lf 123159329702032)) (lf 1112522164304265398) (lf 107214061289518))) (node (node (node (lf 1171471) (lf 6715389541134645952528) (lf 1171471) (lf 1171471)) (node (lf 3825655849) (lf 819754093462863924) (lf 3825655849) (lf 3825655849)) (node (lf 1008925627905638552) (lf 7969885260326791331908) (lf 1008925627905638552) (lf 1008925627905638552)) (lf 3522863)) (node (node (lf 118209782145159) (lf 6715389545532692463640) (lf 118209782145159) (lf 118209782145159)) (node (lf 141300197695665) (lf 13288562758) (lf 141300197695665) (lf 141300197695665)) (lf 7047258181) (lf 3162467)) (node (node (lf 57727112241189) (lf 6715425577628246376478) (lf 57727112241189) (lf 57727112241189)) (node (lf 128107132035269) (lf 11812388886) (lf 128107132035269) (lf 128107132035269)) (lf 15906676941) (lf 963853888912908312)) (node (node (lf 864788446912544912) (lf 1008922871206674472) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 12544308436063486623812) (lf 15570960488) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 1007723) (lf 1008906383028650038))))))
set_option maxRecDepth 524288 in
private def p21091 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x125a372c6e7092d1b8e37484968d271b8c24b46318dca125a15ec6930579000631880008c6718cc0004d8b8a720d12012c0251b15355e2358d569adf00a46b74d598626356269dc0291a7531ae18a8c6a9a2712cc6894c5785ba315a0d1c149034505de0a3817682eb051c0ba43a7862a0e9a0b0c14502c105760a2815c82bf05140af4173828e05ca196c31106590cce188833286970c4c1a542178296085a1f9c31707e50cae188832a99fb00e467e46b7806a1ada68bc2e71a2d0cbe1dd832e85830b0c16082629b3f0fac21c4d63816e358a375c03106991a5624b82bd0d2a1baa6cec03119d714e46754d9b840232c41014cb585c632d234ac6fb0d2919b634c866c849b09341624d9984ae0a920bcc14702f205dc12681d69aab14f46aa4d978de61b3e39486ce99b700f466d431f86120c7a0b5c14102d533560a3825519a93656033849e9b2700dc1a646ab8d56013a21bc11d00b910ce21b84329ab700ec6ad4407880e127a1a4c31300620d226c8c11f00b9363e25b84d68d231cac34882bc9b1b139c2a74d8b8a4e0f1419d4d8989de165202cc11f00b1361e08b805c9b0b1434694433186220cc26c1c53119e9360611b840f0b8d356e299831306ee356a35bc1df19ed141628286b6886710cc24f47258976187a12fc5ad0589096e12d825f05891c6e295830b0c86107c35b85d30dde1c6a38bc7250e2d041e299836d020d0e0e1c185548153018c054809a9aff15742c34d7d85d60b126bdc30900320c7a6bcc55d0b2935de298854e8e4f068416246ab8e4e1aaa6bac019088135ce2868d718a6a153a6b7c1410a5a05aa67ec53519f935b60a381789ad70bb425f861c9ad30bb46b3c4bf027106ce0d982c49acb335c35a4d63846e033a282c6ef0cd510b624d83c0885710b4215849e88830c2428283f7063d10fe21f84990881339601e8ce49ac311bc6afc3eb0879357628c840b07092da61888b688c8714ac20f833c84d31bbc321426784ce0afc1344d5b88620d2a1a2c3130689356601b83489aaf12d42694cd5807a33526aac42f0689041e287854c820b041c00281049aa70a0c6a64d519aa2354c5d4818717b1354e0c5818d174535465908b1703122c420adc14502b5353e16984ad1a19353614a8291123d352e26a838b09ad19d638886748cef1a9c33b4d498326074a204c409093d094e1298d47849e0b126a2c4b709a5350e0438b798b1e2de26a0c0b7019d34fe031807c98cf332416285b1042d31966328c670b2e318a1d8c2dd07611a5e15e86a70d2d1a36390868c9a7b12e42694c5380c602622f5cc530bd534c60118d309a7714b419d4d398a76165219dc30b067534de08e82a69a6b0c2c014833c9a67083416247278e4e1902202c405093d34c6185833b009a1ace35987250c7d34be04e803e9a5b001400580989a57066c0f546d18e421b421c2c311070a0cc22d7c4fb0b5e127a694c52f0a9d349e140829315451c7e16882f48c6f18dc38f431d86120c72692c7250d65348e5d08bc702fe2ec20a9c13f02a53486297854c8b5716ac24f4d1f8b8a181a68ec2ed0271346e1ce84a30755346625f82ed0c3d03a617280e89a1b34342634d178976177430e4d15824e0b5c06a812e9a27049c16c808b026134462e085bd09f5343e2648d0d85ee342e37c86fb0d45342617084b70c4e187429b86090aba18ba683c4b71a0d0ec60cd81f303dd0eb61d6848b0761341e3138d0585c2187a681c42518df1b7432b462f8c0e18242d4851309f508d60a2851b046a0582316c641000218bc3164c6b8ac60e9a62bc1f30601193e390864e8bd731a462a85eb18dd314e62b8c530bd231aa62bc5f30bce315a680c2eb0c4133fe28885508a0314040a94cfd828e09540bc4cfb85ce186a67cc40f08fd33de0a3853502ed33d6286854e99e708541624cf1841a098a677c1a503fd33b61f5849e8d5f1bbc35746618e4e1982332c3730a6633aa31ac6350cc9075e0ee81d705891b8638486e0868f0c4c1a34ceb86260d22672c31319c918f632e84c90c7a1bf266fc4ad09662902329ccdf0ca533a61e48ce78c721962672c5410691338e05b810099c30f4426946c78d8e337e39586f099bb031400a434d86260d3266dc3130a820d3266cc72b0d8d1a1e31e868699af1c9c3554cd58a8205e236cc6f10d931cac36c46398c721b22338c7290ce11b7631b86dc99a71abc3778662982b152c0a68c32981f066c0f645f18a6215322abc5570bda17bc5eb455797b217c460545558aaa13742ab4bdf97be303c2f98c1499a31674387c6390e1d333e14e8300999b09ac665c2c303e133260a4814b0589331e1d1849e998b16143054cc38a96167a324c2cf195d18ee35180a50c761922660c5c90b12188265fc225197b1a74340c7290d0132ee18a8317093d32e622583e507f932de1f28424996b08346584cb3810a32a2658c19b058932be103824681d303a409c4cad8a1a15325b4c5190661199e39286668dff022c2c78b68813f08045b2409d813a000c04f46a58c7a1a9233fc63d0cfd18ae31586ff09b519ee388867a8cf31cac33c4cab816e0052654c12705a60bdc0988ca78d36329639586528cb71bec32d42fb8956132217cc2fb05520be2651c127095a0b4c0974ca18b1e167a266c3a10781132e26684870995327e13c82cf05f1) (ReplayFast.packedGroup 6 0x182c2bf8579093e0fbc27d4e45894613220d4ce4503513ac60318cdc9bf703546514d0385260be252dcd03025d22b625880d7025d07e60fc83048b0b0e742528496863f07b40f780631bf5027e17082ed13320bac52d809d115a020c04f42b18b0a1822125c01909fe148c125804f0c8218fc66b8d25063e112c19e424b8a46006427f845f08a62f7c18f424984960ac41244eaf81723742381c0210e053ab600d8509063d3aae233846508a62b92195c51506553aa60d2850082a7006c2848152863b13fc18e4da58a7216526bbc50b1b4a35dc3104ea78bba09aa0dfc517037e057a752c5370b293a8e0f2809c9d4305f40264e9f88f611cc1a24e9d9a263a6e65382f48ceb19d43504e998a7235e274bc38d0aa93a5629886209b1b142c6c6858686570df41dc840b06550cf6011833c8d671acc3214e9389ce161a747c023030e3a3a748c1811d1f04440274e8d85a60bd2745c0d70259373e2a0803d1b9d3a2628a851308253a1e17a868d8d1a1a7a742c563093d3a0e034849e81f703d407d80149d03128c71a4e7f8b7e170c27d4e7d808a029a73dc4e909ba171a075c4bd01d604e209ac2e501f204d273cc085026239de32984ca9ceb132c0528e738c961bf224dc49d093610f20d7c653098d06ae0d782ab035539c66428b5906aa322238bc6a90e2e174a737c3e5089a0ff2341c2870d0538e61648e389cdb0f943494e598bba396253dc28704f629ea735c0ef0249380e1438e0285e70b241794e69896e188c26b4e67877a182270dc0851c35399625a847309a5398e17086250609398616e81fc9cbf0534145854b182a0bfc61b4e5d832605940e74e5b8326022c0e94e5981e2099272bc4b709a938ae71585fa9cab0b84729c6250605394631286069c9f0b2c0a6828b044d37b616c858f09660e740458dec9c9b022c33fc1d30cfe0f32667c2dd199d392e31486089c9316c46ee4e478cb6074a339c2cb040e09c40a682210ce606ba33ec51702b9196e32d867c9c8b0ae41114e438cf2074a720c4a108ae130a71fc6251be538f62a58c68999f07dc6674e3b88ae0ff271cc193035938de35286c48d0716ec1648e310d3a0bcc15982b1035a0894339c6830ce538c633886811c6138d61ce83ae9c67144c2e384ef0b0d38c60d682b9044938be2898d7e9c5b12dc3104e2b8d0e1c8a70ac4b70c460b9c304861d0c3e15ec70a4e2985060bca036c06d0029389e31c83cc9c4b14541984e238d0e1b5a710c6230c0d387e25b862309a9387603780bf0029386e16b84b101c2174409982471c331a3432b4e178a7605d270ac5370c5d384e0be8c429c231a943914e0f8966022c0994e0d8a961682705c2e10c4a0c14704c1bd0c11381e387859e9be307cc6f84e0587d610ea701c5bb0bed38060b282449bff12d423984d49bfb0e741e64dfb806a00526fcc44f099537de29e83449bdb37b41e64df585c20c0a6f9c1f71be30b741824def81b6091a6f6cce7026519fe33f86ca869314f41a44deb874e127a6f4c0d10b9209926f3c51102b9379601d83469bc70b6c14d83029bc30294429c6470cb12126171824d03e11bee42988490116211a1bdc37b0df532ae0198caa9bbf14b40b44ddd8172085a6edc4b70c39376601b8cea9baf006408884418d561102371c6390dc507a601a81e89b1313a46c44dd58a3a057a6e9c51d066137462d682169b9f14746db4dcd80ce31aa2b2c1a3058906c60d885650345372e00c804e89bf13bc26f85c6847308e428d436983be02a2197c369065d0dfe287837f065d37261d786c30dc5371e28885078466058210fc21f0a0d3716284831c83af14cc0eb45078a0e05522b3c3a10acd370e10682649b8314a40b44dbf8166080a6acc3890aa9075e1b98d5882e705e426e816102be08a40d881d7058a09440b946b38d66012a28dc51b02c136f610682e304c936e60178db89b7714440af44998932134a669c50902a6334c18f4db98a6a14446dbcd6d02ee058465a815e9b6b14740b04db38702016a6d8c1b902bd36be1d483da8e0714940c2816883d307a43814dad858a36a60db85618ac236a26d5c4c70c621bca208c411066536a603281a29b4f14bc6bc4da58a1634a26d1c1c3034a07f26d0c2e70589359665a82a49aa70bfc101485788ca113c42b4d0985da12fc09d42df85be04d2666c02f00b51c263848c2e97bf359419e472b897e04da394c49b09a51c8601787048e3710445b4471980620d1a37dc0310df51c561718ccc8677148c19d45058a0a35ba389c06b00291c4625c813a8e1330cc0c18c268e0b0784381c53b02ed1c062a0834a8df714cc1a546f9804e1c6a2abc55717bd0cbe188832e8c870c2c32146ef85de354a280c13f0a011a9e6848d068257049c0954131824e04c20abc13f02ad055609f815486430c24190464984de1922099c127026504be093812e825b049c09641678282059a19ec30b067905a60a0816886730c2c19c468f8d4e1a3a32ec6a70cb9192e353864a8dab1bec37c46998df61b52319c6990c65191634c864480031bbc00046c38e221b0a35dc7110d75191e38886468d071c84341455b8e52156a318c7290c610af639482bc8d7f1ca435f46938e561a4a344c72b0d111bb638487188b4f1c542d346e98e26169a2adc7050ab5136e38184da8dcf1c0426d44978dda)) (q (ReplayFast.packedGroup 6 0x33ea7ccc2e1060a097476e80a3013a07f403d8f709f2f03242e34f7187ba2df268ccf71131502f605e82c484bb0bb46648d18817b097405e4e87859e3a1a2d7ccbb0b5d18161708f2d0a1a142c3024f958a962ea27c9c14d0a960a2c61b40bd817a16c27c8c0a304062f3a2d8c5b1042d146e16b851a9f1f0a7c5f14f8d82fe2d62730c4bd1abd0c0e73083029f1705345d04f89858e08920cac19503593e1e0518f829f0b06f40ff42bd83260b2c15e4f25840e09cc7924f839c1207fa7c0c00b019d3dfe0518f3c8d1b081c1678eb50d1a09127bec28705f13a1e1378e869ef714642e34f7989662baa7bbc3dd16cd3dd60068007012d16362c685450b3d3dce2e8844b0bed3cee1768cc91e761822383c66d0e0d091e13982469e7715ec79d4efb88a63bea6b0c5dd1ac1334e7b98cd315193dce143827515593dc60428a9c8447081c1114f6f87be302277ccef90d213db606b81128c7718ec17c4f598d3632947ac4ebf9d7e268a7b5c0850dd13da614382f29e3f0b9c78f4f679c7229ca7b2c6471c25334e13d8a8085cb0b946694f5b850e0bd212cc25903d5075610982c482c314440b041d183aa0acc0e84e879d0e19227acc56113f53ad616782f49c330b5c75a451b81c212c41238e19025d09c61388a8105062ab2138c27104ee2a32180c51b038108ae051822b06023d6410682e3058a067c03e8f5b052e08dc30582031da13d6e051822b018e39547ad41ef85d2332406184bf03de34227b1cf0b06053d660638f630456028c1528f589ec739543128f0a853b0a7472a4c7798ee178463a4ec78b223b1a7b0c2c903592e4e06a8b929de33bc430541ef99763bca0f6c1ef03da00d46294f5f800601f27aec3df17a93d6e1018eff1779255e4ab846708be2b8a4abc95708b625127accf051eaf080c5de4f5589d2153a59ec18316793d4e2858f2c9ea306440f844ef89de139c2ef47238d1e1c8a0a4c149028e07b27a7c3eb08da0c8c20940f9810a37842b040f381f203cc00a456185ae3b32180c22b06023d3c10682370c1615846d04f4f86023d3c06382a49e9f08ac0518b138c4a0b840fe830496232c84589817f16213c2e11b86068ceb19d47a64d198c123cec2ae8d188603028c78583009bdf17446f74edf87e2127a180c22b01460c040ff8ede9e9b0b2417b4e9182c63a427a5c6571e93193c089464b8c96029a7a3c6bf0d9e0eac24a83f89e8b064c59d4f43994a1ba2778c23b0a2e3bc2723c295008a0452180c0a304560b840fe830099a712f407e813c9677163c72344258ba20f9422580e108492cd61068cd28c5b18b402741898312310a594cb351652062459d4f419c122f3a79bc4bf19753a562978e949c27021c0524c338ba20f9452dc4b114b508ae0638f371c1630cc11581b7058a0b9c1524c339e6e309e11b860a96572cac6198e1316912cae59581850316309a79fc1bd0c153cde70580c71dfe028c5ea807b07b93c167828f3713d13cf61ee8bc2845f0b0c11781c09e7735ac68c84bf0a6e162a77fceff13d20a544a04f398c4a37c2595cb2b02fe2cca79bc27f052a24d279ac08316e13cce1a98b549e630d047024033827200cc09d4bcb97622d940e58bca9e5f00b40804f2d8a9e34a4298861a87e70fcc24f4f2b9e56060c0c08b209e572ed40c68b129e5308b41624f27805e35b2776c2eb1dd932de2268cb69e4b03541234f23808e119c08a4f21859e09e417a4f1f8bba1882770c0a31dc13c7634d82f89e37164c6804eed8b2616447764e399d9a02146f046758cea38e278cc4b11951162e65d862e8a7f0bac2c981ed0a7e3b220ccc1990b16074a78bc08319513c2e17684bf1e153c561698ecc9e2715242d04f1181de0d0421f4f0f85220be20cec19d05890736344867902ca09dc0e64f0d85b204c2107c20f19613bce04a8ef29d7f021456a4e0181060b6475f41cd9c020ae40e64f0b8276018c76c4177807205da784c4bf01d13c1e2598d149e0b0a4c13d89349e070b4c1498e9b11593c0665381309dff0a4414988fa9dfb0b44169897c9df7036c0894ef983220b1277bc2c5033a165277ac2c304753bce04980148b6729040428972842308442d94ef182be08ea3e8c7cd0fa213ea777c9fb010a25a2703ce070d413bb66588cc9042213ea723cd1305b2391a762c5db1d89068e1d083a303453bae0cf81f09dd30814161824502c607c2773c2d3059e265a52cc2d114b13ae61698eb894b30b3c52c4ee5801e026a771c21105893b8604e8edd16dd3b7e04e8b651dbb3b74539808512f93b76041808713653b6e74d8d149db304e409d803301353b5e1de8c089dab0f746044ed3877a0f72768c3bd17851bae1cd86eb07213b3e0ff8bce9d9b021425981309d97070411482c49d9312fc17686209d8f164c27d4ec58bae13ea761c5890b3d3b0614889d09d7f12c40984ebd8b12167275dc5910acd3ae604281309d6f1a9417b45858cba161275ac0e1096204ba748c589039d3a3e14782f89d17074c33c869a84970d4c1254e79895639e272cc0211d2138ee1ac8e8e9bbf128471d4cd385ce3962374c4b11d1517fe00d8cd28bfb17f437445a78bfa169a2adc5ff0ab50da601a83689b8b006c6e24d758052377a6aac35f1ae9190e1898d54804f009c3214eaf84623aba208c51908211c0601e87009d67) (q (ReplayFast.packedGroup 6 0x2143d843d99976184c5e740af9d2602bc70f83dd07b23ee405a8bc4815f387c2758e9307b2138c7db80559c3e0f740ae83130026002418b8055015e1f0c68484bb087210ec2ee81009d2713ac2718bfd1d2615345ff8c090bce1834603405587ba01541ec4fa9812234223fec88d194e3a323cccfb30ffa035c3cc4fa78eda34643ad4f9381c21da25bac08516e93ae61ad8b509a171bc42614c2f8d861bda422c0c70192274241cc34f090a154a40ec6c70985200e68582f481d303a47e047f38ca63e623f2c2e105891f0e232844f0f011d562dd8cb882f30a9c0a68c2e82bb057440e862503b218243e1875482bb057427884eb09c613d416382c902f23e9a3e1c4f109c601dc03a858682bb3ae40ae807709e2138c03a87b78b0e1e1e312860882bb20740ae87f31976031c3c384bb108a3c0c7d4415d9d7213c427584e309ea05740bcc0750fa1057640e828705f21a6c75c84f109c6069465d815d0c1201dc2c3415d894e086427181a502ba329440e84eb001212fc30984bb0c1e20e43db88451f560b4c09781310a361f94068807f10061c546b887c31f2605e460a4eb99f4e3ae47de8f7d10393ae63aa869b194a3ae47de881c9d7332ec25384bf0f6e3ae441c4f9389c613ac3e1854f1f253f1e31283069f8b189468f45858966049c1f2858511193f0e25d84429f8313ac27a85df01d70bb40754fbf86aa2c8228dc20704ea174428d4fbd8eaa3eee31281d89f7313ac2718fb786260c447db4ed985da3b627dbc54f072d0986106829705b609821d8c09907613ed63138e569f5b12ec21d4d2b85ba34aa2a9c5531f6e0d5c7da83111f5a2faa7dbcfb506260c445f24fb58aa60d441ae83131f5a2fd22a9c31317e60d3c27584e30aa60c44605835317d13ece06a80db0f613ec625d849e96bb12b416b8b5c97bf2f7c18e4faf85d204ea7d6c34f09d6138c2a64f3386c23cca7d5cca51a263ea625f87b69d270c441898e929f4f1d5411587f29d270e4427584e30a9d20f6227883c84a312dc65d424d84a209325c1c4dd1d2510de01784368d67007c3594417882e2e0c20d8bf8882f106420b8b8a9af7152c2a489ec9a4f070c3814937816a017a27fc4ff06c235ea496cd27125a09ec49b4a7b94f62a8c13a8a828a0b141469a46ab8d5635ea6e5c3611b953e962188de4973f2c440c58185173d071616982c7040e0bc40e2869a84b30b0c12c4fa385a612b46874f4581163d127d0c0851a313e7e06a8d1504e63d2a77bccb11ded361e0168d869f3b198410f4b5b96b6326c1ac8c8a9d43005c7504f9b837236ea69ac52d1a69055e00d81569f3311942654f9581aa0b5c5a640e385d212fc684813901c63bca7c8c59d0e1e1bda7c7c2f51eff342c26545678af2159a7b8cf011bf13d662bf8f538b82182a7a1c2c71eb53c763128d169e1b12a422784c69677022c59d4ebb806a33da212c4b10849092e011824a9c77005c71d413385ae04ca18fc1a11d7505260a4831e83530b2c0d44e31859638c21a5c431069531065a2817d1881223616988ac90bb223442e4c2b81063c321a5c03b06952d765ae84c8877f0efc6154c49831605f462449f1894612844f84f1989963c0668582f89ddf002c03e484f88c211944274ee1962a2f1c0c28bb09dbb0d846414da1894612845654a698946128453448bd8946128445e4c87968a06046204ad78a1a144411d493d990e24f42288ad6990f1164223893e8d331a643514c4b889e115c4da4c459cfe182a621cf430de106be25681af025922364468e19112530e636783f8986f0b6452e4c2d990e32641ad8b56985714541994b3188ca2cc2614c03100b52d76329812e969b12b40d7812e96730b4c7804b31889e115c4aa4b2d841a3682594c8ed04f623ba0c1cb3103062cb40bf818b1651060e598818d03062ca2596cb2d030a30a2598cb31167205ec0c38b28967331140be8b4c966330dc616818116612cbe5ae8b2f02fe062c59c4b2f965e06146154b5d98722d740be8c4a967f119423088f096672cfc61f8c43031a2cca59fcedd1692060c59f4edd830a060462a4ebf889e115c56b4e2f994a3c72703c17b174137d666b8d7a9a8f042c5ab48b988ae118445c4d2d88ca115c4704d19895a0b4c61ac4c90ca604c2231c46508c52f6674d81309747118422b8ac488c7115c49e436788ca17e2023c463008e0d9a210c4a90841071616c8127038904ce25880e10265274627a84e30b8d07e617081f88cfb2e8c6f38bd8817b02f409e45b38c0e38bc3044271829a30d2127cd110c0d090e22980d71e9622b20e2cca50d121a4409581c504850766115825d03b20bac77041d983b216cc12782711f1d093e33e824f00f63dfa127c1d90b6619f44e881d9014608040cd82c504ba2f8c1278d4700f633ec1ee858916fa3afc2a58e0705f127461458291151916ce0ec825d13d225a44e882c705a616cc4ee826f1eb20bc22d9cd170b65319e076816d04cd19f60ec8f908b6727a44b48a0113a23bbc1638f1883b308ac17083050cfa0b8412e80a303b216cc0f9807b1dba3dc22d9c25d02b6319c68c8eef0b66152c0a686051751319e051825d05c219f45b781d9813a3a8c0ec8d2d18ce186a33ec2e1060a09746fa8f9905c2028c0f98d470c123d4c33e8b6f1a3216cc777814d1f29351e75181d91a8e) (ReplayFast.packedGroup 6 0x1b5426585e719421e9a3a0c7470e811f6e256874718421f6c62287d28e8f1cf43a38c4584f630ce7808e4498432ed40418de096f3022c5bc4765852609ec3b24c0d8b1e19fa5fbc4ad1c81205e070881697bb11643ad4bdb8bee384417c4bd185da33225dac4ad18552ea61708cc8973f13b42728147028a153c6914b8989e613b430e8b890c312c465cf8b11176a05f45d44bcb863232125d8c08501492e2617585948e7707fc0a38bcb0e752dae1738cc893a327445de4b3996720be2087c10f163d27460a381451c0e2ec2123c207048d24f63598cfa908b17643c64839845622ea411c0e104ea174416b8cae902f112c61948139d3604ba2b3c3ab092a0fea0d0c1a10acd203e2518fa2900f035c2288b4c8fd312fc76c47c7994e344a3e1c451098d02363b4861c801302340044033827600cc35347bf89521d6a3d5c5bb07f91e862ec85d509e11e6622383e5098a365c1fe4627896e189c170861c8f1b12ec30c478185a61dee7a5812e8eeb32946894771896e18743b4861e8e23014c00a44b989721c4409c876d80c600223b4c5370c12157427a4347806e0d1a3b1c55d0a7213c23adc4a1098d1d3e1f284a90845146625a8d9e87ab0f5426b40ab815634fa199c3bf0666146430547458abe019c1d34009801232aa071c00901c51ce60048c44849f002412740f3801203ca39ac0091d8d1cbe0048ef28e27002477646b380123b12353c0091d61052600481488c5f002470e460f80123aca07dc00901f517a60048e7e8b5f002466e406d801201b22a9c0091c2913ee0048d1089f3002435344f5801218ba278c00909f5005600480148093007c085804889d72fd45fb85ef17a5138e35284d984de3ad2226c02f1b210f4e0108ea0802f05fc01080170e063a8428081c3014633ba1a5c54106950c5e14287fc862b05340d5430780121c4a12dc25111de0a1c4754251851a0a4c4e5415d877e3dec30540e981d205744ff845113f9057622c844d140103a647b88fb088e23e2013c93d15b22b6c226894080270a0c17c400980261bf435280088027004c12884cb02b9002679b802700120be4148878c804f004c128815d0012009c26586fd0d4a03a4787873881d30024169825102ba004c26586fd0d4a39e417c82910f7d02c613d8f18802709440ae80131f6e03241834099858e38a2004c009004f004c27884e300ee032403a80c70b0e322a007c6d10d81002612d8745002600240078027102603a43d080c7101e02643f489d1010a16ec5b540278192004e01380131f6e1f0a009c25b0162004c3a2876d09961bc46528f370f4232ec25d880f1ed6205a189c2931e3102c605884cb0dfa1a9479b8d030ef61d6c1698e788163004c3978f3719761cd425d84cb01621d3a188c29302073c047cc40b18ca62232057c2c7050a0bd2048c4bd0121015625b86188027004c013c25102b9004e00984c1004e154c41c84830aa612ec411402784b6004c403877108ca0a4c27884e309ea01d403b87c70b0e2f6c6068d810c15004e009802707a602d41c580551789009e27584e30a9e02bc1898c0317e22ffc5e180ad16ce0f142a587be802713e4009831517c602c427584e30012153c7958db71aa1004e29384f9069e0c5c11e815d015e0c4c009800906223b24173862109761f0c0818dc30bd216bc5e88bd3162e2e045eb80270df211fc35a84d907ea37d22d7c5af04b60a4c14687e88b5f096c2d745e980260024081825b164a2f845c5810b0b5f1db41438762862f13e40578013001216bc5928be11d9204045c5831702161e047c9875a8b5f02bc00980090b5e3b2408045af8a4e057427c85af07a602bc764860f062e1f0c3cc8b8717020e242f48b88862f0c4c18b8fc28c1f096c05783130eda1dd43bd8769094609ec7d38bd3078a2f722d7c4f9069e028c189831117e22f9c58e8b8517aa006408586b28a4f0f5c73444f986260c4427584e30a9e0e541cb83d307ae13e400480b1164e30640c58185175e2f3c0b98bba89f3096c15282e7015e0c5431084bb10890c5627c84f109d6138c18a860f0b5d02c61a780a3015e0c4c1888c2117de2fec5938527003234c460483c516de02c45e747098976381212dc6250e1207e412d4749883e2f021d8c4bf0f6d096e1d88d09015e0ec4764825b00123b9212dc709015e13ac004819b0f56096c6b643b18e1202bc004800f07621d22607c5c90c4a31523d5c2dd03e6303a3a4c7090f5618947c883dd0e9134165dc8c1f03962db264ec0d516b930fe14b8e54907b1b547cc47b78c4a3412384c4f109c61edc0c4c787077a207a0bdc709187e05ec0c4430788ae20f2181c303060d03a60578ec9097e03a2645c9d10c153156170861a903f189460447df88ca131a3e3c7c70aea207a3a4c00f0012026c0578313191632743a48b7c8f5702bc6834749878a1eac3ef80830e9131066208ba4987f30fc0bf8c54812302447d7483385a63d32057c0af04a232ec25d86131066181a7dbc4bb19753ece20786069f5716246954f918c4a0ac2749c6250c3934ae7c884ca908b13c427180750b0e182c419c84519f1208e18a84068f63115c26543d983e634aa057c0af1976387c0ae85530976184c411844f182502be0578e9307a613c4275859507b207946848e1f02ba32ec25d861318262dbc227874f1066)))) (q (q (ReplayFast.packedGroup 6 0x12e74b8c06805f301c017853506fe2fb40258b25026a0e241b98c1117f2105c0118cfd02ee2f840b0887519ea308a09ac72100962c9401784150e0214d40a3841719fa05dc09a89c0809700bc20a838f071a0dec6088d87082d00be0178dc7175a301c0258b25071a10da025c37f17da006c67e8b8b003e05d435686b10dc219146ac8d731822308c1af810d07ee012c23480a309822f346128d53198a0f720bac37f17da35646b98c111aaa308a017c02f0aa904d65f0816111d614d41bf8bed00320d545e681e119fe307c2a88bad004a143435a8f9d184500be0178bf906e6301a017c02f164a2f8429a8335030e3aec67b817702ea2db45c581350216301c1c48125087e2464471808b12a1061e2928b6d03d6301a0b0c187175a2f346dd816103ba08b465841eb805e2c94011834f17c20dfc5f68389182207ac19c86b50d72335c3228d551c76308c11c8bac83d70f1460f81e1179900be01789cd1b0d00be0178cf70a6a3c9c1718dbd04ca07ac4e6c38d180d07ae0a3802f0a6a3c9c6dc8bad071e30441bf8bed199a07ac475833506a210fc4f58a8f029a28c24e0c76d16d91ade5d68f9b1799149635b8bcc86ff14941bf8c168a4b14944e083bb180d27062088c230bda301c1be8c108e0b1c145e645258e36308c29285ed18211496603840d07760cb228fc5250a3e2ee460f803d0e09077e0ef8c2491d733945fc437f86fe301a390cd591821150e60388eb183d077e3008c2282af150c17f81df16da1c8460f8bed069e2fe41c88025016a1ad46a98661034a055c10c8d3683bf02b40ef82008cbf17fc0a98bb90896197c6928d34937f019c1da8c6a91f338842078e1e91e70fac24f85af0e8a182c20784fb068610e2202c3b308091aae00c86aa91db10341df444180320d7c220487586be375a0f5c21300d90756171819b03d605b40ea806c8a330a1c39643cd89761462074c3cd094603a443a88ed00ea26fa398c731015d23b61e684a313e2032447982d310ef1cc47a643cd81d212841e6807710ed0f3603d82ef079a1714064825b054e01dc1778f568d1b0b1c34641cd85aa07323a7c4470e9d205e16b8816862f0b1c18b4259857e096228cc0f11ac112e62358518889b332425c438f871e11320abc50902ad1d161db874491d70dd46ce483d857e3ba2346c26f0d1919d6168867490330b1c7434803850237ba3e4c2811df51cee16b8f24879b03a41e6883300ee21b21e6c6a30daa1cc406483cd1bf223e2398c83d0d450f367a78b3f09950c8625d8d0103421e82128c4bb0f421872074c73b079a028c25184a101d2042403d820317863b445e483bb0c162efc11c85031742006c19086b10c6a055410c82a704a22ef2074c1c50f6e03a2046c2e1011903a62508731079a042426089fd01d2132c3788ca50f921ba2398c73b1eb20f340e287310f6f0b8425d808c8e6311940e286250c12347c2b485790e6227e473c8d2b05ae162449e89da8e63119439889cf0a36275c695858912791cee4f884a3079a27bc3db89e105a6033476689cd194a1cea3dbc3cd09461cc423289f31cf20b5c78e89d4879b128c40183cd019223ca1e6c803079a1edc06488f88f6f01ec40c408d8c4a02343db48199006206406488e69033200c24388191842032447448199eb20fac0e280c9019a23ac47a82cb09760bac042849f19520e8447787a11d25200e1e684a113fa200c4f289f701f23c744ec48038942121c4f8807b13820b2465487c9810a27da1e6c4a3079a23cc06489f0879b0f3425087970c4a27946fc86fd0d4a01ec41989c08f2f3b5c30443cd838a121c24580c9089e3d646fc86f1194a33645da8e1911d223b447a80851cf20f34169858911de0684312893c8eeb0a1c7b847718d461b546fc473d9066239a39dc69b015d1cc60428c431bf100266b380091a1119fe168848709160f3433f86cb05563ada396c803098d187e3ba86f08c2b188c3b842fd964605f43de409799920b840e282fd17a233241758f750f92185404b873a85fb07145e887311992001c00886231c420bac173860905fa3e1439e810117261cb20e2c1c51752332430f881905da0bac3cb482d84de081c7c441c599920b3430f81c517a21ecc71c8834838b332441682c917a207123e4cf83179d071666482cd0c3e028c3e48e390fde07143c747c99992187c05187c91e82071603d81c51e7920b616682f70d361a843518ca50c8e1b5417689d10f4e3e8c65180a709961284086882d01921dda4e8c2cd1c263b3417587908c7b12b431e8bb48fdf13cc27286091e823b5c2c347db84da0be23cbc7d718421e723a3c2c91e2d187e66482eb17a21d1c30f82ef01463dd431186090f2e1d7c3ab80831f0a2dc23cbc6230c3e1d1c66482e71c4213cc27685950022001c080876501463dd417787410ea3051c6238c7b16e62e5c0e5879101aa1f4a3a3c2fd1c41187e3118cc905d6187c5d48f868e8308dc150461f99920b84303801105fa187c0678f0b13a21ef230fcfb31c3d0bf627284f7018e3e5a120c4b70c3d071603a861505fa025e0a38007001a0bac30882e7012e1d1c03d874110321f8c3ff87511a0a020c13d822b15f22d8c3f7824103891d0625687410f2e30843eb479780f61f6a3a3c007001a025c0a387910f3a1ecc3cb8d0504f60be435086a30e1e) (ReplayFast.packedGroup 6 0x8600384f4803f001c2784015800e0052008c25f0c0d00360a681a8800f00340038b9e801b2f440068ba90f7900363c481c50e6e00343f786230f8203a47d1400d859201d43dc400797520044405809709e613b40a38145000e1e746848fa9015a16543eb858f17560bf45db4007804a04a4008880b09e613b4003800d0b2a1f5c05086fe8023008c5e88011003e009401087770ebe1d5c017c58f011619fc68c402585d63322010c02317a2004400f8097004200943d384ab10ee1e3c03c87890f460a3c619402580462f44008801f095a00945b5802f009334546538c9e805f1f143fb8f450fa5009603a8096803f025c3c188350f66007c3f18f4500ea1f3200fc83509660b4c04b84f309da13940a384f7029607d417587c10fa20a3c16487fd1026210406880d51d4e1ffa008c4b70c462e2400886171991004625b86231712172400f802116d61d9417c869b194a1a2401280110ebe344c3ab401196d61d94311800700220404006801f01420a943a84025800e004408087770f4e1f743fb80d5049204ac0e58b9c8047032404b807509e6139427b80c700ee171c2c3860a80430b441698790803f0bac120401b807a099a00bc017069e0dfc5f6802f182e301c1a98bf906c22c94018835d18222f3405a8058802f301c5e6837f17da009459280190042005c5fc8023003e013c02681090146309400d80a917c1006e0128b25002e2fe4011802106fe2fb400c801f009e04240178c170a46012c3548d25067a105400d839700920f4423f85ef081e308a054c2ff1aa60a9c6b28200809700bc60b8025164a0dfc5f68019063a0ea4024c025164a005c5fc802300420dfc5f68019003e0134051802f00360e5c02483dc803f00bc60b801706fe009400d8397179a2fb459280190c82335c18e83a9184a134405983dc802f006c1b88c1106fe2fb40128b25003200840178c17002e19a43358cd704d213fc2f9845f17c2007c0274017802e2db401b8bcd004a2c940178c1706d202a46938bb8802f006c1b88c11005e305c010837f17da009459280190bda308c00b84ff063a0fd402586410cc217cc6128be10c02306c2ba8501046a2eb2025c025164a00840178c1706fe2fb400e8dcb021204440868be11ac62e2a00bc025164a00840178c1706fe2fb400e85ed18462f3435886450c6a372c088810d17c22e2c612823519aa0bfc5d68017177100965e68c070042006c0178c1706fe2fb41c580b506ea30445fc85f30bda2f846118c2505fe08d41018bad034a055c32f4021805e152c60b401b980e006c5928021005e305c1bf8bed0032335c18e83a9179a02cc1ed402180362c940178c170cd21ad45e68021031a06140c58be117722eb46728bf9004a307c38280ab0006385c0d8824c804b00945b6803502e500865e686690c82006c592837f17da00bc60b804b1822092c2f685f317f2308c5f08c250a3e0bfc00f8dcb021204345c5823719aa0a845dc823d02d5007e010801f177233545c5404b8c820dfc5f6801b164a0064612804b0212013c010801f00462ee45c5834b17f102ae0178c17038607843818bb8809719041bf8bed00362c9400c802f182e15140258bf9180e134424184311716007c09a804c80971ad400d8b25067a105424184d1180d01262688c248037006c5dc8bcd199a02d4603401b80362eb45e68c07126e06e4063815a803700bc60b801b17f2012460d85970a85012600d8bf90062077c0178c170bda3644608401b80522f341bf8bed003600bc60b817f00822c0c5828c07016a21cc024833b1a6a012c3348d75038607f40b08ea8809712bc00d8cd7063a3ab41ce84a507ca192c24b4049803605fc35a86b90cc219b42808da31ae900be017804b164900be1bf8bed005e0d7c0a9402f8156054c0248be1005e2ee46e38bad1b0a2f340be837f17da142422280210032308c1fb8d55088217fc35486b1021204340d286670c8a18d45c583d302aa02dc0518219019e07f40e181e303b6104c0b382c507da08f46ee40ab82a601245f0802f177200841bf8bed179a02ac6e384e50a1a2eb4611817d1aaa1104354810d0cce2e2c3b681768157307c0558c1b0ab20dfc5f68503005e2ee4294815300922f84010801902820c245818b051b8e2eb40be817518460fdc6aa84410bfe1aa4358810d0cce18ac31a816902d616940aa81c9057a1a2c1234175805e2ee40248be11b8e2eb40be80ab18360dfc5f6850300423d5411b85c707ea1aac08482a705fe1822055c02f179a301c0de8dbf01660ef40fe80ab05ba3bac03e41539822356460340498d6e00bc5dc818100420dfc5f6801916062c14284804902ea190431f8cd70cc2199c6928dc51d5a054c0aa821f094a086c10e8c07030e075c5fc8d751ade34d469d8193047e0f94257839d0d29061e611850d034a0dfc5f68dc507523ab46928667005e2ee45e6850902820c245818b0516da05dc6bf8c1b034e15bc0598f5f0cca2fe42968d751a6a18ac0e383e50d2e169a0bbcbb9183e34146e04175805e2ee4010837f17da01240c080191cb2013460880a3180e0dfc5f68509071205840aa821f0432308c656840f1cf5058633186af1b5e3712024c02f177206041bf8bed00320d3c1aa835f17f2304460385331ab62e2c6568c23043e198c1348c250092134409ac0a307bd)) (q (ReplayFast.packedGroup 6 0xc3c186803505be1d0c023876b01d61e7c09384ad1b560adc73c880c808f0b7c15d84bb008e12ac40640478fce1d0c184830b098e1bcc37b86cf0d760bf40238811100a0fac236849f049a03b440442df86120c3c186831d0f3e049c2568dab098e1bc466c82df06721daa16fc0c900ee0b7a19cc4ad09763e543fa8f1f0b120cec40642bb89760c74063879f0ed612b41a58f95098e0aec15b87f50de22d342ee82e7165a083478f867901a209ac2c4816303ce073c3ec4035867200d41488293018e1d7219cc339006b00d425584ad063a1ea219cc291050e1eea046c033011a205478c82870fda0a4c063877e846b0b1c7bf8f5a811b00cc184830f061a189404686090c0e097425385690f5e20c409383390e9a01dc11a841109462c1c6e44339810a0ce431c86f709950cf619e869286970c3c1868127095a36aa19ec4b3106d0cee185830d078d0ce6185830d04d312ac1e4422d82d20c2418780c901f70fec41f40ed86120c3407d40338066032411640e581ca03b4080422d845a09a415a832106720c2418783fb0da61b0c18e87a51a361ea215ac169060e20fc252882a84d308b413482b5060f12842518826856b08b413484b11a1612c4093830f061a0ad434942df86662bf215ac30906162bf457f8b0106d60cb2134c4b1024e05a4184830f061a20fc4158333094a0fec3668afd0d2508b603b81890459098614d8e54845b00cc0b4822d103605a43a982610f6a01c407187e884c305a4258822b0fe20a1c1b48b38845b00cc0848261045a12842548309061e0c2c26186f10de61bdc36486cf0e1e10841fc85b50c1615a42f085a084c300cc06482611e320a1c06387ea84c312a4184830f094239041a580350de6179461c4033806605a43c2826109421df4066876104d20ad4312876a856b05a43c282ad850e3c62134c1690f0a0984250877d09461dcc7ac8309061618243038d1f0af216f43b0801f04ba1d6413485d10ece052c29c8c9508163202134c1690f0a0c3c18584210dbe1a3c41187670bb6052c29c8c9684c305a43c2830b061e09842e484210dba1bd425484c284c305a43c284a904c218943b581690f0a00d419d82870efa03343b0426182d21e14254830f061609743ac826105ce09a43b3426182d21e1430d85890ef20c2c186881d078d00d6187830d098e098437882af055a1a4a019c37301ae00cc1838035062603446b4879e84c30c3c186872d056a0adc6d5403581ae12a4184830d006a01dc19e87a501f7128c07d403581a2035c06d84a9006a0b7c3d68733019a1e5426586f50c9e07743c540fb898e30bc1d5403586160c3403f803501f620bc1b284ca806b03440028037006a0dec06782610ff10dee184830b17ca10345f9437380660c2c18784a908461b7437a84ca86730c743d6425f897e02320f1c26d1ca900ce1838169107e00cc3da825f0962035c0f1881b0db61b7c32e83390ea604b41b4c085106d0ce60b480cd0fe201d43e786251caa181c304826d0b6a15a47184033897e0bb40194307860e0ce21b2c6c707910d2e187830b08421b643df433d81a235a219cc309061e0c8425484a106710cee2508309061e0ce63ad86f30d9e0fea190c1690f6a0c766b481531a110c1e0b4830f061a049c12f84b101ae078c36f86dd0cba04bc15b86e50942129440d882b0c4a01dc0ec8752801f0eac00783fa83af1a640eb42fd8b76075a166c5690c110afe73486231ccd0946184830b04a10af62e28cc4851f12c4134c0e11c3231bc211424185a6021412041eb9b9a101a0b4c1eb06120c2c71086230436093c38d860919023a6402a853d0b52177c0b4843284bf12c40f18c6f111909462a48364849f0bac09541eb8a4e092c0f587330f5207ac185830d0c461824095856905d61e4c043858f07963364385859c849b0c2418583231e9e0e8463f833f0049092e176844c849311dc26a424186160c342598ce9026108fe2b4860a82cf07d40b341eb83d6387a11cc6a5106508d603b8828845b1dac0648810843b177421f41eb88e211dc23d81eb0efe1df440b821b0ecd07ae23b8471088a087436781eb0962078c36f865d02560b34456421f856e22b20f5c83b03d6121c2528829043e205403b874d0c4604ac15882eb0f961d1c3f0421f861218a472588ed17dd0876238821d096612c4418421d8db6195422281e31a2a1fec10dc2e7025507ae2228309061e0fea0f1c30f0616035c21141df897a38120eec045051204520ebc3ff0912100a0eac08705a212ac33f8d0f05f60aac72186f0839702b409e41c9899639cc73e418198f22d840c08c4e838f1bbc12d41c5810a04b40e1c6531bf106c613d828104ea247a0c5c0bf0201061e3238e7c82ef20e45484175857e332a0b9c07500ee2e0c30441698a26157c00f4007800e23ca0b3c00703a90236003808c82c3001c3db4157800e09420aac00706410026003800882a7001c3b6414b800e24f20a3c0070e21051600387628283001c3d04135800e1da2095c0070c2900ce00380328203001c18340fb800e1a9a071c00701c503ce003873881d3001c12740b7800e03ca059c0070e6902b6003872e8157001c35940a9800e162a050c0070c1d025e00380fa80db001c2f44059800e16ba027c00700d9013600385528097001c3174025800e13ea011c00709f1) (q (ReplayFast.packedGroup 6 0x1fc0524209850a117c21b85bb1c060bf41048207044e17ec79185210e2e37121b4c187045a01141158a4715422b6c4ac828514ee2bd4043858f06d1129e22f87aa817b0bb425f8575086202942ce819100fe162405e4187830e08b418e831111c60b4c71c8950816f1cac03880b6892f0b242518575094e391424983af0d8a1a9433b8496894f0b2437986fd0ce21a9424bc43105663d320c3c22d127e3e6437b818713cd11062dd8dde886315d40d641dd8b1e3522022c22d03ba256456d822b15420a1417c86a10c8e029c0228a0083bb08b41b2807b07ba07742188441092e1bf43528f7c892f0c444a584a305f62542218c219196a10c20eec93f08ca3e6437a864f092e2a2c0ee89e6892f24fc65a8aab05020a9424b449d8b0215ec00f4497819a11fc639436584020d92234cb3108fe31b2218c431062224ca220c311124d10ee2e485e71d863b2221bc5bb1f1110ce2a385710b4110c6188827b124e03345988f18884312ac04384178b1e37f2208c6fd058e138a206c5750b39102e2ba8f12880f11ec67044039e1e259a200c27b0e3d0f2e23d83da800300041e543ff85f6194c2b043fb813a0eac5b743f98a960a2c2fd43ab875625ec04389b087ef063459e43ed80be060a1dec6ed07790ce61698338800f001c31643d3800e18ca1e5c00709b50ef600386e68003001c00043bb9a262b4a1d5c083010a29c21d2c5b51c9d0e3e1c8853d0dd50dfe2688be886f715a475e40bd817a3b221b9c07b14d62ba40eac58f03a90da616881931d160bca1b2c07b1e790d2e34d8ca5067b3b3457a433b84f23b6a19cc2cf13290c9e598847f17890c863f98bb48617152c727828b1c55092e259858f0116344c6738dfc845b08b443482ed089a092a15dc47f1825092e12588cd09562312125c22d10d20aec12588cc86131bf43528d0285770aec45a830906150c4e1538266861f0a4c396430d85a2343a185c2f9052221e2120c5371d4a3bdc10684ee845b08b446684ad061608b4466830d0c4a0c3c449807b117e391437e86a5094622d41698d0f05f20b1c13d8241113d0c3e11688cd061a189445a802f118908b6116830a861b0c2c3048569056222fc72286f30d7e3a04462423b82b208ea185c887057622d418584ad06190c2e15d88b5110e0c2c186c8cd0c46093c30488930ad219d2185c2bb116a0b4c4438f4d06131a8c36a8e411192132c06488568577008c0c4c62503123b5215ac09d16dd090665a88a8845b188c7a040ed87420e8c0a080ec842b04d40a28438842300943014169842a02ca0aec2e70bae188207dc3ef04210236054849f0abe1822023cec907d612fc3958047087900d62c782d91cb5001e0b48035000e03ec41f844b1086058440d845f0f0a031c3f882c70b7603ac3da82d3011a1114184830f017e057417a869d0d021b3c4168f890802200410282b505ce03c41358251007a10fa0aec169006a001c07d883f08be1e1405f844b1086031c22d882506120c2c2ea815d17ca0d042198067002903ee0b48035000e03ec4218453045903ee064803502d212ec1f5849f000e111407d87b50482177424d883701a212cc0b0881b05a6023440982c7019a1fc2120c16102d200d43c280fb0f6a200414080d5000e119c41284bb07d6127c222830906160334150824100b20d045e942418976000c1d28ce31abe2e54193814081f712ec1f5849f0482025c03480fa848312ec68e422d81921e120ebccbd105904de09e854e818b0eec1994035800e031415d8137006a03ac11681d708ae20ba0ebc161000e031401a81d7017e115c230882104820d04080874a85bf05040ab878d05d6369215dc13702d20c2418582bb05be00cc03b83df18f90b7e184830b06190aee185830905be0aec186c33317c90b7e25d844507e210ec0738034857712ec222803505be0c1c21d843f093a0aea183c0ef04a10aee25d83090616176405082bb07762f9216fc05304a10aee6c1839884a301c400a424d8c1a04d209ec50d0a16182a062c0070192119406684450ec21184227876f0efe0fac25d8161018a127c3b5875900ce04f416384ad05a60164409834101a2381201ac465006900261768008845b115c3d641d788ae204209bc44f08ae20ea062c4bd07d6031407d8e83012e00541a081de81f712f41f581371b2a025a01ac4570ef900ce38d8e250c15001e0198169000e210c190816902c2206c169808d061200d424380fb107e0ad40eb87f1018e1e143c080d501a2068c40041d7858e16ec0eb82f481f70b4c04684bb02d2033406487f10f0a02bc7cf87810d42200406886bb049900d60b4816110360b4c046803501f61fc416382f50d421a7c35d864f097605a4184830f045a0fec3c2883f0226034406a8801049b17746af846d04a2209207dc16906120c3c06680fa811b05a4136827b050e0a4c40087f1166a1e1201ac12702d20c3c18686cd0dae1a9474682af0679001e0468035094205840038811060e0934189877c834712ec78f82e70bba2cb41068dc304d608dc29d81e7198a068c050424d81d61eb412680770e9509361698e79105d001e0468035094605840038809062203243b94007811a0fac7ac84bb093e0e8c1d08141000d04f614382930ec103b625d83eb05da025c764813d1cc2011e221846d1bb100d60468161011a) (ReplayFast.packedGroup 6 0xef41888505077a073c16984ad094613243788ca5025e034425184c90dfa1a947a1890d0946132437e86a50ad6177417387db1b8515ae26486fd0d4a180c4874505877a073c2518d19011612b426486fd0d4a3c3c47a41cf877a0c740e7831111b9073e1de831d039e0c44469430d8956237a155c2c90619073e1de84bb063a10542b58f1f0ae2162411e83110946132437e86a50dee1c3c3788cd90cf20b4446f839d19420f1c1868f0f0a920aac28281ce8ad715ac2b8c4ab0622237a2b5c4a30622132437e86a50c06235a295c9391a2a2a921dec31d0bfe297452f8977095a128c26486f119b212ec4888ca51a2a295478f8589073a0f1c23285dd0dea18dc37b870f082a162448887d5002e14ac4e382950a9617ec2cc85a30ae215ac1de85d28bff0c7430885ff1592266c3f98d128bff12ec18e86171e3e128c30a84c90dee1c3c3788ca50b12186c68985ff0b3d185e18e86150c22185c564899b154a0354689808b0b1e2d7432c848b1c4d185e18e8615094613243788ca50c22185c30a84a309921bc46528d15133a163c37b870f0c37167c2a5895e8c2f26346898aa68c2b12ac256899c8c2324e449d88d90afb128c2be460f88ca0a4c7c7460384f60be22ffc54b13c517a6164871e8ac70c444a3454d827a153221ec14108790046008860887ef0fdc15885628bcf16bc2a74011802212722b1c3f70ac517962bd8dea8bbf0a8c62b421d81e208722d8ce7b0a9d16be19f8531087d16a625d8f1e8b4f0e641c9850f1a5106360c68b4487ef1894010402d805a00c4702434999ca0d241334185990e31420c0c18107ee2d3c0c28c468b4b020c04388de8b430d8c1ae8b508a6f14dc60c458b8b2e2ffa2c1c08b116115f630f82fa8ae702742968b66803300645ef452d8ae614b44ce4573810a021c4bb456f897615ec2c08713028234022b2c4c11edd158e2608ed48ab305043c6403b87d610e401d8d5e8aa71ec44d443c98a6610fa134c4ab073a0f220efc07f04d2077a29dc4750a7515462de8547816605522a1c4570e5914ee2ee8f1f0a7610fa134c33504d114f614384571e3114ee2c48335079d14e618888d48a6f0d4c5fd452d8106297a077c43d087203bc6754529854206c45f145278a4e14a41a98fbe8a532fd41b08b1a8a4f2f945f5835b163114964478d131161147e0cd8d7c8a130b4c7a14427895637f21b2ce7b0b2906ce2568c3480430d94064851f0a060d9429080eb0976109c222807b001604e4010843f1e220cd40188ba3024a12ec136829f1e3e162417c869b0d46336436a85090916121c25084a3078e2b9a010c4bb0a0601bc03d83a7093e0fbc00584c107ba17742ec824d028216c424e8021027a18440d98c648a4303bc0738138884f0d9428f850300f60ccc26083dd0976002c09c806f074e127c25d8bfd17ce11d40908429084e047c5ea8bf1163a0d5453d8f1f18ce34e4133451f818e0d9625d836507d6033424f807b097613041ee8dcd1e3e06c41508bd486cb12ec1b2850300f6002c06745038af6137c305436586ca1406061819b05d632c4118860b1e7e16040a4c71302910d96260836480d3158c03483a68363140c0d885008a130bec26484ad08ae26ba281c1b10a0503de07f80f70029140e1498287123907a60f484f68a0324ac1468a7889ff0a044e944fb88ae229a27cc45708ca215227bc20d04d513d62c1857d003d0fde1fb818085d339c47998eb918f9025e037809683970ba40e54413899639cc05343298652104a005c00b07e237aa279c6fd0d4a3d0a1d5c0ef075504e6037801481eb119422b894e815b12f4174813b027203d405644f188ae267a272c4a1094626a2210c4751e210eae0738014828f11d400a81471cd50c16210899c860713b40228df10606130427682b107ba0eaa181c4ed1e7507f6276804503fa181c30485130192031c2e385a91bc63abc18182dd060a00440ed8c54860736a43f241fd89ca13b402283031e160a8c16d830503fa182430385130f2e34fc03e8d7f00ca2122276c625008913967058044875708b41d5809d16f9138e00580b90ac9136e31182b0844f12cc113432387a20c8c23b8392889b116c2dd85fa8807021459c4045808a0da6311824f04ba0da21fdc2e908990dce61783ac86d30fec11642bb96620aea1a5c45714850cf617c82931211082625084a315d9061e10981b2808b0114116822b15422b6c18e89b9050e0b4c1a582f882a315cc0a881aa8003053c0a88000816f15d41d74045816e01141168209030e12b419e82c91f4632a4250808501922bc219ec2d31c7228fa113c2c91965061e18e81871e3203246254209844e01ec05b822d063a0824169833d1c722ba219ec4ad0946203c7228fa1058e1bf454d86a5196a0be413d8aba841326c44d584ab0411089e05b822d063a0cf41138372867b25ec0ea89b0844f12b42518e451a321bf404186a505f20a444e442099c8a1bf43528402830f0a444b340bd9e8a2b4a05bc045063a26841168ad30192021475f8e74808b061c1168adb12b208ac550828505f21a6c652804513720b4c19e4045830e08b456d804512b208ac550828505f21a7c31b864f0d421c3c323869d0d9e1a043388a47059602f4577836904122bdc113872b016e034456088190b923b242c485930b221674012823e844f))))) (q (q (q (ReplayFast.packedGroup 6 0x5cc6bc8da918aa0b141298e488023004404881e30042119405884bf05da07d425184a9098e1bd432787c90396274a0fac4bf05da0a247cc40b18946008408280b108a20a940fa898d13a6035c14a8b8083eb3e5406d895f04fa0a945c041e385c200840fc81e303ea066c0f98c570a7e3b2c771849c83eb00840fc81e305c218941d882411ad5078e116810503ea035c0f141f590c2036c0f1c6251719024600884a30042024422084a908a2131c37a864f00ea228c44b80db03e902c625180b081233ce400884a3004213040f184a908a2131c3788ca500ea097c312810510ba0f74048837b1731078e0fc822c8023004465a82e7094600840f18441095211442638075111e024443184bf039621c21b3ce0d12bd0a260e589e683c730fc00841cb852a0d9a008c4a303c6147c1098011077612a422884c70dea193c03a8897051212fc146848503950a26431887105120bf21ddc02108810046173807504be07cc0cd86250022164c0f641e38776078c31a43bb8946008470583bb0952114426386f10dea33643278075111e02444318451095222c42c78dfd00fe1cac242c0d102250eee53183bb063a26821ddc4ad0c3e1bc465283ba888301d4116443b8b7639ba1b3c6f50c6e1bdc387854b198633041b344278d12200a208c28d05f90dee06d886085fb11447b641df8c5e1bda058c9a1193a2aaa048c2d9100d0086058816105fa24e40108427091612844a480cd12420a1c78c82f9088a1a6c3508cd90d121c3c1bd892f0122237421d89470c9203440ef40918162058417e89390122214421384a112920334490828705f21a6c652841086f716a41bd840c884f02c40b082fd127202441fb890305923e8c18e88dc8123008417584bb0162058417e89390122121c246848f0942252418e80cd11ba248416982c7050e3d0c1de869b0d46034465286890daa04c4265807f088a357c2e485dd049a24bc103883d1df1024617e80b102c224e4010809111ba12b416984c90dfa1a947a680751205104678a894683bf077c395430f85920b1c508430d859e0b4c4c842fd86220bf423284cb0dee191c18e8161016222bc4cd8bb115910bf6010809102c202c4187899b095a0bf41868f9885fb058405884ad08ca008411e8ac909961bc437986f70dea3364367870f0c9e18dc2d480ff0b122a141468411159611042dd82fd0226045424a83e70bf617dc1b086f9078d104620685691c1a2782187c41500ea0c0a186c6f10dfa3294352852b106625bc68a8a1e84633a2430441f584e6044a058c31d0161040678082fa816307d4058816111b204041fb849711a104060fa80b102c223642518021020223441648575061a132468786f7059e1c3c46b81498b3a16242d4410191b2052402788df11aa235c25584111c8902c60fa810107ee008417584ad0946132437986fd0d7e1a94187807d1dde067c03382c51f620fac067842b0462182c2b48e81016220cc49d40b1920223fc2d180b0861f17fc080c1f502c212b425184c90dee1bf438786a500ea109c1698f4d061d03fe17584bb0bba16a4596859103ce002c27b80ff0201109e48085751c1a23ba187cf0f11cd07d60fa830f02c20fdc2138575092e3e6437986bf0909109e188896c861f07d41fb84a3095a0c3c26486f1194a336468a8161084e128c25684c90dfa1a9437b870f0de61afc41985751d0216742c485a9154d109e21383111435109e2d48589084e0c445134427810a109a187c4ad094613243788ca51a2a1bf435286f70e1e07d41fb84c102c20c3c68b85dd0b52005c2c483dd0ade15d42cc8c010bc21804602456f91023a3c436430f895a228c169830e88570b8c699430f90fe0c3c45141f59f320c4437981f50c5610aa242ce81133910ae35f807512da18cc4ce440d8c1616f42e080b30b5107d625184ad0fbe0c440fa862b095a1bc46528d1500ea286c37b870f0aea38344e941f58c5200840fa86f1194a328c06882e3081a083416285dd0b52079c27b440d83ea12b416980750dfa1a9405784a3061e3c3c4dd41f58c5612b430f80210de21bdc38782e3095a128c03a81f5081a083439382c5033e0e9c25d85dd0b5216240f38571085613da206c6f30d9e1bdc38784c10de2083c03a81f5073a118c37a86370c9e336411e84ad094612ec2ee85a90b1215c41e38485069e10345148a0d051a16ec22081130bee0f9c37c420f87d616a46e68fb083eb289c2ba81c19c1a278a0accf0f12b50526175820f05d607d40cd856f038205640a4404f82ce023c28f8213009d18d612d82891a9918ce2ba8e808c5f1c3c706462d8aea383222cc4ad08b118ae71f80208c5312b430fc4a30fbd185e16a8e5c8c23064c16c839d0b1e3932307c0d505021dea151c2a31ca9180e2f1811288b311647cf45ff8982174e1ee881e8b47119422b89068ae333646528127073a0f1c19a8439087e0f8c0688693056e04ba2b5c46108ca236a2b1c3eb19d610e2282c46508c2244a22ec46508c2115c4a141f98c4a07e2010c1610041073e22e81ce886f0a4c21b444789521412183c4470f7d0bf622f82fc81cf039c18341c785de071a181c3f7060514162508798877b0b4c409430f8592119418741cf86320bf2010c5050ac624541de81cf05a6183c1648a0700ea00822b1c3bd039e141401785628a0b) (ReplayFast.packedGroup 6 0x2b3c05a823b135a01d451d82c91f5234247848a6d00fe2bac52c8ab70326163c0e9867b0d42100211dc075007e02d451d8acf10661a7435086810e1e27d47068569018e182c1d28a9681633d14575403f816a02c403a803e811f08342ed80ab00da08ea01fc2bb007e023c51640e59c1a27a2047caad0aea03240638ad9151a334c25285bb0596081c11286850d8638d456a403f945a15d456a8fa9134612cc1ce80c9018e03940c58ad9151a0144047816d007e129419a8e350d7a1b0466c86d1078e1d542c485a915b50aee5168a6503260ebc55682d506ce268c0758d0915b601fc15d8ad486cf28b41b38a64875f28b45328f0913460d9e1598ad4816301d40584145887e051430440b1816a02c41d842f39c1a25a2058c3c301620c7406380c912e6062c50c8a45094a12cc169839d05e60d9c340869d075d0bce047805101ca05b401f833505e60ebe04c89c285e71a6c34e8cd90d9e0f1c3aa85890b52291a058c3c305d63ea42ba80c70192062c1e98575073a0b4c0588cd307ae2a7c25282f31c6e0eba1ebc5750d062afc33989fe816312cc169808f00a215d41ce80e502da00fc19a83d7016238d42528f69153d02c635e86c519b219dc05843d78d361a7466c867101630f1c0588f6087870c741e189731416337c063808b1432105c16386cb0d4a0eea1e1c57507860acc06380c907a7262c34189b68787031c0648a530d0629d21d8c3b101690eee143871e8763031c0648a41153a2bcc1bdc5750d050d9e5228a210b7620b219dc0c701921824719860684630fac118432b9482092c50540e98c1215ec074430d9d1a0bd4168897c86133a5412d854e860b169448b808511a50c062578e6c857712bc1ce8c0c856712cc30841eb8c4a07aa13bc085127507360e6869b05a209dc1784289833e01f205ac289016a0acc7dd885885670a2412f80b511ca0a244a68953049638fc48d4289816a0a2442c822b1252250414382f90d36329418e88e51e2a254a144c31d016a0a2447242a981561882144c0b5129a25041698075121615d47a686a10e1e383447d40b5804602d413ec4b70436188c71086090a26161c2ae855f00aa127c27784291c3d08be117830084b71604286860a84a7321464c835f16b107e6153842b054906ee12d828b1a9902d6311804d03f214a4311824f1a3e080431186090376181c7348e1f065615ec289804d07ae02d46ac82a50902354416f852711e107e63118bce83970a4446740db9e1e23a2030c14f00c2004401081f908a2072c14080da83f32ad40228acd063a0b3c4d584ad06760b2403a8a38829f06bc0308011004213043128d1f04be07ac232847f020a07f40a78b9a83972a9414981f8835f00840e581fd08a2018400881af036207e406dc0db08a2132c7a486f483f33c6455241af83fa097c3128105035d072e18e80910022018401081b1039611440a781f914fa260c120c1f509123e520fcc1f9061a0c5c05789910d36081c21341f99336146c55241cb956a26ac54a8acd01aa12b416383bc835f2e340a7c0db01ae2642058c5891ea1018618e81f90396004401080cd00c226ac4cd84e50161018623284ad00c2053c65a81af0942368451b822185923c0a0d7c0d7095a049c2638807035e1bc415b82d30d922b2c1f2874f1b560f0c564414f84a6329434d86f1029e340c6d04061959a082403041f9987e072e0088021044209040e5898303f2266a12cc2e70c423a4413541cb80420044110824108a2072c2654253911a30dc45641cb8042004411082410de2329444681cb1509090656689ab152a0b4c39842218122078c228862509820f7464d8e510042130467c41f988a20a1478c41f585ae174452d41eb85c23d8c04841c181b6035c4c6414f89521f0a06cc2c91f4501862328060816312a422880618612131a008c311063a004405184a303c612a422884c50de61bd434086bf0d9e193c0e080b103d625b43cd807d00c201943e4898d05ce2cb41628981040a0a3421d82cb044208940898f23029e16d406c80d307a6182c35885691d5a0eb20f5c0b10022028c0e084a303c6114425484c50de619c43788ca5100e3dac15982a90862289a058c4c10022028c0f18451004207ac175819b01460f746048bfd08fe02c467c8f3f03d907ae00881c103d6128c05181e308a212a426286f119b20c144bb41eb8042128c00880a303c607042608451095213143788ca501ae1ba470c8f6b00fe07ac1ee8aa717fa2e1428f8cf91e7e09620f5c52d0dd1078e01081fc8383130405185d28163184c0f54011863a128c05881e303ea119425484c70dee1c3c3788011019a07e40e0857506cd070625184a9098e1bc406681f9024e201c15b8575094612a426386f70e1e07041ce8dab07ca38344f241f98952128c4b68127100e0adc51483e50d260e7451341f58042078c23280110946268451584ad098e15d437b870f1c1a279a0f1c0b10c4a347c010817389820aea058c31d002202c40b984a30952114426386f30ce2078c4b689810aea0c544af41e3894612a422884c70dee1c3c0f18a0d0aea38344e541e3894612a422884c703971bd4327841082e702c401089a1004200440588a2b0aea2a2c2568e450de619c418a89e6816300842608091045a11443128e5107ba33e464d409185c218943048df31caa)) (q (ReplayFast.packedGroup 6 0x20cc47f41e98032105426081e88033006414e8019047609063128d1f02e508fe2308a2e8477058400c421f80c2252a108c45708c22b72105c457110907d622b897083c7018447140bd8b6e0f9c2e5820b0bf9006606d8019063a02f20d7c061127d03d673b8d12817b01d40d780f5095a031c05e807700c2252c48484a30555068e250875b1a1a1bf416486a5067902f605e8a2a81eb031c0f18021019a0b64256802f01ea07d434d86a3194a1b54097875b01a2253c0d18dfb157107d67a682f9052624120f1c0cd08c6078c37884ca83c7008416c84ad194a344c097893b01a203540d18aa6835f06bc4d080c70622238a0d7c0c700ee008200cc31d01b6031c02283f703fe03340d781e309822f0c61084f900322f120d7c4c1008a0fdc0f180cd03fe34b45e280191785036e06d807503e9036e0d780db149607ac0fa40db835e280c164831d12ea0b4c06d81f5095a01dc0648a4f14d2115c3968291138907d60d7888b03ea280c1088e0b149508460d7888b03ea280c181844f063a25d4169821e83eb06bc0fa8a4b063a25d406d80c9149e084440b8261149108460d781f51496058452841f5863a06bc4ba88330d36329478a8a4c811f023c6e141cf81c207d20d7c0c701b7036c11d8a5101b6243418e8975039e292423281af0422189472886090ad2144c2bc8fab029508ee0b08210843f39e4526421181b624341888a4a81b70c7406d81eb034201840f188d3122a12a472286f1194a386461f890e839f035c232824083433e4458940db834201dc01081cf00c2246448a84a91c8a1bf435280da834308040d080cd09820fdc19341a1863a068426081ff082a07a60668326834301140ff8bc30042130400c8bc50a0a02745b281a103cf34b427c808501e900661d4809d07be2d941a7838b06e20e241be8b1517822f1c5df801d0a4600620c7c3dd031d073e488801114b903f617682e50b52177407e81e881db12f46768f5901d9064e2278044831f130468f847f1662326a0b8c27b1ee1059616c8e0e8267208c3918f7281ff2d5c079c5a104a503965ac8c2d06ae2d52065c19312e501b630580f3046e176c0b882c0809316047a9403f80ea0c7401f8049145a039414e803f143203940248a2d12e6395414d8a210a360584523403f807e04cc0728049053a268a01fc13301ca03fc6678049021200fc03680fb155a2b6c40b80cb15b103fe09980e5053a03fa099c0e5009204cc4d1898b02ca25f40fb814912d105964c589690a96053414581e70536265c103816505aa063c33786790d12185c1228589181d04ce07281cf1c7e04ca0a4c54b04223e2a099c109029103be23783eb026612ec0aa85470baa16f407742119bce2f1a0f3c14d0516152c33e41cf812203fe02481cf14c9039602480e503d628b2072c1eb01fe039402489a30092250455680d505ae3c140668ad908be2b54259877a81ff07ac072804901fe2b544a089a31e8a299407d8adb08a6035c25982e7019a2cb456c80c313d23bfc0cf83e5002a152c089816d0c9a194465286c90e1e1ba465b8423078a1724678859b046e08fa07fc0491346049c0728941159e15d456a839d0566299407f80cd15b62b6425289e91c1a1c2c652821f0601073e7a28ad481cb01dc02480e5012228b2072c04901ca024454640e5809207ac567857501ca07ac56785750e1a19c418a89e882df05bc30385790afe16f4059814a834317147a74193829a25a2036c299041a3bc417585c300d905be18f8607042217042c9814a82bb36240ae40ef9e9e03ba07dc16f0af215fc2a381410b7e03ea0b7c60b063e03cc2e1859302a904ce2e083288117022c2c781330cb63522036c5bf015602cc67881a102de01b2055c24d034202aa058c2871d81012602480b100ee28ea058c077063a02c477382c9032601244d68ab704f20bc434d8ca51ef23452058c077016105e616281e704d502c618e82c90326042402482ef135a0b4c0588a6d10661a6c1498f03194a2bbc2d485dd01fe2bac54b815b096604bc068823b02f227d20c9c2ef029301dc01f40af850a32fc05740498292012418e89728293012417783a9007e0a4c17c86a10e1e15d418e82f280930bbc1d4803f0292064c66f80491441064e16982591e9905260e782d305de0ea401f814903260abc07f8a18855f16a42c485751e9a334435041938326290450c8a471e060abc2c280cd1489064e16985751e9a1a6c3508ca50e1e22b47068a0082930b4c19582c90aea3d341498f030d421c3c0a4812914ee064c57a41cf839e0b1c17783a9007e0a1416982f50d36329415c8cdf1a2a288215cc2d3058e0a1417a82598d363294350870f0c5a27ec78389dc8477078418941cf84b216a42c482ef075200fc16982c7050a0bd4350870f0d3a1b3c34d8cd9047608f42ce85690aea182c2068a4119be16d4522839d077a1294253845f039e0f1c1f386f917b5096617783a9007e0b4c163828505ea1a743388317148e15d418a8a0084770b4c17783a9007e08ec50585751ed20c5c3508a770e1e052211dc2d3015e1a6c3508ca50e1e344c4568a4115ea15d478985a90bba12ec570823b15e60fac2368e8508720cfc2ca423b85a602bc34f864f0d3a1a0434d8679050a117c21b811305720814068825883a71094637813283271f1c186403f807e) (q (ReplayFast.packedGroup 6 0xc740ac80c903e9004e24b801280a3062c02880c9066611d40c9400f89460c6422a81310de6130c2498491001d04c635f86cf0acd03e616981a88027032400980f9095a0b2404480d9094222f4654808515cd004e07c817f00260224064806b03160eac0288333059204c40b1812504da3a3435186d5099608440c9c42106820e5c2ec813682c70b4c222823482630b2454984a108ae353a07cc089063a05fc4c1828705f21a8c36a80c90aa503be0eb84d881bb12a407740138192004c164880f00260b4c25682c9011205fc07c8209152a037428c40f9811205fc22782d303c2128454987711e85004e044831d02fe03e4098817f063a022407c8c4b09ca12a426386f30dfa1afc36786a5063a05fc0b180130eaa25920b1c987197216d430585691d023c3c4b14131936a0dec4c440f9930626a44d584e50b761d5436b86871c9e2582077c44f0a31037622b8aec81130224077831d12da01dc44080dd019228a4250863d140a0bac073817f02b6067c2d485dd0b2605e410989bd040604dc128816d1a450376064808901de01dc0228df90de61b3c227817f141a28a425083e50f5502f627884ca81130c7403b80ef011202f406480e701ba05fc0ad84bb0f62132c4cf8a8915a211147a28a6101f22aa42d485dd0b26126c05082031b0a30544f240dd90c62fdc45940bd811201dc0c940898112058c077831d02fe185405e80e7019212ec37b870f0de2336406e85a90b12167c2a5854913c6277c042853a81bb1bc465280dd02622aa42b08ad082630b2c37986810b76037c11d8aa681bf1bdc3238bb081bb2a1c2b08a78817b032437b870f1302267c16585bb017a26342d485890c3502f637986810475022607780770de2329418e886302c60324459817f02b61cfc44b84bb1162149404488a30b52164c09b887104063052044c5bb08ae128416584ad0dea18dc37986810de2329436a82d704ea2d7405e8131044617dc06f80dd011217242e78d01000216240cb856d073e156a0b1c0c901de058c75f81f102fe082c37a86370dee191c5d88ad113c616ec1fc420b8dee191c5d88a8683e3032418e80ef00ee01144cf84a102fe09044c0416380ee03bc0bf889701921bcc02286cf116612843aa40ef819203bc18e8163048a07c4105424582fe1bc437e8ca50d4a082c1698f15039d082e0bf896b03ea0ab20f8c4ad03e21a6c6528f151c8228f20f8c4ad0a1207a60bf81e8839f3d0c509416381de01dc18e885b110a12b4169816304161d6a0b1c17f09e621f2077c0c901de12b40b182c91e2e20cc35186d50d36329478a82d3026201fc2658ca301a21a84387869d0d0219c4093807702fe113c02284bb088a0b247208461153229bc56f8d0f091a0aac1578ab882c70324077807702fe073c0c984cb1172111425d82d3095a049c0738e41113a0a1c7a18b390d361a74350807f194a19c4340870f1186344c0808891091a058c15784fa8327064c26540ef82fe0c7403b81f104c20914022829d019226bc0ea89790976039c077828702023c6417c848d091e1114230869b0d3a1a844d286710d021c3c31d807f0556264c157c5dd0842126c76f825085570b3c0b1429d930a261c0ea80ef01b509163ba831d02fe09147b84261894214f418e826083e3217c432828702021284064886683d3390450a41a9895a07a20acc1590995069e2aa8c0a831b09bc0c64163850e0b1c10386910322058c2c4859d0b3e069c2f681a882c70bac68081f10b92058c346426182fe261413082fa84d70b9c13542618dfa1a9412cc2f9048b0a444ae42419b2e1d5211fc5bb0477081c13a822483cf16ec0f342399e1e21ba0f4c2870a85079e13a8f7283bf15d40ef84c282b31bf4352815883c7113c1a541e1895a131c0e7c2390df9068e22b823e833f286c1ff8a26831f02140d9418d81c20ef20b9c17317a905fe063806c82e70634631417188ae2b2a0abc457145101b603682190a02009a061c25900db055c01081e90432009c2608061031e05c4171820d019a10ac3938b3108fe05cc0d180c3033e00540b6806d176618042c3813d0a2e302c77a8ba704da05fc46784a900c2073c7b88900839f008459881cf05f20b243518d4f0daa128412241cf80c224e44778e450aea077a0d1c021166201840f181af12aa12b416981a282e3063c0ab81e9019a0084598806103c205c40e781e682e323640b888d683cf08ec16982d712550786030802103c606bc4aa84ad0672068a0c7c15703c2086401381f70c4a063a0f0c62502ae00842608d1f08d1063e01084c1031d055e03b80cd075207a410c802705d6098412081730aca1c9425d834f1d46076c0f085910c3a2dbc5dd8157064a2fbc14e81e718250a7620a842f17f634d435a8cd71b8a3ca45d742618482189410142418432009c26080fb064d07be6a38c7283d308640f78026839f105459884890946073c49741cb860a1bea0cec1c31c31009e00c84150482009a047c8d91c3224aa013c31d01b600640f48261019a072c013808f1ee20a4447b408f882a2cc401782d909420c1c5a686fd01a2038435282f904da24c410682e7033a023a013c4150982009c07a893a8397033446c88e1060e1bf435281cb05f109860f4825980f601820f4c1fb03d109160308e45129108ee25484c7169a1bf407086a51256) (ReplayFast.packedGroup 6 0x3e20bac51f03360bac0608cf3027202cc0b6817500fe39d20e2c00f14ba128c07c8a5e8387003c0d78021008a368478686f50c6e113c0e1899f0b760fe44af41c3835e06cc0078021008a003c6d08f0d0de2336437981c30b762b2c07c8ad083873c3437a86370de23364379844f001e0fe44f180f913c106ce0078021008a22bc2518f0d0dea18dc37986bf001e113c4588e810ad221c430585b507f106be00781a9036201ec00781a9000e236423181ae836301ec7ac800f000e23646108911036207f425d8ced0a8e1d142de860a8363003c22781af84ee39d20d4c84d034701ec003402180420fdc003418f8a4a218a07cc127095202140c78089073a09a415b841d0c61003e00780f8829735645d240f982fe03e206fc0df1f3103e626086251daa189407c82b10296001c151419f833607cc0f6416782fe001c46a8c21109503e612f81eb02ce068407c416783d618942608167033e0f7404e81cb16f9067e705800682cf1894158800702cd05be0e18e0082cf072c15a415789461284549414d95f61b8a096c3dd0735029604280a510a604b20a5c2e10c1205bc2bf85791ca2171c0a58cf303b6398a06cc0d91339037649d8aa708b22b4206ccaa70a362a1a008c93b00222b22047c4a917ba12842dd8d971cdd01b603b804f83d6058c030806d1272067c256812902ae39143788ca5011e0364488804f1202128c22781df11dd03660b1806100da24e40cf857d127501b606e819f05a6058c03684ad004201840a68921124e128c72280d903661bc447e807f194a059c70c891c829b058c0108061029a1dd44a5414d8946067c0b1806d01ba0b1c256806109921bf43528e8d050606c4027873c81bb058c0cf802100c2037448c814d0afa254206ec19f02c601b403080dd01b624842be892281bb067c030816301ba2454017894681bb0b1c0cf82d3094603720cfc1eb02c601b40108061063a238c46c877511a9064e0368f0d038e3c020c5c027063a23520b8c4ad05a60a1c5ec416380ea001a0abc021035d053e161822e829b008410f40f3888a03ca0a1c2c7077504c622e895681f304240a740c381b6294a05ec1090185009e10c80268033086400c401187520042030c10900c102de10a86088123028c2b9408d811a1862044c4a90389001e06480068027152c0a68e5f1879001e003801302fe1304312856500d7189472a8e510c12048408e8e7b077e3b4c09b839a80a305840fe4013800e003e0bf8090800f0324009817f000e283451485bb02ae0c744b684ad0112289425184c11c821bcc367800f00a23d1c18c8a2308ea3d7c440896d144e0f746298b7480a3001c0098a2902fe28342dd84471455003e0098089000e2894251817f141a1d540078a2b00a2288a00ec14d040630c200dc4cb0dee1c3c37986bf0ce215d431683ad1cea104c0a88f130039001e064801b0026022418e810902fe36840038ba309e20d3c256817108ae22cc54484c90de61bdc33886470e1e15d43168131014e02940a8801d803a1aaa003c17f01f201ac00980891b42006c18e8109017a12b426386f30dee19c435f8647016e0d3c0a1818b000e15d40ef8131014e02940a88162800f05fc00984ad098e1bcc35f818b05961b3c08485bb1e8e0c6c00385bb07d2377a0c5c575033d050e6d084ad098e1bcc35f85751c6a22c205bcda1016d02f64c0899f059602f42ba86f31a561a042c485a9047e263207cc17f02120c740448013003601ac07c834f1b42056426386f70e1e191c37986bf0326050c459857503be0eb421980a7014a058e04086aa828705fc18e8013003602246d0806b02b2131c37986cf008a1d540b14007898e1bdc32386f30ce215d40ef8431014e02940ca81430102001a0b1c1df139503e60ac8045098211f41998da1098e1bdc38784c107c2320c07c840b158903e626386f30d9e0c643aa8a8280d70224009801b063a266c03584ad1596390437986cf0112004c565817f150a16ec6d0807d00ce073a035c4ad1596390437986cf1b4205fc54287550089006e064801b0026022475f80511745006e064801b002602246d0831d02fe01ac02880f9016f12b426386f30d7e1b3c0d4800f016e2a0a035c1a30037004c044831d02fe266c256816300a201ac0c5801b1585073e1fe83e31f6106a625181a880370eac0bf8a85159616ec5d18da10a9212ec26186f30dea1b3c31b8ddf0bea11341f185c904da09d4221801b154904ce2dd82750265068e251831d002605640648ebf034606a60ef89e4834705fc18e801301923afc0ac81a30946130c37986bf0d9e02de2dd83fd092a02da0d1c4a30aea390437986bf033f38d45434193894605644c089a1133e09047204163950a2b340648da1159616ec3aa86d70d0e393c4f04159895212b44d0413186e6391207cc99f001e2662009c163026212b4251801309920b4c2794013894603e4098801302b1058e07c813105a6004c044817f110628447a1869b194a3b3451a415982fe21f47d08a1281f304c416984ad0026022406480f909460564163816300a2068c28c4163858e0b4c25681e30a31056604480130262032407c84a305a612b40bf81e9142a056437986fd00a21afc36786a5142e32e42da860b0ad23a040e740f982fe0c3c5088a37094203e20acc17f142a003c50741318026)))) (q (q (ReplayFast.packedGroup 6 0x225400781fd01d6006c435809d07ba0d0c2ca8b788037001c14382c7001e07f4290814301de1a7c45586370bba006c21f402f858e03ba013c00703b10086041863a8037001c22284750bf6152445d400f818e0064003800f1142006c00ec0071f75006e003800f063a262c2588007151a228454e80b10805003e003800f019210540108e550c4a39440358121023a07647338e7b068a2d6c45d400f801e038c017808f0036001c00e80a912e6001c4cb8ee7009a3da200ec00719a62ab410380a68037001c0ad80270036012400389730896080c4b480cb003a052c60a401b801e001c16984b1058e042465482f700fe0204042869b0d3a1a8434f8a41194a19c435f86470e1e18dc09780d101222bcc060803b00362baa048c0070121009e003802701922b62013c007004d023e047802e809b1a7c31b804c8153001c16384b1031a32cc55e40a7800e2ab44d18e1b15a9023e007807b011e0324003851f040a029c4db89ad050e16ec25287551c463e22053c007058e0a1c746869b0d3e329431b8f1515e602462dd844b07f227ea047c0c9000e2b3c56c85bb089612943aa86cf0e3a0fe44f4401b84a23d6400d402f800e22dc43582d30192001c46585bb089600bc04c887a805f001c017400f801e01860638018801f001c0078061018601b444a4061863a0182036c007045501860078007018e22844c580831bc23802007c31d001d013e0038085010629ca014c4b11e2d003e00782190052006400382c712fa22542588ca9010a29ca01dc1510aea3c4c18a83ad0d56029a014c0290432006631180188053001c007803b02861a7c31b8029132e01360f38049819226da014c007001e00ec43581430d421c3c34d8cd90cf20b4411e89b3095e163c04381dd082e16740e88cc30b3e06641e7858d09fa15dc014870702d500ee16384b11e2e001c06488cb028616ec225802f8d3e18dc1fc887a801f003c0d0800f000e032403d82bf15b2009e516844b0b760c2c4f440198192181c3048513096e39a473d84df0b8e02a42d589bf00a9003e00780190043382c01040198192006470f83cb1cd10066003809d095e268c56788b714ca2b641ee8127010a0e741f284a5029a105a007c00f00320086312833a8033003c0088623067500460038ad4801f003c70580c915a1003e007809d1c16001c56a852d0c4638245b8400f9c16001c45b8863009a04cc451400782fe001c0b1802700220c7429c80070032013c03c8163004e004418888fd059220cc7d1869b0d46128465286d5124a328c2658df91eb20344222892702aa12ec1268d5e800f003c010807b000e009c008802f009214e401d8061008a03b400380110622249425081c70201018600381c71ee1012603d800700220b4c71c803b8622248a017c007004e0044188884a8043009c008802100c2001c47e8497124100860078021008a01840138011005e24842518192805f00640078021008a009c008831d00760124017885f089e3dc40ba827b12fd00be01d80490032003c0108045004e0b4c0368e39001e008402284a9002222642518e450dfa1a94017406d8022226c0ce844f02ea29fa01dc31d001e008402280270022055c78686fd0d4a0964017c011005e3e8411c402f9e1e273a013c011001e009c18e8980804f01b4008800f112e009c017820b1f3100be008800f0346247a013c00f0022225c2568021150a2a2c2518e450de21bcc66c80f9150d006600880190076058c01383110315009e00c83110076058c013801101b60064017892280770064188808f002200ec063818a811f004401d80db00320c7442f81d5130900ee00880db003200ec256817f000e23f43a3884a8077006400880db02fe00bc181816f1135006600880db063a003c00c8163004e260448f846501ea2a1a00cc01101b60c740078019017a26041908896803300ec008800f00320c0c003891e807700ec048800f011e06a2048c0110346062a047c01101b60c740078bb5194a1bc4183817f03622a2201dc011063a036c0b3800f004205641818df90de2329466c818f1c0214b44ce84171335004618e801100c201dc008803b051a040a01dc00f0022119401d88630392257a044c1c1008900ee007801100c201c4146808900b23d64047804509760fac7d883a10e8a0504305840f0075023e17e864f0dea37e2044c00f0022042425684651f3e018403d828d0432033c6a080b90112011425d8edf07420ed404780910156037c45140ab85d617740bc85a8812307fc2718bbd05ce0a82047c00f1162037417385dd0b5205e40484089811e035c459808915a1006e055816d00350046036801080371c540b4826a80230044143801b00f6001c06c877503fa05c478c863b0ad634b47a78f590aa2072a0b8c4bb050e0b1c256850902e20ef4351808501a21b54720894f1eb20fac67684cb0742111421e40d980360044143807b000e01c41638847095a14241de86a301a21b54720885500b237e426581fd088a213c25d8f308037003c0108045089e0ab4008c00f035e0084022844f0366070c1fa8011000e240400d89388023070c0d781b3001e086400880c911b100460078021008a37e43788cd90de6036449c84a301f2004206cc00f004201146fc86f30de233640ce8ca502b230ac0e28049089e05d406c8aa50946) (q (ReplayFast.packedGroup 6 0x4e05380e301920284146831d01ea004c11680d708a6011c03d80cb02b602f43128270808f028418e80f501163d2c0b240138036038c05e807b0196056c0098555026e11b42d7807101ed00e623380098012008c0354009801201dc01c40098012011c0764039807201ae00480ed0c4a05ba01cc623007212dc1ed84d6808f002404f812a807301d40238e568013002401c8059896e188c03a83d504f900e600486231e820024311803905de3b3a023c6230c123884289812b05ce12dc2c38b830b66023430c842909dd00e6175812b0013006403f814d0072002410382cf05de0204036800d02d203641638f210d361a743448681100610dc08c811f097602a4023804b00b21724764854d0b220f7c0128c7680b3091c068872b012a024c02c40478032053401c8009040e0b3c177808100da003406c82c71e421a6c3448803023202a4041869d0d0210dc08f867900de021c02385c902cd011e76480470b12352404b806a8153329400c808102ee040a01cc019010201fc177806d001a05a417c869f0c9e036401c80170bba120c7558113022a01041ef81ee80730064040807f05de01b4006816905f21a7c327869d0d0204c406c814d0b9200e41028f890bc6391c054403985ce098c13280d10072044c2228eab0976158c2d4413185ce0bbc00c808100da00340b480d9029a047c17c869d0d3e1a043278637026201fc21b85bb022617dc1028de880ff05d4040826d063a040c03f82c71d1a1a6c65281779e2a020a0bac06d010105c62148480824b114c08a4009824a188c0b88009131e049455884b707aa2abc125824f14ad05c60b88aa3004604920b8c1250c4605c47a08a1c82e305c4311812482e306941778069125a22940928171131e0fec767417185f21a6c6528f15156105be0138019010104e61758e2c812312cc053404f809e04e4043809082d703dc6e1412784f20a14093416981b201fc14280ec82cf03b40378125039a02a20b1cba518923e3459b40e581ca30b41b183591911056614984fe82af0a9459682a682ab0b9c154411182222e1a02ac6431b1601520a8c3eb07e2033a045c08b02a20bfc16681f705fe009c05e82dd0a963064796850b1839054616e8e528117006400e813c8037038c00d813d017a022c06580030bbd022e0a086730ad21e1a00dce0b01960c7407a814105ae0584053808b03f9001e00d8007003601b414880bc8037006c0368132829f0e1c19840b19b5a182a003c007016102d600380b4829b001c0bb414b800e3bfa0a3c00711c9050e003890a8283001c455413d800e225209cc00712f904ce00388b6825f001c575412d800e2302093c007150104960038ab28243001c556411f800e2b8a08ec007119504660038ae48207001c4d34101800e26b207fc007131503e600389a281eb001c43540f3800e2502077c007159d03b60038ac681cf001c50c40e3800e228206fc007125103760038a8c81b7001c49a40d9800e2512065c0071111031600389728187001c52040c1800e28b205fc00712d102f6003887a8153001c4f640a7800e231a050c00710b1026600389528123001c4d9408f800e2a72041c00715c1020600388ba80ff001c548406f800e299a035c007146501a6063800c8097176478d404988e212d4670403f88be183a01dc2eb1bb50066003803e801b00640068049001e07f408f8117027a179c01d4049809202fc006813d0006003c0fe8d210096182c2a685f101d612ec2998535170634040738d2f04a1012e0068049019239ec2a64049801e07f423a80bf0192003409e80030092182c02581190bcd013630583b70141012e00781fd08ea04940738d8c809312ec26f85c7028216ac210806704a20e9a006c00700920474090826d0192012c0198003001e07f4075804d158e28cc54889a715c620cc2dd869d0ce21a04006404d87be0082025c00f03fa11d405f80c900920474025834104a20ccc096404b873203141cb40498006006c7ab400d800e28cc548800d13d900ee2a685f10791008607f80f31dba094a00dc00701622a3414589e88007000c00780508007006c00781fd00960014001807b1cca00841ed829f028d00862ee842107b5006e01d8021003601ec00781fd09760f740648503009a182c2c08048809b001c25d850300160ccc28f80e30b5a171c09e8dd10162177409c84211af6013400389b7135a2f2c4d3404d800e147c2da84bb0a06002c6e885dd02720be4210869b0d3e35ec65286371e2a17ec579845b15c100ee010801b00f6003c0fe84bb0076182c2c0857b0093050468080b307de01bc2f2403b800e147c10280e310d60b4c4508287058e16d4112887b0d021a7404c4021800e22dc00d80e313462b54042807b004e2a3400781fd07ba00ec30080c9004100ee00384bb0c1603242c0857b15b205042dd8d0116f602cc03483ef1f610086003851f0b5a12ec28185c7001604f410b89e9029e16a42a581e516ed006e003803b0036003c0fe80eb1dfa00847b3897c8043001c00d803b001e07f425d80eb0092334c17c80210d423d944d94049800e02fc09c800f03fa17741738421061235ec1008bc68077001c00d80c90a0601ec00781fd14ca2a3456c85bb15aa021c07583dd013a350c1b28b7a8037001c05f81390192140c03d88a1116e232c2dd8007118e) (ReplayFast.packedGroup 6 0x1804647402d8182026402c80f7018a00b46d940f781ee016407f80af17a503de03f805901fe2fd42f9807f0132016407f8c8d022e3eb407b838116d217bc64940ff80620dbc02d404d8726013201dc0590405000601d80008123024400040b38166000207ecfb5000103ee26d8000807b00f400040498092000202ac055000103e6095800081ef126400040f58e520002079c249000103c66ff800081df363c00040ed880e0002073c37f0001039610d800081bf0afc00040dd99c2000206dc8f900010366710800081a7189c00040d189720002065ce9f0001032670f8000818f351400040c59aae0002061cd3d0001030625a8000817f133c00040b188d60002054c4790001028e23b8000813311cc000408388e20002040c47b000101ee311800080db0f44000406789aa0002021c4d3000101062688000806700cc62d80a7168d00ce04580a51681009e25b8000803b04e400040199cd20002009c52f1b4e13342ca4011849e0002007c0190081001e1918001800202c2001c08b18c1000600e8003000e0864000808101e5001e001802700da189406e4003863a004c00080a30006020c0a3400385a6000c16382f70d36329476680010132028c00980828007028c00980010106037a000c0a3003a001c051801d063a019c03d84ed000219343278ca50d3e0be400880f88003028c033807b09da0494051806700f613b402180330226035c069801d063a03e417c869f0c6e1a7403680ff058e028c084806700f613b400780c9018a00042b48002800319c40d68e31035606540cb85b9000100ce0518067006601ee084831d0026028c0a88fb10e8a000a020cb09021e031a019c45309d9006602080c702160442007c07b001e001c03680be801b086c006805907bd003668b803308e6003401984730c4a00640544033843a03c401980af069100ce02683cd006502a60038f5c80eb0bb403a409181221344046408f98e22d2c0538c7480fb171403e40879c5e223202cc059003100ee311803a80e32e3c587817d172101be2aa8090809f032c58e402f9642034458f40119ed60042001c0030f0e080c3c3800f00260204305804f0e822ef401780d901e5013e3c3800f002602040018bc9009e182c2da808f010e01140a8806f018a15d45e18071020101be03780c10aea03bc5e18071876a3ec2037c2d31c72030c04c857500de04bc102807101ee02aa047c0ff01ba039c113808e810f02a4043814301b603ca043c31701ae021c008404f8c12189402740038026000c3c3807b029602fe1ee82a717a902a60628219029202fa048cbf117ce02445ff4023804602a2071c3b30811036e113809881b300bc090827301b9035601a8bd481a3029458c40cd8aaa0232065cbff014e2f9a049c09316322c840488b1a815b0f94147409b80a200fc5fa409381362fac0498bf48137027c0538be480c7018c62980ad013503262a285cd0bf1031e58b8bd7021a2e0205ecdd5037e0f0205cc39701190186007806106d204ac127821b05da223c45188630b06074a030c00f0c46345c451806104ba04ac426886305d6035444780b9115e37b445840b9857e003a046c0b917ea302c0468bea817302e404a80a517c902e65f9809117d102ce25a8d4a815f048c70f80af001b0a6414d8019001902c600c800e815f02a4009829e815300640c4400986be0022053c361001102961ae800881431124004409f86b6002204bc359001102561ab800881270d54004409186a60022046c3510011022e1b18008810f12cc052408385de0032034c0a300d10206051800c80ff143c0a7407d9c42004a03ac12b002501be16380ae800304fc000404f801e02740278b6503fe01ec7bb402f824e00ba035c1fb00ea0802033c027001d00f62a0803d096a0d32032c0090a923062028c54900110086010839b0011013600485550041004e00c80128097002429b8bee808f14541c2403f866e002201ac035052a0a4413f892a806b0564594402f81b609bc06f402587320394004401b872a0ba4004401380da003e00780c70142006c0038133001e004c1068b2d05ce009411b802f01ea0b4c12181fd184e02c40db80fb051100be050800f019a047422f8025046e004c05e82e70036083425f80fd08fe182c6cd8d771c79009618e800f00260b9c59680a10036001c09980f505a6090c0fe80650bba05aa00dc31d01ea003c0098297165a06447e380a71676022a009c141001e004c18e8fc502c203d408e88170459004e0078013018e0282009c141002604cc167800f019a0474048803e801f0c74007800d004a006c06780b90a3e04f401a80a6804b006c007813301c600340508285058e0c7407a807b062e3a34022869b0d3a1a7c34486810c9e00941078140804b0a1406a873b0c0620b200dc00f0266006c18e80f501c600340508317008a0b1c25d804b05a605447d8806700fa01341d085b5004a02bc0178d41040a02ac0a0401b819604f400d80a6806b003c09982d101c600340508285058e3a7407a401b801e04cc071800d01420a142f4869b0cf200d4009c31d01e9003e0098051023a0c7407a8415001e112c23f80a101ae18946a08b9a8027029c009812d0192028400d82db063a03d407186250c12181c78e85130b7a08b406b8ded011604f405980bd0c0a06fc0cf8c150195))) (q (ReplayFast.packedGroup 6 0x400c806d00121554321801e8007016400180fb05de07fc03d8bce8007009c02c8015004a21c4001815d0bae0002012cf1d01fa207c036804e802b008c02c8025045a0c7443188a305ae005442688ad0cae193c3e440258092009402c80b10061009600a8059109a00e402881a6802b009c02c802510c60bb400a80eb027601b411683470aaa026c458402580b2228c012806d005a00bc018c061116500be013806d00a6011c2aa80e3005d00b602c88b1045a00fc018802d116500c605080ac805b016403e851b112d009602380c6804304d40a2401f8122012a00ec07b01d1006e0588230802f016c0674015808e030a009c02300d1003602c809c80130ecc05f8047080a05c424f40078aaa0192002c027093d000e0068009000a000c0368025009a143c009805b004e169c2a7800709ce007a001c00d001200142aa801300060044035401381fa0026009806d001a0104004800500dd004e40f80130012003400a8ee10026005402d8007054a020c02c8045000a09546cc80a680270154004c077002615540368009002a016c00382a5003a00346208257002d004e2aa80830012011402d8007054a01b41c18015000a172401382e70c42004c00d8cfd014d00260048554803b14442aa854f0a6236ec0da80d300b6055c003401b80b6001c152800d00da001400a82a705c60834658801b1b76310200ac05b000e0a9401082a6800f0034036801d005a01ac01d8015000e00c41c180c68063060c65a8db4800f0074016806b00760034002800700da006c65a80cc802b0b8c0b68073030e0052016c06d001a061400e806d00b600b46b88095041a2b5a016c00d00da05ca010c06b196a00ea00ec05b00da0352006c07b00b603bc02c806d00bd00160118021003a0034002806d006200cc002806d0042003400e8023006200b40b1403186f200ec06e803d1a45008600285330042153a016c03d01b900861bb836d00da142c01a401d800a0074010853309ea0ddc03680348043007403c800d000a01b419a802100620de402b80af005a336c0bd81bd006b10b406e4021803a0034002806d004200ce0418cdb02c50036006801d800a0dac068400d800a00cc006801d09ba141a00fc15505490076002806d003a00cc006801f0a2e10b402180470106364c01a8cdb00ba06d41ec81f8806b00140368033001a007400f803500bb08cc0ad403580da145c00e81b90b2a3192019c06d0a660db4288801f003b06fc266400d800a01b4006801d00f203d405e401d800a01b419a801d00620dbc02b802d069a13740af81b900fd0076006800500da00846e783251b622cca006c00d000a0de40418cdb166601640dc8202801b0014004c06d103d0016002807101f9001602c8555000a33946148009001a011c3218fa504ce00d40478041030100360028555185200ba004cc290aaa00140068df71b16013c00e8008801b30a42aa8005001a011c017400d98521554002800d1f4a00ba006c00d054e08a41528c290aaa001401980ab001100ce1538229054a3394321826a801b15540028ce5066a017401980470c863e94040805900ce0fb4152800d00d62caa040c03300e3190c0694033800a155402e833500b200cc033c02d00bd00ce002855500ba0084060808d00cd003600682e300650026035800880bb339438c8df71bca008c027805900ba0112027c047009d01760518b2f00e2106c052808b16a50016083800500ba14746d8405d99ca01745884005800a0ee428a80811b6a057c15e8dd28103339402e8162800b0014632832f19ca0174040400599ca017400280818a3a2caa002cceb000a362c0608331012633b202ec03106de016c02e407f808e00840578391066a00b41c785ea80b70324023c097008e020403f8041013202cc040805a813301fc0208047010201be0378b2680ff020402a40478236011a038cb2f00e2106c5af8c4d02fa30ea037cc19013e2fea023c0c501320204020871900de02640408059018a010409180a91aba011c5c2871900fe008c0228c0101da005c306858b180503b620f84ea818b03c402c80ef018a0dd4040802301ee0112062c0ef00b203c407680a9017e03fc0628db281ff03c42aa8719009503de6098bfb08322e32076c02700cd039e02c81fc805700ac03140d1804e0372066c25b0b623312051cb2f0146022c03840a7814e005a062c00506620cb427083b307e5029e3a48b7e81472c3458580a5161d024e1d083a3003e0d0c00a404f809e120202ac05117fd013e05380b100b2031405480a300be024c027804100a903160518051018a028c2aa80cb80822ffa062c0ef017e101402c80a307b5029e0518554812f02042aa40958376314202dc0a9019613741984033854e13dc152400380b600cc04b800280672d0c04a8b48805f00bc01980a701162fa2059cc19164e029c5f7405b98d22d1c04f8c5e8067016c017400980663174634800916910236017805b0116029c073405b981600245f54053805a0cd404c80c101da016c384805301a1016e2aa809900b600b419a808c80b702bc04c8b6900fe155a029c0c1075610d4663402d81320304016805b008500b601680990062014c066405b822e016402d8375015e03dc5e9809901660dd406240f780b2016c1ba838d17e9031621f860d0be632442f785971926) (q (ReplayFast.packedGroup 4 0x1a000c00500f601d406c80e50022004c0008109131a0a04001400581be042400b8f81005e02ec28183a70009001e01c85550011000600580e70046016c09480e5020a000403d8b8c8003001c06b80e1016a24ac00080fb11fd002e02d800b01be02d2005c007005a00a4019802b006e00540a9802300b6003c21f85dd054900260288c1900a2302c0208054800f00240118007004e039c0948109003e0a4c0434007802204a40068027000e0094504807b0061001e094810901f601ec00e801b066618242bd858100160b7c2ac8d891b4e00640418006805301ec5b7402780b602d407d89048013008c0148027001100a609480e700520424110801f80f6039400f402980b624ec16480290022245a013c0830191008603d802680130024064401980320082015c059005500ce02c80628003089c0004027804e03ca014c029000100c679a80008017009c005402f80b23bba016c0850001009602c81fe803f016408280891719004e00082ef0026036403d801101ca0a4c001400180460164000806101b622ca00ec07b1a2d006e01383eb016201ec00e801b09d202dc422400180b6000200ccf2f0171000600080b505260bbc07c80d900f60b9c175800380b218247c2874118b10006064800100050056041800980a215540658c188003) (ReplayFast.packedGroup 0 0x64804701be02d401180010042))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21091 : (runProg 6 (evenMask 217) (s21091,get4 s21091 0) p21091).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [20, 60] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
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
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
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
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z6111 := (m.poolC false [6, 15] [60] 0 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [60] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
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
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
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
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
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
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  intro h14 h16 h24 h40 h56 h60 h64 h78 h80 h84 h103 h120 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u94 := (R u126 (R u93 (R u78 Z1536 78) 93) 126)
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u78 Z2365 78) 109) 126)
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have u63 := (R u127 Z3211 127)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have u74 := (R (R (R (R u78 (R Z720 u77 77) 78) u80 80) u94 94) u110 110)
  have u70 := (R (R (R (R u78 (R Z721 u77 77) 78) u80 80) u94 94) u110 110)
  have u66 := (R u74 (R u70 (R u65 Z66 65) 70) 74)
  have u6 := (R u70 Z247 70)
  have u10 := (R u74 Z459 74)
  have good : Claims4 f s21091 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z4495,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z1252 u84 84) u120 120),(R Z5403 u84 84),(R (R Z1252 u84 84) u120 120),(R (R Z1252 u84 84) u120 120)⟩,⟨(R Z2161 u10 10),(R (R (R Z7463 u16 16) u40 40) u80 80),(R Z2161 u10 10),(R Z2161 u10 10)⟩,(R u126 Z3195 126)⟩,⟨⟨Z305,Z4802,Z305,Z305⟩,⟨(R u60 Z1423 60),Z5593,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R Z2292 u124 124),(R Z7740 u64 64),(R Z2292 u124 124),(R Z2292 u124 124)⟩,Z3564⟩,⟨⟨Z559,Z4955,Z559,Z559⟩,⟨(R (R Z1653 u80 80) u94 94),(R (R Z6323 u16 16) u80 80),(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,(R u49 Z2526 49),Z3771⟩,⟨⟨Z997,Z5236,Z997,Z997⟩,⟨Z1857,(R (R Z7296 u16 16) u80 80),Z1857,Z1857⟩,(R u126 Z2778 126),Z4100⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4563,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1328 u10 10),Z5449,(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨Z2210,(R (R (R Z7485 u16 16) u64 64) u80 80),Z2210,Z2210⟩,(R u127 (R Z3263 u125 125) 127)⟩,⟨⟨(R Z352 u103 103),Z4833,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R Z1462 u124 124),Z5638,(R Z1462 u124 124),(R Z1462 u124 124)⟩,(R u45 Z2330 45),Z3617⟩,⟨⟨(R u74 Z607 74),Z4982,(R u74 Z607 74),(R u74 Z607 74)⟩,⟨Z1737,(R (R Z6787 u16 16) u80 80),Z1737,Z1737⟩,(R u49 Z2577 49),Z3861⟩,⟨⟨(R u93 Z1083 93),Z5262,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u109 Z1905 109),(R (R (R Z7399 u16 16) u24 24) u80 80),(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R (R u56 (R (R Z2866 u24 24) u40 40) 56) u64 64),Z4212⟩⟩,⟨⟨⟨Z141,Z4674,Z141,Z141⟩,⟨Z1380,(R Z5483 u103 103),Z1380,Z1380⟩,⟨Z2240,(R (R Z7570 u24 24) u40 40),Z2240,Z2240⟩,Z3352⟩,⟨⟨(R u74 Z489 74),Z4871,(R u74 Z489 74),(R u74 Z489 74)⟩,⟨(R u93 Z1490 93),Z5693,(R u93 Z1490 93),(R u93 Z1490 93)⟩,Z2435,Z3674⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5007,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1800,(R Z6819 u24 24),Z1800,Z1800⟩,(R u113 Z2617 113),Z4006⟩,⟨⟨(R Z1143 u94 94),(R Z5320 u84 84),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨(R Z1971 u110 110),(R (R (R Z7425 u16 16) u24 24) u80 80),(R Z1971 u110 110),(R Z1971 u110 110)⟩,(R u126 Z2989 126),(R Z4294 u84 84)⟩⟩,⟨⟨⟨Z194,Z4772,Z194,Z194⟩,⟨Z1407,Z5535,Z1407,Z1407⟩,⟨(R u60 Z2259 60),(R Z7654 u24 24),(R u60 Z2259 60),(R u60 Z2259 60)⟩,Z3489⟩,⟨⟨Z531,Z4930,Z531,Z531⟩,⟨(R u127 (R u93 Z1583 93) 127),(R Z5763 u103 103),(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,(R u113 Z2508 113),Z3729⟩,⟨⟨(R (R Z933 u66 66) u84 84),(R Z5199 u84 84),(R (R Z933 u66 66) u84 84),(R (R Z933 u66 66) u84 84)⟩,⟨Z1834,(R Z6873 u64 64),Z1834,Z1834⟩,(R u113 Z2714 113),Z4071⟩,⟨⟨Z1181,(R Z5364 u84 84),Z1181,Z1181⟩,⟨(R Z2082 u120 120),(R (R Z7442 u16 16) u80 80),(R Z2082 u120 120),(R Z2082 u120 120)⟩,(R u60 Z3054 60),Z4399⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4519,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u29 Z1261 29),(R Z5423 u103 103),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u74 Z2171 74),(R (R (R (R Z7467 u16 16) u40 40) u64 64) u80 80),(R u74 Z2171 74),(R u74 Z2171 74)⟩,(R u126 (R (R (R Z3208 u94 94) u110 110) u125 125) 126)⟩,⟨⟨Z315,Z4808,Z315,Z315⟩,⟨Z1427,Z5601,Z1427,Z1427⟩,⟨(R u45 Z2298 45),(R Z7770 u40 40),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3572⟩,⟨⟨Z565,Z4960,Z565,Z565⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6764 u16 16) u80 80),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u49 Z2532 49),Z3823⟩,⟨⟨Z1004,Z5241,Z1004,Z1004⟩,⟨Z1861,(R (R Z7301 u16 16) u80 80),Z1861,Z1861⟩,Z2787,(R Z4190 u84 84)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4599,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1335,Z5457,Z1335,Z1335⟩,⟨Z2218,Z7490,Z2218,Z2218⟩,(R u126 Z3306 126)⟩,⟨⟨(R u70 Z382 70),Z4843,(R u70 Z382 70),(R u70 Z382 70)⟩,⟨(R u29 Z1468 29),Z5656,(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u45 Z2383 45),Z3632⟩,⟨⟨Z724,Z4986,Z724,Z724⟩,⟨Z1755,Z6793,Z1755,Z1755⟩,(R u49 Z2588 49),Z3875⟩,⟨⟨(R (R Z1116 u6 6) u24 24),Z5278,(R (R Z1116 u6 6) u24 24),(R (R Z1116 u6 6) u24 24)⟩,⟨Z1924,(R (R Z7405 u16 16) u80 80),Z1924,Z1924⟩,(R u113 Z2921 113),(R Z4223 u103 103)⟩⟩,⟨⟨⟨Z162,Z4737,Z162,Z162⟩,⟨Z1384,Z5509,Z1384,Z1384⟩,⟨Z2244,(R Z7606 u40 40),Z2244,Z2244⟩,Z3397⟩,⟨⟨(R u78 (R u74 Z498 74) 78),Z4883,(R u78 (R u74 Z498 74) 78),(R u78 (R u74 Z498 74) 78)⟩,⟨(R u29 Z1502 29),(R Z5717 u103 103),(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R (R (R Z2459 u16 16) u40 40) u64 64),Z3684⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5022,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1814 u103 103),(R Z6823 u24 24),(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R u60 (R u56 Z2645 56) 60),(R Z4020 u103 103)⟩,⟨⟨Z1166,(R Z5334 u84 84),Z1166,Z1166⟩,⟨(R Z1999 u40 40),(R (R (R Z7429 u16 16) u24 24) u80 80),(R Z1999 u40 40),(R Z1999 u40 40)⟩,Z2999,(R Z4338 u103 103)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4778,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1411,Z5552,Z1411,Z1411⟩,⟨Z2264,(R Z7667 u24 24),Z2264,Z2264⟩,Z3500⟩,⟨⟨Z544,(R Z4938 u84 84),Z544,Z544⟩,⟨(R u93 Z1593 93),(R Z5790 u103 103),(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u113 Z2512 113),Z3738⟩,⟨⟨Z959,(R Z5203 u84 84),Z959,Z959⟩,⟨Z1845,(R (R Z7078 u16 16) u80 80),Z1845,Z1845⟩,Z2734,Z4076⟩,⟨⟨Z1193,(R Z5368 u84 84),Z1193,Z1193⟩,⟨(R u45 Z2090 45),(R (R Z7446 u16 16) u80 80),(R u45 Z2090 45),(R u45 Z2090 45)⟩,(R u60 Z3061 60),Z4428⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4527,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u93 Z1287 93),Z5434,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u74 Z2182 74),(R (R Z7472 u16 16) u80 80),(R u74 Z2182 74),(R u74 Z2182 74)⟩,(R u127 Z3244 127)⟩,⟨⟨Z334,Z4819,Z334,Z334⟩,⟨(R u60 Z1431 60),Z5612,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u45 Z2302 45),Z7778,(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3589⟩,⟨⟨Z585,Z4968,Z585,Z585⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z6779 u16 16) u80 80),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u113 Z2552 113),Z3830⟩,⟨⟨Z1042,Z5249,Z1042,Z1042⟩,⟨Z1865,Z7326,Z1865,Z1865⟩,(R u127 Z2828 127),Z4198⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4627 u103 103),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u74 Z1343 74),Z5467,(R u74 Z1343 74),(R u74 Z1343 74)⟩,⟨Z2224,(R Z7505 u24 24),Z2224,Z2224⟩,Z3325⟩,⟨⟨Z389,(R Z4851 u103 103),Z389,Z389⟩,⟨(R u29 Z1473 29),(R Z5664 u103 103),(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u45 Z2395 45),Z3641⟩,⟨⟨(R Z748 u16 16),(R Z4994 u103 103),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1762 u66 66),Z6800,(R Z1762 u66 66),(R Z1762 u66 66)⟩,(R u113 Z2603 113),Z3982⟩,⟨⟨Z1122,(R Z5286 u103 103),Z1122,Z1122⟩,⟨(R (R Z1950 u6 6) u40 40),(R (R (R Z7411 u16 16) u24 24) u80 80),(R (R Z1950 u6 6) u40 40),(R (R Z1950 u6 6) u40 40)⟩,(R u113 Z2934 113),Z4232⟩⟩,⟨⟨⟨Z172,Z4742,Z172,Z172⟩,⟨Z1391,Z5515,Z1391,Z1391⟩,⟨Z2249,(R (R Z7635 u24 24) u40 40),Z2249,Z2249⟩,Z3436⟩,⟨⟨Z512,Z4922,Z512,Z512⟩,⟨(R u29 Z1555 29),(R Z5725 u103 103),(R u29 Z1555 29),(R u29 Z1555 29)⟩,Z2478,Z3710⟩,⟨⟨Z901,(R Z5030 u103 103),Z901,Z901⟩,⟨Z1820,(R Z6840 u40 40),Z1820,Z1820⟩,(R (R Z2677 u84 84) u120 120),Z4030⟩,⟨⟨(R Z1171 u24 24),(R Z5347 u84 84),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z2067,(R (R Z7434 u16 16) u80 80),Z2067,Z2067⟩,(R u60 Z3009 60),Z4352⟩⟩,⟨⟨⟨(R u78 (R u70 Z282 70) 78),(R Z4788 u84 84),(R u78 (R u70 Z282 70) 78),(R u78 (R u70 Z282 70) 78)⟩,⟨Z1415,(R Z5560 u103 103),Z1415,Z1415⟩,⟨Z2273,(R Z7689 u40 40),Z2273,Z2273⟩,Z3528⟩,⟨⟨Z548,(R Z4942 u84 84),Z548,Z548⟩,⟨(R (R Z1627 u16 16) u24 24),(R Z5817 u103 103),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,(R u113 Z2516 113),Z3758⟩,⟨⟨Z982,Z5215,Z982,Z982⟩,⟨Z1849,(R (R Z7117 u24 24) u64 64),Z1849,Z1849⟩,(R u56 Z2746 56),Z4084⟩,⟨⟨Z1200,(R Z5383 u84 84),Z1200,Z1200⟩,⟨(R u109 Z2122 109),(R (R (R Z7453 u16 16) u40 40) u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u60 Z3068 60),Z4451⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4534,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1307,Z5438,Z1307,Z1307⟩,⟨Z2198,(R (R (R Z7478 u16 16) u64 64) u80 80),Z2198,Z2198⟩,(R u127 (R Z3258 u125 125) 127)⟩,⟨⟨(R Z348 u103 103),Z4829,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1442,(R Z5625 u103 103),Z1442,Z1442⟩,⟨(R u109 Z2318 109),(R Z7797 u40 40),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3613⟩,⟨⟨(R u74 Z594 74),Z4973,(R u74 Z594 74),(R u74 Z594 74)⟩,⟨Z1723,(R (R Z6783 u16 16) u80 80),Z1723,Z1723⟩,(R u113 Z2556 113),Z3855⟩,⟨⟨(R u29 Z1057 29),Z5258,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1869,(R (R Z7376 u40 40) u64 64),Z1869,Z1869⟩,(R (R u56 (R Z2861 u40 40) 56) u64 64),Z4208⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4632 u103 103),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u74 Z1353 74),Z5475,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨Z2236,Z7546,Z2236,Z2236⟩,Z3335⟩,⟨⟨(R u74 (R u65 Z440 65) 74),Z4861,(R u74 (R u65 Z440 65) 74),(R u74 (R u65 Z440 65) 74)⟩,⟨(R u29 Z1477 29),(R Z5680 u103 103),(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u109 Z2412 109),Z3651⟩,⟨⟨(R (R Z773 u77 77) u80 80),Z5003,(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,⟨Z1787,Z6811,Z1787,Z1787⟩,(R u113 Z2613 113),(R Z3988 u84 84)⟩,⟨⟨(R u70 Z1133 70),Z5298,(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨Z1962,(R (R Z7421 u16 16) u80 80),Z1962,Z1962⟩,(R u60 Z2950 60),(R Z4254 u84 84)⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4746,(R Z189 u66 66),(R Z189 u66 66)⟩,⟨Z1400,Z5527,Z1400,Z1400⟩,⟨Z2255,(R (R Z7642 u24 24) u64 64),Z2255,Z2255⟩,Z3464⟩,⟨⟨Z521,Z4926,Z521,Z521⟩,⟨(R u29 Z1567 29),Z5733,(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u49 Z2492 49),Z3716⟩,⟨⟨Z927,Z5042,Z927,Z927⟩,⟨Z1827,(R Z6857 u40 40),Z1827,Z1827⟩,(R u49 Z2682 49),Z4055⟩,⟨⟨Z1177,(R Z5356 u84 84),Z1177,Z1177⟩,⟨(R (R Z2077 u103 103) u120 120),(R (R Z7438 u16 16) u80 80),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,(R u127 Z3042 127),Z4379⟩⟩,⟨⟨⟨(R u70 Z289 70),(R Z4793 u84 84),(R u70 Z289 70),(R u70 Z289 70)⟩,⟨Z1419,Z5587,Z1419,Z1419⟩,⟨Z2281,(R Z7722 u64 64),Z2281,Z2281⟩,Z3536⟩,⟨⟨Z555,(R Z4946 u84 84),Z555,Z555⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R Z6111 u16 16) u80 80),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,(R u113 Z2520 113),Z3762⟩,⟨⟨(R Z986 u84 84),Z5228,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1853,(R Z7148 u40 40),Z1853,Z1853⟩,(R u126 Z2768 126),(R Z4091 u103 103)⟩,⟨⟨Z1241,(R (R Z5391 u84 84) u103 103),Z1241,Z1241⟩,⟨Z2157,(R (R Z7459 u16 16) u80 80),Z2157,Z2157⟩,(R (R u60 Z3077 60) u64 64),Z4487⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4496,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z1253 u84 84) u120 120),Z5418,(R (R Z1253 u84 84) u120 120),(R (R Z1253 u84 84) u120 120)⟩,⟨(R Z2162 u10 10),(R (R (R Z7464 u16 16) u40 40) u80 80),(R Z2162 u10 10),(R Z2162 u10 10)⟩,(R u126 (R (R Z3205 u110 110) u125 125) 126)⟩,⟨⟨Z308,Z4804,Z308,Z308⟩,⟨Z1424,Z5598,Z1424,Z1424⟩,⟨(R Z2293 u124 124),(R Z7741 u40 40),(R Z2293 u124 124),(R Z2293 u124 124)⟩,Z3566⟩,⟨⟨Z560,Z4957,Z560,Z560⟩,⟨(R (R Z1655 u80 80) u94 94),(R (R Z6341 u16 16) u80 80),(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,(R u49 Z2528 49),Z3773⟩,⟨⟨Z998,Z5238,Z998,Z998⟩,⟨Z1858,(R (R Z7298 u16 16) u80 80),Z1858,Z1858⟩,Z2779,Z4102⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4568,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1329,Z5454,Z1329,Z1329⟩,⟨Z2211,(R (R Z7486 u16 16) u80 80),Z2211,Z2211⟩,(R u127 (R u126 Z3293 126) 127)⟩,⟨⟨Z353,Z4838,Z353,Z353⟩,⟨(R (R Z1463 u84 84) u124 124),Z5653,(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,(R u45 Z2331 45),Z3618⟩,⟨⟨Z611,(R Z4983 u103 103),Z611,Z611⟩,⟨Z1749,(R (R Z6789 u16 16) u80 80),Z1749,Z1749⟩,(R u49 Z2578 49),Z3864⟩,⟨⟨Z1091,Z5263,Z1091,Z1091⟩,⟨(R u109 Z1906 109),(R (R Z7400 u16 16) u80 80),(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u49 Z2895 49),Z4218⟩⟩,⟨⟨⟨Z146,Z4675,Z146,Z146⟩,⟨Z1381,Z5488,Z1381,Z1381⟩,⟨Z2241,(R Z7572 u24 24),Z2241,Z2241⟩,Z3357⟩,⟨⟨(R u78 (R u74 Z491 74) 78),(R Z4876 u103 103),(R u78 (R u74 Z491 74) 78),(R u78 (R u74 Z491 74) 78)⟩,⟨(R u93 Z1493 93),Z5708,(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R (R Z2456 u40 40) u64 64),Z3675⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5014,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1811,(R Z6820 u24 24),Z1811,Z1811⟩,Z2628,Z4007⟩,⟨⟨Z1148,(R Z5322 u84 84),Z1148,Z1148⟩,⟨Z1990,(R (R (R (R Z7426 u16 16) u24 24) u40 40) u80 80),Z1990,Z1990⟩,(R u126 Z2990 126),(R Z4296 u84 84)⟩⟩,⟨⟨⟨(R u70 (R u65 Z221 65) 70),Z4773,(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1408,Z5536,Z1408,Z1408⟩,⟨Z2260,(R (R Z7661 u24 24) u40 40),Z2260,Z2260⟩,Z3495⟩,⟨⟨Z539,Z4931,Z539,Z539⟩,⟨(R u93 Z1590 93),Z5769,(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u113 Z2509 113),Z3733⟩,⟨⟨Z936,(R (R Z5200 u84 84) u103 103),Z936,Z936⟩,⟨Z1838,(R (R Z7069 u16 16) u80 80),Z1838,Z1838⟩,(R u113 Z2719 113),Z4072⟩,⟨⟨Z1183,(R (R Z5365 u84 84) u103 103),Z1183,Z1183⟩,⟨Z2083,(R (R (R Z7443 u16 16) u64 64) u80 80),Z2083,Z2083⟩,(R u60 Z3055 60),Z4402⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4522 u103 103),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u29 Z1267 29),Z5426,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2176,(R (R Z7468 u16 16) u80 80),Z2176,Z2176⟩,(R u126 (R (R (R Z3209 u94 94) u110 110) u125 125) 126)⟩,⟨⟨Z320,Z4813,Z320,Z320⟩,⟨(R u60 Z1428 60),Z5602,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u45 Z2299 45),(R (R Z7775 u40 40) u64 64),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3574⟩,⟨⟨Z573,Z4961,Z573,Z573⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6769,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u113 Z2549 113),Z3826⟩,⟨⟨Z1005,Z5242,Z1005,Z1005⟩,⟨Z1862,(R (R Z7305 u16 16) u80 80),Z1862,Z1862⟩,(R u56 Z2791 56),(R Z4191 u84 84)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4603,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u74 Z1336 74),Z5458,(R u74 Z1336 74),(R u74 Z1336 74)⟩,⟨Z2219,Z7494,Z2219,Z2219⟩,Z3318⟩,⟨⟨(R u70 Z383 70),Z4844,(R u70 Z383 70),(R u70 Z383 70)⟩,⟨(R u29 Z1470 29),Z5657,(R u29 Z1470 29),(R u29 Z1470 29)⟩,(R u45 Z2384 45),Z3633⟩,⟨⟨(R Z745 u16 16),Z4991,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1759,(R Z6794 u24 24),Z1759,Z1759⟩,(R u49 Z2589 49),Z3881⟩,⟨⟨(R (R Z1118 u6 6) u24 24),Z5279,(R (R Z1118 u6 6) u24 24),(R (R Z1118 u6 6) u24 24)⟩,⟨(R (R Z1946 u6 6) u40 40),(R (R Z7407 u16 16) u80 80),(R (R Z1946 u6 6) u40 40),(R (R Z1946 u6 6) u40 40)⟩,(R u113 Z2927 113),(R Z4224 u103 103)⟩⟩,⟨⟨⟨Z163,Z4738,Z163,Z163⟩,⟨Z1385,Z5510,Z1385,Z1385⟩,⟨(R u60 Z2245 60),Z7612,(R u60 Z2245 60),(R u60 Z2245 60)⟩,Z3399⟩,⟨⟨(R u74 Z501 74),Z4884,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u29 Z1505 29),Z5718,(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R (R (R Z2460 u16 16) u40 40) u64 64),Z3688⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5023,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1815,(R Z6831 u40 40),Z1815,Z1815⟩,(R u60 (R u56 Z2646 56) 60),Z4023⟩,⟨⟨Z1167,(R Z5341 u84 84),Z1167,Z1167⟩,⟨(R Z2000 u40 40),(R (R (R Z7430 u16 16) u24 24) u80 80),(R Z2000 u40 40),(R Z2000 u40 40)⟩,(R u60 Z3003 60),Z4347⟩⟩,⟨⟨⟨(R u78 (R u70 Z275 70) 78),Z4779,(R u78 (R u70 Z275 70) 78),(R u78 (R u70 Z275 70) 78)⟩,⟨Z1412,Z5553,Z1412,Z1412⟩,⟨Z2269,(R Z7671 u24 24),Z2269,Z2269⟩,Z3505⟩,⟨⟨Z545,(R Z4939 u84 84),Z545,Z545⟩,⟨(R u127 (R u93 Z1594 93) 127),(R Z5791 u103 103),(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,(R u113 Z2513 113),Z3739⟩,⟨⟨Z960,Z5209,Z960,Z960⟩,⟨Z1846,(R (R Z7079 u16 16) u80 80),Z1846,Z1846⟩,(R u56 Z2737 56),Z4079⟩,⟨⟨Z1195,(R Z5376 u84 84),Z1195,Z1195⟩,⟨(R u109 Z2110 109),(R (R Z7447 u16 16) u80 80),(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R u60 Z3062 60),Z4443⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4528,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u93 Z1292 93),(R Z5435 u103 103),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2183 u110 110),(R (R (R Z7473 u16 16) u64 64) u80 80),(R Z2183 u110 110),(R Z2183 u110 110)⟩,(R u127 Z3245 127)⟩,⟨⟨Z340,Z4820,Z340,Z340⟩,⟨(R u60 Z1432 60),Z5618,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u45 Z2303 45),Z7779,(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3591⟩,⟨⟨(R (R Z588 u10 10) u16 16),Z4969,(R (R Z588 u10 10) u16 16),(R (R Z588 u10 10) u16 16)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6780 u16 16) u80 80),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u113 Z2553 113),Z3840⟩,⟨⟨(R u29 Z1044 29),Z5251,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1866,(R (R Z7342 u24 24) u64 64),Z1866,Z1866⟩,(R u127 Z2831 127),Z4199⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4628 u103 103),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u74 Z1347 74),Z5468,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨Z2229,(R Z7506 u24 24),Z2229,Z2229⟩,Z3327⟩,⟨⟨(R u70 Z395 70),Z4852,(R u70 Z395 70),(R u70 Z395 70)⟩,⟨(R u29 Z1474 29),Z5667,(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R u45 Z2397 45),Z3642⟩,⟨⟨Z750,Z4996,Z750,Z750⟩,⟨(R Z1763 u66 66),(R Z6806 u24 24),(R Z1763 u66 66),(R Z1763 u66 66)⟩,(R u113 Z2604 113),Z3983⟩,⟨⟨(R u70 Z1124 70),(R Z5287 u103 103),(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨Z1951,(R (R Z7416 u16 16) u80 80),Z1951,Z1951⟩,(R Z2942 u125 125),Z4234⟩⟩,⟨⟨⟨Z176,(R Z4743 u103 103),Z176,Z176⟩,⟨Z1393,Z5516,Z1393,Z1393⟩,⟨(R u60 Z2252 60),(R Z7636 u24 24),(R u60 Z2252 60),(R u60 Z2252 60)⟩,Z3460⟩,⟨⟨Z516,Z4923,Z516,Z516⟩,⟨(R u29 Z1556 29),(R Z5726 u103 103),(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R (R Z2483 u80 80) u110 110),Z3712⟩,⟨⟨Z906,(R Z5031 u103 103),Z906,Z906⟩,⟨Z1821,Z6846,Z1821,Z1821⟩,(R (R Z2678 u84 84) u124 124),Z4031⟩,⟨⟨(R Z1172 u24 24),(R Z5352 u84 84),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z2069,(R (R Z7435 u16 16) u80 80),Z2069,Z2069⟩,(R Z3025 u63 63),Z4374⟩⟩,⟨⟨⟨(R u70 Z283 70),(R Z4789 u84 84),(R u70 Z283 70),(R u70 Z283 70)⟩,⟨Z1416,(R Z5561 u103 103),Z1416,Z1416⟩,⟨Z2275,(R Z7705 u40 40),Z2275,Z2275⟩,Z3530⟩,⟨⟨Z550,(R Z4943 u84 84),Z550,Z550⟩,⟨(R (R Z1628 u24 24) u64 64),(R Z5818 u103 103),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,(R u113 Z2517 113),Z3759⟩,⟨⟨(R Z983 u84 84),Z5217,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1850,(R Z7127 u64 64),Z1850,Z1850⟩,(R u56 Z2747 56),Z4087⟩,⟨⟨Z1229,(R Z5384 u84 84),Z1229,Z1229⟩,⟨Z2133,(R (R Z7454 u16 16) u80 80),Z2133,Z2133⟩,(R u60 Z3072 60),Z4452⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4535,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1309,Z5443,Z1309,Z1309⟩,⟨Z2199,(R (R Z7481 u16 16) u80 80),Z2199,Z2199⟩,(R u127 (R Z3259 u125 125) 127)⟩,⟨⟨(R Z349 u103 103),(R Z4830 u103 103),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1445,(R Z5626 u103 103),Z1445,Z1445⟩,⟨(R u109 Z2319 109),(R (R Z7802 u40 40) u64 64),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3614⟩,⟨⟨Z600,Z4974,Z600,Z600⟩,⟨Z1730,(R (R Z6784 u16 16) u80 80),Z1730,Z1730⟩,(R u113 Z2557 113),Z3856⟩,⟨⟨(R u93 Z1070 93),Z5259,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1870,(R Z7382 u64 64),Z1870,Z1870⟩,(R u56 (R (R Z2863 u24 24) u40 40) 56),Z4209⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4651,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1355 u94 94),Z5476,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨Z2237,Z7555,Z2237,Z2237⟩,Z3337⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z4863,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u29 Z1481 29),(R Z5681 u103 103),(R u29 Z1481 29),(R u29 Z1481 29)⟩,(R u127 (R u109 Z2420 109) 127),Z3656⟩,⟨⟨(R (R Z774 u77 77) u80 80),(R Z5004 u103 103),(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,⟨Z1788,Z6812,Z1788,Z1788⟩,(R u113 Z2614 113),Z3994⟩,⟨⟨Z1134,(R Z5314 u84 84),Z1134,Z1134⟩,⟨(R u70 Z1963 70),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u70 Z1963 70),(R u70 Z1963 70)⟩,(R u60 Z2962 60),(R Z4263 u84 84)⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u84 84),Z4769,(R (R Z190 u66 66) u84 84),(R (R Z190 u66 66) u84 84)⟩,⟨Z1401,Z5532,Z1401,Z1401⟩,⟨(R u60 Z2256 60),(R Z7645 u24 24),(R u60 Z2256 60),(R u60 Z2256 60)⟩,Z3465⟩,⟨⟨Z522,Z4927,Z522,Z522⟩,⟨(R u93 Z1580 93),Z5738,(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u49 Z2505 49),Z3718⟩,⟨⟨(R (R Z930 u66 66) u84 84),(R Z5193 u84 84),(R (R Z930 u66 66) u84 84),(R (R Z930 u66 66) u84 84)⟩,⟨Z1828,(R (R Z6862 u40 40) u64 64),Z1828,Z1828⟩,Z2705,Z4056⟩,⟨⟨Z1178,(R Z5357 u84 84),Z1178,Z1178⟩,⟨(R (R Z2079 u103 103) u120 120),(R (R Z7439 u16 16) u80 80),(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,(R u127 Z3043 127),Z4386⟩⟩,⟨⟨⟨(R u78 (R u70 Z293 70) 78),(R Z4794 u84 84),(R u78 (R u70 Z293 70) 78),(R u78 (R u70 Z293 70) 78)⟩,⟨(R u60 Z1420 60),Z5588,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2286,(R Z7729 u64 64),Z2286,Z2286⟩,Z3540⟩,⟨⟨Z556,(R Z4947 u84 84),Z556,Z556⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R Z6139 u40 40),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,(R u113 Z2521 113),Z3763⟩,⟨⟨Z991,Z5229,Z991,Z991⟩,⟨Z1854,(R Z7149 u40 40),Z1854,Z1854⟩,(R u126 Z2769 126),(R Z4092 u103 103)⟩,⟨⟨(R (R Z1249 u84 84) u120 120),(R (R Z5392 u84 84) u103 103),(R (R Z1249 u84 84) u120 120),(R (R Z1249 u84 84) u120 120)⟩,⟨(R Z2158 u10 10),(R (R (R Z7460 u16 16) u64 64) u80 80),(R Z2158 u10 10),(R Z2158 u10 10)⟩,(R (R u60 Z3078 60) u64 64),Z4491⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4515,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1254,Z5420,Z1254,Z1254⟩,⟨Z2164,(R (R (R Z7465 u16 16) u40 40) u80 80),Z2164,Z2164⟩,(R u126 (R (R Z3206 u94 94) u125 125) 126)⟩,⟨⟨Z309,Z4806,Z309,Z309⟩,⟨Z1425,Z5599,Z1425,Z1425⟩,⟨(R Z2294 u124 124),(R Z7742 u40 40),(R Z2294 u124 124),(R Z2294 u124 124)⟩,Z3568⟩,⟨⟨Z561,(R Z4958 u103 103),Z561,Z561⟩,⟨(R (R Z1656 u80 80) u94 94),(R (R Z6343 u16 16) u80 80),(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,(R u49 Z2530 49),Z3803⟩,⟨⟨Z999,(R Z5239 u103 103),Z999,Z999⟩,⟨Z1859,(R (R (R Z7299 u16 16) u40 40) u80 80),Z1859,Z1859⟩,(R u126 Z2780 126),Z4103⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4571,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1330 u10 10),Z5455,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2212,(R (R (R Z7488 u16 16) u64 64) u80 80),Z2212,Z2212⟩,(R u127 (R u126 Z3294 126) 127)⟩,⟨⟨(R (R (R (R Z377 u6 6) u16 16) u24 24) u40 40),Z4839,(R (R (R (R Z377 u6 6) u16 16) u24 24) u40 40),(R (R (R (R Z377 u6 6) u16 16) u24 24) u40 40)⟩,⟨(R (R Z1464 u84 84) u124 124),Z5654,(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,(R u45 Z2334 45),Z3619⟩,⟨⟨(R Z616 u80 80),Z4984,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1750,(R (R Z6791 u16 16) u80 80),Z1750,Z1750⟩,(R u49 Z2579 49),Z3866⟩,⟨⟨Z1095,Z5270,Z1095,Z1095⟩,⟨(R u109 Z1917 109),(R (R (R Z7403 u16 16) u40 40) u80 80),(R u109 Z1917 109),(R u109 Z1917 109)⟩,(R u49 Z2902 49),Z4219⟩⟩,⟨⟨⟨Z158,Z4676,Z158,Z158⟩,⟨Z1382,Z5489,Z1382,Z1382⟩,⟨Z2242,Z7582,Z2242,Z2242⟩,Z3359⟩,⟨⟨(R u78 (R u74 Z492 74) 78),(R Z4877 u103 103),(R u78 (R u74 Z492 74) 78),(R u78 (R u74 Z492 74) 78)⟩,⟨(R (R (R u93 (R Z1499 u77 77) 93) u94 94) u125 125),Z5710,(R (R (R u93 (R Z1499 u77 77) 93) u94 94) u125 125),(R (R (R u93 (R Z1499 u77 77) 93) u94 94) u125 125)⟩,(R (R Z2457 u16 16) u40 40),Z3679⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5016,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1812 u103 103),(R (R Z6821 u24 24) u40 40),(R Z1812 u103 103),(R Z1812 u103 103)⟩,(R u60 (R u56 Z2633 56) 60),Z4008⟩,⟨⟨Z1160,(R Z5327 u84 84),Z1160,Z1160⟩,⟨Z1996,(R (R (R Z7427 u16 16) u24 24) u80 80),Z1996,Z1996⟩,(R u126 Z2991 126),Z4322⟩⟩,⟨⟨⟨(R u70 (R u65 Z226 65) 70),(R Z4776 u103 103),(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1409,Z5537,Z1409,Z1409⟩,⟨(R u60 Z2261 60),(R (R Z7662 u24 24) u40 40),(R u60 Z2261 60),(R u60 Z2261 60)⟩,Z3496⟩,⟨⟨Z541,Z4932,Z541,Z541⟩,⟨(R u93 Z1591 93),Z5774,(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u113 Z2510 113),Z3735⟩,⟨⟨Z941,(R Z5201 u84 84),Z941,Z941⟩,⟨(R Z1839 u40 40),(R (R (R Z7070 u16 16) u24 24) u80 80),(R Z1839 u40 40),(R Z1839 u40 40)⟩,(R u113 Z2720 113),Z4074⟩,⟨⟨Z1184,(R Z5366 u84 84),Z1184,Z1184⟩,⟨(R u45 Z2084 45),(R (R Z7444 u16 16) u80 80),(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u60 Z3056 60),Z4404⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4523 u103 103),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u93 Z1281 93),Z5432,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u74 Z2177 74),(R (R Z7469 u16 16) u80 80),(R u74 Z2177 74),(R u74 Z2177 74)⟩,(R u127 Z3242 127)⟩,⟨⟨Z328,Z4814,Z328,Z328⟩,⟨(R u60 Z1429 60),Z5603,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u45 Z2300 45),Z7776,(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3575⟩,⟨⟨Z574,Z4966,Z574,Z574⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6772,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u113 Z2550 113),Z3827⟩,⟨⟨Z1009,Z5247,Z1009,Z1009⟩,⟨Z1863,(R (R (R Z7306 u16 16) u64 64) u80 80),Z1863,Z1863⟩,(R u56 Z2794 56),(R Z4192 u84 84)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4622 u103 103),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u74 Z1341 74),Z5459,(R u74 Z1341 74),(R u74 Z1341 74)⟩,⟨Z2222,Z7495,Z2222,Z2222⟩,Z3319⟩,⟨⟨Z385,Z4849,Z385,Z385⟩,⟨(R u29 Z1471 29),Z5658,(R u29 Z1471 29),(R u29 Z1471 29)⟩,(R u45 Z2386 45),Z3637⟩,⟨⟨(R Z746 u16 16),Z4992,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R Z1760 u66 66),Z6795,(R Z1760 u66 66),(R Z1760 u66 66)⟩,(R u49 Z2591 49),Z3974⟩,⟨⟨(R (R Z1119 u6 6) u24 24),Z5280,(R (R Z1119 u6 6) u24 24),(R (R Z1119 u6 6) u24 24)⟩,⟨(R (R Z1947 u6 6) u40 40),(R (R Z7409 u16 16) u80 80),(R (R Z1947 u6 6) u40 40),(R (R Z1947 u6 6) u40 40)⟩,(R u113 Z2928 113),Z4227⟩⟩,⟨⟨⟨Z164,Z4740,Z164,Z164⟩,⟨Z1388,(R Z5513 u103 103),Z1388,Z1388⟩,⟨Z2246,Z7621,Z2246,Z2246⟩,Z3432⟩,⟨⟨(R u78 (R u74 Z504 74) 78),Z4889,(R u78 (R u74 Z504 74) 78),(R u78 (R u74 Z504 74) 78)⟩,⟨Z1553,Z5719,Z1553,Z1553⟩,(R (R (R Z2461 u16 16) u40 40) u64 64),Z3707⟩,⟨⟨Z894,Z5024,Z894,Z894⟩,⟨(R Z1817 u103 103),Z6833,(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R (R Z2675 u120 120) u124 124),Z4027⟩,⟨⟨(R Z1169 u24 24),(R Z5343 u84 84),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R Z2001 u40 40),(R (R (R Z7432 u16 16) u24 24) u80 80),(R Z2001 u40 40),(R Z2001 u40 40)⟩,(R u60 Z3007 60),Z4350⟩⟩,⟨⟨⟨(R u70 Z276 70),(R Z4784 u84 84),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1413,Z5554,Z1413,Z1413⟩,⟨Z2270,(R (R Z7672 u24 24) u64 64),Z2270,Z2270⟩,Z3506⟩,⟨⟨Z546,(R Z4940 u84 84),Z546,Z546⟩,⟨(R u127 (R u93 Z1595 93) 127),Z5796,(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,(R u113 Z2514 113),Z3741⟩,⟨⟨Z979,Z5211,Z979,Z979⟩,⟨Z1847,(R (R Z7080 u16 16) u80 80),Z1847,Z1847⟩,(R u56 Z2738 56),Z4080⟩,⟨⟨Z1196,(R Z5377 u84 84),Z1196,Z1196⟩,⟨(R u109 Z2115 109),(R (R Z7451 u16 16) u80 80),(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R u60 Z3066 60),Z4447⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4531,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,⟨(R u93 Z1293 93),Z5436,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2189,(R (R Z7476 u16 16) u80 80),Z2189,Z2189⟩,(R u127 Z3246 127)⟩,⟨⟨Z343,Z4821,Z343,Z343⟩,⟨(R u60 Z1433 60),Z5619,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u45 Z2306 45),(R Z7781 u64 64),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3595⟩,⟨⟨(R (R Z591 u10 10) u16 16),Z4970,(R (R Z591 u10 10) u16 16),(R (R Z591 u10 10) u16 16)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z6781 u16 16) u24 24) u80 80),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u113 Z2554 113),Z3841⟩,⟨⟨(R u29 Z1050 29),Z5252,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1867,Z7343,Z1867,Z1867⟩,(R (R Z2836 u103 103) u120 120),Z4203⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4630 u103 103),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1348,(R Z5473 u103 103),Z1348,Z1348⟩,⟨Z2231,(R (R Z7511 u24 24) u64 64),Z2231,Z2231⟩,Z3328⟩,⟨⟨Z398,Z4853,Z398,Z398⟩,⟨(R u29 Z1475 29),Z5674,(R u29 Z1475 29),(R u29 Z1475 29)⟩,(R u109 Z2409 109),Z3644⟩,⟨⟨(R (R Z771 u77 77) u80 80),Z4997,(R (R Z771 u77 77) u80 80),(R (R Z771 u77 77) u80 80)⟩,⟨Z1765,Z6807,Z1765,Z1765⟩,(R u113 Z2605 113),Z3984⟩,⟨⟨(R u70 Z1127 70),Z5292,(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨(R u70 Z1954 70),(R (R Z7417 u16 16) u80 80),(R u70 Z1954 70),(R u70 Z1954 70)⟩,Z2946,Z4235⟩⟩,⟨⟨⟨Z185,Z4744,Z185,Z185⟩,⟨Z1394,Z5521,Z1394,Z1394⟩,⟨Z2253,(R Z7637 u24 24),Z2253,Z2253⟩,Z3462⟩,⟨⟨Z518,Z4924,Z518,Z518⟩,⟨(R u29 Z1564 29),(R Z5727 u103 103),(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R (R Z2484 u80 80) u110 110),Z3713⟩,⟨⟨Z907,Z5036,Z907,Z907⟩,⟨Z1822,(R Z6848 u40 40),Z1822,Z1822⟩,(R (R (R Z2679 u84 84) u120 120) u124 124),Z4032⟩,⟨⟨(R Z1173 u24 24),(R Z5354 u84 84),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z2071,(R (R (R Z7436 u16 16) u40 40) u80 80),Z2071,Z2071⟩,(R u127 Z3037 127),Z4377⟩⟩,⟨⟨⟨(R u78 (R u70 Z287 70) 78),(R Z4790 u84 84),(R u78 (R u70 Z287 70) 78),(R u78 (R u70 Z287 70) 78)⟩,⟨(R u60 Z1417 60),Z5567,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2277,(R Z7706 u40 40),Z2277,Z2277⟩,Z3531⟩,⟨⟨Z551,(R (R Z4944 u84 84) u103 103),Z551,Z551⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z5823 u103 103),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,(R u113 Z2518 113),Z3760⟩,⟨⟨(R Z984 u84 84),Z5222,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1851,(R Z7145 u40 40),Z1851,Z1851⟩,(R u56 Z2750 56),Z4088⟩,⟨⟨Z1230,(R Z5385 u84 84),Z1230,Z1230⟩,⟨Z2136,(R (R Z7455 u16 16) u80 80),Z2136,Z2136⟩,(R (R u60 Z3073 60) u64 64),Z4471⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4536,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1318,Z5444,Z1318,Z1318⟩,⟨Z2204,(R (R (R Z7482 u16 16) u64 64) u80 80),Z2204,Z2204⟩,(R u127 (R Z3260 u125 125) 127)⟩,⟨⟨(R Z350 u103 103),Z4831,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1451,(R Z5627 u103 103),Z1451,Z1451⟩,⟨(R u109 Z2322 109),(R (R Z7814 u40 40) u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3615⟩,⟨⟨(R u74 Z605 74),Z4979,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨Z1735,(R (R (R Z6785 u16 16) u40 40) u80 80),Z1735,Z1735⟩,(R u113 Z2558 113),Z3859⟩,⟨⟨(R u93 Z1077 93),(R Z5260 u103 103),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u45 Z1873 45),(R Z7394 u64 64),(R u45 Z1873 45),(R u45 Z1873 45)⟩,(R (R u56 (R (R Z2864 u24 24) u40 40) 56) u64 64),Z4210⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4652,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1360,(R Z5481 u103 103),Z1360,Z1360⟩,⟨Z2238,(R Z7556 u64 64),Z2238,Z2238⟩,Z3339⟩,⟨⟨(R u65 Z446 65),Z4869,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1483 29),(R Z5682 u103 103),(R u29 Z1483 29),(R u29 Z1483 29)⟩,(R u109 Z2421 109),Z3671⟩,⟨⟨(R Z776 u77 77),Z5005,(R Z776 u77 77),(R Z776 u77 77)⟩,⟨Z1789,(R Z6817 u64 64),Z1789,Z1789⟩,(R u113 Z2615 113),Z4002⟩,⟨⟨(R u70 Z1137 70),(R Z5316 u84 84),(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨(R u70 Z1966 70),(R (R (R Z7423 u16 16) u24 24) u80 80),(R u70 Z1966 70),(R u70 Z1966 70)⟩,(R u126 Z2978 126),(R Z4270 u84 84)⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u84 84),Z4770,(R (R Z191 u66 66) u84 84),(R (R Z191 u66 66) u84 84)⟩,⟨Z1402,Z5533,Z1402,Z1402⟩,⟨Z2257,(R Z7646 u24 24),Z2257,Z2257⟩,Z3467⟩,⟨⟨Z524,Z4928,Z524,Z524⟩,⟨(R u93 Z1581 93),Z5754,(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u113 Z2506 113),Z3719⟩,⟨⟨(R Z931 u84 84),(R Z5195 u84 84),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1832,Z6863,Z1832,Z1832⟩,(R u113 Z2708 113),(R Z4059 u84 84)⟩,⟨⟨Z1179,(R Z5358 u84 84),Z1179,Z1179⟩,⟨(R (R Z2080 u103 103) u120 120),(R (R Z7440 u16 16) u80 80),(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,(R u127 Z3044 127),(R Z4390 u103 103)⟩⟩,⟨⟨⟨(R u70 (R Z296 u66 66) 70),Z4800,(R u70 (R Z296 u66 66) 70),(R u70 (R Z296 u66 66) 70)⟩,⟨Z1421,Z5589,Z1421,Z1421⟩,⟨(R Z2289 u124 124),(R Z7733 u40 40),(R Z2289 u124 124),(R Z2289 u124 124)⟩,Z3542⟩,⟨⟨Z557,Z4953,Z557,Z557⟩,⟨Z1641,(R (R Z6311 u16 16) u80 80),Z1641,Z1641⟩,(R u49 Z2523 49),Z3764⟩,⟨⟨Z992,Z5230,Z992,Z992⟩,⟨Z1855,(R (R Z7151 u40 40) u64 64),Z1855,Z1855⟩,Z2770,Z4095⟩,⟨⟨(R (R Z1250 u84 84) u120 120),(R Z5397 u84 84),(R (R Z1250 u84 84) u120 120),(R (R Z1250 u84 84) u120 120)⟩,⟨(R Z2159 u10 10),(R (R (R Z7461 u16 16) u40 40) u80 80),(R Z2159 u10 10),(R Z2159 u10 10)⟩,(R u45 (R u29 Z3124 29) 45),Z4492⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4516,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u29 Z1255 29),Z5422,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u74 Z2166 74),(R (R (R Z7466 u16 16) u40 40) u80 80),(R u74 Z2166 74),(R u74 Z2166 74)⟩,(R u126 (R (R (R Z3207 u94 94) u110 110) u125 125) 126)⟩,⟨⟨Z310,Z4807,Z310,Z310⟩,⟨(R u60 Z1426 60),(R Z5600 u103 103),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u45 Z2297 45),(R Z7769 u40 40),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3570⟩,⟨⟨Z563,Z4959,Z563,Z563⟩,⟨(R (R Z1658 u80 80) u94 94),(R Z6567 u64 64),(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,(R u49 Z2531 49),Z3817⟩,⟨⟨Z1003,Z5240,Z1003,Z1003⟩,⟨Z1860,(R (R Z7300 u16 16) u80 80),Z1860,Z1860⟩,(R Z2783 u120 120),Z4104⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4595,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1333 u10 10),(R Z5456 u103 103),(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨Z2217,(R Z7489 u24 24),Z2217,Z2217⟩,(R u127 Z3300 127)⟩,⟨⟨(R (R (R (R Z379 u6 6) u16 16) u24 24) u40 40),Z4842,(R (R (R (R Z379 u6 6) u16 16) u24 24) u40 40),(R (R (R (R Z379 u6 6) u16 16) u24 24) u40 40)⟩,⟨(R (R Z1465 u84 84) u124 124),(R Z5655 u103 103),(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,Z2382,Z3620⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4985,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1752,(R (R (R Z6792 u16 16) u64 64) u80 80),Z1752,Z1752⟩,(R u49 Z2587 49),Z3868⟩,⟨⟨Z1102,Z5272,Z1102,Z1102⟩,⟨(R Z1920 u103 103),(R (R Z7404 u16 16) u80 80),(R Z1920 u103 103),(R Z1920 u103 103)⟩,Z2916,(R Z4222 u103 103)⟩⟩,⟨⟨⟨Z159,Z4734,Z159,Z159⟩,⟨Z1383,Z5494,Z1383,Z1383⟩,⟨Z2243,(R Z7587 u64 64),Z2243,Z2243⟩,Z3395⟩,⟨⟨(R u78 (R u74 Z497 74) 78),(R Z4878 u103 103),(R u78 (R u74 Z497 74) 78),(R u78 (R u74 Z497 74) 78)⟩,⟨(R u29 Z1501 29),Z5712,(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R (R Z2458 u16 16) u64 64),Z3680⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5021 u103 103),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1813 u103 103),(R Z6822 u24 24),(R Z1813 u103 103),(R Z1813 u103 103)⟩,(R u60 (R u56 Z2639 56) 60),Z4014⟩,⟨⟨Z1165,(R Z5329 u84 84),Z1165,Z1165⟩,⟨(R Z1998 u40 40),(R (R (R Z7428 u16 16) u24 24) u80 80),(R Z1998 u40 40),(R Z1998 u40 40)⟩,(R Z2996 u124 124),Z4332⟩⟩,⟨⟨⟨(R u70 (R u65 Z227 65) 70),Z4777,(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1410,Z5546,Z1410,Z1410⟩,⟨(R u60 Z2262 60),(R (R Z7663 u24 24) u40 40),(R u60 Z2262 60),(R u60 Z2262 60)⟩,Z3498⟩,⟨⟨Z542,(R Z4937 u84 84),Z542,Z542⟩,⟨(R u127 (R u93 Z1592 93) 127),(R Z5789 u103 103),(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,(R u113 Z2511 113),Z3737⟩,⟨⟨Z957,(R Z5202 u84 84),Z957,Z957⟩,⟨(R Z1840 u40 40),(R (R (R Z7074 u16 16) u40 40) u80 80),(R Z1840 u40 40),(R Z1840 u40 40)⟩,(R Z2731 u125 125),Z4075⟩,⟨⟨Z1187,(R Z5367 u84 84),Z1187,Z1187⟩,⟨(R u45 Z2089 45),(R (R (R Z7445 u16 16) u40 40) u80 80),(R u45 Z2089 45),(R u45 Z2089 45)⟩,(R u60 Z3060 60),Z4427⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4524 u103 103),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u93 Z1286 93),Z5433,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u74 Z2178 74),(R (R Z7471 u16 16) u80 80),(R u74 Z2178 74),(R u74 Z2178 74)⟩,(R u127 Z3243 127)⟩,⟨⟨Z332,Z4815,Z332,Z332⟩,⟨Z1430,Z5611,Z1430,Z1430⟩,⟨(R u45 Z2301 45),Z7777,(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3579⟩,⟨⟨Z575,Z4967,Z575,Z575⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6773,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u113 Z2551 113),Z3829⟩,⟨⟨(R Z1011 u24 24),Z5248,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨Z1864,Z7314,Z1864,Z1864⟩,(R u56 Z2797 56),Z4194⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4623 u103 103),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1342,Z5466,Z1342,Z1342⟩,⟨Z2223,(R Z7501 u24 24),Z2223,Z2223⟩,Z3320⟩,⟨⟨Z386,Z4850,Z386,Z386⟩,⟨(R u29 Z1472 29),Z5663,(R u29 Z1472 29),(R u29 Z1472 29)⟩,(R u45 Z2393 45),Z3639⟩,⟨⟨(R Z747 u16 16),Z4993,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1761 u66 66),Z6799,(R Z1761 u66 66),(R Z1761 u66 66)⟩,(R u113 Z2602 113),Z3976⟩,⟨⟨(R (R Z1121 u6 6) u24 24),(R Z5285 u103 103),(R (R Z1121 u6 6) u24 24),(R (R Z1121 u6 6) u24 24)⟩,⟨(R (R Z1948 u6 6) u40 40),(R (R (R Z7410 u16 16) u64 64) u80 80),(R (R Z1948 u6 6) u40 40),(R (R Z1948 u6 6) u40 40)⟩,(R u113 Z2933 113),Z4231⟩⟩,⟨⟨⟨Z165,Z4741,Z165,Z165⟩,⟨Z1390,Z5514,Z1390,Z1390⟩,⟨(R u60 Z2248 60),(R Z7622 u64 64),(R u60 Z2248 60),(R u60 Z2248 60)⟩,Z3434⟩,⟨⟨(R u74 (R Z509 u66 66) 74),(R Z4921 u84 84),(R u74 (R Z509 u66 66) 74),(R u74 (R Z509 u66 66) 74)⟩,⟨(R u29 Z1554 29),Z5720,(R u29 Z1554 29),(R u29 Z1554 29)⟩,Z2466,Z3708⟩,⟨⟨Z900,(R Z5029 u103 103),Z900,Z900⟩,⟨Z1818,(R Z6838 u64 64),Z1818,Z1818⟩,(R (R (R Z2676 u84 84) u120 120) u124 124),Z4028⟩,⟨⟨(R Z1170 u24 24),(R (R Z5344 u84 84) u103 103),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R Z2002 u40 40),(R (R (R (R Z7433 u16 16) u24 24) u64 64) u80 80),(R Z2002 u40 40),(R Z2002 u40 40)⟩,(R u60 Z3008 60),Z4351⟩⟩,⟨⟨⟨(R u78 (R u70 Z281 70) 78),(R Z4786 u84 84),(R u78 (R u70 Z281 70) 78),(R u78 (R u70 Z281 70) 78)⟩,⟨Z1414,(R Z5559 u103 103),Z1414,Z1414⟩,⟨Z2272,(R Z7676 u24 24),Z2272,Z2272⟩,Z3508⟩,⟨⟨Z547,(R Z4941 u84 84),Z547,Z547⟩,⟨Z1606,Z5802,Z1606,Z1606⟩,(R u113 Z2515 113),Z3756⟩,⟨⟨Z980,Z5213,Z980,Z980⟩,⟨Z1848,(R (R (R Z7081 u16 16) u64 64) u80 80),Z1848,Z1848⟩,Z2744,Z4083⟩,⟨⟨Z1198,(R (R Z5382 u84 84) u103 103),Z1198,Z1198⟩,⟨(R u109 Z2121 109),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u60 Z3067 60),Z4450⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4532,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1304,Z5437,Z1304,Z1304⟩,⟨Z2197,(R (R Z7477 u16 16) u80 80),Z2197,Z2197⟩,(R u127 Z3255 127)⟩,⟨⟨Z347,Z4827,Z347,Z347⟩,⟨Z1440,Z5620,Z1440,Z1440⟩,⟨(R u45 Z2312 45),(R Z7796 u64 64),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3596⟩,⟨⟨(R u74 Z593 74),(R Z4971 u103 103),(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6782 u16 16) u80 80),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u113 Z2555 113),Z3850⟩,⟨⟨(R u29 Z1051 29),Z5253,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1868,(R Z7352 u64 64),Z1868,Z1868⟩,(R u56 Z2841 56),Z4206⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4631 u103 103),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u74 Z1349 74),Z5474,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨Z2232,Z7516,Z2232,Z2232⟩,Z3333⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z4854,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u29 Z1476 29),Z5675,(R u29 Z1476 29),(R u29 Z1476 29)⟩,(R u127 (R u109 Z2411 109) 127),Z3649⟩,⟨⟨(R (R Z772 u77 77) u80 80),Z5002,(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,⟨Z1770,(R Z6810 u40 40),Z1770,Z1770⟩,(R u113 Z2612 113),(R Z3986 u84 84)⟩,⟨⟨(R u70 Z1131 70),Z5293,(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨(R u70 Z1960 70),(R (R Z7419 u16 16) u80 80),(R u70 Z1960 70),(R u70 Z1960 70)⟩,(R u60 Z2949 60),Z4236⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u84 84),Z4745,(R (R Z188 u66 66) u84 84),(R (R Z188 u66 66) u84 84)⟩,⟨Z1395,Z5522,Z1395,Z1395⟩,⟨(R u60 Z2254 60),(R Z7641 u24 24),(R u60 Z2254 60),(R u60 Z2254 60)⟩,Z3463⟩,⟨⟨Z519,Z4925,Z519,Z519⟩,⟨(R u29 Z1565 29),Z5732,(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R (R Z2485 u80 80) u110 110),Z3715⟩,⟨⟨Z908,Z5037,Z908,Z908⟩,⟨Z1826,(R Z6856 u40 40),Z1826,Z1826⟩,(R (R (R Z2680 u84 84) u120 120) u124 124),Z4054⟩,⟨⟨Z1175,(R (R Z5355 u84 84) u103 103),Z1175,Z1175⟩,⟨Z2074,(R (R Z7437 u16 16) u80 80),Z2074,Z2074⟩,(R u127 Z3038 127),Z4378⟩⟩,⟨⟨⟨(R u78 (R u70 Z288 70) 78),(R Z4792 u84 84),(R u78 (R u70 Z288 70) 78),(R u78 (R u70 Z288 70) 78)⟩,⟨Z1418,Z5572,Z1418,Z1418⟩,⟨Z2279,(R Z7709 u40 40),Z2279,Z2279⟩,Z3534⟩,⟨⟨Z554,(R Z4945 u84 84),Z554,Z554⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5838,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,(R u113 Z2519 113),Z3761⟩,⟨⟨(R Z985 u84 84),Z5224,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1852,(R Z7146 u40 40),Z1852,Z1852⟩,(R Z2759 u62 62),(R Z4090 u103 103)⟩,⟨⟨Z1235,(R (R Z5390 u84 84) u103 103),Z1235,Z1235⟩,⟨Z2150,(R (R Z7458 u16 16) u80 80),Z2150,Z2150⟩,(R (R u60 Z3075 60) u64 64),(R Z4482 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z4556,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1322,Z5445,Z1322,Z1322⟩,⟨Z2209,(R (R Z7484 u16 16) u80 80),Z2209,Z2209⟩,(R u127 (R Z3261 u125 125) 127)⟩,⟨⟨(R Z351 u103 103),Z4832,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨(R (R Z1461 u84 84) u124 124),Z5633,(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,(R (R (R u109 (R Z2328 u77 77) 109) u110 110) u125 125),Z3616⟩,⟨⟨(R u74 Z606 74),Z4980,(R u74 Z606 74),(R u74 Z606 74)⟩,⟨Z1736,(R (R Z6786 u16 16) u80 80),Z1736,Z1736⟩,(R u49 Z2576 49),Z3860⟩,⟨⟨(R u93 Z1082 93),Z5261,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u45 Z1885 45),(R (R Z7398 u16 16) u80 80),(R u45 Z1885 45),(R u45 Z1885 45)⟩,(R (R u56 (R (R Z2865 u24 24) u40 40) 56) u64 64),Z4211⟩⟩,⟨⟨⟨Z139,Z4655,Z139,Z139⟩,⟨Z1365,(R Z5482 u103 103),Z1365,Z1365⟩,⟨Z2239,(R Z7567 u24 24),Z2239,Z2239⟩,Z3351⟩,⟨⟨(R u78 (R u74 Z486 74) 78),Z4870,(R u78 (R u74 Z486 74) 78),(R u78 (R u74 Z486 74) 78)⟩,⟨(R u93 Z1489 93),Z5688,(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u127 (R u109 Z2424 109) 127),Z3672⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5006,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1799,(R Z6818 u24 24),Z1799,Z1799⟩,(R u113 Z2616 113),Z4005⟩,⟨⟨(R u70 Z1140 70),(R Z5318 u84 84),(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨(R u70 Z1969 70),(R (R (R Z7424 u16 16) u24 24) u80 80),(R u70 Z1969 70),(R u70 Z1969 70)⟩,(R u126 Z2979 126),(R (R Z4284 u84 84) u103 103)⟩⟩,⟨⟨⟨(R (R Z193 u66 66) u84 84),Z4771,(R (R Z193 u66 66) u84 84),(R (R Z193 u66 66) u84 84)⟩,⟨Z1404,(R Z5534 u103 103),Z1404,Z1404⟩,⟨(R u60 Z2258 60),(R Z7653 u24 24),(R u60 Z2258 60),(R u60 Z2258 60)⟩,Z3488⟩,⟨⟨Z529,(R Z4929 u103 103),Z529,Z529⟩,⟨(R u93 Z1582 93),(R Z5761 u103 103),(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u113 Z2507 113),Z3724⟩,⟨⟨(R (R Z932 u66 66) u84 84),(R Z5197 u84 84),(R (R Z932 u66 66) u84 84),(R (R Z932 u66 66) u84 84)⟩,⟨Z1833,Z6872,Z1833,Z1833⟩,(R u113 Z2713 113),Z4066⟩,⟨⟨Z1180,(R Z5363 u84 84),Z1180,Z1180⟩,⟨(R (R Z2081 u103 103) u120 120),(R (R Z7441 u16 16) u80 80),(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,(R Z3049 u124 124),(R Z4392 u103 103)⟩⟩,⟨⟨⟨Z300,Z4801,Z300,Z300⟩,⟨(R u60 Z1422 60),(R Z5590 u103 103),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R Z2291 u124 124),Z7734,(R Z2291 u124 124),(R Z2291 u124 124)⟩,Z3543⟩,⟨⟨Z558,Z4954,Z558,Z558⟩,⟨Z1650,(R (R Z6315 u16 16) u80 80),Z1650,Z1650⟩,(R u49 Z2525 49),Z3765⟩,⟨⟨Z993,Z5235,Z993,Z993⟩,⟨Z1856,(R (R (R Z7295 u16 16) u24 24) u80 80),Z1856,Z1856⟩,(R u126 Z2777 126),Z4099⟩,⟨⟨(R Z1251 u120 120),(R Z5398 u84 84),(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R Z2160 u10 10),(R (R (R Z7462 u16 16) u40 40) u80 80),(R Z2160 u10 10),(R Z2160 u10 10)⟩,(R u45 (R u29 Z3125 29) 45),Z4494⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21091 ok21091)
