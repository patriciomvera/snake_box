import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s27471 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375485) (lf 57349) (lf 57349)) (node (lf 6510092305) (lf 738675560167014408) (lf 6510092305) (lf 6510092305)) (node (lf 1925323) (lf 1107960283043332104) (lf 1925323) (lf 1925323)) (node (lf 62129856946281) (lf 1098968476817080356) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10268778629) (lf 8265006115321614434320) (lf 10268778629) (lf 10268778629)) (node (lf 91277957943849737030778894) (lf 1130504671472320532) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 119311441748119) (lf 6125057700878335901710) (lf 119311441748119) (lf 119311441748119)) (node (lf 7986815033) (lf 1099008059235991600) (lf 7986815033) (lf 7986815033))) (node (node (lf 1140957193) (lf 7527082315773431414812) (lf 1140957193) (lf 1140957193)) (node (lf 65424633159703) (lf 135250333057072) (lf 65424633159703) (lf 65424633159703)) (node (lf 1135030266232406172) (lf 1107966880112836628) (lf 1135030266232406172) (lf 1135030266232406172)) (node (lf 3547567) (lf 140753058463824) (lf 3547567) (lf 3547567))) (node (node (lf 7896026202252887867526) (lf 131956428636256) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 4094074909) (lf 1130538761970434152) (lf 4094074909) (lf 4094074909)) (node (lf 16577798375) (lf 9076626829067826954262) (lf 16577798375) (lf 16577798375)) (lf 3178821))) (node (node (node (lf 4630585349) (lf 83572547584016) (lf 4630585349) (lf 4630585349)) (node (lf 1026919682631049348) (lf 1130534357481406472) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 130305886822541) (lf 8559955859918876213260) (lf 130305886822541) (lf 130305886822541)) (node (lf 132507124990184) (lf 8707908128071660404772) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 81000834017453136398098436) (lf 112160387203096) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 35737416605713) (lf 85222218055702) (lf 35737416605713) (lf 35737416605713)) (node (lf 794713) (lf 1107963581577953294) (lf 794713) (lf 794713)) (node (lf 2072701) (lf 1044936275599687736) (lf 2072701) (lf 2072701))) (node (node (lf 9731932296) (lf 1966192) (lf 9731932296) (lf 9731932296)) (node (lf 9076626847213796245654) (lf 138001863278660) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 141302345474265) (lf 1044916484390387732) (lf 141302345474265) (lf 141302345474265)) (node (lf 3227927) (lf 9076861061328427384936) (lf 3227927) (lf 3227927))) (node (node (lf 5972893717) (lf 105565330604086) (lf 5972893717) (lf 5972893717)) (node (lf 4362592303) (lf 7969633025762309292040) (lf 4362592303) (lf 4362592303)) (node (lf 16040943787) (lf 1153040261929697302) (lf 16040943787) (lf 16040943787)) (lf 3211601))) (node (node (node (lf 13221798021) (lf 100065222246416) (lf 13221798021) (lf 13221798021)) (node (lf 11745452171) (lf 828747552983023628) (lf 11745452171) (lf 11745452171)) (node (lf 62128917192781) (lf 140746883989516) (lf 62128917192781) (lf 62128917192781)) (node (lf 958517) (lf 1153040263003439142) (lf 958517) (lf 958517))) (node (node (lf 112711552966797) (lf 7084324427007554584600) (lf 112711552966797) (lf 112711552966797)) (node (lf 1482805) (lf 1130504672680280102) (lf 1482805) (lf 1482805)) (node (lf 1827037) (lf 9003056021156922195982) (lf 1827037) (lf 1827037)) (node (lf 141304358953199) (lf 9076897063737167347768) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 83417800140907063963435012) (lf 112161863598126) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 864792845495992472) (lf 138004547862598) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1876069) (lf 1153055654958497812) (lf 1876069) (lf 1876069)) (lf 3162407)) (node (node (lf 119309428007061) (lf 139654083887216) (lf 119309428007061) (lf 119309428007061)) (node (lf 141300197728441) (lf 7969669054559328321544) (lf 141300197728441) (lf 141300197728441)) (node (lf 139104396091597) (lf 8781397866791225835556) (lf 139104396091597) (lf 139104396091597)) (lf 3375457))) (node (node (node (lf 10134610055) (lf 139647641436176) (lf 10134610055) (lf 10134610055)) (node (lf 130304812884133) (lf 1107970729880502284) (lf 130304812884133) (lf 130304812884133)) (node (lf 7852466245) (lf 140746884251660) (lf 7852466245) (lf 7852466245)) (node (lf 69826975260727) (lf 17180442672) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 9731956871) (lf 100066027552796) (lf 9731956871) (lf 9731956871)) (node (lf 101716973625493) (lf 138001057775664) (lf 101716973625493) (lf 101716973625493)) (node (lf 794717) (lf 738671705970737172) (lf 794717) (lf 794717)) (node (lf 141304224555201) (lf 127550328799302) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 47832446984199) (lf 138550679928886) (lf 47832446984199) (lf 47832446984199)) (node (lf 1548443) (lf 135250333057104) (lf 1548443) (lf 1548443)) (node (lf 15906676901) (lf 82468070096918) (lf 15906676901) (lf 15906676901)) (lf 3391797)) (node (node (lf 85837127663780156267462668) (lf 9371864822732938641460) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 179227241013254) (lf 1107960283043069960) (lf 179227241013254) (lf 179227241013254)) (node (lf 13503584177088541540398) (lf 8560118002699601379364) (lf 13503584177088541540398) (lf 13503584177088541540398)) (lf 3285391)))) (node (node (node (node (lf 155659) (lf 3473789) (lf 155659) (lf 155659)) (node (lf 1351717) (lf 137997836484616) (lf 1351717) (lf 1351717)) (node (lf 44535388921925) (lf 8707908112678497615880) (lf 44535388921925) (lf 44535388921925)) (node (lf 62129856913457) (lf 1044925280483409956) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 9597722763) (lf 9298077826646756917264) (lf 9597722763) (lf 9597722763)) (node (lf 131404458746023) (lf 85222083919892) (lf 131404458746023) (lf 131404458746023)) (node (lf 1108007568621101266) (lf 738668408912248846) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 7852466233) (lf 1108016358136594480) (lf 7852466233) (lf 7852466233))) (node (node (lf 5435957261) (lf 9298077833243826683932) (lf 5435957261) (lf 5435957261)) (node (lf 105015777091751) (lf 138001057890360) (lf 105015777091751) (lf 105015777091751)) (node (lf 8523604055) (lf 7969822183543728963604) (lf 8523604055) (lf 8523604055)) (node (lf 3260681) (lf 140753326932048) (lf 3260681) (lf 3260681))) (node (node (lf 1677910037) (lf 95669054717996) (lf 1677910037) (lf 1677910037)) (node (lf 8389107741) (lf 1130537662727225452) (lf 8389107741) (lf 8389107741)) (node (lf 16577781927) (lf 9076680872263355498518) (lf 16577781927) (lf 16577781927)) (lf 3342661))) (node (node (node (lf 2483200005) (lf 7895891089861657165840) (lf 2483200005) (lf 2483200005)) (node (lf 10847144912193109417990) (lf 1107970729612066824) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1062962225558880396) (lf 7969669056758351577100) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1990771) (lf 1153049058962374692) (lf 1990771) (lf 1990771))) (node (node (lf 95118293049483) (lf 138548666662936) (lf 95118293049483) (lf 95118293049483)) (node (lf 11216124826914795126800) (lf 1130537656955863062) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 15101272279) (lf 8560117990604973473806) (lf 15101272279) (lf 15101272279)) (node (lf 14020088513050138345532) (lf 1107986671322398776) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 12013707411) (lf 98967589650476) (lf 12013707411) (lf 12013707411)) (node (lf 3825655861) (lf 1130533261996294212) (lf 3825655861) (lf 3825655861)) (node (lf 140752589668568) (lf 140747421122580) (lf 140752589668568) (lf 140752589668568)) (node (lf 3391773) (lf 9076897092324469669996) (lf 3391773) (lf 3391773))) (node (node (lf 3825410057) (lf 112163071557696) (lf 3825410057) (lf 3825410057)) (node (lf 8523341871) (lf 666607514862911496) (lf 8523341871) (lf 8523341871)) (node (lf 68727060930667) (lf 1153049058022850582) (lf 68727060930667) (lf 68727060930667)) (lf 3391829))) (node (node (node (lf 1543577607) (lf 131951059927056) (lf 1543577607) (lf 1543577607)) (node (lf 1417261) (lf 85221546967052) (lf 1417261) (lf 1417261)) (node (lf 1513271053890756684) (lf 8560117989505461846028) (lf 1513271053890756684) (lf 1513271053890756684)) (node (lf 138554908754148) (lf 1062950674377408560) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 7527046286980976582794) (lf 9371756720948718764056) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 64325255864341) (lf 137999849930790) (lf 64325255864341) (lf 64325255864341)) (node (lf 1810587) (lf 675621311187435540) (lf 1810587) (lf 1810587)) (node (lf 9445881521099734106302) (lf 972885277557784644) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 86321931657349) (lf 100067638165556) (lf 86321931657349) (lf 86321931657349)) (node (lf 516157) (lf 135250333057094) (lf 516157) (lf 516157)) (node (lf 7047258149) (lf 738672806958759958) (lf 7047258149) (lf 7047258149)) (lf 3375405)) (node (node (lf 972878684850667668) (lf 7896026213243641315372) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 140750441922748) (lf 9076473698983914684424) (lf 140750441922748) (lf 140750441922748)) (node (lf 139104127590573) (lf 90165322580004) (lf 139104127590573) (lf 139104127590573)) (lf 3490145))) (node (node (node (lf 1122313) (lf 8855211853688846254096) (lf 1122313) (lf 1122313)) (node (lf 1062952877763674276) (lf 738675560569667598) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 12544308438262711205956) (lf 9003056020057410568204) (lf 12544308438262711205956) (lf 12544308438262711205956)) (node (lf 140204310323415) (lf 130849266335792) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 783705509597364358) (lf 123155772080156) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 134702322458773) (lf 16844898352) (lf 134702322458773) (lf 134702322458773)) (node (lf 761933) (lf 8560027921910960783380) (lf 761933) (lf 761933)) (node (lf 1157564759124213952) (lf 135247849717830) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 10256777044238889312262) (lf 123158187999296) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 1564827) (lf 1044953869060997208) (lf 1564827) (lf 1564827)) (node (lf 9003074085041038983332) (lf 1062931982679670806) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3359031)) (node (node (lf 990895282651873428) (lf 9372026953419035902006) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 14564237449) (lf 7969822176946659196936) (lf 14564237449) (lf 14564237449)) (node (lf 140203907735783) (lf 882795691616272420) (lf 140203907735783) (lf 140203907735783)) (lf 3408241)))) (node (node (node (node (lf 1138823) (lf 3383707) (lf 1138823) (lf 1138823)) (node (lf 1315106070263537668) (lf 137997836664840) (lf 1315106070263537668) (lf 1315106070263537668)) (node (lf 59928820162573) (lf 1153051256106614792) (lf 59928820162573) (lf 59928820162573)) (node (lf 62129722499121) (lf 1107975676206120996) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 7453250302387237781643) (lf 85772107743256) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1071961176664260774) (lf 1130531059751780372) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1108007568553951382) (lf 8707601871202370748430) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1693418338057388088) (lf 1153029269094957112) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 44533509398537) (lf 1409068) (lf 44533509398537) (lf 44533509398537)) (node (lf 135802102669463) (lf 1044936279022436408) (lf 135802102669463) (lf 135802102669463)) (node (lf 1827031) (lf 882786896194338836) (lf 1827031) (lf 1827031)) (node (lf 3326221) (lf 9076843038133824847960) (lf 3326221) (lf 3326221))) (node (node (lf 1677910025) (lf 123156845821996) (lf 1677910025) (lf 1677910025)) (node (lf 16980123837) (lf 1130538762775740532) (lf 16980123837) (lf 16980123837)) (node (lf 16175145191) (lf 140747555258390) (lf 16175145191) (lf 16175145191)) (lf 3260743))) (node (node (node (lf 10000343173) (lf 7084252365015470014480) (lf 10000343173) (lf 10000343173)) (node (lf 126455515504774) (lf 698139315498287116) (lf 126455515504774) (lf 126455515504774)) (node (lf 16040681615) (lf 7969732107153134878732) (lf 16040681615) (lf 16040681615)) (node (lf 16443662515) (lf 9076680881059448520742) (lf 16443662515) (lf 16443662515))) (node (node (lf 95117487743109) (lf 100065759117336) (lf 95117487743109) (lf 95117487743109)) (node (lf 3691421747) (lf 90170356006948) (lf 3691421747) (lf 3691421747)) (node (lf 123159866687640) (lf 78070694854670) (lf 123159866687640) (lf 123159866687640)) (node (lf 9445872513900345131196) (lf 9076770962947600744504) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 14161436819) (lf 117659287601196) (lf 14161436819) (lf 14161436819)) (node (lf 3825639449) (lf 1130538759554515012) (lf 3825639449) (lf 3825639449)) (node (lf 1594336947366314084) (lf 1153040261795479572) (lf 1594336947366314084) (lf 1594336947366314084)) (lf 3211553)) (node (node (lf 84628054252196339615170568) (lf 117661435084876) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 12819292335) (lf 8707529810309797806088) (lf 12819292335) (lf 12819292335)) (node (lf 68727060930605) (lf 1153052356557783062) (lf 68727060930605) (lf 68727060930605)) (lf 3539285))) (node (node (node (lf 2617368583) (lf 98965710602256) (lf 2617368583) (lf 2617368583)) (node (lf 59926403915789) (lf 1044920335097200652) (lf 59926403915789) (lf 59926403915789)) (node (lf 1513271053890756624) (lf 882782497476739084) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 1135041812513980596) (lf 1044942872669356080) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 9961448974183116652550) (lf 7896071238244798824472) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 101716973740197) (lf 1130531060959739942) (lf 101716973740197) (lf 101716973740197)) (node (lf 1826971) (lf 675621313334919188) (lf 1826971) (lf 1826971)) (node (lf 141304359002353) (lf 1153040265016705092) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 6641530511650192507012) (lf 123157382692916) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 516139) (lf 118757658394704) (lf 516139) (lf 516139)) (node (lf 7852564517) (lf 8781388851895389683734) (lf 7852564517) (lf 7852564517)) (lf 3506477)) (node (node (lf 221203) (lf 8855355984270085161004) (lf 221203) (lf 221203)) (node (lf 5167947781) (lf 747672310303211528) (lf 5167947781) (lf 5167947781)) (node (lf 8855504637150434525356) (lf 1071946878650023972) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3178857))) (node (node (node (lf 1188963496369373188) (lf 7084333429808762830864) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 1433647) (lf 85221681184782) (lf 1433647) (lf 1433647)) (node (lf 12544308438262711091220) (lf 1153051256375050252) (lf 12544308438262711091220) (lf 12544308438262711091220)) (node (lf 1144050111280234678) (lf 1098997064119550000) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 26939175854093) (lf 94568469331996) (lf 26939175854093) (lf 26939175854093)) (node (lf 9002839869819446395028) (lf 138003205521456) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 6241755165) (lf 828743699055116308) (lf 6241755165) (lf 6241755165)) (node (lf 3219847) (lf 1108015258624950342) (lf 3219847) (lf 3219847))) (node (node (lf 100615582834823) (lf 117661435084876) (lf 100615582834823) (lf 100615582834823)) (node (lf 2056371) (lf 1130533263338471512) (lf 2056371) (lf 2056371)) (node (lf 7047274567) (lf 7231952421693516349462) (lf 7047274567) (lf 7047274567)) (lf 3391803)) (node (node (lf 4362313753) (lf 9372081002112122585152) (lf 4362313753) (lf 4362313753)) (node (lf 14497120392) (lf 1153022668803866632) (lf 14497120392) (lf 14497120392)) (node (lf 140203907735727) (lf 8781532974780047196196) (lf 140203907735727) (lf 140203907735727)) (lf 3252619)))) (node (node (node (node (lf 1089541) (lf 3506559) (lf 1089541) (lf 1089541)) (node (lf 98967590576260) (lf 1044920334828765192) (lf 98967590576260) (lf 98967590576260)) (node (lf 130305886871749) (lf 666609713886167052) (lf 130305886871749) (lf 130305886871749)) (node (lf 141303419363565) (lf 8781623046772594769956) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 42334217707533) (lf 95667712540696) (lf 42334217707533) (lf 42334217707533)) (node (lf 62125695688749) (lf 1098963531162615828) (lf 62125695688749) (lf 62125695688749)) (node (lf 5973401625) (lf 1153011674090078222) (lf 5973401625) (lf 5973401625)) (node (lf 2072827) (lf 1098979471933358136) (lf 2072827) (lf 2072827))) (node (node (lf 79724123619464) (lf 1572928) (lf 79724123619464) (lf 79724123619464)) (node (lf 135801968320663) (lf 1130537659237564472) (lf 135801968320663) (lf 135801968320663)) (node (lf 6510338129) (lf 81369229738004) (lf 6510338129) (lf 6510338129)) (node (lf 3326223) (lf 1153055659521900632) (lf 3326223) (lf 3326223))) (node (node (lf 48929945346057) (lf 105565196386356) (lf 48929945346057) (lf 48929945346057)) (node (lf 12684992669) (lf 6789032397843495747592) (lf 12684992669) (lf 12684992669)) (node (lf 7449976939) (lf 1107967979624726550) (lf 7449976939) (lf 7449976939)) (lf 3457357))) (node (node (node (lf 11074117765) (lf 1179664) (lf 11074117765) (lf 11074117765)) (node (lf 3154485291) (lf 747682759690207244) (lf 3154485291) (lf 3154485291)) (node (lf 15973564558) (lf 882782497342357516) (lf 15973564558) (lf 15973564558)) (node (lf 9224480056519836713138) (lf 972868784883367974) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 112711552868493) (lf 123155503644696) (lf 112711552868493) (lf 112711552868493)) (node (lf 12282388627) (lf 1062939682415673380) (lf 12282388627) (lf 12282388627)) (node (lf 680011) (lf 8560262105793049591822) (lf 680011) (lf 680011)) (node (lf 2089087) (lf 9003056044246666379320) (lf 2089087) (lf 2089087))) (node (node (lf 1946361877) (lf 139649520484396) (lf 1946361877) (lf 1946361877)) (node (lf 101717107974297) (lf 16844980294) (lf 101717107974297) (lf 101717107974297)) (node (lf 1925351) (lf 9003074038853966594068) (lf 1925351) (lf 1925351)) (lf 3195173)) (node (node (lf 119307280507017) (lf 139651667968076) (lf 119307280507017) (lf 119307280507017)) (node (lf 1581121) (lf 675614714117668872) (lf 1581121) (lf 1581121)) (node (lf 139104396091627) (lf 747687703466000420) (lf 139104396091627) (lf 139104396091627)) (lf 3359067))) (node (node (node (lf 4765048839) (lf 117657408552976) (lf 4765048839) (lf 4765048839)) (node (lf 95119232770189) (lf 1071941932861472780) (lf 95119232770189) (lf 95119232770189)) (node (lf 16309215443) (lf 140746884169740) (lf 16309215443) (lf 16309215443)) (node (lf 8523800663) (lf 5369282608) (lf 8523800663) (lf 8523800663))) (node (node (lf 1215997189231337478) (lf 1277980) (lf 1215997189231337478) (lf 1215997189231337478)) (node (lf 134702322573461) (lf 1130534359494672422) (lf 134702322573461) (lf 134702322573461)) (node (lf 2056395) (lf 9002686729286012026900) (lf 2056395) (lf 2056395)) (node (lf 141304358904001) (lf 9076861041537218084932) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 810733704834072708) (lf 105565330604086) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 94905178124558540946620442) (lf 129752774836304) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 15638241477) (lf 747680006213517334) (lf 15638241477) (lf 15638241477)) (lf 3211569)) (node (node (lf 1286173) (lf 8855301942174068244526) (lf 1286173) (lf 1286173)) (node (lf 15369543813) (lf 972852292208689160) (lf 15369543813) (lf 15369543813)) (node (lf 1957999) (lf 7231952429390097743908) (lf 1957999) (lf 1957999)) (lf 3342697))) (node (node (node (lf 9731907719) (lf 7084360451406527102992) (lf 9731907719) (lf 9731907719)) (node (lf 61026049810471) (lf 698140415546802196) (lf 61026049810471) (lf 61026049810471)) (node (lf 65426915254295) (lf 9002677718788222386190) (lf 65426915254295) (lf 65426915254295)) (node (lf 7986913385) (lf 1071984262045827120) (lf 7986913385) (lf 7986913385))) (node (node (lf 44531361898505) (lf 131951865233436) (lf 44531361898505) (lf 44531361898505)) (node (lf 31339772796951) (lf 138004547862576) (lf 31339772796951) (lf 31339772796951)) (node (lf 15101304989) (lf 1044916484390125588) (lf 15101304989) (lf 15101304989)) (node (lf 3416479) (lf 140751984590928) (lf 3416479) (lf 3416479))) (node (node (lf 118209782145159) (lf 139651667968076) (lf 118209782145159) (lf 118209782145159)) (node (lf 4362575925) (lf 1130533264412213352) (lf 4362575925) (lf 4362575925)) (node (lf 7986798663) (lf 8560117995003019984918) (lf 7986798663) (lf 7986798663)) (lf 3375425)) (node (node (lf 6510092317) (lf 698136016694919176) (lf 6510092317) (lf 6510092317)) (node (lf 127557845942408) (lf 972852292208951304) (lf 127557845942408) (lf 127557845942408)) (node (lf 16040911023) (lf 90165322760228) (lf 16040911023) (lf 16040911023)) (lf 3449251))))) (node (node (node (node (node (lf 90117) (lf 3391869) (lf 90117) (lf 90117)) (node (lf 1297071878934036496) (lf 747682759421771784) (lf 1297071878934036496) (lf 1297071878934036496)) (node (lf 1663115) (lf 140746615816200) (lf 1663115) (lf 1663115)) (node (lf 62129856946257) (lf 1107975676206039076) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10268844169) (lf 8855301925681393827856) (lf 10268844169) (lf 10268844169)) (node (lf 96218744414351) (lf 882790749048438804) (lf 96218744414351) (lf 96218744414351)) (node (lf 122610110881943) (lf 738668407435853838) (lf 122610110881943) (lf 122610110881943)) (node (lf 7986683961) (lf 1108015258624950320) (lf 7986683961) (lf 7986683961))) (node (node (lf 26939175837705) (lf 7896026204447548293148) (lf 26939175837705) (lf 26939175837705)) (node (lf 93694038668630720082395158) (lf 138005219033136) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1826911) (lf 140747420860436) (lf 1826911) (lf 1826911)) (node (lf 3178761) (lf 1071986461069115472) (lf 3178761) (lf 3178761))) (node (node (lf 963870386017198214) (lf 138554572243056) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 8389107765) (lf 1130534364192292972) (lf 8389107765) (lf 8389107765)) (node (lf 15638257831) (lf 1153022669743390742) (lf 15638257831) (lf 15638257831)) (lf 3195205))) (node (node (node (lf 1409392645) (lf 6346364587667236257808) (lf 1409392645) (lf 1409392645)) (node (lf 1368103) (lf 1098953083653939208) (lf 1368103) (lf 1368103)) (node (lf 130306960629901) (lf 9002677717688710758412) (lf 130306960629901) (lf 130306960629901)) (node (lf 140753663541484) (lf 8781695104366632828964) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 86321394720907) (lf 117657945423896) (lf 86321394720907) (lf 86321394720907)) (node (lf 62126769446957) (lf 137998776188950) (lf 62126769446957) (lf 62126769446957)) (node (lf 6510288921) (lf 140747018207246) (lf 6510288921) (lf 6510288921)) (node (lf 14020088513050675347548) (lf 1062950674377605176) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1204243) (lf 2064508) (lf 1204243) (lf 1204243)) (node (lf 9076653869361651826838) (lf 1044942876092203076) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123709958095064) (lf 1062930883168305172) (lf 123709958095064) (lf 123709958095064)) (node (lf 3277079) (lf 1153051262549065832) (lf 3277079) (lf 3277079))) (node (node (lf 31337759285257) (lf 112162400469046) (lf 31337759285257) (lf 31337759285257)) (node (lf 8523358271) (lf 1152999579059339272) (lf 8523358271) (lf 8523358271)) (node (lf 15772246187) (lf 8707908120375079010326) (lf 15772246187) (lf 15772246187)) (lf 3244369))) (node (node (node (lf 7231862348606289805445) (lf 105562780467216) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 15772016811) (lf 1130504670935449612) (lf 15772016811) (lf 15772016811)) (node (lf 53331750395921) (lf 7231952416195958210572) (lf 53331750395921) (lf 53331750395921)) (node (lf 8389566517) (lf 9076861025044543668262) (lf 8389566517) (lf 8389566517))) (node (node (lf 6346382602072256233604) (lf 8855211858086892765208) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 31339638579237) (lf 882796796832153638) (lf 31339638579237) (lf 31339638579237)) (node (lf 1810643) (lf 9076842997451894620174) (lf 1810643) (lf 1810643)) (node (lf 141304358887647) (lf 107757508804676) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 86321931657363) (lf 131953073193006) (lf 86321931657363) (lf 86321931657363)) (node (lf 101717040857240) (lf 130852286480454) (lf 101717040857240) (lf 101717040857240)) (node (lf 7315726437) (lf 6125057705276382412822) (lf 7315726437) (lf 7315726437)) (lf 3211559)) (node (node (lf 119309428007049) (lf 139654889193596) (lf 119309428007049) (lf 119309428007049)) (node (lf 106115624304824) (lf 8707538817509052563464) (lf 106115624304824) (lf 106115624304824)) (node (lf 139104396091565) (lf 828752495148138532) (lf 139104396091565) (lf 139104396091565)) (lf 3408225))) (node (node (node (lf 11208351879) (lf 6420241635954756255760) (lf 11208351879) (lf 11208351879)) (node (lf 130303739076749) (lf 1130538755796418572) (lf 130303739076749) (lf 130303739076749)) (node (lf 5973254165) (lf 8560262104693537964044) (lf 5973254165) (lf 5973254165)) (node (lf 65428660084791) (lf 118753162035248) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 11745239183) (lf 105563585773596) (lf 11745239183) (lf 11745239183)) (node (lf 134702591025317) (lf 107762541953072) (lf 134702591025317) (lf 134702591025317)) (node (lf 6510321741) (lf 738671707447132180) (lf 6510321741) (lf 6510321741)) (node (lf 141303419248833) (lf 129749620490310) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 10256632912558071889926) (lf 139650191573046) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 2056381) (lf 138005219033168) (lf 2056381) (lf 2056381)) (node (lf 16443547845) (lf 82468741185558) (lf 16443547845) (lf 16443547845)) (lf 3424565)) (node (node (lf 103914386137229) (lf 7896125297933001785398) (lf 103914386137229) (lf 103914386137229)) (node (lf 1468229559387742214) (lf 140746615554056) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 140203907735787) (lf 8707691955289546227748) (lf 140203907735787) (lf 140203907735787)) (lf 3309935)))) (node (node (node (node (lf 1106053) (lf 3506557) (lf 1106053) (lf 1106053)) (node (lf 1315079681447600132) (lf 1130504670667014152) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 59928551710789) (lf 8781713103371979554824) (lf 59928551710789) (lf 59928551710789)) (node (lf 62129856716849) (lf 1062939679261327396) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 11476770955) (lf 9371864802941729341456) (lf 11476770955) (lf 11476770955)) (node (lf 131403384938639) (lf 137998642053140) (lf 131403384938639) (lf 131403384938639)) (node (lf 999917878962176150) (lf 738668409583337486) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 7047159865) (lf 882806687403638840) (lf 7047159865) (lf 7047159865))) (node (node (lf 44533509398541) (lf 9371864809538799108124) (lf 44533509398541) (lf 44533509398541)) (node (lf 105015777091735) (lf 101160438923291) (lf 105015777091735) (lf 105015777091735)) (node (lf 15101321431) (lf 8707691946493453205524) (lf 15101321431) (lf 15101321431)) (node (lf 3293449) (lf 1108016358136594512) (lf 3293449) (lf 3293449))) (node (node (lf 13745439023113) (lf 105564659515436) (lf 13745439023113) (lf 13745439023113)) (node (lf 12953559221) (lf 1108015261108060268) (lf 12953559221) (lf 12953559221)) (node (lf 1108016365787996326) (lf 1153029266813255702) (lf 1108016365787996326) (lf 1108016365787996326)) (lf 3162439))) (node (node (node (lf 4630683653) (lf 8855121781696298680336) (lf 4630683653) (lf 4630683653)) (node (lf 100617059360903) (lf 1130538755527983112) (lf 100617059360903) (lf 100617059360903)) (node (lf 1062970472097464460) (lf 1153003977374351372) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 7986913395) (lf 9076861023945032040484) (lf 7986913395) (lf 7986913395))) (node (node (lf 112710479093899) (lf 139648178307096) (lf 112710479093899) (lf 112710479093899)) (node (lf 11216124835161333678096) (lf 90170355744804) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 123709622509721) (lf 8707691943194918322190) (lf 123709622509721) (lf 123709622509721)) (node (lf 114852565098911132447113276) (lf 140749837041720) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 14161191059) (lf 100067101294636) (lf 14161191059) (lf 14161191059)) (node (lf 4362543159) (lf 1130534361507938372) (lf 4362543159) (lf 4362543159)) (node (lf 140752589652184) (lf 8560262109091584475156) (lf 140752589652184) (lf 140752589652184)) (node (lf 3440925) (lf 1153056760375722092) (lf 3440925) (lf 3440925))) (node (node (lf 5972893705) (lf 117660629778496) (lf 5972893705) (lf 5972893705)) (node (lf 12953575607) (lf 6789068426640514777096) (lf 12953575607) (lf 12953575607)) (node (lf 62129722712141) (lf 9003074039953478221846) (lf 62129722712141) (lf 62129722712141)) (lf 3424597))) (node (node (node (lf 2617319431) (lf 138548129792016) (lf 2617319431) (lf 2617319431)) (node (lf 26941055082509) (lf 137998105100300) (lf 26941055082509) (lf 26941055082509)) (node (lf 1513262256791060496) (lf 8707691942095406694412) (lf 1513262256791060496) (lf 1513262256791060496)) (node (lf 1135041812513980596) (lf 1071957873766367280) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 7527046286980775231620) (lf 7084369463003828371480) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 64324987297813) (lf 91269867634726) (lf 64324987297813) (lf 64324987297813)) (node (lf 1827027) (lf 6789077440436839301140) (lf 1827027) (lf 1827027)) (node (lf 9445881521099733975230) (lf 1098986069003206724) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 99516339658901) (lf 105565196386356) (lf 99516339658901) (lf 99516339658901)) (node (lf 499755) (lf 138005219033158) (lf 499755) (lf 499755)) (node (lf 7315693637) (lf 738672807629848598) (lf 7315693637) (lf 7315693637)) (lf 3391789)) (node (node (lf 972878684850667656) (lf 9371765739143089799212) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 140750441922744) (lf 1153003977105915912) (lf 140750441922744) (lf 140750441922744)) (node (lf 139104127393965) (lf 972867685371478052) (lf 139104127393965) (lf 139104127393965)) (lf 3514795))) (node (node (node (lf 9739988966106397196292) (lf 9297933711458680799248) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1062944631225090188) (lf 1130493675953225742) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 12544200349672228290580) (lf 1153049057351761932) (lf 12544200349672228290580) (lf 12544200349672228290580)) (node (lf 140204310192311) (lf 134148203872304) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1187857) (lf 131951865233436) (lf 1187857) (lf 1187857)) (node (lf 6936804533563976614036) (lf 10402529328) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1024093) (lf 9002749779680795328532) (lf 1024093) (lf 1024093)) (node (lf 1157564758318907584) (lf 17180524614) (lf 1157564758318907584) (lf 1157564758318907584))) (node (node (lf 10256777044238822162438) (lf 131954281152576) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 2056383) (lf 1130531064315183192) (lf 2056383) (lf 2056383)) (node (lf 1892455) (lf 1071939182068629526) (lf 1892455) (lf 1892455)) (lf 3211577)) (node (node (lf 990895282651873420) (lf 9372080996614564446262) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 15637979273) (lf 8707691939896383438856) (lf 15637979273) (lf 15637979273)) (node (lf 16175194343) (lf 882795692287361060) (lf 16175194343) (lf 16175194343)) (lf 3457393)))) (node (node (node (node (lf 1204359) (lf 3408255) (lf 1204359) (lf 1204359)) (node (lf 10773348927599370608644) (lf 85221278613512) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 59928551661581) (lf 639588116121894924) (lf 59928551661581) (lf 59928551661581)) (node (lf 62129454063665) (lf 140748494864420) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1155085) (lf 7084252369413516525592) (lf 1155085) (lf 1155085)) (node (lf 1071961176664260750) (lf 1062934734143586324) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1777753) (lf 8781388847497343172622) (lf 1777753) (lf 1777753)) (node (lf 1693417238545760312) (lf 101160439038008) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 5436219409) (lf 1425454) (lf 5436219409) (lf 5436219409)) (node (lf 135801968418983) (lf 1130531062167699512) (lf 135801968418983) (lf 135801968418983)) (node (lf 17114587351) (lf 7969876226739257507860) (lf 17114587351) (lf 17114587351)) (node (lf 3162383) (lf 9003074076237361938520) (lf 3162383) (lf 3162383))) (node (node (lf 3825410071) (lf 131952938975276) (lf 3825410071) (lf 3825410071)) (node (lf 12685058221) (lf 140753863868443) (lf 12685058221) (lf 12685058221)) (node (lf 16175145189) (lf 972859988790345750) (lf 16175145189) (lf 16175145189)) (lf 3293511))) (node (node (node (lf 11074084997) (lf 8855139796094808195088) (lf 11074084997) (lf 11074084997)) (node (lf 126456052375686) (lf 1130484879725854732) (lf 126456052375686) (lf 126456052375686)) (node (lf 16040845455) (lf 1153011673955860492) (lf 16040845455) (lf 16040845455)) (node (lf 16577880275) (lf 1153029267886997542) (lf 16577880275) (lf 16577880275))) (node (node (lf 112709673787525) (lf 105563317338136) (lf 112709673787525) (lf 112709673787525)) (node (lf 12282405043) (lf 137999715794980) (lf 12282405043) (lf 12282405043)) (node (lf 761939) (lf 140747018387470) (lf 761939) (lf 761939)) (node (lf 9445872513900345000124) (lf 1153040264211398712) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 7748434236364146507923) (lf 123156845821996) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4362543129) (lf 140750642962500) (lf 4362543129) (lf 4362543129)) (node (lf 1892581) (lf 8707908119275567382548) (lf 1892581) (lf 1892581)) (lf 3244321)) (node (node (lf 84122774184073) (lf 123158993305676) (lf 84122774184073) (lf 84122774184073)) (node (lf 17114325175) (lf 9002677715489687502856) (lf 17114325175) (lf 17114325175)) (node (lf 62129722466349) (lf 9076897045045469675542) (lf 62129722466349) (lf 62129722466349)) (lf 3359063))) (node (node (node (lf 4764852231) (lf 100065222246416) (lf 4764852231) (lf 4764852231)) (node (lf 90671650296583557193433100) (lf 1130531059214909452) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 12396716473473078755344) (lf 7969876222341210996748) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 138554908639412) (lf 1071964470836232240) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 1215980696489771014) (lf 8855301930079440338968) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 101716973740181) (lf 1062940781927301158) (lf 101716973740181) (lf 101716973740181)) (node (lf 1728715) (lf 7969669061156398088212) (lf 1728715) (lf 1728715)) (node (lf 141304359002337) (lf 8781695121958818873412) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 702645114753925252) (lf 131953475846196) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 516123) (lf 138003205521488) (lf 516123) (lf 516123)) (node (lf 6778560549) (lf 9002749780780306956310) (lf 6778560549) (lf 6778560549)) (lf 3522861)) (node (node (lf 1286299) (lf 9298077842039919706156) (lf 1286299) (lf 1286299)) (node (lf 1459221259950268420) (lf 828737101985349640) (lf 1459221259950268420) (lf 1459221259950268420)) (node (lf 9298240007368015970476) (lf 1098968476816900132) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3211625))) (node (node (node (lf 1188963496839159814) (lf 8855220860888101011472) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 26941189316623) (lf 137998239318030) (lf 26941189316623) (lf 26941189316623)) (node (lf 1761367) (lf 1153052355886694412) (lf 1761367) (lf 1761367)) (node (lf 1112522164304265398) (lf 1108004263508508720) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 44531361898509) (lf 98966515908636) (lf 44531361898509) (lf 44531361898509)) (node (lf 9002857884217955877012) (lf 127553751547952) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 8389369885) (lf 882786895388868628) (lf 8389369885) (lf 8389369885)) (node (lf 3252619) (lf 140753998102598) (lf 3252619) (lf 3252619))) (node (node (lf 118207768879239) (lf 123158993305676) (lf 118207768879239) (lf 118207768879239)) (node (lf 1400987) (lf 1130538760896692312) (lf 1400987) (lf 1400987)) (node (lf 7047274535) (lf 828744799506333718) (lf 7047274535) (lf 7047274535)) (lf 3440955)) (node (node (lf 6509797401) (lf 9371909871923351961676) (lf 6509797401) (lf 6509797401)) (node (lf 15570862216) (lf 882780299124572168) (lf 15570862216) (lf 15570862216)) (node (lf 16175194287) (lf 9002893903664964468772) (lf 16175194287) (lf 16175194287)) (lf 3375481)))) (node (node (node (node (lf 872488965) (lf 3539327) (lf 872488965) (lf 872488965)) (node (lf 125356406571173) (lf 1130531058946473992) (lf 125356406571173) (lf 125356406571173)) (node (lf 112713566560397) (lf 7231790286609372577804) (lf 112713566560397) (lf 112713566560397)) (node (lf 141303419363561) (lf 9002983975657512042532) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 42334217805837) (lf 98966247473176) (lf 42334217805837) (lf 42334217805837)) (node (lf 35737416622097) (lf 1130537656821645332) (lf 35737416622097) (lf 35737416622097)) (node (lf 6510288983) (lf 747675608838094862) (lf 6510288983) (lf 6510288983)) (node (lf 2089211) (lf 1107986671322316856) (lf 2089211) (lf 2089211))) (node (node (lf 79724123619464) (lf 1671244) (lf 79724123619464) (lf 79724123619464)) (node (lf 7010591510958326464662) (lf 107762541969476) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510288977) (lf 1098959680724058132) (lf 6510288977) (lf 6510288977)) (node (lf 3195157) (lf 1153056759033544792) (lf 3195157) (lf 3195157))) (node (node (lf 48932092846103) (lf 112162266251316) (lf 48932092846103) (lf 48932092846103)) (node (lf 16980091053) (lf 630578719991365640) (lf 16980091053) (lf 16980091053)) (node (lf 16040960235) (lf 140747555340310) (lf 16040960235) (lf 16040960235)) (lf 3490125))) (node (node (node (lf 13221601413) (lf 94567664025616) (lf 13221601413) (lf 13221601413)) (node (lf 11745468587) (lf 1130494775330652172) (lf 11745468587) (lf 11745468587)) (node (lf 130856783528078) (lf 76971183046668) (lf 130856783528078) (lf 130856783528078)) (node (lf 2007157) (lf 1107976775717748774) (lf 2007157) (lf 2007157))) (node (node (lf 95118293049477) (lf 131951596797976) (lf 95118293049477) (lf 95118293049477)) (node (lf 16308953267) (lf 140748495478820) (lf 16308953267) (lf 16308953267)) (node (lf 679963) (lf 9002983963562884136974) (lf 679963) (lf 679963)) (node (lf 14093884496544902529118) (lf 9076843020541638803512) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 3556974613) (lf 98967723868206) (lf 3556974613) (lf 3556974613)) (node (lf 106115288719513) (lf 127553751547974) (lf 106115288719513) (lf 106115288719513)) (node (lf 1990887) (lf 9076861015148939018260) (lf 1990887) (lf 1990887)) (lf 3227941)) (node (node (lf 119309428007063) (lf 131955757547606) (lf 119309428007063) (lf 119309428007063)) (node (lf 4362543153) (lf 6789077433839769534472) (lf 4362543153) (lf 4362543153)) (node (lf 132507057873069) (lf 7969741127546529169444) (lf 132507057873069) (lf 132507057873069)) (lf 3391835))) (node (node (node (lf 9597689991) (lf 123154966773776) (lf 9597689991) (lf 9597689991)) (node (lf 130303739125925) (lf 1130534357749841932) (lf 130303739125925) (lf 130303739125925)) (node (lf 14430134419) (lf 972854491232206860) (lf 14430134419) (lf 14430134419)) (node (lf 8523800631) (lf 118753161953328) (lf 8523800631) (lf 8523800631))) (node (node (lf 96216999387275) (lf 94568469331996) (lf 96216999387275) (lf 96216999387275)) (node (lf 103916265447589) (lf 1130537658029604902) (lf 103916265447589) (lf 103916265447589)) (node (lf 1663131) (lf 9076473705580984451092) (lf 1663131) (lf 1663131)) (node (lf 141304358772929) (lf 1153051260133146692) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 810733705035423876) (lf 112162400469046) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 1564861) (lf 138004547862608) (lf 1564861) (lf 1564861)) (node (lf 15638241445) (lf 747680006884605974) (lf 15638241445) (lf 15638241445)) (lf 3244337)) (node (node (lf 1946329101) (lf 7084369478396991160372) (lf 1946329101) (lf 1946329101)) (node (lf 125358017388676) (lf 1044909887320358920) (lf 125358017388676) (lf 125358017388676)) (node (lf 69826572574767) (lf 828752496087728164) (lf 69826572574767) (lf 69826572574767)) (lf 3244397))) (node (node (node (lf 10268778631) (lf 9297969740255699828752) (lf 10268778631) (lf 10268778631)) (node (lf 61026049777679) (lf 1130494775867523092) (lf 61026049777679) (lf 61026049777679)) (node (lf 65426780905495) (lf 6051207674188580175886) (lf 65426780905495) (lf 65426780905495)) (node (lf 7986913369) (lf 1099005860212703280) (lf 7986913369) (lf 7986913369))) (node (node (lf 3288473615) (lf 138548935098396) (lf 3288473615) (lf 3288473615)) (node (lf 31339772698647) (lf 138004682096688) (lf 31339772698647) (lf 31339772698647)) (node (lf 16980353229) (lf 1062930883168043028) (lf 16980353229) (lf 16980353229)) (node (lf 3449251) (lf 1062977062656868432) (lf 3449251) (lf 3449251))) (node (node (lf 819738705199775878) (lf 131955757547606) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 4362575917) (lf 1071984265065775208) (lf 4362575917) (lf 4362575917)) (node (lf 7986798631) (lf 8707691947592964833302) (lf 7986798631) (lf 7986798631)) (lf 3408193)) (node (node (lf 4362280977) (lf 698139315229851656) (lf 4362280977) (lf 4362280977)) (node (lf 1663051) (lf 1062924286098538504) (lf 1663051) (lf 1663051)) (node (lf 17114718383) (lf 972867685371658276) (lf 17114718383) (lf 17114718383)) (lf 3506553))))) (node (node (node (node (node (lf 155653) (lf 3416479) (lf 155653) (lf 155653)) (node (lf 1297089473536000016) (lf 1130494775062216712) (lf 1297089473536000016) (lf 1297089473536000016)) (node (lf 15772246155) (lf 9076770936559321677832) (lf 15772246155) (lf 15772246155)) (node (lf 62129856946225) (lf 140748494782500) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 684626317392527492) (lf 9298023783451228373008) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 131403384971431) (lf 1130511268542185492) (lf 131403384971431) (lf 131403384971431)) (node (lf 135804250415255) (lf 6789140487533087719438) (lf 135804250415255) (lf 135804250415255)) (node (lf 7852597337) (lf 140753326932016) (lf 7852597337) (lf 7852597337))) (node (node (lf 44531361882121) (lf 9371765730346996776988) (lf 44531361882121) (lf 44531361882121)) (node (lf 101717107957927) (lf 17181138992) (lf 101717107957927) (lf 101717107957927)) (node (lf 6510338135) (lf 7231952420594004721684) (lf 6510338135) (lf 6510338135)) (node (lf 3211529) (lf 1099008059235991632) (lf 3211529) (lf 3211529))) (node (node (lf 963870385950048390) (lf 139654083887216) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4094009373) (lf 1099008059235991579) (lf 4094009373) (lf 4094009373)) (node (lf 16577847527) (lf 882787995705966614) (lf 16577847527) (lf 16577847527)) (lf 3227973))) (node (node (node (lf 2483134469) (lf 6420151563962208682000) (lf 2483134469) (lf 2483134469)) (node (lf 1324114368627269638) (lf 1098963530357309448) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 1062970472097464516) (lf 1153002877862707212) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 140753663541480) (lf 9003056033251550101540) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 95117487743115) (lf 123155503644696) (lf 95117487743115) (lf 95117487743115)) (node (lf 62125695672337) (lf 1044920335768289302) (lf 62125695672337) (lf 62125695672337)) (node (lf 729113) (lf 828740402130911246) (lf 729113) (lf 729113)) (node (lf 14020088513050675347516) (lf 1071957873766563896) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1543675923) (lf 2080894) (lf 1543675923) (lf 1543675923)) (node (lf 9076653868811560468630) (lf 1130531062973005892) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1153045214564942040) (lf 1071938082557263892) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3424537) (lf 9076897090125446414440) (lf 3424537) (lf 3424537))) (node (node (lf 48929945329673) (lf 117659958689846) (lf 48929945329673) (lf 48929945329673)) (node (lf 4228309039) (lf 5534689829625983565832) (lf 4228309039) (lf 4228309039)) (node (lf 9224444023324234301610) (lf 8781695096670051434518) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3342673))) (node (node (node (lf 1105927) (lf 112159850332176) (lf 1105927) (lf 1105927)) (node (lf 15771984011) (lf 882790748511567884) (lf 15771984011) (lf 15771984011)) (node (lf 62127843418129) (lf 828739302619283468) (lf 62127843418129) (lf 62127843418129)) (node (lf 139104664576181) (lf 101160438923312) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 7526974222789667537028) (lf 6715425574329711493144) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 31339638464533) (lf 1130511269750145062) (lf 31339638464533) (lf 31339638464533)) (node (lf 1810635) (lf 9003074035555431710734) (lf 1810635) (lf 1810635)) (node (lf 141304358887615) (lf 1107993268392083524) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 99516071190675) (lf 138550143057966) (lf 99516071190675) (lf 99516071190675)) (node (lf 105565532897432) (lf 138004682096710) (lf 105565532897432) (lf 105565532897432)) (node (lf 7852597349) (lf 738672805482364950) (lf 7852597349) (lf 7852597349)) (lf 3309863)) (node (node (lf 828746454143238280) (lf 7084333445201925619756) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1153027620231151800) (lf 8781325793804024987656) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 132507057627309) (lf 882795691481890852) (lf 132507057627309) (lf 132507057627309)) (lf 3440993))) (node (node (node (lf 11208417415) (lf 7084324422609508073488) (lf 11208417415) (lf 11208417415)) (node (lf 130304812884109) (lf 140746883817484) (lf 130304812884109) (lf 130304812884109)) (node (lf 7852466197) (lf 9002983962463372509196) (lf 7852466197) (lf 7852466197)) (node (lf 69826975031351) (lf 127550328799280) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 11745222795) (lf 112160655638556) (lf 11745222795) (lf 11745222795)) (node (lf 134702591025301) (lf 138001863180336) (lf 134702591025301) (lf 134702591025301)) (node (lf 8389402717) (lf 738671708118220820) (lf 8389402717) (lf 8389402717)) (node (lf 1157564759124345056) (lf 130849266335814) (lf 1157564759124345056) (lf 1157564759124345056))) (node (node (lf 10256777027746147745798) (lf 112163071557696) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1564851) (lf 17181925456) (lf 1564851) (lf 1564851)) (node (lf 16443547813) (lf 972859988790083606) (lf 16443547813) (lf 16443547813)) (lf 3506485)) (node (node (lf 846763051944411276) (lf 9371864823832450269238) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1468229559387742214) (lf 7231952413996934955016) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 16175194347) (lf 9002839860469435924516) (lf 16175194347) (lf 16175194347)) (lf 3342703)))) (node (node (node (node (lf 1138821) (lf 3539325) (lf 1138821) (lf 1138821)) (node (lf 1315106070263595045) (lf 882790748243132424) (lf 1315106070263595045) (lf 1315106070263595045)) (node (lf 59928820162629) (lf 9003074032256896827400) (lf 59928820162629) (lf 59928820162629)) (node (lf 62129722695761) (lf 1071946878650286116) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 13624254603) (lf 8265105194513416765456) (lf 13624254603) (lf 13624254603)) (node (lf 131404458745999) (lf 1044920335634071572) (lf 131404458745999) (lf 131404458745999)) (node (lf 1108004270019068054) (lf 7969732108252646506510) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 1693418338862825560) (lf 8707746009480191049784) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 3288473609) (lf 9371909845535072895004) (lf 3288473609) (lf 3288473609)) (node (lf 101717107859607) (lf 101165472284728) (lf 101717107859607) (lf 101717107859607)) (node (lf 1843423) (lf 9002839851673342902292) (lf 1843423) (lf 1843423)) (node (lf 3326217) (lf 140753863868496) (lf 3326217) (lf 3326217))) (node (node (lf 31337759301653) (lf 112161729380396) (lf 31337759301653) (lf 31337759301653)) (node (lf 12953559213) (lf 1130538762238869612) (lf 12953559213) (lf 12953559213)) (node (lf 1908841) (lf 82468741365782) (lf 1908841) (lf 1908841)) (lf 3211591))) (node (node (node (lf 4630814725) (lf 85771570872336) (lf 4630814725) (lf 4630814725)) (node (lf 100067236438150) (lf 140747891343368) (lf 100067236438150) (lf 100067236438150)) (node (lf 8707854107422429315212) (lf 738667307924226060) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16577896691) (lf 9076897052742051069988) (lf 16577896691) (lf 16577896691))) (node (node (lf 112711552835723) (lf 94568200896536) (lf 112711552835723) (lf 112711552835723)) (node (lf 11216124835161333661712) (lf 90170355925028) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 14564384921) (lf 9002839848374808018958) (lf 14564384921) (lf 14564384921)) (node (lf 141304224719085) (lf 8560262128882793775160) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 12013723795) (lf 105564659515436) (lf 12013723795) (lf 12013723795)) (node (lf 3825655833) (lf 1130537660042870852) (lf 3825655833) (lf 3825655833)) (node (lf 843877) (lf 8707836061681529323540) (lf 843877) (lf 843877)) (lf 3490077)) (node (node (lf 5973155865) (lf 131954281152576) (lf 5973155865) (lf 5973155865)) (node (lf 12953575599) (lf 666607517010395144) (lf 12953575599) (lf 12953575599)) (node (lf 68726792478797) (lf 9076861016248450646038) (lf 68726792478797) (lf 68726792478797)) (lf 3473749))) (node (node (node (lf 4764803079) (lf 139647641436176) (lf 4764803079) (lf 4764803079)) (node (lf 59926672416805) (lf 85221547048972) (lf 59926672416805) (lf 59926672416805)) (node (lf 1513271052884082704) (lf 9002839847275296391180) (lf 1513271052884082704) (lf 1513271052884082704)) (node (lf 138554908754100) (lf 1098979471933243440) (lf 138554908754100) (lf 138554908754100))) (node (node (lf 7527046286980976582788) (lf 9371765728147973521432) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 93091568025198314593337364) (lf 137999850012710) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1827019) (lf 7231799298206673846292) (lf 1827019) (lf 1827019)) (node (lf 9445881521099197104318) (lf 140750642348100) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 99516071190661) (lf 112162266251316) (lf 99516071190661) (lf 99516071190661)) (node (lf 499739) (lf 17181139014) (lf 499739) (lf 499739)) (node (lf 7315693605) (lf 7969732112650693017622) (lf 7315693605) (lf 7315693605)) (lf 3440941)) (node (node (lf 972878684850651272) (lf 8855301941074556616748) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 140750441906360) (lf 738665111048454152) (lf 140750441906360) (lf 140750441906360)) (node (lf 9298240007368016167116) (lf 1044925280483147812) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3162467))) (node (node (node (lf 9739988966106397196292) (lf 9371720687753653223440) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1062952877763674252) (lf 85221681004558) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 12544308438262711205908) (lf 9003074034455920082956) (lf 12544308438262711205908) (lf 12544308438262711205908)) (node (lf 1144050111280365782) (lf 135247849717808) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 9346855575561) (lf 138548935098396) (lf 9346855575561) (lf 9346855575561)) (node (lf 9002857885867424759972) (lf 16844980272) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 761885) (lf 747678907372978196) (lf 761885) (lf 761885)) (node (lf 1157563658807279808) (lf 140753058463814) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 100615582834835) (lf 138551351017536) (lf 100615582834835) (lf 100615582834835)) (node (lf 1466539) (lf 1062968266563715099) (lf 1466539) (lf 1466539)) (node (lf 7449944167) (lf 1107967979624464406) (lf 7449944167) (lf 7449944167)) (lf 3277113)) (node (node (lf 8117414155484147122316) (lf 8855355995265201438784) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 15638143113) (lf 8781478916191355863048) (lf 15638143113) (lf 15638143113)) (node (lf 132507192058031) (lf 7969876235535350530084) (lf 132507192058031) (lf 132507192058031)) (lf 3482023)))) (node (node (node (node (lf 1204363) (lf 3441023) (lf 1204363) (lf 1204363)) (node (lf 99517413499013) (lf 137997836746760) (lf 99517413499013) (lf 99517413499013)) (node (lf 100344827939109294114947084) (lf 639588118269378572) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 13577312605488510795824) (lf 8560262117887677497380) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 24740957921293) (lf 1245208) (lf 24740957921293) (lf 24740957921293)) (node (lf 35737416622125) (lf 1130533258775068692) (lf 35737416622125) (lf 35737416622125)) (node (lf 6510288983) (lf 9002749776382260445198) (lf 6510288983) (lf 6510288983)) (node (lf 1024123) (lf 972878680487936056) (lf 1024123) (lf 1024123))) (node (node (lf 79724190736521) (lf 1474612) (lf 79724190736521) (lf 79724190736521)) (node (lf 135801968418967) (lf 1062950677531951160) (lf 135801968418967) (lf 135801968418967)) (node (lf 2089183) (lf 9002893894868871446548) (lf 2089183) (lf 2089183)) (node (lf 3244303) (lf 9076861052532334362712) (lf 3244303) (lf 3244303))) (node (node (lf 5972893719) (lf 138550008840236) (lf 5972893719) (lf 5972893719)) (node (lf 12685058205) (lf 5239505895649074839560) (lf 12685058205) (lf 12685058205)) (node (lf 131957033582820) (lf 1062931982679932950) (lf 131957033582820) (lf 131957033582820)) (lf 3342663))) (node (node (node (lf 13221568645) (lf 9297861653864642740240) (lf 13221568645) (lf 13221568645)) (node (lf 1035927981531652230) (lf 698140415009931276) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 15973728458) (lf 1153012773467504652) (lf 15973728458) (lf 15973728458)) (node (lf 16577880243) (lf 91264834388006) (lf 16577880243) (lf 16577880243))) (node (node (lf 95118293082253) (lf 112160387203096) (lf 95118293082253) (lf 95118293082253)) (node (lf 12148170899) (lf 1044925283906158628) (lf 12148170899) (lf 12148170899)) (node (lf 778323) (lf 972855590743834638) (lf 778323) (lf 778323)) (node (lf 9445872513899808129212) (lf 8707908139066776682552) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1220629) (lf 131952938975276) (lf 1220629) (lf 1220629)) (node (lf 11511056563710617616408) (lf 140754334285892) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 1925349) (lf 9003056024455457079316) (lf 1925349) (lf 1925349)) (lf 3277089)) (node (node (lf 101715094462613) (lf 131955086458956) (lf 101715094462613) (lf 101715094462613)) (node (lf 17114325167) (lf 1153002877594271752) (lf 17114325167) (lf 17114325167)) (node (lf 68726792233005) (lf 747687701318516772) (lf 68726792233005) (lf 68726792233005)) (lf 3408215))) (node (node (node (lf 2617434119) (lf 105562780467216) (lf 2617434119) (lf 2617434119)) (node (lf 90673421238059478307651596) (lf 1062934733606715404) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1728595) (lf 9076680866765797359628) (lf 1728595) (lf 1728595)) (node (lf 2023543) (lf 1107993268392067120) (lf 2023543) (lf 2023543))) (node (node (lf 9961448974183116652550) (lf 9298023787849274884120) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 134702591025331) (lf 1130533259983028262) (lf 134702591025331) (lf 134702591025331)) (node (lf 2056403) (lf 8559964871516177481748) (lf 2056403) (lf 2056403)) (node (lf 141304359002305) (lf 1153049061109858372) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 810733705035423890) (lf 138550545711156) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 417835) (lf 127553751547984) (lf 417835) (lf 417835)) (node (lf 15906709733) (lf 9076536757075279380502) (lf 15906709733) (lf 15906709733)) (lf 3457327)) (node (node (lf 1269907) (lf 9371864818334892130348) (lf 1269907) (lf 1269907)) (node (lf 15369609413) (lf 882780298319101960) (lf 15369609413) (lf 15369609413)) (node (lf 9298226494919463764140) (lf 1107975676205858852) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3228009))) (node (node (node (lf 1188963496839159812) (lf 9297942718657935556624) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 61026184060967) (lf 137998239399950) (lf 61026184060967) (lf 61026184060967)) (node (lf 65426915254343) (lf 5534689832924518449166) (lf 65426915254343) (lf 65426915254343)) (node (lf 1144050110474928310) (lf 140751984590896) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 1140973577) (lf 112160655638556) (lf 1140973577) (lf 1140973577)) (node (lf 9002857885867424645268) (lf 138004279394352) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 15101305037) (lf 81368558469140) (lf 15101305037) (lf 15101305037)) (node (lf 3318163) (lf 1098997064119550032) (lf 3318163) (lf 3318163))) (node (node (lf 118209782161559) (lf 131955086458956) (lf 118209782161559) (lf 118209782161559)) (node (lf 2056363) (lf 140751984590875) (lf 2056363) (lf 2056363)) (node (lf 7449927751) (lf 828744800177422358) (lf 7449927751) (lf 7449927751)) (lf 3522875)) (node (node (lf 4362313745) (lf 9372026971011221946454) (lf 4362313745) (lf 4362313745)) (node (lf 127557845942408) (lf 9002893888271801679880) (lf 127557845942408) (lf 127557845942408)) (node (lf 17114718443) (lf 9076680879959936892964) (lf 17114718443) (lf 17114718443)) (lf 3408249)))) (node (node (node (node (lf 1409359877) (lf 5756068777307456864272) (lf 1409359877) (lf 1409359877)) (node (lf 125355869642884) (lf 1062934733338279944) (lf 125355869642884) (lf 125355869642884)) (node (lf 130305886871693) (lf 666609716033650700) (lf 130305886871693) (lf 130305886871693)) (node (lf 141303419347177) (lf 9076770951952484466724) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 81000833945388945089052676) (lf 100065759117336) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 62126769446959) (lf 1130538756333289492) (lf 62126769446959) (lf 62126769446959)) (node (lf 53332287348761) (lf 78070694674446) (lf 53332287348761) (lf 53332287348761)) (node (lf 2056435) (lf 140749836959800) (lf 2056435) (lf 2056435))) (node (node (lf 9731948684) (lf 1753174) (lf 9731948684) (lf 9731948684)) (node (lf 9076653869361651925158) (lf 138001863196740) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12986944728738600517712) (lf 140747421040660) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3277077) (lf 8781713156148537688168) (lf 3277077) (lf 3277077))) (node (node (lf 1677893641) (lf 131953475846196) (lf 1677893641) (lf 1677893641)) (node (lf 16980091037) (lf 639585917098639368) (lf 16980091037) (lf 16980091037)) (node (lf 15906726091) (lf 8707836062781040951318) (lf 15906726091) (lf 15906726091)) (lf 3539277))) (node (node (node (lf 11074183301) (lf 95667175669776) (lf 11074183301) (lf 11074183301)) (node (lf 11611234443) (lf 85221546786828) (lf 11611234443) (lf 11611234443)) (node (lf 15973728398) (lf 972854491231944716) (lf 15973728398) (lf 15973728398)) (node (lf 1024117) (lf 140748629082150) (lf 1024117) (lf 1024117))) (node (node (lf 112710479093893) (lf 138548666662936) (lf 112710479093893) (lf 112710479093893)) (node (lf 16308920467) (lf 91269867372582) (lf 16308920467) (lf 16308920467)) (node (lf 614427) (lf 9076770939857856561166) (lf 614427) (lf 614427)) (node (lf 14093884496544902398014) (lf 1153049060304551992) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 3557007381) (lf 100067235512366) (lf 3557007381) (lf 3557007381)) (node (lf 106115288703129) (lf 138004279394374) (lf 106115288703129) (lf 106115288703129)) (node (lf 1990891) (lf 1153051256911921172) (lf 1990891) (lf 1990891)) (lf 3309861)) (node (node (lf 101715094446217) (lf 131956428636256) (lf 101715094446217) (lf 101715094446217)) (node (lf 11806208975238779568176) (lf 675614715594063880) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 139104396091621) (lf 8560036937906308562980) (lf 139104396091621) (lf 139104396091621)) (lf 3490139))) (node (node (node (lf 10134560903) (lf 131951059927056) (lf 10134560903) (lf 10134560903)) (node (lf 130303739125901) (lf 1098963530625744908) (lf 130303739125901) (lf 130303739125901)) (node (lf 16309182611) (lf 1098955282677628940) (lf 16309182611) (lf 16309182611)) (node (lf 7986798679) (lf 129749620408368) (lf 7986798679) (lf 7986798679))) (node (node (lf 9731956875) (lf 95667980976156) (lf 9731956875) (lf 9731956875)) (node (lf 103916265447573) (lf 1130538757541249062) (lf 103916265447573) (lf 103916265447573)) (node (lf 9224371956932425629850) (lf 1153003977911222292) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 141304224686305) (lf 9076870048736472842308) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 1237015) (lf 117659958689846) (lf 1237015) (lf 1237015)) (node (lf 1548467) (lf 138004682096720) (lf 1548467) (lf 1548467)) (node (lf 16443613413) (lf 9076545764274534137878) (lf 16443613413) (lf 16443613413)) (lf 3309873)) (node (node (lf 4093878293) (lf 7527091336166825705524) (lf 4093878293) (lf 4093878293)) (node (lf 179227241136199) (lf 1062924286098276360) (lf 179227241136199) (lf 179227241136199)) (node (lf 110621361578709332567834670) (lf 828752496758816804) (lf 110621361578709332567834670) (lf 110621361578709332567834670)) (lf 3162479))) (node (node (node (lf 84122371432581) (lf 9371756716550672252944) (lf 84122371432581) (lf 84122371432581)) (node (lf 91276186993368266130636814) (lf 85222083657748) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 103367511432038939215151174) (lf 675618014800035854) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7986913337) (lf 140753058463792) (lf 7986913337) (lf 7986913337))) (node (node (lf 5435957263) (lf 9371720694350722990108) (lf 5435957263) (lf 5435957263)) (node (lf 65424767508519) (lf 134150821412912) (lf 65424767508519) (lf 65424767508519)) (node (lf 14832738461) (lf 1071938082557001748) (lf 14832738461) (lf 14832738461)) (node (lf 3482023) (lf 1071984262045827152) (lf 3482023) (lf 3482023))) (node (node (lf 963853893275631750) (lf 138552827412566) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 8389140541) (lf 1130534363923857512) (lf 8389140541) (lf 8389140541)) (node (lf 6912794663) (lf 8781478923887937257494) (lf 6912794663) (lf 6912794663)) (lf 3522881)) (node (node (lf 6509764625) (lf 1130484879457419272) (lf 6509764625) (lf 6509764625)) (node (lf 1679563) (lf 1071931485487497224) (lf 1679563) (lf 1679563)) (node (lf 9372026984762366017710) (lf 1044925280483328036) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 3187075))))) (node (node (node (node (node (lf 90119) (lf 3441021) (lf 90119) (lf 90119)) (node (lf 10625756967207180632080) (lf 85221278351368) (lf 10625756967207180632080) (lf 10625756967207180632080)) (node (lf 1679437) (lf 1153040260990173192) (lf 1679437) (lf 1679437)) (node (lf 62129856913489) (lf 972867685371740196) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1006739467) (lf 9371810759746200797200) (lf 1006739467) (lf 1006739467)) (node (lf 131403384971407) (lf 137998641971220) (lf 131403384971407) (lf 131403384971407)) (node (lf 135804116164759) (lf 7231862345302922264590) (lf 135804116164759) (lf 135804116164759)) (node (lf 7852597305) (lf 1099009158747635760) (lf 7852597305) (lf 7852597305))) (node (node (lf 3288473613) (lf 9371810766343270563868) (lf 3288473613) (lf 3288473613)) (node (lf 101717107957911) (lf 1130511270958104632) (lf 101717107957911) (lf 101717107957911)) (node (lf 8523620447) (lf 828743700665794580) (lf 8523620447) (lf 8523620447)) (node (lf 3227913) (lf 1108015258624950352) (lf 3227913) (lf 3227913))) (node (node (lf 1253401) (lf 139654889193596) (lf 1253401) (lf 1253401)) (node (lf 8389107757) (lf 1099008061853302892) (lf 8389107757) (lf 8389107757)) (node (lf 16040911015) (lf 7969876227838769135638) (lf 16040911015) (lf 16040911015)) (lf 3293509))) (node (node (node (lf 4630618117) (lf 6641512492847125954576) (lf 4630618117) (lf 4630618117)) (node (lf 1324114369164140550) (lf 1130537656016338952) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 990904631520952460) (lf 675616915288408076) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 140753663525096) (lf 9076843009546522525732) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 112709673787531) (lf 131951596797976) (lf 112709673787531) (lf 112709673787531)) (node (lf 62126769446929) (lf 1062934734277804054) (lf 62126769446929) (lf 62126769446929)) (node (lf 6510288921) (lf 7969822180245194080270) (lf 6510288921) (lf 6510288921)) (node (lf 14020088513050675216444) (lf 1098979471933440056) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 10134659219) (lf 95669054717996) (lf 10134659219) (lf 10134659219)) (node (lf 1515577) (lf 1062957274601717828) (lf 1515577) (lf 1515577)) (node (lf 140752589668572) (lf 1098959680724140052) (lf 140752589668572) (lf 140752589668572)) (node (lf 3490073) (lf 9076870070726705397868) (lf 3490073) (lf 3490073))) (node (node (lf 48932092846101) (lf 131953610063926) (lf 48932092846101) (lf 48932092846101)) (node (lf 8523341879) (lf 6051198663690790535176) (lf 8523341879) (lf 8523341879)) (node (lf 1941613) (lf 9076843001849941131286) (lf 1941613) (lf 1941613)) (lf 3375445))) (node (node (node (lf 1006706695) (lf 123154966773776) (lf 1006706695) (lf 1006706695)) (node (lf 1053937981860438154) (lf 1130511268005314572) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 62128917192721) (lf 7969822179145682452492) (lf 62128917192721) (lf 62128917192721)) (node (lf 139104664461493) (lf 1044936275599491120) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 7527046280383705464964) (lf 7084360455804573614104) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 64325255864357) (lf 91269867552806) (lf 64325255864357) (lf 64325255864357)) (node (lf 2056413) (lf 9076861011850404134926) (lf 2056413) (lf 2056413)) (node (lf 9445881521099734106334) (lf 140750642266180) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 99516339626131) (lf 139649654702126) (lf 99516339626131) (lf 99516339626131)) (node (lf 105565532881048) (lf 138005084799046) (lf 105565532881048) (lf 105565532881048)) (node (lf 7047258181) (lf 6789140491931134230550) (lf 7047258181) (lf 7047258181)) (lf 3326247)) (node (node (lf 972861642219094152) (lf 8855220876281263800364) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1153027620231151800) (lf 9002686722688942260232) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 139104127590605) (lf 90164651491364) (lf 139104127590605) (lf 139104127590605)) (lf 3473761))) (node (node (node (lf 747680011046158471) (lf 7527046280379342618640) (lf 747680011046158471) (lf 747680011046158471)) (node (lf 846771849111306380) (lf 140746884603916) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 7852302357) (lf 1153040261258608652) (lf 7852302357) (lf 7852302357)) (node (lf 140204310421719) (lf 129749620490288) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 11745222791) (lf 117658213859356) (lf 11745222791) (lf 11745222791)) (node (lf 103915996881045) (lf 10402447408) (lf 103915996881045) (lf 103915996881045)) (node (lf 6510321693) (lf 7969732111551181389844) (lf 6510321693) (lf 6510321693)) (node (lf 1157564759124345024) (lf 134148203872326) (lf 1157564759124345024) (lf 1157564759124345024))) (node (node (lf 84023517546404981246148614) (lf 117660629778496) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1564843) (lf 1044953871208480856) (lf 1564843) (lf 1564843)) (node (lf 15369543845) (lf 1044917583901753366) (lf 15369543845) (lf 15369543845)) (lf 3522869)) (node (node (lf 990878240020267148) (lf 8855401025763917086774) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 15638143173) (lf 828737103596027912) (lf 15638143173) (lf 15638143173)) (node (lf 132507192090799) (lf 9076626836764408348708) (lf 132507192090799) (lf 132507192090799)) (lf 3375473)))) (node (node (node (node (lf 1204357) (lf 3359103) (lf 1204357) (lf 1204357)) (node (lf 1315106069726666756) (lf 85221278531592) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 44535388872717) (lf 9076861008551869251592) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129722695729) (lf 1098968476817162276) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 11476787339) (lf 9298239956233342550032) (lf 11476787339) (lf 11476787339)) (node (lf 855780147877691534) (lf 1044916485665652756) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1108007568621101206) (lf 8560027918612425900046) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 1693418338862694456) (lf 9002893914660080746552) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 5435957257) (lf 9372080982320913285148) (lf 5435957257) (lf 5435957257)) (node (lf 135802102669479) (lf 138001057972280) (lf 135802102669479) (lf 135802102669479)) (node (lf 17114603743) (lf 1153022669609173012) (lf 17114603743) (lf 17114603743)) (node (lf 3244301) (lf 9003056061838852423768) (lf 3244301) (lf 3244301))) (node (node (lf 48929945346069) (lf 117659287601196) (lf 48929945346069) (lf 48929945346069)) (node (lf 12953559197) (lf 1130538762373087342) (lf 12953559197) (lf 12953559197)) (node (lf 1621357445551800420) (lf 1107967979624644630) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 3227975))) (node (node (node (lf 9463472261) (lf 85771570872336) (lf 9463472261) (lf 9463472261)) (node (lf 126456052433063) (lf 698136016963354636) (lf 126456052433063) (lf 126456052433063)) (node (lf 1062970472097415308) (lf 738667310071709708) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 16443662547) (lf 1153056755543883812) (lf 16443662547) (lf 16443662547))) (node (node (lf 86321394720901) (lf 98966247473176) (lf 86321394720901) (lf 86321394720901)) (node (lf 1466419) (lf 137999715713060) (lf 1466419) (lf 1466419)) (node (lf 15101272217) (lf 9076626824669780443150) (lf 15101272217) (lf 15101272217)) (node (lf 141304224653501) (lf 9002983986652628320312) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 14161207443) (lf 112161729380396) (lf 14161207443) (lf 14161207443)) (node (lf 4362543157) (lf 1107993270875504708) (lf 4362543157) (lf 4362543157)) (node (lf 876645) (lf 9002983966861419020308) (lf 876645) (lf 876645)) (lf 3522845)) (node (node (lf 48932092846089) (lf 138551351017536) (lf 48932092846089) (lf 48932092846089)) (node (lf 17114341567) (lf 7969660047360073564168) (lf 17114341567) (lf 17114341567)) (node (lf 68727060930637) (lf 1153051257046138902) (lf 68727060930637) (lf 68727060930637)) (lf 3490133))) (node (node (node (lf 1543626759) (lf 94567664025616) (lf 1543626759) (lf 1543626759)) (node (lf 59926672416781) (lf 972862741059141644) (lf 59926672416781) (lf 59926672416781)) (node (lf 12396716473473078755344) (lf 1153022669072302092) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 134706416615604) (lf 107756837699632) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 1171471) (lf 7527136356769936703512) (lf 1171471) (lf 1171471)) (node (lf 93091568025198314593222676) (lf 1044926383417786406) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 2056415) (lf 675621312663830548) (lf 2056415) (lf 2056415)) (node (lf 9408965512754617893054) (lf 8707836088069808390212) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 99516339626117) (lf 117659824472116) (lf 99516339626117) (lf 99516339626117)) (node (lf 516147) (lf 17181925446) (lf 516147) (lf 516147)) (node (lf 7852564549) (lf 8560027923010472411158) (lf 7852564549) (lf 7852564549)) (lf 3457325)) (node (node (lf 237595) (lf 7896125292435443646508) (lf 237595) (lf 237595)) (node (lf 1613893) (lf 747672309632122888) (lf 1613893) (lf 1613893)) (node (lf 9298240007368016167084) (lf 1062939679261065252) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3195235))) (node (node (node (lf 1188959098322862084) (lf 6715398548333900709904) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1062952877763625100) (lf 882790748645785614) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 12544308436063285182484) (lf 9076861010750892507148) (lf 12544308436063285182484) (lf 12544308436063285182484)) (node (lf 1144050111280365750) (lf 17180524592) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 1140973581) (lf 139648446742556) (lf 1140973581) (lf 1140973581)) (node (lf 9002857885867424759956) (lf 118757658394672) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 8389369933) (lf 9002758786880050085908) (lf 8389369933) (lf 8389369933)) (node (lf 3187075) (lf 1099008059235991622) (lf 3187075) (lf 3187075))) (node (node (lf 118207768879251) (lf 139650862661696) (lf 118207768879251) (lf 118207768879251)) (node (lf 1466523) (lf 1062968269717995608) (lf 1466523) (lf 1466523)) (node (lf 7986815079) (lf 140747555078166) (lf 7986815079) (lf 7986815079)) (lf 3359035)) (node (node (lf 1946361873) (lf 9298077853035035983936) (lf 1946361873) (lf 1946361873)) (node (lf 15571026116) (lf 9002839845076273135624) (lf 15571026116) (lf 15571026116)) (node (lf 17114734831) (lf 8560172045895129923620) (lf 17114734831) (lf 17114734831)) (lf 3506545)))) (node (node (node (node (lf 80273610948740) (lf 3473791) (lf 80273610948740) (lf 80273610948740)) (node (lf 125906229502117) (lf 972862740790706184) (lf 125906229502117) (lf 125906229502117)) (node (lf 100344827939107644646129676) (lf 5534689831825006821388) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 132507192107241) (lf 8707836070477622345764) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 42333143965709) (lf 94568200896536) (lf 42333143965709) (lf 42333143965709)) (node (lf 26941189365777) (lf 1130534358286712852) (lf 26941189365777) (lf 26941189365777)) (node (lf 729175) (lf 9076536752677232869390) (lf 729175) (lf 729175)) (node (lf 1040507) (lf 1062950674377523256) (lf 1040507) (lf 1040507))) (node (node (lf 79724123619464) (lf 1490998) (lf 79724123619464) (lf 79724123619464)) (node (lf 135802505322663) (lf 1130533261190987832) (lf 135802505322663) (lf 135802505322663)) (node (lf 1843297) (lf 1153029266679037972) (lf 1843297) (lf 1843297)) (node (lf 3260687) (lf 9076897081329353392216) (lf 3260687) (lf 3260687))) (node (node (lf 31337759301641) (lf 105564793733166) (lf 31337759301641) (lf 31337759301641)) (node (lf 16980091061) (lf 630578717843881992) (lf 16980091061) (lf 16980091061)) (node (lf 1925227) (lf 1071939182068891670) (lf 1925227) (lf 1925227)) (lf 3391821))) (node (node (node (lf 10000375941) (lf 9371648630159615164432) (lf 10000375941) (lf 10000375941)) (node (lf 1400875) (lf 738675560435449868) (lf 1400875) (lf 1400875)) (node (lf 14899822734) (lf 828739301008605196) (lf 14899822734) (lf 14899822734)) (node (lf 16309182643) (lf 140748629000230) (lf 16309182643) (lf 16309182643))) (node (node (lf 112710479126669) (lf 117657945423896) (lf 112710479126669) (lf 112710479126669)) (node (lf 16308936883) (lf 1130531060825522212) (lf 16308936883) (lf 16308936883)) (node (lf 778315) (lf 140747018469390) (lf 778315) (lf 778315)) (node (lf 9335178535360133824700) (lf 8781695115361749106744) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 29139004497941) (lf 138550008840236) (lf 29139004497941) (lf 29139004497941)) (node (lf 106115288719541) (lf 10402529350) (lf 106115288719541) (lf 106115288719541)) (node (lf 1990885) (lf 1153049057888632852) (lf 1990885) (lf 1990885)) (lf 3178789)) (node (node (lf 101715094462601) (lf 138552156323916) (lf 101715094462601) (lf 101715094462601)) (node (lf 1144019871287656622) (lf 6124994647185017716744) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 110016382146554406048989228) (lf 747687702794911780) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3424599))) (node (node (node (lf 4764917767) (lf 112159850332176) (lf 4764917767) (lf 4764917767)) (node (lf 90673421238057828838834188) (lf 1130533258238197772) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 712787) (lf 1153029266142167052) (lf 712787) (lf 712787)) (node (lf 8523800691) (lf 140750642249776) (lf 8523800691) (lf 8523800691))) (node (node (lf 1215997189231337482) (lf 9372080980121890029592) (lf 1215997189231337482) (lf 1215997189231337482)) (node (lf 134702322573477) (lf 1071947981182058534) (lf 134702322573477) (lf 134702322573477)) (node (lf 1728667) (lf 8707538824106122330132) (lf 1728667) (lf 1728667)) (node (lf 141304358904033) (lf 9003074065242245660740) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 810731505810817156) (lf 139650057355316) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 352283) (lf 138004279394384) (lf 352283) (lf 352283)) (node (lf 16443580645) (lf 1153011674626949142) (lf 16443580645) (lf 16443580645)) (lf 3178801)) (node (node (lf 1269899) (lf 9371909854331165917228) (lf 1269899) (lf 1269899)) (node (lf 13758931077) (lf 74772159791112) (lf 13758931077) (lf 13758931077)) (node (lf 9298240007367613317292) (lf 140748494602276) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3309929))) (node (node (node (lf 84122371432583) (lf 9371729694952907980816) (lf 84122371432583) (lf 84122371432583)) (node (lf 61026184060943) (lf 1062934733740933134) (lf 61026184060943) (lf 61026184060943)) (node (lf 48934106488855) (lf 6051198666989325418510) (lf 48934106488855) (lf 48934106488855)) (node (lf 9372058511608756486326) (lf 1062977062656868400) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 26939175854089) (lf 117658213859356) (lf 26939175854089) (lf 26939175854089)) (node (lf 1499191) (lf 129752774836272) (lf 1499191) (lf 1499191)) (node (lf 16980386013) (lf 81369229557780) (lf 16980386013) (lf 16980386013)) (node (lf 3350935) (lf 1108004263508508752) (lf 3350935) (lf 3350935))) (node (node (lf 118209782145171) (lf 138552156323916) (lf 118209782145171) (lf 118209782145171)) (node (lf 9224227824150015983770) (lf 1062977065811017832) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 7449927719) (lf 7969822184643240591382) (lf 7449927719) (lf 7449927719)) (lf 3350935)) (node (node (lf 6509797393) (lf 698134917183275016) (lf 6509797393) (lf 6509797393)) (node (lf 15571026056) (lf 74772159971336) (lf 15571026056) (lf 15571026056)) (node (lf 17114718439) (lf 1153029267752779812) (lf 17114718439) (lf 17114718439)) (lf 3424633)))) (node (node (node (node (lf 2483101701) (lf 83572547584016) (lf 2483101701) (lf 2483101701)) (node (lf 125356406513796) (lf 1071941932593037320) (lf 125356406513796) (lf 125356406513796)) (node (lf 130306960629957) (lf 7969660049559096819724) (lf 130306960629957) (lf 130306960629957)) (node (lf 1153054011731837160) (lf 1153040262869221412) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 81000834017446539126980612) (lf 105563317338136) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 62125695688721) (lf 1130494776001740822) (lf 62125695688721) (lf 62125695688721)) (node (lf 5973401625) (lf 972855590743572494) (lf 5973401625) (lf 5973401625)) (node (lf 2056427) (lf 972878680488017976) (lf 2056427) (lf 2056427))) (node (node (lf 9731948680) (lf 1835104) (lf 9731948680) (lf 9731948680)) (node (lf 9076653869361651925142) (lf 107762542051396) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 141302345490649) (lf 972858889278717972) (lf 141302345490649) (lf 141302345490649)) (node (lf 3162391) (lf 9003074085033454960744) (lf 3162391) (lf 3162391))) (node (node (lf 3825410069) (lf 138550545711156) (lf 3825410069) (lf 3825410069)) (node (lf 1564735) (lf 639585919246123016) (lf 1564735) (lf 1564735)) (node (lf 15906726059) (lf 9076770944255903072278) (lf 15906726059) (lf 15906726059)) (lf 3178833))) (node (node (node (lf 13221666949) (lf 98965710602256) (lf 13221666949) (lf 13221666949)) (node (lf 15772000427) (lf 137998104920076) (lf 15772000427) (lf 15772000427)) (node (lf 130856783528078) (lf 1107962482066325516) (lf 130856783528078) (lf 130856783528078)) (node (lf 8389566517) (lf 9002983976757023670310) (lf 8389566517) (lf 8389566517))) (node (node (lf 112711552835717) (lf 139648178307096) (lf 112711552835717) (lf 112711552835717)) (node (lf 1089971177462849682) (lf 137999849750566) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 104576584825608356753915930) (lf 1153040261392826382) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 14093884496544365527102) (lf 9076861034940148318264) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 3556941829) (lf 105564793733166) (lf 3556941829) (lf 3556941829)) (node (lf 105565532897460) (lf 129752774836294) (lf 105565532897460) (lf 105565532897460)) (node (lf 133056612319460) (lf 9076897043945958047764) (lf 133056612319460) (lf 133056612319460)) (lf 3326245)) (node (node (lf 119307280490633) (lf 138553498501216) (lf 119307280490633) (lf 119307280490633)) (node (lf 141300197744825) (lf 675614716265152520) (lf 141300197744825) (lf 141300197744825)) (node (lf 132507057823917) (lf 8707610890496253411364) (lf 132507057823917) (lf 132507057823917)) (lf 3318163))) (node (node (node (lf 11208302727) (lf 138548129792016) (lf 11208302727) (lf 11208302727)) (node (lf 103915460010125) (lf 1130537656284774412) (lf 103915460010125) (lf 103915460010125)) (node (lf 133055269986450) (lf 1107962482066587660) (lf 133055269986450) (lf 133055269986450)) (node (lf 7986667575) (lf 135247849635888) (lf 7986667575) (lf 7986667575))) (node (node (lf 96216999387271) (lf 98966515908636) (lf 96216999387271) (lf 96216999387271)) (node (lf 134702859493557) (lf 101165472088112) (lf 134702859493557) (lf 134702859493557)) (node (lf 1810525) (lf 6125057704176870785044) (lf 1810525) (lf 1810525)) (node (lf 141304224686273) (lf 118753162035270) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 47832447000599) (lf 131953610063926) (lf 47832447000599) (lf 47832447000599)) (node (lf 1548459) (lf 138005084799056) (lf 1548459) (lf 1548459)) (node (lf 15906676933) (lf 828744798566744086) (lf 15906676933) (lf 15906676933)) (lf 3326257)) (node (node (lf 4093878285) (lf 9298023803242437673012) (lf 4093878285) (lf 4093878285)) (node (lf 179226167271430) (lf 1071931485487235080) (lf 179226167271430) (lf 179226167271430)) (node (lf 13503521126143666995246) (lf 7969822192339821985828) (lf 13503521126143666995246) (lf 13503521126143666995246)) (lf 3244399))) (node (node (node (lf 9731907717) (lf 9371765723749927010320) (lf 9731907717) (lf 9731907717)) (node (lf 91277957943850287122169870) (lf 137998641790996) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 103367511432038939215151126) (lf 1153003977508569102) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7986815065) (lf 1071986461069115440) (lf 7986815065) (lf 7986815065))) (node (node (lf 44533509398543) (lf 7084360458003596869660) (lf 44533509398543) (lf 44533509398543)) (node (lf 65424767508503) (lf 138005084799024) (lf 65424767508503) (lf 65424767508503)) (node (lf 16980353181) (lf 1098959680723877908) (lf 16980353181) (lf 16980353181)) (node (lf 3514795) (lf 1099005860212703312) (lf 3514795) (lf 3514795))) (node (node (lf 963870386017198226) (lf 139652339056726) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 4094074925) (lf 1130537662458789992) (lf 4094074925) (lf 4094074925)) (node (lf 16040927463) (lf 9002839852772854530070) (lf 16040927463) (lf 16040927463)) (lf 3547567)) (node (node (lf 6510092313) (lf 698140414741495816) (lf 6510092313) (lf 6510092313)) (node (lf 13758980235) (lf 1098953083654373384) (lf 13758980235) (lf 13758980235)) (node (lf 1974385) (lf 1071946878650204196) (lf 1974385) (lf 1974385)) (lf 3219847))))))
set_option maxRecDepth 524288 in
private def p27471 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2bcc5888a8d13f612bc1dd81db11251bce1c983730412099a378c6e70de21b92056c55d0c321ab42e68023083e106421085cf1e6202b437886e70d861bcc29146f981c2005a379c3e9095e048437988d311d51bce419882a8de31b6c7e8851f0ca61924050836903bb0dcc0ee40ad88421ab430c86e50d3602b47e442d78afe1652056c3730d5a1bb41c686e5075e1574056865283bb0e34056cfcd1ecd008e2ae86190d5a17340568b510de61b1436086c30046173c79882490b4e0b5c1af825b07fa0772352c3a10779084e403868f041b1bec3fb41df89ca1a8a0eec493080e18ec21384c309ea1bb4329864907720f0c16082e51eca14ec1938595096211cc1f9849100d2057446c820d0d261fd43fd86f90dfe200c39381df03ba2cbc09c88bc83bf308454781b103be1a9445e420d841a084c6728ce10c2626f40f988ba8427076c6178c2d0c263f4a106c5490426083439b87390e7a1bbc37886f50f161d643c38b6903b600a41e98c55183e31425b4c54916d2306408382ad0c260f4c6884c199d92306a5b4c025005a306a109c54916d2084c014802518312da639b873d0dde1bd43c5878716d2340467a8c1f8ade0f725b4c1db00523b2461c4b678ffa1e2a5a8c4c909b6109a16bc0ad0de61b1434d855d0c321ab42e685cf05ae2d4237bc6f70f110b5e2ae826106ee18c416b864a96a3099c1c68f990dd9234e0fa81ef11a52cbe34a86a49067220c0f8883296470404087810d1875108e0ce81910352332a056c6f30d86157430c86ad0b9a173c05f841d015a108c26f86c303aa192429d80170b2a0fcc552c05b086d1a8e34a86a294f3018c21b49fb951a06740c48a1900ba2a9247dc8fb13fe06244fd48fb833a064453c470f8d2a0e0c35246f3804618642ae86ad0b9e1734372851f0a421bcc0ea81d709b6109c05f86490a7617f400b80e7086d1bce35686190dca148428f8f990aba107426fc64901431a747e340238c32157435685cd00461b9427a8fd08047157430c86ad0b9a173c36186c10d8a008c26484db0a46109c37680b90ca60d841e182e50c9214ec2ca80a109be2d5433f8b6089bf137c59184631519137e28d867f1faa118c59740a196a22bbc5b3861302262172011c6c50d861a6c30c855d0d5a173c2e68023083a108c12e82650a4613741bb86ed0c5e0f0c16a864a80471b1434d855d0c321ab42e685cf1e620924203863b0b4e3f2c29d86311f2e137c27a86ed0ca60e34160837704b60f0c7b2832705ca16547eb8e630046344c6958c1f19ce151c01380a08047008c3498b6918c61fd40ed86f911f6200c35140238046076c6298c310a8e00ac050cec91ef20832011c023187a184c47c40238212008c050870f0de61cec3c28ec9041637b2764c54707a5398e68f8e6318b63b247038107004e076c10580a11f1a1cea7ebc4a1094a22e27eacd010c2626f27e9c13911753f2e356855d0c913f26356855d0c32106420f8fcb1fa21b0c7e44fd18dca3f3e28685229f9b0b8c1334fcb8d5a18647e5851f0d861b927e5c55d0832107c7e4c6491f8f18bc26e4fc5858a152401482109f8708ec04780e8819b049c0a940c9819200340664fc18d36144c33586ca9f7f1a5c32c86ba9f7b0e1c2da86a89f77166c0ad4fb78a1e3eda7dcc23b05253cee27785af1e753ede34d86db1f6b0ebc3664fb383fa07dc44846b589f61ad20adc6990d661ad4316855d0a7d05560aa800f02b53ec601983cd8aca0b8c10f43cb879a0d6c1e54faf9e6e1f02392c7f90e493eb61da86ce9f5715241074fa9861a08ca7d3c5570b290aee15d83769f4b0acc18e4cc3802a05f265ec127030132be7d28cc3197a1a2c6574fa59f4a32e43408ca69f4b1a0c33f8ca88d9f1a6c3674fa38082005a38dc7ff0e351f763e887fd0fb93e863df87869f3f1ffc39c4f9d8c5a19ca7cdc12906ed1cfe37b873e8123075c0484f9989ea3e5e1fe84269f2b16241194f93824e05ea797c4f91e5d3df60e98f7c9f231a6c28a85fb0d993e3e1c783c89f1b1fc43874f8b87220f227bdc1d31ef51c763f0871c8fb71fc43ed4f898c5a19223b3c4f5084d1c0638087669f0f0e5c7c2c6990d693e0e3ff87829f030f4c3ed87f10f091d2e402874a9eff3ce43e147b38f66204440047b78df61eda7b9c1d31ee53df627e8f7b871e07aa7bcc7870f7e1cf27bbc38d1ec53cc627e8f308e571d8c3fc872a9ee713fc7b946c98d361b227bac7830ffe1f4a7b9c39d03d53dc631f83830d4d1f9e3f386149edf1d8c3fc88069edb08ec1484f6b8a6619ba3f5c72d10151f9e40788110fcd1bf637e87ea9ed33cdc4004f67871a0f0a7afc3811ebd3d9619e8f329ec708ec1364f618d320e6c2e586b69e8b1a547a24f5f8d2a13cc31f86a68e5320143944f5d9e9a0ef23b0c8050ec13d6e316864c9eb3125c22b846c9eaf115c23f4f558b6209527a9c2b31ea308ec1c983769e9f1a54197863f077a1a947a6cf390ef53d2e1ca8f49829607a27a3c1eb03ce0e540ab4f4589e61a9a7a1c7fd0e811df6380877c8f9b1bbc3e685309e7f3cfc35f4f4182e2072a79fc8170eab1fb43aa4f3d824e005a79dc6150d521fa479cc80510053cde408880e9e6b0d7418e4f3387160f0a3bcc80f10221de2798c1d301823cbe1cc81ea8e5b1bfc39641e983a607a2796c4010869) (q (ReplayFast.packedGroup 6 0x383c2ab85951b920eec2ff82ab0ebe1ddc3ca83e3210b15d481a8e0c8e17418c385508385f6089a840c4d3091141fe242831102fd41f61728346a0f70b7483cc2d306ed41de8108075a03201d2814d02900e141d61fe843a8b6f16642db50738b2a15641f8507188e619c2183c30706ed0c061808ff120df40fc80cd0190f2541b607a8c8aa0d715f417b8311207e352c3a384770eee1e541f1506988ce383a833ce0d20cb15d41f05063821a3722830c04d20410c4e189831706ed417e2968c5ca0bb06ac0395055833215e482a47e38f26177c3df87e2a0b70b943275055809a11dc1f1878b0f221ff43f087030e46415282cc19d19c9415e814806ca0ab01b40028166a0a7005406550518aaa165262ac04b00eb15ec62a407380e6000403a504f861e08ca826c1b51979412e30e8594a09315f462e5047a0061732822c62d20871ab4324503781c6047a817c4611c1d20ae41587828e4f078c0ac470b9c1237e43938e09009a408c037870b0f7e1d1481b82f7207e36e42c1870d0eee1e548178d4b1fe2384482185751c1a384c360861b0b2a14dc1ef84730cd9410e704902318b940be026902300de1c2c3df8745206e0bdc81f8db9205e38442bc8c5ca07f15f41135037809a408c037870d0eee1e5481b903ea083160c7d4503f986236e281ed0371b7140ee70690398d82384a81bc583046540be2c183190465408e01083e71bd52c460cb82fb162201ca393cdf9009a381c8118ddd205e36e42c18fa90466352c18781991c2201cc3939020a05f381c8178df8a06b186c709503184e60892811c04d035e1a0c34480731c263844707870d0e16160431687770f7e1e543a290311b7240cc18c90231a9540ce3398fc708e638342ba83e2a06315f411383e305ee11cc339502f809a06ac815502d8f264064112502b80e640a638690278eee1e5461850259bf2381c811c47707bd40862bc847507c5404e2479012a03f3e74707448f891e1d1a80ec7770f29406e17281569f6f19c433985851f6d40663df8744a02f061c0e181bd1c0e339423b812502c9405626684248e87163c2ff86011c1a384c80987430e8e1ffc3bb87cf0f061e541e983e31fe216ac2398e110a62161436086290cd9404e1138fe7044a0bdc7088271202316143608fc7201f14f42fe500d80ca36e46fc857d00ba2f340308c8b008a06ac07a8cca8907120c24084dca0172d9c3e8500980ca36e46fc857d00c2322c0008273044a1d1c3bb879507c611cc23a817f06223842803c275044940162e790038a7a1922247c7770f2a0f82246c48d0996123a800c62d0ac614fa7ffc00901a53ff602b847b1ff73fc47f981669ff3037408e4fe786023f9a7fbc68b0d0a37741728e0e9feb007c00d8c2e82cb0f8c0b28ff385ea1e427f8c57908f60f8a191c7bf0e150c86190836506453fbe01781151cd13fb63f887149fd7003c005817a9fd3002c0be4fe78ae6015411342f58fc21c8a178c2f506ba0bc27f2c51109113f8e28685269f2314542f786c683070ed47c8417f8306004c0bf4fe180720862329c3fd086d193609381508baf194c29b864c8ba7175c29a85d2998313dc36e852699771a5427780991f7a16d412a8cb990121d3e3f6874e8ea71dfc3a94ca78b3617f2631ccb9194d3126093817c988f318c6238fe1189132a629a85fc994f329c6548685195932e665c868b0d0e32ea65cccb90d12330279fc27f0d2e3cfa634c1ad0342341a632c7770fb1318e6348c650d0e318a634c68b0d1231a27f0c68518993f7e37787d09c6b15c42b98e349fbb0094128820e9fb7049c0ab4fd9811203a2734c089018d399e34d86990dd119d6316864e8ce319c429d86749ccb399c73486011cc93f5e21083da9303229c0fe89809fab13d47e74fd391d607bc4534fd1875a3ee27e6c4c11f913f2e28685231f93131421a4ec189ea0f6a295cfb31d8114a629584c10a51206e27c8fce8eeb206c1ac877f0ee9233632f865911993f1e2c286c10cdd3c5e2b183da9d8322940f788e89d5b3ab47608201113d3b064528ead83fa07ec4b44e638622122a0f5c1d303d534ae69581fb03ea2242695c89f03de238a689c089018934460eb81d30189340611e801699cf15e40268ccb87c21c9c0394c5d809a1eaa62ac2fd044d314e1d683c298a3038408f4c39809a007c3d54c318afa0f82616cc2d0d0e1a147584c2d9d821a2c78b4c2180b20f8a60fc03507b5306e1598376983319f433d8eac96d300fc0a946f58b0e14fa1f2c7450dea1e4c1f24b6183220c040358b11844e2c367a18702951f143421b4a8d8b0e27ee02f8230937b1c0c377c6ef0f160f82469c6410c7a21ea419c06f0e731ce4415c7ff0e091d6e3f8875a901f163c11288039e861f423abc7fd0ead1fee089810718b91bfe05686ff00dd1fde5b3879e8f570f843c3c06f0e4f1e2c37fc7fd0e051bee40788110f4d1bce5af867916c51bc611d828e8d8b18f454d46c3900e107e3fc87aa83bb14fc34e863309b902b63a0878b044e197c1f140238c32157435685cd0b9e008c2108419083e02b4378869b0d861b043628fc903ba194c1b083730de61a0413382e3161a184c56f46f396c2184c58041dd883e108479886ad0aba194c2ae861903ba0b5c52841dd83ae075435686190de60774376852307ce2ad47d182e305d2) (ReplayFast.packedGroup 6 0x37e45e6902b1a9606a402680050f161a1c3408e0f1c22384c3168589063240ca815c04d000a15c40cb902aa0732f3402680050ae2061c8154181a06a0c340dd8065030140d602680050ae240ae3c583e084bb09741bb41818302049c82c4ff58aba166c20dc6ad0b99106600285710f160f8c2398ab31562070401f84b107b6143c76084dd083610647fa8e0b00e2183c632c70d18ca163a812cc650e193eb62fd8fac8f171e2c3fe87030fc5408e307858e831f04940c781668e2b1fc438a80d8887b0ff426e44398872133421e40d581aa1c4e3fe87128fbf1fc43ef500d849e152c20985b68eaf1d5c1544e09837641fa3b7c6d70e83143c293471f84e60362068c8110ede0d62002c0d11c1237e4002805f1b72016c6458dc904e615f402e8d4b01f60fb47038009832a00221f2c3af0db20f22169c3e91bd5001670480d1000a2f341698db91bf215f41f2871f0e823722804c5390b291d060308c8b008a03dc81887410ffa1c0c03790232012381a38fcbcd1a9606441698d4b1bf236e42be80450e3e381c23b83e30f161ff43818dc9179a1f8e08680728e3f2f348318bcd20460b4c6fc8db9008a415a2f3c62d0cd90f960c38df9179a001402283e500c206ec0b98171036a322c7038ce501ea0074036870d0eee1e5481090651c22383481c867087cb37e41698db9179a01146a583e520c62f346fc857d1c0e11dc1f1878b0ffa1c0c0c3807287cb061c811902885a72f34002804500ca018c1f280651a961f8c7038063191600142c18df9008a03d423b819915662ac438f85e7000633948068343068a08bc16982dd075a09c41bb82851c1a4244832500d85ee0c3c82a8e108fc701946a58191000a408c0318c8b00ca352c2c18df9008a03d438fcab3156201b438687770f2a3fc48328e111c1a0c3c1a18345045e0e2c1d6828506ee0b4c15b8ce50ce611cc2f343e59916352c2c18bcd1bf20f9483980f51a962f3464583e51c0e061c2c1811f0e3e0bdc1178271210a002238fcd4b20aa384418788408bcf00743f1806c87cb061c2c1902301ea01b438687e30eee11cc23d87951c2241941878e0d0ce619c411785370be21652002cdf9000a017c6dc857d1bba01746a58045211100166ee8df9008a2f3438f85e71c0e00146dc83e51a96403470343e588ee0f92002cbcd00c6322c00280f71b9100166fc8bcd0e3e179c70380651a9611dc6ee81af008a409400281650aea40ac70650259bf22f3438f85e71c0e01946a58ddd035e0114036870d0eee1e54812502b8b0640d483945e79bba01142f380651b72408c0d490288bcf408c6ee80451a96179c8158db88bcf065c2f3502b9bba352c0cb9023008a002c0098063191603d4036870720561fc4399815303b2080c1dd8dc8a07b15542cd86170ba140ae2c180450e1a1ddc3ca8ff11c220f9c6f587e308e640f27ffc52d07c11f8e38687770f2a0f7a38fcdf9008a1c7c03280611b722f34645818701ea40aa38fcbcd1bf2352c3f18df9039601146ee8bcd1a961c2c6dc80631916160c0c3902300da1c0c3fe87130e3e41a40318c8b008a0bdc7ff8162a0d308bc13880d8a07b339483485570c5a193c324867305660e5c1754ffba0d233923f1c1cb030e377402290230fc636e42f3c071161a179a3f1c06320d91c2e2be8b1087cb15f41f285e785f640fa068c0d101d61c2c5e68e090bce0fb40428e0707d600c43f145e79c121c2c5e680d10bce03ac0c381b703860fac7fd8dea8bcf03ac2f390770109179e1f683eb0bce06cc84947e3a13637aa2f3cddd1bf2352c81e83ed1c0e11dc02b87e31b7215f42f347e39bba352c6fc8e070b0608c413887e2a07b0bdc17d903c8ebf01643af903ea0ef00bc61781071b91409e0188084a03b016483b475fa04e1d1a068c70b179a38243af80d1030e40746a583ed07d6381c6f59095010a00c40d08ce4a12b061c03f81a119ca049c230901b1c1d40be02c903ea03b0fb40ca8e06a02f062467240d19c121c2c5e6875f07da0fac7038deb01a23fec0db901c9ff7381c3858bcd1bf2352c7fd857d202e407604280312135405e02b90169ff737e47038d4b08ee015c704870b179a36e480e8583046606f417b830f19ca38440928ffa81a338243858bcd1bf21d7c1f58deb07da381c04190951b9241046dc80d10686426c172902ea137118c67240d180b2034413a8e0d08c2383c70990998aae425e30d82d6a12b38243858bcd1bf21d7c1f58deb00fe020c1f68e071a96015c23b901d0afa0f8c3c887e10e461184707846319ca0b941a182f702ce048c0ab501d9bf2381c6a584771c1236e42c18233061e4252068c57d05ee0c441148e110e8e4074810400980a611dc1f181650f1e00243f8871501a1425624688a2a12737ac67284631c0d424606a908f9fda1e3a846c557211716042ca506f89a6133424445e7a0de0f8a121c5950a7e090c2f382928ebf1d7c6fc47e388ee015c3448e0f1c26155c2ca85ff0c3a186c7058e0d0aea16643f183e28ebf37743af8db900b215f41f68e070d061a247088e131c1e16042ab85950bfe186c6e48e0d077609d411282ab0eaf1d5c3a0508985f640fc3a387770f2a0f8c23b83ed1c0d421e1d5831b06ba0f0a3afc58304661d7c6a583191c220fb43418e068ebf160c118827100ae0fb470384770d12))) (q (q (ReplayFast.packedGroup 6 0x18e634e86388d8f1a6c36346cb8d361b2a366c69b0d9907960e981e483cf074c0f341ed83a607b22d2c69f0b491ace34c86b28d631a6435846b78d321ada388c3891e890c5e03283168def14547d645dd80ca410218cc3b31f8109be27d8f60815b014c02c8c8080eb0db41b3831c800b0c646fc80ad00b236e40298c8b00ea177402e826f000a021406e80e3045a14c60bb8016800b00146fc857104de11cc1ee87930f7e1f5c05680591b7201d42ee805d062e384433c8e0f0f1a1ffc3c187cf000200d40178deb185e151c1e984130a6109be18c8df9015a01646dc85dd02fe0c3413743199bf202b402c8db90bba01d40db826f86323772135c26b06be09ba2eec0ad1a96015c6fc44858e461f8438b42c981f620e2056c7471bf201d400287e31bba02b4703867f0d0a38447078e131f8e0c4431685dd1b7102b60568dc882cb1c4437b83d2815b1d1c3f18ddd0fca339416480051bf215c403a84851c2219e47098e0f07d237ac01581651b7218a40568e0d0ffa1e043e883d32046163c2038e0b0bfe3fd217fc59b0b9905963a387e31bba01d400286791c1e384c02e8165030e2acc558830d068a0d0c1168233077e0f0416a858705fd121616487e31bba1d1c0028df90ae201d47e38485062236e4338862920751f8e3a38165000a37e42b8832d063236e4247c48f207d0c66002868b0632381a3a3c1651a96405c6e48d4b1bf200143f18db9060238443a385410a8a0b247078e070c5a3fdc32747479bf200140b2857120661ddc3a3903f02be0f8c3c987bf0fae3e5470947e380ea00c46a58165030e37e400287e31bba3f1c7ef8e110f2219e423d87e11c1e1c8c80d82e502460d0c17b816a8fc700146fc85710d16381c3f1900b0592001434386812046383c7fe8e108fc737e43f18fdf1bb9404e2608ffb898a10da7a9c3b11ea51db602f8a8d0b0e0a14144876c9fe70b040ab4fdf80ea3f1c7088165030e00146fc857107c63fc423990771a9505966fc8075000a0594703868b0cfe1a146ee8e111c1e384c7e3862d1b7241ac2ee4fc780be10620b2c16500ea06fc44a4f95800a15c4314858f1c1a17fc8094f5b8eee1d1a407c6c10ce11f9603a81bf0062001402e81272036383c33c8e110622121482647e3800a1a0470886871c1e18b4709857107c611cc3a1906686331a047088589090a0c6480f476d84660b4e1828376859301d4002854705a505960028df919ca0b240b28db90fc619fc3428e111c1e384c31685dd000a15c417b83111a9611dc0c78ff307c517760028fc71c1a37242b8860904ea18a4112852f0e8e1ddc3ca87e507c61db42ee409d83b602723f1c2c900ea381c0e188948edb11cc81c475d87fa10aa3a1c585208918a613a8609101d14c67098e0b0a62157435686290c9118062cd8f2c82cb0b24002807500be1064708906900ea0b2402f84191c2233940028df90ae218046a5812508f60592300c00500ea017c20c8e110cf2383c0e18ab315620c34116823306860d142c3838b05aa0eb417fc377050610e2164c7e31bba00146fc85710592352c17f8deb0a8e1d0c6dc86811c223f7c2c7848f044e0bdc00286871c1e18b47098485203e3f1c2998e0d0c02410c705474380ea0b246a5800500ba37743ae831786323e5217fc3e900e90b266ee8ce51bf201d43a18db900be33940928ddd1b921d0c6dc8ffb05fe38442c4908504661f8417b83170eda0eec459833507860e441c582c91eb6383a7fdcce51bba00146e487431b7201d41dd86811c22162411983e9095a0bdc6f58ffb210a18b43f0866d0eda0cd4160864f0bae384c2ae86d50da2382c30789ac8fb3402c2c74743800a15c403a830120ae1a1c70887471c1e1ddc1f487d91bd6151c01587431ffb382c81a8e1285ff0bfc7fe5085800a15c43c883e0a107134c248507f861a01947c95077861a05fa839c30f20db162411750698cfe381a831c3fd0869416e3e187a9900a1ea23f1c7e31c0d4166097845ea01f04ac26e45aba01e19b2298c0050a8e0f4c298858f080e165c2ff85ab1c16106e2ae841aa0af15cc8415055872e0dda827d06504f640b24dec57113794116360866ca0731ae4338407580ea372280fc0050d0e407a81ac55d208940ce3ca8005205715c41f047e38fc600127cec0e5002d01d60028075092616341fb4bcd88ee0f8a3f1c68b1bb91e2e2b990308ebb1a0470841818a8e15b4304858e80eb381c03a8ddd030236e46fc8bcd0eba352c3c590590eba352c03a8ddd1bf240e4002858d024e0fcc01f815705ca383c70486791c211e2e3f1804d000a15c438187fd015a3824708475d9bf22f340c890348e1718b42b1905a80eb06046dc8bcd1bf2013400285710e16352c3ae848508e6384403a83e28ebb2f346fc9039000a16341f981a9000a1a1c3408e0f1c22384c3168563208a19242588e0b0dba183c45d470b809a043438541819bf240e45e6804d000a15c48158ddd030211cc1f187930f7e1d743c58d4b00ca0c341198345045a161c1dc8271021a383430482aa8f1700146fc8571179a01340c0847307c606443c544198b12413a0c0d02b1bba37e45e684190302352a20ccbcd032240ac6ee8df920722f3402680050b1a1e2c7f883f31c2216241878343068a19c47ce86730716383c29b86350c660bcc2a28418a057) (ReplayFast.packedGroup 6 0x18446a9878e824b1a243418e2d1c5e155c30d85948013001407e824300a6014402f8009040a37846e683bb0a5e389c2c48317046208cc6a7827105ee064c06c871705ea1cd40b18203024604940ec8ce9006206fc0a9452f87d237bc00280fd0486014c2bc867d07c23894714878f0f4610e40118ddd1c421034226420580a2017c121800907d200142cb852f0409165e029857107c21e3c7f680fd0b120c5c1188271009e14bc6a242059916370a004c00501fa165c6f5851b0b120c5c1188271001237846e683bb040900262b8868b0012351a297c0530ae2184c1f0878f16ce1f7c3e88f2f0b1e37dc6ec852f0a8a1a042ef8df31bea40146f8459780a600141f78ddf1c2a372c34086870ae2184c70e8e1b1c3e0f842c49001200a1e3c2cb8e190fbe177a13dce1304f51fe60298dd51a8a013c8478ff08fcb134426d84368bbf09dc2ef42059a9e064c02782050e6a1c5a38cce231c1e38443f245e18a721732121c051000a371c12187f90e320f3c2a3858d155a2abc1f785e103863f1c70186791c0238143eec4390eda0b7c1e083468bc3184c6ed86810d0e380c7008e050b1218b4802866d0bc237fa3c5c5a10e3f022c12345e18d7215b413b85e10fba163a121c05100be1e2c6fe8583046208cc1d888030e3e090c6ed471f8bba3f1c38f48038926216a121c6890d06380470185570c5a090a3c5c0510b1a40ec33f8fc71c051c7e6a481951f7a228a027c04f01b11c666fe83ed1bf5106e041883884f71a2c33f8dc31f8e3752056ce07081e40c2028c00516c201446408005015a32346448c8307da323c30983e9190e15f4114d0191e5d02b600280511902320c64480ad0a363d12056c6130c22182c6478c91208a324a028c71900a6001481980fd00a236d40568dbd07da36ec28d822908a21e7c5b3849707bd08a600286110c1636fc8228dc0815b014c2b8861307c21e3c3d184510a2e146c2588dba80a3001407e871900a640cc3df878f1fda01441f683eb0e3e1efc3ca8f5b01fa372c6e2851b204610346e780ad205a3512056c57d00a608a413d90451ba1014638c8d4b0e32001407e90331b9a1e2c6e583e91b8a01446a1805d0f7e1e547ad878f0f461e347c1857d00a608a413d8dd1015a40fc22840ad8a8e17fc3068dcf1bae1d7c2cd841b05ee32f4056441b80560f4c20384670836374a3c5cdcd0e3200143df878f0f4603f4249851b07de408c22884070bfe18343038dcf1ba2375c2af859b0b9a1ab43428dd282cb152c0438027049e059404f47199b6e40cc002871907da38346fd88b920661c641f683eb00ba31246f48ce31bf51c660028ce50ff237f46e38c310e323cbc401878a8453306411450458afe155430b8594a0871a043438c97192a401464c502d88ee40b2446cab3111941062ab82d690b7001407e8e0d0106216a81fc517096135466a88d54a07737f43458ddaa073103476450338106001407e8838a0633ed422647f98ff237ea816c195114533966fe867f0d0a339470150238f7e1fdc2254f6180ba3d82671c46319c5407e1d983769aa71e8c22948b9892635240ca88b89aa335446ab90051aa522e655988b890b72acc42d4f619ec20212407c19511291fe61f48de880a3013c6e383010ff21d7c0288dd105ee203c6eb4ce59c02381480284389053129c24d882880a301447018ce51ba93d1e3c586131e8d406e1f086070fb140663e8901796ce1efa806c4f50849402e3fb844c9c0f009c70350058c5a1d0a7ffc5f308713ff626685268e3315cc2be8dfc889f184406c844f0e321e927fdc5f304613fde1c781e89feb353423a8d549a87350c0288d4919ca35127efc2fb0ebd3f7604680c49f830ae40994fbf899a148a7dec47708f2380a7dac7a30f09383628d8dfa9bd737ac7064fad955a2abc26e4fa98d0232127cac40f07a53e467ff83d29ee301740be4f61801e05f27aacf751e5d3d1e4018f2e9e8b38443df478b80a21e2a79dc57304493cbe2a3858e9c2715c430983e11c231fdc2284e0f8c26182c7114e0d9bce19fc6f04e0ba03240ba703c40f1d9137e681687be9bd71a0c3458e269bbb184c3088e2099c3132c269843699bf028c00b40ad815a338463b8ce519bd372637183ca9b7313e40f34d4b80a633963df857d04e640b265dc5870461322e3408dd49863371c3098dfc985f14343294c1985ee05fa5b0c0fd0226320a559cfcf0a1a3fea37fc57b0dfd2ac60248b6090231a5479d480583a63d1a314c5730c511ffe2a190228b5716142d547f98aea413a3f8c3871975008e2cd80228fdb0e1c7aa47e18c0a40323e5c04b20610c0602c83008f9319e460c47bd8d2a3ef23ddc5091f7d1aae34a86aa83c3073c0f046bd8d2e1af235dc6970d751dfe34a8f708d4f1a5435346a98d2a1aa235fc6970d7d1cbe3bf872e8f731f2c3dd47af8f961f223cdc7cb0f5d1dde3e5879a8e331ddc38c470d8eee1c323ccc7ed0f311d8e3fc87628ee720143b94771900a1dc23cbc8050f2d12fe40884be8ed320443b447358fc21cd23d1c7f10f451cce3f88732897f1ee425f47bb8f7a12fa3b9c7bb097d0d663b983588ee31dc41ac47fd8d5a157480247e580a641923f1c54d1fb91f3e34d8f908f7f016461846b58d321ad23c9c3ad1ecd1e0e34d8fb48e8f01947d4472383a63cba099c1d50265)) (q (ReplayFast.packedGroup 6 0x151c3b5804f1e423c9c3048e828e273c1c0db8c0f009a3c9c0278f210ada181c2bb810f07c215042a3878f1db21e8c226840707b515de2b6901a809f06dc6078e83021a3c9c7788e83009e0bd4721404f8aee3b647938ef10aea06dc607804f171a2e2c0318713187238aa389c0410f2115de7938ef10aea06dc607802118b903562bb9006809f3a0c79381b7181e331c13b80f701aa3afc55b8f430e261f2c72185dd009d2ade06a8ebf156e06dc6078e8301ee011c381806e956f06dc6078019003e00747158d3b151b156c06bc2e1043d03560db8c0f1d0603dc79380d70006008476c83e71e2a06bc06a870300e503560db8c0f01ee09dc02380d48f9715dc3e542c7858e2a3206bce831e4e09dc0db8c0f01ee011c55787030e26035a557c1b700de303a556c55307a52a362a8821094d7154c7ca4a698036317245cc575117126967788f071173006c0828c5c916f0acc18f48ad836e06a4607488d80de2c34112485b86160d12407c1b70322303a12fc2db04bd200e309858e8ff3042c3ecc40f1c0e184c8184735881e0f744c641b7836e0fb479087351e0d1dae3ec83e08e6b06dc1f48ed91d061cd43098f2f0fa23bc43b587dfa02e390a3b5ce830c26063c637802f1e5e1f445b381b700be0f8402b80531b5a331c0dc811501091cd639a8f210ae23bc239ac3ed036d0096012824b041d19f601582c5042114be2b2821e850705bc09942078ab608720dbcf071de2081c76c8283010601e40db8e2b00663c547418b8d17160fbc3c8855b1c86087c2978ebf1a96331c08a8c6f07ba06b420788b48a5f081c76c81b71c563c54170852e840f0fac79081b71c563c543428f290d163ec475f41b785063a0c0db8207022a3c1c637802504963bc41f58f210a92184c7d58571066b3e7c3e9858e840f3c1c66381b71e2a146c10380531de1081e14180eb1d060fac7788e131e4106de19a81b7037a081a19aced90a5e3c520dbc1b71b5a203c78a4207836e36b478a8ebf03360a0c0418894836f3b6414180eb1e2a3a0c02e867d0e6a31bc08a8cc71e0e146c3ef8ebf077606b40db87310ed6081c0ec84631a7606cc3268f9305820bdc19a41b7805a154c7cf8463042234ec16081b71fb51f7e3ef8e430bba0fba3efce831a963bc2103c3bb035a081a39ace83005a154c125820f0e7a3e841e9840f1e0d19f610482831e2a3a0c018802f00fa34ec637826b0496068445642839e2a1cd478a82830cfa3c843ef81b31a76118c1f58ed88fbf017404241b7836606dc75f82c51a7519f639a867c8fbb184c3cfd0190b1d19f6345867d1d7d1cd601a80310a5e3b6212fc25f04310a0e1418735198d0a0e3cf8c6f1b5a3c5402d82831c86015477884770afa0f8c3ca8f5b1fb209c411242839de2016c16f8f270f3e31bc01780891b5a3c545c68b8b00ae11dc2ba83e3091a1e347c187dd1e420fac3c885831db238ac1188553005a0f4c1418407018e344c1cc82688fbb3c9c741858d0c1218844dd479f9de23c546d6879f08ee123442c479f820e3a0a3c8c5830ab608cc118821f1ea6087239ac2c91d051c662b3821e8e2f0e341e1871586ce09b2027c04f1b5919f602e81b7010919de75f8fdf1b59197601982188bbf017c04245979f3e08422bcc085001a03a2297c4631a750c86193832105f62692242c05b0109113e3438f28885f052c1ca84fd03d110a608a8fd8883700b47f9821087bf15cc7a343dd8852131421742f58afa016413a8df885bf0a2c65d418f9eaa381a0b3c67708ba18d4099400980122d84002405180ae2f32004c00900a2322420d82df18f6015c1ee8c8d08ee0f7c7e38c971fe21e4417a843914d629a402f85870eda08cc17b818f18ee00c416e8085023a06540f18167024605421efc00919120b7c63d83dd191a11dc20d8c85033622da1eec0510012106c5358a6907da323c1ee8c851f8e325c33c8c950fba32621eec00908720fb48218c8e85bf106c0048c8900a2017c0028317192e0b7c64683ed191e10e42c38233061a3ea216fc317192e0b7c64785dd0d06321216fc317192e11d428d857900be0b7c2c38233061a32140d688b685bf324c3038e1107b909ee19d83c28487184c42e4205880e17320b4c027081e11343d0879f1f062d9c7c8412585660baa06cc5890461035e06c800701ad002602880091f8e090c0298005024a0fb42ee81690f1e0f841ef865d1fea11dc70e416980be160c118827101fa1c52092c00501fa01440048fc70486014c02f8125038610e42c38a8d046609c418687f902d20f841ef85710cba389a0b4c0fd00a61e3c7f6804f1a9e40fc7094125800a03f4004824300a601440928e151b9615c41f0878f1fda05a41388277151a38620b4c04f1a9a058e0db9076824b001407e805100123f1c12180530a3609ec55b8ab51c4e049433d84750eda38944468e2905be0f040418346824b1c646e64009800a090c028805f01fa00241f6858307d608c4119827105ee049432a83170872176482281631bda372c6a68e17009e103430887130f3e11320b1c0fd00a6146c0b18dc31bb2378c206844e82c7014c34481ad1aa211dc027848502d10496028824300120fb41f58583000a03f40298439208a04946f68e1d1b96385c2bc840d0c22402c1f04125a08a146c0928de71b8637646f19021081a) (ReplayFast.packedGroup 6 0x1c043d84dd3856237463218d58979b13ac3478bcd0d4d373e1de8f4d0d51373636b85289ab30e0c6ac4dbf89ee36fa6e5c587045d371e27c81e89b8b17c41da829100c60a4a6dbc3991b6d370e11580df051d370639787b09b7f1b746724dbd8dba14a26ddc6590d7936de27c8b8c9b6b02d40f2826d04ce05246d6c561043d356616687631aa7201c3534d51875e0e3436a83c89a9f052c1774d4d871a31ea6a4c0b51ee5351e320868e9a8b130c7e74d4389563f3a69dc5db0fcd20ce29b883299d314342924c9589f23252672c5c31f09338e40587af0a39332e607863d10263ce40ef4cc78b8a02e41364cbd89d61dfa64cc2e50bad1f9e3f386be9553289c0c88aa8992f1e5c20a4c958dc63f8a649c39118f53246050864e991f3dbc1664c8d90263ce43bf4c8b85e60db41344c89875e1b6c1e44c8789d618f43534c858c7a1c42641c68f1903083440a4c7b875a0f2263bc3ad052531be27c8ff698cb199435e4c0f874e196c35e44e986fe13a404d8bcf827a07825e6c20d100d2ef62b2821a976f201c1068692971b02d40f54a8d84ce08fc2e648ad8aba192c419c53d0b99203e1d587df866e3cca38ec03d043119f62ad821a8cef13e47bd45a187560cec1e3452d8a5a168402c8057176d16862968bcf00aa2ef2296c049009601346ac444f8aa6009220dc1b318910b9e019821c85bf068c33e873900e50a360308f3c844b15f411242898c9e19241599054836f00940818832823704a415f407198320dda028c01f020620cc61c404f8ae6152440140039de23c1c0288e2b009e000c0698e430afa06dc607801f021e3172028cef10236000c16f8f210ab60a2469d82e700a201c417182db1e520a3410e84671db214b47d1428d8082119c76c407185be3c842ad821f008200e46378ed9036e303c78383dd020a103c090885680a30b9c0db8c0f051234ec00e82df1e42156c027857f0006034c721857d0236012c5c68b8b001e087c16882e305b63ca41468dad031601c43818b6708ce014476c83e71e290a3600a812f0c7214fc2d08377051a19dc07442e7836e303c1448d3b003a013c00180d31c86012c75f81a320510a2616f8f21009e046c0db8c0f0006034c721804b007a2a3475f8289024e0b9c38188ad0e3a01c2173c04f0006034c3ef42df85ce106c16f8d3b05d20b8479486851e2a070432088ae85bf0b9c027800301a6390c0db8c0f00960b7a20dc2e7009e000c0698e43036e303c0258ebf08360ba4227471d8042006c76c8c6f01123e8a173c1b7181e0b9c0d48ebe85cf06dc60782e705c2067469d467781d63172173c187101e36b4173871d1a750b9e08d8003007a049c1738219002e14b6680808904d9046e0db8c0f000601846d68191000601847788289009e034c721811b036e303c02582e1083734ec16fc01d2051046e0db811b0016087c2b383f28513013c00180d30cee390a08dc55b009e0a2416b40d380c60b7a001c1b7181e331c02380031db2008420d852d00dd000e08d8e43179a3c541f38f210ae606dc6078cc7008e3bc478387bf01f21e3c62e8fed0006034a5e6c1b7181e331c07a852d036e41746074aaf85821f2e0e081548c9b159c020821c8a9f00e410e441b8836331a296c70316ce046c72187bf1de1106e0db80f5181d097e3a2832300dd056601e8a8c82371934790811b1d7e17746d681b7181e06442a788948237153c0db8c0f198e3a0c07b804704be38ac00f8aaf0e0e1ccc08d8dad032e14b416082c51a7631ec0aa411b836e303c0d480650c9a3c840db8c0f1d06097c715801f198e011c07b8aaf0e0a3e7c1638f290aae153c29682c1058a34ec093815918de09ac125811b104505660ac80371db2154c20d425f8c9a3c8412f8c65009d153e3268f2104be153c76c85591799153e0c3864d1e42097c0db8c0f198e3a0c07b8047009e00843e58f290a9e31dc75f8c651c5601ac3828f9f04220b2c69d81c108c23c5263bc1b7181e00840278aaf0e0a3e7c1638c768f971934790825f0f9531ee0ec83bb04051f2e820804e8c6318c415f4159806e005c1ed80ab02b114b60db8c0f003e03dc023806b0e0a3e7c3818b67042214b40db8c0f008e1f2a63bce2b18cb156c16b4727806e1c9a326ccc704be06dc6078e8301ee3c1c08f824285cf00f417382190732193261cc549004929a62b3804107b51dae1d58f6484bf331c741804f04be3c84144c61b1e55097e0db8c0f01ee013c2c3825f1ff606dc607804700ca3bc46d68571032e332a12fc1b7181e17fc07b804f0b0e011c5c68b8b1d7e1dac117823305120a14778801300161e44715825f06ee0b4415f8537043d1dae75f81b7181e17fc07b804f0be61daa12fc1b7181e011c3c88e2b04be29a463747918ae21e423b5c3050612013c2c381b7181e011c118801100163bc42b8876b1c561e4600f85490f211dae5c68b8b187229a4637825f0ed529a62b881b714d2303a61cc219043a0b6c29a8c31848e0dda60cc5a1048d2f3616b804e96c314f429a864e8adb15242b68609066a009255bc12705c2055a4d2c10100dd013e0db8c0f0e2631bc793804f1e4215b44d242e9807a0ba429747cb87c23bc23c8cc6500dd1c4e3898ef08e3b06dc0ce8c0e8e131c74384476b84b20dda389c1b7181e0134793804f1e4215b4389803b1db2)))) (q (q (ReplayFast.packedGroup 6 0x62c30c8a2c8317157c0ea81d70ba2027e1eb8016813b166c37a404383aa074c0a940258086009457980070cfe2c04342818a80870094579903b058e00645778a3d09b6074c2648043006a00cc0188ae3155629f457584271c0e103c3c4873f04223f1456f81c3116a04dc47a4043804a2bcc81d82c7013a00645778a3d000e281c04f89a50416010c56f42c78a8e152457180411555010e3828f9f058e2c041658ae3008600f453e846715fa18b4171864e808700640e98aab00862abc10842cb8032010401f8aab14fa084416082cb0cea2bf2163c3230fae15bc2c785ff0cf22bf458286ad06e60d843fe85d704a30854133420b84161a04580420b8d0e062e57e90351609027e0268ae6813b40ec00c8aef147a001c2a0855f0ac215745718afd013e010c55581d3013a1cf410882c705821f2c56f409d9f42027204fcafd15c600c42338a7c813b29ac5754025800e02742aa80250b29027626d84d10afe10d2036c5390ba9009630e8b04800f40ec0128af7147a01b457180411556094401a8a0700321f8c39d873d1f1a0c8c5758411020a027c003806e80db009451e8af72076152c209818b04a22aac01e8a7d0066281c00c83d30f0a1e247c6870d0416040403680070139082e01e8a7d00660674503418b8992136c1e7842d004a28f457b836106e609b482a4025804a40ec1058a1d00660d841b9826d03162c9c52a90330e6a2d62105c0252076062c52a80190206082c5bb903f167d082e593820b1572156c08183d90e062d9c55d8b3f0f7e2b4c2c185950bfe05a45ac43d982062cca105c44f0e7a3e845358b58831729540209033041501ae3ad82ac809301240c5806a841700d450e810300822ae400c83d916661c143818f9f16ce083c1058c390aa20b045bb8b8707ce2cfc5b790610c9e18b45c54b3380de2aee0268b3e810f021c078809e804b0d841b9826d2076009455d824f09b61324599842b14261044085886696672aec12781d3006a00c45998a83166f076c4784b338992136c01a842d20cd2aee00c89f7006a00cc0188a45206628dc55d8a5107da28c45228463149d2aee7d5873d1f4240e45264993a0620f4a012c0251492009482b903b132628bc00c80f7009a01bc3828f831f3e2ccc51b854d15752cce00c81d503ae3e8c83249938032264c62e857d01a628e255dd033041e28da4c9c111149900960128abb09b613242158103049e01a41b0837304da219a012c4db099210ac0128103049e01a481d836106e609b44c988678242219a4c9c04d020610448208b550082183c3c88004804b40ec00c89930a9a009402681b6804b00642a680250e763e34081824f036e001c04f8abb88222cda4c9c24f20ae0d841b9826d16662aec30d89930c220012599d05706c20dcc13684db03aa13240eb8fa30ab610b4127898d212e104c5994165882605923accf9f0eb141ae0888103149941a61868feaa0cf093c82a5065948a152c82083d2a0bb4094037505789b6134421a427784ee03c4154505588262632827c275131140ce827903314a9413e125824f1571410e3778736a0834104208840d148941065268413163d40fe2b88c5ca07707540eb8016a067093451b50078402401a816cf73006e3d12814c5bd0b7214fa811c6450c8e14fa810c53b0a66193a80dc511210610fa80bc50712dd402e421900783ee238a802c0e108713fee1a3831e9feb0e743594ff388ae12642364e0189fe38027a2c4ff1e893f7e1d985150d950d5619783549edf0dec14a8fde859f3dbc1674dfd89c61e6c6fe4f5d89fe3d727f6c511087d38be1ca8e2e8f7b138c67187bc9fbf08e412a4fbd812604627d4c0a108bd3e462f88f9099031af46408d47865e351a7cac65908fd3e461da86cc8f6b1ed479c8c849ef713e47a54f5d82963d127aac0b71ee53d1e27b850f0da6149a7a2c39d03d137d627b8df49e7b02dc0f34f338dc614a2716c4f71c593cae28585249e5313943bf47f184720a5c3f84f278c860b32790c45b02653c561c88f849e0f0e2c19e83c69de3018c1164ed9853208e42d9809b04a937ce6f988069d7f0ebc36a83c69d071e5c3d4841509723832721c403012138be0a581e48fcf11043f34e03875a3d92397c38509d2190c397880d1c0538b63708f849c5713bc354474189f21d02713c2991a75046e31a811a9c4b13dc3708fe29c47084c38847418db61d0270cc0931c313886032822c8437158410d4e1d89f23f8a3f5ce030fd6078270dc415096e147270cc13503c9385e2708e1589421472708c5650ac21ada707c0b71ef93836250846c9c0b08e414c82549c0716d427786aa9c030e747c24dff89de1ef23a6c3fd08490d56320837b06aa1dec1de8351069e095416687630e990d563a5876106a937f63d78471081a14726fdc34f059910ee2f980e3087537e624b863d0d1d11fe22b849708fd0d5612a8355059937d636e8fe29be7107c2364ddf8806377a6f8c5bf0b7614fa6ddc5091b7537be32c83a30d7909ee1d5827a992f1f9c30a84b7192e1fa2408c5db102137b62838c0e9b6b0e6405a81e50286052403b8d011b6937ae22b84970cb211b437d86bc9b7f0e6c6df4de989ea148a6f0c0b11bc1379e2ed86be9bc3029400b4ddf81ba02426edc5290a46143c3734dd9897e107c204c40908d1375e7ae86a69bab) (q (ReplayFast.packedGroup 6 0x1d14080800709a2135c02f805b00ba122c41c80511a2218a4210800903ae074c06182491a22101c00386290386090c2a9804e820304042268745801600bc012462983a6075c13180c2889b136c2688aa52075090e58d8ac31a9629ba027c02d009d070e5558ae3005a070a080c243008604040038301840a0fca121c00709b6134412186170869090e02183ed140e0c04121857f20a2001a180c0070aaa0f62165c02d0aa6083a121ca0f143e0bd450141c3800e074c0eb80c50186101c124826303862aaa021c04320ad05460fc88908087001c822804302a2001c102c55f00763f5a0a8c06907e5010e01287e500c6010c0a88a39158e2b5c45c8aca82a300943f2806300860544030804500a215cc10286290036007451e8a49146a0b2c52c8a3104162c442a28a410e162972102c573004a0114028806f0e063d0c79d820504ea317457342058ae6014462e8b4282a30094022805115e629445678b7b003619d2021c0250fca018c028804316762944567801b2091010e0128045001601440a88745064601bc039801b003a061c0218a3082a31f940a88243000e166c012806100c60114028836109920c042b88c5d07c218a400d878f0abe28f452682cb0f46184c2c287dd02b6081422643018fca05441218007004a01840318ac715423f9c5a485850fba2d32121c02500c2018c022827101be090c59d8ac70f223cea121c025008a01441218a51159e006c2be888c84870094022805106021e4479d824315791e46012804500a21d14191806f00e6006c3c84301949a2b2c00d825f1e750b2e51a8a39060229820a8c0070c3200943f2806100c601140288069169a1ff400d801d0596294451a8a39146215c45888a4102a20fda3fec051004a1f9403180070c322d343fe9049159d1ff62b8805118b91f762cd86c10c3217f23abc0390ead1f2e2aa904a8f23064451a4787836602123abc56104c60872023c1d3200e011a39dc11500491c4e2bd8ab085bf0dcc1b081d303ae0314064803904d1001e5ac84db09a210dc39d8ab9000e29541b9836104d21d6408a8a1d003e03ac0ea81d7167e1d5c026806f15a61c0c0318b67002e00ec01b8b2707e62a4c2a982df162a177455380d308323fc43894757800e29541b9873b06c209a43ab875989b6074c26481d70192030c01d84248eaf1cec55c800714aa03ac08a8a1d003e412239dc00714aa07540eb8039002e1cec553875915ed1cee26d84d1086e2bdc02d8a1d02221cec0c880728e771d5c39d8ad28eb32cfc3ab8ad300c2352c53b475789b6134453c800714aa03be01c903a800f024c0778a77000e2b4c0318024800f001c50e804b0036041439d806e8e7b012c037400781de29dc04980068e771c0c5b387bf167d1cd64c6824f812a23d2003c05b000d011e0e9824f03a6011a155c4f307121aa2127c82d03f2211a0dbcc390eb20aa2080c025140e04044fc806305560d841b981b704da28744fb824f0e6a1cec4fb8a1d049e136c2648a130856184420889d08e77186c51647359406281c1b98369143e0a4482741b7836e0aaa162c2750eae0352155c025020227e45078063140615f403089ff13ee281c0288a19055609d450f8a130c260c040c78a29141a1614162859b200228942a287dc858b284c50389f700a2136c1b98361099209b450e842b049e104443342ab93f2244c06f88388203033c5038117059103be06787e480a300940288a3d020203bc503805b14d90146086810701f627dc02d8a2e808f402c4404025808e07540eb873b004a0142114c40f004e092c0e1c553009f083c7bc83d2804b009426d84c9008e08a4213804f02160dcc0ea836103ae005c019826703a61ff2027d057000e1e44012804f20ae034c2c3823104e2011c0ea81d70e76184c51780ff03aa075c00b8a37045229140168547006228c4162841914c215bc79787d30faa118c7cf875b149e084415581c305820ee41a342c5806228c451b836106de290417582c500fe2142027c04f0f961e1c02380250e6a136c26884c909ae29247d68b3b18721cf47d08e0704522c6a027c36106e61f2c1338787008e009400384db0992013c11484270216074c81d87fd80fe1f8e41788570136213a114c1d503ae1f8a027ca39146e08a45a8804f07d62942027d019009d08a60ea81d7045229143f1c035002d08a62be82f514b240f4528861304511f2e02381d503ae1cea3c8d04514a11e1e02381d503ae014439dc033002d01465268047004a0dcc1b08267000a092c81d81d300622cdc5444047804a011c0288735800e06de26d84d1208a10d2028ca5114322cec83581d503ae06dc0288ab4836f013400d905f036d19d60378b0d01a905460ea81d3007a0b840e081508c53006c0108a448a8315042b688650532220a2b6c295053a21a22a0c86310e60a8c438444f8aaa40242e843d98b061652165c01f003628da0c5c04d0f0e4182023c025031641ac0238a4d0c260b2a023c58d03aa075c02380519f460fca023c025031641ac1ec84db09a2132426b8fad00a215b4025804716862b1c0698a70885b14f42ea42cb83aa075c52482cb0ae201347d18a450042417479743d9803640fa165ca3714920b1e026879084170164314418b831616341f9418b93ee0094003837303aa0d840eb8fa304ce28042b68a1f0b36) (ReplayFast.packedGroup 6 0x41dc4c550958a7614cc32450898b8a2ab27a4c3951e922a4e2628a92946b1b6451a9085072a02d407080dd21110a6e41c89190536244a318c0b70c61424e24d89aaa123419c48c46ab847218f42da86aaa11f0e54844ca4f03c93f267e48927053620ea7e4c295054220f251ac5ef0a2a28d407080dd149e3f2450350859232080441c4a35872a17bc51a50839236110c41c507f9bfe212a83bc29710a941ae05a81209d5b145c756906b103d091e0f68017098604ca047c08f1e5a091a835c1ff1085419e4898295122110fe269843ea0cb0bbc3168a508d23129c3484a519692294223ec50508f941861c38a5c8c73130c31c47498e9238126d6c26d007a36b282fc33b0795417632a84550921390e1d583c88e93390c3a44ca985ae15fc654505789fe056a325c5650c95013e824804e80e3005415c8070a0ab18347375053817605240f2504186220d0218ac315208130765cd8c5b034a3072827cb231736041c5eb504b80660212824c015002603a2823c35b0d6541060968635057d2f3e1c084ed179d40ce27e8149206540fe4b481f511d13d367a686a4977b0d942a7475987321d6210dcbbd04361ac21bcc379059940d62d88862a06702f40f3503186fa1aa2734c03b1cd1406e09d8ff2a03310042e8500b9e8a40b40ab500987360dda800c12f09b93fd62b1864e9fe315842e64fe78cbe125c3474fd78736172c688826e9f8b170c68886b09f5b0ec47b64fab88ba18e27d1ccb71cde03dc6014fa1802a003c0624f9d8c8613ac09d8d589ef31b946a64a0f8706283a395c13d0e553dbe01780c49eaf14cc2fe4f5185720c7a7a7cf371b753cee33586f69e4f204c6dd4f078c761ada75fc62d0cdd0d2e1d9834a9d1704f432082cc88d7115c2354d47892e351a721cf3713490a1e31690210cdd03ce14380f29c5b04ec6864df18ac237c2715c2b906ed389e11d8f631c2709a4706c0390ab6087a6f8c033043d379e7b48dba9ba304f47934db589e604f46e8471980821c626a7c3ad07891cae39582cc9a97003c00980849a2309b4134852f807214ba665c039006e0baa56bc39715ae0f1a64ec3ad0e89325e32d8c8298cb15241084c3b86f60952616c74b04a9306600581529827004400580c6979b16441f94b9d96de00cc1754b8d8296153c7174b8b945a14fa5c3c55b0aae0bc2555c511155519ce29e85390ce52dee2c4867296ef09047214b6f85d62d2410e4b438a72173a516c69d14592c9e2c38232946b14545a18435098a100c51a4ad7964e1f92079c08f183103b60798ad701da03e461d4b598c5a3dac3244b5588b613725a8c2ef1692137a2a7cb490a9e0baa5a4c2eb0aca0bba5a1c5150bde418a355c38704aa32e43554b3f870e321a0bdc06102f52cce1d78b3296770ebc36c8f0684ff0ea42ed827e966f1cb440c4b338db229ba593c2e51e892c6e222829f0752176c64b4b159fb2002c6894b1189fe3d1417286b680bf016c02f828e94331a641c98a1904d2132417186b6961b04e47f94b0587b629a401d82668c8f0e4c32385c90d612c0636f83ca957b160455e866e95fb37c4520ca410a7d2bde2638a0695e717ec37b858905212bbe159831a95d7111420a414f8726053c05d81e495cf021456f803103c92b8e4008f370f212b7e017808495af2e746098105193903ce5ce8b9701e62f5a569c05d02f52b3e16b85950b021b3a565c51108692b1e1b682668af3016c2bc4ac3875236ea55ec5370b29065e7598da1032e301a55dc05f01b12ae6149828f0b0e2ad602f8232956314244d24aaf80ca406a556c0c109fa1d72555cce109152a9e836822d00ca1232552c37d0d4d0d2e33586ce84fb0d2c13e4aa18caa1bda537c5ef14dd1ad62e086b4952714542f7843494f305cc24648b586ca22d253bc4131d1529c634f823f06ed1d66060875894df14543664a6d81ce3e72535c1d5056a3d42530c4ad0395085610a814d05e1297631e84a51799296610482ea94ab3f640058e6894a319241774a4f828e053c00b4a4d8aca1922524c145002d291617682ef007a0872520c4010b4928f615a80168eb313f40f642918522018c14944db8992136c3ac842a947300ec1fc4a3583d228d40f54a378072081a031c063046528d601b80c694630e54517c1eb03d200dc7344a2d856e0dda514c5370a6619ca50cc3931431085e10b826a944b00ec1ed4a1f80be08b250ec21504d5286613482d185a20dda50bc74f1edd283e2d78e2a941b17942f5853e940f0e540f44a03847609a2500c3a91c4d27fe3c78db493f303fc70949f789c238324e8c5071995200e2b88802934b0ea46f3473b8a0a1cea2b6c29b0ad9012600e804882cb03c40b248b5872a353a3c8c3a70f21011e28b8046910300b4556422580b20892439c3911d7d21a60da907e8837017420d486787322e32432c0571fe1218e1be8f4e89a330b433c86810cfe3aba16cc2d909a111362b1844c8ffb0e4471647e589fe3fd23eec1eb205a031a3c8c50918c91e3e05a8e2e83071bb40c147458dbe3e2a39dc4951ead1c9e1be8c868c6313f40f546298b4e188a26bc03703c6414c39344d1825218c2226c03f07b510862ae9046848701642bb41019f063b22027c0610309010e0808043009e285c26884c91426148c28d891e809f013c3f281c380b61cea027c7452076))) (q (q (ReplayFast.packedGroup 6 0x269216accbd0c8637ca15ac2b505aa145c51a86e909be10cc28049f980a627e257bc0e516ed0af615e8faa94930dcc02185a706c209b2520c01f000928c62848dea864305741904a2580c2312237fc0590dfd153e1d18c808867028c27f8395023e038486742d5856a0b5426f8e0f077e048408f906b014602bc07180e10a9e186c3c58a2507e63c5c2194a2583a60b8457b82d08a9f0484051811f01c23f341db4433872a293c51e82f285ab137c16a906b05690e5e47781f311550ad615a871085ab28d428b82d50c3217ac2f2854f072e1b7c51882d50c32153c2f285eb0c36137c5ea80dd01e604842198a1989f643122a7c2b509be28d428b8121023e038406e87110dd20e541e18365149e153a388c8950b2707cc46c45698a2242021b4c36901950b5616a82b509be3f3421c80dd01c205441dbca4f140d0b561db861d05aa0fda281c4a7112d0ede26f862117aa0374070838b146a3f342b483fd0eba1d3421a803b0ab2140c28883c3147a0e7c1db8a4509c204d431d891d1bd624922b4c62107160b542c8859307e219345208e668a770e1c3534369802a054a16ac36905aa137c51a85170c3a1ba42e08a2486d30b5430e82b50a2e1b7c1b443b7871604845de83c286d312c41f98acb07fa2bf216ac2b5146a145c31082d50dd23f342588a550b22164c28886451e5a14fa16ac38b09be2f5406e80e11f9a14041e1836519961c4486780ca856b137c51a8517056a18642f985eb0bca0da419e83390dd20b5408f80e101ba0edc50c9023024242b412c8c8a85ab0ad430c851706d228d419e86e90be62f5407982d5214d140609084de88670e5c85980cb06ca0e5c01d90c50072408c264856917150da65ea82b5086610c426f80dd01c2186428b853b06d21e3c853436987261e3c36f8f650e2e0d941b480b90a0242b45a8453b97aa137c06e80e1146a145c29d838b1eca04841b28ccb1492153a663c9590f2225ba5eac11f09bd2dbe008800b0195294656189128507051414142b58a2e28d415a853b8dd23d7485342b589be0cf4090811f0112038415a90ad03990ad61c584df02420cf41e183651996047c07083670112203c29d83fd198e2b2c85682b48e230ff431083e71f9a109229dc38b09be048419e83c306ca332c29d814b0f1e2dba29dc38b09be048419e83c306ca332c08f80e1073e02244078e030dbe03ac51a80cb0a76098c85682ea8a7714ec11a8a51092618841f384ad0e21294631d90ad05dd1c4680181870ce242bc7d4851d14a21c444bb8bd50006103476e8e3105ea3b125eac9610cbe25f2388c71110023cdc48b8ded12491c4638888d894a319c4528891b081a39740018ce717b929465ea8e5519ce393a29dc53b215a2942801c5070a0a25fa7d4c7c10f863cdc79c8fa90e22261c6dd897c9f53239c6dd88ee89bf137c85d4e67a1520baa26fd0cd09be404c7a54b9b8a0e213207bc065189103c607680f701e203fc5cd4b958a22122a085c11102162e5221fc4cb087d030e008800b01852bf62af8a6907b6400c8634aad892a25f2520c36d056e2902122c2450b4908fe29f823f15f929561cb86b689bf137c865861b0c32295455690cc962304ac0a94aad87262ab458883c306ce41e41344b11867a42ea52ad0cb09be18641c985e50bd628d428b909f146328c43744a2d89fe1ada26fca2d219610cc21885f30c3228d4588838b0dbe203c1e1836506d2295486690b709fa1934176856309bd295652a8b2321792c4686584330bca17ac21885f30c36186451a85172092427c37483972192399c7d4845907e60f5429f4a3189fe430a516d0cb01e617942f584310be61864588838b067a0efc51884db145a14fc41083d5216d28c652a8a31104141e653483f29463074c51881e5098e41e2588d0cb0c3228d428b86e9072e2c4484f50d3899e136421a50d18716314a867ca4f03d10b5619c83b705a9427648c909d107117562b085d4848f0e545278a3d048d0a0e22d8282a19742ec86590cda17e20e216ac3970d32074c27f837705aa1ada577c17515dd432e7e68f4a90433ecc410507fa0fe20ea864c4ff1ee602243ee50038aba400c2ea4821905e07cc41050c7807e0bc2468c4a3092a2342295c52b1071240e32d890297332e645e9810b17cd0ad65b781c5056a0612862c3972187408c35b50c18946207a85fc1f711b142f642b8853909e218442f90b510a542ee41c904f83fa22525cbc8391647413c591810902262e5a85cc4fb084910b629b842c932710342a58992a16f13f421250b58b6a27427d4c1d30dd2399c27f8fa90d6d399e0e986e91cce13fc26e4a29812e236a339c67314521752859cccb019542c6059801685070ad4141406d8a6601b2857c4e509ce138c48440e989ca138c444400d801a002c0744a35946a1b64853d0a7123129de53b8ea2a15b00dc5244a25824228941f950ab92ca07e447250a9889a0bb2645c393191542068408434a14f07e446c415182a2227c0f988e282a307fc0a84a258abe2892852c03105e5428e48c832b122d093e04c824e85b7211404d882c85a30b6c168501f8d360acc80f48b191620cac45950a18ac6192284fd007108607e4416509d8542244284dc4e509c625da83bc4e515493f267e4907693df139427189ee946b28d42f78438a12f28f41bb5077932e) (ReplayFast.packedGroup 6 0x6060228b1d055a021c5a0840d010a00842a583d30f023d0c2ad869f0d3a19f429f85810b0616645a58ac9168e31541718b08810b0bf404241658d3e1a743624087808a109410c861d169d02160228a11055a011458e8b3d010e2d04019842506c6131c57481651496060456483df14e6016c0424181843e434a0b2c60d0a8e1f840b285d5168a034c5394087808a2c7415684250eae08641218a4b15d217fc1248027081e381c3c28f831f1a1f4c0438a730baa034c0c08b448bab332c0c74085822a02246898085002e050c0f445998ad615fc2c08b451696166431587cc8b5b01743c345a98206012c44642ad808a2ce2121c69f0d32175210fc4d9099e16b210cc69f0d323fc2022c425043e2c841218a8505d20bf45928571190208645238757165218342c787d10faa2d9c3ad8ae502260ab406b82e10a661c7412482a904e21efc8158ac5008a08c2156cae506c60dac34c82ad160d086604982fd043e090c54282e9007a08641708a9e8487087c212869f0d32090c59485610b9a434c30c8b348487087c17e83f3048614cc2b285a91662382c5968b25026a3f1c3438a808b53087c17e8b250a8615c4590860d0b1e1f4421284d9099e1a6434d85a921a62b142d6c0d3086d090e17e821f164a090c6f58b308b532d9c7a1902f1716198c33287cd138616b44dc4243843e0bf4592854316421a7c34e853f0b121614562824316550bf62ad869f0d3a14fc164c57f21a5087e212869f0d3a1a6434d821f00560b242a582fd0ab6192c20689b713720f4c29f87810ad615fc2c08591136a180c2d48b8f0cae1f32325c2fd0ab61ffa17ec2c9043e00ac32585650cc20bf42338b5e85fb40e47ba82fc8cc3119c5bf464b8592152c10f802b084a1a7c34e86990d36192c4b48b57081a26dc4dc83d3136a16a429f87810c0615ac7a18b7d0f9a1bd42c28ad11702198481749698c960b2421287ff081a18344da47ff843e1a7434c87fe8c970b242a5821f00561a7434c85ff12d215c42c787d308ce3e0c81c864a92d317fc164854b043e00ac34e8b57081a0f4c1f9878500661f6c10e82490b6e28345be42c9843e1a7434c82c916b615843ffc4670c9719245af42c9843e293416484671712434c8228b7e8593293410f85710592063c309846715fd0b2610f8a4d08ce0b221ddc6f521a50bf62b8860d1e5d0b265c4875714bd087e10f82fd05920fcc2ad81590d3e1a745b289690b2214fa164c2fd043e2bb401e82c905c206f438e89b104310b2621282e916be2c3c164868916a50b2632582e9007a06fc16483ed16ad0b265878b5b06c60dac34c85710ffe183c3ea875b059203ac156c3c3077626bc4d485b505590b26042805b059229d24d8c15502ae02d46a5464b85d22d7c34f86990ac2173406b8b0f0c961a1c5ab464b8c3a2d9217ec21f084a1a7c34c82fd081a192c2ad89b10b9a185c86949b18ab61a7c34e8af90a7e160c2bf8ad513470bd45c146c58afe14fa325c40f081a0ba432586c505d21d5c58b8ce716f11b165218a5f0d0e294a325c0d705c2158438e8a5707de0fcc0e08ec5016a055217ec21f098e192c17e815905c207041f9871d02aa219c76242fd884a1a644db863d043e109434c82e90d3e0bf45bf85710d8a2e243ab85610b9a297c2ff818e8d8b151c2b8860d0b1e1f4c3e88f8316ce306217ecb190d3e1a741b583710ab614fc2c18581063a2b6c5c882fd1345192e2128699136e13ac34d89b90d3e1a74267836b06e213541f7855b02b214fc2c18581063a12244d1863d13620e9c518421f884a2a2c4fe821f0d3226dc32586c493fb10342078a950eae28ca10fc42515162d2434e86990c922a2c34f869d06c60dc4177821f006600e429f89fd07e628cc45c857f152d2d261b1869906e215842b28b49152a2a6c20689b71337190c4cd4edd8d0a1a2c58c4ec580660b840de8e679a96055a06bc03d01ad382e7058ac4884b136426384270eae109210cc37506c6086410f856104d937ae3408679160e192c5964a278cf2289a55bc589161237ac59e4a81960e2c642338a80953f2c1c59286871659293634e8699149929ee34e869b10cb16243364577959a192c56d8545009a34c402085771006044456c87d10fae16145b3832315ba21940378073153e00740c38ab714f5397659c858f0c262ba2325c69d0d32192a328cd3100962ba472e865115fd39762a286791606161457d857715d919462b3869d0d320b8c3284e558b1e409439e4e4f8e062d9c8388b8a8c970b8c3254e0b8d3a1a6c336866f08e60bdc7058b8a9c63006c00e8a329be71a1c5af496986c60dac34c869b07861b9a423d09f207e211a452c151114a25a40f888e89bd71a045a54d318d3e1a742b3853e8fff1ffc673c6871711332e2b88573159132062a3854516592a961c88aa4849b09341074c21871e079260cc40d0a960f8400083d297ab13d47f1452f871a0f22162c2e30a5d069e30582c48347068c60381a71769068e0d781a31a612ef617b8f43205d2e2e2be8c208fc3104c0138f810fc12dde5f4819517752d460fb88ea95fb004c60c49958b662652552c6e10d651b261c886e10791102e1098aa4869b128431e84ef0d2a115c2828e170f821f0c3d48f3908d21a9c351834d081612fa280c3910dbe1ad226fc3b50d9110ce34b82390eea)) (q (ReplayFast.packedGroup 6 0x3ee41478f63013a099a4e1c50f0db60ebc36546c78a261b1a4e0c6591b3d17de28784f70d9626c4366440b8c7e0cbc20542618bee17d429f425b84b609841bb49bd810201ec00b49b988921fdc81549b7811200dc14649b18b0a3eec7c243d787ae02f421349a982da05c43ff49a5807608141ed85630d6d268e04387d31f3e30e24cccde70e4d25ce22b82d589d60b5206cc0d9063e08b24b4c5550b9924ce4bb8387125d23ce2c18ab48f7f1efc49948b983760d1245bc69d0d324282121c571048522ce31e899e915f14cc33647eb8712026c3f541b7849606da446c6990d361b9a3ffc0a721611f860578cde8847108c5d5818917751f763ed88b3065e22ba3edc33106662662126c13b049902762b0809c81df03bc01247d7801e3fa23e6d0ab12e51efe46d81f3112d153e32c854e8f3f18f42758a308f0f10ac4d244cf898e133c2934785871207823c0c29f075234ea378c3ab0de11d6e19b8fa48e7b141c4d24703875a3db237fc0b504cd1bd62158dec8de71b543c146f1866e22da362cded0d6b3ebc70b4433875210ca358cce304311aa61c7827a8cc316cc500437586ea1982346c4eb08ae04ec16a468786761e4a340c6590d1919f619e83ca8cf71b547c54663871a3222330c04504d1195e041811e8ca30e3c1e14293876a0a4a325ce171efe1c9a324ca3514dd18ae27685f98c823d622dbc4ff073a380435a85b68bab0e6c2e186b08b8b0e6c67245b78b861f722d4c6df0b863c52149c5f1052516662e18a0283db0e740f6454b8716152a2c6c4fd1e79162e31e857786fa375a2b9c083039915ae2098c608a970acc19b82ee8a870acc19b83ab0635119679c8cbc88573ebc28e42a98552396a214c50b091510961b383c287770eb4378432389ee3caa17ec38d07c90bd664b8c0e85a7143426e42c986722bba156c02f14710aa6739847b1ac909de18482d284eb14cc29c85d0849b23cc09c88ae848715242c7421f871e31ea07ac0f5021a03ec5d040f5993e03d45ec4219870e16c427286a8841707c444a41a78a9a09320b2d0a7123d021e2a48802810b166c7ab85cc809313dc5524045810a01245a980451a621c640b28b0f05c62d7c342867b010d0596341868b010f2d8c2c08b56810b021c024808516ad021e1f38044810b02140248b0f149a37ca042c049008a34c438c82e3010a162437980451a6202142c18086810b01240228d31010a0b245ab4085810a01240228b630e320b8c33c8b5e810f01245ab4085808a1c6417180451a6216142c0804915da2ce45af8acd16ae2d742a2820a8093434c0228a6900920fa404281651a621934267869b09aa1614244808716e22bc45b985c50c2626ec0c0c6591381021e26780450ace01241f484d51a6216142448a69010a05943268181010e0ba406b8edc8303133c022856700920fa426a848914d202140b2864d0d3a1a6423286490301021e5438a7f152a021c54e4181968e2e2457f8b91010f171430984751375021602480450ace0fac1f48b6b010a3ec406b8b7f08ca2a42042c049008a0fac57a83e916d62cf469885670d3e1a74589808507762b42042d01d05ea2e042c28b7c8093059402285670302069c06b821900920114698856b16822cf454387570afe160c00e8a4b15d22d140428ac8809308640228567034e035c38c82e303020594698856b0c9a092434f869d16822d1c54387570a8a007452582fd15d2184c0438e5d15921f543eb86f50eb60c8c5a282a904ee01241388a7315460c347784219830228420d3c181142206040228d31034e160c55b41a785fa0604022864d049234c410c8b3d15d22b242bf804b034e2d1210cc18102ca0114698856b16821d5c5258ae916122b2400d85a90d0209d45a585851689060634f80450d3a159c1dd8165008a34c410c82ad03022be457a87570afe28fc45c8afa830301146988219055a0bf40b2856b043e15fc2c28b790eae060462e421f843e0bf40b280451a620bd45c18b7d0eae16041218b8f00361bfa156c2c91435086610c82ad1412281417a8a20855b16340228d310b16059434d804d043e0ab417e806f0036090c3ab89a315f10bf60b28111020a2be43ab8a3e855b1c0c5de8e4e848728fc17a8a5a843f059456a8ad90eae22e451d4219808a34c42c28219043e2afc56e85770d022b0210fc0451a6216140b2821f04862c0c340865115c1090e0268111137a1cf210fc58d008a159c00e81810eae000c54a868101ae2c5a0c0c0450ace006c71880d7030108660228d310b0a1c64515868114160b8c5134165808a34c42b584d9099e059417e8219143618342a18a11086a161c3cf8a048433011432685a706ea0d8c13690d3008a34c426c84cf086e17e402d84288303294c5318681148505960b28069008a34c416483f682cb011469890d30b0e15ac0b2860d0a86163c3e88b670302044457487bf157d06060b2860d008a060432685a706ea0d8c136885d017229a20b2c045030234c486985850b0e0f9c0b2869b167a2bd45688b810c2227044dd86650ebd060602290d30ace1a745064165808a29a425484ad0c9a136426385a70856030405c852a810f15cc08886131ca9021613a85a8808b021403483f3010a011458e8021055a156c0438b410a9610341e987850fb60604124821902ca2d1210cc6030b6d) (ReplayFast.packedGroup 6 0x13840e9850714ea14744a587c11e963cdc2638ded1ea625620b7c16f002d2bae22084e30c7a16bc0ef88071012202c20f87990f5e147425b84b5082a38644fb4a798c7a281619682f49283129c2154149829220e23d6c64105ab37b432d83291905052684281492176053c1cc8f4b1eba052c19e82831c5e130c26080a9002e05cc248906506ca3d920a4c1fd210a3cc428b81491132228422182d5115216a46a8898114f222aa16acf3103fa228444d84e30efe202c3d788090f32110c0fe85170942385c25b84b50a0e0b544558b33026a2604610809315d505268428f31029228147b9844d0b52354405487ad128225e44ba8507166f2cdc39e47ad88863d140a1801702e604d459e87ad12ae24ec53cc5070d6b1ad439e47ad9e8a050c00b84e3088605cc7b980931e8a050c09a864116961eb43d487990f86385c25b84150b4e28b425689bd14f242341fa4b4b93ee11545a4c4ad17292d1e6fe8818967b110c4c2894312a60ea42888b3c940b248c798891b122a4214502869b075e110c65e880b0f5e05241cc81d30942385c25a82d5026a3fdc26184ad1fca2e5418a817302de34041bb4a059e6242142708a0512ee261c25084430a0e14743e08f371bda1aa44b04a05a10a3cc45028979129a2a94579c6a912b528162eb8443168a141c5798a0512752d162218957094219042568ef495e7141c221908515e6385c3e086a91e6e37b44a44af388860ea45794b41895a122a59ec5071c2e19043e087c31e6e1ea435e905d13ed2bce2838cbd14ea20042498f3715e52ce61a1865094a714dc5294b37888e1ad259ac0130016055a598c0311ccd2cb600a8129186119163229023141a2f3421c8fef00b610d40f68403149d27d6320813b13ed18ce319905893cf27d432d89e693af2cdc35e490d921a275a595c1f711cd0c8611d832086270c4c31a8b7a965301740c248ad915a3442592c39920a52c86321894e8fdb32e43f646c58a0e1b123c0c4430b5e1e02584c6d91f210c862fd83210e0527261da8648921b196c4e449039206243251fcb0912fd278e4f9865b13c5273e2d785b1139d05260a480bb184116ee2f986230b76189215dc69d057502fe05f8a6c8b77169c0218555071a28fc11d8fd10e0616ec2c180630a7e1a7413b4aeb8b5e2baa58ec6db17a92c662ec8434962f0f3c2344b13894e2c3e1988a4c9613196c4ae475b894a18f45db8c8481ef1bc407b875a960f3d144db8f728cf70ebc33d45a989fe16a2323cc870c3f3da46f6423f8baa170c3238645141a08fc2c8861e96071b8c10f4aff8dc23532537c3b30cd60f5a2f1c6d1208e29ba266c5e309992bbe1fe8aca87af145457740bd89fa074c1fe851114160f5c26e80dd01c2116c00b40ab80f63dcc05580bd002d2bee3f08f7295f3155c2aa8a2c95eb052c1418e2f0fc205cc03b81c695e71af435f86550bb215a2379c4ff0de52bc61d786d91f1d2bbe36586cf0bde1bb2576c0cf14152ba66ff82951e991bce28a86f282e305b40b887e095c3196457049a58a2a1b4a226c39d09fe26940f6803f089a0f6c2af8a2c95cb1c542974ae186621a3a56fc50d0a492b7631e84f08a4b13dc37085248aef18fc14a83a10aed17de1da85f695b712a4513852915b313dc37347738ee63c9a56ac6e30a5d2b460418120959b2b2c3608fe4855716bc1554ac98db614a2562c4f90a4512ce1c58c1a88df11bc259847084b309641684a47948e237a560c5c30da2380255fc32b065a0ca44634ab782861f82552c4e5191a37b2551c4f90edd2a7e1ce90c88da70ebc1c884fb0da52a7623c84751ae52a5e2869062952b35cc6c084751aed06ee0dd831106852a4608a8ade9517096c10e4a87a0263f8a542c3a91e7d2a0605b812094ff0e54318427f847209fa53ac4e519c632f2539c5d91595218e197837d10c61c3c1a78c8e94c712bc7e74a5f89f61ada52dce3f0d5a390252bc6ad0841294e29e85d0949b139431f82130efd28b61ce8a2c9497043c0394305861a0c140994a47997a23b23f5c1d51bc22922115c13503c1082e46c820b123102761d8823b051e08ac34c839b013a37840ea8e2a813b0e6c34c83b10476292415d809c84b7011412d43d789fa0f5a278c4f10fd5290e2838dee8c5704f431544cd8da213322d6c0310b5928fe1c68d4e81e30ed4078475b87561d6a1bac36306e901c60ea807086430ed4579422384460c8211fca0d047d28ee151903493630e246e842d1808a0b423acc5130de70e441d786d38daa26c437942e984de172c060875905d209aa2fbc6d30bed28e634c900894670ed41bb46ff87321bfa518c4af0a5116661cd85988f03141c3c04a2b89521232513c4a91f9d288632a8fe4943712a42944a118a0e1afa0f6c4ff03d923f647e81a1035606b45d548fd91fa2fa40cf8bae91fb06a40ce8d088d9b1b3447e8191033a334a47ec6cd175e06245e046cd834206ac0ca8ba48b4b06a40c88d76877b2024406874f0efa30ec1a883bc899b16e447e86cd098213347c2835f0b4923f61ad83671f0a13142d2410b815202ec00b40f18be21b3a076c0ed01e2042c5cf81031829025e04c809711f90046008800b0189282e28886528d4b0a543524a05997a3dfc70b4a038aae3e2225fc409097d26c64d886ca9403190423649fd8cd2199c29f409d8476))))) (q (q (q (ReplayFast.packedGroup 6 0x24f22e2c3890706237a2ddc1f311d916e62d789948b231644312453d8dbe13fc7fb902d0a79167e2538898812f025c41b809b10d901c648c807103fe2282122c561151501c6203807083db091407581ec8adb184454645198dc616ea13fc29904fd12ce1d584b2896f126434643bd89f2298a08dc0eb02350c0e02d8a9085a31e4c11d83ad14920e3416841df86f60ef20bbc187049901c648c81ff03be14640388ead02a2226445484b7074222ac0bb85d90d7e204c79c872682ef10e48028fcd01ba0edc433830280e3077c48c81ff0a3614647568151113213fc1ce80711e8a35247b983a1115604d444b809306f60d2c11c8295113a05dc40988190e9609542d38f071bf914f6288839d0fca380429e902116c240a47ed90570c5d15ae288864e8a7b38042dc85bd09fe17143f28511089a1912266c5af20610a2634c86eb1c021f942ae85d10a7a167c14444018b6615b20efc1df03fe3ab40a888a11132100445484b71156141c32544b79152145c537889d06560a8444b839910ce0bd454988a68803228427188991ee6352444b80711156141c1d0834b113a0a7c0bb434b865637b43bc832c80e32264038889d1a92225c14a823906f63dcc04988a108020cac368832d114e1dec2d98c2c865b0dec3524303912e226c19782a186fa2ba213cc0dd149d077e28b82791d5a054415089ef14de405c3748303127e25944b6896f094e0ea43de851d125a1f043e185f51e6e3ce44b586bf0c7a176431481de8607145c374901713de233c46a84a10f7a147446087c3073202d43d48f3903ca04d431e81df0ad611ba150c27902a23ab47b98071202e128449f896512de138c1d4851d0f823cdc0bbc5110d7e1af42ec8655200a1f840bb845b092101c66a48f73073a1a6428881d307660d2c038878b203e402a13cc2a112de145c75684b7113e22944f78959127e25b41d2832d0d2a133437685ef146a0d044a586691d4a2c2c31f82b1070620046ac80d10ed2062413c8302899b25944b684cd12d616bc2fa85d31e1117d61cc82f4899b17bc8028eab068210e47e680dd076d12de1508ead0a2e227c45284ff1ee6352449f896512de024c051892d094e138c20086d112d616cc14c84cd0a3a12dc20a879d0f2e1d4c3f48e050c2a0dfc2ec894b200a0eda266c7c30f8e1e5c37e84150c2a0fec53944019ee6028c6a484ff1c021f942ae84cd0ba210042fa8b61076e03847f644cd8f9e199c266456d85321852150c2a109c62592150c4050542232a202c959054f129c152c5070de90a862838ded053f20643d78e14848b09144ec82a51389091614f829713990886202824483db0a9c2b682a1138d00f6110803d007207b24edc51109fe28b457c8b5d09a6276c2484b5d8a22324259ec043167a29225adc4d11e1d2d5e244817515792d564f6851120e60c342484b538c1e3c2222cc45909192d2e5928594969305bc5a4457f8b3615fc30b85fc968b157417942bb895a0b5a07fc3ab057503e67d180f9022203fc5d14b41871a390a462c23b071a231259ec5a705bd0b461688266964b16042464aeb8982405255fc36d0266340216bc3f707e2156416b49e18a6e3daa4eecfdb1e89116622c866e8cd72514794893a852314441a5866b0522098232dc9e10cb62772462cf77118a09a20d2ce1304d9068e0d18bf1034a3aca2f0c5330bc12abe7328a8d1df618247814a8d8c0a183c77e4a3983aa3e6a519ca8d04d506960d28d0e93db3bc46e5822d20da2aba363d049001a055a2f4c26d0ac2099a26cc4d91595133626689fd0a7e17a436349df966a3e4a4edc5811d7d26862c083f681f339bc65180f917c5231601c8d1290ff07545aa44a38946229a317c62f092121f61fb83f10ab20f6a362c69b047628ca35cc39903d1193e67084908a6314c4327466992961dfc4b64531957e19a20bcc1790a6119a6199832f1189193e55f88cb0662276a2ccc6410c7a277a2b2c447088627b2263c32d13410c8631e846c83333acc6c1819917e10a4622c8fe482df05cc0b740f181e243320a4c6870641046e0fb88d901e342ec0a4851701e20a446a68687023615921bcc8451092212c17ac4a115d50a4626380f1164a0e640a4823b1e62074c4218845109211042508aeb10963d147b98f5d026a050c04980a9107e005c19786410522213428983b505ea28e43d882af0e020de2263c0f10292131c6a686870b32046e3438e030f260eb411d81d31e8a28e40da81c1023612322ccc5170acb0c8437244c7840203c41cc814904763cc40e9896b12ca111c2508aeb12da3d147b98f5d026a024c4a58641052225bc1da8a390dee3cec08d42f582e627dc22a8b408523138428b86b90a0e1bac70b8e010f86169c74140f1852242142d4884b029242147018687052216a40788793064e138417a887f10fa234c1588d59026a17cc26342f582924214701868705220bd2263cfcd1fed0bd641f8aa510810a460a480f11e620a443c98e030d0e16a419385d705ea25dc4b0898708861b1217acf3105ea2d144bc42f58a0e3cc4250863d05ea25244ad844314e90a461008399029203c411d8f3103a6259427084430942405c4b7851d098e1f044b68f371eba16642e18ded145a25642b283b10576193a078c23b0a260ed42f880f1069619a414844c78402128479889650886) (q (ReplayFast.packedGroup 6 0x25ec3c8866502be09e640a87b70e7502762c98123069e145c04e838f0a0e138c4908441123a127428e87c10f861f1479b874b041a1cf44898c7b101e1b947b98911012609e2153c2a712b909e62d9891506fe19646dd87bb06621a441a8860904a902761d58d490139048e48c8711071e0d3c28b827901e632746298327123a12742c8867102fe12c4091898712c219640af8d9e8247048c4b1856b1271048e091865920c1164664e8923101e0e3c24e8c53064e164432c89248b2303cc5879061125109e613c891c8ad7197c8304279893a145c2b5867102fe09e44b1815f0cbe14f62588d9e84f30e3c271837910261ea413c84ff0dbe3d1435981350c763fca13cc379102a1edc282827912c2057c32f847e84f30de44098f3902fe145c6ff8123016a308408e8121096201e413c853c86f31e441bc453d893a14f40c989c08ad70eac40787450ad6261c25b89568ad70eac3288327101e14f629e8813102a1ea4106856b12aa115c4fa456b8cb237e229ec53d1586251229ec49d0cb22b0c587893a8a0707cc47344b3a05a2772251c65f12c511960af865912c5101607084b286f32b0c49e434f9236015602a8894860f145c7bc409d8dca3e3a02ac09d00aa0c1c28981fd1d5a2084584838f0cce0de218cc9350b6a260a183c319013a0d3c07881fd107611044108b9b1d5a2134271805521820a9c3de884110963dcc81680c704820c1a18cc319013a03c402a8ead071e17cc21c8fcd145d10061d88c1a86330274410429f8bda164204ec1ff013a11942718055053e25ac2208405080225ba04ec1ff01390a0651c8156813b0a04251846500aa145c2538319053e027218cc4e30a2e0a7c4b586ed08820c6480b851c850307fc3e184a308ca0a042ff8f3900aa145c281809d12d9140e6ff85f512590a062328055050225aa144c0db01be005a04ec3b103a6038c79d809d051113662d788ec89470544232c0550b26128c7b984ff014611941db80df0965134e6f68916896701e408f44a38b260a7c02a83ad1f1e145c37284018bf61002232c0550b260a7c23283ad1671119602a83ad1f1e138c4078465205a3d1433384a11fb6038c21c856b0bb2195449084410d4a2492232c0550a2e3cec372429f85020152079c23b053e03ca200c0e308710a7e05a82d08503038c7ff41b188821ef2038c11d023e00bc06540559236015403881b10eb213fc3884237870a026c2d98236836301c402a81b10e222bc445e8281117506c602a807103e606c43ac84ff11b106c60d88922846f110421f87511c0906c603880550b260e3c17a8af1124105ae1c38646823721140fe88a080ab246c0d88947036205ac0d8889900e201540d8894303e6237408d8d491ee61104271859f0c2a0c1c3c5829e823706c402a89430882141c4a2811b124e167c3de411b836201c40f9811b11b906c60d8823711550d3e28b82479302212211bc50709c6091c0d88055114d06c602a823703fa21340d88071069e01544c280710362352449c85b31ee6024c2208629087e1fbc20085d9053d10fe27187af0eee386a1a7c987130a0a061c782f4846f141c0fe8055050203c4424823710750a0614085070362138c6a4834f08821cf42ed881710321bf43d784010a0614721a7c05512410c1e7a28699071e074c1d584b31472402a14fc5111ee6028c6a48f45205a1a641c781d3200a10e4796844d149e005c583811507e62cb457c83ab0ba2276a140c50709c6091c02a89830a0e01c40d885170dca128c7c783ab0c7a28144d341b180aa06c4455850709c6229c123c441053e1cf20d8c1f3036108de22086608363138c47588ef08821cf4283894082d722640fe883c80ab0154489411b8b3e141c4a28867098a18f4502893d0756203c328866b12760c9c4008f9d1e6e0d3c53986be811f1a6428880a109ba283421f405580e2015429e871080d71b7c1c885d50b8609b4162826880ab01ac45f806b011e015408d406b811e01540fe8853124a023c038806b00aa05aa047c05500e2023c388411b917a046c44b416b92460ea42838511024637fc4008f370d7e1af42ec8655200a2b2c7e684d309223e4c7fb41238a0e140c53c892a811f248c49283a90a0e0e3c1d583c303a614444888dff10023cdc35f86bd0bb2195426c8acb0872023c26983070921046e85a889c80d707cc346405580e20154388806b01e202d46108135115222ac44e84a10c7a141c6f68b4713a101ae07880b51842219c26284c3071a0eac40783c301e60c9c1b68b55024200c45658fdb0bb20c945ca8655092601ac28383a90d7e204c4548465113501ae46b8a4d1191016e44e861f19090156038811b0b26015407880b5184201ac0a7814702420474569805b01ba091a035c0f101e60d0c1b3865080ab03c405a8c21026a219c26284c109860e3412485ff077211cc17b83ab101e0f0c2508b3501e60c9c11b811d019e0484565806900fe17647ed8d010922048c32a86f50a0e0ea435d8a85102a205c392875503620a0402a816b00d61c8237ac987149a255a352c50708561aea346c8ef11c223b4250850714f103ce1c780b50dfe36b4610408f81e6023a334c3670e89199e27f87588c9f1e2c83d4099813228a2325c9831bfe24d2322c8a705ea22a2317c1f311d518a625388aa842f16fc10b4615854a) (ReplayFast.packedGroup 6 0x9fc40489750e9e2cec12989790412191c092895a8bb310bc86645bb96a22122241c84b03ee23b2213c07d0da10dbe33e83c306ce0ad403e8077002e1ffc6ef42eb87fa0a0c27d8a0b01c203743ff80170d76109c03e8041038a0734175836f09050e864db81ca83d7024c13f405b816a244c0f583a109420d3c2808e0f078e0e2c1f28397101e16ec02d88908b77141c0f98a7911c10f1e2dd88a887430d3c280838b1226145c078852b04ae3df40e984fd03d20f1c0f283a90a220ff421a85d91422204c79c8b3f07410f1e1c5869b075e1b6428987830c9e0f1a0f5c1eb069e162e7078710847f18bc45341eb904203c41a7838b0a2e13f411f81eb0126095c123827f0743225c0fe883a84ff08e414c87ed0431095e45481fd109508fe078834f0cce079411f88490e7a205c3aa883b15da09fa11fc5070a2e2cdc4c041e5909a07f445540d190022024068874f055e296412b40b5816a24720b9c0670f15059615a823e816b24643e689130402232445f909b0a2e05941a78395029607943938173016a03c20b9c3950296079404983a105061aac3f0807702e6071419390910b151aae7e486ab10751c9e1ca814b03ca0a0c42287270f1e1f84406892f00ee05cc3be81c5064e0cb2464c8bf069e07e410088ed118e212a45fd0a71eba0d3a408c1f911cd1f3628b829302c9027e256809e85771024451429394fe3ab4217909e83db244c0f688cb03fe07e415d897b1146239c21783951eba0a4c4b842bb919607e415d88c911d50aee46588bf03f2145c46488ed06fa13940a8829d07420aec3e684410b5e20446e788ef065629bc47048cb92ce145c0b288c9872a18c41a788c7895a2bd245fc8bf214d230606e8436813f020c50583f101c2037404f42bb81060aec57748bf9eba29fc1a748bd917a0a7414a8934917b25ac14c892c83db145c48e8ead213e3d7437684a103d922ee21f88188e8b0acc1ca814b1c5e05c43a248939eca0d9419e838b171915ce09a857290f3126c48e4573895a15ca436c8dd03ee20f2429c2b302ea1d120f6c0f103da12b473a40d981b2150a3f7c5170fd329fc45247e789361104152463789360a9215fc637057d1ee614c87b88f8f197c4f544cd8cb213323ddc49b0cb21a923dcc5070bb616cc3f346f9921a197c4e5466593e6197c4f244cd8bb6110435242798cca09e43c842cf99c613320c2ccbd0c8604f4167416d82da3d4208ccddf0df20462005c00f001606123dacbeb033a342a3d9c07f00f2005a3cec12716d11e2e11e80168ef302c450e45858b0a14fa3bbc0770ee712b41f8476983c204d4334c083038908560e582e5038d019e141806700ee3782033c0a5050605bc4f680671bc105161cd86ad042a0bb41778263028a08f400b807701c2045a035c6df079619a403547598172172c3ac45c98a120fee24b84571b76172440983fb0f522c5c85c475d8dbe19f23acc4fb0eb91d4e3a981a903262f123a9cbed032235f23a4c23905322a140678fbd0e911d461c28ed88e8b2e740e2473b8c56375437f45fb8a2a038c2fd472b86ee0a1419245c78b8e28622fdc5fb20e900f61ce84ff1c2200f2392c08314c11c8632c8c8315851c0607186568dff0e0474546fd87022f3c320872a8df72f3c6e0862a8deb107c31546d180ee005a033c0e100cd0d5615183548d7f12b45658f2d07e20fdc837855913f91aee0a2814d002d08f611e8dde8d6f12b455546b38a12196423f87b3190d1a4628486590f6a11fa346c62b1b8213a2335c4f70dc2149a324cfcd144d0c8622b83208c730e8c4cc46298b6a37fc50b88088c3f12a41f746158f5218aa235cdbb0df611aa2facdb7041517b63be832c8bc718f47ac45d59fc618e45064147872a281c0a387e103d5172634b84570ee511ae24b846a8b870acc179459f81be17ec21c459389520fc22abc39b0b92155c35b4591912604f4463456b94660db45a2454182161c8a269c65f149912d60af895a88db04e409d89008813027448d4369806e0da2166c70105990d464008dd9100d0bf61ce84ff0da217bc2f18f850f9e18b481485810c4907b60f68540829f250c1518926813b07fc04e4123866e049204ec1fd029e246404e834f0a2e0ebc17e849d0246164c2588351071614142718b330ba611b425384410c96260c403880b0d2a16d422b863d083e2db420487b8894f1ef4491446d926e0bd449a4123813a164c379834f013a0bf4282849d166611b4091844112a612dc4c14123893a1414271851d0f7a1f0c4aa87a9024511b62718937125215ac49a42fd875e140c578838f05fa134c1a8c6d515ad0bf6498850315e225ec2d984410de625f46ff88071016107c25387af09c6147421f84b50126308409a8b2108d9085e0af8840829f0bf42c8884302a235244b6814f0bea25aa0a7c34f02a235240a780b512da259c10b83db06a225640bf815f12ce234428b84b1069a30a42078d868b230bf40a88843069e35244a58967096e25b217ec09d05fa1c446a8838d12460bd4490456b8882338c50744d392f60a4e17a897c84a31a6c1da8a6b04760e4c1498dc501b61fac6f08251212d0d4604e83b30c910a9e19888788247190480d409d83fe42ec49289190246027428384e3069e0d4422082a7093a14743e08f3709a50a9e1a784e306a211041534351934e))) (q (q (ReplayFast.packedGroup 6 0xa5e320829684a7126c129432b81360ac419486fc8593196432f89048577111c358429786523f9a129c32909a508ae1948dd282d30ac40b441df892a25ca0c1c49514e905a6194873a82c3138402d81611d5a0584167816100b61fba0b0c2bb02c208ac0b482531eba10bc46382c882d3058415d8e2f094208ac129842f1eba174c049839500b605a40c1896512ee24cc4ad89750546321c19585b103bd060e28b86ed01260a5c6ff85b5101610fc220818312d618a4489429793060fec2d98f08845708ac14b82bb1c5e024c7a584c509820584129842f1eba016c1a5838707a225e4323895a87a3016c1608dff10023cdc21d891300aa18a4663434b930e25844b6834b0876244a115c1610576094c7ae805b125a24dc1be822a852f128402d82bb1eba0584129842f072a231c8018169052e14741e883fb07fe259431c897887ff11042da89a713a226121fdc983088225da1e8c96712f625c4051897c82d305a449b439f92b207e447042f985f225ba1b7c65909450be60fc88ee85d723ac0fc896a8577016c85342ab92da07e4476423f9022259a0dfc965040221120b0c05b2109029e4b782011099019e033883703f2221a033c1f70402241a02dc2c102c202741c581bf101e019c64e83e50556383c1a7805b0812029a033c161071606fc17582bb00ce383c20486451141019e17582bb0582058404e81bf0a2e1efc11f83c705f2019c28285fb0812036c0d888a085f30b0404e85fb069d0bae1608161013a0e2c0df8c7b0a2e1b941558f55059f102444a42ab82c21c420dfd0bb02c3224c0b086a1071606fc59d827b028a0e24136c9170c8e2492115c26d127106fe490816112220b0470180551226086413f8807083e06fa0f5c555045506fe46c81db0bc505a649a82f5125d05860b08f5d12450586488833d07160b048668e031226015411c84730a0a12840b0875d16760f2c476898704f6073c1c286970cb20ea4561867112c2204c40a87710f6e3e540ae82f905563ac40df82b482c3058415d892282c34334250891112461dac1608e0300aa115c282891301d60cf40f588eb130a257c1c2865906f20ea41528813102a1ca43db847f08fa05740b082ab0ed204d40b4846a83d723641608e0312260154282833d0716073c1c28237123607ac49283a90bb610cc1578083148a1d2431d85a707f50b262f78a350f9e19cc3114213842614ea15dc2c110e61b5419e8c9301390aae19e8668852f1f043e18f371e720a5c6ff895b12e21e444bc429792c2261c3c8897c84a70ce43a24247990a238a120c0990e69060e28b89c90305036e1a7849b0575029e05388ab15c62272053c8a1115237fc44b40918482036c1ff80a7012108ae2ca8acf0a72173c57542099572047a0f5c5330a6a171a0f0c217103d00ce01990a482e7364c23d8ede82df196437c40d188b2122a04ec055013a244a05ac505088e10ac55840a388820b3a04ec895013a028c4078409013a162c239867102fe12740fe851703ca210432c815f0a79028e04e838b07ca02740fe8409134a162c28b82471042095c7988f7d03d620ea04ec1ff0a2e3ab43f4809d12c901f634d85150879019e28188a280b7383c15d4055923a02d4489805b00ce101c02a8b3b067a0e2c489816f0eba19f43b583c3073e01f42038055067a028c1c5814501a205cc164893682e71a5c0e7840700aa0cf4271838b0472026c1c2817303c237fa0b9c38501360dbc4b040d1839e261c49c86950472026c31e80d1026a13c20a2c14511dd05be203805516760cf4271838b122603c4104816f090605cc34a83a9052e073c0fb8389107641fc11c809b03c30784405416f841203c420380551676138c489822b04a620ec2508443054a05bc49542539226101c02a8b3b01e2082411583a90d2e38bc049814b03b20cf40c384e307160ee411c82531bfe1fc42da80d1100e202410184bd0976074420f87990c7a1cc420b89f70e360f440a04253880e015459d80f10456138c42584a108860a940b789608457261c42687f11271082620380551eba43320e2c4430549019e033825303890786396822b01a107162038055067a145c1754067838a101c02a833d0716078413d83cb00ce0f0a0f0c40700aa0cf443980a304120aac28381e1126a110435a41e1880e015419e88730146082415583a90a0e138c1c587b901360e141b7895f02ea214c37881350caa275c0f0436f880e01542718ded10261ca42b981e08557261449c84a1046d07162038055067a03c40e285bb06de21cc2418297055607dc404883b0e9e1d421b7c5bb088208240fb8b9b1076198442641c581e2101c02a84e31eba38bc0498253038a260c4c3884b0b722c6a129c40704a60152068cdff070e16d4068417391de07dc426407d85060ad403e807702e50b261c4826d8c8e24aa0a2c8db11da05ac470406786ca0d9c0a2877900ce09b214bc82d11b61fc4476420991b623bc47583a90f7107160e2883b04fe21220e2c7f1126a1e0449c416f87160eac0ba85a105921bc455d82b481470a0c0a58e2f014602bc3f0816f00ee071202dc0b51226016c104891b067a0a0c1c5836f067a145c129829705d71b941e5429787160cf434c82ea84a70ebc7b2420981e20cf41c585d9108a24bc0fb8297047223947ae814b1c5e25dc4998093190e) (ReplayFast.packedGroup 6 0x80e25088510d32074c7b986df0b6e022c1c887e51e8a168416c8377075e18ec10f82031602070473a8e4104e632fa101c87705aa21ba0e5c09f0156072c039850101921b7c101824f14ca299c2508c67095a0dfc36f839103ee2cac64e85a111ba238411c82b1052e0e9410683588407027c05581cb00e6140406486df105a0b6c2508c670df612b442c41cb82c206c2055c9210436111c0b08073043224543798f7301263d1409a84e1094208bc48e89250a0e0a9410184ad1e8a050c48b891b067605d405581ca845f138421e421b813e20e210cc09f219907ae7678d2d08ce3c4a0d8c83f03ee237a0a2c3a1039905061af8140813f12840a28073166606c4039809f1c1e0e3c09fc92105ea246a04fc1b102c204fc04f8073028a245446c8f2910161cb427283af010612b43978bcf027a024c21583cf12360fe40f583dc836b047c4db81208363027c491414580e60514354809f02c205ac0da8254828b01cc09f81b1013e05120dac37f04d905160b0814502d60e141368254813f04fc03980eb02c20e4404f8501193a1b7c1f2827b0796086c10c8f45089a38043f281c1037a06d431d82871b422a9c52d8ed11c3e301c78d802d0e25086648a81d1045e190416a891683a325e43d6895a8283038c63b409f80e604fc04f8e0f03a1027e09f807302c2027c28983af10e61b5436986cb064e324c32a82191236190434781410fe9086646f8953129a08dc489409f89c201cc09f8161013e06c410c822f0a0e190416a88e112be04f404d8202845f23bc1958962843304fc0b0807309c2027c48b864106520ac416a897911de13ec09e86ff0dfa1d94049879b08de0f3c7cb409f8d32254c4ab81b112920a94220894d09f6027a0d8c33b02ea1c9204fc511013d04fe03981b1043204fc0b0822f15e21aa432b816b04aa37fc40080e31e6e0a544bf8aa512b90a56129837912c509564c387ad12c105ae4aa895702d62522117c295045e2ccc8018dff10023cdc39788e711de115c6dd835304a908be476868d12f906c610c813f0362141448e41b182c2175c20385d309c606c4325898312f6200440385b50f7a107c34a863d08ae2e1425f41b18362248a10cc13f080e01cc07581610722086464e86df07ca09ec1e5821b0ce20c9c1508f45089a38043f281c1037a06d431d90211da2387c78d8c071b4208bc016871314b50a860b089150c820a8432082fd11de1c8446e421980e604fc0b082191ee6024c7a281350de6400c48a89210407138c2d984410a3a1f0c3cb87a9082a12e450041418e5213a446c413f80e6058409f8e0f0282080c57886a9065b25344bb8979154a256a101c14100e604fc70785d303b203ac1dc818702c225344ba897712e2190c2d88505040629d439987070106292c2eb8c0c828301cc09f86f30282383c4bc864105aa2bca0a0c16100e6383c4a6413f80e605840a08219052a04fc48e86fb01262b4209fc8f702c201cc0a08219052a115c32084e101d601cc1dc818702c2291c476880703be094c101841f041a04fc470873108d2417c7c186d91d921a04477429589c2237c1c2894f12aa10bc403880b083e0834396832103b60a544a4833b20be1da436c815d0d22255a14ac63d0c8e3f9c4ab83270db20f2a10cc1610282086446c891d027a077c491422b827a0a544be822b12b90a5609e816903be258210cc4e112a6255446f894f0b6208642e28083100e202420f874f0642076c702829482830504039839111b20cb419d887318a6247431587a71e6e29444924209875a038c104432d923a0bf60b489168543257416a897e852b40dc48942558c82138c34a8f2906a229d203bc4e300ee252c4b3896b08820d2c70b407380e6246208cc443108501de282896680e72444842811900ee01cc0b0814104aa0a5419782a11226038c35b429582ea428c19f85d70c7a12842568eae84ab248c08cd0a7023201cc0e8cf451ee62adc22687768283058448a40778232246a039c11900ee246c250891d040213840b0851705fa01cc425883f04a6102c21d884080e70bf408c90a703b20584039814102c21414270837b08ae1c040e88695086618f42da8801100e202420f874f08d212fc207835720ce09520e8c37b128a0cbc320829504720cb43bd874b0f5211a4206840f04a9050628284a680e7175c282820109c2061c4aa8695086618f43de84571002201c20f8321097e11a4041802b03a2288c0a0870900e50bf610084e1214e05847a2813505fa20fc2fc832f0f621ea43be87f5065a351c550883c85fb3d140a1813515f610fc220845905fa11042cf832f0bf2250c2f687b088b30bf44a9443f9e8a04d448a843d8a0a0d2c28e443b8caa029e1d983d680ef080403b891d2006058425080a70a9e20fa03bd0030232058428b84e100ee1ba42eb84a10876147421e843f08662004403841f0d2a18f45c984bf08ae247221fc98712fa153c4aa443d929a25c42a7897888771f043e18f371e7210cc4c38a4312f910ce6ff899b20ed01de8538f451ee62adc03b8c50885f321c4aa4119a10a0464853442b8c8632f43618470823318c41af858d028640cc05b8ddf137a046204fc3fd10fe027a20bc95312ae1cf448943ff89ce138c472414f917a053a1fdc94b03f2237a1e8c09711150e566cc8ef708ee3ba21a5d05b0bf1)) (q (ReplayFast.packedGroup 6 0x1284092413f818222aa092c247045e255a053c04712dd028e023809d014e028c04e40a793e209b448740a380d6011c1018396813b011c426404584760e640e986a91296052c19c8125008a100202ac073060e011e34d813f0146029c0b0839300aa0ed4128823b008e03c40a0837680ab029c04e813f0a2e028c02a805b1e92211a051c0a7027e145c051806b0fd2023a051c0a702c204fc28b80f1108e3ab448e8f311eba07cc2828201037e212c4248495014507ce28b884702c23ab47ae8f3107260952053c1f300d6029c11581ff113508ae053813f129507ce053813f129607b6100883e830714140c14165817a228a0a8c22b11a903067988072814f04fc060806b0a2e029c45240c1814e04fc84f40a7814e080c09f8ead00e603c448e8f7301822b041ce84ff03d204d40a88201093606fc4248441045d0546053839d09fe07a409a8f73027e3ab4250807301e22b04060891d12ca08bc2b2844111050526095815682330d3c0788072814f04640538b130caa072c0c3813f0a2e3ab40f6835b07ad0466053813f0455029e09f8149014e0464798808f1d59046609f8150814f04fc035814901e2059448e81f305820e0c08c820110f2139420582530caa04fc28b80a710810466798806b01e2247428284e521261664353880b0f5e147408c896483e704fc035909e82830ed42f88f6d02821bda0b2c8a902ca01ac100884a82cb04fc4b6414980e622a40a4808f0bf604fc272807302ca225a0a4c0731d5a04fe09f81490bf6023a0a4c149030e42ea0a4c13f112a0524039413f827e145c0f9806b0de608da0f9c13f0de6433209fc1f3027e072c1398e0f11b107ce0f9813e84e709cc09f8187013a07f441f4273827e09cc13f81cb09fa074c7948807083e01f422a89f484ff212c0fe813e84e704fc0c38820827f2254139827f1666248c798838d027d09fe03590cc84e701cc5998273113201cc13688a9112e229c40f827f0fe2024c7be811a84e701cc388426d9c1e023a0b5c52f06ce05aa127c2c91205091e223844312e9079e7f0871d03cd08fe41e8201127d07b631888a4815704e42c8405b83da02ac047806b03fe07cc11f84e500b6383c53f894a80b7023c0358517114a237c02d809c847f08fc7078f55045508fe28b83c70a022292055c0ab096e07b2115c1ff12d9080e7aa808e8157023c035820303da07fc04780ab1eaa25b2101ce0f0a020f1a02dc05b01720b420f6c06b1129059644c889f065e15da055c06b02a1023e167806b8e02023c0358297075e3d9448a408f80d60a1c2738073011e080c33d81d1049e003c115408f80d60a1c04783810106076411f84ad07e212841fb83cf0ab204f4320829108de0e7c3d8832905620b32047c473011e0b0414381d903f204f403b81df0155023e0358083050e076404785150bde1afc11f408f81060a1c09080930df501ae492807302ca0744127800f04da01ac02a894e80d701cc047820300d62b4405c8507050e139c24d837910321ebc28e89210882246a0b2c16500e60744127800f04da24720b2c073011e080c143816502d2258a0b2c073011e080c0b283a9074e24f20b2c2871b76029630a8812811f01ac143808f02ca02940f6416583b20fea052c91300d60a1c27381d9093607e44b5896f0bb62ac432c88130d4a3ce422082470155023e052806b050e05944b5893f12de25b40478f5e82cb07e414340a580d60a1c0ec86a10156145c37580a505d608fc22084ad09423be2052c28703f2139c0ec849b05f20bac266893e80d701ac0398083050e059410180a504e625541c489490c8e255a052c07302ca080c0418121014a02c4035828709ce093c115c26d04550596143806b03b2059448983fb05f2015456188131e720a520b2c0730106048405280b1050e07e403581d9049e0be4155893f04da0ea47af8de7047d01ae0398083050e076403582a102ca0fea150c0730106048405280b1012601ac14381d9049e09b437d823e852f0a1c0fc8918852b07640fc824705550a1e03988d913fe41aa139c2b50cf9028605082bc84db116c5a4425592da259417a896a849f2b442028de0847b125c2a740a389de028a0c2c381030908de388891e845b13ac190414194f6050210dc63f10c508662768b0c84070e3413d409d8582027202ac2c100a904c609882be83a3029411e41cb830e10220b5c39b1f8905061b68312815701cc85587590555027e4de8f41002d023e7b4873c811705046294073922201cc0b0808b011e175c04f8219043602ac4918643197a202c3d78073095a12840b585071c2e044c738416b9e321b6449240d18a220342055c4ad12aa175c31e84a11e321b64354816a813f022c04f807302c2247428284950156072c49181d103be29d409a8ff709fa420a0e8c387092a1414270842f0c7a201c405841f0f5e3d6428e813508863fdc27e894c839701cc055808b013e24740b0885f107e094c35488408157022c04f891d217e05840d8848303be04f4416408f9242027c04781610c7a138441c808b0bae111c05584ad09423bd2055c91d0942141415d408f9246022e04f807302c21a641c880ab0dbe14040e581d31e8a3dcc10f85b70fca168454f8135182608b4045808d05b20ddc1d7820303a61f9427f81611c0216f448a84a103a2110c117808f1239) (ReplayFast.packedGroup 6 0x1ed40d4819f176107162ac855f0c4d070611d80e307760a3c1d8833e837f15b4557860b0c263c720d8c45b1e422afc1ae826883070d74563403d807a26e20b5c03d13f1059601e844a82c300f4229414b807a11420a1c03d1365050601e8448827f022408a8f6e824b26bc08dc1f111d90466254850b1bd1042e21886ce820b155417f40fd8d3a1a7c29f40f586b61c52078c4f9140d03a636b8a3081b7247406d80b51245036e48a88d91ebe1bd440340c1807a23a205ec03d1e8e247a05ac03d123e13dc53140a7807a37d448f40a58d8208844fe40a381462d6c2688eb90d063c92051c63b0f92134478886891d75027675381131c99023e5e98e45020a30da03dc63d0c82267a03bc5f301ce10e2039c03d132101ae1de804680cf125c361822c80bf00f44a8405b94a6117a02acc95008f00f448f4045937e00f601e81f903fe01144488055011e18c41b18047008a00f40ff8164808f01540478045007a07fc1dc80470a2e016c45388a511560a4c1018f310746226c4548a3b112d015685d8045807a0804035807301e22164023884d008a18e44254045807a01ac10080730772145c4238047109a03c442c85051eba08f40f6403d808a017c01e404580aa01cc1c6827b007a07dc03580450712011c42686471081011601e804500bf07643884045807a07dc039806b008a019c02a8d4d0d0e380c43d8c9d00bd019e0fb806b00e603c442c84e703b2073c02385171226211c24181b1109a0ea419e8b010b76176c3dd8441108a09bc2e5863b0b91011601e806b00e60764160804500aa3534343805f0dbe120a02fc0730476011c28b86e51fae07dc035807301e2216427381d9008e213442085bb0fce211202ac03d00d6076484f4045807a0114035807303b2120c43680b5008e07dc035884d03b216ec39e88130f5201cc078862b10b10116039806b007a07dc43881d9008e019c0788859014a2b0a01ec0450e22011401e826d217500f60228ead011e29fc4a5858d026a18c41b1803d017a259a01ec1df0079011601e804500aa01ac039804700be380c34381b111de2a94470405f80d621b4023805f11de0ea4039838d01e22474272849504f618f456188e10e42205c15282790c8e0bec3aa811301fa09f202fc06b105901560398f31008a0e3401e86a1008e01546298e030d520c9c02f807708860cb203bc07300d603c42508f3100ee247202fc0731c063cc403580f1123a126c03d884500d601cc078891d0a0a139404e883f08ae32f402f880106a63d3a03dc06b00e603c448e849b071a314c19386a91c063cc403bc50509ca011c28e87c30f8a3ce41068cbd069a196c6fc405580e63cc4022806b007a03c448e804700ee01540898109021e03f422189790d5219643388c3f17c2328403d8fd880ab01cc798806b01e2247428284e5008e01544bc84950a3a1f0435480a280ef01cc798806b108a01dc0228073007a146c03586a101e224742728457013a244c05388130f523ce4060863b11a60cf445a8f64818311a420686a2814f01ac03980f115862472051cf3706f10276035809c80ef01cc798806b007a03c448e850509ca011c24d851d0f823cdc489834d1586222a02ac07300d603c41a6891c808b01ac01e805500d601cc078891d0a0a13940238f310146259424a807708860112051c06b00e603c448e8f3100ee029c28284e512ca08fc22184950752060c28e894b0f823d2c79b84c1098a2c64508407780d6210a02fc695197a190c1a84055a00e20c2022c1830a3a01143e08f37198d00f6051803d01d6015402f8483014600f402a805f1f6601540398077016b1b7c09f4077807a028c02a900700bf07f402f88a900be03ac0398f3101e225b435484e112ee2ab40e2896080bf07f407585171ee613fc1ce809300be01dc2808c9d0dbe16a408c8e01145e247425885a701b632fc08d8899158603f445d407781d63ab402fcf45026a03ac0398f5d1e6216a40789093123a25944a58443045d015601e80a300be07f445480eb00e603c4270891d12da01544c18945155a02d202fc03d014601dc02f8fb301d601cc07885bb11ce111c060886d0d0e08ec70188e11fae0ffc31b40c1888e03ac03980f111ce176c27087ba80bf01dc01e80a3209e3d147b980730286042c06083ad04761e4c250805f0382039c07a40c19e8a03047ae813501d601cc078891d0a0e011c12384e1094214743e08f37045e105a03bc03d01d6427c03b80eb1d5901de7a2813501d601cc7ae8f3100e603c403b8964807b028c074803d0282028c074803d024a140436f81cb011e2074039813f8eba05aa092c0a301d2049401ec03d027e09b4425413f827e00f634b85170406052c2d48501193a1b7c0b08073007a072c08c87e5104a209c411891d0c7612c441483a906fe08e43908e1f16ea2b0c161877482a32b843f987f51e6e1d846fd86bc8297080c4214141906a01ac1e340e9814603a4417806b0e21049628b883100d62292074c125028209b412b826d111e141c03980c100aa03c4074888910ea247422084950f0d0506092813f910a01ac0a84125840620e2051c0470146049447781fd008e261c02380a70b5201cc4554125808e261c02388ef014603ac0238125123a046406081e4824b028c0fe8047027e028c0fe804711563d1409a8f5d008e)))) (q (q (q (ReplayFast.packedGroup 6 0x11c0ec811301f607dc075831d02d216b44798ac91a8a329465a8c9b196231f455e842908ee088a18ec11301f604345cf4319995e2d6463141a58a5e0e341b381a4862714343298fdd151d0c1e32f865913d10bf617e83e083870b940e182b50bad0bfe36e804685fb1fdc0a542fb8352225217cc7f702c9019e09c806684db2a541368e9508f63ac2136c47704d90bd617a8d9f0322301217ac1ab032a2f220ffc84b108a20b40ff883a8563011c3718a86851315e421c41fd895207f2033c067190d08ae1c4838711e106f6316858482d306f4023828918de236417a804705120cec193891705620be4115816912390be66da892285eb0a2419e891485d714a402340f586ce03d2161c50b1a8a122a144c06b010620e448c81f511b105ee28688c08207125c0814097812e05ea080c1010585036619b80d8850f0a2414340ab8156164216fc0211325041630b810485b7330402342d99b7a011a16ac4870c650b4e03a8a5485a30ec439542cf89f236e4018880485533914724860d1c8d053e45e814f127d0a76151829d131108b6154847708ea35b20dfcd61055211e472f41038f3e08b431e84eb0692107c6a9408d837e2abc081808c859b3b045134103955e181c3068e7e811f023c0818b9882f705ec4ea42a786660a9a106cd2b041a210a164c19f0326335210fc1c7043d0b0e75b8ea10c16391a15fcb2507dd0af62c183f28577011c37083ca856b2b7c0234101856a040472242b58c26182475242af866626b2155c41114ed0a965fe819d1a490a860f282a10c062f5c0ce8cf685432f7c0ce8cfc852f01d4125ca27008d050602380b51c4a17d2080c6071c9500f6700824a8003050401e87a100020402055c18701550a561f58a8107b50a4e686819d17dd0a462eb817700f63432081c11102063112147c86110be18e442a427384e622c2145c2551886103462241518662127c32c850902a1092e7c3815484833894023423784821f8a10fc6cd1129084e6648cd119aa333c0b58c74841b07c441642098c263c8a0b1c74702c616242c3856880cb0194593831709be38820b1c5dd02c60fda0b7c38d1c4e41142aa816e84030804086810f1cd908065f081131801036615983ab01b1048e1c5812283fb1b7419141d98dc628c20e0c641133906de198899c830b33e43068cfa818308ec060416f87b21c0a0a1c465119904f632c87c6826f000c10086050c0639b208bc16f1219030e48a813d11b103060228208812333640c88bb2811706445d840718a6e22ba022c047008a01c46e48920808b0114407830f03820c9c02380710182022c0228655018623c4048863f1c46124c29486e31269030e08b808b012218fc19d80710182225409b89b5018623e209bc08b012218fc19380470182011432a86e30a52124c711821309de23d2038c09100e2045e02380e3185d03ce73d86071d0d01c6022880f00e21e4c18781c080e3022c31f80c100e21c3c405872d11b2246c2748910818704dc27840c181160eb402286550d52194444a832701220e0c52e40918122011a05fc4af15a2020c0fe811e808b011c0228091875a1b24491408d9cee180c73c407589ee011a022c091011a203c022807503b20cec0aa80bf0d42175c09c8d40817f203c350807a8123011419d8894811b011403a808d0676076411b408d808a01d437183c1101e1a842eb81d9067605542798327076209c4075808d133a18fc3bf880710161d8c3968185136204f45e782af19fe2a6c54c8377036e092c11d875b1185023640786a10bae076419d8155064e225431e875b0272349c3098cfe80eb236402380750dc6248470780f300e2022c31f8383008e01d437186a1008a383c07985d3064e203c5978807041a206c24985d70d263a043098f048117203c48a4075843e2362022c08b00ea0a3c1d8865118a60d741b08363063a0c7c14580450122023411b89a902da109c08b408d823a1ffc097805f89ea0ff416940458762314c1ae831d05160e3402f804480e7030c05f40718b6216bc4c6405f87621944286811d00e2023421b404598a60e441c6880f0762194402280730182017c3978142851f0ec46e14075850a01d20bdc24902f60f42144c19d03223372143cbb503122f2a055c0ab027623fa13fc5d704fe234c753427f8bae3a9c0fd859884cf3f347f140f584ce37c407a427d872609ac2b5826684f333e40ce8bda84e70ccc263426f8726170a136ca9d1d35095e1b78a3e84ab3a34751840f1895094e25a897084a30b5c7e64247898a3ff211fc4c51f7d08f626184cb0473148c023422f82762672115c50b09561492110ce8520aa39f2101c52915b2148a100ce890c223c2a0ffc13915b907f608a814483f314cc5a141ed89ea1d320e1c1bd20f905ee04b80951215030e2dc892f0b6225da05fc31912e901460af895e803307b40ea836103a60eb402880eb0512037c0e18019004a0f0c01b803b112a23ec05f817b066e05da05fc04314fa2a245418611132501460ea8051167a02fc524405183e607b402185a706c2074c06181fd0ffa07e4028804310ba213c2d8885e83fb074c29541f98dc631ea0f9c02503ae075400b803906e60d8402185a703e507de257804683e70b7c13484da83db1324531804683cb33ec0ce8bdc83bf2f840c88d6c839f2ff40c88d968397) (ReplayFast.packedGroup 6 0x11a217cfcb008d10ae547804680bf017c02340bf817e011a133c267008d10a65628046859b0b3402344279436011a123c247008d08fe11f80468407080c02340f181e2011a20fcac9008d105e3248046882b164c02344118cd6011a205c741008d10262ea804688032bfc02343ff8a32011a1fdcad5008d0fe6799804687eb2b6c02343e5952e011a1ebcc2f008d0f466f48046879f270c02343c797aa011a1e0c4cf008d0ef63318046877731bc02340498092011a1dacd43008d0ec63fe8046875f1dbc023439b8cee011a1cccdcd008d0dce6ed804686d736dc023431f9b72011a18dcab3008d0c567db8046861f3b0402342e99f9e011a15ccf99008d0a363b380468503142c023426d8a3e011a130c4ab008d08ce25480468443143402342098dc6011a100c6db008d07a6293804683c3148402341c789ea011a0d7c1c902d2071a0d1c27502821782080c7dd068e04020cdc22104122d4c7804199910220ac1a7419788ba09820a4c07b1d4d04c602380b7024202ec7ea40ff9faa011a05dc04709ea30bc08a831881530dfc1f9409d808e00dc0938f71144e13e4066407782921372009c04709f20e640f48047002602741cc823b00ee0ec451c854080ef011c6db806b013a0e645738077047608cc29983991e622c1415e4013808e36dc03580a9068e004c04e8c4907322b9c03b83710d320dac53d831f0466225481083bc813b01ac59a826c8027011c1cc84f903d201ac59a80470a82011c03b80a91b6e01ac0098d4b08b604a409380bb04660ec47fd830f0952027205dc0470a161624248409d80d603fc44a407780d6225403580bb01520d0404e828d00ee068c4ef819680ef01ac05d80a9068214c404e828d02620a0447e80bb00d601dc7c94131808e01ac05d80a9068214c404e828d04020e640e986e70a1e1b14140813102fe0c542444197832e06640d7819b179502760238db700d602ec05483410a620804254891d0bae078403d809c83c3175c0bf88d303c235fa146c0471b6e01ac1cc84f9166207a2136c0470732371a100c201008e36dc0358d4b2015080602380bb073217dc13680470ce236dc41c8257040109b602384a9008e01ac05d80a9068214c417483990bee0a3448e817f0ce209b2146c0471b7e01ac27c828d0aae12cc5a5428d889a0fd205dc047073213e405d81e881ff03fc1cd837281ff06b414040bb808e03fc05d872281ff01ac7ed80a900d60d1c0e983b1073203fa140c39b16ed03fe18d8371050102a602383990476074c6378677075a353405480bb076a03fc1e08fad07760a341d78743064a0ae453643c1808e2c0c1cc83ad0d923cc411d83b5115a19dc05d87931b6e01ac44a8c6f03a6177c13b8869077b01ec55443b58f2601ac1a143af808e13e451343a98312348a1d3c38b05e50e961d58f3504f50e8e2f09050853f287c14f8ab486ff00d41bf437386e62f021d0c19317cd0e7e70e8046871f057c4b1810312c10dbe023836f070701ac44a436f89f2289c1c1874100d22474338836f04010e0e6378741072e0e3c1d5881b095224741e18135066e054648a8923124a0e0c31f8150873706ac2d2439789fe0e1c1cacfe3008d0e1e370804685f30be41f043858abe307a1c0c047095605d4161437f807604821bdc889106a026c435420d841a22521bcc059091d0dde2548ce886e7064c5f4436d8dba0b642e08cc10c4e0f9c5754361895e225214ac121015e0a521afc839008e3dec116c89503f624620dfc22d037d0d660e58beb136e06446bd4357858e3ae21aacbe5033a34121a9c3530352067c5d4435397a606746784351809619d21a7c01f00dd0d365dc818917510d2e152860505410d266ca819117f50a8e32c8664843726ac15185ff043613e41dc8349016e3d5409086e71bb6091c1f48766869325c427c886712620ee415185ff043638743738f450b663dcc0498135080a0cac1aa894e85470a8c4dd8c9513550cf608a8cac85470a8c1dc821b060d0a8e6fa89ba852b0fc41fb85590529086e19e8f4712fa1d0427c88670692163453f8135135624c42d882a30436253a1a4c34b069213e44338aa31e8e174c27c8867139e18f42eb8e810546263a1a5c74113550d26202832a867b2a8c4dd433b92ce07c4473432f9db61044766432d9ee6082a195c4f9028d0c1e48c891d124618e449242ab9036011a016c005148200b45f940ab815605542cc8d0c85170c1c4f3425584aa0aac145408b811606740c48bc28117022c66b4329833e06840c48d76864313042618320864713e402343219cc6122218ec4f5023e048403087ff0a1a0ff40ea900084131844104428184760ec47a9828086333e5c1f48120855b044430882de852315d430582fc844704bc569417381d642720b7c155052105161ca817308f211d46c6410d89522aca074c0e9008d041e5158046809f013c02381f71565013e02381f71faa3ccc03580eb009e04fc6898b15028a0324156833d02dd013e023850d03ee351451886db0a4a0434089810701d62c8c18c816904463d941c590d106ca013c8328fe48447175c03d87fa821b03ac0fb804700d604341118113020e2c8c0b485ad07961b6c18cc2c318b6309c338891d08f2317a111c0371faa344a086c11301f604345cf822302d2011c1e586e10db603ec0fb83188447)) (q (ReplayFast.packedGroup 6 0x72e1108434801b17cc00641c183e201ec71688de836f091c21541a784120f1a0a6c1150855042e19181e8800f07dc003801507da042c0a683b1068e1f74154860f0c223a820a6c5d700f60534306860f1cd5053673d86111dfd042e00a83e907da001c0fb83611242189c0f082ff0412175c1a387dd021622cc095c0eb1c9a3a3c7538eb91d3202b40b5833d1899042e3ee83470bae03ac09d86411a1a3a3c7538155081a05341b581e71bc902ce0ab8004802b07dc00a80070466048408f812b021605541b580b7124201cc1b580b7034e22541d88a2d01660d1c3ee90210c1a3e9c72341a7912a184405983b100e5042e00a89210256047c0fb8895000e08cc08580b3068e069a085c12b0242047c04481f7002a225400382330776042c308860d034a0a843eb827907ce0bf402383bd0195042e1d8812b023e07dc00a8895000e0d2c0db83f30e320704002860f021507060ce8d20836f0bf421983bd00e504ae0fb8015112a001c095892103820eec0db8177175906de08f8611054206dc5f1820105f907061a387dd030a18445e9412b823e04840fb8015000e055401b81d3064624840e086110c0628245f1812b17bd07065eb8a150c0a300c0958bfc836f2ea45eb8bdb0c1a08ba0d3c61106a506161da8be68217153400f80eb0216013403787051f063e7c10785b307a6067467b8cf307ce06120d2c191033a3322095c26d086201da085c19d19e900560fb80eb0bfe005408583e70c4e0bfc104812a82af007c0d38739069d04ae2eb8719068e1f7403d8e9906ae3792085c361023e00542ff8007046607dc075810b05be04ac21d87dd03220d545128d70825704841a38343076208241d5824707f60f2421b84d7033a175c03d8d148217047c09080b30762082421d85d70c4e091c1a181a5086e0eac1e48f8f00f605dc26b8d2681670d1c3ee80af144a06446ba40af833a06a468340158bfe001c0fb80eb02420d8400a83b1041210ec2eb8627048e0d0c70683e7034a10dc1d583c91f1e135c03d8bff17ea10340a6846d174d005609081f7021602bc01b8157002a175c3ee807b17dd02be08583610242001c0fb812b007602bc05987dd17ce2eac1aa840d08d904ae085836102561f6c211412b8242047c0448061002e0054085812a802b0bfc1b6801482570d842eb807b0526067c5d9410b83ee0d1a01ec3470fba3912003c1f704aa001c44a81e50241001e0fb810b02aa0c8c1ca810b039607dc59a815504aa04843f0812b03c6047c1b58323007a001c13681c10dce1a6c26e81b706820ecc51c85a301c61c7a0dbc1f70216055412a8121023e001c1368b350fc204ac19181cb007a0704373869b09ba10c41b08233144a0d241ac87530c1606da0e5c1f702aa09541cf8209068e0ea2085c36104aa048419d8447088600f412a800703ee047c0e5808b01120d048208061002e0c2c097844903c21b9c136888d02161372224cc11033a34f2223c44304aa08cc0fb81c10776047c04583c1063a02240bf8b410195110e12a844304120eec1238627023e0f9c0d28089086e032a221c25503ee0d1c0e5433b84aa08cc0fb87d7011500f612a823303ee0d8401e808b0fae095408f8361007a022c0308f45024202240a08699000e005c065812f00bd00f60fb825502420d840f2811f02820ec403a803d05fe038c0a741e597ba06440f2833b1ad10ea63ee835983ee048408f8359112909560fb80eb07da0fa41d483b102820d1c3ee865d1d463a5c7468e491d6a378c309816b029a32ac08a825487530fb41f484430bae01ec1d444438bae045403d80eb1e0a3a0478f8ed70fb231b21d4cf051d023bbc78f816b198907061d885d703ee225409081c100f606740c88d391b560cee01b8fda83830ec42eb8c0d0382080408f8bdd17f6184c3058c0918160bf60718ca88593016417e42138ba622540aa821301160b2466b81a1045e36741f68da30c2635a2164c8950312065469683ed1a66175c67d8d390c260702109c3a91b2907260fb81c8831f22540c981ad0352334c5d283ed07d2334466782c9067615c466482130c260c0c0c78c168677064c66641b983721204221415b80ea056a00ac00f002a050470080ca8437086c19d4443825e3dc2220c6010b9910fe7a286b90ba50ed60cf8bac872706740c48bc68703181c3098e5286b739443058ed285e30aac10542ef833e347a173c35b01e90a660ec81b301020984140823d083e122c0ba8283850208e411e83ef061e278424441b384c20a0411e841f16ae122a0b0c61b082d05360b08fb51101029605283eb070a0dfc01d8b96814b09840a680a5170e05a41f840a58502098411e848905d60a0c14c81b3014a26f41f841b38502098411e8489076a01d45018581029a0e04337863507e205a417882ef07260b9a0a6c2610502053411e848b03660fc41c2c559059903ce0798e6a85330a6413083b5038e0e1403a82eb07de0a7630e83a2853309841fb87730abe0984175823d05021874845848883db0a744c58299132d011e0f680468437086c023432b8656011a21ec61f008d0dde1bb804686c30d84023436d86da011a086c10d008d0b0e161804683b3076402341fd83fa011a189c313008d05ee0bd8046863b0c74023443b9b92011a08cc119008d0b3e1678046886f40340234433963a) (ReplayFast.packedGroup 6 0x64c69b8ebd01ae08a471440ad81d6189c0cd89b5020a103c0568ed4820b315c2068c7081e3345c69b87f91849009e1b080571cde3c047668c6101e2151c0c480271a5204141e987890e7e30e400282e101ae001a082c57108263c2406b8103800a410c61c40d78ac2035a078c1931d5501961f4823307da01e40058eeb169a39845a78ec71dda1fe43098c59022a0d8465983df1c6e019400081890326347474e8fc71de603c4312829f19761db4184828503c60762078c05112f63f7c0c0406587da3bb473083e91d8e3bac3fc8c59022a32cc1ef8e3706c2184c119800b013a06e47b883171a3a3bcc0cf8e9d060a019414f828a81c3076c47a40db82be0f8a056c3dd136a0cbc05684131e11031631e8124817f013c44a40019b360bac0fb80bf1b1603141f68da91b22036c000840f185635bc0b5830318fd036e3098d6e818b02fc6b783f3179636440268d8b055a04441488daf208a36c205fc1f707d222541f38da91b22366c5e5810f050e00fc1e38a6907b6355c2af82c70c1a36ba035c59b00d502d6316831481470df405180b511cd028e05181f106c1028e16c83f90146246205ac6590d66040c0c68a5c81470aac07480a3023622a2051c0b507f203a41be8639014608f413c83331442297205ac255016a0aac47740b584aa03a40f888aa814b06941a640a38436228a04fc09f1ace181c6b5409f8c16184c6d240999af235d43098d5e80cf26bc4718067043502261c0835a80770c2c0bf401f83aa00943ff81f28033055403d8177176633fc6938ceb19de012c0d581a90322044400f8d2f02de33640dd8d3f0af6097c1134011802203843f5838d00c60efc53880b11bc204fc81b82010412013c44a82210822006421085d7193242547d381b1101e17f40b3808d05160144078401980c60efc00880e10fd602c46f0813f206e0804104804f112a0884208801902aa2c44407803b01120b0c338825705e902261ba8ef1026a03843f580eb112a08840f084dd086214b41198671011201441c78a3f026d02263388257029500ee10482210822081404c4019871a04cc10f83a709aa09740034011871a04fc0318209009e22541108411011203140088b151f8600ec01b80390f26231404a85e10e06006404f906906e2157405240638796018c1ae83650791018e1ca8323027e013c044806307160e3426b8b6f0196003c051842702f9028e11084110bae013c048889480c70e54191813f009e022403180cb06d2028c1e440a5874e024603d83930121028e02783ab1fd60a1c44a4063872a0c8c09f8d4d162a03846f080b107920d9c031820514d209a2031c3c906ce0ef4110841100c50206028808080c70e5426182eb1f9a0fcc08282fd04d205642ad83cd026638242044019803208ec1c68062813f006407e806384ee018a04cc2210c0225a41f94095820a0fca041c05501920ffc58a40818ce20a2c5e4406b8aba06f2023c0470eae0ae2005c1f701060fdc0fb8083017e2b4402780e9001606bc01b806b042a0b741f8887d040a071c52f837280d701ac0fb8083052a036a035c1f7047e08f4175804f01d22b341fa400b817e013c00581750149002e05a81f7017e01ac19c8083009e03a41b981c7001621f2035c0bf15a2013c19f817101b5013e0fb821d010620e407f808101320874041816907962474100806b1f4203241c6827b0ce2013c59481be810308740408094812f0e3417383c2812b087404c81690796080404f8095012e19c4027816c812f08740b483cb070e03a440785d7188e422c1ec83a4812b026410e808302d20f2c48e8201070e01ac0748095071a1c5c13d829d14ae19c40514095812a025c11581030d6604d40ae81c8813f087404c808302d20f2c100806b00e2027c027816d046e0e3421285e882db30fc61e8683186d027e04c821d02d20f2c10080710a660eac0b683a5013e2bdc4fd421d81d2094417441b381922c8a04cc0e90366098414c83f6812b0dec10e8099012a242210ec37b0132274a009c3b70025052e5e480031aaa055c0ef4109821235540a5821c821301a40848db30a8a052c2c785711b1d052e08787d50f46052a10ec2431b1d04265e4810905c60b140fb8895068e0e6c0aa80f0821307dc17d8d8081e32f240ce8cda816f07dc119803b016e158c1ea80f1136e047a078c17f01e209bc0658b6f198502de0bf82b30fae0f6c05b80cd063a0d8c08441fd8242061c3eb9079017208720e0c32b0415042645b82f2815703a419680ab021209e410d80e90fba048414985ff0257175c0e083e900f60fb409541c18bae01ec24c8eae821303a444a8109054e07ec198894a821303a4106831f026a3dcc055891d052609542eb807b04fe3134084884b02062132055c0e904960c8c0aa81fd0bae09e414987dd038202aa149c0e9068d09e6074889484ab2a4c1d7422f80f605dc69a8cff18f2349c0b58d1a83b341ec0aa40e983ee0e6416c81d901d20c1a0e6c2090c4903a60fb822f01d207340b0c3f707e200fc1c240e983ee08f417580e901022e540ba8161050508be0fb82c302d207dc0ba83f703b20296052833e841f0cd410841e78c7a04f2063c6b9018e0c7a028c05112f5063e44a819f031d0536123814c83cb07bc7e984d911c9074e6c4840d1b31068e2aa8209034616520c2c0af0309))) (q (q (ReplayFast.packedGroup 6 0x1ac1b580df212100b619383a106c100861b08be7046600843388257180100865df8189175a047c5eb800b04aa02f464c8bff00422bf406f836b0816053a010c0bd0242047c02982010866018a00ec005001200740168041017a0804010404184da0d84119800b0ce2095c7548d99068a0624208803d871e2472016c00906c208cc0058273040219c412b81931b310076004826d06c201e4002801d064e00b4208880f0756082402290871ece001c0fc89fa805b002c016401d86c201e400280150036007401e806b1aea0624683403d803a002403f826d03c20fb403c82330016008434c814105fe02f4490803b028e402c7aa839d000e00f403b8101025216740f682d100e21742010c0790016070400583470bae052200ec00904da002c208880f0412001c00e815506d6383c2e9401d87760024407826d08220d84005802502dd0016119800b000a00741b0841b0042010402682bb101e0eac328816e809b00240f0836100f208cc005820b04360dac0a3858d1e8a04ac00385ff0ba501061198029801605fa010c00b000a0074119841b06c200a408a831f02fe00ec15d880f004100ee005820a8053002c002801d0466106c1b083ed00f205fc014802d83821f6a014c2bb101e0eac32885d7045d00761b081b50309001600a8023003a002c119803b07da006c002812101ae3832002c3ed0bba2f4402c857d07ce2fcc002802d02420d8408f89b7175a00a43c683e08053154c02b401d86c208cc005801d001201e47b8826d024e05fc035802588220cdc1dd802182ee01ec2eb8d26803b0d841f980ad0241006e0eb81d50f66284a00ac02300d2021c01580210036048400a801d015a0fca00ec069023e0184090800b0bba007401c82071c1a03bc12c83bf10b500760348121023e26dc067857d009a03ac52087aa802b008400d802b010e0194011804d00d203ac6b1819d19a200541f38159000a29040ab806f1b2a0af43e5401580ca00ac00d819d19a2358c0348121010e008c02680eb060200546ca82e10165006e0158065003606ac6c9401b810e058c03483f707e20084011802b003600745208559001603ac1a282090402047c16b908b02420dfc1668257136e0a9473683511c7500762ac800b00820c3c125817e8037058c03482f706160c440128a41003600740ac8c1d1512035c38c402180420baa012c0eb005238e40c58e3a804302bc1f3802b010e0194011804d001602dc0628025068a0bdc06d8d851ab6008401440db80160d1417b834707ce0c2c71e80db00530134075802881b729040108b1f01af096451b40cf833a33b2037c0eb00de1c147cf8d631b0a356c0ab819905960d446ca8407049240f46cb402580d2033c01240d3873e0552067c3c1023e0c74031402587ce01a40758d631b0a356c010835100de06740e7870519a241147cf8025002903160328087015e177400040b780d20482057c2330056021c0328023009a01a400580eb07e600040bf80ad05ee0c346308e3d003600a2056c205002a08cc05b856703f9021e00588950352021a055c14120320b4a043c0651aea01a408f8121136e02ba032c1910057002c44a402984be40ba012c2c105ca0b840028c650422154c2a88eff07ce3b2a011c02317ee002c08f8121112a06440ce8d8d136e3462011c0651d2600a4004836104da08cc03c80231b1a062468c806b082208040158c991dd23b9c012825680d7002c0e08346805700240148361004636340c48d1900ca3a4c13682330822080464c86711dce0096407807a804701947498009005208cc20d80231dd20c4445c82010ce1008e014800906c234641f48ec30056019474983ed1dc239642b786791dce3ec4002813b004a18243078ee500463b8a032c02906c208cc0cf81931a32106c6c6402980ca3b8476f80290cfe3ba2014c0651dc20fbc76f80791cb2021c77380ab058202b420c870b1f6238d468c800500520094304860f1dca01ac77140ad8d163a4a055c0871dce18b40328ff507dd021e0328ee10d0a3b7a032c08707d60192043ce93001202b484c80ab010e3b92056ce931dbe1a2477340ab9dbe280c3418ee8810f002472c800b056a0bfc35688951dc6181415740659d863b7c0328d1908c2070c77340659d86118c76f405380f60cac062402781562482012c549041d0026175800b07da08cc1f48065004e00947378f011d9a15c40048cb7022a28941b08f7118c234a40cf8eab01ae38f402c84671e1a3ec40814009804e002c067811d013a0fa40128ecd1a5200ac06783ed1e0201941198361033e3aac029873708ce3c3409d8fb118ca0022029c0530ae21bba012c14d00f20094013806507d208cc1f6807f0016091c1b0811d1ee20a3451280ad063e021c76a8c6b1a6e103c070408780160474512831f025a091c14680eb0ae2021c0698e571a2e184c0cf8e9101ae0b2471940d7825e002c182817e81a71fe420780e11a05021e005811d144a315c6208c250a8e00ac0cf8c4f010e30cc01d8244810f021c3e980578276165a013c06507d20fb4075800100ae06dc08a8361004e04142b880d718ae31042a3829118e6034c61a88030fa23d0c5b380db044d035e0828247051a02b40888e570312064c0788e9101ae268c6fb41118ae2015c075840f05f10416123828d015a3b5473e8c6b0312) (ReplayFast.packedGroup 6 0x2400880190412005c2f7857f04d6020c07c8838801b001400880190412189c2df801700120fcc10283db001a03b400dc0051071006600280e9112a029c106835f068e0a6c0054017885e001400b825501d2029c119891d045a0a3a00bc20904cd00562f582090c460f9403640118022069c00480a70022001402a80c901d2225459181fe802303a4002822d1071003e110842d0aaa180429f400b8bae1f6c03d8e4c801300140748579001210ac20182210ca6404c00580051ede00bc1af8b31018d002e00280e90012352c167800501d20832004c00501d215e4158400787f203a41784005800e00440028427082e186c21e4007800e0c8c110800505b6002c44a8015001e001c1918221000a0b6c005801d112a002408f812100c6005a00ac25507720062003c221000a0b6c12a800b112a101412581e90472082400a861d000e0cac00b801983e2006c0924017935e019c1c488e2802b001411081e9041208e40058405002a10e430c8018802b005c08a80148037028c4774015800a08840f482090bfe101400a8026802f00441f94015865600ea008c005003a0884202837f14d23c5c1ed85592076157c310801104720fa4003811f02420cac06e8431002e032c1ba900f19150046002837f003a0f6c0e2800f8646082401d4005803a003c00280bd002a0024090811f00c6004200ac00f000a080405e8011804200ea007c233084e105c161831b047a08fc00a8fe502f6038c03f8179202100160028009023e007409080630442042c01d4005803e047c07180dd0242004437381410442080c005801d112a1014012832b06d2032c3eb80a5001e022c00286111241003e00e800b044204840a0840506560da444a811f01ba032c3eb88fb001e01d452b801b0156155405440258dce05040038275194e002c22781011241007e00886e7028201d434c82210406002c00e8895080a0fb4490801f0b4e09d4357860100861744038803b028e247421f84b320161f6c1a3810102520264653815f05a2245a00fc405001600660e080068023002c00e8405070e00440bf8c4902fa04b417b880f075601140ea801f0ba617844198085071a3d9c12d8a710462414429f84390abe006408a8221101e175c010800b112a248403d8177004a02240798c230ff234d200cc5d70042002c00c8894803f0e1c008800b02fe203c003823f0bae01142028c490042225400f807b124205dc69c8d270c1a34d200fcca9039500461c3802100160074008801f00520554003823d00560d0c7e087b303a201cc109402b8bae055444a832900f6063c68640298042203c01b89210ce2002c00e803d005600a4127802d0126026c1358116807b002c00e889504a600f43388040806f19c4005801d112a29a4011803704a600f4020c003031216bc1c7897c807b002c0a18a3e806f19c412b802a805b0a8c4f1402b800635b43088d98804719c44da80510516074c001401f80220e1c00e82210ba6178441983a3018227ec33680850872045400f880f004615842204023803a09f409a89210016225412b803d013e366200fc38d001603d404b8df10686060c1924011870e008400e8121003e008c102809503460042011c1210126002c44a802b101e19c401480228057002c0aa8007043d00a644a824f147e079c51f84ed0272086409e8dc10f09008e00181df0c22001200fd037070e0084005801d112a1014075801f212a175c52b85e7101e0144040828b046a35740d4804b1b020b8c0a54021803a1014110832306d610a40a385d3000d007e0058895003e203c028898511d625ec34889828023047c06e81210016007444a8405011a174c210826304ca0dac058801f147a0044176401f82aa024200ec22107a202ec20281c706321ffc1fe801f039600741ea80210bd6179450681dd01410086202801f04420f440e383190ffe0ff40e580b90176047c071801d07aa0084102800706c20f9c056840701d600140b287a50e1a04c408c800b0b5632ec326852d1242008c0ef80a504ae03dc105402381d6184c3088ddd069e3022010c1c7032e01f200ec1c70e9a41141f9401b8ba61a6402d84dc802b00741fb83f10ab200541bf830e802b0054125800b0fae21f200ac11f07ee0fc42ac89a101fa0b54030801f00bd0016002823d003605745ca8023005600540108bf903263a7c48e814502be3f1c3af8e388043006c0ca802a803700140158021003612946c9401b800a00540118163005a2fe471c807f003600dc014402d8056068401640298afa0de417b8028806f08f4175800b04963f94190834504022af4141402d802a00b408f8121136e2eb2016c00b005a049c04e8ff90f6500b6011800502c633b402c857d07c21e547ad8cf7003608f41758379044a035417b82711a4a40447f28028804300140158015005a00dc5f38e9f004231a201bc0050056005401b8bf900420bba01bc1ad005500b66ba81ad1b25008603f80790016312414084290199007611e8fe4803701e4002802b00360cac1fc803a80370fe400587dd068e129474f400586c20054002801d177e00b40108be70036002c08f8189175a0104069401b802a001400e8bbf005a00845f38a150036002c13681e1023e04840c48bad006e0104003815500ee1074180855506d6167430e85d080832f5c005880f0416)) (q (ReplayFast.packedGroup 5 0xeec0248007001201ec48e80170402006e0bb8150802f030c6a04009800a001c0c380090016247400883bb0a96000c1008000801f00441dd84a5001601240c3800e800f004400283bb094a002c02481870466001c007c07b049a34ba003c2330022107c0c3801f00220014005854b15a60e2c003803500660adc007866e800f27840c3801f15a608cc00280d101fe1294008800b00920eec0c383db0052001c0f54005830e007c0088023004200c40a98027000a102c2a1810d0005002e005801b002e280c31690a10879006e008801700ea0e1c1bb40178022002c05a83ab0c5a005c1c5801b0a860cdc43282010789006e008800b002e02d40c3805d083600740914017a042005a005c1870016002400883cf0016000c37882410bad002e00d8233091a061c111800a803700441d582970fbe175a00bc5d716c20e441c3815a8007095c0014011802e2462003c0070022006a015c36f0035001600285de8053001c2f04027800a1212012c0050d8d008e0028b30804300142d6401f800a352a00ec005209500660f7801a802f07ec00d401583ea006a009c0fb003500460f28894801f08cc15f400d84662e52005c2331fc90006002800102be085c0f788e08007000c00280bf031224740af821703de23841cb838e80070014027817f017e19c46b68d99001621640018407001a2f240b287a11f06003c6c48881008e3552007c49f1b3e0f9c6d3861302110036338804f02fe35b4005800307ae0014338804f02fe35b4005800310b202fc00682b907d2127c6cf400d809e0c0a001c005009e05fc3388d6d10ae36640018da70c26001c42e400b82263662001c671009e05fc6cc800b00020014003885d070e0e8c00185af10bd002e0028007009e05fc05f800b088a0fac011844f074641142008288801719c4027817f0016095c0878bc8801719c412b8d98801300147b04007801208842f99063001217cc21c80050012001c1ff80e901ca039c10680090646004a003c00501d200242f98007039a083400280090016039c07285f3000e0734074800d001e423c18f9027000a03a444a87db011e20e2007c0050016001c07483031cd20fca006c3230012002c07380e50be6001c0e680e9076e0d1a005cfff0011001e00485f30872001c00485f301ca039c00680a70036003c133800502e603a41f6889503c22c8c00583b70191003e002801b001a002407380e501d2001c1f685f3068e099c0f083b7036500360048c9d041200242f98623002a003a004c00901d2004484483c70412082a004c011002e17bc00c8209071a00342bf800915ca001402a808300720c4a004c005001a) (ReplayFast.packedGroup 3 0x624640008383002a2362001c0bf0003004400083bb0011000600880010402001c40780050005001e0028001123a00441c38201026a0542002c00504660582000c1870002055400080050022061c0158f8f17c60eb40098025174500061cf8007001624740088337030e2bf482680008017061c008800715fa312486880d900022472004c01911b1001e0028187000e1e7420a4007800a001c01f8414800f061c588800c800b061c00f80110016001400383cf0012152c0018ad3020d0026008800b0092001c1e780050776003c119801b1239001e008800b000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27471 : (runProg 6 (evenMask 217) (s27471,get4 s27471 0) p27471).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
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
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [20, 12] (by decide))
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
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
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
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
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
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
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
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4189 := (m.poolC true [14, 19] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 57] [12] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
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
  have Z6097 := (m.poolC false [5, 63] [12] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 63] [60] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6211 := (m.poolC false [9, 51] [60] 0 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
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
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6501 := (m.poolC false [27, 39] [12] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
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
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6631 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6633 := (m.poolC false [43, 53] [12] 0 0 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6677 := (m.poolC false [53, 57] [12] 0 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [57, 63] [12] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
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
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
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
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h15 h16 h20 h60 h64 h79 h80 h84 h88 h99 h100 h103 h104 h106 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4189 u15 15) u20 20) u79 79) u84 84)
  have u81 := (R (R (R (R Z4190 u15 15) u20 20) u79 79) u84 84)
  have u33 := (R (R (R (R Z4191 u15 15) u20 20) u79 79) u84 84)
  have u97 := (R (R (R (R Z4192 u15 15) u20 20) u79 79) u84 84)
  have u42 := (R (R (R (R (R Z5201 u15 15) u20 20) u79 79) u84 84) u106 106)
  have good : Claims4 f s27471 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3873,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u16 Z797 16),Z5974,(R u16 Z797 16),(R u16 Z797 16)⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z6861 u104 104),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2841,(R Z7536 u99 99),Z2841,Z2841⟩⟩,⟨⟨(R u100 Z182 100),Z4854,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z1174,Z6192,Z1174,Z1174⟩,⟨Z2219,Z7082,Z2219,Z2219⟩,⟨(R u60 Z3061 60),(R Z7679 u88 88),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R u16 Z364 16),Z5118,(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1380,(R Z6486 u88 88),Z1380,Z1380⟩,⟨(R Z2381 u106 106),(R Z7236 u88 88),(R Z2381 u106 106),(R Z2381 u106 106)⟩,⟨Z3339,(R (R Z7807 u64 64) u104 104),Z3339,Z3339⟩⟩,⟨⟨Z562,(R (R Z5303 u15 15) u79 79),Z562,Z562⟩,⟨(R u29 Z1506 29),Z6668,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2603 113),Z7351,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4735 u20 20) u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z934 u81 81),Z6016,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1969,Z6911,Z1969,Z1969⟩,⟨(R (R Z2889 u88 88) u104 104),Z7552,(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨Z273,(R (R Z4928 u15 15) u79 79),Z273,Z273⟩,⟨Z1215,(R Z6258 u99 99),Z1215,Z1215⟩,⟨(R u60 (R u42 Z2254 42) 60),(R Z7116 u88 88),(R u60 (R u42 Z2254 42) 60),(R u60 (R u42 Z2254 42) 60)⟩,⟨Z3158,(R Z7706 u104 104),Z3158,Z3158⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R (R Z5204 u15 15) u20 20) u79 79) u84 84),(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨Z1410,(R Z6540 u104 104),Z1410,Z1410⟩,⟨Z2473,(R Z7266 u104 104),Z2473,Z2473⟩,⟨Z3425,Z7835,Z3425,Z3425⟩⟩,⟨⟨(R u16 Z578 16),(R (R Z5352 u20 20) u84 84),(R u16 Z578 16),(R u16 Z578 16)⟩,⟨(R u29 Z1555 29),Z6741,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2720 113),(R Z7382 u64 64),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4772 u15 15) u79 79),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u93 Z1082 93),Z6058,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z2044,(R (R Z6981 u64 64) u88 88),Z2044,Z2044⟩,⟨(R u60 (R u42 Z2962 42) 60),(R Z7617 u64 64),(R u60 (R u42 Z2962 42) 60),(R u60 (R u42 Z2962 42) 60)⟩⟩,⟨⟨Z293,Z4955,Z293,Z293⟩,⟨Z1307,Z6408,Z1307,Z1307⟩,⟨(R u109 Z2313 109),Z7160,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3242,Z7730,Z3242,Z3242⟩⟩,⟨⟨Z480,(R (R Z5226 u15 15) u79 79),Z480,Z480⟩,⟨(R Z1462 u124 124),(R Z6584 u99 99),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨Z2522,(R Z7291 u64 64),Z2522,Z2522⟩,Z3498⟩,⟨⟨Z607,(R (R Z5414 u20 20) u84 84),Z607,Z607⟩,⟨Z1645,Z6772,Z1645,Z1645⟩,⟨Z2774,Z7497,Z2774,Z2774⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4798 u20 20) u84 84),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1139,Z6094,Z1139,Z1139⟩,⟨(R u42 Z2150 42),(R (R Z7015 u64 64) u104 104),(R u42 Z2150 42),(R u42 Z2150 42)⟩,⟨Z3012,(R (R (R Z7659 u64 64) u88 88) u99 99),Z3012,Z3012⟩⟩,⟨⟨(R u103 Z333 103),(R (R Z5061 u15 15) u79 79),(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1347,(R Z6452 u88 88),Z1347,Z1347⟩,⟨(R u45 (R u42 Z2330 42) 45),(R Z7203 u88 88),(R u45 (R u42 Z2330 42) 45),(R u45 (R u42 Z2330 42) 45)⟩,⟨Z3306,(R (R Z7770 u99 99) u104 104),Z3306,Z3306⟩⟩,⟨⟨Z532,(R (R Z5256 u15 15) u79 79),Z532,Z532⟩,⟨(R u93 Z1487 93),(R Z6622 u104 104),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2555 113),(R (R Z7334 u88 88) u99 99),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3564⟩,⟨⟨Z696,Z5624,Z696,Z696⟩,⟨(R (R (R Z1788 u33 33) u36 36) u39 39),(R Z6827 u88 88),(R (R (R Z1788 u33 33) u36 36) u39 39),(R (R (R Z1788 u33 33) u36 36) u39 39)⟩,⟨(R Z2812 u39 39),Z7516,(R Z2812 u39 39),(R Z2812 u39 39)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3877,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z883,(R Z5984 u88 88),Z883,Z883⟩,⟨Z1925,Z6869,Z1925,Z1925⟩,⟨Z2847,(R Z7540 u104 104),Z2847,Z2847⟩⟩,⟨⟨(R u65 Z221 65),Z4874,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1192,(R Z6202 u104 104),Z1192,Z1192⟩,⟨(R Z2236 u99 99),(R Z7086 u99 99),(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨(R u60 Z3068 60),(R Z7683 u88 88),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R u16 Z368 16),Z5163,(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1391,(R Z6500 u99 99),Z1391,Z1391⟩,⟨(R u45 Z2394 45),Z7241,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3355,(R (R Z7811 u64 64) u104 104),Z3355,Z3355⟩⟩,⟨⟨(R u16 Z566 16),(R (R Z5313 u20 20) u84 84),(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R u29 Z1510 29),Z6680,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2616 113),Z7360,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4745,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z962 u17 17),Z6022,(R Z962 u17 17),(R Z962 u17 17)⟩,⟨(R Z1973 u104 104),Z6925,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2893,(R Z7556 u64 64),Z2893,Z2893⟩⟩,⟨⟨Z281,(R (R Z4935 u15 15) u79 79),Z281,Z281⟩,⟨(R Z1224 u20 20),Z6284,(R Z1224 u20 20),(R Z1224 u20 20)⟩,⟨(R u100 Z2273 100),Z7122,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨(R Z3182 u64 64),(R Z7710 u104 104),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z5209 u15 15) u79 79),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u60 Z1417 60),Z6552,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R (R Z2486 u80 80) u104 104),(R (R Z7271 u64 64) u104 104),(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,⟨Z3452,Z7846,Z3452,Z3452⟩⟩,⟨⟨(R u16 Z582 16),(R (R Z5364 u20 20) u84 84),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u29 Z1568 29),(R Z6752 u88 88),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2736,(R Z7387 u64 64),Z2736,Z2736⟩,Z3708⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4780 u15 15) u79 79),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1095,(R Z6066 u99 99),Z1095,Z1095⟩,⟨(R (R Z2051 u36 36) u39 39),Z6986,(R (R Z2051 u36 36) u39 39),(R (R Z2051 u36 36) u39 39)⟩,⟨(R (R Z2993 u106 106) u124 124),(R Z7638 u88 88),(R (R Z2993 u106 106) u124 124),(R (R Z2993 u106 106) u124 124)⟩⟩,⟨⟨Z297,Z4990,Z297,Z297⟩,⟨Z1323,(R Z6416 u99 99),Z1323,Z1323⟩,⟨(R u109 Z2317 109),(R Z7176 u88 88),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3259,(R Z7741 u104 104),Z3259,Z3259⟩⟩,⟨⟨Z496,(R (R Z5235 u15 15) u79 79),Z496,Z496⟩,⟨(R u29 Z1468 29),(R Z6594 u99 99),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u49 Z2526 49),(R Z7311 u99 99),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3527⟩,⟨⟨(R Z614 u80 80),Z5448,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R (R Z1656 u80 80) u88 88),Z6777,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨Z2778,(R (R Z7504 u88 88) u104 104),Z2778,Z2778⟩,Z3762⟩⟩,⟨⟨⟨Z141,Z4809,Z141,Z141⟩,⟨(R Z1143 u88 88),Z6114,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u42 Z2157 42),Z7024,(R u42 Z2157 42),(R u42 Z2157 42)⟩,⟨Z3042,(R (R Z7663 u88 88) u104 104),Z3042,Z3042⟩⟩,⟨⟨(R Z347 u79 79),(R (R Z5068 u15 15) u79 79),(R Z347 u79 79),(R Z347 u79 79)⟩,⟨Z1353,(R (R Z6460 u88 88) u99 99),Z1353,Z1353⟩,⟨(R u45 (R u42 Z2334 42) 45),Z7209,(R u45 (R u42 Z2334 42) 45),(R u45 (R u42 Z2334 42) 45)⟩,⟨(R Z3313 u124 124),(R (R Z7774 u99 99) u104 104),(R Z3313 u124 124),(R Z3313 u124 124)⟩⟩,⟨⟨(R Z537 u15 15),(R (R Z5263 u15 15) u79 79),(R Z537 u15 15),(R Z537 u15 15)⟩,⟨(R u93 Z1491 93),Z6631,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2574,(R Z7338 u88 88),Z2574,Z2574⟩,Z3572⟩,⟨⟨(R Z720 u80 80),Z5704,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u100 Z1859 100),Z6832,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2818,(R Z7522 u99 99),Z2818,Z2818⟩,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3881,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z907 u17 17) u20 20),(R Z5996 u99 99),(R (R Z907 u17 17) u20 20),(R (R Z907 u17 17) u20 20)⟩,⟨Z1940,(R Z6877 u64 64),Z1940,Z1940⟩,⟨Z2856,(R Z7544 u104 104),Z2856,Z2856⟩⟩,⟨⟨Z244,(R (R Z4904 u15 15) u79 79),Z244,Z244⟩,⟨(R Z1196 u88 88),Z6212,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R Z2241 u99 99),Z7090,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨(R (R u60 Z3077 60) u64 64),(R Z7696 u64 64),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨Z372,(R (R (R (R Z5193 u15 15) u20 20) u79 79) u84 84),Z372,Z372⟩,⟨Z1396,Z6510,Z1396,Z1396⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z7249 u104 104),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3380,Z7821,Z3380,Z3380⟩⟩,⟨⟨(R u16 Z570 16),(R (R Z5322 u20 20) u84 84),(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u93 Z1530 93),Z6704,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u100 Z2660 100),(R (R Z7369 u64 64) u99 99),(R u100 Z2660 100),(R u100 Z2660 100)⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4757,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z985 u81 81) u84 84),Z6034,(R (R Z985 u81 81) u84 84),(R (R Z985 u81 81) u84 84)⟩,⟨(R u103 Z2019 103),Z6952,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u113 Z2928 113),Z7595,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z285,(R (R Z4940 u20 20) u84 84),Z285,Z285⟩,⟨(R u29 Z1255 29),(R Z6370 u104 104),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R (R Z2291 u106 106) u124 124),(R (R Z7137 u99 99) u104 104),(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨Z3206,Z7716,Z3206,Z3206⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z5216 u15 15) u79 79),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u60 Z1429 60),Z6564,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),(R Z7277 u64 64),(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩,Z3470⟩,⟨⟨Z589,(R (R Z5384 u20 20) u84 84),Z589,Z589⟩,⟨(R u93 Z1590 93),Z6759,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2749,(R Z7394 u64 64),Z2749,Z2749⟩,Z3715⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4786 u20 20) u84 84),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1114,Z6078,Z1114,Z1114⟩,⟨(R (R Z2055 u36 36) u39 39),(R Z6992 u99 99),(R (R Z2055 u36 36) u39 39),(R (R Z2055 u36 36) u39 39)⟩,⟨(R Z2997 u106 106),(R Z7646 u88 88),(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨(R Z321 u15 15),Z5006,(R Z321 u15 15),(R Z321 u15 15)⟩,⟨Z1335,Z6428,Z1335,Z1335⟩,⟨(R u109 Z2321 109),(R Z7180 u104 104),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3292,(R Z7753 u64 64),Z3292,Z3292⟩⟩,⟨⟨Z506,(R (R Z5242 u15 15) u79 79),Z506,Z506⟩,⟨(R u29 Z1474 29),(R Z6602 u104 104),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u49 Z2531 49),Z7316,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3533⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z5477,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u42 Z1730 42),(R Z6810 u104 104),(R u42 Z1730 42),(R u42 Z1730 42)⟩,⟨Z2783,(R Z7508 u88 88),Z2783,Z2783⟩,Z3793⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z4815,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨Z1148,(R Z6134 u99 99),Z1148,Z1148⟩,⟨(R u42 Z2162 42),(R Z7030 u64 64),(R u42 Z2162 42),(R u42 Z2162 42)⟩,⟨(R Z3048 u124 124),(R Z7670 u88 88),(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨Z356,(R (R Z5073 u20 20) u84 84),Z356,Z356⟩,⟨Z1357,(R Z6468 u88 88),Z1357,Z1357⟩,⟨(R u45 Z2338 45),(R Z7227 u88 88),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3320,(R Z7789 u99 99),Z3320,Z3320⟩⟩,⟨⟨Z546,(R (R Z5279 u15 15) u79 79),Z546,Z546⟩,⟨(R u93 Z1495 93),Z6636,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2578 49),Z7343,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3591⟩,⟨⟨(R u16 Z789 16),Z5752,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R (R u100 (R Z1866 u99 99) 100) u104 104),(R Z6838 u64 64),(R (R u100 (R Z1866 u99 99) 100) u104 104),(R (R u100 (R Z1866 u99 99) 100) u104 104)⟩,⟨Z2822,Z7527,Z2822,Z2822⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨Z35,Z3885,Z35,Z35⟩,⟨(R (R Z930 u81 81) u84 84),Z6006,(R (R Z930 u81 81) u84 84),(R (R Z930 u81 81) u84 84)⟩,⟨Z1956,(R Z6905 u88 88),Z1956,Z1956⟩,⟨Z2868,Z7548,Z2868,Z2868⟩⟩,⟨⟨Z263,(R (R Z4923 u15 15) u79 79),Z263,Z263⟩,⟨Z1205,Z6222,Z1205,Z1205⟩,⟨(R u42 Z2246 42),(R Z7094 u64 64),(R u42 Z2246 42),(R u42 Z2246 42)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7702 u99 99),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),(R (R (R (R Z5197 u15 15) u20 20) u79 79) u84 84),(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z1406,Z6524,Z1406,Z1406⟩,⟨(R u16 Z2444 16),(R (R Z7257 u99 99) u104 104),(R u16 Z2444 16),(R u16 Z2444 16)⟩,⟨Z3390,(R Z7831 u64 64),Z3390,Z3390⟩⟩,⟨⟨Z574,(R (R Z5341 u20 20) u84 84),Z574,Z574⟩,⟨(R u93 Z1534 93),Z6720,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2682 49),(R Z7375 u104 104),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R (R Z4768 u15 15) u20 20) u79 79) u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u29 Z1044 29),Z6050,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R (R u103 (R Z2026 u99 99) 103) u104 104),(R Z6972 u88 88),(R (R u103 (R Z2026 u99 99) 103) u104 104),(R (R u103 (R Z2026 u99 99) 103) u104 104)⟩,⟨Z2942,(R Z7605 u104 104),Z2942,Z2942⟩⟩,⟨⟨Z289,(R (R Z4947 u20 20) u84 84),Z289,Z289⟩,⟨(R u93 Z1292 93),Z6382,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u45 Z2306 45),Z7152,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3211,Z7720,Z3211,Z3211⟩⟩,⟨⟨(R u42 Z472 42),(R (R Z5221 u15 15) u79 79),(R u42 Z472 42),(R u42 Z472 42)⟩,⟨Z1442,(R (R Z6572 u99 99) u104 104),Z1442,Z1442⟩,⟨(R u113 Z2511 113),Z7284,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3489⟩,⟨⟨Z600,(R (R Z5389 u20 20) u84 84),Z600,Z600⟩,⟨Z1606,(R Z6767 u88 88),Z1606,Z1606⟩,⟨Z2762,(R Z7493 u104 104),Z2762,Z2762⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4793 u20 20) u84 84),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1127,Z6086,Z1127,Z1127⟩,⟨(R u109 Z2121 109),(R (R Z7008 u64 64) u99 99),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u60 Z3005 60),(R (R (R Z7652 u88 88) u99 99) u104 104),(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨(R (R Z325 u15 15) u39 39),(R (R (R (R Z5057 u15 15) u20 20) u79 79) u84 84),(R (R Z325 u15 15) u39 39),(R (R Z325 u15 15) u39 39)⟩,⟨Z1343,Z6436,Z1343,Z1343⟩,⟨(R u109 Z2325 109),Z7185,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3299,Z7761,Z3299,Z3299⟩⟩,⟨⟨(R Z510 u106 106),(R (R Z5247 u15 15) u79 79),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R u29 Z1483 29),(R Z6610 u104 104),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u113 Z2551 113),(R Z7323 u99 99),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3546⟩,⟨⟨Z671,Z5538,Z671,Z671⟩,⟨(R u100 Z1754 100),(R Z6822 u88 88),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2787,Z7512,Z2787,Z2787⟩,Z3800⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4827,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨Z1161,Z6170,Z1161,Z1161⟩,⟨Z2199,Z7050,Z2199,Z2199⟩,⟨(R u60 Z3054 60),(R Z7674 u88 88),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z360,(R (R Z5084 u20 20) u84 84),Z360,Z360⟩,⟨Z1363,(R Z6476 u88 88),Z1363,Z1363⟩,⟨(R u109 Z2359 109),(R Z7232 u88 88),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3331,(R (R Z7802 u64 64) u104 104),Z3331,Z3331⟩⟩,⟨⟨Z558,(R (R Z5284 u15 15) u79 79),Z558,Z558⟩,⟨(R u29 Z1501 29),Z6656,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2589 49),Z7347,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3614⟩,⟨⟨(R u16 Z793 16),Z5958,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R (R u100 Z1870 100) u104 104),(R Z6856 u104 104),(R (R u100 Z1870 100) u104 104),(R (R u100 Z1870 100) u104 104)⟩,⟨(R u103 Z2832 103),(R (R Z7531 u99 99) u104 104),(R u103 Z2832 103),(R u103 Z2832 103)⟩,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3874,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u16 (R Z798 u15 15) 16),Z5978,(R u16 (R Z798 u15 15) 16),(R u16 (R Z798 u15 15) 16)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z6862 u64 64) u104 104),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2843,(R Z7537 u99 99),Z2843,Z2843⟩⟩,⟨⟨(R u100 Z185 100),Z4855,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨Z1186,Z6194,Z1186,Z1186⟩,⟨Z2222,(R Z7083 u88 88),Z2222,Z2222⟩,⟨(R u60 Z3062 60),(R Z7680 u88 88),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z365,Z5132,Z365,Z365⟩,⟨Z1381,(R Z6488 u88 88),Z1381,Z1381⟩,⟨Z2382,(R (R Z7237 u64 64) u88 88),Z2382,Z2382⟩,⟨Z3351,(R Z7808 u104 104),Z3351,Z3351⟩⟩,⟨⟨(R Z563 u79 79),(R (R Z5308 u15 15) u79 79),(R Z563 u79 79),(R Z563 u79 79)⟩,⟨(R u29 Z1507 29),Z6676,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2605 113),(R Z7352 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4736,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z936,Z6017,Z936,Z936⟩,⟨Z1970,Z6914,Z1970,Z1970⟩,⟨(R (R Z2890 u88 88) u104 104),Z7553,(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨Z275,(R (R Z4931 u15 15) u79 79),Z275,Z275⟩,⟨Z1216,(R Z6260 u99 99),Z1216,Z1216⟩,⟨(R u42 Z2255 42),(R (R Z7117 u64 64) u88 88),(R u42 Z2255 42),(R u42 Z2255 42)⟩,⟨(R Z3179 u64 64),(R Z7707 u104 104),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z406,(R (R (R (R Z5206 u15 15) u20 20) u79 79) u84 84),Z406,Z406⟩,⟨Z1411,Z6546,Z1411,Z1411⟩,⟨(R (R Z2483 u80 80) u104 104),(R Z7267 u104 104),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,⟨Z3427,(R Z7836 u64 64),Z3427,Z3427⟩⟩,⟨⟨Z579,(R (R Z5354 u20 20) u84 84),Z579,Z579⟩,⟨(R u29 Z1557 29),(R Z6747 u64 64),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2726 113),Z7383,(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3691⟩⟩,⟨⟨⟨Z87,(R (R Z4773 u15 15) u79 79),Z87,Z87⟩,⟨(R u93 Z1083 93),Z6060,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z2045,Z6982,Z2045,Z2045⟩,⟨(R u42 Z2965 42),Z7625,(R u42 Z2965 42),(R u42 Z2965 42)⟩⟩,⟨⟨Z294,Z4962,Z294,Z294⟩,⟨Z1309,Z6410,Z1309,Z1309⟩,⟨(R u109 Z2314 109),Z7161,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3245,(R (R Z7733 u99 99) u104 104),Z3245,Z3245⟩⟩,⟨⟨Z486,(R (R Z5231 u15 15) u79 79),Z486,Z486⟩,⟨(R (R Z1463 u84 84) u124 124),(R Z6586 u99 99),(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R u49 Z2523 49),Z7307,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3500⟩,⟨⟨Z611,(R (R Z5417 u20 20) u84 84),Z611,Z611⟩,⟨(R (R Z1653 u80 80) u88 88),Z6774,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨Z2775,(R Z7501 u88 88),Z2775,Z2775⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4799,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1140,Z6096,Z1140,Z1140⟩,⟨(R u42 Z2151 42),Z7016,(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨Z3015,(R (R Z7660 u88 88) u104 104),Z3015,Z3015⟩⟩,⟨⟨(R u103 Z336 103),(R (R Z5062 u15 15) u79 79),(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1348,(R Z6454 u88 88),Z1348,Z1348⟩,⟨(R u45 Z2331 45),(R Z7206 u99 99),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3310,(R (R Z7771 u99 99) u104 104),Z3310,Z3310⟩⟩,⟨⟨(R Z533 u15 15),(R (R Z5257 u15 15) u79 79),(R Z533 u15 15),(R Z533 u15 15)⟩,⟨(R u93 Z1488 93),(R Z6624 u104 104),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2556 113),(R (R Z7335 u88 88) u104 104),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3566⟩,⟨⟨Z714,Z5674,Z714,Z714⟩,⟨(R (R Z1789 u33 33) u36 36),(R (R Z6828 u64 64) u88 88),(R (R Z1789 u33 33) u36 36),(R (R Z1789 u33 33) u36 36)⟩,⟨Z2815,Z7517,Z2815,Z2815⟩,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3878,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z904 u17 17) u20 20),Z5988,(R (R Z904 u17 17) u20 20),(R (R Z904 u17 17) u20 20)⟩,⟨Z1930,Z6874,Z1930,Z1930⟩,⟨Z2850,(R Z7541 u104 104),Z2850,Z2850⟩⟩,⟨⟨(R u65 Z226 65),Z4875,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1193,(R Z6204 u104 104),Z1193,Z1193⟩,⟨(R Z2237 u99 99),(R Z7087 u104 104),(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨(R u60 Z3072 60),(R Z7689 u104 104),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨Z369,Z5164,Z369,Z369⟩,⟨Z1392,(R Z6501 u104 104),Z1392,Z1392⟩,⟨(R u109 Z2409 109),Z7243,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3357,(R Z7813 u104 104),Z3357,Z3357⟩⟩,⟨⟨Z567,(R (R Z5316 u20 20) u84 84),Z567,Z567⟩,⟨(R u93 Z1527 93),Z6682,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R Z2626 u99 99),(R Z7361 u64 64),(R Z2626 u99 99),(R Z2626 u99 99)⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4747,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z979,Z6024,Z979,Z979⟩,⟨(R Z1974 u104 104),(R Z6931 u64 64),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u49 Z2895 49),Z7559,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z282,(R (R Z4936 u15 15) u79 79),Z282,Z282⟩,⟨(R Z1226 u20 20),(R Z6354 u88 88),(R Z1226 u20 20),(R Z1226 u20 20)⟩,⟨Z2275,Z7123,Z2275,Z2275⟩,⟨Z3183,(R (R Z7711 u64 64) u104 104),Z3183,Z3183⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z5210 u15 15) u79 79),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u60 Z1420 60),Z6556,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R (R Z2487 u80 80) u104 104),Z7272,(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,⟨Z3454,(R Z7848 u64 64),Z3454,Z3454⟩⟩,⟨⟨(R u16 Z583 16),(R (R Z5367 u20 20) u84 84),(R u16 Z583 16),(R u16 Z583 16)⟩,⟨(R u93 Z1580 93),Z6753,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2737,Z7389,Z2737,Z2737⟩,Z3710⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4782 u15 15) u79 79),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1107,(R Z6068 u99 99),Z1107,Z1107⟩,⟨(R (R Z2052 u36 36) u39 39),Z6987,(R (R Z2052 u36 36) u39 39),(R (R Z2052 u36 36) u39 39)⟩,⟨(R Z2994 u124 124),(R Z7639 u88 88),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z298,Z4991,Z298,Z298⟩,⟨Z1327,(R Z6418 u104 104),Z1327,Z1327⟩,⟨(R u109 Z2318 109),Z7177,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3260,(R Z7745 u104 104),Z3260,Z3260⟩⟩,⟨⟨Z497,(R (R Z5236 u15 15) u79 79),Z497,Z497⟩,⟨(R u29 Z1470 29),(R Z6596 u99 99),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u49 Z2528 49),(R Z7312 u104 104),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3528⟩,⟨⟨(R Z616 u80 80),Z5453,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z6778 u64 64),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨Z2780,(R Z7505 u88 88),Z2780,Z2780⟩,Z3763⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4811,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R Z1144 u88 88),Z6116,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u42 Z2158 42),(R Z7026 u64 64),(R u42 Z2158 42),(R u42 Z2158 42)⟩,⟨Z3044,(R (R Z7664 u88 88) u104 104),Z3044,Z3044⟩⟩,⟨⟨Z353,(R (R Z5069 u15 15) u79 79),Z353,Z353⟩,⟨Z1354,(R (R Z6462 u88 88) u104 104),Z1354,Z1354⟩,⟨(R u45 (R u42 Z2335 42) 45),Z7212,(R u45 (R u42 Z2335 42) 45),(R u45 (R u42 Z2335 42) 45)⟩,⟨(R Z3315 u124 124),(R (R (R Z7775 u64 64) u99 99) u104 104),(R Z3315 u124 124),(R Z3315 u124 124)⟩⟩,⟨⟨(R Z538 u15 15),(R (R Z5264 u15 15) u79 79),(R Z538 u15 15),(R Z538 u15 15)⟩,⟨(R u93 Z1492 93),Z6632,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2575,(R Z7339 u88 88),Z2575,Z2575⟩,Z3582⟩,⟨⟨(R Z721 u80 80),Z5707,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u100 Z1860 100),Z6834,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u103 Z2819 103),(R Z7523 u104 104),(R u103 Z2819 103),(R u103 Z2819 103)⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3882,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z908 u17 17),(R Z5998 u104 104),(R Z908 u17 17),(R Z908 u17 17)⟩,⟨Z1943,(R Z6889 u88 88),Z1943,Z1943⟩,⟨Z2859,(R (R Z7545 u64 64) u104 104),Z2859,Z2859⟩⟩,⟨⟨Z247,Z4910,Z247,Z247⟩,⟨(R Z1198 u88 88),Z6214,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2242,Z7091,Z2242,Z2242⟩,⟨(R (R u60 Z3078 60) u64 64),(R (R Z7697 u99 99) u104 104),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨(R u16 Z373 16),(R (R (R (R Z5194 u15 15) u20 20) u79 79) u84 84),(R u16 Z373 16),(R u16 Z373 16)⟩,⟨Z1401,Z6512,Z1401,Z1401⟩,⟨(R u109 Z2420 109),Z7250,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3382,Z7824,Z3382,Z3382⟩⟩,⟨⟨(R u16 Z571 16),(R (R Z5323 u20 20) u84 84),(R u16 Z571 16),(R u16 Z571 16)⟩,⟨(R u93 Z1531 93),(R Z6705 u64 64),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u100 Z2666 100),(R Z7370 u104 104),(R u100 Z2666 100),(R u100 Z2666 100)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4764,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z986 u81 81) u84 84),Z6036,(R (R Z986 u81 81) u84 84),(R (R Z986 u81 81) u84 84)⟩,⟨(R u103 Z2023 103),(R Z6958 u64 64),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u113 Z2933 113),(R Z7596 u64 64),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z286,(R (R Z4941 u20 20) u84 84),Z286,Z286⟩,⟨(R u93 Z1281 93),(R Z6372 u104 104),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u45 Z2298 45),(R (R Z7144 u64 64) u99 99),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3207,(R Z7717 u64 64),Z3207,Z3207⟩⟩,⟨⟨Z455,(R (R Z5217 u15 15) u79 79),Z455,Z455⟩,⟨(R u60 Z1432 60),(R Z6566 u64 64),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u113 Z2506 113),Z7278,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3471⟩,⟨⟨Z593,(R (R Z5385 u20 20) u84 84),Z593,Z593⟩,⟨(R u93 Z1592 93),Z6761,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2750,Z7395,Z2750,Z2750⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4787 u20 20) u84 84),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1116,Z6080,Z1116,Z1116⟩,⟨(R Z2056 u36 36),Z6994,(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨(R (R Z2998 u106 106) u124 124),(R Z7648 u88 88),(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩,⟨⟨(R (R Z322 u15 15) u39 39),Z5008,(R (R Z322 u15 15) u39 39),(R (R Z322 u15 15) u39 39)⟩,⟨Z1336,Z6430,Z1336,Z1336⟩,⟨(R u109 Z2322 109),Z7181,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3293,Z7755,Z3293,Z3293⟩⟩,⟨⟨(R Z507 u106 106),(R (R Z5243 u15 15) u79 79),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨(R u29 Z1475 29),(R Z6604 u104 104),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u49 Z2532 49),Z7317,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3534⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5479,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R (R Z1735 u33 33) u36 36),(R Z6818 u88 88),(R (R Z1735 u33 33) u36 36),(R (R Z1735 u33 33) u36 36)⟩,⟨Z2784,(R Z7509 u88 88),Z2784,Z2784⟩,Z3794⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z4822,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨Z1154,(R Z6136 u99 99),Z1154,Z1154⟩,⟨Z2189,(R Z7033 u64 64),Z2189,Z2189⟩,⟨(R Z3049 u124 124),(R Z7671 u88 88),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z357,(R (R Z5075 u20 20) u84 84),Z357,Z357⟩,⟨Z1358,(R Z6470 u88 88),Z1358,Z1358⟩,⟨(R u45 Z2339 45),(R Z7228 u88 88),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3322,(R (R Z7796 u64 64) u99 99),Z3322,Z3322⟩⟩,⟨⟨Z547,(R (R Z5280 u15 15) u79 79),Z547,Z547⟩,⟨(R u93 Z1496 93),Z6648,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2579 49),(R Z7344 u99 99),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3593⟩,⟨⟨(R u16 Z790 16),Z5806,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R (R u100 (R Z1867 u99 99) 100) u104 104),(R Z6840 u104 104),(R (R u100 (R Z1867 u99 99) 100) u104 104),(R (R u100 (R Z1867 u99 99) 100) u104 104)⟩,⟨(R u103 Z2823 103),Z7528,(R u103 Z2823 103),(R u103 Z2823 103)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3886,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z931 u81 81) u84 84),Z6008,(R (R Z931 u81 81) u84 84),(R (R Z931 u81 81) u84 84)⟩,⟨Z1957,Z6907,Z1957,Z1957⟩,⟨Z2871,Z7549,Z2871,Z2871⟩⟩,⟨⟨Z267,(R (R Z4924 u15 15) u79 79),Z267,Z267⟩,⟨Z1209,Z6224,Z1209,Z1209⟩,⟨(R u60 Z2248 60),(R Z7099 u104 104),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7703 u99 99),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R (R (R (R Z5199 u15 15) u20 20) u79 79) u84 84),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1407,(R Z6534 u99 99),Z1407,Z1407⟩,⟨(R u16 Z2453 16),(R Z7262 u99 99),(R u16 Z2453 16),(R u16 Z2453 16)⟩,⟨Z3413,(R Z7832 u64 64),Z3413,Z3413⟩⟩,⟨⟨Z575,(R (R Z5343 u20 20) u84 84),Z575,Z575⟩,⟨(R u93 Z1535 93),(R Z6723 u104 104),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2708 113),(R (R Z7376 u64 64) u104 104),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4769 u15 15) u79 79),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u93 Z1070 93),Z6052,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R (R u103 Z2027 103) u104 104),(R (R Z6974 u88 88) u104 104),(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨Z2946,(R Z7610 u104 104),Z2946,Z2946⟩⟩,⟨⟨Z290,(R (R Z4948 u20 20) u84 84),Z290,Z290⟩,⟨(R u93 Z1293 93),(R Z6398 u64 64),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u45 Z2308 45),Z7155,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R Z3232 u64 64),Z7721,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u42 Z475 42),(R (R Z5222 u15 15) u79 79),(R u42 Z475 42),(R u42 Z475 42)⟩,⟨Z1445,(R Z6578 u99 99),Z1445,Z1445⟩,⟨(R u113 Z2512 113),Z7285,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3491⟩,⟨⟨Z601,(R (R Z5404 u20 20) u84 84),Z601,Z601⟩,⟨(R u16 Z1623 16),Z6768,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨Z2764,Z7494,Z2764,Z2764⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4794 u20 20) u84 84),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1128,Z6088,Z1128,Z1128⟩,⟨(R u109 Z2122 109),(R Z7009 u104 104),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u60 Z3006 60),(R (R Z7653 u88 88) u99 99),(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩,⟨⟨Z329,(R (R Z5058 u15 15) u79 79),Z329,Z329⟩,⟨Z1344,Z6440,Z1344,Z1344⟩,⟨(R u109 Z2326 109),Z7186,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3300,(R Z7762 u64 64),Z3300,Z3300⟩⟩,⟨⟨(R Z511 u106 106),(R (R Z5249 u15 15) u79 79),(R Z511 u106 106),(R Z511 u106 106)⟩,⟨(R u93 Z1484 93),(R Z6612 u104 104),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2552 113),(R Z7324 u104 104),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3547⟩,⟨⟨(R u16 Z682 16),Z5587,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R (R Z1763 u97 97) u106 106),(R Z6823 u88 88),(R (R Z1763 u97 97) u106 106),(R (R Z1763 u97 97) u106 106)⟩,⟨Z2796,(R Z7513 u99 99),Z2796,Z2796⟩,Z3813⟩⟩,⟨⟨⟨(R u100 Z176 100),Z4836,(R u100 Z176 100),(R u100 Z176 100)⟩,⟨Z1167,Z6184,Z1167,Z1167⟩,⟨Z2209,Z7054,Z2209,Z2209⟩,⟨(R u60 Z3055 60),(R Z7675 u88 88),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R u16 Z361 16),(R (R Z5086 u20 20) u84 84),(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1368,(R Z6480 u88 88),Z1368,Z1368⟩,⟨(R u109 Z2363 109),(R Z7233 u88 88),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3333,(R Z7803 u104 104),Z3333,Z3333⟩⟩,⟨⟨(R Z559 u79 79),(R (R Z5299 u15 15) u79 79),(R Z559 u79 79),(R Z559 u79 79)⟩,⟨(R u29 Z1502 29),Z6658,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2590 49),Z7348,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3615⟩,⟨⟨(R u16 Z794 16),Z5962,(R u16 Z794 16),(R u16 Z794 16)⟩,⟨Z1871,(R Z6858 u104 104),Z1871,Z1871⟩,⟨(R u103 Z2833 103),(R Z7532 u99 99),(R u103 Z2833 103),(R u103 Z2833 103)⟩,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3875,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u16 (R Z802 u15 15) 16),Z5980,(R u16 (R Z802 u15 15) 16),(R u16 (R Z802 u15 15) 16)⟩,⟨(R u109 Z1917 109),Z6867,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2844,(R (R Z7538 u64 64) u99 99),Z2844,Z2844⟩⟩,⟨⟨(R Z188 u84 84),Z4857,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1187,Z6196,Z1187,Z1187⟩,⟨Z2225,Z7084,Z2225,Z2225⟩,⟨(R u60 Z3066 60),(R (R Z7681 u64 64) u88 88),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨Z366,Z5137,Z366,Z366⟩,⟨Z1388,(R (R Z6490 u64 64) u88 88),Z1388,Z1388⟩,⟨(R u45 Z2383 45),Z7238,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3352,(R Z7809 u104 104),Z3352,Z3352⟩⟩,⟨⟨(R Z564 u79 79),(R (R Z5309 u15 15) u79 79),(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u29 Z1508 29),Z6677,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2612 113),(R Z7354 u104 104),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4737,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z959 u17 17) u20 20),Z6018,(R (R Z959 u17 17) u20 20),(R (R Z959 u17 17) u20 20)⟩,⟨(R Z1971 u104 104),(R Z6916 u64 64),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R (R Z2891 u88 88) u104 104),Z7554,(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨Z276,(R (R Z4932 u15 15) u79 79),Z276,Z276⟩,⟨Z1217,Z6270,Z1217,Z1217⟩,⟨(R u60 (R u42 Z2258 42) 60),(R Z7120 u104 104),(R u60 (R u42 Z2258 42) 60),(R u60 (R u42 Z2258 42) 60)⟩,⟨(R Z3180 u64 64),(R Z7708 u104 104),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u1 Z408 1),(R (R (R (R Z5207 u15 15) u20 20) u79 79) u84 84),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1412,Z6548,Z1412,Z1412⟩,⟨(R Z2484 u80 80),(R Z7268 u104 104),(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3434,Z7840,Z3434,Z3434⟩⟩,⟨⟨Z580,(R (R Z5357 u20 20) u84 84),Z580,Z580⟩,⟨(R u29 Z1564 29),Z6748,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2731,Z7384,Z2731,Z2731⟩,Z3696⟩⟩,⟨⟨⟨Z88,(R (R Z4775 u15 15) u79 79),Z88,Z88⟩,⟨(R u93 Z1088 93),Z6062,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z2046,(R Z6984 u104 104),Z2046,Z2046⟩,⟨Z2979,(R (R Z7635 u88 88) u104 104),Z2979,Z2979⟩⟩,⟨⟨Z295,Z4979,Z295,Z295⟩,⟨Z1321,Z6412,Z1321,Z1321⟩,⟨(R u109 Z2315 109),Z7164,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3246,(R Z7739 u99 99),Z3246,Z3246⟩⟩,⟨⟨Z488,(R (R Z5233 u15 15) u79 79),Z488,Z488⟩,⟨(R (R Z1464 u84 84) u124 124),(R Z6588 u99 99),(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R u49 Z2524 49),(R Z7308 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3505⟩,⟨⟨(R Z612 u80 80),Z5420,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R Z1654 u88 88),Z6775,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2776,(R Z7502 u88 88),Z2776,Z2776⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4802,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1141,(R Z6097 u64 64),Z1141,Z1141⟩,⟨(R u42 Z2152 42),Z7019,(R u42 Z2152 42),(R u42 Z2152 42)⟩,⟨Z3018,(R (R Z7661 u88 88) u104 104),Z3018,Z3018⟩⟩,⟨⟨(R u103 Z342 103),(R (R Z5064 u15 15) u79 79),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1349,(R Z6456 u88 88),Z1349,Z1349⟩,⟨(R u45 Z2332 45),(R Z7207 u104 104),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3311 u124 124),(R (R Z7772 u99 99) u104 104),(R Z3311 u124 124),(R Z3311 u124 124)⟩⟩,⟨⟨(R Z534 u15 15),(R (R Z5259 u15 15) u79 79),(R Z534 u15 15),(R Z534 u15 15)⟩,⟨(R u93 Z1489 93),(R (R Z6628 u64 64) u104 104),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2557 113),(R Z7336 u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3569⟩,⟨⟨(R Z718 u80 80),Z5679,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R (R Z1791 u33 33) u39 39),Z6829,(R (R Z1791 u33 33) u39 39),(R (R Z1791 u33 33) u39 39)⟩,⟨(R u103 Z2816 103),Z7519,(R u103 Z2816 103),(R u103 Z2816 103)⟩,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3879,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z905 u17 17) u20 20),Z5990,(R (R Z905 u17 17) u20 20),(R (R Z905 u17 17) u20 20)⟩,⟨Z1936,Z6875,Z1936,Z1936⟩,⟨Z2852,(R Z7542 u104 104),Z2852,Z2852⟩⟩,⟨⟨(R u65 Z227 65),Z4889,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1194,Z6210,Z1194,Z1194⟩,⟨(R Z2239 u99 99),Z7088,(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨(R (R u60 Z3073 60) u64 64),Z7692,(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨(R u16 Z370 16),Z5182,(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1394,(R Z6502 u104 104),Z1394,Z1394⟩,⟨(R u109 (R u103 Z2410 103) 109),Z7245,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3359,(R (R Z7816 u64 64) u104 104),Z3359,Z3359⟩⟩,⟨⟨Z568,(R (R Z5318 u20 20) u84 84),Z568,Z568⟩,⟨(R u93 Z1528 93),Z6684,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2628,(R (R Z7362 u99 99) u104 104),Z2628,Z2628⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4751 u15 15) u79 79),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z983 u81 81) u84 84),(R Z6026 u64 64),(R (R Z983 u81 81) u84 84),(R (R Z983 u81 81) u84 84)⟩,⟨Z1975,(R Z6947 u88 88),Z1975,Z1975⟩,⟨(R u113 Z2921 113),Z7564,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z283,(R (R Z4937 u20 20) u84 84),Z283,Z283⟩,⟨(R Z1227 u20 20),(R Z6366 u99 99),(R Z1227 u20 20),(R Z1227 u20 20)⟩,⟨(R u100 Z2277 100),Z7125,(R u100 Z2277 100),(R u100 Z2277 100)⟩,⟨Z3195,Z7712,Z3195,Z3195⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z5211 u15 15) u79 79),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u60 Z1423 60),Z6560,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u49 Z2490 49),Z7273,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3456⟩,⟨⟨(R u16 Z584 16),(R (R Z5369 u20 20) u84 84),(R u16 Z584 16),(R u16 Z584 16)⟩,⟨(R u93 Z1581 93),(R Z6756 u104 104),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2742,Z7390,Z2742,Z2742⟩,Z3712⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4783 u15 15) u79 79),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1108,(R Z6070 u104 104),Z1108,Z1108⟩,⟨(R (R Z2053 u36 36) u39 39),Z6989,(R (R Z2053 u36 36) u39 39),(R (R Z2053 u36 36) u39 39)⟩,⟨(R (R Z2995 u106 106) u124 124),(R Z7640 u88 88),(R (R Z2995 u106 106) u124 124),(R (R Z2995 u106 106) u124 124)⟩⟩,⟨⟨Z299,Z5001,Z299,Z299⟩,⟨Z1330,(R Z6420 u104 104),Z1330,Z1330⟩,⟨(R u109 Z2319 109),Z7178,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3261,(R (R Z7747 u64 64) u104 104),Z3261,Z3261⟩⟩,⟨⟨Z499,(R (R Z5238 u15 15) u79 79),Z499,Z499⟩,⟨(R u29 Z1471 29),(R (R Z6598 u64 64) u99 99),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u49 Z2529 49),Z7313,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3530⟩,⟨⟨(R Z617 u80 80),Z5460,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R (R Z1658 u80 80) u88 88),(R Z6798 u104 104),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨Z2781,(R Z7506 u88 88),Z2781,Z2781⟩,Z3765⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4812,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R Z1145 u88 88),(R Z6122 u88 88),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u42 Z2159 42),Z7028,(R u42 Z2159 42),(R u42 Z2159 42)⟩,⟨(R Z3046 u124 124),(R (R Z7665 u88 88) u104 104),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨Z354,(R (R Z5071 u15 15) u79 79),Z354,Z354⟩,⟨Z1355,(R (R Z6464 u88 88) u104 104),Z1355,Z1355⟩,⟨(R u45 (R u42 Z2336 42) 45),(R Z7219 u104 104),(R u45 (R u42 Z2336 42) 45),(R u45 (R u42 Z2336 42) 45)⟩,⟨(R Z3316 u124 124),(R (R Z7786 u64 64) u99 99),(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩,⟨⟨Z541,(R (R Z5266 u15 15) u79 79),Z541,Z541⟩,⟨(R u93 Z1493 93),Z6633,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2576 49),(R Z7341 u88 88),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3585⟩,⟨⟨Z722,Z5721,Z722,Z722⟩,⟨(R u100 Z1864 100),Z6835,(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨Z2820,Z7524,Z2820,Z2820⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3883,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z926,(R Z6000 u104 104),Z926,Z926⟩,⟨Z1948,(R Z6893 u104 104),Z1948,Z1948⟩,⟨(R Z2864 u64 64),Z7546,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z261,(R (R (R (R Z4921 u15 15) u20 20) u79 79) u84 84),Z261,Z261⟩,⟨Z1203,Z6216,Z1203,Z1203⟩,⟨(R u42 Z2243 42),Z7092,(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7698 u99 99),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z380,(R (R (R (R Z5195 u15 15) u20 20) u79 79) u84 84),Z380,Z380⟩,⟨Z1402,Z6514,Z1402,Z1402⟩,⟨(R u109 (R u103 Z2422 103) 109),Z7254,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3385,Z7825,Z3385,Z3385⟩⟩,⟨⟨(R u16 Z572 16),(R (R Z5325 u20 20) u84 84),(R u16 Z572 16),(R u16 Z572 16)⟩,⟨(R u93 Z1532 93),Z6713,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R (R Z2676 u84 84) u124 124),(R Z7372 u104 104),(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4766,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z988 u81 81),Z6038,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R (R u103 (R Z2024 u99 99) 103) u104 104),(R Z6970 u64 64),(R (R u103 (R Z2024 u99 99) 103) u104 104),(R (R u103 (R Z2024 u99 99) 103) u104 104)⟩,⟨(R u113 Z2934 113),(R (R Z7597 u99 99) u104 104),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z287,(R (R Z4943 u20 20) u84 84),Z287,Z287⟩,⟨(R u93 Z1286 93),Z6378,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u45 Z2302 45),(R Z7145 u104 104),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3208,Z7718,Z3208,Z3208⟩⟩,⟨⟨Z459,(R (R Z5218 u15 15) u79 79),Z459,Z459⟩,⟨(R Z1434 u20 20),(R Z6568 u64 64),(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨(R u113 Z2507 113),Z7280,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3472⟩,⟨⟨Z594,(R (R Z5386 u20 20) u84 84),Z594,Z594⟩,⟨(R u93 Z1594 93),(R Z6763 u64 64),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2754,(R Z7489 u88 88),Z2754,Z2754⟩,Z3718⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4788 u20 20) u84 84),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1119,Z6082,Z1119,Z1119⟩,⟨Z2083,Z6999,Z2083,Z2083⟩,⟨Z2999,(R Z7650 u88 88),Z2999,Z2999⟩⟩,⟨⟨(R Z323 u39 39),Z5010,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1337,Z6432,Z1337,Z1337⟩,⟨(R u109 Z2323 109),Z7182,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3294,(R Z7758 u64 64),Z3294,Z3294⟩⟩,⟨⟨(R Z508 u106 106),(R (R Z5245 u15 15) u79 79),(R Z508 u106 106),(R Z508 u106 106)⟩,⟨(R u29 Z1477 29),(R Z6606 u104 104),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 Z2549 113),Z7318,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3540⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5480,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u100 Z1750 100),(R Z6819 u88 88),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2785,(R Z7510 u88 88),Z2785,Z2785⟩,Z3795⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),Z4824,(R (R Z167 u20 20) u36 36),(R (R Z167 u20 20) u36 36)⟩,⟨Z1155,(R Z6140 u104 104),Z1155,Z1155⟩,⟨Z2197,Z7037,Z2197,Z2197⟩,⟨(R Z3050 u124 124),(R (R Z7672 u64 64) u88 88),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨(R u16 Z358 16),(R (R Z5079 u20 20) u84 84),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1359,(R Z6472 u88 88),Z1359,Z1359⟩,⟨(R u109 Z2357 109),(R (R Z7229 u88 88) u99 99),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3326,(R Z7800 u104 104),Z3326,Z3326⟩⟩,⟨⟨Z548,(R (R Z5281 u15 15) u79 79),Z548,Z548⟩,⟨(R u93 Z1497 93),(R Z6649 u64 64),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2587 49),(R Z7345 u104 104),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3596⟩,⟨⟨(R u16 Z791 16),Z5859,(R u16 Z791 16),(R u16 Z791 16)⟩,⟨(R u100 (R Z1868 u99 99) 100),Z6845,(R u100 (R Z1868 u99 99) 100),(R u100 (R Z1868 u99 99) 100)⟩,⟨(R u103 Z2827 103),Z7529,(R u103 Z2827 103),(R u103 Z2827 103)⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4733,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z932 u81 81) u84 84),Z6010,(R (R Z932 u81 81) u84 84),(R (R Z932 u81 81) u84 84)⟩,⟨Z1960,(R Z6909 u104 104),Z1960,Z1960⟩,⟨Z2877,Z7550,Z2877,Z2877⟩⟩,⟨⟨Z269,(R (R Z4925 u15 15) u79 79),Z269,Z269⟩,⟨Z1210,Z6228,Z1210,Z1210⟩,⟨Z2249,(R (R Z7110 u88 88) u104 104),Z2249,Z2249⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7704 u64 64) u99 99),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R (R Z5202 u15 15) u20 20) u79 79) u84 84),(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨Z1408,(R Z6536 u99 99),Z1408,Z1408⟩,⟨(R Z2456 u64 64),(R (R Z7264 u64 64) u99 99),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3417,Z7833,Z3417,Z3417⟩⟩,⟨⟨(R u16 Z576 16),(R (R Z5348 u20 20) u84 84),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u93 Z1536 93),(R Z6736 u88 88),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2713 113),Z7378,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3679⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4770 u15 15) u79 79),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u93 Z1076 93),(R Z6054 u88 88),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R (R u103 (R Z2028 u99 99) 103) u104 104),(R Z6975 u88 88),(R (R u103 (R Z2028 u99 99) 103) u104 104),(R (R u103 (R Z2028 u99 99) 103) u104 104)⟩,⟨(R u60 (R u42 Z2958 42) 60),(R (R Z7611 u64 64) u104 104),(R u60 (R u42 Z2958 42) 60),(R u60 (R u42 Z2958 42) 60)⟩⟩,⟨⟨Z291,(R (R Z4950 u20 20) u84 84),Z291,Z291⟩,⟨(R u93 Z1299 93),(R Z6402 u88 88),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u45 Z2310 45),Z7156,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R Z3234 u64 64),(R Z7722 u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u42 Z478 42),(R (R Z5223 u15 15) u79 79),(R u42 Z478 42),(R u42 Z478 42)⟩,⟨Z1451,(R Z6580 u99 99),Z1451,Z1451⟩,⟨(R u113 Z2515 113),(R Z7286 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3495⟩,⟨⟨Z605,(R (R Z5408 u20 20) u84 84),Z605,Z605⟩,⟨(R Z1628 u64 64),(R Z6770 u99 99),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨Z2771,Z7495,Z2771,Z2771⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4795 u20 20) u84 84),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1131,Z6090,Z1131,Z1131⟩,⟨(R u109 Z2128 109),(R Z7013 u104 104),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u60 Z3007 60),(R (R Z7655 u88 88) u99 99),(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩,⟨⟨(R u103 Z330 103),(R (R Z5059 u15 15) u79 79),(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1345,Z6444,Z1345,Z1345⟩,⟨(R u109 Z2328 109),(R Z7187 u64 64),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3304,Z7764,Z3304,Z3304⟩⟩,⟨⟨Z512,(R (R Z5252 u15 15) u79 79),Z512,Z512⟩,⟨(R u93 Z1485 93),(R Z6616 u104 104),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2553 113),Z7330,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3550⟩,⟨⟨(R u16 Z683 16),Z5589,(R u16 Z683 16),(R u16 Z683 16)⟩,⟨(R (R (R Z1786 u33 33) u36 36) u39 39),(R Z6824 u88 88),(R (R (R Z1786 u33 33) u36 36) u39 39),(R (R (R Z1786 u33 33) u36 36) u39 39)⟩,⟨Z2809,(R Z7514 u104 104),Z2809,Z2809⟩,Z3818⟩⟩,⟨⟨⟨Z178,Z4837,Z178,Z178⟩,⟨Z1169,(R Z6186 u88 88),Z1169,Z1169⟩,⟨Z2210,(R Z7060 u104 104),Z2210,Z2210⟩,⟨(R u60 Z3056 60),(R (R Z7677 u64 64) u88 88),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R u16 Z362 16),Z5101,(R u16 Z362 16),(R u16 Z362 16)⟩,⟨Z1369,(R Z6482 u88 88),Z1369,Z1369⟩,⟨(R u109 Z2364 109),(R Z7234 u88 88),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3335,(R Z7804 u104 104),Z3335,Z3335⟩⟩,⟨⟨(R Z560 u79 79),(R (R Z5301 u15 15) u79 79),(R Z560 u79 79),(R Z560 u79 79)⟩,⟨(R u29 Z1504 29),Z6660,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2591 49),Z7349,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3619⟩,⟨⟨(R u16 Z795 16),Z5964,(R u16 Z795 16),(R u16 Z795 16)⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z6859 u104 104),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2835,(R Z7533 u99 99),Z2835,Z2835⟩,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3876,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u16 Z803 16),(R Z5982 u88 88),(R u16 Z803 16),(R u16 Z803 16)⟩,⟨Z1924,(R Z6868 u64 64),Z1924,Z1924⟩,⟨Z2846,(R Z7539 u104 104),Z2846,Z2846⟩⟩,⟨⟨(R u1 Z195 1),Z4858,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1190,(R Z6200 u99 99),Z1190,Z1190⟩,⟨Z2231,Z7085,Z2231,Z2231⟩,⟨(R u60 Z3067 60),(R Z7682 u88 88),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R u16 Z367 16),Z5147,(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1389,Z6496,Z1389,Z1389⟩,⟨(R u45 Z2385 45),(R Z7240 u104 104),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3353,(R Z7810 u104 104),Z3353,Z3353⟩⟩,⟨⟨Z565,(R (R Z5312 u15 15) u79 79),Z565,Z565⟩,⟨(R u29 Z1509 29),Z6678,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2614 113),Z7355,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4738,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z960 u17 17) u20 20),Z6020,(R (R Z960 u17 17) u20 20),(R (R Z960 u17 17) u20 20)⟩,⟨(R Z1972 u104 104),(R Z6924 u104 104),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R (R Z2892 u88 88) u104 104),Z7555,(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨Z277,(R (R Z4933 u15 15) u79 79),Z277,Z277⟩,⟨Z1221,Z6274,Z1221,Z1221⟩,⟨(R u60 Z2261 60),Z7121,(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨(R Z3181 u64 64),(R Z7709 u104 104),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z5208 u15 15) u79 79),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1413,Z6550,Z1413,Z1413⟩,⟨(R (R Z2485 u80 80) u104 104),(R Z7269 u104 104),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3437,Z7844,Z3437,Z3437⟩⟩,⟨⟨Z581,(R (R Z5359 u20 20) u84 84),Z581,Z581⟩,⟨(R u29 Z1566 29),Z6750,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2734,Z7386,Z2734,Z2734⟩,Z3707⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4779 u15 15) u79 79),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1091 u81 81),Z6064,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z2050,Z6985,Z2050,Z2050⟩,⟨Z2990,(R Z7637 u88 88),Z2990,Z2990⟩⟩,⟨⟨Z296,Z4980,Z296,Z296⟩,⟨Z1322,(R Z6414 u99 99),Z1322,Z1322⟩,⟨(R u109 Z2316 109),Z7165,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3258,(R (R Z7740 u64 64) u99 99),Z3258,Z3258⟩⟩,⟨⟨Z491,(R (R Z5234 u15 15) u79 79),Z491,Z491⟩,⟨(R (R Z1465 u84 84) u124 124),(R Z6592 u99 99),(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R u49 Z2525 49),Z7309,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3506⟩,⟨⟨(R Z613 u80 80),Z5427,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R Z1655 u80 80),Z6776,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2777,(R (R Z7503 u88 88) u99 99),Z2777,Z2777⟩,Z3761⟩⟩,⟨⟨⟨(R Z139 u99 99),Z4804,(R Z139 u99 99),(R Z139 u99 99)⟩,⟨(R Z1142 u88 88),(R Z6099 u64 64),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u42 Z2156 42),(R Z7021 u64 64),(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨Z3037,(R (R Z7662 u88 88) u104 104),Z3037,Z3037⟩⟩,⟨⟨(R u103 Z345 103),(R (R Z5067 u15 15) u79 79),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1350,(R (R Z6458 u88 88) u99 99),Z1350,Z1350⟩,⟨(R u45 Z2333 45),Z7208,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R Z3312 u124 124),(R (R Z7773 u99 99) u104 104),(R Z3312 u124 124),(R Z3312 u124 124)⟩⟩,⟨⟨Z536,(R (R Z5262 u15 15) u79 79),Z536,Z536⟩,⟨(R u93 Z1490 93),Z6630,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2558 113),(R Z7337 u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3570⟩,⟨⟨(R Z719 u80 80),Z5694,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u100 Z1858 100),(R Z6831 u104 104),(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨Z2817,Z7520,Z2817,Z2817⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3880,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z906 u17 17) u20 20),(R Z5994 u99 99),(R (R Z906 u17 17) u20 20),(R (R Z906 u17 17) u20 20)⟩,⟨Z1937,Z6876,Z1937,Z1937⟩,⟨Z2853,(R Z7543 u104 104),Z2853,Z2853⟩⟩,⟨⟨(R u65 Z232 65),Z4899,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1195 u88 88),Z6211,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R Z2240 u99 99),Z7089,(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨(R (R u60 Z3075 60) u64 64),Z7694,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R u16 Z371 16),Z5192,(R u16 Z371 16),(R u16 Z371 16)⟩,⟨Z1395,(R Z6504 u104 104),Z1395,Z1395⟩,⟨(R u109 Z2411 109),(R Z7247 u64 64),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3375,Z7820,Z3375,Z3375⟩⟩,⟨⟨Z569,(R (R Z5321 u20 20) u84 84),Z569,Z569⟩,⟨(R u93 Z1529 93),Z6696,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R (R Z2651 u20 20) u36 36),(R Z7368 u99 99),(R (R Z2651 u20 20) u36 36),(R (R Z2651 u20 20) u36 36)⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4752 u20 20) u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z984 u81 81) u84 84),Z6030,(R (R Z984 u81 81) u84 84),(R (R Z984 u81 81) u84 84)⟩,⟨(R Z1976 u104 104),(R Z6951 u104 104),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u113 Z2927 113),(R Z7566 u64 64),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z284,(R (R Z4939 u20 20) u84 84),Z284,Z284⟩,⟨Z1254,(R Z6368 u99 99),Z1254,Z1254⟩,⟨(R u100 Z2286 100),Z7126,(R u100 Z2286 100),(R u100 Z2286 100)⟩,⟨Z3199,Z7715,Z3199,Z3199⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z5213 u15 15) u79 79),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u60 Z1426 60),Z6562,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u49 Z2491 49),Z7275,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3458⟩,⟨⟨Z585,(R (R Z5371 u20 20) u84 84),Z585,Z585⟩,⟨(R u93 Z1583 93),Z6757,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2748,(R Z7391 u64 64),Z2748,Z2748⟩,Z3713⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4784 u20 20) u84 84),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1111,Z6074,Z1111,Z1111⟩,⟨(R Z2054 u39 39),(R Z6991 u64 64),(R Z2054 u39 39),(R Z2054 u39 39)⟩,⟨(R (R Z2996 u106 106) u124 124),(R (R Z7643 u88 88) u99 99),(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨Z300,Z5003,Z300,Z300⟩,⟨Z1333,Z6426,Z1333,Z1333⟩,⟨(R u109 Z2320 109),(R Z7179 u99 99),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3263,Z7749,Z3263,Z3263⟩⟩,⟨⟨Z502,(R (R Z5241 u15 15) u79 79),Z502,Z502⟩,⟨(R u29 Z1473 29),(R (R Z6600 u64 64) u99 99),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u49 Z2530 49),Z7314,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3531⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5475,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1712,(R Z6809 u99 99),Z1712,Z1712⟩,⟨Z2782,(R Z7507 u88 88),Z2782,Z2782⟩,Z3767⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4814,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R Z1147 u88 88),Z6130,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u42 Z2160 42),Z7029,(R u42 Z2160 42),(R u42 Z2160 42)⟩,⟨(R Z3047 u124 124),(R (R (R Z7666 u64 64) u88 88) u104 104),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u16 Z355 16),(R (R Z5072 u15 15) u79 79),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1356,(R Z6466 u88 88),Z1356,Z1356⟩,⟨(R u45 Z2337 45),Z7224,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3318,(R Z7788 u99 99),Z3318,Z3318⟩⟩,⟨⟨Z542,(R (R Z5267 u15 15) u79 79),Z542,Z542⟩,⟨(R u93 Z1494 93),Z6634,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2577 49),(R (R Z7342 u64 64) u88 88),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3589⟩,⟨⟨(R u16 Z788 16),Z5723,(R u16 Z788 16),(R u16 Z788 16)⟩,⟨(R (R u100 (R Z1865 u99 99) 100) u104 104),Z6836,(R (R u100 (R Z1865 u99 99) 100) u104 104),(R (R u100 (R Z1865 u99 99) 100) u104 104)⟩,⟨(R u103 Z2821 103),Z7525,(R u103 Z2821 103),(R u103 Z2821 103)⟩,Z3831⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3884,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z927,Z6002,Z927,Z927⟩,⟨Z1949,Z6901,Z1949,Z1949⟩,⟨Z2867,Z7547,Z2867,Z2867⟩⟩,⟨⟨Z262,(R (R Z4922 u15 15) u79 79),Z262,Z262⟩,⟨Z1204,Z6220,Z1204,Z1204⟩,⟨(R u60 (R u42 Z2245 42) 60),Z7093,(R u60 (R u42 Z2245 42) 60),(R u60 (R u42 Z2245 42) 60)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7700 u99 99),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R (R (R (R Z5196 u15 15) u20 20) u79 79) u84 84),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1404,Z6516,Z1404,Z1404⟩,⟨Z2435,(R Z7256 u64 64),Z2435,Z2435⟩,⟨Z3386,Z7830,Z3386,Z3386⟩⟩,⟨⟨Z573,(R (R Z5329 u20 20) u84 84),Z573,Z573⟩,⟨(R u93 Z1533 93),(R Z6719 u88 88),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨Z2681,(R Z7373 u104 104),Z2681,Z2681⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4767,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1042,Z6046,Z1042,Z1042⟩,⟨(R (R u103 (R Z2025 u99 99) 103) u104 104),(R Z6971 u88 88),(R (R u103 (R Z2025 u99 99) 103) u104 104),(R (R u103 (R Z2025 u99 99) 103) u104 104)⟩,⟨(R u113 Z2939 113),(R (R Z7604 u64 64) u99 99),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z288,(R (R Z4946 u20 20) u84 84),Z288,Z288⟩,⟨(R u93 Z1287 93),Z6380,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u45 Z2303 45),(R (R Z7151 u64 64) u104 104),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3209,Z7719,Z3209,Z3209⟩⟩,⟨⟨Z471,(R (R Z5220 u15 15) u79 79),Z471,Z471⟩,⟨Z1440,(R (R Z6570 u99 99) u104 104),Z1440,Z1440⟩,⟨(R u113 Z2508 113),(R Z7282 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3488⟩,⟨⟨Z599,(R (R Z5388 u20 20) u84 84),Z599,Z599⟩,⟨(R Z1604 u79 79),Z6766,(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨Z2757,(R Z7492 u99 99),Z2757,Z2757⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4790 u20 20) u84 84),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1120,Z6084,Z1120,Z1120⟩,⟨(R u45 (R u42 Z2084 42) 45),(R Z7000 u64 64),(R u45 (R u42 Z2084 42) 45),(R u45 (R u42 Z2084 42) 45)⟩,⟨(R u60 Z3000 60),(R (R Z7651 u64 64) u88 88),(R u60 Z3000 60),(R u60 Z3000 60)⟩⟩,⟨⟨(R (R Z324 u15 15) u39 39),Z5056,(R (R Z324 u15 15) u39 39),(R (R Z324 u15 15) u39 39)⟩,⟨Z1342,Z6434,Z1342,Z1342⟩,⟨(R u109 Z2324 109),Z7183,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3298,Z7760,Z3298,Z3298⟩⟩,⟨⟨(R Z509 u106 106),(R (R Z5246 u15 15) u79 79),(R Z509 u106 106),(R Z509 u106 106)⟩,⟨(R u29 Z1480 29),(R Z6608 u104 104),(R u29 Z1480 29),(R u29 Z1480 29)⟩,⟨(R u113 Z2550 113),(R Z7319 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3545⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5498,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u100 Z1751 100),(R (R Z6821 u88 88) u104 104),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2786,(R (R Z7511 u64 64) u88 88),Z2786,Z2786⟩,Z3799⟩⟩,⟨⟨⟨Z172,Z4825,Z172,Z172⟩,⟨Z1158,Z6150,Z1158,Z1158⟩,⟨Z2198,Z7039,Z2198,Z2198⟩,⟨Z3051,(R Z7673 u88 88),Z3051,Z3051⟩⟩,⟨⟨Z359,(R (R Z5082 u20 20) u84 84),Z359,Z359⟩,⟨Z1360,(R Z6474 u88 88),Z1360,Z1360⟩,⟨(R u109 Z2358 109),(R (R Z7230 u88 88) u104 104),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3328,(R Z7801 u104 104),Z3328,Z3328⟩⟩,⟨⟨Z554,(R (R Z5283 u15 15) u79 79),Z554,Z554⟩,⟨(R u93 Z1499 93),Z6654,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2588 49),Z7346,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3613⟩,⟨⟨(R u16 Z792 16),Z5954,(R u16 Z792 16),(R u16 Z792 16)⟩,⟨(R (R u100 (R Z1869 u99 99) 100) u104 104),(R (R Z6848 u99 99) u104 104),(R (R u100 (R Z1869 u99 99) 100) u104 104),(R (R u100 (R Z1869 u99 99) 100) u104 104)⟩,⟨(R u103 Z2830 103),(R Z7530 u64 64),(R u103 Z2830 103),(R u103 Z2830 103)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z4734 u15 15) u79 79),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z933 u81 81) u84 84),Z6014,(R (R Z933 u81 81) u84 84),(R (R Z933 u81 81) u84 84)⟩,⟨Z1967,Z6910,Z1967,Z1967⟩,⟨(R Z2887 u104 104),(R Z7551 u64 64),(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨Z270,(R (R Z4926 u15 15) u79 79),Z270,Z270⟩,⟨Z1211,Z6244,Z1211,Z1211⟩,⟨(R u60 Z2252 60),(R Z7111 u88 88),(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7705 u104 104),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R (R Z5203 u15 15) u20 20) u79 79) u84 84),(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨Z1409,(R Z6538 u104 104),Z1409,Z1409⟩,⟨Z2467,(R Z7265 u104 104),Z2467,Z2467⟩,⟨Z3422,Z7834,Z3422,Z3422⟩⟩,⟨⟨(R u16 Z577 16),(R (R Z5350 u20 20) u84 84),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1553,(R Z6740 u104 104),Z1553,Z1553⟩,⟨(R u113 Z2714 113),Z7381,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4771 u15 15) u79 79),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u93 Z1077 93),(R Z6056 u88 88),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u103 (R Z2029 u99 99) 103),(R Z6980 u88 88),(R u103 (R Z2029 u99 99) 103),(R u103 (R Z2029 u99 99) 103)⟩,⟨(R u60 Z2959 60),Z7615,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z292,(R (R Z4951 u20 20) u84 84),Z292,Z292⟩,⟨(R Z1304 u81 81),(R Z6404 u88 88),(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨(R u45 Z2312 45),(R Z7157 u64 64),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z3235 u64 64),Z7725,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u42 Z479 42),(R (R Z5224 u15 15) u79 79),(R u42 Z479 42),(R u42 Z479 42)⟩,⟨(R (R Z1461 u84 84) u124 124),(R Z6582 u99 99),(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),Z7290,(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,Z3496⟩,⟨⟨Z606,(R (R Z5410 u20 20) u84 84),Z606,Z606⟩,⟨Z1639,(R Z6771 u104 104),Z1639,Z1639⟩,⟨Z2773,Z7496,Z2773,Z2773⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4797 u20 20) u84 84),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1138,Z6092,Z1138,Z1138⟩,⟨(R (R Z2133 u97 97) u106 106),(R Z7014 u104 104),(R (R Z2133 u97 97) u106 106),(R (R Z2133 u97 97) u106 106)⟩,⟨(R u60 Z3009 60),(R (R Z7658 u88 88) u99 99),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z332,(R (R Z5060 u15 15) u79 79),Z332,Z332⟩,⟨Z1346,(R Z6450 u88 88),Z1346,Z1346⟩,⟨Z2329,Z7202,Z2329,Z2329⟩,⟨Z3305,(R (R Z7769 u99 99) u104 104),Z3305,Z3305⟩⟩,⟨⟨Z522,(R (R Z5254 u15 15) u79 79),Z522,Z522⟩,⟨(R u93 Z1486 93),(R Z6620 u104 104),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2554 113),(R Z7332 u88 88),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3551⟩,⟨⟨(R u16 Z685 16),Z5606,(R u16 Z685 16),(R u16 Z685 16)⟩,⟨(R (R (R Z1787 u33 33) u36 36) u39 39),(R Z6825 u88 88),(R (R (R Z1787 u33 33) u36 36) u39 39),(R (R (R Z1787 u33 33) u36 36) u39 39)⟩,⟨(R Z2810 u39 39),Z7515,(R Z2810 u39 39),(R Z2810 u39 39)⟩,Z3821⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4848,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨Z1172,(R Z6188 u88 88),Z1172,Z1172⟩,⟨Z2212,(R Z7067 u64 64),Z2212,Z2212⟩,⟨(R u60 Z3060 60),(R Z7678 u88 88),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z363,Z5116,Z363,Z363⟩,⟨Z1370,(R Z6484 u88 88),Z1370,Z1370⟩,⟨(R u109 Z2365 109),(R Z7235 u88 88),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3337,(R Z7805 u104 104),Z3337,Z3337⟩⟩,⟨⟨(R Z561 u79 79),(R (R Z5302 u15 15) u79 79),(R Z561 u79 79),(R Z561 u79 79)⟩,⟨(R u29 Z1505 29),Z6664,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2602 113),Z7350,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3620⟩,⟨⟨(R u16 Z796 16),Z5966,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u109 Z1906 109),(R Z6860 u104 104),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2840,(R Z7535 u99 99),Z2840,Z2840⟩,Z3868⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27471 ok27471)
