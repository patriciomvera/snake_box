import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s21573 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 810742501865848876) (lf 57349) (lf 57349)) (node (lf 15369281669) (lf 7822230229749414133804) (lf 15369281669) (lf 15369281669)) (node (lf 44535120453641) (lf 130855843250256) (lf 44535120453641) (lf 44535120453641)) (lf 16443662517)) (node (node (lf 40133852274697) (lf 711652306021711888) (lf 40133852274697) (lf 40133852274697)) (node (lf 130304812884133) (lf 116561655005256) (lf 130304812884133) (lf 130304812884133)) (lf 8929188018558074372242) (lf 3178761)) (node (node (lf 29139004465171) (lf 6715326495137909162008) (lf 29139004465171) (lf 29139004465171)) (node (lf 1098977826827436180) (lf 1153003977374351372) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 761885) (lf 3440961)) (node (node (lf 31337759301653) (lf 6715425576528734748700) (lf 31337759301653) (lf 31337759301653)) (node (lf 4362592303) (lf 1153035863883120662) (lf 4362592303) (lf 4362592303)) (lf 9003074085041038983332) (lf 94562496643088))) (node (node (node (lf 1204363) (lf 1008913530592428078) (lf 1204363) (lf 1204363)) (node (lf 15503646887) (lf 117659287601196) (lf 15503646887) (lf 15503646887)) (node (lf 128107132035271) (lf 140749300858916) (lf 128107132035271) (lf 128107132035271)) (lf 2023639)) (node (node (lf 13624254603) (lf 10469212176) (lf 13624254603) (lf 13624254603)) (node (lf 97318524477583) (lf 13153894427) (lf 97318524477583) (lf 97318524477583)) (lf 990909030104334484) (lf 3408153)) (node (node (lf 99516339658901) (lf 95667712540696) (lf 99516339658901) (lf 99516339658901)) (node (lf 855784546461073558) (lf 1153055654421626892) (lf 855784546461073558) (lf 855784546461073558)) (lf 12986944728738600517712) (lf 3359067)) (node (node (lf 84122707067016) (lf 7822320292945868685340) (lf 84122707067016) (lf 84122707067016)) (node (lf 1441187619047702584) (lf 107763280150566) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 16577781959) (lf 810731500307120152))) (node (node (node (lf 9463472261) (lf 13087719478) (lf 9463472261) (lf 9463472261)) (node (lf 1044931881714614408) (lf 116559910174766) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 15906513099) (lf 936857585956028486) (lf 15906513099) (lf 15906513099)) (lf 17181884648)) (node (node (lf 10537246853) (lf 1008900880973791248) (lf 10537246853) (lf 10537246853)) (node (lf 1466419) (lf 129754184122395) (lf 1466419) (lf 1466419)) (lf 999917328870719638) (lf 3309861)) (node (node (lf 30238650343447) (lf 8265006119719660945432) (lf 30238650343447) (lf 30238650343447)) (node (lf 516123) (lf 90169885884436) (lf 516123) (lf 516123)) (lf 106994141370981130044981282) (lf 3178857)) (node (node (lf 8117414155484147122316) (lf 7822203200455068467230) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 680003) (lf 15973351534) (lf 680003) (lf 680003)) (lf 893029) (lf 810737553593761820))) (node (node (node (lf 2617434119) (lf 13423370312) (lf 2617434119) (lf 2617434119)) (node (lf 1417261) (lf 8265006136212335362102) (lf 1417261) (lf 1417261)) (node (lf 1062970471896088716) (lf 1153055658313941062) (lf 1062970471896088716) (lf 1062970471896088716)) (lf 2105569)) (node (node (lf 783713206178758790) (lf 13422362640) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 64324987412517) (lf 114358336749576) (lf 64324987412517) (lf 64324987412517)) (lf 1827037) (lf 3391797)) (node (node (lf 118209782161559) (lf 8264852999531353325596) (lf 118209782161559) (lf 118209782161559)) (node (lf 532541) (lf 108861718052886) (lf 532541) (lf 532541)) (lf 7047258181) (lf 3342711)) (node (node (lf 352291) (lf 116558836432926) (lf 352291) (lf 352291)) (node (lf 12027736542807803314182) (lf 127556503011396) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 202317522337872) (lf 878296495940796446)))) (node (node (node (node (lf 548871) (lf 878307491996762156) (lf 548871) (lf 548871)) (node (lf 8412526040113556504708) (lf 100067101294636) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 48933703852101) (lf 15838576728) (lf 48933703852101) (lf 48933703852101)) (lf 1103514964915290292)) (node (node (lf 9740205143286557491204) (lf 819738698689216528) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 8707709976289488486540) (lf 123159530176596) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 64327403610133) (lf 3326217)) (node (node (lf 46732801155093) (lf 7822131139562495524888) (lf 46732801155093) (lf 46732801155093)) (node (lf 31339772698647) (lf 9395699724) (lf 31339772698647) (lf 31339772698647)) (lf 14832803997) (lf 3547567)) (node (node (lf 48932092846103) (lf 7896017197248293535772) (lf 48932092846103) (lf 48932092846103)) (node (lf 4228243487) (lf 11006312484) (lf 4228243487) (lf 4228243487)) (lf 7047274567) (lf 109955995164688))) (node (node (node (lf 1597587) (lf 900818892459933748) (lf 1597587) (lf 1597587)) (node (lf 11879637157) (lf 8265105209906579554348) (lf 11879637157) (lf 11879637157)) (node (lf 114912455598217) (lf 96768163774502) (lf 114912455598217) (lf 114912455598217)) (lf 16577650871)) (node (node (lf 1155085) (lf 810734797835190288) (lf 1155085) (lf 1155085)) (node (lf 131403384938639) (lf 13959913552) (lf 131403384938639) (lf 131403384938639)) (lf 1098999269653250196) (lf 3440925)) (node (node (lf 117110136316053) (lf 7379508360984463310872) (lf 117110136316053) (lf 117110136316053)) (node (lf 1107989974220062870) (lf 91268994875406) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 1585320401457315920) (lf 3318163)) (node (node (lf 253979) (lf 123155772080156) (lf 253979) (lf 253979)) (node (lf 175926223028280) (lf 127554489745446) (lf 175926223028280) (lf 175926223028280)) (lf 1621353597059760200) (lf 10201096216))) (node (node (node (lf 10000375941) (lf 1008906383028650038) (lf 10000375941) (lf 10000375941)) (node (lf 1400875) (lf 8265096203806836424750) (lf 1400875) (lf 1400875)) (node (lf 15906513093) (lf 140753998577782) (lf 15906513093) (lf 15906513093)) (lf 208914994659388)) (node (node (lf 1171471) (lf 954858784151683088) (lf 1171471) (lf 1171471)) (node (lf 92487031301390908245950482) (lf 17181139032) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (lf 53332287348821) (lf 3260711)) (node (node (lf 47830836371463) (lf 123155503644696) (lf 47830836371463) (lf 47830836371463)) (node (lf 1548467) (lf 114359142055956) (lf 1548467) (lf 1548467)) (lf 1876131) (lf 3285391)) (node (node (lf 10551960982613777399830) (lf 7896017198347805163550) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1728707) (lf 13153894456) (lf 1728707) (lf 1728707)) (lf 15906676909) (lf 900827138327379996))) (node (node (node (lf 10134560903) (lf 14227767363) (lf 10134560903) (lf 10134560903)) (node (lf 11068316684945203691532) (lf 7896161326730020814902) (lf 11068316684945203691532) (lf 11068316684945203691532)) (lf 53331750363153) (lf 3195139)) (node (node (lf 44531361882121) (lf 15033171984) (lf 44531361882121) (lf 44531361882121)) (node (lf 64325255864341) (lf 135249057988616) (lf 64325255864341) (lf 64325255864341)) (lf 1827027) (lf 3424567)) (node (node (lf 100615985488007) (lf 7084324429206577840156) (lf 100615985488007) (lf 100615985488007)) (node (lf 4094009373) (lf 17181098006) (lf 4094009373) (lf 4094009373)) (lf 7852564549) (lf 3375485)) (node (node (lf 1400995) (lf 8265096195010743402526) (lf 1400995) (lf 1400995)) (node (lf 1035945575462789314) (lf 17181474884) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 16443662547) (lf 864780749256523806)))) (node (node (node (node (lf 1138821) (lf 963864884029186092) (lf 1138821) (lf 1138821)) (node (lf 10846928735012479320070) (lf 7379562415175108132908) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 57729259970569) (lf 129757942218856) (lf 57729259970569) (lf 57729259970569)) (lf 1684411689229664310)) (node (node (lf 13490004103) (lf 954846689523597328) (lf 13490004103) (lf 13490004103)) (node (lf 61026049810471) (lf 10403037198) (lf 61026049810471) (lf 61026049810471)) (lf 102762974726246480931749908) (lf 3408145)) (node (node (lf 83418980840614172431630340) (lf 6715389545532692463640) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 65424633159703) (lf 9395961868) (lf 65424633159703) (lf 65424633159703)) (lf 6510338079) (lf 3342661)) (node (node (lf 48932092846089) (lf 7822239228152575868956) (lf 48932092846089) (lf 48932092846089)) (node (lf 1581247) (lf 11006574628) (lf 1581247) (lf 1581247)) (lf 6912794663) (lf 117653516083216))) (node (node (node (lf 1409359877) (lf 963869282075697204) (lf 1409359877) (lf 1409359877)) (node (lf 15637815463) (lf 8264952088618760306734) (lf 15637815463) (lf 15637815463)) (node (lf 1044945627757707400) (lf 1153030367398641702) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 16577650871)) (node (node (lf 24740152582149) (lf 10603446288) (lf 24740152582149) (lf 24740152582149)) (node (lf 8781505959783715651726) (lf 15838961772) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 65426915254295) (lf 3359007)) (node (node (lf 117110136283269) (lf 7084369463003828371480) (lf 117110136283269) (lf 117110136283269)) (node (lf 35737953558553) (lf 108861181181966) (lf 35737953558553) (lf 35737953558553)) (lf 123709958095056) (lf 3490145)) (node (node (lf 1269899) (lf 7084324430306089467934) (lf 1269899) (lf 1269899)) (node (lf 1153027620231151792) (lf 17181229094) (lf 1153027620231151792) (lf 1153027620231151792)) (lf 1908937) (lf 963853888912908312))) (node (node (node (lf 1105927) (lf 13087801408) (lf 1105927) (lf 1105927)) (node (lf 7181033515) (lf 8265006135112823734324) (lf 7181033515) (lf 7181033515)) (node (lf 15906513037) (lf 135247849783352) (lf 15906513037) (lf 15906513037)) (lf 17249001663)) (node (node (lf 9961448974183116652550) (lf 12080021520) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 12282388627) (lf 81372987424776) (lf 12282388627) (lf 12282388627)) (lf 48934106505241) (lf 3309867)) (node (node (lf 87421443301523) (lf 6420178592157042720796) (lf 87421443301523) (lf 87421443301523)) (node (lf 1466539) (lf 134150351650836) (lf 1466539) (lf 1466539)) (lf 1892515) (lf 3178869)) (node (node (lf 855771350710796430) (lf 8264961087021922041886) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 14295834821) (lf 15570108472) (lf 14295834821) (lf 14295834821)) (lf 7449927727) (lf 954852741669879836))) (node (node (node (lf 11208351879) (lf 15033720928) (lf 11208351879) (lf 11208351879)) (node (lf 97318390292621) (lf 7896107289032050409536) (lf 97318390292621) (lf 97318390292621)) (lf 15034097864) (lf 3285391)) (node (node (lf 10134659219) (lf 7084252369413516525592) (lf 10134659219) (lf 10134659219)) (node (lf 93091568025198314593337364) (lf 1153029265873731592) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 1728667) (lf 3359035)) (node (node (lf 6715326495144419672198) (lf 6641611578635998052380) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12953559213) (lf 1107982275423682582) (lf 12953559213) (lf 12953559213)) (lf 16443580645) (lf 3473789)) (node (node (lf 10773348927599370608674) (lf 7379481350381815316524) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 1035945575395639430) (lf 129755660517446) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 1108019665060905138) (lf 10603749406)))) (node (node (node (node (lf 1138823) (lf 864786796906020910) (lf 1138823) (lf 1138823)) (node (lf 12282355879) (lf 8265006130714777223212) (lf 12282355879) (lf 12282355879)) (node (lf 57730333745161) (lf 17181802604) (lf 57730333745161) (lf 57730333745161)) (lf 2023667)) (node (node (lf 900803497552822404) (lf 810733698323546128) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 11142328850567594852366) (lf 11141341222) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 121510330671253) (lf 3293461)) (node (node (lf 99516339626131) (lf 8264916047727113371672) (lf 99516339626131) (lf 99516339626131)) (node (lf 100617327796375) (lf 135249326424076) (lf 100617327796375) (lf 100617327796375)) (lf 1827031) (lf 3244363)) (node (node (lf 84122774184073) (lf 105563585773596) (lf 84122774184073) (lf 84122774184073)) (node (lf 12819226783) (lf 135250937036836) (lf 12819226783) (lf 12819226783)) (lf 15638257831) (lf 734173610880778264))) (node (node (node (lf 2483134469) (lf 1008913530995081268) (lf 2483134469) (lf 2483134469)) (node (lf 15637717129) (lf 7379562416274619760686) (lf 15637717129) (lf 15637717129)) (node (lf 1925323) (lf 140748629147686) (lf 1925323) (lf 1925323)) (lf 17248985321)) (node (node (lf 95118293049483) (lf 810742494416699408) (lf 95118293049483) (lf 95118293049483)) (node (lf 106114751783085) (lf 2097179) (lf 106114751783085) (lf 106114751783085)) (lf 135804653068487) (lf 3522847)) (node (node (lf 7822230218758660702340) (lf 7379562404179991855128) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1405158271937314840) (lf 129751902421006) (lf 1405158271937314840) (lf 1405158271937314840)) (lf 827427) (lf 3228003)) (node (node (lf 846763051944411276) (lf 8264916051025648255006) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 140750441906352) (lf 13960085584) (lf 140750441906352) (lf 140750441906352)) (lf 16040943787) (lf 734173611149213724))) (node (node (node (lf 4764803079) (lf 1008911876090232867) (lf 4764803079) (lf 4764803079)) (node (lf 15772000427) (lf 116560312827956) (lf 15772000427) (lf 15772000427)) (node (lf 1062970472298791108) (lf 140750642413636) (lf 1062970472298791108) (lf 1062970472298791108)) (lf 140753999085758)) (node (node (lf 86871016292486) (lf 1008906378532012048) (lf 86871016292486) (lf 86871016292486)) (node (lf 1482805) (lf 11812274184) (lf 1482805) (lf 1482805)) (lf 778333) (lf 3359023)) (node (node (lf 100615985504407) (lf 7379409283991684235292) (lf 100615985504407) (lf 100615985504407)) (node (lf 1548349) (lf 1153055654958497812) (lf 1548349) (lf 1548349)) (lf 1990819) (lf 3162487)) (node (node (lf 8191210140077751713934) (lf 8265006123018195828766) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 15369674949) (lf 2097208) (lf 15369674949) (lf 15369674949)) (lf 7449976937) (lf 1008895937198424092))) (node (node (node (lf 13356032135) (lf 963886874261880899) (lf 13356032135) (lf 13356032135)) (node (lf 130304007577765) (lf 123158187999296) (lf 130304007577765) (lf 130304007577765)) (lf 14295916691) (lf 3350935)) (node (node (lf 14161207443) (lf 8264843990133075312664) (lf 14161207443) (lf 14161207443)) (node (lf 134702322458773) (lf 1153055654153191432) (lf 134702322458773) (lf 134702322458773)) (lf 794717) (lf 3522875)) (node (node (lf 7896026205551489900678) (lf 95667980976156) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12684992669) (lf 1062931982679736342) (lf 12684992669) (lf 12684992669)) (lf 15906676933) (lf 98966985793588)) (node (node (lf 11611185285) (lf 8264925065921484406828) (lf 11611185285) (lf 11611185285)) (node (lf 57729259987013) (lf 17181491270) (lf 57729259987013) (lf 57729259987013)) (lf 7852564533) (lf 963857187447791646))))) (node (node (node (node (node (lf 155653) (lf 819749701120606252) (lf 155653) (lf 155653)) (node (lf 99517413499013) (lf 7896017206044386557996) (lf 99517413499013) (lf 99517413499013)) (node (lf 57730333745223) (lf 135253889826896) (lf 57730333745223) (lf 57730333745223)) (lf 16443547861)) (node (node (lf 9739988966106397196292) (lf 774702701744422928) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 6936768500368374268044) (lf 123158724870216) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 1744981) (lf 3211529)) (node (node (lf 46731190509587) (lf 7084261376612771282968) (lf 46731190509587) (lf 46731190509587)) (node (lf 9002857884217955877012) (lf 90169349013516) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 1843421) (lf 3473729)) (node (node (lf 48929945346069) (lf 7084360458003596869660) (lf 48929945346069) (lf 48929945346069)) (node (lf 4362592287) (lf 140747555405846) (lf 4362592287) (lf 4362592287)) (lf 1892455) (lf 100066497314832))) (node (node (node (lf 1335435) (lf 819754099167117364) (lf 1335435) (lf 1335435)) (node (lf 100617059360903) (lf 123156845821996) (lf 100617059360903) (lf 100617059360903)) (node (lf 114912455614601) (lf 1153029267752779812) (lf 114912455614601) (lf 114912455614601)) (lf 2023607)) (node (node (lf 11476787339) (lf 954848888546885648) (lf 11476787339) (lf 11476787339)) (node (lf 131403519221927) (lf 13154607172) (lf 131403519221927) (lf 131403519221927)) (lf 1098999269653364884) (lf 3424537)) (node (node (lf 117108525703317) (lf 7822203197156533583896) (lf 117108525703317) (lf 117108525703317)) (node (lf 1107989974220161190) (lf 81373390077966) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 12986944728738600517712) (lf 3391835)) (node (node (lf 10268885128) (lf 8265042150715703230492) (lf 10268885128) (lf 10268885128)) (node (lf 1441187619047702584) (lf 108862791794726) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 16577781927) (lf 819738699561877528))) (node (node (node (lf 10000343173) (lf 954863187500105782) (lf 10000343173) (lf 10000343173)) (node (lf 127554490237064) (lf 117659421818926) (lf 127554490237064) (lf 127554490237064)) (node (lf 15906463941) (lf 1107999869354557520) (lf 15906463941) (lf 15906463941)) (lf 17181868264)) (node (node (lf 11610988677) (lf 810743593928343568) (lf 11610988677) (lf 11610988677)) (node (lf 3691421747) (lf 134152230699035) (lf 3691421747) (lf 3691421747)) (lf 1108007568553951382) (lf 3326245)) (node (node (lf 47830836387863) (lf 7822320290746845429784) (lf 47830836387863) (lf 47830836387863)) (node (lf 417835) (lf 91269397528596) (lf 417835) (lf 417835)) (lf 1892581) (lf 3211625)) (node (node (lf 1302559) (lf 7895990176750040891422) (lf 1302559) (lf 1302559)) (node (lf 1614019) (lf 16376004724) (lf 1614019) (lf 1614019)) (lf 892973) (lf 819744752848519196))) (node (node (node (lf 4764917767) (lf 954873083104755784) (lf 4764917767) (lf 4764917767)) (node (lf 24741897609229) (lf 8265042165009354391606) (lf 24741897609229) (lf 24741897609229)) (node (lf 1062970472298741900) (lf 140751447720016) (lf 1062970472298741900) (lf 1062970472298741900)) (lf 2105537)) (node (node (lf 9346855575561) (lf 954873077803057168) (lf 9346855575561) (lf 9346855575561)) (node (lf 64324987412501) (lf 9127526408) (lf 64324987412501) (lf 64324987412501)) (lf 1810643) (lf 3424565)) (node (node (lf 100615985488019) (lf 6420241642551826022428) (lf 100615985488019) (lf 100615985488019)) (node (lf 4094074925) (lf 114359276273686) (lf 4094074925) (lf 4094074925)) (lf 7047258149) (lf 3449251)) (node (node (lf 417827) (lf 117658348077086) (lf 417827) (lf 417827)) (node (lf 98531217821732469624815622) (lf 129755526299716) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 202317388120144) (lf 810737553727979550)))) (node (node (node (node (lf 548883) (lf 11544059948) (lf 548883) (lf 548883)) (node (lf 1368103) (lf 7822239236948668891180) (lf 1368103) (lf 1368103)) (node (lf 44535120437257) (lf 16375513176) (lf 44535120437257) (lf 44535120437257)) (lf 2023543)) (node (node (lf 9740205143287027277830) (lf 864774695634010128) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 8707709974640019669132) (lf 123159664394326) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 64327135043605) (lf 3178765)) (node (node (lf 29139004465157) (lf 8264852997332330070040) (lf 29139004465157) (lf 29139004465157)) (node (lf 65424767508519) (lf 107761535320076) (lf 65424767508519) (lf 65424767508519)) (lf 1810589) (lf 3178821)) (node (node (lf 31337759285257) (lf 8264952078723155656732) (lf 31337759285257) (lf 31337759285257)) (node (lf 12953575607) (lf 107763145932836) (lf 12953575607) (lf 12953575607)) (lf 7047274535) (lf 1335312))) (node (node (node (lf 7158066364012550996100) (lf 12080930868) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11208532105) (lf 6715425586424339398702) (lf 11208532105) (lf 11208532105)) (node (lf 128106595131529) (lf 1107982276497424422) (lf 128106595131529) (lf 128106595131529)) (lf 16577880279)) (node (node (lf 15944059559947) (lf 819741997224149008) (lf 15944059559947) (lf 15944059559947)) (node (lf 7010555477762724118670) (lf 720923) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 1761367) (lf 3473693)) (node (node (lf 99516339626117) (lf 98966247473176) (lf 99516339626117) (lf 99516339626117)) (node (lf 9076653868811560468630) (lf 11812323342) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1585320401323098192) (lf 3375457)) (node (node (lf 1286299) (lf 8265096193911231774748) (lf 1286299) (lf 1286299)) (node (lf 175926223011896) (lf 129753513033766) (lf 175926223011896) (lf 175926223011896)) (lf 1908967) (lf 13087473688))) (node (node (node (lf 11074183301) (lf 1008913531129298998) (lf 11074183301) (lf 11074183301)) (node (lf 3154485291) (lf 100067638165556) (lf 3154485291) (lf 3154485291)) (node (lf 14027366541) (lf 140750642249784) (lf 14027366541) (lf 14027366541)) (lf 208914457788476)) (node (node (lf 25840603766799) (lf 819754091852234768) (lf 25840603766799) (lf 25840603766799)) (node (lf 12282405043) (lf 140753864188020) (lf 12282405043) (lf 12282405043)) (lf 48934106603545) (lf 3309863)) (node (node (lf 47832447049751) (lf 8265096191712208519192) (lf 47832447049751) (lf 47832447049751)) (node (lf 1548459) (lf 9932832788) (lf 1548459) (lf 1548459)) (lf 1925351) (lf 3408241)) (node (node (lf 10551960982613777399822) (lf 8264952079822667284510) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 11953940559313576148996) (lf 13288128568) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 130307833233580) (lf 10940022812))) (node (node (node (lf 11208302727) (lf 14228676692) (lf 11208302727) (lf 11208302727)) (node (lf 11068532865973856059428) (lf 8265096208204882935862) (lf 11068532865973856059428) (lf 11068532865973856059428)) (lf 5436416017) (lf 3219847)) (node (node (lf 1225023080250851340) (lf 1008922871206674448) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 64324987297813) (lf 17180983304) (lf 64324987297813) (lf 64324987297813)) (lf 1827019) (lf 3178809)) (node (node (lf 118208171532423) (lf 94568469331996) (lf 118208171532423) (lf 118208171532423)) (node (lf 499757) (lf 792724803948953622) (lf 499757) (lf 499757)) (lf 7852564517) (lf 3391869)) (node (node (lf 1466531) (lf 6641611587432091074604) (lf 1466531) (lf 1466531)) (node (lf 963880284776317062) (lf 114362497499206) (lf 963880284776317062) (lf 963880284776317062)) (lf 16443662515) (lf 864777994370547742)))) (node (node (node (node (lf 1204357) (lf 1008900885470511148) (lf 1204357) (lf 1204357)) (node (lf 10847144912193109418018) (lf 105564659515436) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 57730333810761) (lf 135255500439656) (lf 57730333810761) (lf 57730333810761)) (lf 1684411689229533238)) (node (node (lf 10268778629) (lf 711654505045000208) (lf 10268778629) (lf 10268778629)) (node (lf 11142112669538808283150) (lf 96766955577364) (lf 11142112669538808283150) (lf 11142112669538808283150)) (lf 134704470319301) (lf 3457297)) (node (node (lf 86321931657363) (lf 7084324427007554584600) (lf 86321931657363) (lf 86321931657363)) (node (lf 93694038668630720082395158) (lf 127552744914956) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 6376054815) (lf 3162439)) (node (node (lf 10330428896601853558792) (lf 7896026204447548293148) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 12819292335) (lf 127554355527716) (lf 12819292335) (lf 12819292335)) (lf 16040927463) (lf 123156241842192))) (node (node (node (lf 2483101701) (lf 1008905279020367907) (lf 2483101701) (lf 2483101701)) (node (lf 15637733513) (lf 7084369475098456277038) (lf 15637733513) (lf 15637733513)) (node (lf 1044949476249747592) (lf 1153035864956862502) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 17249001717)) (node (node (lf 24740957921293) (lf 954849988058529808) (lf 24740957921293) (lf 24740957921293)) (node (lf 8781505959783715618958) (lf 16375832692) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 65426780905495) (lf 3408159)) (node (node (lf 6641530511650192507012) (lf 7379517368183718068248) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 35737953542169) (lf 114358739402766) (lf 35737953542169) (lf 35737953542169)) (lf 140752589668572) (lf 3514795)) (node (node (lf 10478164998020038606868) (lf 94568603549726) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 140750441922748) (lf 1441848) (lf 140750441922748) (lf 140750441922748)) (lf 16040960235) (lf 1008889885857439768))) (node (node (node (lf 1006706695) (lf 954868679756505152) (lf 1006706695) (lf 1006706695)) (node (lf 90068884478223274941366282) (lf 109963242962996) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 15906611397) (lf 140753326932024) (lf 15906611397) (lf 15906611397)) (lf 17248936127)) (node (node (lf 96217938911371) (lf 954862082686615568) (lf 96217938911371) (lf 96217938911371)) (node (lf 16308953267) (lf 1153002877594271752) (lf 16308953267) (lf 16308953267)) (lf 53332287332425) (lf 3375405)) (node (node (lf 100615582834835) (lf 6641539521041959993372) (lf 100615582834835) (lf 100615582834835)) (node (lf 1466523) (lf 135249863294996) (lf 1466523) (lf 1466523)) (lf 1990891) (lf 3195253)) (node (node (lf 999886538786652302) (lf 7379562407478526738462) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 15369576645) (lf 15838576696) (lf 15369576645) (lf 15369576645)) (lf 16040943791) (lf 963856087935901724))) (node (node (node (lf 13355835527) (lf 15033172035) (lf 13355835527) (lf 13355835527)) (node (lf 130304007577771) (lf 8265042170506912530496) (lf 130304007577771) (lf 130304007577771)) (lf 5839167571) (lf 3293443)) (node (node (lf 12013707411) (lf 7379400274593406222360) (lf 12013707411) (lf 12013707411)) (node (lf 99517816152213) (lf 1153030365385375752) (lf 99517816152213) (lf 99517816152213)) (lf 999920077649821850) (lf 3391803)) (node (node (lf 7895918115861830975622) (lf 6715398554930970476572) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12953559197) (lf 140749300744214) (lf 12953559197) (lf 12953559197)) (lf 15638241477) (lf 3506557)) (node (node (lf 10773348923200854310916) (lf 95669054717996) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1646665) (lf 130855172161606) (lf 1646665) (lf 1646665)) (lf 2007157) (lf 13087522846)))) (node (node (node (node (lf 1204359) (lf 11678277678) (lf 1204359) (lf 1204359)) (node (lf 11745419399) (lf 109962706092076) (lf 11745419399) (lf 11745419399)) (node (lf 114912455614661) (lf 135255903092846) (lf 114912455614661) (lf 114912455614661)) (lf 16577880279)) (node (node (lf 1006739467) (lf 819740897712504848) (lf 1006739467) (lf 1006739467)) (node (lf 11142328850567594819598) (lf 1441947) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 134705007206549) (lf 3162391)) (node (node (lf 117108525670547) (lf 6641611576436974796824) (lf 117108525670547) (lf 117108525670547)) (node (lf 135801968418967) (lf 1153011673955860492) (lf 135801968418967) (lf 135801968418967)) (lf 14967038111) (lf 3391829)) (node (node (lf 84122707067016) (lf 7822284264148849655836) (lf 84122707067016) (lf 84122707067016)) (node (lf 1564847) (lf 17181212708) (lf 1564847) (lf 1564847)) (lf 16577847527) (lf 711652308504789016))) (node (node (node (lf 4630618117) (lf 864791194952532022) (lf 4630618117) (lf 4630618117)) (node (lf 15637815433) (lf 105564793733166) (lf 15637815433) (lf 15637815433)) (node (lf 1663115) (lf 135251742343224) (lf 1663115) (lf 1663115)) (lf 140753999134952)) (node (node (lf 10537246859) (lf 900814488306286608) (lf 10537246859) (lf 10537246859)) (node (lf 12953460911) (lf 2097307) (lf 12953460911) (lf 12953460911)) (lf 122609976533143) (lf 3178789)) (node (node (lf 7822230220957683957892) (lf 105563317338136) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 516157) (lf 130851414065166) (lf 516157) (lf 516157)) (lf 942183) (lf 3260771)) (node (node (lf 990878240020267148) (lf 6715398556030482104350) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 565315) (lf 1441880) (lf 565315) (lf 565315)) (lf 1071986469458493610) (lf 878288799225069596))) (node (node (node (lf 1543626759) (lf 1008911880586788928) (lf 1543626759) (lf 1543626759)) (node (lf 11745452171) (lf 117659824472116) (lf 11745452171) (lf 11745452171)) (node (lf 990906280788394124) (lf 1153055658179723332) (lf 990906280788394124) (lf 990906280788394124)) (lf 140753998954686)) (node (node (lf 95667109314694) (lf 900825483422728208) (lf 95667109314694) (lf 95667109314694)) (node (lf 31339638579237) (lf 9127264264) (lf 31339638579237) (lf 31339638579237)) (lf 761883) (lf 3408175)) (node (node (lf 118208171548823) (lf 86871887822876) (lf 118208171548823) (lf 118208171548823)) (node (lf 4362575925) (lf 91269531746326) (lf 4362575925) (lf 4362575925)) (lf 8929278100447367282850) (lf 3211639)) (node (node (lf 1335331) (lf 109961766567966) (lf 1335331) (lf 1335331)) (node (lf 14295801989) (lf 108864805060676) (lf 14295801989) (lf 14295801989)) (lf 7449944145) (lf 1008892084880957468))) (node (node (node (lf 1122313) (lf 1008922875703066708) (lf 1122313) (lf 1122313)) (node (lf 103915728511117) (lf 7896161332227578953792) (lf 103915728511117) (lf 103915728511117)) (lf 16309215443) (lf 3482023)) (node (node (lf 14161436819) (lf 6346391613663047041048) (lf 14161436819) (lf 14161436819)) (node (lf 846776247694688404) (lf 78074720927756) (lf 846776247694688404) (lf 846776247694688404)) (lf 6510321693) (lf 3350935)) (node (node (lf 7896026205551422750854) (lf 7822203199355556839452) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 864795044384964764) (lf 1107967979624529942) (lf 864795044384964764) (lf 864795044384964764)) (lf 16443547845) (lf 83567380201488)) (node (node (lf 15369347237) (lf 6715425585324827770924) (lf 15369347237) (lf 15369347237)) (node (lf 40136939708425) (lf 13959364688) (lf 40136939708425) (lf 40136939708425)) (lf 7852433461) (lf 1008893184392323102))))) (node (node (node (node (node (lf 548869) (lf 864785697394393132) (lf 548869) (lf 548869)) (node (lf 125906229502117) (lf 8264952087519248678956) (lf 125906229502117) (lf 125906229502117)) (node (lf 48933166964745) (lf 17181573200) (lf 48933166964745) (lf 48933166964745)) (lf 16443547829)) (node (node (lf 79791760533807327459983364) (lf 783709901133381648) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 8707709976289488486564) (lf 7896161336625625464904) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 64327403610181) (lf 3260681)) (node (node (lf 29139004497941) (lf 7379409281792660979736) (lf 29139004497941) (lf 29139004497941)) (node (lf 1098981675319459988) (lf 91268860657676) (lf 1098981675319459988) (lf 1098981675319459988)) (lf 15101304989) (lf 3506497)) (node (node (lf 31337759301641) (lf 7379508363183486566428) (lf 31337759301641) (lf 31337759301641)) (node (lf 4228309039) (lf 91270471270436) (lf 4228309039) (lf 4228309039)) (lf 7449944167) (lf 100060054863888))) (node (node (node (lf 1597579) (lf 864790095440904244) (lf 1597579) (lf 1597579)) (node (lf 127005875364007) (lf 7896161321232462676012) (lf 127005875364007) (lf 127005875364007)) (node (lf 128106595147913) (lf 1153030367264423972) (lf 128106595147913) (lf 128106595147913)) (lf 16577781975)) (node (node (lf 13624270987) (lf 774706000279355408) (lf 13624270987) (lf 13624270987)) (node (lf 131403519221903) (lf 13288128539) (lf 131403519221903) (lf 131403519221903)) (lf 1098995421161226388) (lf 3375389)) (node (node (lf 99516071190661) (lf 7895990173451506008088) (lf 99516071190661) (lf 99516071190661)) (node (lf 1107989974220161174) (lf 82472901722126) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 1585320401457348696) (lf 3490139)) (node (node (lf 10268868744) (lf 116558702215196) (lf 10268868744) (lf 10268868744)) (node (lf 1441187619047702584) (lf 114360350015526) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 15503777959) (lf 864774695634100248))) (node (node (node (lf 11074084997) (lf 954863182198366262) (lf 11074084997) (lf 11074084997)) (node (lf 127555161342088) (lf 123156980039726) (lf 127555161342088) (lf 127555161342088)) (node (lf 13624713357) (lf 17181311064) (lf 13624713357) (lf 13624713357)) (lf 208914994790492)) (node (node (lf 11611119757) (lf 819750793317302288) (lf 11611119757) (lf 11611119757)) (node (lf 3691405331) (lf 17181311131) (lf 3691405331) (lf 3691405331)) (lf 1108003719927611542) (lf 3162407)) (node (node (lf 47832447000599) (lf 116558433779736) (lf 47832447000599) (lf 47832447000599)) (node (lf 11584834534455200006170) (lf 11812372500) (lf 11584834534455200006170) (lf 11584834534455200006170)) (lf 1925349) (lf 3260777)) (node (node (lf 10551816850382935736334) (lf 8264925058224903012382) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1630403) (lf 16510222454) (lf 1630403) (lf 1630403)) (lf 7315693613) (lf 864780749122306076))) (node (node (node (lf 4765048839) (lf 963880277192015939) (lf 4765048839) (lf 4765048839)) (node (lf 59926403964965) (lf 117659958689846) (lf 59926403964965) (lf 59926403964965)) (node (lf 1712209) (lf 1153055658985029712) (lf 1712209) (lf 1712209)) (lf 17248821441)) (node (node (lf 44531361898509) (lf 14227767312) (lf 44531361898509) (lf 44531361898509)) (node (lf 31339638464533) (lf 129751499767816) (lf 31339638464533) (lf 31339638464533)) (lf 1810635) (lf 3359031)) (node (node (lf 118208171532435) (lf 6641602571436743295004) (lf 118208171532435) (lf 118208171532435)) (node (lf 4094074909) (lf 10067050518) (lf 4094074909) (lf 4094074909)) (lf 7852630117) (lf 3187075)) (node (node (lf 1351843) (lf 123155906297886) (lf 1351843) (lf 1351843)) (node (lf 127008023060679) (lf 134153572876356) (lf 127008023060679) (lf 127008023060679)) (lf 7986913395) (lf 810734798842003486)))) (node (node (node (node (lf 77978150488493595035746308) (lf 11543273516) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 30239724199943) (lf 7896026213243641315372) (lf 30239724199943) (lf 30239724199943)) (node (lf 57730333745221) (lf 16509747288) (lf 57730333745221) (lf 57730333745221)) (lf 65427854778423)) (node (node (lf 9740205143287027277828) (lf 900803493189845008) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 8707709976289488437388) (lf 140747891343368) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 102762089264516544363790356) (lf 3211535)) (node (node (lf 46731190509573) (lf 6420241640352802766872) (lf 46731190509573) (lf 46731190509573)) (node (lf 65424767508503) (lf 108861046964236) (lf 65424767508503) (lf 65424767508503)) (lf 1826911) (lf 3195205)) (node (node (lf 48929945329673) (lf 7084369465202851627036) (lf 48929945329673) (lf 48929945329673)) (node (lf 12953575599) (lf 108862657576996) (lf 12953575599) (lf 12953575599)) (lf 7986798663) (lf 1597456))) (node (node (node (lf 1089541) (lf 954862087988478004) (lf 1089541) (lf 1089541)) (node (lf 15637733541) (lf 98967723868206) (lf 15637733541) (lf 15637733541)) (node (lf 128107132035209) (lf 140749300875302) (lf 128107132035209) (lf 128107132035209)) (lf 16577880247)) (node (node (lf 24740957888523) (lf 864777994168942608) (lf 24740957888523) (lf 24740957888523)) (node (lf 8781505959783715651750) (lf 1269848) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 65426915254343) (lf 3490077)) (node (node (lf 117108525670533) (lf 7822230218754297856024) (lf 117108525670533) (lf 117108525670533)) (node (lf 35737953558581) (lf 9529917454) (lf 35737953558581) (lf 35737953558581)) (lf 141302345490641) (lf 3408225)) (node (node (lf 1302683) (lf 8265105201110486532124) (lf 1302683) (lf 1302683)) (node (lf 141300197728433) (lf 130853024677926) (lf 141300197728433) (lf 141300197728433)) (lf 15638241481) (lf 954852741401444376))) (node (node (node (lf 13221666949) (lf 12886237248) (lf 13221666949) (lf 13221666949)) (node (lf 7181017131) (lf 8264961099116549947444) (lf 7181017131) (lf 7181017131)) (node (lf 15906611409) (lf 108857557303352) (lf 15906611409) (lf 15906611409)) (lf 17249001711)) (node (node (lf 25840603750411) (lf 864790088797028368) (lf 25840603750411) (lf 25840603750411)) (node (lf 12148170899) (lf 76974940848136) (lf 12148170899) (lf 12148170899)) (lf 53332287348809) (lf 3326247)) (node (node (lf 47832446984199) (lf 8265105198911463276568) (lf 47832446984199) (lf 47832446984199)) (node (lf 1564851) (lf 127553281785876) (lf 1564851) (lf 1564851)) (lf 1990887) (lf 3457393)) (node (node (lf 105014031999119) (lf 100066161770526) (lf 105014031999119) (lf 105014031999119)) (node (lf 97926681115941660810297348) (lf 13959299128) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 1957999) (lf 10469531676))) (node (node (node (lf 13355786375) (lf 14362001475) (lf 13355786375) (lf 13355786375)) (node (lf 11068532865973856059404) (lf 109964048269376) (lf 11068532865973856059404) (lf 11068532865973856059404)) (lf 6510223377) (lf 3227907)) (node (node (lf 1225023080250851336) (lf 5829873772398985314328) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 93089501971846011145191444) (lf 1153011673687425032) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 1826971) (lf 3211577)) (node (node (lf 118209782210711) (lf 7822194192156302082076) (lf 118209782210711) (lf 118209782210711)) (node (lf 499741) (lf 96767090032662) (lf 499741) (lf 499741)) (lf 6778560549) (lf 3416479)) (node (node (lf 1351717) (lf 6715398563727063498796) (lf 1351717) (lf 1351717)) (node (lf 1035937878814244998) (lf 13288276038) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 16577880243) (lf 900806791725080606)))) (node (node (node (node (lf 1335429) (lf 1008913530458210348) (lf 1335429) (lf 1335429)) (node (lf 10847144907794593103878) (lf 7822284272944942678060) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 48933703852041) (lf 134156257230956) (lf 48933703852041) (lf 48933703852041)) (lf 13798700558169410289718)) (node (node (lf 13490004101) (lf 774704900767711248) (lf 13490004101) (lf 13490004101)) (node (lf 11142328850567594852390) (lf 10403102742) (lf 11142328850567594852390) (lf 11142328850567594852390)) (lf 117112149942421) (lf 3490065)) (node (node (lf 99516071190675) (lf 94568200896536) (lf 99516071190675) (lf 99516071190675)) (node (lf 93696104730989123407855654) (lf 129751768203276) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 15101321431) (lf 3293511)) (node (node (lf 10330573028832560988180) (lf 8264961085922410414108) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 12819292319) (lf 129753378816036) (lf 12819292319) (lf 12819292319)) (lf 16577798375) (lf 123158389325840))) (node (node (node (lf 4630585349) (lf 1008905283517022260) (lf 4630585349) (lf 4630585349)) (node (lf 11879620745) (lf 7896026214343152943150) (lf 11879620745) (lf 11879620745)) (node (lf 1044949476249731208) (lf 1044926379995103270) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 16577896681)) (node (node (lf 24740957888517) (lf 1008893184392282128) (lf 24740957888517) (lf 24740957888517)) (node (lf 8781505959233624260750) (lf 16509747227) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 103367511432038939215151126) (lf 3440927)) (node (node (lf 7822122132367603810436) (lf 100065759117336) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1405154423445291032) (lf 9530179598) (lf 1405154423445291032) (lf 1405154423445291032)) (lf 843877) (lf 3539297)) (node (node (lf 10478164998020038606860) (lf 7822194193255813709854) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1153027620231151792) (lf 13154779204) (lf 1153027620231151792) (lf 1153027620231151792)) (lf 15906726091) (lf 1008889885857701912))) (node (node (node (lf 1543577607) (lf 963875884313002048) (lf 1543577607) (lf 1543577607)) (node (lf 11745468587) (lf 7822320306140008218676) (lf 11745468587) (lf 11745468587)) (node (lf 14832672909) (lf 1153030369411907652) (lf 14832672909) (lf 14832672909)) (lf 16577847519)) (node (node (lf 96217938911367) (lf 12214255632) (lf 96217938911367) (lf 96217938911367)) (node (lf 16308920467) (lf 1153003977105915912) (lf 16308920467) (lf 16308920467)) (lf 53332287332377) (lf 3391789)) (node (node (lf 118207768879251) (lf 6715326497336932417564) (lf 118207768879251) (lf 118207768879251)) (node (lf 1400987) (lf 1153035863748902932) (lf 1400987) (lf 1400987)) (lf 1925315) (lf 3277173)) (node (node (lf 999903581552459926) (lf 105563719991326) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 13490495621) (lf 16375513144) (lf 13490495621) (lf 13490495621)) (lf 16040911023) (lf 963859940924637212))) (node (node (node (lf 11208417415) (lf 15033983072) (lf 11208417415) (lf 11208417415)) (node (lf 103915728511141) (lf 116561118134336) (lf 103915728511141) (lf 103915728511141)) (lf 14430150867) (lf 3318163)) (node (node (lf 14161191059) (lf 85772107743256) (lf 14161191059) (lf 14161191059)) (node (lf 134702322573477) (lf 1153035862943596552) (lf 134702322573477) (lf 134702322573477)) (lf 1810525) (lf 3473723)) (node (node (lf 7896026205551489900690) (lf 7084333436405832597532) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 12685058221) (lf 891795194289520662) (lf 12685058221) (lf 12685058221)) (lf 15638241445) (lf 3539325)) (node (node (lf 10773348927598900822020) (lf 7822203208151649861676) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 44535120453701) (lf 134153707094086) (lf 44535120453701) (lf 44535120453701)) (lf 7852679253) (lf 954852741804097566)))) (node (node (node (node (lf 1335431) (lf 11677491246) (lf 1335431) (lf 1335431)) (node (lf 15503581351) (lf 8265042159511796252716) (lf 15503581351) (lf 15503581351)) (node (lf 128106595147973) (lf 135256305746036) (lf 128106595147973) (lf 128106595147973)) (lf 16577880247)) (node (node (lf 9597722763) (lf 864776894657298448) (lf 9597722763) (lf 9597722763)) (node (lf 97318524510375) (lf 458779) (lf 97318524510375) (lf 97318524510375)) (lf 134704470204565) (lf 3277079)) (node (node (lf 117110136283283) (lf 6715398552731947221016) (lf 117110136283283) (lf 117110136283283)) (node (lf 105015642742935) (lf 1153012773467504652) (lf 105015642742935) (lf 105015642742935)) (lf 1826975) (lf 3424597)) (node (node (lf 84122707067016) (lf 8265006121918684200988) (lf 84122707067016) (lf 84122707067016)) (node (lf 1564831) (lf 11812519974) (lf 1564831) (lf 1564831)) (lf 16040911047) (lf 774702703288090648))) (node (node (node (lf 2483200005) (lf 12215148598) (lf 2483200005) (lf 2483200005)) (node (lf 96768164659336) (lf 7822284274044454305838) (lf 96768164659336) (lf 96768164659336)) (node (lf 15772246155) (lf 17181311032) (lf 15772246155) (lf 15772246155)) (lf 17181884660)) (node (node (lf 11610988683) (lf 11543085072) (lf 11610988683) (lf 11610988683)) (node (lf 12953460909) (lf 140748495478820) (lf 12953460909) (lf 12953460909)) (lf 135804116066455) (lf 3195173)) (node (node (lf 7822230220957885309060) (lf 7822284261949826400280) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 516147) (lf 135249460641806) (lf 516147) (lf 516147)) (lf 843843) (lf 3309923)) (node (node (lf 990895282651873428) (lf 7084333437505344225310) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 581699) (lf 15570698344) (lf 581699) (lf 581699)) (lf 1941613) (lf 774708756574732316))) (node (node (node (lf 2617368583) (lf 1008911876090257472) (lf 2617368583) (lf 2617368583)) (node (lf 15772016811) (lf 123157382692916) (lf 15772016811) (lf 15772016811)) (node (lf 1062963874826322060) (lf 1153035867104346182) (lf 1062963874826322060) (lf 1062963874826322060)) (lf 140753462083774)) (node (node (lf 95668115988618) (lf 12885426192) (lf 95668115988618) (lf 95668115988618)) (node (lf 31339638579221) (lf 107761266884616) (lf 31339638579221) (lf 31339638579221)) (lf 778323) (lf 3457327)) (node (node (lf 100615582834823) (lf 7822131141761518780444) (lf 100615582834823) (lf 100615582834823)) (node (lf 4362575917) (lf 11812388886) (lf 4362575917) (lf 4362575917)) (lf 7315726437) (lf 3252619)) (node (node (lf 303139) (lf 7896107270340352737310) (lf 303139) (lf 303139)) (node (lf 8412670170696942895236) (lf 114362363281476) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 7315726417) (lf 1008913529384468508))) (node (node (node (lf 13745036271623) (lf 1008922877850550356) (lf 13745036271623) (lf 13745036271623)) (node (lf 130304812916909) (lf 8265096213702441074752) (lf 130304812916909) (lf 130304812916909)) (lf 14430134419) (lf 3514795)) (node (node (lf 7748434236364146507923) (lf 6420178589958019465240) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1098981675319574692) (lf 81373255860236) (lf 1098981675319574692) (lf 1098981675319574692)) (lf 761941) (lf 3375425)) (node (node (lf 1253401) (lf 7895990175650529263644) (lf 1253401) (lf 1253401)) (node (lf 1564735) (lf 1153029266813255702) (lf 1564735) (lf 1564735)) (lf 16443547813) (lf 107212987154448)) (node (node (lf 12148056197) (lf 7084360466799689891884) (lf 12148056197) (lf 12148056197)) (node (lf 48933703852103) (lf 127557308317776) (lf 48933703852103) (lf 48933703852103)) (lf 13724904574675183108148) (lf 1008895937332641822))))) (node (node (node (node (node (lf 286727) (lf 864785690951942188) (lf 286727) (lf 286727)) (node (lf 125906229436549) (lf 7084369473998944649260) (lf 125906229436549) (lf 125906229436549)) (node (lf 57729259986953) (lf 15570108504) (lf 57729259986953) (lf 57729259986953)) (lf 16443416757)) (node (node (lf 9740205138888510980100) (lf 810731499300257808) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 8707655931444491223180) (lf 117661971955796) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 48933972254741) (lf 3293449)) (node (node (lf 46731190542357) (lf 86871619387416) (lf 46731190542357) (lf 46731190542357)) (node (lf 1499191) (lf 11812306956) (lf 1499191) (lf 1499191)) (lf 1810645) (lf 3522881)) (node (node (lf 48929945346057) (lf 98966515908636) (lf 48929945346057) (lf 48929945346057)) (node (lf 4228309023) (lf 11812503588) (lf 4228309023) (lf 4228309023)) (lf 7986815079) (lf 105557613084688))) (node (node (node (lf 1335443) (lf 864790088998453300) (lf 1335443) (lf 1335443)) (node (lf 8486322024707295297670) (lf 8265096202707324796972) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 128107132035269) (lf 140748494929956) (lf 128107132035269) (lf 128107132035269)) (lf 16577781943)) (node (node (lf 7453250302387237781643) (lf 783713199668314128) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 131403384971407) (lf 13288824902) (lf 131403384971407) (lf 131403384971407)) (lf 9003002017000365523092) (lf 3391773)) (node (node (lf 117108257235077) (lf 8264925054926368129048) (lf 117108257235077) (lf 117108257235077)) (node (lf 1107986125593821334) (lf 90169483231246) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 1585320401457348688) (lf 3539291)) (node (node (lf 237595) (lf 117658213859356) (lf 237595) (lf 237595)) (node (lf 175926223028284) (lf 11140792358) (lf 175926223028284) (lf 175926223028284)) (lf 1908841) (lf 864774695835664408))) (node (node (node (lf 13221568645) (lf 963870381587324982) (lf 13221568645) (lf 13221568645)) (node (lf 127555161325704) (lf 7896161322331974303790) (lf 127555161325704) (lf 127555161325704)) (node (lf 14832771269) (lf 140753864360052) (lf 14832771269) (lf 14832771269)) (lf 208914994790460)) (node (node (lf 774704907278172292) (lf 864786790262095888) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 7717969971) (lf 140751448268880) (lf 7717969971) (lf 7717969971)) (lf 1108007568553853078) (lf 3211559)) (node (node (lf 47830836371475) (lf 117657945423896) (lf 47830836371475) (lf 47830836371475)) (node (lf 1564861) (lf 9932570644) (lf 1564861) (lf 1564861)) (lf 1876163) (lf 3309929)) (node (node (lf 10551960965571011592206) (lf 98966650126366) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1663171) (lf 2097328) (lf 1663171) (lf 1663171)) (lf 15906726061) (lf 878307490923020316))) (node (node (node (lf 9597689991) (lf 1008916280780783688) (lf 9597689991) (lf 9597689991)) (node (lf 59926403915789) (lf 123157516910646) (lf 59926403915789) (lf 59926403915789)) (node (lf 6510223433) (lf 140753863868504) (lf 6510223433) (lf 6510223433)) (lf 3162371)) (node (node (lf 44531361898505) (lf 14362001424) (lf 44531361898505) (lf 44531361898505)) (node (lf 64325255864357) (lf 134149546344456) (lf 64325255864357) (lf 64325255864357)) (lf 1810587) (lf 3408183)) (node (node (lf 118209782145171) (lf 6715389547731715719196) (lf 118209782145171) (lf 118209782145171)) (node (lf 499765) (lf 135249997512726) (lf 499765) (lf 499765)) (lf 7315693605) (lf 3219847)) (node (node (lf 1368227) (lf 7896161313535881281566) (lf 1368227) (lf 1368227)) (node (lf 118210990497927) (lf 135253084520516) (lf 118210990497927) (lf 118210990497927)) (lf 7718199347) (lf 819744752982736926)))) (node (node (node (node (lf 1106053) (lf 954857684640227372) (lf 1106053) (lf 1106053)) (node (lf 56628540203047) (lf 8264961094718503436332) (lf 56628540203047) (lf 56628540203047)) (node (lf 48933166948361) (lf 2097240) (lf 48933166948361) (lf 48933166948361)) (lf 1684411689229664342)) (node (node (lf 10268778631) (lf 10200743952) (lf 10268778631) (lf 10268778631)) (node (lf 1433647) (lf 140747891376140) (lf 1433647) (lf 1433647)) (lf 102762974726248130400632852) (lf 3244303)) (node (node (lf 46732801187861) (lf 6641602569237720039448) (lf 46732801187861) (lf 46732801187861)) (node (lf 65425170161703) (lf 114358605185036) (lf 65425170161703) (lf 65425170161703)) (lf 6510338135) (lf 3293509)) (node (node (lf 48932092846101) (lf 100066027552796) (lf 48932092846101) (lf 48932092846101)) (node (lf 12953575583) (lf 114360215797796) (lf 12953575583) (lf 12953575583)) (lf 7986798631) (lf 116553869975568))) (node (node (node (lf 872488965) (lf 963869287243235380) (lf 872488965) (lf 872488965)) (node (lf 11879637129) (lf 7896017207143898185774) (lf 11879637129) (lf 11879637129)) (node (lf 1044949476249747652) (lf 1153029267886997542) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 16577781975)) (node (node (lf 15944059559941) (lf 900806791724777488) (lf 15944059559941) (lf 15944059559941)) (node (lf 8781442908838841073806) (lf 15838576667) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 48934106488855) (lf 3522845)) (node (node (lf 117110136348821) (lf 8264952076524132401176) (lf 117110136348821) (lf 117110136348821)) (node (lf 31339772813337) (lf 107761669537806) (lf 31339772813337) (lf 31339772813337)) (lf 141302345474257) (lf 3473761)) (node (node (lf 1269907) (lf 6715389548831227346974) (lf 1269907) (lf 1269907)) (node (lf 106115624304816) (lf 135251071254566) (lf 106115624304816) (lf 106115624304816)) (lf 1908965) (lf 954846689523949592))) (node (node (node (lf 13221798021) (lf 12885450816) (lf 13221798021) (lf 13221798021)) (node (lf 3154468875) (lf 105565196386356) (lf 3154468875) (lf 3154468875)) (node (lf 14832771213) (lf 1107994367903711288) (lf 14832771213) (lf 14832771213)) (lf 17249001695)) (node (node (lf 9961376916589078724614) (lf 900818886352863248) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 16308936883) (lf 78074452492296) (lf 16308936883) (lf 16308936883)) (lf 53332287348761) (lf 3244331)) (node (node (lf 84023517546404981246148614) (lf 6346391615862070296604) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1564843) (lf 129752305074196) (lf 1564843) (lf 1564843)) (lf 1892547) (lf 3482023)) (node (node (lf 122606218043535) (lf 7896026205547059920926) (lf 122606218043535) (lf 122606218043535)) (node (lf 11953940565910645915652) (lf 720952) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 7449960495) (lf 13087506460))) (node (node (node (lf 10134610055) (lf 14362894422) (lf 10134610055) (lf 10134610055)) (node (lf 97318390292645) (lf 7822320312737077985344) (lf 97318390292645) (lf 97318390292645)) (lf 15101206729) (lf 3260675)) (node (node (lf 1543675923) (lf 6346382606463792283672) (lf 1543675923) (lf 1543675923)) (node (lf 93091568025198314593337380) (lf 1153012773199069192) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 1728715) (lf 3277113)) (node (node (lf 118209782145159) (lf 7895981168451274506268) (lf 118209782145159) (lf 118209782145159)) (node (lf 12953559221) (lf 936845489583292438) (lf 12953559221) (lf 12953559221)) (lf 15906709733) (lf 3441021)) (node (node (lf 10773132750418740527108) (lf 7084333445201925619756) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 8486466154191170060422) (lf 127556637229126) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 16309182643) (lf 10940039198)))) (node (node (node (node (lf 1597573) (lf 810743601377476654) (lf 1597573) (lf 1597573)) (node (lf 10847144912192639614982) (lf 7896071249239915102252) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 57729796874249) (lf 135255768875116) (lf 57729796874249) (lf 57729796874249)) (lf 1684411688424226870)) (node (node (lf 13490135177) (lf 783712100156669968) (lf 13490135177) (lf 13490135177)) (node (lf 11142328842320922066958) (lf 140747891458070) (lf 11142328842320922066958) (lf 11142328842320922066958)) (lf 134705007206597) (lf 3277077)) (node (node (lf 117108257235091) (lf 7822194189957278826520) (lf 117108257235091) (lf 117108257235091)) (node (lf 93696104730989123407855638) (lf 134149814779916) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 1843423) (lf 3342663)) (node (node (lf 10330573028832560988168) (lf 7379562406379015110684) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1564855) (lf 134151425392676) (lf 1564855) (lf 1564855)) (lf 15638257863) (lf 734172511369134104))) (node (node (node (lf 1409392645) (lf 1008905279020490804) (lf 1409392645) (lf 1409392645)) (node (lf 15637815461) (lf 8264961095818015064110) (lf 15637815461) (lf 15637815461)) (node (lf 1486246156182241290) (lf 1071947978161979430) (lf 1486246156182241290) (lf 1486246156182241290)) (lf 17249001705)) (node (node (lf 9887652990688889487364) (lf 783720896249823248) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 11879702701) (lf 16510050422) (lf 11879702701) (lf 11879702701)) (lf 118211661586583) (lf 3490079)) (node (node (lf 7822230220957885309074) (lf 8264961083723387158552) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1405158271937331224) (lf 127552879132686) (lf 1405158271937331224) (lf 1405158271937331224)) (lf 827459) (lf 3195235)) (node (node (lf 103914386137229) (lf 7895981169550786134046) (lf 103914386137229) (lf 103914386137229)) (node (lf 140750441922736) (lf 13288996934) (lf 140750441922736) (lf 140750441922736)) (lf 16040943819) (lf 1008913529116033048))) (node (node (node (lf 2617319431) (lf 963875879145463872) (lf 2617319431) (lf 2617319431)) (node (lf 11611234443) (lf 8265042163909842763828) (lf 11611234443) (lf 11611234443)) (node (lf 15906414733) (lf 1153035866970128452) (lf 15906414733) (lf 15906414733)) (lf 16577847487)) (node (node (lf 783713206178758790) (lf 954863182198259728) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 8929043885775664726162) (lf 90169080578056) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 53332287234073) (lf 3457325)) (node (node (lf 87421443301511) (lf 7084261378811794538524) (lf 87421443301511) (lf 87421443301511)) (node (lf 855787295240175770) (lf 140747421188116) (lf 855787295240175770) (lf 855787295240175770)) (lf 1925283) (lf 3309941)) (node (node (lf 999903581552459918) (lf 7822284265248361283614) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 117111478853765) (lf 16509747256) (lf 117111478853765) (lf 117111478853765)) (lf 131407344877742) (lf 1008892084880695324))) (node (node (node (lf 13355901063) (lf 963886879429279828) (lf 13355901063) (lf 13355901063)) (node (lf 97318390243469) (lf 117660629778496) (lf 97318390243469) (lf 97318390243469)) (lf 16309199059) (lf 3326211)) (node (node (lf 12013723795) (lf 7822122132363240767512) (lf 12013723795) (lf 12013723795)) (node (lf 103915996881045) (lf 140746615881736) (lf 103915996881045) (lf 103915996881045)) (lf 6510321749) (lf 3506491)) (node (node (lf 7896026202252887867526) (lf 7379481341585722294300) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12685058205) (lf 82469278122006) (lf 12685058205) (lf 12685058205)) (lf 16443613413) (lf 3383707)) (node (node (lf 12148121765) (lf 7895990184446622285868) (lf 12148121765) (lf 12148121765)) (node (lf 48933166964805) (lf 135253218738246) (lf 48933166964805) (lf 48933166964805)) (lf 7852679221) (lf 954849988058832926)))) (node (node (node (node (lf 1597575) (lf 1008901984982138926) (lf 1597575) (lf 1597575)) (node (lf 12282290311) (lf 116559775957036) (lf 12282290311) (lf 12282290311)) (node (lf 110514274869385) (lf 747687701855387684) (lf 110514274869385) (lf 110514274869385)) (lf 2023655)) (node (node (lf 11476770955) (lf 900805692213133328) (lf 11476770955) (lf 11476770955)) (node (lf 97318524510351) (lf 1269816) (lf 97318524510351) (lf 97318524510351)) (lf 1098999269653364932) (lf 3326231)) (node (node (lf 86321931657349) (lf 7084333434206809341976) (lf 86321931657349) (lf 86321931657349)) (node (lf 135801968320663) (lf 140746884317196) (lf 135801968320663) (lf 135801968320663)) (lf 1843297) (lf 3359063)) (node (node (lf 10268885140) (lf 109961632350236) (lf 10268885140) (lf 10268885140)) (node (lf 1581121) (lf 11140530214) (lf 1581121) (lf 1581121)) (lf 16040911015) (lf 810737553325326360))) (node (node (node (lf 4630814725) (lf 12214362166) (lf 4630814725) (lf 4630814725)) (node (lf 127555161342116) (lf 8265006131814288850990) (lf 127555161342116) (lf 127555161342116)) (node (lf 14027415749) (lf 140750643134532) (lf 14027415749) (lf 14027415749)) (lf 16510779624)) (node (node (lf 95118293049477) (lf 954857684640038928) (lf 95118293049477) (lf 95118293049477)) (node (lf 105564995961004) (lf 140748629696550) (lf 105564995961004) (lf 105564995961004)) (lf 1108007568553951430) (lf 3260709)) (node (node (lf 1237015) (lf 7896071238244798824472) (lf 1237015) (lf 1237015)) (node (lf 516139) (lf 17181032462) (lf 516139) (lf 516139)) (lf 942147) (lf 3342691)) (node (node (lf 990895282651873420) (lf 95668115193886) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 614467) (lf 15839133804) (lf 614467) (lf 614467)) (lf 893035) (lf 783715955829489692))) (node (node (node (lf 4764852231) (lf 1008913531800387648) (lf 4764852231) (lf 4764852231)) (node (lf 8633859947400709554314) (lf 8265096207105371308084) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1062970472298791052) (lf 140750776631366) (lf 1062970472298791052) (lf 1062970472298791052)) (lf 135255903944894)) (node (node (lf 95668115988614) (lf 954868679756480528) (lf 95668115988614) (lf 95668115988614)) (node (lf 64325255864371) (lf 108860778528776) (lf 64325255864371) (lf 64325255864371)) (lf 12765570287955020955674) (lf 3277107)) (node (node (lf 118207768879239) (lf 7895918118056491204636) (lf 118207768879239) (lf 118207768879239)) (node (lf 4362575901) (lf 10066788374) (lf 4362575901) (lf 4362575901)) (lf 7852597349) (lf 3277175)) (node (node (lf 319523) (lf 8265042151815214858270) (lf 319523) (lf 319523)) (node (lf 1630279) (lf 13154058308) (lf 1630279) (lf 1630279)) (lf 202317522370640) (lf 774708756708950046))) (node (node (node (lf 40133315338247) (lf 1008923977362178134) (lf 40133315338247) (lf 40133315338247)) (node (lf 130304007577741) (lf 8265105220901695832128) (lf 130304007577741) (lf 130304007577741)) (lf 16309182611) (lf 3547567)) (node (node (lf 1220629) (lf 6641539518842936737816) (lf 1220629) (lf 1220629)) (node (lf 1098981675319574676) (lf 82472767504396) (lf 1098981675319574676) (lf 1098981675319574676)) (lf 6241820701) (lf 3408193)) (node (node (lf 13745439023113) (lf 8264925057125391384604) (lf 13745439023113) (lf 13745439023113)) (node (lf 4362592311) (lf 1153030366324899862) (lf 4362592311) (lf 4362592311)) (lf 15369543845) (lf 94568939094032)) (node (node (lf 15369412773) (lf 98967589650476) (lf 15369412773) (lf 15369412773)) (node (lf 57729796874311) (lf 129756331606096) (lf 57729796874311) (lf 57729796874311)) (lf 16443662549) (lf 783720904101576748))))))
set_option maxRecDepth 524288 in
private def p21573 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x34660f48257005533be02c8cee9a2f00742ad4d158b220f861de83e09a270a8c2eb4755877a01941f146bf8d7e1d243aa4d1185960d5a687c1e70b3e156a681cc870d011af604386bd0ece1a0a678cc870e8133be1de83e1010e333e38987650d011c763b1871c99870e041d14c8d86c2191a322c4f90c892f061dd83ca975b1d943894ba983ba07ca5d1c06901312d861b386468bd317a42794b5b85ca158c01e81f49677158420685a8966f0cd436287650dd52cc60788134965f14741ce865c964b0e5464646698cd2149254ac50707a2116a499c5190c62196a3a2c1a9070e05040e446ef87221864351c6630cb51a661c08d048ce30d8427c850f0cd7149c334c3a7096f1cc4399870483ab06b40ea43b98722197209ec1a70a4a12240d94137826e004c09e43b787720d1c1db43f1801a19ac334407d80ee01f21f5c6190cb613a42f840df857232ca03fc7630d4501f61e284bd0b420fc2028c39b0cbd001e02a805700b2014c03f807d096e037c5988b61176e2e8c15080510b06001a19bc56303e5001e1188bef000e00041148b8d0ce22f2a028c05104622fbc0f380070002089c5e58229063e2e345fb85630b0e0cda06fc05500ae014c02883c507d62a545928b5b16ba0a842d280df07e2334c28d839503a90fae1e280e900ae014c02883eb0d322ee45998ba50dde16946818cd28d330fac03f805700a6014434c86ef0e8a2eb42ce8cf119e6106c5d0474580a216941188cd31a1e0c7c59b8b3d0b0e33cc20d8cc3165d1bbe3778b29054a2eb2377c2a305422cea34ccb2b173a2f041548d0e87d712dc074807d00fe015c029800700020fac5dc8b33174a0a841188bfd045216145e68b8f0ce3158c19bc5a90e861d1433586710d7a1bbc0f9833704c20e7c15f43eb80ae014c028869907d62ea449982311a1e2cda5d4ccf9175124ce1508231166d0fae1e284b700fa01fc02b805300a233bc6678b2919e2037c5d0841b07d605b40ad8932999f01442d28ccf1a1f334c2d283c51a07037c0b683f099df1a6403f805700a633bc15085a500a2333e679841b199e2cba34cc05700a22e742d28cf30836340c5da4675872e196224bc6750d31124e249849709e5343616983569a17141c22f4d098c0e18fa683c2cb064534161b083a699d333ec3764bf38eca1d022ccc7490ddd12de02a805700a601441838599096e2c945ad8b5d0542334a2ccc30701d201fc02b805900a60144003800117d62cc45db8ba30542079c11385830b3e16641148bf317de2e342b18ccf0b5233a43a1866b0d7a07cc133844917e112de074807f00ae014c02883c51a0a2e9454c8b291a0e037c06d81cf014a33c45d0841b07d612dc22384f29a0f341402b805101d22e940298b2919f22ea45ce807f054a2eb4677ccf119de11242ec8baa99e3014467c8ba9078a341c1f885a119e1341e0288cf9175212f4678ccf1175d341618380e900a601446698d0517720a845994d0580a20c1c66985a500ae014c6828cef083633ca682c30700a2334c03f80531a060a8c15082311676333c59b4d038b4a0f1403f805119f20fc45de84bd19e22f12680c47509e533fe20e8cf699fb16a467d87428e1f1ca43874cfb8ece1af267cc42119ef165c67946c380960be409c46798cf21b0a053c1b1014d33d605280d899e70f141f64ceb878a33aa66fc1f9005519fe35c85270cfe1cd2358ccdf0d6133c62c38cc299df2cbc5da82a1174133b6113859f0b46197a675c5a507d933a65ed8cd31741339e0f3822699cb03c40b84ce384aa0adc1584ce186f206f266fc7770e553376096811b0055336e08b81270055336612a82b0837b14240de4cd78a0e128266ac3c507e1332e6658526999306ac6644cd383ce16941134cd186e20eca667c58519851a5e3a486968e1b1d9c386471f8eee1c7a666c6a70e591b563b686d499971dac3964cc98a160dcc0df4cc78e1e1ca43604c718a1631c2662c2551951330e00480010ac20f2c2d4870d0ece1d0a660c5b30b9532fe15d83ae997b1b8c3b1876e997709541564cb984aa17240fd8284996f1ab43b94cb5815216f4656474d9942170c3b885df0cf719ec3a64ca186d23282659c371075d32c606081be995f07a40f58356995b09541444c9386fe324a655c6ff0d4f1db4353469599320e8a33ec67d0d2911461ba8255056e07dc6548451050932a60fb83750505075e06a81d681f303e40ea46e18eda1b82653c3c7079213ca25ac4730969329607f85f30945328e2e1826c994314042e1864a993f0b2c64ec25506ea0d5a64dc1a70a0206ca64cc76b0dfd325e1bb8121075132560df81bb06ee04e2649c2c3062d32462808648991f04a40d24c8d835a05640ea4c8b8af60f72644c6bb190f1d9436240dd81ba006406f4c8587461c1e33f87068dbb1d3c36e46d98eee1b62641c0f1005532060d681d698ff11d4251474b8bbe192c3a5876b8eda1daa63ec1a907060e9c0e58c7b8dfa31e63bb86b08d6f1ccc35b4c7786920c8a63ac36f075d31ce1ba828498e306ac0628379037d31be1c0835f034e0e9c0598705036a1ab633e86ac8757069c05981b501d703ac353876d0d2106f60d5812303790ea60d581bc86770eac19d83a898db069c27d835f036531ae0d4851107060722295c097034914a629584d90a5131a6198837f0751) (ReplayFast.packedGroup 6 0x1cf46bd82c3070a1b4614c86dd0da136ce0398bf29b63162c2d44b3b8b162cea6d4c6f10da609b26b3c54d1acd07be17281ee8aff15fc6d446cd8ada1b322f5c5eb05ad12ee25d8cd49b5f1bfc1d24dad8b72097a6d5c035011136a602783dc9b4f0a846904d538652354a3aec04d0eb9369603c8cfe9b470b9c6d1459780ee33da210c5970841368e2b581f49b4315b45e04d45887216ea674c2cb06491a2e0fa866799d20cd2210c4211a8902de333868b016d367e03083091af536466c887429b3b0b2c1c983249b371384261471186ea32b2243c15501f90f3601f856d079a0b94388867903e90f3624383cc9b33181c2524d978312223a34ec69d029d36562c58d9396b6158c67e4d9199f607d26c7c1211b1b0ddc6bcc50b07511b3601f83cd03ea120c366446380ae35e222ec45d09ca118a3acc59100ca321c3ac82149ae70aa42cf8ce689330e54192406380c612621d8c38b0761353e2928d038dbe1cb2676c2d31a3932e612e855a813f16e404f825e99630e5c1ab4ca38d4e31b264ac0611a9d324e37a86a49917167466a4777873a1db628e8c808ecb15842d4468f8abe16a2068c68f01a11d8e28581ba8d1f1a3c336475f894213bc22d475d893a322a3a7c06d0e711d2621d80a68d3b1a74006473f98f2072239ec58b04291cee36282148d2f1a5c00647398b2e0fba09ec4fb02791a1e02b8d02880f101c3434733835632521d5c369075500ee1dd803a8e2b019438a473183ce33b2394c36b19450c7e03a831e8a73100c6b9433780c214e20eec1dd066d06ce0d381b2838b06a40e241cb8352072a393c50b196107c60ee81f083df07740f741f583ba07d20dac1a703690f3e1dd83ce8e4b0cb464941c9835207220e3c1a9038d08460ef821087c70ef41f1421583be0852109c1df0425075e1cc81d68e130adc65c46b98e121ae2357c7090d5d1bce39986f28df71ccc39846778df619da339c7290ce51a4e3a786928dc71d8c37146df8eda1b7a367c76d0d9d1bd63bb86f48dcb1ddc37242c98e920b22391c7490ebd10de3ae84368cdf1d7433746678eca199a2a0c73f0a811c8639e85408e331cec2a046f78e72150226fc72709bd1bd639084de8de71c9426f46df8e46137a21bc719086d0d1637b83448da31bd41a246cf8de60d12164c6df0591094e36882528cdf1b3c129400d8cde0032336c66d0019199e333800c8ce719cc00646778cee00326b0c1ab1ac1355e0328d569a8b0f146a2422783ce089a0f9c56703e534560328d149b170e3406f40fd835e03f212fc1e904bd06e60d581b8837706ac0dd41c183560702104c1e504110fbe1e283ee85af07ac16b4481879212020e9c1ad03a507660d681d883a306b40e84c9186da324225ec5a1097924ce1cb893299a701e46694d8986a20d3c1914d8782da086406e4d8582a200aa146c561042f162c0ef8d7d042d0a1e143834b0519360e0368cd49b0301b45f9c59d19e50f2e2c483cb17e634ca64fc393193d1c4e07b8176863f03c418f46cd85b204e2362c6fb0d990f2e0ef83bd0d8a1c4c10b83e3060e12ac0bb431f863e05da01dc03b079535fe28c805086730e7c19c469f8b3616cc2ad408d811a1a7a6beccf10b51349e2b085891a4d34de2858d368e371db438d4d7799560e8224cc3bd1aed125624c8494879b0eec1e64d7b83be085a6a7c1df0b16353a1f0c58907c135362c48d4c8b4701d40f3831f0b4535e6018818d011135de25783e29aeb02842794d738abe34ca25ec3c500ee12f41f74d718a0e128a6b7c59707db0f1403683ec8de31ddc37883449adb031409a4d6b86ee0d5a38ac4af0e2935a637d869e9acf154c2eb4715877a164438a83091aad359602180989ac716c404c44a98c520c9a252c4a509c612a21eec3c307b91c5638a83e29ac314240dd4d5f8a8a175a6aec4ef09d612fa34dc7650d3514e629c85351a9f0c2410b468980b21a240444759851e036a38acd4f0e29111622a844509e51c5e30c855a811b1bec3b0408b8eca1d62001c003029d0006045800101191a2634486fb0e2e34526adc5b30bad356635386b28c2f09741ab46138c2e14ec3094d5783be164410b4d55873a14740ea4d538e8e16a26a8c27b04e20d5a6a7c7290d9515762ae85a89a9b1a2437d871707c1352e5d68740898f0eec2b484850799131626284e9098d33ae03c8cea9a9311d42614c8b8786322a343cd3300b21d1c04483298e521a1a193c327069a0ca25adc1dd16b51a3e3ae868e9a8f004c00781709a07077c10a8d0301110fa61e283e88d3b1d2434e4d4580e60fb26a1c6210c4605d2182c1fd02620c06182834906011d9e0ad851b09851d6e091850909451cde2a0860f0e6e1d9c3ad4d4189c234fe1cb865a82f305e45a3818d179d05e60c58191169505d60bc801b02e919d631186749a7b1d043b287590c2134ee1c185110cd134e607881329a6f008405d8c949a6b1dc436bc74f0dad34ce2c485a8892b12542794d31813a031a113c3950732089a697c393064134b607881729a570cb44a04d298af23302693c5a90e821d9438983e083e7077401c826703e5349607881389a4704bc17f4d21813a036a07cc1ad01f213ca2d1c5a3044d347e06d8257013a0a2a37cc3450e121be2374c7630dd106fe0d581be9a3b11dc2f847538ece1d4a68dc09d01b1)) (q (ReplayFast.packedGroup 6 0x1c5a770c1f7060135fe3108d7e9dbf09541ba82051d1f0adc1424a9f859a00aa54cc39b0baa174c74d864d1532172476d82b715352a6676e839b0ba6175474782a31db60d4c54f8a99156e0c8c1858a669dbb08142d686051d193b6e43a8ed29db315dc76bc56f0c7d3b56302863e9da70dd464e8caf059e156a768c50707a23a5424f42af843603541574db98a160ddc6dc87270752075c69b8ecf823200aa33ec67d0e09097e21c843b04bd32e66578cb906ad3b361c1837f13a13b1e1c08ec69d9732ac19d4ec9960e2ee40728b2a9d8f0dfc51b4ec581d22c1a66cc39b19b13b0e16783569d83052c0e243039d0e0c0a75fc357195e09642ad4ebd81ba2cac75dca450196279275cce4f0e893ade0ea8c8100de036a6c1c02102ed07c63a18cfb03e110d621a8d83085d3ad615f8bc69d670f4422c4eb19cd2395c5974eaf8a3a0e7432f4ead9446170c5df4eab8baa156a73dc5091cf53aa612c8d449d4f190c31e85ad0e2d3a962f98e8a9d470dfc34a4c89991235ea38cc5130395184630887230e313a861bc80c505113a7e065814103893a762e98d449d370adc5e34e9986ee36e274bc14b0a26072274ac4ef08b13a4e06281c09d2307fc1234e0b8a02382a747c1f704aa31ca746c3d30b013a2e1e884a49d1332842808cb71c1508962ad8627044a0c8a743c35105153a16179828a8c4f1874313855a9d071b6437e44998596126271ec3770751389e0d58e269c5f0d847174e3b80ae38ea71bc4051c7900e601c8e3681c301d4070428d881a0a32693c3f91a4d34de0088d369a47181c69144b58a1e12d2113c079044d3a062af85a89cbf15ac72f4df9872e37e2700c4751c0137261bb8dc89b7b0d946de4db5805e36d26e3c3751b8d118e20c846283df00f40f742c983c60b22129c1e104a519be0f0866e886f0efc21b421d856e0872732c36d1cc9369e0388da69b4300fc6d0421580ca08526f2c4fd1bc912ee2ce84ba9a5b01a46964db98a1236e25b0c69516c11c9e0d5872683af06b40eb4e7f86e606f234fc39107721a7c32d4e7d871e386210ec39b0baa087465d4e7b875206fc04e8cdc9cf304b40e04d238596348a6e2c36d0a021a9c3b581b31b8a324273bc4fd020e0db40d94e75843234ba69fc5171a7d2ed65e38b87176a18cc31c856d0d9a2f145de87430b5115ee285857a9ce70e5416581591ce3188c1924e6f8a1e13ec2924697813600dc34b4e6d8a26050c0e44e6b899e14a225ac4c9096936de1c98db69cd314741ce865a9ba7181c6e94e6782b20e541904e658a0206d2731cd450e2f187c38b4d87873a0742221c44308a613ca6b7c5771a1d16966c386dc844f169466a851b044e0752203c0330ac6101a39ec0570e791b363868cfb0d9910ae2158d6e9cc301a4078819902ed397e17581f499e7003c6794e5d8612085a553caa3155a0fdc5534d17803e345a5e0c5611781332e665864a9cb7167c1518d5a9cb306bc0d885550aae00aa72bc59b0bad390e24e8e429cab32245d446bd8d7a2ea2729c2a501b93946280836d0c95393e63d83a49c9b1b5c38146978d2e0442725c621097d0f8e0c384af07c53926021819e9c8f15bc6604e21809638823b2c3290e8e1d92722c04d1a71390e17c813a9a1f16cc6874e4183ca079c11f4e3f87860f1421845a98b0e16a271ec0591c7706440444e3985ce0c2c41146798cf2150271bc1f30d820ca46da4e358a22383a719c383074938c610d821d19a938be27c8dd89c5b146c314816d098538ae1bf83130dd30e9437487009c5316dc2794e278a1202942794d9989f636f2098c1311b3138960b2816b0055388e23a84a09c430be47034e1f87860f1c22c4e1d872a146c0b681d49c3713ec7054e198a36056c0ea4e1789f6382c66685249c2b13ec7058ccd0a4d15ee2bd875d07ba384e06081c09c2313bc27584c29c1f072c706c6b10a49382e1b480b303691176238845c891f11cc265848e9c1315dc2e585530c11381e2be82089c0b086c11e42b38c42146432d42af85660d3c1574d61824635826fbc3771bed380e10c83269bbb37743254df98c6237e2700c123094137fe1cd865c997f0e3465f4dfd8a0637aa6fdc36f076537a66f4876e9bf3058419245338a2e14ca6fbc1210371371607f8dc49b53092c6d446d38de21b4c1354df58c46196a6f9c373199d37c61a5834706920864156864d064537be1b983b29bdb092c1364deb8a2e19842994de98e3a123a390c6730e41379e2f98c909bcb0d9c2fd86489bc707b42de828a9bc30b2c17f4ddf993219226eec6f30ee5376e34a86489bb30e8c6ebcc990c95375625184ef08bd374e09484a2997b0d9c65e86489ba31ba435a4dcf88f203f26e6c1a30b4609126e5c36d0a0216f43254dc982420bfa6e3c1f705f9130623a84c09b8b17cc17f4dc38ee61bec29043b58722198c1da4dc187160eba6dfc5a107d136f608281b2997b32f41784dbb88ea127a6dcc12f0751145628a85328d43064c35386a09b6f08641554ccf87160eca1f1c057080a16440448ccf07c534b60cc8d2c8e9f10943a74cc79b460b9c33344c7807e368c66384c6990701bc64142158b2208526b9c0f305ad1b760388d7283bb158c01986830d0233ec64381dd03ea1cf41b1824b0db903866b982a902da03826dac089000e000236ec58b00ae) (q (ReplayFast.packedGroup 6 0x384c40982cb1bf203d41ba8361074e1bf437f8c790ed637146af81211b92350c32a4d5f9abe25fa740c0c5037139864b080cb12fd384e7308ec706c20e9c7098e309cc30484763837506c20e9c37f876b1a86192472cc5f31dc138c676383611c620e9a71fc4551935384e07f83610dfe1a9c7094e318dfe1dac1b08edb1dc1384e64d89a89bff0e0414d8e830d3135ae37f86a71ad5377e1ce80c90ed937361028605060135be37e86ff18f21a9c6b7481386ea0b2c4094d6f9ade357c40a8a299c1628a26b7c9b91c1625826b6c1511b9d35ae5118e0b1351357e4b088151359350e27a8e929a7b02a46854cf58a02192a671c389039532e627e876b0c952ef60d782cd19391f66280836d0fb206ca2d6c5ad1da92ed60d6839d193a0b345978eaf0c662a646718b7981aa2de254cc203024a0c0243fc12b1c25205606583890e31204e1cb81ad1cce05641ab8d8704ae01c406d47d9996e3242398c0dd1d762cb232bc0c91b0d19562f986488ca7320404e8eb68ca31474592464f86ae32040518eb68af30464095802a88ab32ac1d344538a0e3aca226cc7b074d0f4e63d81ca86a7009406c40f9812e04fc0d040f587020e0c4e2409181ea29741e9844d08a618dc1a982bf0122025c6e64091889a0d4c15f84530ca2193c31086370c460d8476383a70dfe1dac75e81ad0af21f6411f824503fe024422a8ca70e2e10e407c45a389e60d5621d8eb686a70d8422986231d8e0e9c37f876b0c6618dc1ba83531b8e07dc1a882cd06020d5404b82430b46068a1aac651195e18dc319864f06aa0a2c6a28e8d089e1c5c2838ca68af3168c39880711b0d0d4e1a9857886ab16f42e485c706a9151e39880710ed9114e1b08eaf0a8e114c32f834d0af216ee15f8ebc8af30d8476383a70dfe1dac6e38c711db5114e75784528a8f3abc1b0839708a6197a226c3610cea3b1c1d386ff0ed616c4226864288a7143475d857887a703d41e984338a86357a1e9ca5d01ea0f4c329864d0866330422985b106c23b1c1d386ff0ed621c431f445586c213d432585c31dba2eca229c2bf07e60c1c165832303ce167c2d8845317862f145de85e50b0e34f4740445386c2180443887750e0e1a644fc88210b863a242ad8ab112fe16e46b544338ca6193421985b106c23b1c1d386ff0ed6113431f444f809235b2226c5f30c0e3ab4324443386ea0b2c192832300ea07dc6e385b105f6181c30084411c7e08bc0cc84328883167c0f38d6f0ab609641ab828b00923962219c0f10b620fcc1238095026a06ac1ab8d1907862ed21e9c3d30a8e3a9a1e9ceb50b62190c30086410cae195455d86210b360dd465783610be6181c1e9855b1042329c34c84f51bbd0f4e1ba85b304b216dc1ab82cd05ea120414584f308aa113c21a40f59026297454c80f51dd90d56325871709ea329a07acdff06c2188c07a8ecd074e1c0c349861f0c6e18cc6bf839b06aa10cc0ff8441129a3354226807b045e0ad406480ed08ca0f4c21a44339afe21fc229435581ea21d46ff86190c3e18dc1cd881508660d441a58355197110ce43a83610c463b341d386ff0ed6186430f8d7f073610cc4a685bb0ab6008c0f380d90569253610d8091048516ee1b08cd51a8a16f432584d90b760ad411785b48b7703242bccc7d13c910ce30f8d7f0736079411a82290e2e0ad42dd8073086215e421945bb99aa33d42188433089216ea40acd7f08a6025c123824503ca38c438b8431086609742bcc4491a89114e3118d4317662eec5ae8189126e25340a5890a81eb37fc311861f0c6e18cc3278d7f08a60e6c40a81ff0602110407a444d87a610c2220c35106960bf207ac5490a8e06b47788cd51dbe15e421a84310882113404a822f09e60ad407a8b7981a600aa43fc1ff012e091a40ac39b03fe0c041238e6103a9114e0d68dff15320e6c3ec861f0c6e35fc1cd8453012e38fc38b8eef04ba3bc466a85b58866112421844538c4635fc229801f0052155440a884b0f6e21fc0bb85cb0b860cc40a28b7888a7188c30f86370c9e35fc1cd871704ba3bbc2da84531de3035410d82b49ddf1c5c12e8d4488a703e42268453086903e60ea80f902ed3bb61cd83611d5e3bac76683a70dfe1dac77288718be6181c4384eeb85963b9a6ffca9910ea37fc753c5490a8a18147534ee389fa192a6ffc39b0cb219d45978ecd10ea37fc27684eb06c21f641d387170dfe09742dd876b0b7a191c2f985b10c853b6616785f090e3191c32485c309fa289a409ca5d0ba62a64438864d10263b642e54ead89fa2a22409ca5d1dc62974438864d0ba6175454c839b1d5a3b941b085f30c02204c2e18ab10c8e1f643ba855b0e0e212c774c37f074d204e40988150ab53ab6326839b05960c8c1518a991d593b9e10c83229dcb16c431f48718ba62a6443885cb0aee15bc321487187360fac2e985d510e23b8e2d686051dbf07fc7464edd941e0cc448c47d9902632bc74483770fb121c643a88710ab53b4e2d88d0887d70b3c30083ea95332a6476f8edd0b92171c7694edd9dba3b7c12a8e9d1da708747694edb8be6181c3248c9109fa26aa769c87507363b6c028863306ea0e6c769871706a6079417e4edb89da3b6a76fc375073637fc32c84ed195e21d476f85c70b921c5a76fcdff10ea0dd41cd84ed195e196412a8e9d1dbe) (ReplayFast.packedGroup 6 0xdb428086a70ed62e8a65ac3871d2d2e8e7328cb50c952d7e0a882d6943b052c28983171ba2072250cc07514b9276603380da9233180c2ad490b87920f0c24f487186ba09aa409c5d31d5509b61ae826c85e70bfc02582fc853f0ac415680711a3509a604080ec84cb141c23084ef094d01d6134807505b23c5c132877705e60244238829f17720b3e2358a82853f0e641508ede84cb3c5c1348075073206b428e877703ae07541678f1506ee099414f82a506ae35fc166817685e73c5c53c42659e2e2ecc5338a790662252203ac26900ea07b61c982191dbd01d603a8f1703da283c530836b1d9a170c74683a71d321bfc65c8a6a83db3c5c78c891906d6204c74c81ed13b2242c4f48ecd0662170c27e8dd883db204c74c8377035624641b580751e2e3c64134839b03520e1c53c83a70dfa1bfc63c876b10e2142c0df83a9015207b4124835705e628645c482650c96136427e8745129528661b583310b863b8c4a5481380ea3c5c753881314f1246678c8f1700ea0b6450c809119ce24644dc8a1d02822b6c5af8d4717453c661678f1784d232fe1b78cbe9e2b01d47874f1384b602ec3a44f1186fe0e822bac2650c8d15c62ba857106013c3e5118e8913513c3674b8a8a943b287448c4f0b88ea3c261e88cd68aef2cbc3198eae840f15dc2e5412b8256081c1804f0783d2079c156472986d6170c3948d359a6a191a782c2cb0c0a18041124f0388ea141c1e8849e82c705a40b1802a9dfb141c63f4d018a0e340276ec39d0ca53b3e00780da9b5b028c6d64657827e195a43fc50b06ee21fa75ac47d09e5339e76e8a188b770d741d3426984d20ddc0d585bb0a3a0e746578ef51c261c9a2ddc07519ce16ea35ac6b5032b01fc0ca47279d320ddc0d5850b1b1e1c9c69b8eb499cf198c6734eb59d9e38f22a3c3950a8d384e0d5850b194d04be3038509025d37d61cb8df48afb0bec2be82fe83db1b540f686ce99cf01d475a826906ee371a097c12f18fd1ade35b834480d708fc123806b19cd097e12f83568e4316bc121426984d226a2106c20f041a1c820b8c06f02e1382e331871084d3384c7058efc83db0b040f682689c17092c0598e0a9c2701d47094f01872237ee3318dfa9dff32641d34a1d8102287277ec0751445382e70586ab0dae1ca2746ce8d141d3a3e12a8e8e9df313fc77c42cf859e29e277dc4ff06be3be608381b29bab0dd41018dd487670e3c1d94ed589d602e4053407580ea3b541c88a789def0db464d4ed988f6186c3008ed89ddb02a47764ef583aa01bc6404ef386ea04ac05f81b89dab01d476a8375075e29e2350c36d0d42326a778c2f306ad3bbe6ad8d1e9ddb1ab47324ee1830a2bda76fc2cb1db7188c1914ed580ea0af453c4dc986da37226eac0410505371e1c883b28c9f14743274c75871a0af463a49a380860c0203ac39f00e91c463118e6880eb31c403a45478c5205b419244418a0e3752149c6e50db232040ea80c9027e0a4c1a1831283273b540bb40e18d7e17f203ac075073603841658c9f1cb213b4311805105460c8a070c07507362ef416780e11d9a38c437f819313460adc5d9419386c21c42070c39b051e14740eb81d5190205dc06984ab1afe188407082a5178a2e745d9830b0c26163c3b086c5042504d628e839d0a8d01d61ba82cf032607dc76d82cb0c460e5c6b78dc705f60c9419186070c0203c403a813502e6005c28c84410cbd3b6e07a82cf1c621bf437f8c7906c2372447c897f132a3a7c4b0419383ee06b416783750a3a0e740ea8caf1daa064c165862306ae35bc6e382fb1d5e0c8c12c86070c02167c2ad80170269064e1ba81f7059e0e7428e81d51daa32040378ec71c6205dc31081929dab0b3407882fa832714741ce81d5027e32040c98eae9c630cec1d3835f1345064e16786ff0326268c1af8dc8934723e4198899483271c0403f86ff059e0b641b080911b9236cc71888f913462f2c07f8195080a064a75dc3610c9118c6318865e9d67181c09483009d0f0dd474382fa9d5b18140ff8300953b2a743674e9381662c1a0f6c1ed05f9173e12885cf053128a6033806f03390b3e6c782ce8cab024c0d242cf9d260b2c167865506c2086473a8e67027e05847538383074e1bf437f8c790d4e07242898a289d4f26e4744896090270d841c188129d270b3c1b08e931d1a0dfc4094e93859e288a746ce8913293a0e0af83e70989398e09f8320976b138c2778460945328a44d64a6383d62a7a388c2b70e210b3e1ba82cf02423a02424ccb71cc90b3e16c80910caa398c1c182cf1ce6327c4ef846b08e22aa2167c37f073609541ba83611d9a21244ca884b14c606b42808bb508d632742e685d50ba60b3c3a5855b0b7a081414282a50ed9398e1b083a70dfe0b6404886551cc61c444d1846b08a22ee2388c76b0d4e1404732864b015216f43884e63856e195272cca9b193d37263b586a71936324464bc0ff1cb113d627a8c969b0b09641ab4d6f86ea081430282fc8cfb19f40764d4382ae361232ac6551a860b2c6fc839706c2194407a83a70dfa1bfc63c86d50ed635bc0d58377024237241ab82fb0be609240f6864909ea13640e080a91cc609a40e580cb13f1398e39489b89adf35bc7094d439b1e19546a14e1393f23a244bf4d6b9cc63aba6a1cec706c2204e6b583a68cab)))) (q (q (ReplayFast.packedGroup 6 0xe9c23586fd0dfe1c0c63c86a70d263a7c0e28c9b01da24bc09f80ff00f6066a02ac307014e3d2c03a836d04e220cc41b89cb1462294406583890122295c1d38c7d08d61bf437f87030a2631e43538693038a3cfc64d80ed01de015405580af02fe1a72138c36d014e085c07a83a70dfe3a9c398423f8c46197a10bcf4b14f1029e7878f4b00ea029c3ee898b12fe26741b08381074e1bf437f86d90dca1dac6f289ab042e265413882731d5e1734283851d073a06b43bb80c9053209241ab8dad0b45085e4ce897f00ea188c75785cd042e05646c383270192082c6ff4217873a25fc4ce836107020e9c37e86d91d5e173416083070dfe1dac370898b0fb61f5c28e8f2b0eee2f5c54e80c9049209446ff858f0ca632e42fc8610814f3c3c7a58075014e04d411f8a3114a229341b6838501220e9c52b86ff0e0611ac353876b0cf63cfc64d8cf5192202ac05785f3042e0b1c75785f58b9a1784176c5a70c7d0b1e2df85c1149a20dc41988390c9a09cc31b8a5f020612242fa820d186a176461b421786da01d45288a4d14620e141d386ff0ed633d42df85c10dfa1b6441b8833034e2cbc2e6821704921bc414a82c7058a0832139c39d035a32bc28e863301e60d5c6c2827304de3a5a079c5071b5a03cc21c84f284e3141c1c2851d073a06b45978e690b9a182c392813f1b0e032414c824906ae36b47148e56847f3c3c7a580a706ca069c03a8271047e0bb475785cd068a399464d80a9015602bc33c8ec7074e1bf437f876b19ea32442de85f305c61bc4124828b046e18fa33cceaf0b9a0d9409a81a7073a06b451f885910ba29841c282c30d421da43b886f10cf6092433c83570bd6008400d80db0ed91a86080836519ea32442e085bf0be617dc17482eb041a18fc11b8c1e868b1aac35386af0cf61bfc3ba8c910be60d1433cc63f0b4e16c453985e085db32dc1b280750c16193431982ed1cca326c05480ff0d4219e476382c306ca069c1d386fd0dfe1b94378876b0e4a092467a813f0b7a068411a828a8cf30e740d68caf10be19e453e46a1873a06b46578075109629ac33cc4a51ae20f646d68d850e2d0bb665b83650d4e1abc35686ff0eea09a467a82c30b7a0bb451f83459d8e0e9a176c1a7073a06b465780750d320e1442f8a7d068a09246738356847f14041b281a70a3a0e740d68f4b1e1e09843bb8ef503aa032409f87b31d5e17341078f251b7a3c741618927047e141c1c286fd0dfe1bc43b582491e2e1c4c1ab420f86ca1a9435486a70d5e1b6437186ff0eea08fc1348cf519223c540828c69058617e42fb86a105da28fc42c885d00660a5c2df8ba9041e19e23d9c13f06ca069c1ce81ad0c1618840bb80f706ae36146a8824904e62d045a642719e963c3c7348365034e01d410b824904e609641388b4d0d4e1ab437f826905860d141bf87b2969b32dc1b281a7193603fc7468ec7074e1bf437f86f10ed63c8a5a0c6a50d4e1ab437286ff04d20b0c39283450f670e1451f4269946e1a6453042179cd218641ce81ad0a3a0d5c79c82d6814f069c1ce81ad195e3c3c7a58075042e20e45188a5106da0e0404883a714ae1bf437f870308d61b64353876b0d263cfc67a80a90b7a188c75785cd05821bc4124828b045207e4193816302b210ec053892f019209a210bcf0f0c463abc10b81591b0e0c9c10f822104523bba10bc5011e1e3d2c1ce86231d5e1734183851d00ea1ddc06485cf1d4e1bfc11f8dbd0d5e1dd410b423f924e1a644a0421783aa3bd41b28cf5192216f42e082e905ce1ecc75b8d1f002208d411482371a722b445a18b4d15fa001c0748217047e2d223d9c277018634e45a045cf8a020d945eb8f4f1b7a249c4a087b30f6a0e0434c8dff0dfa1bfc2c786d90ed6173c67a8c910b8218462fb86109e9f0d9435286a70d5e1b6437f8775067633d46488a3f10b221742e085bf0bee0a5c2c786109e9b0f442384317865e0c5a7a5cf0f1e930dc415e83b4850f16f41434f4781860a0a7a2c5ef08fa0b5a7a1c32d14cd34ae78a8d2a9e830b4c19142ef85860bba2f8c2b704320e4c65d447f88fe17c2715c2c31c553cfe732898a9e7b14046bb4d639ac608f2715c32d1c553cee16a83569e7303dc0ea4f378bf613f40848cbc9e3b0d9478e8c9a9e4b0d9479289369e6b141c78bcc9b192203fc78b4f33821226aa798cea717b132de6a38cb71bc93cbe28d8d489aef0ccc6bb8dbc9e5b07e404982469e57262c4ce833311f13aae7538c8485830d0c1608eaa9e5307e406182869e4f0b441924f25820a326a791c2e319213c8620285910d0d29ce2358a72847f0fcc2384045847e01141224f1f965e0a943bb4631872e18c278ec105021e252a78dc5b104893c661cb86230d453c5e2f98c7e832b06543544f15865e0ccc5304ea786da3a9a771c2d11ce9381e15282be9b5b11e423b82d6854f0a9c6d64045808a381a755c3231b9f082c14a46778202042c33b46f98df21dd4323429d818602f40158cdb05a2054c6e7429b853a362214bc29b067e0a5a753c6a70ed6326c1748c909d2f18dc31987170b030f642c046e98dd21c92746c85f10b629f438b83d90c0609926f1c6030bfe204a6ecc2eb1921374630186429a8f0d9427f810f0365339e6a280f299730d9c3238de305dd03ce30c871705ae0f6407984a49747) (q (ReplayFast.packedGroup 6 0x24f237cc1af1e7512ee1bf84ba8dd3133c26b84d515091b8e1b481b4859b045416646db870639b234ec0cb19c517fe2ff852686371a7418d46d589de1394251434d869a0d1c17e46d18a521ac625b833a8d57028c1ab431b86362232350c35f03691a7626b84d311210b3623e82cc8cfb19f449e84cf14f519f626a84c9127d19e644084d5116515e61bb8a6305fe0bf40f285788cbb142c22c465b86c238ca316c1e50c59071e288867f038d121e1cb8320859b0b3424346419d5e0e7425e81d48c770dd475f462d83ce08f230fcb8904ce2f4a308c3970c5a3d022f6c5ed0c222c3c0718ae08c2303940738acc8bff1ac40e445ed96662bec0748ace8b9f144470681c88b830b2c65845a380c239722c0cbb91d8a2b622bdc377035632bc54f83568aef326419d44eb86c23bfc75d44bb866238ba1dac5270d62072a1d9c5110706383a18fc6fb0a510c6e26a88e2859f19f419d40198032360a00dc01b001e04ea0ecc5ff123103de0d680f703b10a1e1b686a70ed6399467a80a9050d05760ae8223064d09be2848e00804b0b04012855a802f005c5e3417186e60ed200bc31f07360acc137831b002e299c53c83611d9a0e9c37e8c791e1a279207bc2e106ad00860108170802f188c18f8e030cea37d400b826f126635041cb82a31dbe0c8c07b81eb06920b4c1d9815d09760ea40de8d2d0c8218f42d885af0af611c4167881317ba2fac57083fb10cd0ece2ea85d302e60ea400f800f1a2e04e42d78de30c750c7e00b82170637005c1b98dc684df09bc5e342f184961b42137c3b3073a147400b831b164a0bc40ea8f1f026a0de42758e1304dd047e05f811f037109be78f839d0a3a07543bb8b2f1cd209bc18f82e086370e7428e801706363bd40ea84eb073a1c44159817689d70de40d580f701e235440dc431b87660bc2170c31b05c10b1e1bf82c6876702bc00b431f9cd22cbc2cd851d073a3bd43bb837503ee3bba137c39d035a32bc6c28357063e1c5c13780930e410d560088ece8043008400d80d6804b345c01280d686a7008c06c4345886211c218fcb791cad0bc678f82be85c303dc157c5ed05ad0a4e78f83b685230e1c50e421d8a16047c10e428386f23a0213ecde5151109ee2848379017e39e213ac1051e6509c61b1826305ce0b6c37c4269869206fa10ec0c10375085e63882be841f0d8432541fb89d60d520e2c32f05e103ce36a86cf05c209aa057c373076501561998ecb1b79005e7878f4b00aa005c0e282b714f2299c10b8a18802f01d452e80551e1e3d2c05780f300ea005c15b8f431765005e1cd851d03aa05640fd80170fba1edc69c810506662d1a0fdc39b035a0adc6f88caf041d03ce03a8a51133a32dc53e885b10be267410e82b704aa1ddc07985d30c9a378c0fd855b1a3a0d2416a8b79049f07e47a341fb83f616bc2e4858081e70e6c28e81d510be216c1078a6114a20adc7578d7f197603cc4a0831f1a5604145a340f3841e14740d682b71d5e33642bb82af0c6e034c0798f2d19b635b4015420f856e0e6c10c85f10c460c8c6f882d30e12204a0e2c2b70736095410c8db70be2188c191832703d601bc1a982b70736095410c8db706460c9c1a482d300de204c68d81fb050502be7878e9b00a901ae6b884ef053901567a5807500d6262c4bf899d070201544b08e610d321bf437f8c790ed6357c0e2813f04e101560358f0f1e96015403a898b12fe267434c86ff0ed637944d5851d015e083c4ca8217865a2eca107cb251e562eca057c7770a3a0d1c13d827d1d6e0246052829c80d701d452e806b1e1e015410b80f506b202ba035c07514ba14741078b2501223c3c02a83591e9601ac76380af874e1bfc353876b1d4e2ecc13a80a79712376464d406b8a3a2c9409a885f10b629840538bb300d62e741858bc4814f32dc53e8a3f0a3a2c9453083850586216c42f885d10b204d43bb80c9034e0d2c1ac827504fa09a475785cd068a1b447328c9b049e02bc07f86a1034a1dc434980a6841f01541a383491e96168c1a3851d03aa04fc3bb80c91e1e0d647a58261041e3b1c71886ff0d4e1dac7928e651c5602ac05781df0a02326c67a8c911aee04042e085bf0bee249c3da820c841f075409f81a7147e29844a0850105860e146958dbd0d4a083c37882910525168e18387770192188c75783230b9a082c2d185cf1bfe0ccc49345a3947e0a5c2e78ea70db50a06753869080d70d2c326861f0c6e01ac0fd82811ad509a63268d451d2d024602a83470a3a19742e683591e9601d41348a3114a20e0404883a714ae1bfc381846b0ed619ec2f08c910b4e17cc321426980aa0d641a38f4b14f214740ea813f0cb6182c3888ec7058e09a479886fe858f0cb4374429d8a0e11847a6845e84e314646f2827080ab26a414e80551d790a7650c8217053a01541af8ec7058d0a7610b80551e1e168c4108cb7149218443118159035a0e746578eaf064e0c9410f835105a60a7414485c91a1d184649383331765168e1af8381058f0e9c37f8ea717650b06011801d01ad09ce010801b01b5029e03d809714e603b202acf4b00ea029c02a898b133a258473080f506c20e9c63e86fd0dfe14342898c790ed626b40e28de5027e09c64d5817f8c42352202ac0551e96029c03a836d04e2272c5188a51149a032c1c4809114ae) (ReplayFast.packedGroup 6 0xf0c1fe423384660f0c1e28bdb04ca01945f0840317bd08ce132806504660fdc1fc8c06846709941e2806517de10345f64065878a0fa40328bf90c72000c5fa8bf717da2f2c2f2840f15be08e45c682e707d901961f483f7181e0fa41fb83fb000618e45718c0b181a2f3c2c6823904662e445d3803f00ca0c2c6448da287d30f141e18be917b618e40018be517ce2f7c5e485e50b1a101456e82331742019418583e91af50ff65ed83fd17bd0fa6364872307d1116e0f081e30d9d0ed61c483b484cb099443a845b10c1122e1b7846185963712132c61b0a0215fc23083c30e5a1a9c3b5848b1dee39946488e5101fe02a42f985bd04ca21aa2bfc5270a1a1a6a230c57f08c2186c29d88610a020f2430a8c910ee61ab437d8ef701fe3c2443e869b0a4d18562bf85f310d6141c4854431878a0f0c2d88097086115fe230861b0a76140465b86150d36149c39686a70ed63bdc64884890afd118630d8501078e0f0c270850d0d46149c39686a70ed6399472880a90b7a1182351c61b0a7621d234dc3c50792143c725886e8a771a6c29d83c30a5a14bc5518ca68d370f0c5ee445b88de116a30dc61b10c11236354871d0919186e23283c3078a16c4217445b8a06116a30ac79500ea20e2245c6a70ed63bdc2458c908b2b17cc07f87d88a2f145c653457f87862f7a22dc3c70786387c22d85bd0ad302a44248e508a770f0c5f444b98b36356a1f6c56b007e1afc1f6408381c6020a242c05900661af2223c36b0b8613e432544118822301c5fd83ff17d910462088bfd08062faa208c41307fa2fba205c28f0e79102602c8031031602221fac70d17810ce619c82be809f013c72143e1882236aa02fc05f07c10fb624285690bf90fa6256858d0c290ed623680cb07690f7e1c185110cd50f3e1b585c30e410ed628884f907690cde37f87050d4e1dac37d813d19210cd61ce8dfa830b0e44351402d86ea32746c285d6800718dc001802d04662ec2016c637005a000c0c28335046230e42078aee866b18dc0168003030a25fc5754185985e08c461f40038c6e00b45f486370c6a26ac016833507e6103c1fb8003097a2bcc63082390ad2121442e803f1b461b0438783ce800718dc31a89ab005a0cd42078003030a08e457540038c6e18d44d5802d00060cd41fb840f18c231944998af8830b18dc31a89ab005a0cd41fb8485066e21745bf82e703090cde31b8635135600b419a8485081e0cdc173818515aa08ec5b943378c6e0fcc2ca83ed15d90cd61f98c5918ce0cd41fa8af718be00d442f84bd17060c244bf8cc7046e309a19ac23b1889000e1f9846508160f7c11c823b04661d3c25e84ab066a31142048c5b184624f45be86eb061201840c4869b0006331a19acc2f081230e2016c637088e00b419b833518710cde19b83fd07d228fc1198c3087d310ac20a8da515dd0cde61983358466369451f402d888e18dc0168c04830b062419a402d8c6e303c31b802d07fa2fe2016c4470c6a18dc376802d030a2b1c5648abd082a08e454641858c6e18d422386ed005a0fcc25e8a1d135616bc2ca842b07d22bdc613818503ca15fc241833505d20cdc5ab43e98c6e18d422386ed005a0fcc25e8a1d135616bc2ca8189097210545c781e50afe120c19a82e916aa0cde1f483c3066d12e621586370c6a111c376802d07e612f450e83c3135616bc2ca8aed03ca15fc241833505d22b4c1f483378c3612e44d6855a866b0c2419a86eb0a76321c19b46ed98ce319420a842b15f100b64d58637088e0fcc25e8a1d061216bc173856b085600b41ee84830a760cd40c48ee08a771bb43758753190e14ea50ecb81170610542158ad4935b10e424a402d805a013450e8cc6888f26b453583f3097a26ac31a8637088e2b2c54b8ac90312369455f8a6f151a08ec54d4a6f861200bc6638ac5046e2af2223c3f314d6111c53583f30b2a33ca4d6ca6b089618dc4d68da5163926b62258637163e26ac1f98a6b097a2c040c48a8f0c6a2c841848447005a013c6638b1a888f29bc2d786350b2a0f74223843f092a26b2537c4b91b7d29ae535823b0c6e2f1a535ca6b0c6e303c2028bf894d718dc5754a57966e355a51fca3f14ae317c2008c6294af101420a8c5c947f2bdc57a83fd15e5287650e8af7031e2b4a50ec19103162d5a1efc3df18ba31542048c5e94330b941738b5892ff103c622440b88162bc457b840915e9102e2058415081e315a205cc590816318a1fac3f515ee0fec62c43f587ee101457843df87be31641fa8c6287bf0f7c1fe897e90bb217461349ad98fe0fa2043c033010d0bc61c282f0935718dc5ec47558b221d524bfcc5707ee317249ecc4b18b6308c5be8c2f03120c2417383348a7717f429d8d9e8d7f1afc0fa493380da33e248cc45518d9238e2648e6e8a2b140c28a44e589de139424f48678a0e127a42fc3fb030a317c25e8b8290bb30941fb8c2290b30d6c2e18b60909705041c385ce86070dd40fb8302906f0e6428e877703aa05445bc483386c2170c6eb85ba904313ec45047dd9bca17ec6f447db86ca06ca3ebc70706751ede0198e368f6b06ac69b47b3870e3b0208bc1171ad9097612e8e9c8edb0ddc691403d807a397a23fc3651b310b5616a847e879701941e5473186c23772390c4f919951c4e3898a6f09aa24e2389c4d709a6))) (q (ReplayFast.packedGroup 6 0x740118099037a06640638aff160a2c445858061051a2c1c11d8b1284270afc11e41bf85ca06fa108c2e516b6063c333403b9786008c00a801d000e2c5c063857900762f5415f81e5172e2acc2ab854903d207ac1c983570b9606dc60a8b5105ca170c40041bf8fc6032c40b40d98dfa136439f403b835624f2003c0070076155c2a481e50b96187a003c03b000e1ffc06b83950fbe0b040658b2c81af079c0f58eda800f079401d8b8903ce2e7c2ab854903d60c1c14783931cea0c8c00386c719f607cc2e58bd2800f355c10982111796162c00384bd17a2109456d403b9016079c0f5830701ae0364191832105ba07940df80a9002a007401d8099097a1aa42e181e703ca2e545d58ae51aae1b2c19487b718110d4e5df80b384ce2e1a01dc3f3016602a40f3801d03ca008c3e5835307a201f4354842d04ce2e145938b8b0eb21714385803a885b079c00e81e500462e5459c8bab17c61d643858da086a70054013850b0e650b762ab85490b9506fe07280e30aae15242e581e7002a00740f281bf04ce2e1c5c28ad7171e017404c823b08522e4c5c8828d171506fe0f38015003a2b945df8bab17fe026411d805d08523044604828d17c5036605481e7002a00740f2838b072a0e4c16082bf047a3904764842d0131035e06b81e707ed035e0df80b303ce07ac73387b90f82035c06c819902c21f542898edb01b204fc1b187b903520df41c981c905821efc35980cb04961b3c16e8b2281b3079c0f5848681af02c40df80b30f82035c0f381eb1cce155c06c826706a62b9c1038ae486a7038c2ab854906a6172c59c4353803a0d4a06cc01d03ca008c06c40d783ca079c12181eb1cce05f400e802305ce2e1456b80e301d22c9c5c780d708420a3c5c68f21172106fe4a080a903ce07ac733817d016200740f28023060e331c0df80d995ae038c06c8b26837f079c0f5850b0ec606fc0cc8347064125060548df70a9215646b086090aae07945cb82670b96305249ec38b06e632ba18bc2c3062d24ce3ca877691c3119c470490b88da223a158c2b11e0e1e520cac1951ded21f672781c890eb0e0c226869c90df11a429445318a3a14c2282c6610a0921ae26785248f1b320477a878c8c5f143c404462b8c5e18ac2ad4861899e39ba42fc3611bae0e9a42ec0ff0d4e3bda428c4a31c8a127a424cc7918d521061ad8f3c8d6b0e0c35a81c890731a9c3b58ef7194a1922282c5050a6520de01980571caa35ea184c30d061230aa409cb7106162daa024c09d0092007a2a5cc81068e06fa112c54b059615342a182248bd3188c69f45b38b6616742ad44938bd2124c30440e798062cf40738ae8901313dc29247f38ed21dcc63c86ad03961a5e77b86971cc9007e00f8c828fc3007c41b4579803e15e231dc01f0c751f7600f8a628af7007c2bd41d9803e07620b1c01f02c51f3e00f8d428f93007c78247c7803e204a3ddc01f1bc51c9e00f87268f57007c6dc4795803e2de23c6c01f1cf51c5e00f8716844b007c1124627803e189a34fc01f0d3d1df600f8e248ea7007c66d474f803e337239ec01f1a31156e00f855a8057007c01541dd8b16015c2b1803303ba35ec39e8089065e36446d8473d8ac6354a0eec58b0ac635f2043c05703ba021a391c0e719dd1c3e27e87dc8d9b03c40cc80430d991bb61968f10810f015c04345399a9614e2375c2e7105111561c1835f09f611540da46d1866600a2144c46d0cd50a1600f8289050a027466f467d8cfa1b42308c01f0c22204a368ca7d14fe132c4a046c988da1b42360c46d0a511afe651872c8d7b0d8469d426586d23be2119c2bb0465007e132801f10e91aa65868b8d04ce2fc232cc3910cb1186e29085558e5a11ce3b58446879313f423981090fb90f1e1c185ba87630e041d343af9b6233c4109423386e60eba00fc3c7003e1474709406586c219a2014c6db18f638ca00fc6a90aaa08cc288801f0cc60f3c1e4861a803f1aa42aa823300ca00a400f88510f560e44159817310de0ec42678841196a31e4395852887630e44311832506920ec2354c46d0f19185627d835f07bd1556119854f89f20d841ef42338efa11b41198615079e31c43f0423384661eea1d8c6630aaa153c31186750762344c19343c5878a2cba351c3910cc637ba34dc4cf0286173a25bc4b707491a561ce82b28c3708cc3e346158a221fca253c507094d17fe1ca815919d10cf665e8775067a32122c6c36f1bc115fe1ce8e188a770b2c1cb8e708a630e7475b452f86c2376a296c3670d2a379228bccab0365139e6668528886311b4293406580ca10c443043f98e5a1dac6f243f7872e3b7a1f6c13f18d50f1631b8eae8787036c3bb406587da0f1420183f7078601945f043c587860fdc1e28bda87ef0fb41fb840d078a01945f743ed87da0fe411d8bba88df18cc597441189c20ea21fccc07078610441fc8bde88230f145f6431f863e1dca1fec51909e50fee1858a5687db0f0c1f683fb07ee101456e43fb878a2b7c1f683c3078a103c5ed43ed878a0f0c5ef8bed07f62b8a1f4c511070e17fa1e3c2330f9d099611982650a0a1f3a132c23304ca0f1c28b43c998e220221e3c1ab0f9211bc27684e70a6109961e283c3154e09941e383c500ca10421e3c3c7079214b429784f284cb09941e28bf907ee303a132c53b078a) (q (ReplayFast.packedGroup 6 0x15e40238c13178a08ec5748bd7013200cc02b80890d061a0467d8bad1b4630740f78b530eba107468a8bf683df011c6098bc517ae08ec574803300ae026404486850b321a0c67d82e503de07d413085350d0e0a3c19c40e9978a08ec574803300ae02640448681175a12ac3aa8cff17ed02660c88c0c808f011c58c8457010f177460b404781922ad40238ae9082e03a42ed8086808f162c2b180670c2a2fdc1ff8047181a025c5eb87151b262d9c5a980f10795011e023809917ae30342c587151b2617a230ac04700ce162c2b1841f01322f5c60684131b26168c2f4cb5303322d9a2bcc4151819103e2078c0c8aef101460643cd8ac208d41178bd717322ebc2d183cd16762d9c5a986cd0e850b4e30e82d3064911162d78dd0802706ac28c8475088a09ba007c013001e05da23fc36b0aee192a06cc3830b7603644194133826611fa2b6c5f30ed23aea1c6c3610899060e1af86fd0dfe31e43538c6b030606ca119c38d046515ae1ad86d087170e2c683405f87fe017a263c6610bd112de2e38ea8885b108c6c040f386c603ca138c26704e108360ef820c87db363c3d543d387261f22163c35b058d0d4e28e864085670e4433182b2869b12dc292432383d207ac1c88356847b0e6c1ab41db83d22aec0f5835703ca0dcc1b787bf05f6205a072c35f0706144430a83a701ca0f4a0dfc35f074e1bf437f8c790d4e06d426c84fb0ffa207c34e8792807b00f44124195820a06520b9c5f90bee1502099c6a70e5a218207cc623064500f607c84831bfa1f2c0f381eb106a10b401e872b0e5a31e4353876b18da12f407f85f3047a20bc099879f0db61f8c1ca8eda8267143c3bc81db02fa0d343f18383039631ac02d81470d2d00f62168483026606fc2f987d9007a12f2099c1e7002a009c07f813318da0d34352817f0fc631e44178383072e05ca0dfc42d06a61a9463c81bf047b08f423a8c7f0c521f8c27083ed09850d4e216848306be31b41a9803d8ef2079c0ed876918f200f40be834d02fe1f8c41783830a22072c635805b028e1fca01ec76918f21dd43cf8861105e08f43f1803d030231aa216c4fb06be208c1bf84eb074e24642f986ff0e0a03fc353876b0df60d4e79a81bf837e20ba185c4cd1cdd06fe73784cd1d1620a207cc7cb061620ac0138015027632dc07c81be869b079c0f58e66837f13ec0df87ad18da035c353838306fe1cb43fa884310c208f443b40f9996e079c0f5834d1d4e0cb4359872d108605fc73388770fea39bc2668c6b01f2218a1a6ccb706be079c0f5834d1c663c443fa8e6710850d361af81e5014e1bfa185cdfd0f9620d465b887a800f14041af83a7000e13aa146c3831065038675782a51b0d00f61af87070d5e38cc77b8799020a1f8a003c5f30dfe217418040038a92079c00a801d03d60794011828d02fa390431685b1000e0b6475983dd007a15e41a6830103320c8401f83090c6e26ac0018c21188e30fc2638c44807f005401180c70f861e0c7498802807b079c0f286390c6a30b46108c3d189230fc185856d007e1a2a003ce410b620794070800701fe0d4c31b803c86a710b431e40e18c722f1a003ce410b62079400386371356000c61086eb188d001e1468e410c5a079c5a28199064e0c240038782807b2e1c5e18bc517762d142b585e509120bac070803c81670d4c58a80b3160d17161618f368647079c0f58397064512f627c8eba890f0e0c1bf87e6875f1354404432b89f213aa0dfc1bf075e1eb20dfc1bf065620b2216c1e51356000c4148a1918410c26216830910262db2184c311061230a2216cc3b06122dc2212c36b0b86119c39043ef8a221a721e1c663076d0ebe3cf810f0f2d0cae08287d085f72e6c5ec821385ca084a053c6a70ed63a9c053400783ce07940038bc717662e745c386390c6e2f0c71c8bc485cf170c3ef42dd8b861ef2146c1e7002a00740f28d631c8108f60f381eb072a05b4314832a84270b9c3ec41bf820e04243e0417f82c212a20b9c51303ce07ac65a81c91cc6208a06bc3651aed00ee28c817e800f079c00a801d03d607940118307000e00ec2f981bf072e0c8406b82fd0af20c041b780c703322c0c58280990ad60fcc583823b057e2c4c147858b075d035e41581bf007617cc0038015004e079401182d90426025c14680c70a16035c0b98347084a04e41e88dba82e7079c0f586290645035e013801d037e084c04b823d02e60e5406b42c1803a008c1e1423d807607940f381eb064234bc1ca823c851b2c0c1738b08842707ac0f3803b037e005400e80991cce084c0f2823d858208f43f780cb103508f659682e7164d06fe01d800703ca079c11e824303d616c40df82bf04270e4c76d41bf83ce00540f581e500460c1c1c58323064218dc25e8ccf06e6031c5818b0516122c445668b0d05ce064452b403b83ce079406b838b0726084c16e8307000e00ec06b83470aa215240f38015003a15640118099037e0c9c0cf84a90c6a1d741f7828d05f6031c090860885f72c145848b11161a2bfc5898b0b081a1c520dfc2dd002a007404c817d060e001c06b839507260d1c2a881eb03ca06640b082fb07de06fc2128b0915fa2c3458182e514ad109600a80231af2031a0dfc2c103ce07945cf8b85165206fc5a142dd81ae0e2c1c985b1057e3902146c1e7002a) (ReplayFast.packedGroup 6 0xc11241cf80061e320e6c003050906fe0018610803f000c00f41b780061f820ccc00303b1058e0018162830f000c3e740f980060f4a078c0030f8d03a600187ba81cf000c39340e380060fb2068c0030f29031e00187168133000c313409780061a7a01fc0030ef900f600187528057000c3a740278006156a011c003005500763108eae802b16f442f4003802a00746388002802b00741e187cb109a00541af801d03ca0e9c37f8287003a000a00ac027003a03e400a837f007d005600e83c3002a008c40287c5007a031c749403d803a155c2a4801503ca008c3bf80c70b9602ca013c099007a025c00e837d002a07a40138385070e20643f482b1003a079c5e38b9d0c9a0c3c0004099803a0df4659409781f220ea01ec37d003a1f2c1cf85510a9215640f581e5050e2e1c54d86ff0c760cec109803c81131d1463d8c68810f140402a408588e61bfa041c37f106501e61b084f908da019e2e1874a80c70b3c14080ec80bf144443a405988da0f3a02bc4f91b863792029c4c90cd100961ba85c0803b007415b8053003a009402b80f90f9614046fe836103d20794160848710be0e9c0df85bd0dfe02a41458375014e00f2029cc71003b014c0d58025057e15242ab85cb0f1637f41cd8caf06b20074402885b0b8613e4236874b0b9a35fc42a850f079d007607c880b003a0dfc41e401d8b8606ac1cd8caf03d2008c00e80150af60d640f28b95155e0e9c42f86ff09f21dac41a864701e60bac1318b4f036e2c5202bc0251099014e3c587cb1d12202a012c02506e20dcc1b783ad0a92155c2e581e51832170c16e82fb1001009619185570a92009455882bd0b9500960d680530576070c1c8878b0aae15442a48559004a015c0658a91195d015e02b881f08da14441e782bd0ffd015e33281da80a70af4173404f89f2217a026c1d9007101263a98ce4807314243a78c7e806b080c3ee403381aa034c01581631dc500c618e831906ad00be02d809b01a10006018800117ce00bc609840d181900c60198ae9006a2fdc02c8030806b2f140008be700662ba401a802f1826303402485830b1616145d78c1b17ae0a8c03c819119a6335470e8e53167a014c01c83e0809300045f3802f182615846be8c0d00662ba40268b3d00e6013c02b8b19009236d202bcbc500662ba40178c131b4e34842058bae809f00045f3802f0eca304a026cc0d005e304c0008be70ac2354c0198ae9005e304c0008be700a60f84024c19117ad011e20881d480730fd43414033978a00bc609800117ce0f346064031805e304c0008d2717cd00be0188bd7005e08b45cc402180de0214010402f805e00cc341870d000236845f3403387fe2ebc0008be7005e00d4074402f8002103c5f34001805e304c000803195d208ec5e2402f80622e640008ae9042210a4601802f17ee00cc3a08bad00be2cf40238baf045e2f12019c0311732158c10883f3005e34cc5fb40318422000457480310066307424e8e2105f231c404b8136806708441f9802f17ee1624606803316ce14e4031403380022ba4019822b175d00ce0008ae9042200c40788199006630742af806907e600bc1e58bf680671274361402f80022ba4215841f039900060178b99000208b4609402f8002304c606802f17ee10746d28baf0b2e2d9c0c38033067233da019c0330072020c601403980620004609802f17ee36945d78057083a1d7460e8033181a1054044868319f6368c5eb402f805e2ebc00083ff182500be01880011826303420280330ae6013455b83e30b222d9c0178c030896109c224843f16320f7460b84950ace07cc13380390d7620dc242817d190e0c1c0718215167a0a3c0e78020805f00cc2c8806703de2cf2000c001010e2eba000c21107e600c45eb81dd178a2e640f2804f005e2c6413b8e21183a157c2d18b670092112c1f9807b01ce0264000404f8b1608441f980310d020ca46438747192a1a3c5b38c1d01e23884638804e805f00bc1f980e99c763032043cbc5010e2fdc6068bd70322101c1148b98810f084420d8c0301d2084420d8c03178a396c04342118b4e0736018875d0c7d03a62ed8c1a80632f5c0e68bf70062304c60680e915d210645e28b5304622e640ee8d9304222ebc2c2830718360a8c66942318062304c60680e915d210645e28b5304522ebc2c5846306521d1c2ae8c1704f2112460185db1a52306a0e6cb53181a03a457480311826106402c8bd71a9a1022074cc0d01d22e640e68bc50062304c5a9822f175e36545eb41cd8062304c201841317ee300c224842d182e176460d40e9846a2f12042c0db039a1aaa018c0311789019e2008722806300c411d8ae8806330340338b3d16a601ec018818d046e06945cc80831806039c20a808517ee10744464083967a014c2258b1901061a0c67d81f3082d021602980850d022eb468a8231175d019e5a980e900de019c039807116ce2ba45fb8baf00620b92074cc0d19fe03a45fb422d846e2f12074c0e9173208e4574822d175e2d4c0c68031080a1a22074cb5301d22ebc1ffc231178903a65e2823b15d20ffc5fb841d0e7210846018bd70af203a21ffcbc504762ba40f78c0308962c641ff85770072105e2248c1687ff06346064339978a08ec574803300de01cc5b38bf705cb0f8c60641ef978a011c609823b15d2))))) (q (q (q (ReplayFast.packedGroup 6 0x2c096803b02da00144278c69107d053e19182dc82230444096c2dd064600241b682dd09f6069c1e083bf0dea0b04352872b0ed203fc73285271922192c05484650639044600582630f51022e08887a900120b7438286fb10c221b429e853f05ba002438286fb10c214dc09684830dfe1a9c27d8dbd0ed632442fe87510116183c3108000825b044437f86a7000a00241b6812d10a63be43d3412d90d2044414087a882231bf4005839d00120b7427d81a707820efc37a850f1c3221b2005c22d0fe1001611b800905ba13ec0d383c1077e00146a7850f001639f4436400b85ba002427d83c1077e069c002814f1a9d00161598005045a1fe41c8851d03aa0ef433182e503090016004823702fa0b7427d81a70a7e002c00283c10a6e0efc28784c905821bcc3b98c910be6198c321863d13560ba40968110846f08dc15882dc846f0b7400484fb07820efc0d38d4f0a1e08da116c2dd0a22002427d81a707820efc1a0836d09be1bcc11686af0ee61cb4648813d10d10d0616e8511001213ec0d383c1077e1bcc3b983411bce0d4a1acc13f00750d0616e851106810d4e004836d06a600240d383bf07820b7427d85110de61dcc6e5435380120b7427d8511077e0f040d384df0d5e06d405486d5045a1cb429384651a150d0607f82c0863b17cc2de844085f707dc75942e78c0e3c0a03eccd500fa01cc6c3428185ba002426a8280858300240d383c1077e0b02142c35f0296144c43e426382b600ea073c21d017600ac0c382fa801337f4004887281c3182c0c240a189d211e409380d11901002600487cc811b028426a808c81431ebc2678878805702ec0608022802714240b5803f00560a12004c0e10026028400480e709aa133c159887881cf1ebc159808d89921ec2004c0a109f214fc29e82630f4e1ebc1b084c90f621884073879b0a220004307808d0011039e28c839d1c3a3bd43d1837f01ce1e84196852c84c713e426a84cf10a621e413187f71c3a21141bf883318e2203a131c4f907820efc0d4851107061bd413186fd0312196a050c4f901420dcc18e84cf05ce0acc33187f91572333c288822d108e1acc3a2431d86e60acc33187b1157202bc667850f045a1e6c3d186b31969028627c83c1077e0c741a987a70a3a0e7405081cf0f620de4287879d1066170c1a0873086a73a6427c84cf0a3a0e740e783790142215c4188811068f0ccc19ec5c308fd028628e80a10673188423a8329857612fa18ece99063a13e41e083bf067206a428886f5045a1bf435983290f4e1ec46358cb509621e8c311800086731e6c26787f88653133c42b88310666196a18ec03b027e13e442787f107061444131430d86c213e419e84bc85db1cb4397876b0cf63aec2f085f305d90ac63d484cf046d04b624b87570bf9004e0708013056213e41e083bf025a31c4407830d10f2143c22387690dea0d04419430d89f215fc14687f6825b13e41dd83c109a6132409688651b1e20c42fd8de50ede1c7424880ff0a5504b600982b10992134c27c853f0a7a15fc31080010c1e1d846b4812d029f14443f8412d86c205f41dd83c1077a0efc00487ed1b1e1f946f287690dea2a94550841f02590026005800907820efc0d483830dea098c37e814f061a0e92158c2b10afe0c7428882b30fd50c762bf84f907820efc15988530fd631c46c781a9100e209c37a836b0bf61da432442b18d4608c2009cce11cfe358415888070026215c3c3850f00b10ac6158831d0647143c436431d824613e418e832307a21e442668788864706f41ac83c1077e11b414485270682340a18ec3bb07820efc55084a50dea15b2118c8570992214a101c4f9051106ee1968202825b0eec1e081a90fca37942fd876f0e3a124407f81a48143146c74c84750a1206ac0968c7f075212840dd8603068e0f5c24981d5014200fa096c51b08ea046c096831d1c4e00fc01183e704610c7628d84750a1206ac0e9854b1aea00fa18cc5f30b190bae01f8f2e8477194c66440e18f9a0bac11d8dfd01c221cc18c87910fe231c42bf8e1d0f021dec3c285c30975038616e886d0c420c7407083230e0a1bec36043238d322072070c4f906c211b4294872d0e6a1dac383820f0b7a170c40683a706f203141bf8cad107e05b4070431d86321fc201cc16b0b3a066421d8038863314440d483bf078213e46a7430f824606f410e8d61069202ec08b818700460d1c17dca2903a10be61cc80d103a10bae16e850f07820efc27c8aab1a9d0b9e28e8373071e073a172c07d17f10b766fe887285833bdc2808c9285771ddc6d983528563004c6b04287807a008c1ed84a0850b0f5c711428187760f0427f8107091a3bea13cc2cb0a8d09de1658df8842b0f4410a85f31da213942de85691529099e2f9864b0b7a3b42131c1a907820efc26f86b9039108ee4278237856621b2118c51b098108be2f9876b097908b61df83c10dbd08961b68720842b141c3ec8c9101fe1dcc776875e842713546f2870f0ee61374108c6fb075d080e1b08ea31d7507ce1ae83a283df39dc26a84e683d712c42568b7483d311b470a41e796ea2dec2568b76809b01340f388f3021e250a0f3c10502122682026c9851252041c52a400380060132024c003009100e600180388067000c01941e5800616ca0eec0030c55076e001893283b3) (ReplayFast.packedGroup 6 0xfb200dc4c517e6006c03643ef898612fc0af8bf2879b147c23884f9026e0fbc5a4804d05da1002030c51f08e201841e684c483bb10ec01f8f2f0c4a0772201c469133e294c65b8a80811f023c0d044018a52135c269894487df1c4c1f7433988e22fea031c51b067211b428f847100c60ffe2bf871317f5018e28f847118e218843bb8eaf019236cc2bf846d026e2fac5a4804d17f6134c26b8405125a018c47b43f589123aea1f8c72d0e6a1c1c07343ef826e2d2c5fd846900990ca63108328862322746a388cc8127024c2f641af835e3ad2030cb63095600042628cd3174a01842c783110c261d843628d7a87bf18841ef4213842602f401143ed89a6135c48483b512450f8e28888b0847b095411e43e188da30121efc4c507bb3abc6d98d8687a70fbc51d43cd99d605fa1e5c4e31b350f0e1a88e84877f17242e3802684270efc01141098212084a1e0ce29096d077623a819903ba0f6443343bf8e7a1d22190c2d106410ef615b81f7011e38121c7c35b0dd906760af838e80db01b40ce43bb869e3bd439e43b98a360e6464081d502ca03421d6c4750a0e374a1d4c1a300da13121c7c15500450c7639e83568613012c14542c7865e1712160c5110cfe0fba108c4d5144904b61088704822f361c088cf1302c5039e1b08ea71c6502c61cc825506f2047c02382f901a2061c76a8c80808f05440898046809f0d940da402f8b7a2ed2008cdfd005e0e7c008402f951600bc53b88e709f20d8423683df13c500be01780b1036e239c53b804f043a0b02027c1b7023e013c1bf8a6500d705643118e02809f239c1b0804f06560e9c2de85f30dfe1c1435386fb134e1b0448c8e6501fe1224054806a81632a2c53b88e7061229dc4738361005e04441ce851d164a02c41d382c10dfe363c073876b088e0e3a058c381016104460888a77005e14746aa8b25027e31c4473831d12fa1f4c4c989890d320e0423682c70e060cac02785e50cf615942df8116823f0de408f411194ee00bc6aa8777025a04444d3430986c20c241d386fd18f2278c1f78a42863b0c741c08a42863b239c1b0832b009e24641d385f30b7a03fc37f87050d4e1bec73280a90d821224035c06b150d06f61068314822f0c742e885870bc1044608b811106fe39cc51a411186c20cac0278919074e17cc2de80ff02221bfa08bc3610d320e0437f832b009e24642f985bd01fe0442073c1bd024635841a4811701cd00460088a7711ce362c11982c0871f28946f28a0286a71cb4218413d8a22278a008ca77002204f20b6c66f06a504f647383910cc6005c668816d02790b966ac8e1a85bb16f414e4011805e0e3c19a86630a3a35543518185165e054425c8e571d6e194c2a285b700220a7409d852b07ba117205bc1f7048618e418040898bae3aba017c94705ca0b74051802f1442131c2e18088805f028c05b802e85cb028c172802e846f095415b8ea0811308dc42f84d913c6022453242e58cc23a6a11bc383046d02de3308f1f178d00be01782dd01460e7c15f80b6805f0b745218c71134e14041c0869910be13ac37f85bd0be61a9c3508ef7015203fc18182e4800b00140174173800a05ca1d2c0050d2d0e860028676841b00141064373800a19b2006c00500190d4e00286f6868300142a0433f800a19ca191c00507e10c7600287368633095c0b1430987060e044e142dd94ee028c33285030a6503ae0758e6484db10bc2d084348147028c54540f38ed6083c0798c8c83eb0d841c083a10dfe20cc2e1824b10b203ce26d80f28147028c4a340b186fe28d2051c8e708da0b7447380a300f313e4419833d00f2111c2e1833f06661dc43b986d70cf61bec13688710bc61b04058856303ea161426b8cfc8147028c6388a2085bb0b7453b42eb870a0c5a15cc0d11e25028e0518946829f1cb439a8ea70fad028e16e84f911ce053c0d6851d073a355477a80a3134e29dc15c817700aa296a0bbcbbd193e05da051c2dd029e269c53b80a30572239a051c7771aaa0e7428e84f9035a3adc0518019004a0b965218a5b0702035a16ec14f015e239c7a482c18572269a15ec0a905390ae67448a2081ef361407b827305ad0ac62328214850302a407f85f30b7a0c0a0a7ca8b11ce13e44f18511029d099e1988eb8846f0dfc4e7414f829e0e0c118c3610511053e0a78a76845b099c324405f86c2017a072c0e508a905c610a8a70829f2a2c0a781711b16144411688e682e3239c0a7823112be08dc15c817084633a246c589b6829f239c118814f18e205b20a7c14f0a2213e41da897d08da0db4293872b0e5a31e4353876b0e8a06cc6de8c91146a03fc18c8a2e846308c44af8237057a05c211bc663027908c67448f49136d08b602c8a2082db14441da805913ed053e1da8924827b11b427c813d136e14341b585c3077217343a5413d80b226da057c663015d04b67798df7013a061a088c6a71cca02a418140b78cc22f1a046c3810cd501f6353800506da140477b81b501de00dc05b400b8b4201f2004c1dd05d500160888869000a0a043d4800b0afe0022002c005109d022e18381350611002604681110116001400482dd09f6069c1e083bf06da053c6a786f504621a943958769192204f47748844811b053c004800b0222147416e84fb034e0f041df8d4f164a0232088c1110116)) (q (ReplayFast.packedGroup 6 0x6042e742618a220162127c2190485063e1c98d10831331a44e6418386be063c0c18e330d4a0624424418f98da0d7c0c1818f1c6509061bf85ba843711b418f84468303060435f407988da01e2109c3870509060e27d8182841f11b4470401b86ca006a102c2f71de1080e264862e83e3132c1e441e5802a00420eec3931dd507661c981d8814f0db405341c7870621f20e2c36d066d06be27d852281c706ac07141a1999a0eba0c8c735031b1c1c34c417f827e14ea0bcc51113a905be27c883282d70e042dd413186ba330a082c4f90a4d03ae76c8605004d035e0b58bf281870abc18e40b784aa093c12a8709043603c437c821280f705e45688adb031e2b8a00ac2b3002900862788020809b0efc1454049844605bc25440219e8a0d5a00dc2c3020a071200ac01511ba0084024801b08a20f82024c049002a008434a80dd009a2cfa010c01b004235fc76c80f106ea1c22036c3af199a39da030c0dd009a2cca010c0210093005446e402180361884024806d004211b403040218afe0b3474180dd00410186024806d0afe188403040498036012406b406d88da006c03684f90a32188476c801500f603740bf813f009a2cd40e389d709aa240a026c04d13a901ee638801b0a3238743bb839d1aaa04d406483550ca62cc40fb80b706023a1c03d85f30b7a03b4348876b0c8901b6236806d002a1c4c294872b18f20f4c4ea406d802a147c236847107fd005600a801b07362ef428c8ed91afe188407886050a3e01b42d6863f07de11c42b9856f09c63a52036c20504aa0dd42e4828b18e6030c1528213006a113c6e640158036188400a82cd0afe0374010815f0751008610981250ca9005600d86210a320dd400a84750092181c01d80351ae20c1408e806c802b188400d8c71004220840758015026105fe1e58e11098a130c0d783e707ca084c1df80c307aa2ed2098c3f300020b6413081f70b6218fc2f981311722301c2b181f10b5104c633c8ebb0ed21dd463c870718d6365c32d401598e2006c28c8021104238743bb839d1aaa0d543298b31020e07dc00a8e86820f0dfc1c088c481d7008428f831b11c20ce201ac475097e01dc6a44021804200d406bc01b0c0e11d41ba83ad1ae20c1408e86210a3200ec25f807700db1cf40118ce5036200c41fb40498a3606b430384751ae2141c4338305092a0f040ee4021803600d401083990a3611d43bb8bbd01a20ca41eb81308043006c01a82790a3606b4303847506ea098c01d86210eee0e7475784bf0b3a00843298d5b07860c0a01ac06d006a012400d80d71db20954072835f1afe03c410285c918e60a8c1d383f706fe273206bc6ff0d4e31b407f8ed91afe3734078406d806a0124072835f003601b41d883a713820dfc23689bb04ee07bc47e406d80921bfc3538c6d09f61c1437d80e5006a26fc23689e1070214a424484ea80c70dfc48e403580c6006c13c8375035a0e6412a8ec30eee35fc11e8bbd01aa034c15280f10dba00d40688c731baa15bc1204063803601243bb817f00c61cb439a86a70e0e31b4036810701ad018e00d877702fe018c075806c82ff1884757839d035a0dd40ad83df098a3a0c2ce80db005a356c04e83c306060bd468f40eb81ae135436040d78d322482036c6991481018e3bb80c90c423abc00d8ed9009213ec37f87030d4e1dac34986a118da02a407f806302b637340d08e1107be13141e5842303ca117a031c46d18da13ec2948063031a03b2031c3f51289012602487350e0e1cb43b5801b18e213e41ba8699041e25e42de81f71d1d012627c804908da31c4293851112b5012600d8c71009209e4310898f06fe13ac2f98ee4809331c40248469133d01260248528803731c403188a10036039c638806311a2228465b88e480c701b4031801b18e2039c4cc406d98e2018c0368a75196e2662036ca4f00c711b400d8c7100c601b406b80e5196e2784073cf030b2a3c2a06bc95b0a220d6c049c383040501b6031801b00da13ec04984751c5a098c02a89351e0617cc0dd409389f618843bb8eaf019217341ad8cb701d601543a580a9128a16f40ad8767098a38441e58bb50836117a036c063003631c427c851b035a1884757806d134a11d47818507097e0f0407483e50bad01b62fd810903760cac47a898f070201ac4bc4063803631c44c3835f01ca271c031806d0d221cb429486210eee3abc064869901da28b41d3833b03220aa41bf892b02fe292a036c4fb01ca271c353876b18da3aec2f98f0314b201b43108eaf0b9a0bb2036c529091212f2031c4fb0dfe1c14353876b0df631b42948ebb0be612247818a588037006c46e801b11c231c400d806310421444293872b18f231ac39a87070e5a1a9c03680e7114101b609f889906be31b471980ff0302067c443406398e2006c46888a1104222c465b88e508ea38b446a837f01ae098c4474049934a134c4cf401b88da006c28f806308ea11c455485190c4200ec25f859700ee2ff45f98d7f0c62300432f80dd069e17645ff8bb904fe141c3a4844300921d7a00dcc710806006a026c0cb1475006e28f8c7100c611c43108519009a018402885d507de006c27184ef08f611f40af83bf08be346c061821280c3147c23880dd00c205540af82130186024a026c51f08e22fec3108137079a2d242e6804d1afe) (q (ReplayFast.packedGroup 6 0x12061c4f9088e119c6e140ad8396028e02d80ef0365019608a81a4804b28b47808921000e047c4df802506ea0794267814300ca0e0c27c85ce80cb1444463897509f2019423680c3035d0096003811f137e028c15f8bbb099e135c008831b05ce03fc51c89f112ee009463640a3815a028c00a837503ca041c181869b10961cb41c18a3308c225d2061c4610e5902b628880ad0302030c096897a80cb14444258a330706019208fcc711d320afc0c98bba81ef052c1f440ad937a247c51e80ad0a220682061c3c712c502b648f89ef147a09944ba40a589f21af2051c4f7148100963578775088d001e00380251186028c057897101ee3a244f5405d835a047c1bc8047164a3bd476e83bb018606e41ab8eaf1ace35ca003c0ad004a234402e8007004a095c12c8d55027e39f4008851d073a147c3318185165e182c2cd846d0ca63adc2eb82db087a0a7428784f914b21324052852084b327f44c184fb08da377c1d54257804a001c3518a4e840b17bc16b40f786e2147478c86ef0cc6061428e839d016b06b4758825901ed017602e80ad9e92028e0128007149d017628e8025000e070c10280a3110e22e441088cd1132092c1b482b31e32198c0d388e711962cbc43083850b9a1cac39686cf0db21a9c16286e3015a02d402e40a3804a001c102851f014612ac12b427180b22592051c0a3056627f4744898284af24ac28f80a30a1e133c4c38e1713fd08160578a4e80c7002c6458eae804b0cd41028007004a0bec2bf801100c6266453a8dc90e5a080a102c335004a001c102421f843e036a102c57f040a0042117c8dd142611b41d5422988ce29b2017ce651ca202a4017419b9d12245a012cf0100490296395872d0e3e1a9c25a89a51c36287a012c51d073a001c0d687771aaa3adc052819b00220094102c50f03ed066e0d680151a02066a0fbc8dd00b2284a0cdc93b11ba284c0cd8a7483bf238c47241d3899223920e6c4c91c2d066e26a821a8257111c44a411d9426122c504400987b60f640044107820e133c26a8a46820f248c2648924817f095c3a440998c0e022e23c811d1ae1022627c84c9099a23dc11688f280bb0a5414c81df00b900b66aa81510eee15fc28e81ad0a160c3c29880a509e612042a685530c320222003c02d000e022c0f2850f0132230c27c8361070219a404684cd0992119463888cf11a6085444c40998a1e11b411784f906c219c4390852706fa0dfc2de872d145631c4353862302b209c419289711b0e0c9c1a483510d4201c405481cd04520a2a045c02d000e28b41c084f9106627fa003c08b0132018c05f810700c622840fb8006817f0d8427c81e50a1e11b41448527011a0dfc39689730d4e1dac6368c97097902e61bf84fb06be0a22045c0b909f239cc04588b7020e20ca045ce73073e0afc6c780b908da022c008850f0ce201641bf89ec811709dc0ad8621003a022c2e689ed0e9a25ca05cc39f057e0d841c084f9106602e4008850f051222f205cc27702b618840458a0881330dd40d68395059617fc6b78d850131018e0908df71c7a02fc05c84e1030e074c4ec819a805b04ac447812b08da081448d8279121a079401680630ce109e627c883300b20dfc287891d04f20042102c20503ca08be1c0846d0ce1081648a8085810a05aa0c9c4d5148104ae27c812b0326230c18c88b703ca0abc18188c50e5a08bc102431989f2147c4198447020e1dcc13c86fb0606028a0c9c4f907021a6441987050df60c0c0f288bc825711b418e812b03ca00541578e6b0e5a1cbc3b5867b097a17cc28e81931456188c2fa8124832708141ba81f7032504ae18e846d00f20e7c0d6851f13d6147418f83770256028c15789ed07ee049418c85c0825709e409789ed025627d218fc2bf0a3e258c5dc81ef13ea0c7c05184cf17750c7e0738470863b13e423683810d3213ac33887030be6004433d86210bea007218dc6071df90c662dc82210bad0abe287837f06c213e419882ae85e7135c43742ef86c60e2411f40038a3235fc31085d5006a000a16fc2c306c61bfc16f86e105dd0a1e283828685bf1bf437f86f10ed615d216dcd5b0a863302138c3970c46054e0a98f2684d70e0c2808832847f092c2e1823f05b609c46d442518b7a34f211fc6d305be34d413540fd869203f20ecc1991dc9033e6b384330c11017602e81d9019d009e179802682630d7409840f386c20cb40798dae841b09246e78d88824b0e5c11f4115822a049401141e386da0b0c08085f705d217e4367831304a208320f0c1e103c61bc2098cded1c9a04c217bc2b300210bce1c9821901323d0214dc36d1071084e196821281df03bc1d241cf86f2073a11ec1ab06f208f20c9c51d073a355477a819284ff198c3118dc10cea0a6c2dc82f6805b188c75783f70b3e0b2c0d68397005908161ba81ad072a0b2c6f082f305fa36146b78205013209fa0cac145065e0652181c50f10d50bde72b85d70b3e0e2a175c14505d5009612b802500310bd665a8a0685db133c36442af899e0d32142c35106960bfa13fc319093104e66928f27027107fe0ff809883b30c8c346418387121a6a0b3c6fd0b7504ae19884d50d910126314839303560ddc0ec82cb1db236740248617004e059c07c857d0256008c17e825b040906061af84fb0a220e0c0c18525069a) (ReplayFast.packedGroup 6 0x41e15981d311cd03be083896b01de041c27c81190a2214943958c7901ca04540088cb5023a1cb208cc0ef020e25ac07281150022132450f41158566284a083c26101df01944d980ef00ca3a244ae84c909a600444ac80999db2188404c8d7e81df01940b340998b5a03c2044c14b038d01961cc800100ee1ddc06980d5022a0c041428065047218fc321864d045608d4156406580ca1dda03bc60100ed019600080d301aa0192024ccb51269000602482d900a6000464f8e5909da0fdc151812480030b64029804918ea07942878085000231c427c80990112041c49880ef1115041e27c850f0462222407cc38d196902664818881120202e4476408580920b6402981e5099e02145568c9e810b012463882d900a6012415b8001009200540ba81e5099e0b640298c7506ea3314054808502862d92042c4f906061cb435380850d420abc4aa40859746255a024c085009204b2036c3cf12290126042809900da3a646c680ff009213e4083811910fe0ddc0d582d900a603e427c8511025e0c0c1d78a68825f1cac3968c790ed6111c50686db140d041e28f81070cfa212a07cc3930596185c07c818f05fa096c011822303fe341a04cc099027904b627c85111216149c396876b088e245204cc0490022133c04284f90606212c396876b088e00c4504404980da021416c8053025e012427c80991412144408fc05911a902660a0884b07d2135409640858002241c000806d023e363407f8e9909f20ddc0d582d900a605c403d80990e5a1c6c3b58447010a26dc4d882af091e26bc2f983930596077430b81ff05f905c600082d900a601244d984470eea1c1c0c489d4823f0b6465f805280db01b427c8f010002241c08f88f1051a23ba08fc91504d624ea036cf0100da047c0b8819112d225bc0bbc383071a1b6a0b8c4f905b2014c000807b030205c450b84cf109607b4503417189f2111c1e7877308ca1bec18181710a49047e16c805300023c04036807b09f2047c4db89b1055e07b44d7406d9e0205dc288806d032225a41b0838304ce0e34635817f12cd064622387750e0e0f1c4cc406d8a220604036819104ee28520c8c06d088e1dcc3568ef701fe0c6c53a4177800209dc4ad89b3088e1dcc4f086ad04c904f648a8001120e144402c888e823f111c1e784250ee6119437d83af0606279c4af821513b9041e1c185110282099c19886b506ba133c10840e3878e282204cc3af0606279a044c383070e24c203dc50f0279000616c8053000201ec04c81da80f7181c18240778c0a01dc0788b2e8003000416c805307320fac59780f10b5e147478f8d5501c6047a031c61701f1000616c8053000214743bb83f705520492000c2d900a61ddc28f80630c6e16c42d783c500020aec238820f055203c45e68bfb174a2fac76c86e907f5018e16c80530a3a038c03b8d5503ae05dc3bb80d30a3e041c152801d1d5e0044031800f003e3ab418080c7046a097403d85b51216022419c410785b2014c03b877701a614740eb80e31aaa0e6408f8191020e076c00f87dd06020bfc115834b055a193416a80f083230b64029851d01c6355408f8777048e09140fe82a907723abc03180c7032209720bbc399035a00540bb40778c0a180431980768323147c2da8471041e2ee208fcead1d22010c598410783fa268a044c4c911ee066c448400988ea06b428383fd0872002203bc0f11d5d018e03b806280630dbc01840539e02014a042c4471369016e22389ae80a702ec086800700b6021449d811f00a606a41c0850f014a132427c83610d320e342a786ff0e32072423286a70ed6116c051808880a70e0428788ed09f2014c1af8699020e023437f84cd08ca1dac1168904823f24ec74c8053014a13244a240538702143c27c890906c2014a042c08509f20644181408598e213e40c1830312ae1cb41b686a70ed606cc0da864b0502192202dc0bb0a1e04340038085023e016c1c08361074e1bf437f8c790ed609fc0d4871903920e041b083a70e0a1bec10186ff0d4e13e4419845b014623ba02dc50f0956147c47889030f4a244c27c8259084a016c1e78939056219f208fc4f90306095a042c08504f202141c4850f0532047c74c816f82de245a14cc913079e11b4445427989f2060a042c2791206021447d427989f2095e181872d0e6a1dac3838699088e26c205dc0bb0021071628885550a49059e458821b136502ee1598256815b0d7c288838102d6059c37f81c518f21a9c0568c6a811f070405d802b033a023a12bc257002105c628f893f0cfa135c0b84257821a001c12b8279070213e412c81e509f20a5641988bc84f313e40f282788517111c4a7427f91da328447d4279870220cc4d942778a3218841738475006a12fc67b8d0884af001c12b89d484b311b41604257802a06e628881f6819b05e402c405b89f60e2428885cf1c6a149402d80cd0e5a1dac650807c835f11b445841a188da22ca0c9c35d10e904b623688e4821b009451640f78a2207a2012cf01004903be23680f6806314ec78c83f704fe13b40184025804a001c07789bf021a28ea08fc4c9014904360f2838306c2144427c8d3b09920bec14488c8820f0d8427c866882070e0c0b740ef800e26fc51d838309f220cc4f9400589f60e0c288872b0e5a31e43538c6b039631b4350810d0206)))) (q (q (ReplayFast.packedGroup 6 0x20a072c2711131038e288842481c3149c070872c8107020c005809382f207da041c36101c6020c28880928107020c05640e3810622f2070c76b13fe379450f40838206020a066c3f90405020e00580cd0356020c070851913c209bc01d8d0107b610ec0ce40e1801622c403d8058813f0e6c3118ee681070094005848309ee271c07085fb013e06ec4e6862101050386012800b138e015e0d7807b00ae004204fc02513c2271c2fd809f09d5036623282150451033e6f28990819b033406c8a13001605e406740d99332033606680d901ca0e0c27d829481b3002c4d98e89116103360668096819f07a446e40cd914211b42a740c385861adc65a40a38362028a02dc62300b502b600589b281130cb4044409f870226fa04bc00b12b5020e0b08e0280b705741c981530045010602080e91d5d002e005805b0a3e06b428e839d1dea35540a880a308ee13bc33180b9088a025c329829c8017016c28e839d0106098c00540839ac2011c329404181d211ba005c05b00160104232820f07a209b41e286351c8e3b42020c00b00b601047578465073a083c16d81fb08a50106757839d01d2020c107403d976a335a005c00b013e00941bd8d55073a06b4170864e8017027c005802506f60e7428e805b0a3e355428381ad02ae054417080a30c2e0d5c277825b007a061c1ed84a50c6a081c14e845900820d1204fc01100b6009428f80c31d5e0dec1ce81ad05b60afc6b3809f019a361c056827306aa0b5c6988327053a088421c81d8819b05645af409f86ae097c04f829c81873abc02d80e90177019c0db40ad87ba11c46208c4309662dba051c50709e610ec14340a189de0b72045c46d11a1020e1e885071d16028424f4067824e0f6c2524063899a030a02dc05b005b00b4023c21d008e054415c8186808f0e6417c81d50226011c27480fc80b7018c012805b0a1e02b4008405b80b6018c00380670116020c50a896d0cc613ec5ec8ea706a5022e45f88a311be0d8c0d3865111ae0b0c045406780c60094056806300b6004450f8067134a13ec6378a4080cf228c464816b0e0a1bec0ef406380c6016c05c8a1500ce028c00840b98cc60a4a051c50f0107016c02c88e480c7009404180630eed020e008850f00b601ac04180a303d202e450540a380b225b2041c821117e020c46b40639cfa018a02dc05b004a028c056c15b0c4200741ef80cf1dc9028e02d80679cfa1ddc012806386f60e740358d7f0c420a9c010876680b70e7428e805b00ce004428782030e561cb438f86a71a8e018c0564067873a147405181d5002204fc03382028147266402dc0a309ee004428784c904061cb4353805b1a8e0d7c70b8007004a01ac4fd837f0511016e00882030e5a1dac02d801104061cd438380bb071e01ac4c740bb8022080c39a8707004a25942dd837f00d62602051c39d0a3a009447382030e561cb438f86a701460c44031c1d5027e018a051c8e704061cd4383872d0d4e02ec0038d47014502ee47382030e6a1c1c396876b0d4e009405d8d471172090403588ca8177379444c40ad804a004446681cd13f9028e44a816b112d022e32888d70eee032433183b7165e3c7c2e682f1119101a6236861a80cf1cac38f806381c212d202dcde5000d015e264805680630dac033402589f200c416c805b0176001c01280631e0201a426480a305b2016c05d8069099a3c0401280630062001c00081290c0e022c74589d28147275c045c381106501a678082d900b6009403180310176143c00385250e6a1c1c0b589d480c700c416c805b0176143c0038025114a3c044d88381046100c6000806909ea022c01880a305b20004034812100b602ec255806305b202ec01283891066132412c88de80c7181c3b6806281471a8c034c4f905b2016c05d808b0992133478080310a1e00940008069014604a4295889f00be265a051c99b11460d8443a406985b200040be8069014604a40cf852b027e036446d40a391be1e3c056408b85b2016c05d850f0a4a1cb4239803185b2016c01283890176143c255808b0a76188c09f85cf0392133463c86fd006234140838ed31421022e16c805b004a0e2405d850f00023c0405184cd019a04a430380e306c221d404540e39d162842066c4c90956041c07c8a0a81470e2428785cf0a4a052c39a818d140d022e29588ba80d30b9440a40658132253a02dc00100ca016c1d68eb30c0e04a40cf8c8f00d208e40458d090c4605ea04cc0591125023e63c81a90396078405140638a22018c08280110e561cd463c8707196a038c0088cb50a22047c08a40639d16083a02dc0cd00ca026400080ef09f2018c09080eb011e0044287805b04060684293405b8e5a1cd43b587070b760dfc02d40eb914a26bc236837f0ce203ac4db40cd80ca026465f89b1019a22b204cc119020604641c1851109f20294118809880c704841bb81ab05960e4c0318de0811f03bc0478000823332fc0dc408f859a04841bb887f0a16023a083ca150992285a077c0ef020e22f208ac2f5142d026645f84c909a6239c04c88ba800b0e0c1b68511035214941d985cf0e5a1a9c22d80050145041e032810701de22c2075ced90c4235fc2ea85d301e203ac2b8863e820f041c27c81c4820f019407788b1020e03bc450410781de041c1358a750992134c536809914ed) (q (ReplayFast.packedGroup 6 0x1cd43b587070c92192c1c785f30b7a0184027800b019a002428f895d00ba2552030c00b019a147c45988ab00bb019c01c805a8077143c27c835b07060a2428784f900ba002445040158a1e13e41ad8061035e0054293814f0075018628784f906b60e0c144850f09f2228402ec3f10a4e083c15881de80b323b4440804f89f211b401ec14f0a4d00ee0368950802b033428788b3114e224c056846508ce085445740138092004c0f2800b1226222c1308902802701244ea801306ce13e428780490162237423685270e421cac39685bd18f232d449d836709f21dac32485f30d4e141c00480490a3e002c033803900b600544c6403980c6027404840318e5a16f435380158536013c27782bc80270124004850f00d2275427c851f06ce23742368061076a149c39084710e5a16f41f986a70079002663880150a3a004c0d580b500620ccc084803905da002201cc079143d00c600a851d035600c428480590022188423a8d01007600747148039097d01662878031002a01746388013016a13e41ad846d00b20a24046837f121a02fc4884031802a017463880b5019e004400e85cd122a13e42368030819f143c0668059122d02d6638801500ba147400981ab111e0ccc05a80cf0013004423a8d0108760022067c013002a0174063888e816b13e419e80b4817f010428f8623016e33b407883d91dae02fa063c4f906661ac41814015802a004c1ad8c71001613e406380cf01ce06bc199833b0dfe1c143b586fb0c920bcc73585f313b63c0c00840cf91020d1c45240c78016004c28880830183242c2a7408386b60ccc2b581c706b2004200ac083002a004c27c80b901ce0424199833d136902e627c835b0a220e0c14484f9106602d60058883021222fa041c01100260334638808301ce22cc03c89b48107002c2b5838302dd01b61c08288802706ac036851d0106188400e80b51a0200ec21d8d5d0026035a05ac06d0092017453a81091275020e05a80490022143c03682d90172010404181f6817f010407080c1017e046c0ed40bf894e3a2c27784710cb9020e28e81ab050608f413d811b01a2045c04182370886219a05cc0490022143c0fb804900da004428780b50a3e031446e846d09f20d9c29387210e5a16f43b5829d0c9210e42f980e107b2031c75785d70b2618fa05ac0110163012403dc0cd14e901761ce851d05b2002c058805c80db0124638809280d3012403484f9019a275c12c8a3c80d3033446f403d92ea28e427d87db009e0f4407f80a9007901963648892801306b428c8d010012139466b80ff0be60c32024c0491b1601b428e802500ca012428f8663056602bc3778b2f002213e404580f10a1e01ec0728527016a3a240f7872d044a280435385bd008201a205ac00b017901ee012806511a101b603282b300f601b4012805913fd01b6012808b11720f8c1e74065809202e4032406987b2399405480e080cb01241c880df009208cc034817d0092198c15980cf002201ec0ba813316d2050c03240698092362c00582b300f6242c03640538be208640df404985ee01240348007017e13e41c8851d047605f402984cf02660c0c39586e5043602d47a48962816b0e4428e823b0cc61c440c2860b0dde0bac05a8966817f01a4003851d009205f402983910cc60acc0578711030a1bbc00880bf0c1604cc44d8385028a0c5c373876b025602d61b880b480d33d2402482b30022143c26784f901d601a44d984f9099e143c03483b513e503ae45884f903060c0c2aa88b6816b147405a40c3870a078a024cf49009202bc07b800b11ea3a2444740498cc60acc005802501ce03ac07b824b00920dac4a38df3018624aa024c00b004a24ac07380eb01ee012416d80ee81ef002c48a40ef8352170c1778c52809303ac15986590cea182c02440eb80162482024c00b11ea0d9407389470092030c359834304963a9c148891081870e24061893481cf002c48340e3953206da070c4e50539033e1c886750c460edc66782a318ed030e0d480c2817f23144428897099e065205ec025125502de28e81248147014c00388fe800b1cb43538c6d0e5631e4635876b07060d7c28884fb014632440028489011d00161c184fb01460012056c38109f6149c051c3650e5a3aac39a40a18a3211d401d815502be028c14340998e5a1cd43b58707071e033a04bc10d146102160be808480a70b64029408381f60812031c0bd017d015e1c281bc805f0aa405b400b8016020c04b805700c6286c1e8851109f600bc1588526805f141c39686a70ed600ba041c08305ee015c04b84fb0a3e0c2c396876b0d4e141c1b68e650c960a6c05480a08017002c03189b2812f018c04180571cfe25aa017c02f0535018e056806300ae025c2888098815b018c1308057010639fc450409780c6025c07b80630a2223841e7409780c6144404180571cfe025c0718062812f016444f406380ae018c04b80990a1e039c008409985620f3a04bc08300ae39fc04b40638106015c73f800b05ee143c04c81e900c622ba02bc0ad00ae287a056c057015a144427b8025117a11b407040ad815a015e04186a300ae002c47289e10a2207a44d2405781d6015c130802511a232dc4504057804a002c04180f901de020c00582b300ad03e64498cb7115103be4a981e90a1e0acc4e440eb8d46) (ReplayFast.packedGroup 6 0x387403c8137006e2d1a01fc1650b4a00943da8c71005600fc70387630086160478d847080bb021405e82b3011631c402e4033804a037401982171655022e033808b0706032c1d3408b811e022c04c4079818201e2065c6ff0ed6014205ec09500dd026e031850109d502563308514810b0acc0104081810200ea02ac37f0702028c02a809680f301e4196808480fb0e0442f40778a0e14041b686a70ed60a6c0da8e5109de0942023c663002d00ee6fe8046806f02f403b8085021e0252006c5010a260e0c0d4836101960e9c066885f09d61bf437f85bf18f2078435381c91cca05240a3809b006e003403e833f06e600ec12984370d9e1b7c2f382e3059100e601c80da80df016401240699aaa01bc3bb406780d201ec1af806680d30d6c1b28068806700cc01e40df80b2013a05ec0bd009d03662d581f90485008e0b18321004501567058063004a0164027802100d6140402a806481af170c04440c186620ccc05140a5996e01dc16380a4815b02b4060809081a30d7c28b83b0819f07ac62740cd86c238fa065c383089a1c62063ce490345030605482c7012d02fe00b80248117022c02c8cb70119000600080f4817b000413a40bb80023b3205cc0011d8d02d600089f8816300044e240ad8002249a054c001146d0296000899481470004526409d8002298204cc00113d10256000894a8127000453e409180022922047c00112c1023600089ca8117000445a408980022812042c001125d020e0008a5e80f700045284079800224da03bc00111f101d60008a0e80e700044dc406d8002289a034c0011339019e000898a80cb00044a44053856e014c6f8870880c700044d44061847218fa02fc0731915016e282800114f21414638802d0022028402d8001005a00442bf89e4802f000400b405d807a016e0308051800209f452e404780022a0a016cd8f0a0a000452e802d0466016c0108063000200b414780471d9a31c402e87fb13a226e4161832d071e170c296805f0dfa1c0c07989e90be617e42fb86e50cf6093409184a50eb63a2c1ec84e908ee277c078846b00a2177c2f1860b0b0a1c9418a8341029a1cea031c05b0042000446c837f065a0b0c01680470a1622d40a5839b18e223042e1885903e614b407985f30dfa23ac1248c790dca048c3d98313094a128c064820b07b211dc07882b480b700b410e850b00b6027c789809d04d1018600087750e0e0f1c511405f86ce0e8c29784db05bd0176000835b0a260224533402d8a0a0004016804f00ea009202cc00100e9013e0008a5c80630004544402d805a00c2024c00114cd00f600089e4806300f401880490a0a0004091839f06ce03d44e28ce11ac226e415f80a90496170c394813105d22a4c11f4049806200f42828001073e0d9c16c80f513d227142fd84fd0a5e31c44dc82bf047e170c5618e09158100f62828001148a00c4282851306ce21d4012403b8a2621d2019c00101962912018c5050d460082017c0011489009600088e88043000453c4015843216c4121894d012a058c77180228027034c789400b8066044470140099d1611c2003c159064d001635383650fb6116c1d04001800e00140128001001200140008007004a09541ba839b077a0adc654829f1a3600bc155400980ee038a002c0090026002c004801509f2004c00381e50a1e022c293872d0e5e1a9c34980050042133c6aa87770192034c1b08721055e16f401d86c901da062c0d98031130100ee4658031856e3ca40b14021801224ac009800903ca001c04580050ce20dfc0358a4a800b001400489c6800b07942878009002a13e40098007051e0e0c34d836105122264002808b0a4d0056009800918e2002e00580bd11a201e44ff40039afe174c0d58d010876000a009c0090092293a003c009000e004c04289c7002602140104013801204340098007002a028c00581e50a1e0e0427c8361035e19aa00ac009021a004c02f8009021a004c00a802118e220840f2851107020d8434c838d014a1bf437f8cb503921324353813f011e14ec44d402180260024086805f11a1005628880250016243c0c9888680270124004800713aa00240868049076a2372004c013002a00ec0048049002605f401887771aaa0e740d6801505b200f400881e5003a38740b2837b054e00841ab85eb009e141c428404f866613e4084833d12d900f600980c7002900c600a8013006200ee27d80548063004c00a8333001200c40f2833b0dfe1dac1458511010602e2018c3330ad6133c03240158092004c00a8777019213e401d813303ca08ba00ac049002600ec09981e50125004e00a80310026242c3bb80c909f200f402c83ab009e143c0f2891480b300c444740158062005201ec031009224ea018c0130062016427d800b03ca143c066804f11ca00f4158820e80b30174035800b03ca13e42878009114211b429380590131017600581e5019a13e41ad850f0012147c02e88a108da0a24390808d06fe16f44b980390c4605643bb821f064d0176451806d12f500c602480310075016602080ba80630d9c27c805900160794287851f0a0e036439080310a4d0166005807b03c900ee02480091331005600488f48027004c00a81e50016030407340158026002428780151216153c02c40158a1e13e41ad8009002a00ec0d785270e5a))) (q (ReplayFast.packedGroup 5 0x2400a8000803305f401d8333000e023200bc0090001003e0048001001e355200ac0070091003e001800702fa003c00c801f0eed003604482c700d9002633180be80030004012805900b601940018011004205dc04683610666000c0144001804a0164033800100c6000c008802101760e9c37e86ff18f21a9c3b580371a8e00344f08ef7192203fc2f9800900ed00361098e890019002e05880a9000f147478c80070002194405f80b70c9a17542e9809f0016009a003c777000e000428e8395039e001c00083551d32194428e839500420afc092803d08660b6c104865301662ecc19980888027018c42080de800f001c00e851d002e08643118125013e06fc005c34905a2380c0b485af0a16002c009802b0402070400a8d65049d005e003803106f2005c037801d072a00f40018011016e188c2e68035005e0ccc04180970d3213f41c086fd10be1b6401c402f802e01bc00e803d0006004401a80b70b9a188c003803106f20e5419d86fd0db200bc041809709fa0e0442f8039841a0a0c06285bd061204e2017c01700de007401e8003002200d419d80b70b9a188c0038031072a06b437e86d906f207c40488283018a0e0409c820d0096010c0178d0d009900d604981f100f500c603780170042007401e803106660afc5d940318106035c04b84fd00f900be11080d8803b0e540ac81d11c3a005c037805b02b200bc00880d501a6056400e822705422edc5ae84af177500760ac80c7003900be1aa82730276067a00bc0af000f018c0188025196e037a000c021004a018c001801100de005c311805d072e0c1c744800d00021ddc7578159000e032402f85cd0b3e0b4c1058071005e0e0402a80b5196e0efc01c8090805f018c280835f074e13ac37e86ff0db21a9c14b8ef7012e0ba401a400180c614041af8001005e02341d384eb01a21bfc2f980ff034a0184053401780ba01ac001830700c6009400880171d120034029807280bb018c0328021004a021c06f4023804602040cb403f807e037c012403f814a00c201ecdfd00c900ee03c809d065e01ea01bc08d196a028a016c02d002100d60f38035189a12cc6284035895e033a014c011005200f2019c46b0075008e268803a803b0e540114003812a02f428c8621010a00dc6a48475003a00d4283800310a217cc019803708ea141c05e86210a32352401a800310a203a46bf40338002026a001c01d056600dc28c8003006500d60508036803b00dc28c862108ea12fc01a801d17e606b47848475097e167401a803f0332126c714403f9dca2fca01bc05d073a00741598e190eee3554034803f017a01741ce8e19010a) (q (ReplayFast.packedGroup 3 0x1bf4372837f0586069c6488e511d12140477b8e6503c21b3c2fb85f90b7e042c08080ab00160534002833f02e6094c30680568017042c2fc85f705860d7c1bf81a70d9e1c94061860d02d9002600481c3002d00260048021001e002402c80030022006419d86ff0ed6002c000800d00823a2c19d870100fe020401980230cae0b3a006c05900a1002e001801100b2002400c833b0e0201fc00a802301be1bfc370800f02fa000400381350016004c141800d057e16c405680451d15004e0be8063007e3a9400d400d8002001c09a8283057e16c40228e8b03ea0032005c0b90016004c0fa828300e900560018011028a) (ReplayFast.packedGroup 1 0x18deb0001000e2818001804a011c0108059009e0e7c00080070092000c004803d005a018c008835f065a3c4437f876b0d4e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21573 : (runProg 6 (evenMask 217) (s21573,get4 s21573 0) p21573).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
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
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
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
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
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
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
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
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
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
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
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
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6185 := (m.poolC false [9, 23] [12] 0 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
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
  have Z6329 := (m.poolC false [15, 53] [12] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6473 := (m.poolC false [23, 53] [12] 0 0 (by decide))
  have Z6481 := (m.poolC false [23, 57] [12] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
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
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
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
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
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
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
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
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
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
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  intro h16 h24 h39 h56 h62 h64 h72 h80 h84 h92 h102 h103 h108 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s21573 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4318,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u84 Z925 84),Z5436,(R u84 Z925 84),(R u84 Z925 84)⟩,⟨Z1825,(R (R Z7464 u16 16) u80 80),Z1825,Z1825⟩,(R u124 Z2976 124)⟩,⟨⟨Z159,(R Z4734 u72 72),Z159,Z159⟩,⟨Z1139,(R (R Z5761 u39 39) u103 103),Z1139,Z1139⟩,Z2133,Z3351⟩,⟨⟨Z465,Z4925,Z465,Z465⟩,⟨(R Z1357 u92 92),(R Z6931 u64 64),(R Z1357 u92 92),(R Z1357 u92 92)⟩,(R u62 (R u45 Z2339 45) 62),Z3616⟩,⟨⟨Z568,Z5115,Z568,Z568⟩,⟨(R u29 Z1555 29),(R Z7376 u64 64),(R u29 Z1555 29),(R u29 Z1555 29)⟩,Z2574,(R Z3991 u72 72)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4404,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z971 84),(R (R Z5482 u39 39) u103 103),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1850,(R (R Z7511 u24 24) u64 64),Z1850,Z1850⟩,(R u127 (R u124 Z3031 124) 127)⟩,⟨⟨(R u65 Z227 65),(R (R (R Z4760 u39 39) u72 72) u103 103),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1180,(R (R Z6309 u16 16) u80 80),Z1180,Z1180⟩,(R Z2184 u108 108),Z3433⟩,⟨⟨Z497,(R (R Z4971 u39 39) u103 103),Z497,Z497⟩,⟨(R Z1407 u92 92),(R Z7035 u64 64),(R Z1407 u92 92),(R Z1407 u92 92)⟩,(R Z2456 u64 64),Z3733⟩,⟨⟨(R (R Z615 u92 92) u108 108),Z5150,(R (R Z615 u92 92) u108 108),(R (R Z615 u92 92) u108 108)⟩,⟨(R (R Z1627 u16 16) u24 24),(R (R Z7413 u16 16) u80 80),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,(R u113 Z2615 113),Z4071⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4484 u39 39) u103 103),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z1038 84),(R (R Z5559 u39 39) u103 103),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨(R u102 Z1953 102),(R Z7652 u24 24),(R u102 Z1953 102),(R u102 Z1953 102)⟩,(R u124 (R (R Z3103 u92 92) u108 108) 124)⟩,⟨⟨(R u102 Z291 102),(R Z4808 u72 72),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1254,(R Z6473 u24 24),Z1254,Z1254⟩,(R Z2237 u108 108),Z3495⟩,⟨⟨Z518,Z5007,Z518,Z518⟩,⟨(R u29 Z1475 29),(R (R Z7188 u16 16) u80 80),(R u29 Z1475 29),(R u29 Z1475 29)⟩,(R u49 Z2505 49),Z3793⟩,⟨⟨Z722,Z5228,Z722,Z722⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z7430 u16 16) u24 24) u80 80),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u62 (R u56 Z2745 56) 62),Z4138⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4560 u39 39) u103 103),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1095,Z5658,Z1095,Z1095⟩,⟨(R u102 Z1975 102),(R Z7795 u64 64),(R u102 Z1975 102),(R u102 Z1975 102)⟩,(R u127 (R u124 Z3296 124) 127)⟩,⟨⟨(R Z352 u103 103),(R (R (R Z4860 u39 39) u72 72) u103 103),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1316,(R (R Z6785 u16 16) u80 80),Z1316,Z1316⟩,(R u109 Z2313 109),Z3564⟩,⟨⟨Z548,Z5068,Z548,Z548⟩,⟨(R u62 (R u29 Z1504 29) 62),(R (R Z7298 u16 16) u80 80),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,(R u49 Z2525 49),Z3857⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5285 u39 39) u103 103),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1788 u39 39),(R (R Z7447 u16 16) u80 80),(R Z1788 u39 39),(R Z1788 u39 39)⟩,(R (R u56 (R Z2865 u24 24) 56) u64 64),Z4196⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4328,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z934,(R (R Z5446 u39 39) u103 103),Z934,Z934⟩,⟨Z1829,(R (R (R Z7469 u16 16) u80 80) u108 108),Z1829,Z1829⟩,(R Z2997 u126 126)⟩,⟨⟨(R Z165 u20 20),(R Z4739 u72 72),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1145,(R (R Z5818 u39 39) u103 103),Z1145,Z1145⟩,Z2152,Z3359⟩,⟨⟨Z475,Z4930,Z475,Z475⟩,⟨Z1368,(R (R (R Z6935 u16 16) u80 80) u92 92),Z1368,Z1368⟩,(R u109 Z2362 109),Z3620⟩,⟨⟨Z575,Z5121,Z575,Z575⟩,⟨(R u29 Z1567 29),(R (R (R Z7400 u16 16) u80 80) u92 92),(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u49 Z2578 49),(R Z4011 u72 72)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4430,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z1016 84),Z5494,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1857,(R (R Z7567 u24 24) u92 92),Z1857,Z1857⟩,(R u124 Z3035 124)⟩,⟨⟨Z247,(R Z4771 u72 72),Z247,Z247⟩,⟨Z1193,(R (R Z6318 u16 16) u80 80),Z1193,Z1193⟩,(R Z2188 u108 108),Z3454⟩,⟨⟨Z501,Z4981,Z501,Z501⟩,⟨(R Z1411 u92 92),(R (R Z7069 u16 16) u80 80),(R Z1411 u92 92),(R Z1411 u92 92)⟩,(R (R Z2460 u16 16) u64 64),Z3756⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z5167 u39 39) u103 103),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R Z7417 u16 16) u80 80),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,(R (R Z2652 u20 20) u60 60),(R (R Z4091 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4494,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1042,Z5567,Z1042,Z1042⟩,⟨(R u102 Z1962 102),(R (R Z7687 u24 24) u64 64),(R u102 Z1962 102),(R u102 Z1962 102)⟩,(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩,⟨⟨Z300,(R Z4819 u72 72),Z300,Z300⟩,⟨Z1278,(R (R Z6650 u64 64) u108 108),Z1278,Z1278⟩,Z2243,Z3503⟩,⟨⟨Z530,(R (R Z5031 u39 39) u103 103),Z530,Z530⟩,⟨(R u93 Z1485 93),(R (R Z7194 u16 16) u80 80),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u113 Z2510 113),Z3823⟩,⟨⟨(R Z747 u16 16),Z5241,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z7434 u16 16) u80 80) u92 92),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u102 Z2779 102),Z4152⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4623 u39 39) u103 103),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1116 u24 24),Z5687,(R Z1116 u24 24),(R Z1116 u24 24)⟩,Z2048,Z3319⟩,⟨⟨Z366,(R (R (R Z4878 u39 39) u72 72) u103 103),Z366,Z366⟩,⟨Z1323,(R (R Z6791 u16 16) u80 80),Z1323,Z1323⟩,(R u109 Z2318 109),Z3575⟩,⟨⟨Z555,Z5091,Z555,Z555⟩,⟨(R u29 Z1508 29),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u49 Z2530 49),Z3873⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5293,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1812 u103 103),(R (R (R Z7452 u16 16) u64 64) u80 80),(R Z1812 u103 103),(R Z1812 u103 103)⟩,(R u113 Z2927 113),Z4210⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4347,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z957 u20 20),Z5454,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1834,(R (R Z7474 u16 16) u80 80),Z1834,Z1834⟩,(R (R Z3021 u60 60) u63 63)⟩,⟨⟨(R u84 Z177 84),(R Z4744 u72 72),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1161,(R (R Z6110 u16 16) u80 80),Z1161,Z1161⟩,Z2161,Z3393⟩,⟨⟨Z483,Z4954,Z483,Z483⟩,⟨Z1380,(R (R (R Z6939 u16 16) u80 80) u108 108),Z1380,Z1380⟩,(R u45 Z2386 45),Z3641⟩,⟨⟨Z585,Z5131,Z585,Z585⟩,⟨(R u127 (R u93 Z1583 93) 127),(R (R (R Z7404 u16 16) u80 80) u108 108),(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,(R u49 Z2591 49),(R Z4027 u72 72)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4447,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z1022 84),Z5516,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R Z1868 u108 108),(R Z7604 u64 64),(R Z1868 u108 108),(R Z1868 u108 108)⟩,(R u127 Z3044 127)⟩,⟨⟨Z259,(R (R (R Z4776 u39 39) u72 72) u103 103),Z259,Z259⟩,⟨Z1198,(R (R Z6330 u16 16) u80 80),Z1198,Z1198⟩,Z2199,Z3460⟩,⟨⟨Z505,Z4991,Z505,Z505⟩,⟨Z1419,(R (R Z7073 u16 16) u80 80),Z1419,Z1419⟩,(R (R Z2483 u80 80) u108 108),Z3762⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5211,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1654 u92 92),(R (R (R Z7422 u16 16) u64 64) u80 80),(R Z1654 u92 92),(R Z1654 u92 92)⟩,(R u124 (R u84 Z2674 84) 124),Z4099⟩⟩,⟨⟨⟨Z88,(R (R Z4524 u39 39) u103 103),Z88,Z88⟩,⟨(R u29 Z1057 29),Z5603,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u102 Z1966 102),(R (R Z7716 u92 92) u108 108),(R u102 Z1966 102),(R u102 Z1966 102)⟩,(R u127 Z3244 127)⟩,⟨⟨(R Z323 u39 39),(R (R (R Z4830 u39 39) u72 72) u103 103),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u93 Z1292 93),(R (R Z6749 u16 16) u80 80),(R u93 Z1292 93),(R u93 Z1292 93)⟩,Z2251,Z3524⟩,⟨⟨Z539,Z5059,Z539,Z539⟩,⟨(R u93 Z1493 93),(R (R Z7199 u16 16) u80 80),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u113 Z2514 113),Z3842⟩,⟨⟨(R Z771 u80 80),Z5253,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u102 Z1749 102),(R (R (R Z7438 u16 16) u80 80) u92 92),(R u102 Z1749 102),(R u102 Z1749 102)⟩,(R u56 Z2794 56),Z4162⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4630 u39 39) u103 103),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1124,Z5711,Z1124,Z1124⟩,(R (R (R Z2081 u72 72) u103 103) u120 120),Z3324⟩,⟨⟨(R u65 Z434 65),Z4910,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1330,(R Z6847 u64 64),Z1330,Z1330⟩,(R u109 Z2324 109),Z3589⟩,⟨⟨Z559,Z5102,Z559,Z559⟩,⟨(R u93 Z1528 93),(R Z7341 u24 24),(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u113 Z2550 113),Z3877⟩,⟨⟨(R Z905 u20 20),Z5421,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R Z1817 u103 103),(R (R Z7456 u16 16) u80 80),(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R Z2942 u125 125),(R (R Z4223 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4378,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u84 Z967 84),Z5459,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1838,(R (R (R Z7482 u16 16) u64 64) u80 80),Z1838,Z1838⟩,(R u127 (R u124 Z3026 124) 127)⟩,⟨⟨(R Z189 u72 72),(R Z4755 u72 72),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R Z1172 u24 24),(R (R Z6298 u16 16) u80 80),(R Z1172 u24 24),(R Z1172 u24 24)⟩,Z2180,Z3418⟩,⟨⟨Z491,Z4961,Z491,Z491⟩,⟨Z1400,(R (R Z6944 u16 16) u80 80),Z1400,Z1400⟩,(R u127 (R u109 Z2420 109) 127),Z3665⟩,⟨⟨Z593,(R (R Z5140 u39 39) u103 103),Z593,Z593⟩,⟨(R u93 Z1593 93),(R (R Z7409 u16 16) u80 80),(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u113 Z2605 113),Z4054⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4452,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z1031 84),Z5532,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R u109 (R u102 Z1905 102) 109),(R (R Z7617 u64 64) u108 108),(R u109 (R u102 Z1905 102) 109),(R u109 (R u102 Z1905 102) 109)⟩,(R u124 Z3089 124)⟩,⟨⟨Z281,(R Z4800 u72 72),Z281,Z281⟩,⟨Z1229,(R (R (R Z6345 u16 16) u64 64) u80 80),Z1229,Z1229⟩,Z2232,Z3467⟩,⟨⟨Z509,Z5002,Z509,Z509⟩,⟨(R (R Z1439 u20 20) u60 60),(R (R Z7077 u16 16) u80 80),(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,(R u49 Z2494 49),Z3769⟩,⟨⟨(R Z718 u80 80),Z5217,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R (R Z1658 u80 80) u92 92),(R (R (R Z7426 u16 16) u24 24) u80 80),(R (R Z1658 u80 80) u92 92),(R (R Z1658 u80 80) u92 92)⟩,(R u113 Z2720 113),Z4122⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4533,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u93 Z1077 93),(R (R Z5625 u39 39) u103 103),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u102 Z1971 102),(R (R Z7753 u64 64) u108 108),(R u102 Z1971 102),(R u102 Z1971 102)⟩,(R u127 (R Z3259 u125 125) 127)⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R Z4844 u72 72),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1307,(R (R (R Z6781 u16 16) u24 24) u80 80),Z1307,Z1307⟩,(R u45 Z2297 45),Z3536⟩,⟨⟨Z544,Z5063,Z544,Z544⟩,⟨Z1500,(R Z7291 u64 64),Z1500,Z1500⟩,(R u113 Z2519 113),Z3850⟩,⟨⟨Z776,Z5263,Z776,Z776⟩,⟨(R u102 Z1755 102),(R (R (R (R Z7443 u16 16) u64 64) u80 80) u92 92),(R u102 Z1755 102),(R u102 Z1755 102)⟩,(R u56 Z2841 56),Z4170⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4651,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1134,(R (R Z5727 u39 39) u103 103),Z1134,Z1134⟩,(R u109 Z2116 109),Z3328⟩,⟨⟨(R u65 Z447 65),Z4916,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1353,(R Z6882 u64 64),Z1353,Z1353⟩,(R u62 (R u45 Z2332 45) 62),Z3596⟩,⟨⟨Z563,(R (R Z5107 u39 39) u103 103),Z563,Z563⟩,⟨(R u93 Z1534 93),(R Z7348 u92 92),(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R u113 Z2554 113),Z3923⟩,⟨⟨(R u84 Z921 84),Z5426,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1821,(R (R (R Z7460 u16 16) u64 64) u80 80),Z1821,Z1821⟩,(R u62 Z2964 62),Z4231⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4322,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z926,Z5437,Z926,Z926⟩,⟨Z1826,(R (R Z7466 u16 16) u80 80),Z1826,Z1826⟩,(R u124 Z2986 124)⟩,⟨⟨(R Z162 u20 20),(R Z4736 u72 72),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1142,(R (R Z5763 u39 39) u103 103),Z1142,Z1142⟩,Z2136,Z3352⟩,⟨⟨Z466,Z4926,Z466,Z466⟩,⟨Z1358,(R (R Z6932 u16 16) u80 80),Z1358,Z1358⟩,(R u109 (R u102 Z2357 102) 109),Z3617⟩,⟨⟨Z569,Z5116,Z569,Z569⟩,⟨(R u29 Z1556 29),(R (R Z7382 u64 64) u108 108),(R u29 Z1556 29),(R u29 Z1556 29)⟩,Z2575,(R Z4002 u72 72)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4422,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z979,(R (R Z5483 u39 39) u103 103),Z979,Z979⟩,⟨Z1851,(R Z7530 u64 64),Z1851,Z1851⟩,(R u127 (R u124 Z3032 124) 127)⟩,⟨⟨(R u65 Z232 65),(R Z4761 u72 72),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1181,(R (R Z6310 u16 16) u80 80),Z1181,Z1181⟩,(R Z2185 u108 108),Z3434⟩,⟨⟨Z498,Z4972,Z498,Z498⟩,⟨(R Z1408 u92 92),(R (R Z7038 u16 16) u80 80),(R Z1408 u92 92),(R Z1408 u92 92)⟩,(R Z2457 u16 16),Z3735⟩,⟨⟨(R (R (R Z616 u80 80) u92 92) u108 108),Z5152,(R (R (R Z616 u80 80) u92 92) u108 108),(R (R (R Z616 u80 80) u92 92) u108 108)⟩,⟨(R (R Z1628 u24 24) u64 64),(R (R Z7414 u16 16) u80 80),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,(R u113 Z2616 113),Z4075⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4486,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R u84 Z1039 84) u92 92),(R (R Z5560 u39 39) u103 103),(R (R u84 Z1039 84) u92 92),(R (R u84 Z1039 84) u92 92)⟩,⟨(R u102 Z1956 102),(R Z7665 u24 24),(R u102 Z1956 102),(R u102 Z1956 102)⟩,(R u124 (R (R Z3104 u92 92) u108 108) 124)⟩,⟨⟨(R u102 Z292 102),(R Z4813 u72 72),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u29 Z1255 29),(R Z6481 u24 24),(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R Z2238 u108 108),Z3496⟩,⟨⟨Z519,Z5014,Z519,Z519⟩,⟨(R u29 Z1477 29),(R (R Z7189 u16 16) u80 80),(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u113 Z2506 113),Z3794⟩,⟨⟨Z724,Z5229,Z724,Z724⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z7431 u16 16) u24 24) u80 80),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u62 (R u56 Z2749 56) 62),Z4142⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4562,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1101,Z5667,Z1101,Z1101⟩,⟨(R u102 Z1976 102),(R (R Z7802 u64 64) u108 108),(R u102 Z1976 102),(R u102 Z1976 102)⟩,(R u127 (R u124 Z3297 124) 127)⟩,⟨⟨Z354,(R Z4861 u72 72),Z354,Z354⟩,⟨Z1317,(R (R (R Z6786 u16 16) u80 80) u108 108),Z1317,Z1317⟩,(R u109 Z2314 109),Z3566⟩,⟨⟨Z550,Z5088,Z550,Z550⟩,⟨(R u29 Z1505 29),(R (R Z7299 u16 16) u80 80),(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u49 Z2526 49),Z3861⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5286 u39 39) u103 103),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1789,(R (R Z7448 u16 16) u80 80),Z1789,Z1789⟩,(R (R u56 (R Z2866 u24 24) 56) u64 64),Z4202⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4338 u39 39) u103 103),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z936,Z5447,Z936,Z936⟩,⟨Z1831,(R (R (R Z7471 u16 16) u80 80) u108 108),Z1831,Z1831⟩,Z2999⟩,⟨⟨(R Z166 u20 20),(R Z4740 u72 72),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1146,(R (R Z5823 u39 39) u103 103),Z1146,Z1146⟩,Z2156,Z3372⟩,⟨⟨Z476,Z4932,Z476,Z476⟩,⟨Z1369,(R (R Z6936 u16 16) u80 80),Z1369,Z1369⟩,(R u109 (R u102 Z2364 102) 109),Z3632⟩,⟨⟨Z579,Z5122,Z579,Z579⟩,⟨(R u93 Z1580 93),(R (R Z7401 u16 16) u80 80),(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u49 Z2579 49),(R (R (R Z4018 u39 39) u72 72) u103 103)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4438 u39 39) u103 103),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z1018 84),Z5509,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1860,(R Z7576 u24 24),Z1860,Z1860⟩,(R u127 Z3037 127)⟩,⟨⟨Z249,(R Z4772 u72 72),Z249,Z249⟩,⟨Z1195,(R (R (R Z6321 u16 16) u80 80) u108 108),Z1195,Z1195⟩,Z2189,Z3455⟩,⟨⟨Z502,(R (R Z4983 u39 39) u103 103),Z502,Z502⟩,⟨Z1412,(R (R (R Z7070 u16 16) u24 24) u80 80),Z1412,Z1412⟩,(R (R Z2461 u16 16) u64 64),Z3758⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5173,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R Z7418 u16 16) u80 80),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,(R u124 (R u84 Z2663 84) 124),(R (R Z4092 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4496,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u29 Z1044 29),(R (R Z5590 u39 39) u103 103),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u102 Z1963 102),(R (R Z7696 u64 64) u92 92),(R u102 Z1963 102),(R u102 Z1963 102)⟩,(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩,⟨⟨Z308,(R Z4826 u72 72),Z308,Z308⟩,⟨(R u93 Z1281 93),(R Z6706 u64 64),(R u93 Z1281 93),(R u93 Z1281 93)⟩,Z2246,Z3505⟩,⟨⟨Z531,Z5037,Z531,Z531⟩,⟨(R u93 Z1486 93),(R (R (R Z7195 u16 16) u80 80) u108 108),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u113 Z2511 113),Z3827⟩,⟨⟨(R Z748 u16 16),Z5242,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1735 u38 38),(R (R (R Z7435 u16 16) u80 80) u92 92),(R Z1735 u38 38),(R Z1735 u38 38)⟩,(R (R Z2782 u120 120) u126 126),(R (R Z4158 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4624 u39 39) u103 103),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1117 u24 24),Z5688,(R Z1117 u24 24),(R Z1117 u24 24)⟩,(R u56 Z2049 56),Z3320⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R Z4884 u72 72),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1327,(R (R (R Z6792 u16 16) u64 64) u80 80),Z1327,Z1327⟩,(R u109 Z2319 109),Z3581⟩,⟨⟨Z556,(R (R Z5094 u39 39) u103 103),Z556,Z556⟩,⟨(R u62 (R u29 Z1509 29) 62),(R Z7320 u24 24),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,(R u49 Z2531 49),Z3874⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5418,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1813 u103 103),(R (R Z7453 u16 16) u80 80),(R Z1813 u103 103),(R Z1813 u103 103)⟩,(R u113 Z2928 113),Z4211⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4350,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z958 u20 20),(R (R Z5456 u39 39) u103 103),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1835,(R (R Z7477 u16 16) u80 80),Z1835,Z1835⟩,(R (R Z3022 u60 60) u63 63)⟩,⟨⟨(R u84 Z181 84),(R Z4751 u72 72),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R Z1169 u24 24),(R Z6185 u24 24),(R Z1169 u24 24),(R Z1169 u24 24)⟩,Z2170,Z3395⟩,⟨⟨Z486,Z4955,Z486,Z486⟩,⟨Z1381,(R (R Z6940 u16 16) u80 80),Z1381,Z1381⟩,(R u45 Z2395 45),Z3642⟩,⟨⟨(R Z586 u16 16),Z5132,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u93 Z1590 93),(R (R Z7405 u16 16) u80 80),(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u113 Z2602 113),(R Z4030 u72 72)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4449,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z1025 84),Z5521,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R Z1869 u108 108),(R Z7611 u64 64),(R Z1869 u108 108),(R Z1869 u108 108)⟩,(R u124 Z3079 124)⟩,⟨⟨Z261,(R Z4777 u72 72),Z261,Z261⟩,⟨Z1199,(R (R Z6338 u16 16) u80 80),Z1199,Z1199⟩,Z2209,Z3462⟩,⟨⟨Z506,Z4992,Z506,Z506⟩,⟨Z1425,(R (R Z7074 u16 16) u80 80),Z1425,Z1425⟩,(R (R Z2484 u80 80) u108 108),Z3763⟩,⟨⟨(R Z694 u16 16),(R (R Z5214 u39 39) u103 103),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R (R Z1655 u80 80) u92 92),(R (R (R (R Z7423 u16 16) u24 24) u80 80) u92 92),(R (R Z1655 u80 80) u92 92),(R (R Z1655 u80 80) u92 92)⟩,(R u113 Z2708 113),Z4101⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4527,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1065,(R (R Z5609 u39 39) u103 103),Z1065,Z1065⟩,⟨(R u102 Z1967 102),(R (R Z7726 u64 64) u92 92),(R u102 Z1967 102),(R u102 Z1967 102)⟩,(R u127 Z3246 127)⟩,⟨⟨Z340,(R Z4831 u72 72),Z340,Z340⟩,⟨(R u93 Z1293 93),(R Z6763 u64 64),(R u93 Z1293 93),(R u93 Z1293 93)⟩,Z2253,Z3527⟩,⟨⟨Z541,Z5060,Z541,Z541⟩,⟨(R u93 Z1494 93),(R (R Z7200 u16 16) u80 80),(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u113 Z2515 113),Z3843⟩,⟨⟨(R Z772 u80 80),Z5258,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u102 Z1750 102),(R (R (R Z7439 u16 16) u80 80) u92 92),(R u102 Z1750 102),(R u102 Z1750 102)⟩,(R u127 Z2828 127),Z4165⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4631 u39 39) u103 103),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1125,Z5712,Z1125,Z1125⟩,(R u45 Z2084 45),Z3325⟩,⟨⟨(R u65 Z440 65),Z4911,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1341,(R Z6855 u64 64),Z1341,Z1341⟩,(R (R u109 Z2328 109) u125 125),Z3591⟩,⟨⟨Z560,Z5103,Z560,Z560⟩,⟨(R u93 Z1529 93),(R (R Z7342 u24 24) u64 64),(R u93 Z1529 93),(R u93 Z1529 93)⟩,(R u113 Z2551 113),Z3878⟩,⟨⟨(R Z906 u20 20),(R (R Z5423 u39 39) u103 103),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1818,(R (R Z7457 u16 16) u80 80),Z1818,Z1818⟩,Z2946,(R (R Z4224 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4390 u39 39) u103 103),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z968 84),(R (R Z5465 u39 39) u103 103),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1845,(R (R Z7484 u16 16) u80 80),Z1845,Z1845⟩,(R u124 Z3028 124)⟩,⟨⟨(R u1 Z195 1),(R Z4756 u72 72),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1173 u24 24),(R (R (R Z6302 u16 16) u24 24) u80 80),(R Z1173 u24 24),(R Z1173 u24 24)⟩,Z2181,Z3422⟩,⟨⟨Z492,Z4966,Z492,Z492⟩,⟨Z1402,(R Z6958 u64 64),Z1402,Z1402⟩,(R u109 Z2421 109),Z3708⟩,⟨⟨(R (R Z612 u80 80) u92 92),Z5141,(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨(R u127 (R u93 Z1594 93) 127),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,(R u113 Z2612 113),Z4055⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4470,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z1034 84),(R (R Z5534 u39 39) u103 103),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨(R u109 (R u102 Z1906 102) 109),(R (R Z7641 u24 24) u92 92),(R u109 (R u102 Z1906 102) 109),(R u109 (R u102 Z1906 102) 109)⟩,(R u124 (R Z3100 u92 92) 124)⟩,⟨⟨(R u102 Z282 102),(R Z4803 u72 72),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R u84 Z1232 84),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u84 Z1232 84),(R u84 Z1232 84)⟩,Z2233,Z3488⟩,⟨⟨Z510,(R (R Z5004 u39 39) u103 103),Z510,Z510⟩,⟨(R u29 Z1468 29),(R (R Z7078 u16 16) u80 80),(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u49 Z2496 49),Z3771⟩,⟨⟨(R Z719 u80 80),Z5223,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R (R Z7427 u16 16) u24 24) u80 80) u108 108),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R Z2731 u125 125),Z4124⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4534,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u93 Z1082 93),(R (R Z5626 u39 39) u103 103),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u102 Z1972 102),(R Z7767 u64 64),(R u102 Z1972 102),(R u102 Z1972 102)⟩,(R u127 (R Z3260 u125 125) 127)⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R Z4849 u72 72),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1309,(R (R (R Z6782 u16 16) u80 80) u92 92),Z1309,Z1309⟩,(R u45 Z2301 45),Z3538⟩,⟨⟨Z545,(R (R Z5065 u39 39) u103 103),Z545,Z545⟩,⟨(R u29 Z1501 29),(R (R Z7294 u16 16) u80 80),(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u113 Z2521 113),Z3852⟩,⟨⟨Z830,(R (R Z5269 u39 39) u103 103),Z830,Z830⟩,⟨(R u102 Z1756 102),(R (R Z7444 u16 16) u80 80),(R u102 Z1756 102),(R u102 Z1756 102)⟩,(R u56 Z2846 56),Z4171⟩⟩,⟨⟨⟨Z141,Z4654,Z141,Z141⟩,⟨Z1135,Z5732,Z1135,Z1135⟩,(R u109 Z2121 109),Z3335⟩,⟨⟨(R u65 Z452 65),Z4922,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1354 u92 92),(R (R Z6886 u16 16) u80 80),(R Z1354 u92 92),(R Z1354 u92 92)⟩,(R u45 Z2333 45),Z3613⟩,⟨⟨Z564,Z5108,Z564,Z564⟩,⟨(R Z1552 u126 126),(R Z7351 u92 92),(R Z1552 u126 126),(R Z1552 u126 126)⟩,(R u113 Z2556 113),(R Z3975 u72 72)⟩,⟨⟨(R u84 Z922 84),Z5431,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1822,(R (R (R Z7461 u16 16) u80 80) u108 108),Z1822,Z1822⟩,(R u62 Z2965 62),Z4233⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4326,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z927,Z5438,Z927,Z927⟩,⟨Z1827,(R (R (R Z7467 u16 16) u64 64) u80 80),Z1827,Z1827⟩,(R u124 Z2987 124)⟩,⟨⟨Z163,(R Z4737 u72 72),Z163,Z163⟩,⟨Z1143,Z5768,Z1143,Z1143⟩,Z2150,Z3355⟩,⟨⟨Z471,Z4927,Z471,Z471⟩,⟨(R Z1359 u92 92),(R (R Z6933 u16 16) u80 80),(R Z1359 u92 92),(R Z1359 u92 92)⟩,(R u109 Z2359 109),Z3618⟩,⟨⟨Z573,Z5117,Z573,Z573⟩,⟨(R u29 Z1564 29),(R (R Z7398 u16 16) u80 80),(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u49 Z2576 49),(R Z4003 u72 72)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4426,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z980,Z5488,Z980,Z980⟩,⟨Z1854,(R Z7538 u64 64),Z1854,Z1854⟩,(R u124 Z3033 124)⟩,⟨⟨(R u65 Z233 65),(R Z4769 u72 72),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1184,(R (R Z6313 u16 16) u80 80),Z1184,Z1184⟩,(R Z2186 u108 108),Z3451⟩,⟨⟨Z499,Z4973,Z499,Z499⟩,⟨(R Z1409 u92 92),(R (R Z7053 u16 16) u80 80),(R Z1409 u92 92),(R Z1409 u92 92)⟩,(R (R Z2458 u16 16) u64 64),Z3739⟩,⟨⟨(R (R (R Z617 u80 80) u92 92) u108 108),(R (R Z5165 u39 39) u103 103),(R (R (R Z617 u80 80) u92 92) u108 108),(R (R (R Z617 u80 80) u92 92) u108 108)⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z7415 u16 16) u80 80),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,(R u113 Z2617 113),Z4077⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4487,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R u84 Z1040 84) u92 92),(R (R Z5561 u39 39) u103 103),(R (R u84 Z1040 84) u92 92),(R (R u84 Z1040 84) u92 92)⟩,⟨(R u102 Z1957 102),(R (R (R Z7672 u24 24) u64 64) u108 108),(R u102 Z1957 102),(R u102 Z1957 102)⟩,(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩,⟨⟨(R u102 Z293 102),(R Z4814 u72 72),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R u29 Z1266 29),(R (R Z6490 u24 24) u64 64),(R u29 Z1266 29),(R u29 Z1266 29)⟩,(R Z2239 u108 108),Z3498⟩,⟨⟨Z522,(R (R Z5029 u39 39) u103 103),Z522,Z522⟩,⟨(R (R u29 Z1483 29) u61 61),(R (R (R Z7190 u16 16) u24 24) u80 80),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,(R u113 Z2507 113),Z3797⟩,⟨⟨(R Z745 u16 16),Z5230,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z7432 u16 16) u24 24) u80 80),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u62 Z2752 62),Z4146⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4567,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1102,(R (R Z5681 u39 39) u103 103),Z1102,Z1102⟩,⟨Z2030,(R Z7816 u64 64),Z2030,Z2030⟩,(R u124 Z3309 124)⟩,⟨⟨Z357,(R (R (R Z4876 u39 39) u72 72) u103 103),Z357,Z357⟩,⟨Z1321,(R (R Z6788 u16 16) u80 80),Z1321,Z1321⟩,(R u109 Z2315 109),Z3572⟩,⟨⟨Z551,Z5089,Z551,Z551⟩,⟨(R u29 Z1506 29),(R (R (R Z7300 u16 16) u80 80) u108 108),(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u49 Z2527 49),Z3866⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5287 u39 39) u103 103),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1799,(R (R Z7450 u16 16) u80 80),Z1799,Z1799⟩,(R u49 Z2895 49),Z4203⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4339 u39 39) u103 103),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z953,Z5448,Z953,Z953⟩,⟨Z1832,(R (R (R Z7472 u16 16) u80 80) u108 108),Z1832,Z1832⟩,Z3019⟩,⟨⟨(R Z167 u20 20),(R Z4741 u72 72),(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z1147,(R Z6026 u64 64),Z1147,Z1147⟩,Z2158,Z3384⟩,⟨⟨Z477,Z4952,Z477,Z477⟩,⟨Z1370,(R (R Z6937 u16 16) u80 80),Z1370,Z1370⟩,Z2382,Z3633⟩,⟨⟨Z580,Z5127,Z580,Z580⟩,⟨(R u93 Z1581 93),(R (R Z7402 u16 16) u80 80),(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u49 Z2589 49),(R (R (R Z4020 u39 39) u72 72) u103 103)⟩⟩,⟨⟨⟨Z35,Z4442,Z35,Z35⟩,⟨(R u84 Z1019 84),(R (R Z5513 u39 39) u103 103),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1863,(R (R Z7577 u24 24) u64 64),Z1863,Z1863⟩,(R u127 Z3038 127)⟩,⟨⟨Z255,(R Z4773 u72 72),Z255,Z255⟩,⟨Z1196,(R (R (R Z6322 u16 16) u80 80) u108 108),Z1196,Z1196⟩,Z2197,Z3456⟩,⟨⟨Z503,Z4984,Z503,Z503⟩,⟨Z1414,(R (R (R Z7071 u16 16) u80 80) u92 92),Z1414,Z1414⟩,Z2469,Z3759⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5178,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1647,(R (R Z7419 u16 16) u80 80),Z1647,Z1647⟩,(R u124 Z2668 124),Z4094⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4522 u39 39) u103 103),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u29 Z1051 29),Z5593,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R u102 Z1964 102),(R (R Z7698 u92 92) u108 108),(R u102 Z1964 102),(R u102 Z1964 102)⟩,(R u127 Z3242 127)⟩,⟨⟨Z314,(R Z4827 u72 72),Z314,Z314⟩,⟨(R u93 Z1286 93),(R (R Z6716 u16 16) u80 80),(R u93 Z1286 93),(R u93 Z1286 93)⟩,Z2247,Z3506⟩,⟨⟨Z532,Z5042,Z532,Z532⟩,⟨(R u93 Z1489 93),(R (R Z7196 u16 16) u80 80),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u113 Z2512 113),Z3829⟩,⟨⟨Z767,(R (R Z5250 u39 39) u103 103),Z767,Z767⟩,⟨Z1736,(R (R (R Z7436 u16 16) u80 80) u92 92),Z1736,Z1736⟩,Z2787,(R (R Z4159 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4627 u39 39) u103 103),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1119 u24 24),(R (R Z5709 u39 39) u103 103),(R Z1119 u24 24),(R Z1119 u24 24)⟩,(R u56 Z2050 56),Z3321⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z4904,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1328,(R Z6805 u64 64),Z1328,Z1328⟩,(R u109 Z2321 109),Z3582⟩,⟨⟨Z557,Z5095,Z557,Z557⟩,⟨(R u62 (R u29 Z1510 29) 62),(R (R Z7332 u24 24) u92 92),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,(R u49 Z2532 49),Z3875⟩,⟨⟨Z883,Z5419,Z883,Z883⟩,⟨(R Z1814 u103 103),(R (R (R Z7454 u16 16) u80 80) u108 108),(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R u113 Z2934 113),Z4215⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4352,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z959 u20 20),Z5457,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1836,(R (R Z7480 u16 16) u80 80),Z1836,Z1836⟩,(R Z3023 u60 60)⟩,⟨⟨(R u84 Z183 84),(R Z4753 u72 72),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R Z1170 u24 24),(R (R Z6234 u16 16) u80 80),(R Z1170 u24 24),(R Z1170 u24 24)⟩,Z2171,Z3397⟩,⟨⟨Z488,(R (R Z4958 u39 39) u103 103),Z488,Z488⟩,⟨Z1382,(R (R Z6941 u16 16) u80 80),Z1382,Z1382⟩,(R u109 Z2409 109),Z3649⟩,⟨⟨(R Z588 u16 16),Z5133,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u93 Z1591 93),(R (R Z7406 u16 16) u80 80),(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u113 Z2603 113),(R Z4032 u72 72)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4450,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z1027 84),Z5526,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R Z1870 u108 108),(R Z7612 u108 108),(R Z1870 u108 108),(R Z1870 u108 108)⟩,(R u124 Z3080 124)⟩,⟨⟨Z264,(R Z4779 u72 72),Z264,Z264⟩,⟨Z1200,(R (R Z6341 u16 16) u80 80),Z1200,Z1200⟩,Z2212,Z3463⟩,⟨⟨Z507,(R (R Z4994 u39 39) u103 103),Z507,Z507⟩,⟨(R (R Z1437 u20 20) u60 60),(R (R (R Z7075 u16 16) u80 80) u108 108),(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,(R u49 Z2490 49),Z3764⟩,⟨⟨(R Z695 u16 16),Z5215,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R Z1656 u80 80),(R (R (R Z7424 u16 16) u24 24) u80 80),(R Z1656 u80 80),(R Z1656 u80 80)⟩,(R u113 Z2713 113),Z4103⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4530,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u93 Z1070 93),Z5610,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u102 Z1968 102),(R Z7740 u64 64),(R u102 Z1968 102),(R u102 Z1968 102)⟩,(R u127 Z3254 127)⟩,⟨⟨Z343,(R (R (R Z4841 u39 39) u72 72) u103 103),Z343,Z343⟩,⟨(R u93 Z1299 93),(R Z6778 u64 64),(R u93 Z1299 93),(R u93 Z1299 93)⟩,Z2255,Z3528⟩,⟨⟨Z542,Z5061,Z542,Z542⟩,⟨(R u93 Z1496 93),(R Z7271 u64 64),(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u113 Z2516 113),Z3847⟩,⟨⟨(R Z773 u80 80),(R (R Z5260 u39 39) u103 103),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u102 Z1751 102),(R (R (R Z7441 u16 16) u80 80) u92 92),(R u102 Z1751 102),(R u102 Z1751 102)⟩,(R u127 Z2831 127),Z4166⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4632 u39 39) u103 103),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1132,(R (R Z5725 u39 39) u103 103),Z1132,Z1132⟩,(R u109 Z2110 109),Z3326⟩,⟨⟨(R u65 Z441 65),(R (R Z4913 u39 39) u103 103),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1342,(R Z6862 u64 64),Z1342,Z1342⟩,Z2329,Z3594⟩,⟨⟨Z561,Z5104,Z561,Z561⟩,⟨(R u93 Z1531 93),(R Z7344 u92 92),(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u113 Z2552 113),Z3879⟩,⟨⟨(R Z907 u20 20),Z5424,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1819,(R (R Z7458 u16 16) u80 80),Z1819,Z1819⟩,(R u62 Z2952 62),Z4226⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4391 u39 39) u103 103),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z969 84),Z5468,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1847,(R (R Z7486 u16 16) u80 80),Z1847,Z1847⟩,(R u124 Z3029 124)⟩,⟨⟨(R u65 Z221 65),(R Z4757 u72 72),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1175,(R (R (R Z6305 u16 16) u80 80) u92 92),Z1175,Z1175⟩,Z2182,Z3427⟩,⟨⟨Z495,Z4967,Z495,Z495⟩,⟨Z1403,(R Z6970 u64 64),Z1403,Z1403⟩,(R u127 (R u109 Z2424 109) 127),Z3710⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z5143,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u127 (R u93 Z1595 93) 127),(R (R (R Z7411 u16 16) u24 24) u80 80),(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,(R u113 Z2613 113),Z4063⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4482 u39 39) u103 103),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R u84 Z1036 84) u92 92),Z5535,(R (R u84 Z1036 84) u92 92),(R (R u84 Z1036 84) u92 92)⟩,⟨(R u109 Z1917 109),(R (R (R Z7642 u24 24) u64 64) u92 92),(R u109 Z1917 109),(R u109 Z1917 109)⟩,(R u124 (R (R Z3101 u92 92) u108 108) 124)⟩,⟨⟨(R u102 Z283 102),(R (R (R Z4805 u39 39) u72 72) u103 103),(R u102 Z283 102),(R u102 Z283 102)⟩,⟨(R u84 Z1238 84),(R Z6398 u64 64),(R u84 Z1238 84),(R u84 Z1238 84)⟩,Z2235,Z3489⟩,⟨⟨Z511,Z5005,Z511,Z511⟩,⟨(R u29 Z1473 29),(R (R Z7080 u16 16) u80 80),(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u49 Z2497 49),Z3773⟩,⟨⟨(R Z720 u80 80),Z5224,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z7428 u16 16) u24 24) u80 80),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z2734,Z4130⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4535,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u93 Z1083 93),(R (R Z5627 u39 39) u103 103),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u102 Z1973 102),(R Z7775 u64 64),(R u102 Z1973 102),(R u102 Z1973 102)⟩,(R u127 (R Z3261 u125 125) 127)⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R (R (R Z4851 u39 39) u72 72) u103 103),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1310,(R (R Z6783 u16 16) u80 80),Z1310,Z1310⟩,(R u45 Z2302 45),Z3540⟩,⟨⟨Z546,Z5066,Z546,Z546⟩,⟨(R u29 Z1502 29),(R (R (R Z7295 u16 16) u24 24) u80 80),(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u49 Z2523 49),Z3854⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5271,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1762,(R (R Z7445 u16 16) u80 80),Z1762,Z1762⟩,(R u56 Z2852 56),Z4172⟩⟩,⟨⟨⟨Z146,Z4656,Z146,Z146⟩,⟨Z1136,Z5733,Z1136,Z1136⟩,(R u109 Z2122 109),Z3337⟩,⟨⟨Z455,Z4923,Z455,Z455⟩,⟨(R Z1355 u92 92),(R (R Z6902 u16 16) u80 80),(R Z1355 u92 92),(R Z1355 u92 92)⟩,(R u62 (R u45 Z2335 45) 62),Z3614⟩,⟨⟨Z565,Z5109,Z565,Z565⟩,⟨Z1553,(R Z7361 u64 64),Z1553,Z1553⟩,(R u113 Z2557 113),(R Z3984 u72 72)⟩,⟨⟨(R u84 Z923 84),Z5432,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1823,(R (R Z7462 u16 16) u80 80),Z1823,Z1823⟩,(R Z2970 u60 60),Z4234⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4327,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z929,Z5443,Z929,Z929⟩,⟨Z1828,(R (R (R Z7468 u16 16) u80 80) u108 108),Z1828,Z1828⟩,(R u124 Z2988 124)⟩,⟨⟨(R Z164 u20 20),(R Z4738 u72 72),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1144,(R (R Z5817 u39 39) u103 103),Z1144,Z1144⟩,Z2151,Z3357⟩,⟨⟨Z472,(R (R Z4929 u39 39) u103 103),Z472,Z472⟩,⟨Z1360,(R (R (R Z6934 u16 16) u24 24) u80 80),Z1360,Z1360⟩,(R u109 (R u102 Z2360 102) 109),Z3619⟩,⟨⟨Z574,(R (R Z5119 u39 39) u103 103),Z574,Z574⟩,⟨(R u29 Z1565 29),(R (R (R Z7399 u16 16) u24 24) u80 80),(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u49 Z2577 49),(R Z4007 u72 72)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4427,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z988,Z5489,Z988,Z988⟩,⟨Z1856,(R (R Z7551 u64 64) u108 108),Z1856,Z1856⟩,(R u124 Z3034 124)⟩,⟨⟨Z244,(R Z4770 u72 72),Z244,Z244⟩,⟨Z1190,(R (R Z6314 u16 16) u80 80),Z1190,Z1190⟩,Z2187,Z3452⟩,⟨⟨Z500,Z4974,Z500,Z500⟩,⟨(R Z1410 u92 92),(R (R Z7068 u16 16) u80 80),(R Z1410 u92 92),(R Z1410 u92 92)⟩,(R (R Z2459 u16 16) u64 64),Z3741⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z5166 u39 39) u103 103),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z7416 u16 16) u80 80) u108 108),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,Z2628,Z4079⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4491,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R u84 Z1041 84) u92 92),Z5566,(R (R u84 Z1041 84) u92 92),(R (R u84 Z1041 84) u92 92)⟩,⟨(R u102 Z1961 102),(R (R Z7686 u24 24) u64 64),(R u102 Z1961 102),(R u102 Z1961 102)⟩,(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩,⟨⟨(R Z294 u72 72),(R Z4815 u72 72),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u29 Z1267 29),(R Z6626 u64 64),(R u29 Z1267 29),(R u29 Z1267 29)⟩,(R Z2240 u108 108),Z3500⟩,⟨⟨Z525,(R (R Z5030 u39 39) u103 103),Z525,Z525⟩,⟨(R u93 Z1484 93),(R (R (R Z7191 u16 16) u80 80) u92 92),(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u113 Z2509 113),Z3799⟩,⟨⟨(R Z746 u16 16),(R (R Z5239 u39 39) u103 103),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R (R Z7433 u16 16) u24 24) u64 64) u80 80),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u102 Z2770 102),Z4148⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4572,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1114,(R (R Z5682 u39 39) u103 103),Z1114,Z1114⟩,⟨(R u56 Z2047 56),(R (R Z7831 u64 64) u108 108),(R u56 Z2047 56),(R u56 Z2047 56)⟩,Z3317⟩,⟨⟨Z360,(R (R (R Z4877 u39 39) u72 72) u103 103),Z360,Z360⟩,⟨Z1322,(R (R Z6790 u16 16) u80 80),Z1322,Z1322⟩,(R u109 Z2317 109),Z3574⟩,⟨⟨Z554,Z5090,Z554,Z554⟩,⟨(R u62 (R u29 Z1507 29) 62),(R (R Z7305 u16 16) u80 80),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,(R u49 Z2529 49),Z3868⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5292,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1800,(R (R Z7451 u16 16) u80 80),Z1800,Z1800⟩,(R u49 Z2913 49),Z4206⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4343,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z954,Z5449,Z954,Z954⟩,⟨Z1833,(R (R (R (R Z7473 u16 16) u64 64) u80 80) u108 108),Z1833,Z1833⟩,(R (R Z3020 u60 60) u63 63)⟩,⟨⟨(R u84 Z175 84),(R (R (R Z4743 u39 39) u72 72) u103 103),(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1148,(R Z6098 u64 64),Z1148,Z1148⟩,Z2159,Z3385⟩,⟨⟨Z478,Z4953,Z478,Z478⟩,⟨Z1378,(R (R Z6938 u16 16) u80 80),Z1378,Z1378⟩,(R u45 Z2383 45),Z3639⟩,⟨⟨Z581,(R (R Z5130 u39 39) u103 103),Z581,Z581⟩,⟨(R u93 Z1582 93),(R (R Z7403 u16 16) u80 80),(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u49 Z2590 49),(R Z4021 u72 72)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4446,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z1021 84),Z5515,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R Z1865 u108 108),(R Z7596 u64 64),(R Z1865 u108 108),(R Z1865 u108 108)⟩,(R u127 Z3042 127)⟩,⟨⟨Z258,(R Z4774 u72 72),Z258,Z258⟩,⟨Z1197,(R (R Z6329 u16 16) u80 80),Z1197,Z1197⟩,Z2198,Z3458⟩,⟨⟨Z504,Z4986,Z504,Z504⟩,⟨Z1416,(R (R Z7072 u16 16) u80 80),Z1416,Z1416⟩,Z2475,Z3761⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5210,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R (R Z1653 u80 80) u92 92),(R (R Z7421 u16 16) u80 80),(R (R Z1653 u80 80) u92 92),(R (R Z1653 u80 80) u92 92)⟩,(R u124 (R u84 Z2669 84) 124),Z4095⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4523 u39 39) u103 103),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u29 Z1056 29),(R (R Z5600 u39 39) u103 103),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R u102 Z1965 102),(R Z7703 u92 92),(R u102 Z1965 102),(R u102 Z1965 102)⟩,(R u127 Z3243 127)⟩,⟨⟨(R Z322 u39 39),(R Z4828 u72 72),(R Z322 u39 39),(R Z322 u39 39)⟩,⟨(R u93 Z1287 93),(R (R Z6733 u16 16) u80 80),(R u93 Z1287 93),(R u93 Z1287 93)⟩,Z2249,Z3521⟩,⟨⟨Z536,Z5058,Z536,Z536⟩,⟨(R u93 Z1490 93),(R (R Z7197 u16 16) u80 80),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u113 Z2513 113),Z3830⟩,⟨⟨Z768,Z5252,Z768,Z768⟩,⟨(R Z1737 u38 38),(R (R (R (R Z7437 u16 16) u80 80) u92 92) u108 108),(R Z1737 u38 38),(R Z1737 u38 38)⟩,(R u56 Z2791 56),(R (R Z4160 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4628 u39 39) u103 103),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1122,Z5710,Z1122,Z1122⟩,(R u102 Z2067 102),Z3323⟩,⟨⟨(R u1 Z408 1),Z4906,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1329,(R Z6817 u64 64),Z1329,Z1329⟩,(R u109 Z2322 109),Z3585⟩,⟨⟨Z558,Z5096,Z558,Z558⟩,⟨(R u93 Z1527 93),(R Z7335 u24 24),(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u113 Z2549 113),Z3876⟩,⟨⟨(R Z904 u20 20),Z5420,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1815,(R (R Z7455 u16 16) u80 80),Z1815,Z1815⟩,(R u113 Z2939 113),(R (R Z4222 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4370,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z960 u20 20),Z5458,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1837,(R (R Z7481 u16 16) u80 80),Z1837,Z1837⟩,(R (R Z3024 u60 60) u63 63)⟩,⟨⟨(R u84 Z187 84),(R Z4754 u72 72),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R Z1171 u24 24),(R Z6290 u64 64),(R Z1171 u24 24),(R Z1171 u24 24)⟩,Z2179,Z3417⟩,⟨⟨Z489,Z4959,Z489,Z489⟩,⟨Z1383,(R (R Z6943 u16 16) u80 80),Z1383,Z1383⟩,(R u127 (R u109 Z2411 109) 127),Z3651⟩,⟨⟨(R Z590 u16 16),Z5138,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u127 (R u93 Z1592 93) 127),(R (R Z7408 u16 16) u80 80),(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,(R u113 Z2604 113),Z4050⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4451,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z1028 84),Z5527,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨(R (R Z1894 u38 38) u39 39),(R Z7614 u108 108),(R (R Z1894 u38 38) u39 39),(R (R Z1894 u38 38) u39 39)⟩,(R u124 Z3083 124)⟩,⟨⟨(R Z270 u38 38),(R Z4799 u72 72),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u84 Z1228 84),(R (R Z6342 u16 16) u80 80),(R u84 Z1228 84),(R u84 Z1228 84)⟩,Z2230,Z3465⟩,⟨⟨Z508,Z4997,Z508,Z508⟩,⟨(R (R Z1438 u20 20) u60 60),(R (R Z7076 u16 16) u80 80),(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,(R u49 Z2493 49),Z3767⟩,⟨⟨Z714,Z5216,Z714,Z714⟩,⟨(R (R Z1657 u80 80) u92 92),(R (R (R Z7425 u16 16) u24 24) u80 80),(R (R Z1657 u80 80) u92 92),(R (R Z1657 u80 80) u92 92)⟩,(R u113 Z2719 113),Z4104⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4531,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u93 Z1076 93),Z5612,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u102 Z1969 102),(R Z7747 u64 64),(R u102 Z1969 102),(R u102 Z1969 102)⟩,(R u127 Z3255 127)⟩,⟨⟨(R Z347 u72 72),(R Z4842 u72 72),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1304,(R (R Z6779 u16 16) u80 80),Z1304,Z1304⟩,Z2260,Z3531⟩,⟨⟨Z543,Z5062,Z543,Z543⟩,⟨(R (R u93 Z1499 93) u125 125),(R (R Z7277 u64 64) u108 108),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,(R u113 Z2517 113),Z3848⟩,⟨⟨(R Z774 u80 80),Z5261,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1753,(R (R (R Z7442 u16 16) u80 80) u92 92),Z1753,Z1753⟩,(R (R Z2836 u103 103) u120 120),Z4169⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4650,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1133,(R (R Z5726 u39 39) u103 103),Z1133,Z1133⟩,(R u109 Z2115 109),Z3327⟩,⟨⟨(R u65 Z446 65),Z4914,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1350,(R (R Z6868 u64 64) u108 108),Z1350,Z1350⟩,(R u45 Z2330 45),Z3595⟩,⟨⟨Z562,Z5105,Z562,Z562⟩,⟨(R u93 Z1532 93),(R (R Z7346 u92 92) u108 108),(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u113 Z2553 113),Z3881⟩,⟨⟨(R u84 Z920 84),Z5425,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1820,(R (R Z7459 u16 16) u80 80),Z1820,Z1820⟩,(R u62 Z2953 62),Z4227⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4402,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z970 84),(R (R Z5481 u39 39) u103 103),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1848,(R Z7490 u92 92),Z1848,Z1848⟩,(R u127 (R u124 Z3030 124) 127)⟩,⟨⟨(R u65 Z226 65),(R Z4758 u72 72),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1177,(R (R (R Z6306 u16 16) u80 80) u92 92),Z1177,Z1177⟩,(R Z2183 u108 108),Z3430⟩,⟨⟨Z496,Z4968,Z496,Z496⟩,⟨Z1406,(R (R Z7021 u64 64) u108 108),Z1406,Z1406⟩,Z2435,Z3716⟩,⟨⟨(R (R (R Z614 u80 80) u92 92) u108 108),(R (R Z5149 u39 39) u103 103),(R (R (R Z614 u80 80) u92 92) u108 108),(R (R (R Z614 u80 80) u92 92) u108 108)⟩,⟨Z1606,(R (R (R Z7412 u16 16) u80 80) u92 92),Z1606,Z1606⟩,(R u113 Z2614 113),Z4070⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4483 u39 39) u103 103),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R u84 Z1037 84) u92 92),Z5537,(R (R u84 Z1037 84) u92 92),(R (R u84 Z1037 84) u92 92)⟩,⟨(R u102 Z1951 102),(R (R Z7651 u24 24) u64 64),(R u102 Z1951 102),(R u102 Z1951 102)⟩,(R u124 (R (R Z3102 u92 92) u108 108) 124)⟩,⟨⟨Z290,(R Z4806 u72 72),Z290,Z290⟩,⟨(R (R Z1251 u72 72) u120 120),(R Z6446 u64 64),(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,(R Z2236 u108 108),Z3493⟩,⟨⟨Z512,Z5006,Z512,Z512⟩,⟨(R u29 Z1474 29),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R u49 Z2502 49),Z3774⟩,⟨⟨(R Z721 u80 80),(R (R Z5227 u39 39) u103 103),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z7429 u16 16) u24 24) u80 80),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u62 (R u56 Z2736 56) 62),Z4134⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4536,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1091,Z5633,Z1091,Z1091⟩,⟨(R u102 Z1974 102),(R (R Z7781 u64 64) u108 108),(R u102 Z1974 102),(R u102 Z1974 102)⟩,(R u127 (R Z3263 u125 125) 127)⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R Z4852 u72 72),(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1311,(R (R Z6784 u16 16) u80 80),Z1311,Z1311⟩,(R (R u45 Z2312 45) u61 61),Z3559⟩,⟨⟨Z547,Z5067,Z547,Z547⟩,⟨(R u29 Z1503 29),(R (R (R Z7296 u16 16) u80 80) u92 92),(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u49 Z2524 49),Z3855⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5272,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1765,(R (R (R Z7446 u16 16) u80 80) u108 108),Z1765,Z1765⟩,(R (R u56 (R Z2864 u24 24) 56) u64 64),Z4194⟩⟩,⟨⟨⟨Z148,Z4676,Z148,Z148⟩,⟨Z1137,Z5738,Z1137,Z1137⟩,(R u109 Z2128 109),Z3339⟩,⟨⟨Z459,Z4924,Z459,Z459⟩,⟨(R Z1356 u92 92),(R (R Z6917 u16 16) u80 80),(R Z1356 u92 92),(R Z1356 u92 92)⟩,(R u45 Z2336 45),Z3615⟩,⟨⟨Z567,Z5110,Z567,Z567⟩,⟨(R u29 Z1554 29),(R Z7369 u64 64),(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u113 Z2558 113),(R Z3990 u72 72)⟩,⟨⟨(R u84 Z924 84),(R (R Z5435 u39 39) u103 103),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1824,(R (R Z7463 u16 16) u80 80),Z1824,Z1824⟩,(R u124 Z2975 124),Z4314⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21573 ok21573)
