import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s33020 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391835) (lf 936838887815823396) (lf 57349)) (node (lf 31338833174537) (lf 12214255656) (lf 31338833174537) (lf 31338833174537)) (node (lf 57729259986953) (lf 954873079682203720) (lf 57729259986953) (lf 57729259986953)) (node (lf 13282160193960348811304) (lf 129752774836294) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 9740061023700435124228) (lf 900809545336029200) (lf 1107999869354557520) (lf 9740061023700435124228)) (node (lf 106114751783085) (lf 138551887888456) (lf 106114751783085) (lf 106114751783085)) (node (lf 6510223433) (lf 1130481581190922252) (lf 6510223433) (lf 6510223433)) (node (lf 1990771) (lf 882802293115224072) (lf 1990771) (lf 1990771))) (node (node (lf 79724190736521) (lf 138551552344104) (lf 79724190736521) (lf 79724190736521)) (node (lf 9076626847213796245654) (lf 1134993975838375966) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6510256201) (lf 1130511268542185492) (lf 6510256201) (lf 6510256201)) (node (lf 2056315) (lf 738668408912248846) (lf 2056315) (lf 2056315))) (node (node (lf 1515671) (lf 6420178585559972954128) (lf 1515671) (lf 1515671)) (node (lf 4228243487) (lf 9371765740242601426990) (lf 4228243487) (lf 4228243487)) (node (lf 827459) (lf 91269867552806) (lf 827459) (lf 827459)) (node (lf 3326231) (lf 9002947938064399990804) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1335435) (lf 3178857) (lf 882802295128490022) (lf 1335435)) (node (lf 8633859947400709554314) (lf 116559775957036) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1044949476249731208) (lf 1008918474234003532) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 68726792478797) (lf 1130533264412213352) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 11476770955) (lf 12080930868) (lf 8781587028970692018232) (lf 11476770955)) (node (lf 16308953267) (lf 139652339056726) (lf 16308953267) (lf 16308953267)) (node (lf 114912724066449) (lf 1130517865075179532) (lf 114912724066449) (lf 114912724066449)) (node (lf 16980549875) (lf 1044909887320539144) (lf 16980549875) (lf 16980549875))) (node (node (lf 14026940553) (lf 1135006073083625524) (lf 14026940553) (lf 14026940553)) (node (lf 12953526453) (lf 1008905279020367912) (lf 12953526453) (lf 12953526453)) (node (lf 1827019) (lf 747682760361295894) (lf 1827019) (lf 1827019)) (node (lf 14093884496544902398014) (lf 9076626824669780443150) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 10551960982613777399822) (lf 6715398548333900709904) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 175926223028280) (lf 9298167915131978907694) (lf 175926223028280) (lf 175926223028280)) (node (lf 1990851) (lf 138001864065092) (lf 1990851) (lf 1990851)) (node (lf 3391789) (lf 8707610882799672016918) (lf 3391789) (lf 3391789)))) (node (node (node (lf 10000343173) (lf 3195253) (lf 936839987327451174) (lf 10000343173)) (node (lf 130303739076749) (lf 139649654702126) (lf 130303739076749) (lf 130303739076749)) (node (lf 100344827939109294114947084) (lf 1130480481410842632) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1135037413930401964) (lf 1130537662861443182) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 918813498284261508) (lf 15033172003) (lf 9003083072441500418116) (lf 918813498284261508)) (node (lf 101716973625493) (lf 7822194193255813709854) (lf 101716973625493) (lf 101716973625493)) (node (lf 5704933397) (lf 747682759824424974) (lf 5704933397) (lf 5704933397)) (node (lf 69826975260727) (lf 6051207673089068548108) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 14295408787) (lf 112157702848547) (lf 14295408787) (lf 14295408787)) (node (lf 1564843) (lf 1135019264605519912) (lf 1564843) (lf 1564843)) (node (lf 15101305045) (lf 1098963531296833558) (lf 15101305045) (lf 15101305045)) (node (lf 3187075) (lf 6125057704176870785044) (lf 3187075) (lf 3187075))) (node (node (lf 1351843) (lf 7527136352371890192400) (lf 1351843) (lf 1351843)) (node (lf 1728707) (lf 9298113875234985246772) (lf 1728707) (lf 1728707)) (node (lf 15638241445) (lf 1130511270958104632) (lf 15638241445) (lf 15638241445)) (node (lf 3391803) (lf 1062931982679851030) (lf 3391803) (lf 3391803)))) (node (node (node (lf 4764852231) (lf 3506557) (lf 1044936280431722552) (lf 4764852231)) (node (lf 131403519221927) (lf 123157516910646) (lf 131403519221927) (lf 131403519221927)) (node (lf 8707854107422429315212) (lf 1130511267736879112) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 140203773485231) (lf 6789077433839769534472) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 96217938911371) (lf 1008913529518686238) (lf 9076870070726705397868) (lf 96217938911371)) (node (lf 93696104730989123407855654) (lf 9298023791147809767454) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 6376054855) (lf 1071941932995690510) (lf 6376054855) (lf 6376054855)) (node (lf 16577650871) (lf 9076734909961325903884) (lf 16577650871) (lf 16577650871))) (node (node (lf 12282159251) (lf 86871082516496) (lf 12282159251) (lf 12282159251)) (node (lf 8389107757) (lf 7379517379178834346028) (lf 8389107757) (lf 8389107757)) (node (lf 15101321431) (lf 1130517866685792292) (lf 15101321431) (lf 15101321431)) (node (lf 3260681) (lf 9076545763175022510100) (lf 3260681) (lf 3260681))) (node (node (lf 1368103) (lf 10603528222) (lf 1368103) (lf 1368103)) (node (lf 8412670172896167502018) (lf 7822320312737077985344) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7986798663) (lf 936856485035114564) (lf 7986798663) (lf 7986798663)) (node (lf 3260743) (lf 9076545771971115532324) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 548871) (lf 3318163) (lf 1098968476817080356) (lf 548871)) (node (lf 57728185999397) (lf 14227767336) (lf 57728185999397) (lf 57728185999397)) (node (lf 4899512329) (lf 9298122893429356281928) (lf 4899512329) (lf 4899512329)) (node (lf 128108541542600) (lf 138005084799046) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 9740205152083120300038) (lf 1135014318145765392) (lf 1108019660563857524) (lf 9740205152083120300038)) (node (lf 97318457409680) (lf 123158993305676) (lf 97318457409680) (lf 97318457409680)) (node (lf 6510223377) (lf 738675560435449868) (lf 6510223377) (lf 6510223377)) (node (lf 16577880275) (lf 1098975075229401096) (lf 16577880275) (lf 16577880275))) (node (node (lf 9731956873) (lf 954857689941966892) (lf 9731956873) (lf 9731956873)) (node (lf 35737953558581) (lf 819749693805658152) (lf 35737953558581) (lf 35737953558581)) (node (lf 189122443116616) (lf 1044920335634071572) (lf 189122443116616) (lf 189122443116616)) (node (lf 2072827) (lf 9076536752677232869390) (lf 2072827) (lf 2072827))) (node (node (lf 12416360585) (lf 819734300642836496) (lf 12416360585) (lf 12416360585)) (node (lf 12953575599) (lf 9371810776238875213870) (lf 12953575599) (lf 12953575599)) (node (lf 1892581) (lf 1130531060959739942) (lf 1892581) (lf 1892581)) (node (lf 3490079) (lf 6125057705276382412822) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1089541) (lf 3342697) (lf 1098975077242667046) (lf 1089541)) (node (lf 11068532857727317475340) (lf 138550008840236) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1663051) (lf 9298122900026426048596) (lf 1663051) (lf 1663051)) (node (lf 68726792233005) (lf 1130537662458789992) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1155085) (lf 12886237248) (lf 8781695115361749106744) (lf 1155085)) (node (lf 64324987412517) (lf 16912449648) (lf 64324987412517) (lf 64324987412517)) (node (lf 123159329734800) (lf 1130533258238197772) (lf 123159329734800) (lf 123159329734800)) (node (lf 16980549861) (lf 1107960283043250184) (lf 16980549861) (lf 16980549861))) (node (node (lf 1543675923) (lf 963877534855512118) (lf 1543675923) (lf 1543675923)) (node (lf 499755) (lf 1008906378532012072) (lf 499755) (lf 499755)) (node (lf 2056403) (lf 828747553654112278) (lf 2056403) (lf 2056403)) (node (lf 17114718399) (lf 1062927584633339918) (lf 17114718399) (lf 17114718399))) (node (node (lf 1302673) (lf 7822203192758487072784) (lf 1302673) (lf 1302673)) (node (lf 1581247) (lf 7379562419573154644020) (lf 1581247) (lf 1581247)) (node (lf 7852597349) (lf 138002669371472) (lf 7852597349) (lf 7852597349)) (node (lf 3408175) (lf 1044931880640380950) (lf 3408175) (lf 3408175)))) (node (node (node (lf 11074117765) (lf 3211639) (lf 1098969576328708134) (lf 11074117765)) (node (lf 8707709974640019669132) (lf 112162266251316) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 121510062301381) (lf 1130484879457419272) (lf 121510062301381) (lf 121510062301381)) (node (lf 69826572574827) (lf 792710509358055432) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 918828891648401540) (lf 1335408) (lf 1098992666072973382) (lf 918828891648401540)) (node (lf 6936804533563976614036) (lf 9371720695450234617886) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 64327135043605) (lf 828747553117241358) (lf 64327135043605) (lf 64327135043605)) (node (lf 13798732086116386390102) (lf 792723703766220812) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 14295670933) (lf 963886874261880867) (lf 14295670933) (lf 14295670933)) (node (lf 1466523) (lf 116555749425192) (lf 1466523) (lf 1466523)) (node (lf 16980353229) (lf 747687708499165220) (lf 16980353229) (lf 16980353229)) (node (lf 3285391) (lf 738671707447132180) (lf 3285391) (lf 3285391))) (node (node (lf 1351717) (lf 7896107262643771342864) (lf 1351717) (lf 1351717)) (node (lf 46734412128261) (lf 1135006070466281524) (lf 46734412128261) (lf 46734412128261)) (node (lf 16443547845) (lf 1130517868027969592) (lf 16443547845) (lf 16443547845)) (node (lf 3473729) (lf 9003056025554968707094) (lf 3473729) (lf 3473729)))) (node (node (node (lf 9597689991) (lf 3408255) (lf 107763951255620) (lf 9597689991)) (node (lf 96218744414351) (lf 109964048269376) (lf 96218744414351) (lf 96218744414351)) (node (lf 7449747471) (lf 1130517864806744072) (lf 7449747471) (lf 7449747471)) (node (lf 131407344877742) (lf 7674584199774221926408) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 783705509597364358) (lf 109955995164712) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 101717107859607) (lf 9298059819944828796958) (lf 101717107859607) (lf 101717107859607)) (node (lf 65426781003847) (lf 1107970730014720014) (lf 65426781003847) (lf 65426781003847)) (node (lf 9372058511608756486326) (lf 6789068429939049660430) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 14429708439) (lf 98965710602256) (lf 14429708439) (lf 14429708439)) (node (lf 12685058221) (lf 9371846803936382615596) (lf 12685058221) (lf 12685058221)) (node (lf 17114587295) (lf 1130533259848810532) (lf 17114587295) (lf 17114587295)) (node (lf 3195149) (lf 1107982275289464852) (lf 3195149) (lf 3195149))) (node (node (lf 88859811120682653817520134) (lf 100066161770526) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8412670172895966150788) (lf 9298059838636526469184) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16577798375) (lf 1062957274601717828) (lf 16577798375) (lf 16577798375)) (node (lf 3457357) (lf 936845490522816548) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1204357) (lf 3490145) (lf 8781587017975575740452) (lf 1204357)) (node (lf 3154485291) (lf 16912449576) (lf 3154485291) (lf 3154485291)) (node (lf 57729796874249) (lf 1135017065582559304) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040960235) (lf 1130531063778312272) (lf 16040960235) (lf 16040960235))) (node (node (lf 9731907717) (lf 1335336) (lf 936849882932101176) (lf 9731907717)) (node (lf 1466419) (lf 117661971955796) (lf 1466419) (lf 1466419)) (node (lf 62128917192781) (lf 138000521592844) (lf 62128917192781) (lf 62128917192781)) (node (lf 2007157) (lf 7674674271766769500168) (lf 2007157) (lf 2007157))) (node (node (lf 114910844559503) (lf 1135014320024813612) (lf 114910844559503) (lf 114910844559503)) (node (lf 1405158271937331252) (lf 900815587817930792) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 778315) (lf 1071941933398343700) (lf 778315) (lf 778315)) (node (lf 2072701) (lf 7674593210272011567118) (lf 2072701) (lf 2072701))) (node (node (lf 253979) (lf 1143993478645350416) (lf 253979) (lf 253979)) (node (lf 12819226783) (lf 900815590502498350) (lf 12819226783) (lf 12819226783)) (node (lf 1876131) (lf 1130534359494672422) (lf 1876131) (lf 1876131)) (node (lf 3260709) (lf 7674584207470803320854) (lf 3260709) (lf 3260709)))) (node (node (node (lf 4630585349) (lf 3244397) (lf 7674674288259443916838) (lf 4630585349)) (node (lf 97318390292621) (lf 105564793733166) (lf 97318390292621) (lf 97318390292621)) (node (lf 15772246155) (lf 1008923971792142422) (lf 15772246155) (lf 15772246155)) (node (lf 130307900154029) (lf 1130534364192292972) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 81000834017446539126980612) (lf 13423370312) (lf 9003083065844430651448) (lf 81000834017446539126980612)) (node (lf 64325524299813) (lf 810734797835272222) (lf 64325524299813) (lf 64325524299813)) (node (lf 14430150867) (lf 1130537656284774412) (lf 14430150867) (lf 14430150867)) (node (lf 16443547829) (lf 9076861008551869251592) (lf 16443547829) (lf 16443547829))) (node (node (lf 14161436819) (lf 918844280247222307) (lf 14161436819) (lf 14161436819)) (node (lf 417835) (lf 954873077803057192) (lf 417835) (lf 417835)) (node (lf 9224371956932425629850) (lf 137998776188950) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 17114833089) (lf 8781587005880947834894) (lf 17114833089) (lf 17114833089))) (node (node (lf 1581201) (lf 7084360451406527102992) (lf 1581201) (lf 1581201)) (node (lf 1581241) (lf 7896107282434980642868) (lf 1581241) (lf 1581241)) (node (lf 7315693637) (lf 138004548419692) (lf 7315693637) (lf 7315693637)) (node (lf 3391797) (lf 7231952421693516349462) (lf 3391797) (lf 3391797)))) (node (node (node (lf 13221798021) (lf 3342711) (lf 9003056034351061729318) (lf 13221798021)) (node (lf 11142112669538808283150) (lf 12080513076) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 130306155323533) (lf 1130493675550572552) (lf 130306155323533) (lf 130306155323533)) (node (lf 62129856897071) (lf 792711608869699592) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 2080514063) (lf 16912449603) (lf 1108013059601662022) (lf 2080514063)) (node (lf 9002857885867424645268) (lf 9371729702649489375262) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1098999269653364932) (lf 85221681184782) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 17114783987) (lf 8560027917512914272268) (lf 17114783987) (lf 17114783987))) (node (node (lf 30238650327059) (lf 1135023667417153620) (lf 30238650327059) (lf 30238650327059)) (node (lf 2056347) (lf 123152819290152) (lf 2056347) (lf 2056347)) (node (lf 8523620447) (lf 828752501791981604) (lf 8523620447) (lf 8523620447)) (node (lf 3350935) (lf 9076536755975767752724) (lf 3350935) (lf 3350935))) (node (node (lf 88255274414894044026257412) (lf 9298077826646756917264) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 97926681115941660810297348) (lf 900819988549009462) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1892455) (lf 1130533261190987832) (lf 1892455) (lf 1892455)) (node (lf 3178821) (lf 792724804888477732) (lf 3178821) (lf 3178821)))) (node (node (node (lf 11208351879) (lf 3539327) (lf 127555160834118) (lf 11208351879)) (node (lf 131403384938639) (lf 123158187999296) (lf 131403384938639) (lf 131403384938639)) (node (lf 12322920488879407054918) (lf 1130533257969762312) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 62129856946281) (lf 6789149491433807593480) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1187857) (lf 116553870016547) (lf 1187857) (lf 1187857)) (node (lf 135801968418983) (lf 918821192918990878) (lf 135801968418983) (lf 135801968418983)) (node (lf 135254830145746) (lf 1130493676355878932) (lf 135254830145746) (lf 135254830145746)) (node (lf 2023657) (lf 6051207674188580175886) (lf 2023657) (lf 2023657))) (node (node (lf 100615985488019) (lf 112159850332176) (lf 100615985488019) (lf 100615985488019)) (node (lf 1564735) (lf 954857686519414828) (lf 1564735) (lf 1564735)) (node (lf 1585320401457348688) (lf 1107975678689460260) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3490065) (lf 8560117993903508357140) (lf 3490065) (lf 3490065))) (node (node (lf 819750800901554310) (lf 116558836432926) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 4899528773) (lf 954868681635692608) (lf 4899528773) (lf 4899528773)) (node (lf 16577781927) (lf 1098986071620747332) (lf 16577781927) (lf 16577781927)) (node (lf 3457359) (lf 1107982276363206692) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 1204359) (lf 3195235) (lf 9076861023945032040484) (lf 1204359)) (node (lf 11611234443) (lf 100067101294636) (lf 11611234443) (lf 11611234443)) (node (lf 128106595131529) (lf 9298113888429124780108) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040943787) (lf 1130534362313244752) (lf 16040943787) (lf 16040943787))) (node (node (lf 1138699) (lf 13087637548) (lf 1098979471933358136) (lf 1138699)) (node (lf 12282405043) (lf 139652204838996) (lf 12282405043) (lf 12282405043)) (node (lf 53331750363153) (lf 1130511268005314572) (lf 53331750363153) (lf 53331750363153)) (node (lf 13724936101522781798484) (lf 882780298453483528) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 11879456909) (lf 864790095440904244) (lf 11879456909) (lf 11879456909)) (node (lf 12416639157) (lf 864790088797028392) (lf 12416639157) (lf 12416639157)) (node (lf 1810635) (lf 1107970730417373204) (lf 1810635) (lf 1810635)) (node (lf 16980549869) (lf 96766553276430) (lf 16980549869) (lf 16980549869))) (node (node (lf 1302559) (lf 774698308261478416) (lf 1302559) (lf 1302559)) (node (lf 1441187619047702584) (lf 918829989012013102) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1892515) (lf 1130538757541249062) (lf 1892515) (lf 1892515)) (node (lf 3211559) (lf 6789149499130388987926) (lf 3211559) (lf 3211559)))) (node (node (node (lf 2483200005) (lf 3408241) (lf 9076626837863919976486) (lf 2483200005)) (node (lf 130304007577765) (lf 117659421818926) (lf 130304007577765) (lf 130304007577765)) (node (lf 44535388872717) (lf 137998775836694) (lf 44535388872717) (lf 44535388872717)) (node (lf 139104127393965) (lf 1108015261108060268) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 95117487743109) (lf 14228676692) (lf 1044942872669372484) (lf 95117487743109)) (node (lf 99517816152213) (lf 86868935114782) (lf 99517816152213) (lf 99517816152213)) (node (lf 14430134419) (lf 738668406630473742) (lf 14430134419) (lf 14430134419)) (node (lf 139104664330421) (lf 6051171644292049518604) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1243039680132456466) (lf 963880284506996808) (lf 1243039680132456466) (lf 1243039680132456466)) (node (lf 1548459) (lf 1135017065582231592) (lf 1548459) (lf 1548459)) (node (lf 8389402717) (lf 1062934734277804054) (lf 8389402717) (lf 8389402717)) (node (lf 2072769) (lf 792716007721582612) (lf 2072769) (lf 2072769))) (node (node (lf 303139) (lf 9297969740255699828752) (lf 303139) (lf 303139)) (node (lf 614467) (lf 9298077846437966217268) (lf 614467) (lf 614467)) (node (lf 6778560549) (lf 138005085290612) (lf 6778560549) (lf 6778560549)) (node (lf 3211577) (lf 9002839852772854530070) (lf 3211577) (lf 3211577)))) (node (node (node (lf 2617319431) (lf 3375485) (lf 9076897053841562697766) (lf 2617319431)) (node (lf 11142328850567594819598) (lf 109963377180726) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 8707854109071898132676) (lf 138000521560072) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8523735147) (lf 7231790284410349322248) (lf 8523735147) (lf 8523735147))) (node (node (lf 3154370575) (lf 17047249022) (lf 9003056057440805912656) (lf 3154370575)) (node (lf 65424767508519) (lf 8264961087021922041886) (lf 65424767508519) (lf 65424767508519)) (node (lf 9003002017000365523092) (lf 1044920335231418382) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17114783959) (lf 1107962482066505740) (lf 17114783959) (lf 17114783959))) (node (node (lf 10256777044238822162438) (lf 123158389456992) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 4362575917) (lf 7527082324569524437036) (lf 4362575917) (lf 4362575917)) (node (lf 6376054815) (lf 90170355925028) (lf 6376054815) (lf 6376054815)) (node (lf 3547567) (lf 747678906701889556) (lf 3547567) (lf 3547567))) (node (node (lf 1026919682631049378) (lf 963849492611383312) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 125908377215173) (lf 963870383332311094) (lf 125908377215173) (lf 125908377215173)) (node (lf 7047274535) (lf 1107986673805738040) (lf 7047274535) (lf 7047274535)) (node (lf 3293509) (lf 7674593222366639472676) (lf 3293509) (lf 3293509)))) (node (node (node (lf 22541129293831) (lf 878288798419763216) (lf 1044949474571255888) (lf 22541129293831)) (node (lf 8781442908838841073806) (lf 116561655005256) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1712209) (lf 1130537656016338952) (lf 1712209) (lf 1712209)) (node (lf 1657386792662171752) (lf 8781397851398063046664) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 44531361882121) (lf 123158389325864) (lf 44531361882121) (lf 44531361882121)) (node (lf 135801968320663) (lf 9298122870339612098590) (lf 135801968320663) (lf 135801968320663)) (node (lf 135254830145686) (lf 138000521658388) (lf 135254830145686) (lf 135254830145686)) (node (lf 2007225) (lf 6125057700878335901710) (lf 2007225) (lf 2007225))) (node (node (lf 1237141) (lf 9664593936) (lf 1237141) (lf 1237141)) (node (lf 8523358271) (lf 7379508373079091216430) (lf 8523358271) (lf 8523358271)) (node (lf 1843421) (lf 828753601303609382) (lf 1843421) (lf 1843421)) (node (lf 3277077) (lf 9076626827968315326484) (lf 3277077) (lf 3277077))) (node (node (lf 8486322024707295297670) (lf 138549069316126) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57729796874311) (lf 7822338331533634011208) (lf 57729796874311) (lf 57729796874311)) (node (lf 13282160193960349040712) (lf 114359611818054) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3277145) (lf 9002839860469435924516) (lf 3277145) (lf 3277145)))))) (node (node (node (node (node (lf 155653) (lf 3473755) (lf 1044925280483328036) (lf 155653)) (node (lf 57728185999399) (lf 12885426216) (lf 57728185999399) (lf 57728185999399)) (node (lf 5436416069) (lf 9298113886230101524552) (lf 5436416069) (lf 5436416069)) (node (lf 13282160193960214593576) (lf 138004547862598) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 9740205138888510980100) (lf 900827137522073616) (lf 1071986465498316908) (lf 9740205138888510980100)) (node (lf 97318524526737) (lf 139651399532616) (lf 97318524526737) (lf 97318524526737)) (node (lf 7583965257) (lf 698139315498287116) (lf 7583965257) (lf 7583965257)) (node (lf 7986913395) (lf 96766150623240) (lf 7986913395) (lf 7986913395))) (node (node (lf 9731956877) (lf 810742501865848876) (lf 9731956877) (lf 9731956877)) (node (lf 9076653869361651826838) (lf 1144001175227334686) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1549291054145634376) (lf 85222083837972) (lf 1549291054145634376) (lf 1549291054145634376)) (node (lf 1024123) (lf 7674584203072756809742) (lf 1024123) (lf 1024123))) (node (node (lf 12416376969) (lf 7379409277394614468624) (lf 12416376969) (lf 12416376969)) (node (lf 8523341871) (lf 7379562416274619760686) (lf 8523341871) (lf 8523341871)) (node (lf 942183) (lf 137999849930790) (lf 942183) (lf 942183)) (node (lf 3359007) (lf 9076861015148939018260) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1597579) (lf 3211625) (lf 96768163889190) (lf 1597579)) (node (lf 1417261) (lf 117659287601196) (lf 1417261) (lf 1417261)) (node (lf 127556839309448) (lf 9298167931624653324364) (lf 127556839309448) (lf 127556839309448)) (node (lf 68727060930637) (lf 1071984265065775208) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 11476787339) (lf 13087703092) (lf 9002947957855609290808) (lf 11476787339)) (node (lf 16308920467) (lf 15033303136) (lf 16308920467) (lf 16308920467)) (node (lf 123709085556881) (lf 1044920335097200652) (lf 123709085556881) (lf 123709085556881)) (node (lf 16443662549) (lf 1062924286098456584) (lf 16443662549) (lf 16443662549))) (node (node (lf 114910844559497) (lf 1144013272338382900) (lf 114910844559497) (lf 114910844559497)) (node (lf 1515701) (lf 1135006070465789992) (lf 1515701) (lf 1515701)) (node (lf 2056415) (lf 1130494776001740822) (lf 2056415) (lf 2056415)) (node (lf 14093884496544365527102) (lf 882783596988366862) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 86441664369572064459407374) (lf 7084333429808762830864) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 175926223011896) (lf 7822239241346715402292) (lf 175926223011896) (lf 175926223011896)) (node (lf 8929278100447367282850) (lf 11812429894) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3457325) (lf 828759098526203926) (lf 3457325) (lf 3457325)))) (node (node (node (lf 11074084997) (lf 3277173) (lf 1044926379994955814) (lf 11074084997)) (node (lf 6936768500368374268044) (lf 100067638165556) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 114912724082885) (lf 698136016694919176) (lf 114912724082885) (lf 114912724082885)) (node (lf 9298226494919463764140) (lf 1108016360619688046) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 7527046280383705464964) (lf 15033720928) (lf 1044949469739221062) (lf 7527046280383705464964)) (node (lf 134702591025317) (lf 7895981169550786134046) (lf 134702591025317) (lf 134702591025317)) (node (lf 7852433477) (lf 1130494775464869902) (lf 7852433477) (lf 7852433477)) (node (lf 69826975162455) (lf 675616914617319436) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 117110136283283) (lf 112163273179212) (lf 117110136283283) (lf 117110136283283)) (node (lf 1564827) (lf 1144026463994478632) (lf 1564827) (lf 1564827)) (node (lf 15101305037) (lf 1130537656955863062) (lf 15101305037) (lf 15101305037)) (node (lf 3195139) (lf 792723704303091732) (lf 3195139) (lf 3195139))) (node (node (lf 1368227) (lf 864770300809052176) (lf 1368227) (lf 1368227)) (node (lf 1613893) (lf 9371900851529957670964) (lf 1613893) (lf 1613893)) (node (lf 16443613413) (lf 101165472202808) (lf 16443613413) (lf 16443613413)) (node (lf 3350935) (lf 1098960780235685910) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2617434119) (lf 3539325) (lf 1071957878195994680) (lf 2617434119)) (node (lf 105015240155279) (lf 12214730806) (lf 105015240155279) (lf 105015240155279)) (node (lf 8707854109071898083468) (lf 85221278531592) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 140203773452463) (lf 6125057697579801018376) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 96217938911367) (lf 1144021518340046878) (lf 9076897092324469669996) (lf 96217938911367)) (node (lf 93696104730989123407855638) (lf 7896107270340352737310) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 7986667591) (lf 1130534357884059662) (lf 7986667591) (lf 7986667591)) (node (lf 140204310421719) (lf 9076861010750892507148) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 14429642899) (lf 9664004112) (lf 14429642899) (lf 14429642899)) (node (lf 12953559221) (lf 8264961094718503436332) (lf 12953559221) (lf 12953559221)) (node (lf 17114603743) (lf 1044925283906158628) (lf 17114603743) (lf 17114603743)) (node (lf 3293449) (lf 828759098391986196) (lf 3293449) (lf 3293449))) (node (node (lf 30239724216359) (lf 94568603549726) (lf 30239724216359) (lf 30239724216359)) (node (lf 7822338331541218279556) (lf 7896107289032050409536) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7986798631) (lf 1130517868833275972) (lf 7986798631) (lf 7986798631)) (node (lf 3293511) (lf 828759099465728036) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375457) (lf 1107975676206039076) (lf 77978150488493595035746308)) (node (lf 57727112224777) (lf 14362001448) (lf 57727112224777) (lf 57727112224777)) (node (lf 57729259970569) (lf 9371909869724328706120) (lf 57729259970569) (lf 57729259970569)) (node (lf 1925227) (lf 135250333057094) (lf 1925227) (lf 1925227))) (node (node (lf 9740205152083120300036) (lf 10940039198) (lf 882806686732550200) (lf 9740205152083120300036)) (node (lf 864788446912544912) (lf 13691125836) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 7583965201) (lf 1130493675819008012) (lf 7583965201) (lf 7583965201)) (node (lf 16577880243) (lf 1107982274484158472) (lf 16577880243) (lf 16577880243))) (node (node (lf 97316511015049) (lf 1008900885470511148) (lf 97316511015049) (lf 97316511015049)) (node (lf 31339772813353) (lf 963864884028997672) (lf 31339772813353) (lf 31339772813353)) (node (lf 778333) (lf 1130531059751780372) (lf 778333) (lf 778333)) (node (lf 2089211) (lf 792724803412082702) (lf 2089211) (lf 2089211))) (node (node (lf 1515657) (lf 864770297587630096) (lf 1515657) (lf 1515657)) (node (lf 12819292335) (lf 7822320302841473335342) (lf 12819292335) (lf 12819292335)) (node (lf 1925349) (lf 1062940781927301158) (lf 1925349) (lf 1925349)) (node (lf 3522847) (lf 792723704437309462) (lf 3522847) (lf 3522847)))) (node (node (node (lf 872488965) (lf 3391851) (lf 1107982276497424422) (lf 872488965)) (node (lf 11068532865973856059404) (lf 139649520484396) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 630859) (lf 9371909876321398472788) (lf 630859) (lf 630859)) (node (lf 110016382146554406048989228) (lf 1108013062084804712) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 24740152582155) (lf 12885450816) (lf 9003056044246666379320) (lf 24740152582155)) (node (lf 31339638464533) (lf 17046683760) (lf 31339638464533) (lf 31339638464533)) (node (lf 123159329702032) (lf 1071941932861472780) (lf 123159329702032) (lf 123159329702032)) (node (lf 16980549845) (lf 8560226073697495678984) (lf 16980549845) (lf 16980549845))) (node (node (lf 5570224147) (lf 1008906383028650038) (lf 5570224147) (lf 5570224147)) (node (lf 499739) (lf 100063074762792) (lf 499739) (lf 499739)) (node (lf 1728667) (lf 1130504671606538262) (lf 1728667) (lf 1728667)) (node (lf 9408965512754617893054) (lf 1071934784022298638) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1581215) (lf 783705507516235792) (lf 1581215) (lf 1581215)) (node (lf 12953559217) (lf 7822284277342989189172) (lf 12953559217) (lf 12953559217)) (node (lf 7047258181) (lf 127555161251944) (lf 7047258181) (lf 7047258181)) (node (lf 3457327) (lf 1062946279149895702) (lf 3457327) (lf 3457327)))) (node (node (node (lf 13221601413) (lf 3252619) (lf 1107976775717666854) (lf 13221601413)) (node (lf 1433647) (lf 116560312827956) (lf 1433647) (lf 1433647)) (node (lf 130306155323589) (lf 698140414741495816) (lf 130306155323589) (lf 130306155323589)) (node (lf 7584211051) (lf 630578719320277000) (lf 7584211051) (lf 7584211051))) (node (node (lf 1171471) (lf 917571) (lf 1107999865461932102) (lf 1171471)) (node (lf 9002857885867424759972) (lf 7379481342685233922078) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 117112149942421) (lf 1130504671069667342) (lf 117112149942421) (lf 117112149942421)) (node (lf 13798732086116386258998) (lf 6789140486433576091660) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 117110136283269) (lf 963886879429279828) (lf 117110136283269) (lf 117110136283269)) (node (lf 2056371) (lf 1135023662652096552) (lf 2056371) (lf 2056371)) (node (lf 1826911) (lf 1130494776941264932) (lf 1826911) (lf 1826911)) (node (lf 3293443) (lf 7674584206371291693076) (lf 3293443) (lf 3293443))) (node (node (lf 29140078370853) (lf 900799097828081680) (lf 29140078370853) (lf 29140078370853)) (node (lf 97926681115943860034904130) (lf 8265006136212335362102) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 16443547813) (lf 1044936279022436408) (lf 16443547813) (lf 16443547813)) (node (lf 3506497) (lf 9076843001849941131286) (lf 3506497) (lf 3506497)))) (node (node (node (lf 10134560903) (lf 3441023) (lf 936856486444400708) (lf 10134560903)) (node (lf 131403384971407) (lf 112163071557696) (lf 131403384971407) (lf 131403384971407)) (node (lf 7449698375) (lf 1044920334828765192) (lf 7449698375) (lf 7449698375)) (node (lf 139654017663150) (lf 9002749773083725561864) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 783713206245908618) (lf 109964249595944) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 135802102669479) (lf 9371846796239801221150) (lf 135802102669479) (lf 135802102669479)) (node (lf 65426780905495) (lf 698140415546802196) (lf 65426780905495) (lf 65426780905495)) (node (lf 2023669) (lf 666610814874189838) (lf 2023669) (lf 2023669))) (node (node (lf 12282159239) (lf 100065222246416) (lf 12282159239) (lf 12282159239)) (node (lf 16980091061) (lf 7822338316140471222316) (lf 16980091061) (lf 16980091061)) (node (lf 1843297) (lf 1071946881670430756) (lf 1843297) (lf 1843297)) (node (lf 3244301) (lf 7231952420594004721684) (lf 3244301) (lf 3244301))) (node (node (lf 88859811120685952352403462) (lf 105563719991326) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5839069255) (lf 9371846814931498893376) (lf 5839069255) (lf 5839069255)) (node (lf 15638257831) (lf 1130533261996294212) (lf 15638257831) (lf 15638257831)) (node (lf 3490125) (lf 1044931881579905060) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 1335429) (lf 3514795) (lf 9002947946860493013028) (lf 1335429)) (node (lf 3020251147) (lf 17046683688) (lf 3020251147) (lf 3020251147)) (node (lf 7047028745) (lf 1144024264971518024) (lf 7047028745) (lf 7047028745)) (node (lf 15906726091) (lf 1062963871671484496) (lf 15906726091) (lf 15906726091))) (node (node (lf 13490004101) (lf 1597480) (lf 1044936275599605816) (lf 13490004101)) (node (lf 3691421747) (lf 123159530176596) (lf 3691421747) (lf 3691421747)) (node (lf 53331750395921) (lf 828747552983023628) (lf 53331750395921) (lf 53331750395921)) (node (lf 68727329415221) (lf 8781478916191355863048) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 9731940489) (lf 810743601377476654) (lf 9731940489) (lf 9731940489)) (node (lf 1405154423445291048) (lf 95665028186152) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 104576584825608356753915930) (lf 1130534358286712852) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 14020088513050675347516) (lf 8560036925811680657422) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1302683) (lf 6420241635954756255760) (lf 1302683) (lf 1302683)) (node (lf 17114325167) (lf 9298059828740921819182) (lf 17114325167) (lf 17114325167)) (node (lf 1925351) (lf 1098969578946330662) (lf 1925351) (lf 1925351)) (node (lf 3309861) (lf 8560027923010472411158) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1409392645) (lf 3162479) (lf 8560118003799113007142) (lf 1409392645)) (node (lf 95119232770189) (lf 109962840309806) (lf 95119232770189) (lf 95119232770189)) (node (lf 1679437) (lf 9298167937122211463254) (lf 1679437) (lf 1679437)) (node (lf 139104127590605) (lf 1099008061853302892) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 95117487743115) (lf 13691543628) (lf 9076870042139403075640) (lf 95117487743115)) (node (lf 64324987297813) (lf 819741997224230942) (lf 64324987297813) (lf 64324987297813)) (node (lf 16309199059) (lf 1107970729880502284) (lf 16309199059) (lf 16309199059)) (node (lf 16443416757) (lf 9003083039456151584776) (lf 16443416757) (lf 16443416757))) (node (node (lf 7748434236364146507923) (lf 954873077803057187) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 94905178124558540946620442) (lf 963880277192015912) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1810525) (lf 1130517865746268182) (lf 1810525) (lf 1810525)) (node (lf 2089185) (lf 9076734911060837531662) (lf 2089185) (lf 2089185))) (node (node (lf 1843345) (lf 7527082309176361648144) (lf 1843345) (lf 1843345)) (node (lf 1581233) (lf 9298059832039456702516) (lf 1581233) (lf 1581233)) (node (lf 7315693605) (lf 130853696135278) (lf 7315693605) (lf 7315693605)) (node (lf 3359031) (lf 828744799506333718) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1105927) (lf 3449251) (lf 9076861025044543668262) (lf 1105927)) (node (lf 11142328850567594852390) (lf 138550545711156) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 130306960629957) (lf 747682759421771784) (lf 130306960629957) (lf 130306960629957)) (node (lf 8523751535) (lf 9076437670186895654920) (lf 8523751535) (lf 8523751535))) (node (node (lf 3154255887) (lf 16913031292) (lf 1108015258624950342) (lf 3154255887)) (node (lf 1499191) (lf 7527082316872943042590) (lf 1499191) (lf 1499191)) (node (lf 990909030104334484) (lf 137998239318030) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16577880279) (lf 936845488912203788) (lf 16577880279) (lf 16577880279))) (node (node (lf 47830836371475) (lf 1144030866671910996) (lf 47830836371475) (lf 47830836371475)) (node (lf 9224227824150015983770) (lf 1135030259721961512) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6510338079) (lf 1130504672546062372) (lf 6510338079) (lf 6510338079)) (node (lf 3416479) (lf 792724803814735892) (lf 3416479) (lf 3416479))) (node (node (lf 99517413499013) (lf 9371864802941729341456) (lf 99517413499013) (lf 99517413499013)) (node (lf 117111747322053) (lf 918834387058524214) (lf 117111747322053) (lf 117111747322053)) (node (lf 7449944167) (lf 1071957876786708536) (lf 7449944167) (lf 7449944167)) (node (lf 3195205) (lf 6789149506826970382372) (lf 3195205) (lf 3195205)))) (node (node (node (lf 11208417415) (lf 10939924496) (lf 129754184122438) (lf 11208417415)) (node (lf 131404458745999) (lf 12885819456) (lf 131404458745999) (lf 131404458745999)) (node (lf 12322848423588385046542) (lf 1071941932593037320) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 62129856946257) (lf 7231871349203642138632) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 9346855575561) (lf 116561319460904) (lf 9346855575561) (lf 9346855575561)) (node (lf 135801968418967) (lf 7896161313535881281566) (lf 135801968418967) (lf 135801968418967)) (node (lf 122060220809366) (lf 747682760227078164) (lf 122060220809366) (lf 122060220809366)) (node (lf 2023609) (lf 675618014128947214) (lf 2023609) (lf 2023609))) (node (node (lf 100615985488007) (lf 116557896908816) (lf 100615985488007) (lf 100615985488007)) (node (lf 4362592311) (lf 9298113870836938735660) (lf 4362592311) (lf 4362592311)) (node (lf 15101321425) (lf 1130538757407031332) (lf 15101321425) (lf 15101321425)) (node (lf 3522833) (lf 8707691946493453205524) (lf 3522833) (lf 3522833))) (node (node (lf 1035927981531652258) (lf 117658348077086) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 57729259987013) (lf 963875880890449984) (lf 57729259987013) (lf 57729259987013)) (node (lf 1108016365787996326) (lf 1130537660042870852) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 3539279) (lf 828752496087728164) (lf 3539279) (lf 3539279))))) (node (node (node (node (lf 1335431) (lf 3228003) (lf 9003083054849314373668) (lf 1335431)) (node (lf 15772000427) (lf 105564659515436) (lf 15772000427) (lf 15772000427)) (node (lf 128107132035209) (lf 9371900864724097204300) (lf 128107132035209) (lf 128107132035209)) (node (lf 9224444023324234301610) (lf 1130537660848177232) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1006739467) (lf 11678277678) (lf 1107986671322316856) (lf 1006739467)) (node (lf 12148170899) (lf 123159664394326) (lf 12148170899) (lf 12148170899)) (node (lf 62127843385361) (lf 85221546967052) (lf 62127843385361) (lf 62127843385361)) (node (lf 13724936101522781667380) (lf 7674728314962298044424) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 14026940557) (lf 954870335466537012) (lf 14026940557) (lf 14026940557)) (node (lf 12416639157) (lf 900818886352863272) (lf 12416639157) (lf 12416639157)) (node (lf 2056413) (lf 1130538756333289492) (lf 2056413) (lf 2056413)) (node (lf 9335178535360133824700) (lf 936845489046421518) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 10551816850382935736334) (lf 9297933711458680799248) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1441187619047702584) (lf 7896161322331974303790) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1990891) (lf 101166882185272) (lf 1990891) (lf 1990891)) (node (lf 3260711) (lf 747680006213517334) (lf 3260711) (lf 3260711)))) (node (node (node (lf 4630683653) (lf 3457393) (lf 882796791127900198) (lf 4630683653)) (node (lf 103915728511117) (lf 123156980039726) (lf 103915728511117) (lf 103915728511117)) (node (lf 59928820162573) (lf 11812429947) (lf 59928820162573) (lf 59928820162573)) (node (lf 1135037413930598604) (lf 1108015258960576620) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 112711552868493) (lf 14362001443) (lf 8560226106682844512324) (lf 112711552868493)) (node (lf 134702322573477) (lf 1144001175226744862) (lf 134702322573477) (lf 134702322573477)) (node (lf 16309182611) (lf 738675560569667598) (lf 16309182611) (lf 16309182611)) (node (lf 9298262528114529304756) (lf 792711609138135052) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 10182981059645083369476) (lf 954875276826345507) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1548443) (lf 1144024264971190312) (lf 1548443) (lf 1548443)) (node (lf 6241820749) (lf 1130533258909286422) (lf 6241820749) (lf 6241820749)) (node (lf 1843393) (lf 675621312663830548) (lf 1843393) (lf 1843393))) (node (node (lf 319523) (lf 9371756716550672252944) (lf 319523) (lf 319523)) (node (lf 680003) (lf 7896161325630509187124) (lf 680003) (lf 680003)) (node (lf 15906709733) (lf 135251742646390) (lf 15906709733) (lf 15906709733)) (node (lf 3277113) (lf 9076626829067826954262) (lf 3277113) (lf 3277113)))) (node (node (node (lf 4764803079) (lf 3391869) (lf 882806693846089784) (lf 4764803079)) (node (lf 97318524510375) (lf 112162400469046) (lf 97318524510375) (lf 97318524510375)) (node (lf 8117504253868195217548) (lf 828747552714588168) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 69826438324271) (lf 666607516339306504) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 81604190059559036492267526) (lf 878297595452440606) (lf 9003074071839315427408) (lf 81604190059559036492267526)) (node (lf 65424767508503) (lf 9371765731446508404766) (lf 65424767508503) (lf 65424767508503)) (node (lf 1098999269653250196) (lf 1130531059349127182) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 17114783927) (lf 8560226075896518934540) (lf 17114783927) (lf 17114783927))) (node (node (lf 10256777044239291965446) (lf 1144037461594194016) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 8389140541) (lf 7822230229749414133804) (lf 8389140541) (lf 8389140541)) (node (lf 1040479) (lf 137999715713060) (lf 1040479) (lf 1040479)) (node (lf 3383707) (lf 8560036929110215540756) (lf 3383707) (lf 3383707))) (node (node (lf 1026915284114751620) (lf 1134986279256981520) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 117111478853765) (lf 9371909859828724056118) (lf 117111478853765) (lf 117111478853765)) (node (lf 7986864231) (lf 1130538758749208632) (lf 7986864231) (lf 7986864231)) (node (lf 3342661) (lf 8560036937906308562980) (lf 3342661) (lf 3342661)))) (node (node (node (lf 40133315338247) (lf 89619861667856) (lf 1062963873080770640) (lf 40133315338247)) (node (lf 8781505959783715651726) (lf 117661166649416) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 6510223437) (lf 1107970729612066824) (lf 6510223437) (lf 6510223437)) (node (lf 1657386792662171728) (lf 9002758780282980319240) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 1225023080250851340) (lf 10939662376) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 7010591510958326464662) (lf 9371909846634584522782) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1108007568553951382) (lf 828747553519894548) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16443580601) (lf 792723703900438542) (lf 16443580601) (lf 16443580601))) (node (node (lf 10134659209) (lf 138548129792016) (lf 10134659209) (lf 10134659209)) (node (lf 4228309039) (lf 7822230230848925761582) (lf 4228309039) (lf 4228309039)) (node (lf 1843409) (lf 1130504672680280102) (lf 1843409) (lf 1843409)) (node (lf 3162391) (lf 9076680871163843870740) (lf 3162391) (lf 3162391))) (node (node (lf 31338833174565) (lf 139648580960286) (lf 31338833174565) (lf 31338833174565)) (node (lf 44535120453641) (lf 7896125307828606435400) (lf 44535120453641) (lf 44535120453641)) (node (lf 13282160193960349040680) (lf 138002668585030) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3293529) (lf 9076626836764408348708) (lf 3293529) (lf 3293529)))))) (node (node (node (node (node (lf 155655) (lf 3490139) (lf 1062939679261245476) (lf 155655)) (node (lf 57727112241161) (lf 13422362664) (lf 57727112241161) (lf 57727112241161)) (node (lf 57729796874309) (lf 9371900862525073948744) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638257865) (lf 130852286480454) (lf 15638257865) (lf 15638257865))) (node (node (lf 79791760605864921497911300) (lf 918841536031588368) (lf 1108015262517346412) (lf 79791760605864921497911300)) (node (lf 106114751766673) (lf 116561923440716) (lf 106114751766673) (lf 106114751766673)) (node (lf 5436416017) (lf 1130484879725854732) (lf 5436416017) (lf 5436416017)) (node (lf 16577896691) (lf 936845488643768328) (lf 16577896691) (lf 16577896691))) (node (node (lf 97316511015053) (lf 918828892922937388) (lf 97316511015053) (lf 97316511015053)) (node (lf 9076653868811560468630) (lf 9372080983420424912926) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 189121772027976) (lf 137998641971220) (lf 189121772027976) (lf 189121772027976)) (node (lf 1040507) (lf 8560027918612425900046) (lf 1040507) (lf 1040507))) (node (node (lf 1220745) (lf 783705503087001616) (lf 1220745) (lf 1220745)) (node (lf 8523341855) (lf 7822284274044454305838) (lf 8523341855) (lf 8523341855)) (node (lf 843811) (lf 1130517866820010022) (lf 843811) (lf 843811)) (node (lf 3408159) (lf 9076870022348193775636) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1597587) (lf 3260777) (lf 936845490657034278) (lf 1597587)) (node (lf 59926403915789) (lf 123156845821996) (lf 59926403915789) (lf 59926403915789)) (node (lf 127557309112456) (lf 1135019264605814860) (lf 127557309112456) (lf 127557309112456)) (node (lf 68727060930605) (lf 1130534363923857512) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 13624270987) (lf 12215148598) (lf 9076734934150581715000) (lf 13624270987)) (node (lf 8929043885775664726162) (lf 138553498501216) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1008921229187940496) (lf 1130531059214909452) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 16443662517) (lf 1071931485487415304) (lf 16443662517) (lf 16443662517))) (node (node (lf 14027202705) (lf 864791194952532022) (lf 14027202705) (lf 14027202705)) (node (lf 1581241) (lf 1144013269854748712) (lf 1581241) (lf 1581241)) (node (lf 1826971) (lf 96767426347030) (lf 1826971) (lf 1826971)) (node (lf 17114783983) (lf 936826793187917838) (lf 17114783983) (lf 17114783983))) (node (node (lf 10671546511) (lf 7379481334988652527632) (lf 10671546511) (lf 10671546511)) (node (lf 106115691389105) (lf 7896026217641687826484) (lf 106115691389105) (lf 106115691389105)) (node (lf 1876069) (lf 16845766726) (lf 1876069) (lf 1876069)) (node (lf 3522861) (lf 96767090147350) (lf 3522861) (lf 3522861)))) (node (node (node (lf 13221568645) (lf 3309941) (lf 1062940778772873254) (lf 13221568645)) (node (lf 8707709976289488486564) (lf 105565196386356) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 130305886871749) (lf 1130481580922486792) (lf 130305886871749) (lf 130305886871749)) (node (lf 1135037413527748780) (lf 1130538762373087342) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 918828891648401546) (lf 15033172035) (lf 1062963868517138502) (lf 918828891648401546)) (node (lf 103915996881045) (lf 8264916051025648255006) (lf 103915996881045) (lf 103915996881045)) (node (lf 5704818709) (lf 96767426281486) (lf 5704818709) (lf 5704818709)) (node (lf 69826975162423) (lf 9076473701182937939980) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 12147925125) (lf 1135019269370642508) (lf 12147925125) (lf 12147925125)) (node (lf 2056383) (lf 963886874261880872) (lf 2056383) (lf 2056383)) (node (lf 14832804045) (lf 1107970730551590934) (lf 14832804045) (lf 14832804045)) (node (lf 3219847) (lf 6789140490831622602772) (lf 3219847) (lf 3219847))) (node (node (lf 1400995) (lf 9371810759746200797200) (lf 1400995) (lf 1400995)) (node (lf 46734412161093) (lf 1008905280094470196) (lf 46734412161093) (lf 46734412161093)) (node (lf 15906676933) (lf 138001057890360) (lf 15906676933) (lf 15906676933)) (node (lf 3375425) (lf 8560226081394077073430) (lf 3375425) (lf 3375425)))) (node (node (node (lf 4764917767) (lf 3359103) (lf 1098979475960266808) (lf 4764917767)) (node (lf 131404458762415) (lf 138550679928886) (lf 131404458762415) (lf 131404458762415)) (node (lf 7449747527) (lf 137997836664840) (lf 7449747527) (lf 7449747527)) (node (lf 139654017663206) (lf 792723703497785352) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 6420178585566483398790) (lf 94568939094056) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 101717107957927) (lf 8265042151815214858270) (lf 101717107957927) (lf 101717107957927)) (node (lf 5839052823) (lf 1098963530759962638) (lf 5839052823) (lf 5839052823)) (node (lf 140204310323415) (lf 6051198666989325418510) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 10671546503) (lf 94567664025616) (lf 10671546503) (lf 10671546503)) (node (lf 12953559213) (lf 7379562415175108132908) (lf 12953559213) (lf 12953559213)) (node (lf 17114587351) (lf 1130531060825522212) (lf 17114587351) (lf 17114587351)) (node (lf 3326217) (lf 96766955929620) (lf 3326217) (lf 3326217))) (node (node (lf 30239321546759) (lf 95668115193886) (lf 30239321546759) (lf 30239321546759)) (node (lf 8412634141899923931268) (lf 8265042170506912530496) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6912794663) (lf 1044942876092203076) (lf 6912794663) (lf 6912794663)) (node (lf 3342663) (lf 882802294994272292) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1106053) (lf 3408225) (lf 8560226089090658467876) (lf 1106053)) (node (lf 57728185999369) (lf 15033172008) (lf 57728185999369) (lf 57728185999369)) (node (lf 7047094345) (lf 9298167929425630068808) (lf 7047094345) (lf 7047094345)) (node (lf 7449976939) (lf 138005219033158) (lf 7449976939) (lf 7449976939))) (node (node (lf 9731907719) (lf 10603749406) (lf 9002893914660080746552) (lf 9731907719)) (node (lf 105564995960976) (lf 138552156323916) (lf 105564995960976) (lf 105564995960976)) (node (lf 53331750395977) (lf 1130494775330652172) (lf 53331750395977) (lf 53331750395977)) (node (lf 16309182643) (lf 7231952413996934955016) (lf 16309182643) (lf 16309182643))) (node (node (lf 11879456911) (lf 1008913530458210348) (lf 11879456911) (lf 11879456911)) (node (lf 35737953558569) (lf 1008900880973791272) (lf 35737953558569) (lf 35737953558569)) (node (lf 761931) (lf 1062934734143586324) (lf 761931) (lf 761931)) (node (lf 2056435) (lf 6789149494732342476814) (lf 2056435) (lf 2056435))) (node (node (lf 101165137297544) (lf 900799095143464976) (lf 101165137297544) (lf 101165137297544)) (node (lf 12819292319) (lf 7896107279136445759534) (lf 12819292319) (lf 12819292319)) (node (lf 1990885) (lf 1130533259983028262) (lf 1990885) (lf 1990885)) (node (lf 3178789) (lf 6789140491931134230550) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1409359877) (lf 3457387) (lf 7231952430489609371686) (lf 1409359877)) (node (lf 11068532865973856010252) (lf 98967723868206) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 15772262603) (lf 1008922872280514644) (lf 15772262603) (lf 15772262603)) (node (lf 139104127639757) (lf 1130538761970434152) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 42334217707533) (lf 13087801408) (lf 8781713129760258621496) (lf 42334217707533)) (node (lf 64325255864357) (lf 139654889193596) (lf 64325255864357) (lf 64325255864357)) (node (lf 1008921229187940496) (lf 1130534357749841932) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 16980549813) (lf 8707800026287440527368) (lf 16980549813) (lf 16980549813))) (node (node (lf 14161191059) (lf 1008913531129298998) (lf 14161191059) (lf 14161191059)) (node (lf 516139) (lf 1008911876090232872) (lf 516139) (lf 516139)) (node (lf 2056395) (lf 882790749182656534) (lf 2056395) (lf 2056395)) (node (lf 2089213) (lf 1107963581578133518) (lf 2089213) (lf 2089213))) (node (node (lf 1843359) (lf 9371729694952907980816) (lf 1843359) (lf 1843359)) (node (lf 1581245) (lf 8265006135112823734324) (lf 1581245) (lf 1581245)) (node (lf 7047258149) (lf 138004279984232) (lf 7047258149) (lf 7047258149)) (node (lf 3506479) (lf 1071953478404653078) (lf 3506479) (lf 3506479)))) (node (node (node (lf 11074183301) (lf 3277175) (lf 8560226090190170095654) (lf 11074183301)) (node (lf 25841409253391) (lf 117659824472116) (lf 25841409253391) (lf 25841409253391)) (node (lf 114912724033677) (lf 1130485978969063432) (lf 114912724033677) (lf 114912724033677)) (node (lf 62129856929839) (lf 7674476113383164837896) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 17043571204107) (lf 1597552) (lf 1071984262045827142) (lf 17043571204107)) (node (lf 9002857885867424759956) (lf 8264925058224903012382) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 121510330671253) (lf 882790748645785614) (lf 121510330671253) (lf 121510330671253)) (node (lf 13798700558169410289718) (lf 738667309400621068) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 954862087049461892) (lf 963886881576763476) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1400987) (lf 1144030862041055272) (lf 1400987) (lf 1400987)) (node (lf 6510338135) (lf 96768030367780) (lf 6510338135) (lf 6510338135)) (node (lf 3318163) (lf 8560027921910960783380) (lf 3318163) (lf 3318163))) (node (node (lf 88255274378863047984037892) (lf 9371846788543219826704) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 97926090784102505085681668) (lf 7822320307239519846454) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15369543845) (lf 1130531062167699512) (lf 15369543845) (lf 15369543845)) (node (lf 3522881) (lf 9076861016248450646038) (lf 3522881) (lf 3522881)))) (node (node (node (lf 11208302727) (lf 3473791) (lf 1044942877501489220) (lf 11208302727)) (node (lf 105015105872015) (lf 116561118134336) (lf 105015105872015) (lf 105015105872015)) (node (lf 7449862215) (lf 1130531058946473992) (lf 7449862215) (lf 7449862215)) (node (lf 139654017630382) (lf 9076536749378697986056) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 783713206245908614) (lf 112155286634531) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 135802102669463) (lf 7822338308443889827870) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804116164759) (lf 1130485979774369812) (lf 135804116164759) (lf 135804116164759)) (node (lf 16577896681) (lf 8559955861018387841038) (lf 16577896681) (lf 16577896681))) (node (node (lf 14429642887) (lf 105562780467216) (lf 14429642887) (lf 14429642887)) (node (lf 16980091053) (lf 8265060173910305767468) (lf 16980091053) (lf 16980091053)) (node (lf 6510338129) (lf 1130534359360454692) (lf 6510338129) (lf 6510338129)) (node (lf 3162383) (lf 828743699994705940) (lf 3162383) (lf 3162383))) (node (node (lf 100617059360903) (lf 109961766567966) (lf 100617059360903) (lf 100617059360903)) (node (lf 98531217821732469624815622) (lf 7822338327135587500096) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16577847527) (lf 1071964473856475204) (lf 16577847527) (lf 16577847527)) (node (lf 3539277) (lf 1071953479344177188) (lf 3539277) (lf 3539277))))) (node (node (node (node (lf 1597573) (lf 3539297) (lf 9076734923155465437220) (lf 1597573)) (node (lf 7181033515) (lf 95669054717996) (lf 7181033515) (lf 7181033515)) (node (lf 128107132035269) (lf 9372081006510169096264) (lf 128107132035269) (lf 128107132035269)) (node (lf 15906726059) (lf 1130533262801600592) (lf 15906726059) (lf 15906726059))) (node (node (lf 13490069641) (lf 11544059948) (lf 1062950674377523256) (lf 13490069641)) (node (lf 3691405331) (lf 14227996756) (lf 3691405331) (lf 3691405331)) (node (lf 62127843418129) (lf 1130504670935449612) (lf 62127843418129) (lf 62127843418129)) (node (lf 68727329300533) (lf 9002839845076273135624) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 97316510998665) (lf 1008901984982138926) (lf 97316510998665) (lf 97316510998665)) (node (lf 1405158271937331240) (lf 1144009971319816232) (lf 1405158271937331240) (lf 1405158271937331240)) (node (lf 1827037) (lf 1098963531162615828) (lf 1827037) (lf 1827037)) (node (lf 14020088513050675216444) (lf 9076545759876487626766) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 1269907) (lf 6641602564839673528336) (lf 1269907) (lf 1269907)) (node (lf 17114325151) (lf 9371846805035894243374) (lf 17114325151) (lf 17114325151)) (node (lf 1990887) (lf 1130537658029604902) (lf 1990887) (lf 1990887)) (node (lf 3326245) (lf 9076536757075279380502) (lf 3326245) (lf 3326245)))) (node (node (node (lf 2483134469) (lf 3285391) (lf 8781478932684030279718) (lf 2483134469)) (node (lf 103915728511141) (lf 112161863598126) (lf 103915728511141) (lf 103915728511141)) (node (lf 59928820162635) (lf 1135030259722092640) (lf 59928820162635) (lf 59928820162635)) (node (lf 139104127590573) (lf 1130537662727225452) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 112709673787531) (lf 13691805772) (lf 9076897063737167347768) (lf 112709673787531)) (node (lf 93089501971846011145191444) (lf 918821190502776862) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 14295916691) (lf 698139315632504846) (lf 14295916691) (lf 14295916691)) (node (lf 139104664461525) (lf 9076870015751124008968) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1220629) (lf 954873077803057219) (lf 1220629) (lf 1220629)) (node (lf 1564861) (lf 1008916274136809512) (lf 1564861) (lf 1564861)) (node (lf 6510321749) (lf 1044920335768289302) (lf 6510321749) (lf 6510321749)) (node (lf 2089153) (lf 9076861011850404134926) (lf 2089153) (lf 2089153))) (node (node (lf 1843393) (lf 7822230214356251344912) (lf 1843393) (lf 1843393)) (node (lf 565315) (lf 7822338320538517733428) (lf 565315) (lf 565315)) (node (lf 7852564549) (lf 138004682637422) (lf 7852564549) (lf 7852564549)) (node (lf 3424567) (lf 7674674279463350894614) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1006706695) (lf 3187075) (lf 9003083055948826001446) (lf 1006706695)) (node (lf 11142328842320922066958) (lf 139650057355316) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 121509793800333) (lf 1130494775062216712) (lf 121509793800333) (lf 121509793800333)) (node (lf 69826572574767) (lf 6124985639985762959368) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 2080497675) (lf 17046986878) (lf 8707908152260916215888) (lf 2080497675)) (node (lf 34638441930775) (lf 9371756724247253647390) (lf 34638441930775) (lf 34638441930775)) (node (lf 1098999269653364884) (lf 936833944174329870) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16577880247) (lf 936825693676290060) (lf 16577880247) (lf 16577880247))) (node (node (lf 47832447049751) (lf 117660831318102) (lf 47832447049751) (lf 47832447049751)) (node (lf 1548349) (lf 6715398563727063498796) (lf 1548349) (lf 1548349)) (node (lf 778327) (lf 882795697320525860) (lf 778327) (lf 778327)) (node (lf 3482023) (lf 6789149498030877360148) (lf 3482023) (lf 3482023))) (node (node (lf 125906229502117) (lf 954842293356625936) (lf 125906229502117) (lf 125906229502117)) (node (lf 125907840344261) (lf 9371864823832450269238) (lf 125907840344261) (lf 125907840344261)) (node (lf 7986815079) (lf 1130534360702631992) (lf 7986815079) (lf 7986815079)) (node (lf 3227973) (lf 7231871364596804927524) (lf 3227973) (lf 3227973)))) (node (node (node (lf 747680011046158471) (lf 9664225296) (lf 130853695766598) (lf 747680011046158471)) (node (lf 7010555477762724118670) (lf 138551351017536) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 12322920488879407054862) (lf 1130534357481406472) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 62129856913489) (lf 747672309632122888) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 44531361898509) (lf 117653515862051) (lf 44531361898509) (lf 44531361898509)) (node (lf 105015642742935) (lf 8265096195010743402526) (lf 105015642742935) (lf 105015642742935)) (node (lf 1108007568553951382) (lf 1130494775867523092) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16577798329) (lf 7674521152677973508110) (lf 16577798329) (lf 16577798329))) (node (node (lf 118209782210711) (lf 117657408552976) (lf 118209782210711) (lf 118209782210711)) (node (lf 4362592303) (lf 1008900882047959084) (lf 4362592303) (lf 4362592303)) (node (lf 1843423) (lf 96768164585510) (lf 1843423) (lf 1843423)) (node (lf 3178773) (lf 8781478922788425629716) (lf 3178773) (lf 3178773))) (node (node (lf 1035923583015338118) (lf 123155906297886) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 40136939708425) (lf 9298122889031309770816) (lf 40136939708425) (lf 40136939708425)) (node (lf 1908841) (lf 1107993270875504708) (lf 1908841) (lf 1908841)) (node (lf 3178841) (lf 7674674287159932289060) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 1597575) (lf 3260771) (lf 9076897052742051069988) (lf 1597575)) (node (lf 11745452171) (lf 109962706092076) (lf 11745452171) (lf 11745452171)) (node (lf 127557309112516) (lf 8265105227498765598796) (lf 127557309112516) (lf 127557309112516)) (node (lf 1941613) (lf 1130538760359821392) (lf 1941613) (lf 1941613))) (node (node (lf 5033271307) (lf 11677491246) (lf 8560226100085774745656) (lf 5033271307)) (node (lf 16308936883) (lf 14362214486) (lf 16308936883) (lf 16308936883)) (node (lf 62128917192721) (lf 137998105100300) (lf 62128917192721) (lf 62128917192721)) (node (lf 13724904574675183108148) (lf 8560172030501967134728) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 114910844559501) (lf 1008905283517022260) (lf 114910844559501) (lf 114910844559501)) (node (lf 1515703) (lf 954862082686615592) (lf 1515703) (lf 1515703)) (node (lf 1810587) (lf 738675561106538518) (lf 1810587) (lf 1810587)) (node (lf 2089087) (lf 1071953477867782158) (lf 2089087) (lf 2089087))) (node (node (lf 10551960965571011592206) (lf 9371720687753653223440) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1441187619047702584) (lf 954858786031042606) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1925315) (lf 138001058758712) (lf 1925315) (lf 1925315)) (node (lf 3309863) (lf 7674593214670058078230) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4630814725) (lf 3482023) (lf 8781532975879558823974) (lf 4630814725)) (node (lf 130304812916909) (lf 11677859886) (lf 130304812916909) (lf 130304812916909)) (node (lf 59928551661581) (lf 138004682096667) (lf 59928551661581) (lf 59928551661581)) (node (lf 1135037413930598572) (lf 1130538762238869612) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 112711552835717) (lf 14362632278) (lf 8707800059272789360708) (lf 112711552835717)) (node (lf 134702322573461) (lf 6715389548831227346974) (lf 134702322573461) (lf 134702322573461)) (node (lf 8929188018558074372242) (lf 738668412469018638) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 2023543) (lf 9076437672385918910476) (lf 2023543) (lf 2023543))) (node (node (lf 1243039680132456452) (lf 954875284275494988) (lf 1243039680132456452) (lf 1243039680132456452)) (node (lf 2056381) (lf 954875276826345512) (lf 2056381) (lf 2056381)) (node (lf 8389369941) (lf 1071941933532561430) (lf 8389369941) (lf 8389369941)) (node (lf 139654889996480) (lf 7674521155976508391444) (lf 139654889996480) (lf 139654889996480))) (node (node (lf 352291) (lf 7084369458605781860368) (lf 352291) (lf 352291)) (node (lf 1614019) (lf 8265096207105371308084) (lf 1614019) (lf 1614019)) (node (lf 16443580645) (lf 138005219508342) (lf 16443580645) (lf 16443580645)) (node (lf 3309881) (lf 936831191234428950) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1543626759) (lf 3416479) (lf 101166881488952) (lf 1543626759)) (node (lf 105015240155303) (lf 116560447045686) (lf 105015240155303) (lf 105015240155303)) (node (lf 8707800064226900869260) (lf 1130504670667014152) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8523735087) (lf 9002677715489687502856) (lf 8523735087) (lf 8523735087))) (node (node (lf 96216999387275) (lf 810737553727979550) (lf 9076861048134287851600) (lf 96216999387275)) (node (lf 65424633159703) (lf 7379562407478526738462) (lf 65424633159703) (lf 65424633159703)) (node (lf 1761367) (lf 1062934733740933134) (lf 1761367) (lf 1761367)) (node (lf 16577781975) (lf 8707800028486463782924) (lf 16577781975) (lf 16577781975))) (node (node (lf 84023517546408279781031942) (lf 138551552344176) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 4094074925) (lf 810742498443296812) (lf 4094074925) (lf 4094074925)) (node (lf 778271) (lf 936838892849070116) (lf 778271) (lf 778271)) (node (lf 3178761) (lf 8781397857995132813332) (lf 3178761) (lf 3178761))) (node (node (lf 1026919682161262724) (lf 1143993478645940240) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 125908377247941) (lf 1008906379606097974) (lf 125908377247941) (lf 125908377247941)) (node (lf 7449927751) (lf 107762541969476) (lf 7449927751) (lf 7449927751)) (node (lf 3162439) (lf 8781397866791225835556) (lf 3162439) (lf 3162439)))) (node (node (node (lf 40133315338245) (lf 878297594512916496) (lf 1071971072335528016) (lf 40133315338245)) (node (lf 8781505959783715618958) (lf 123158724870216) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 7583965261) (lf 1130538755527983112) (lf 7583965261) (lf 7583965261)) (node (lf 1657386792662138960) (lf 9076545756577952743432) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 1225023080250851336) (lf 13087146024) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 9076653869361651925158) (lf 1008893185466564638) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510272597) (lf 1130504671472320532) (lf 6510272597) (lf 6510272597)) (node (lf 1908921) (lf 6789140487533087719438) (lf 1908921) (lf 1908921))) (node (node (lf 12416376981) (lf 139647641436176) (lf 12416376981) (lf 12416376981)) (node (lf 4228309023) (lf 7896026214343152943150) (lf 4228309023) (lf 4228309023)) (node (lf 843877) (lf 882796796832153638) (lf 843877) (lf 843877)) (node (lf 3211543) (lf 936830091722801172) (lf 3211543) (lf 3211543))) (node (node (lf 22542605918217) (lf 11543085096) (lf 22542605918217) (lf 22542605918217)) (node (lf 7047028807) (lf 918844282663174216) (lf 7047028807) (lf 7047028807)) (node (lf 108807456308923179341512744) (lf 127553751547974) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3342681) (lf 882795691616272420) (lf 3342681) (lf 3342681)))))) (node (node (node (node (node (lf 286727) (lf 3539291) (lf 1071946878650204196) (lf 286727)) (node (lf 31338833158153) (lf 13690830888) (lf 31338833158153) (lf 31338833158153)) (node (lf 7047028805) (lf 8265105225299742343240) (lf 7047028805) (lf 7047028805)) (node (lf 15638241481) (lf 138004682096710) (lf 15638241481) (lf 15638241481))) (node (node (lf 9740205152082650513412) (lf 963877532305375248) (lf 1099009162774216814) (lf 9740205152082650513412)) (node (lf 105564995961004) (lf 117661435084876) (lf 105564995961004) (lf 105564995961004)) (node (lf 7584096337) (lf 698140415009931276) (lf 7584096337) (lf 7584096337)) (node (lf 16443662515) (lf 1044931879700856840) (lf 16443662515) (lf 16443662515))) (node (node (lf 114908697059469) (lf 918841537910636588) (lf 114908697059469) (lf 114908697059469)) (node (lf 1515577) (lf 810742494416699432) (lf 1515577) (lf 1515577)) (node (lf 189122443133000) (lf 1130517865612050452) (lf 189122443133000) (lf 189122443133000)) (node (lf 1007723) (lf 8781388847497343172622) (lf 1007723) (lf 1007723))) (node (node (lf 1515669) (lf 810727101253877776) (lf 1515669) (lf 1515669)) (node (lf 12953575607) (lf 864786793483468846) (lf 12953575607) (lf 12953575607)) (node (lf 106994141370981130044981282) (lf 1044926383417786406) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3473695) (lf 9076897043945958047764) (lf 3473695) (lf 3473695)))) (node (node (node (lf 7158066364012550996100) (lf 3309929) (lf 1044931881714122790) (lf 7158066364012550996100)) (node (lf 11068532865973856059428) (lf 11543642156) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 1044949476249731208) (lf 1144026463994773580) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 62129722466349) (lf 1099005862830047336) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 7453250302387237781643) (lf 13087719478) (lf 8707908139066776682552) (lf 7453250302387237781643)) (node (lf 1482805) (lf 139653010145376) (lf 1482805) (lf 1482805)) (node (lf 114912656949392) (lf 1062934733606715404) (lf 114912656949392) (lf 114912656949392)) (node (lf 139104664576181) (lf 1098953083654291464) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 7674638247921714299016) (lf 963870386754863158) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 516157) (lf 900819985864507432) (lf 516157) (lf 516157)) (node (lf 1728715) (lf 138000521674774) (lf 1728715) (lf 1728715)) (node (lf 17114783967) (lf 1044913185855422478) (lf 17114783967) (lf 17114783967))) (node (node (lf 8191210140077751713934) (lf 7527055287578597376016) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12953575601) (lf 8264961099116549947444) (lf 12953575601) (lf 12953575601)) (node (lf 7315726437) (lf 114361021718608) (lf 7315726437) (lf 7315726437)) (node (lf 3359023) (lf 936845489583292438) (lf 3359023) (lf 3359023)))) (node (node (node (lf 10000375941) (lf 3342709) (lf 1071947978161831974) (lf 10000375941)) (node (lf 8707709976289488486540) (lf 109963242962996) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 112713566560397) (lf 698139315229851656) (lf 112713566560397) (lf 112713566560397)) (node (lf 1957999) (lf 1130538762775740532) (lf 1957999) (lf 1957999))) (node (node (lf 918828891447050372) (lf 15033983072) (lf 1071971067906097222) (lf 918828891447050372)) (node (lf 134702322458773) (lf 774706004842872862) (lf 134702322458773) (lf 134702322458773)) (node (lf 7852433429) (lf 138000521609230) (lf 7852433429) (lf 7852433429)) (node (lf 69826975031351) (lf 6125057699778824273932) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 14295408773) (lf 1144026468625399884) (lf 14295408773) (lf 14295408773)) (node (lf 1466539) (lf 1008922871206674472) (lf 1466539) (lf 1466539)) (node (lf 16980353237) (lf 1130538756467507222) (lf 16980353237) (lf 16980353237)) (node (lf 3260675) (lf 7231862348601457147924) (lf 3260675) (lf 3260675))) (node (node (lf 1466531) (lf 7527172381168909221904) (lf 1466531) (lf 1466531)) (node (lf 55531042086981) (lf 9298167918430513791028) (lf 55531042086981) (lf 55531042086981)) (node (lf 15906676901) (lf 936849887965347896) (lf 15906676901) (lf 15906676901)) (node (lf 3408193) (lf 9076734915458884042774) (lf 3408193) (lf 3408193)))) (node (node (node (lf 4765048839) (lf 3383707) (lf 1107986675215024184) (lf 4765048839)) (node (lf 131403519221903) (lf 139650191573046) (lf 131403519221903) (lf 131403519221903)) (node (lf 5436399631) (lf 936833943771676680) (lf 5436399631) (lf 5436399631)) (node (lf 1144045712696983726) (lf 738665110377365512) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 711647915559436422) (lf 100059182333987) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 105015777091751) (lf 900806794409476126) (lf 105015777091751) (lf 105015777091751)) (node (lf 7986667543) (lf 1130537656418992142) (lf 7986667543) (lf 7986667543)) (node (lf 140204310192311) (lf 6124985643284297842702) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 12282224791) (lf 95667175669776) (lf 12282224791) (lf 12282224791)) (node (lf 16980123837) (lf 7822320301741961707564) (lf 16980123837) (lf 16980123837)) (node (lf 14967038111) (lf 1062939682415673380) (lf 14967038111) (lf 14967038111)) (node (lf 3178765) (lf 936845489449074708) (lf 3178765) (lf 3178765))) (node (node (lf 88859811084653856798556166) (lf 98966650126366) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8412670170696942895236) (lf 900825486107148352) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16040927463) (lf 1130531062973005892) (lf 16040927463) (lf 16040927463)) (node (lf 3391821) (lf 96768029671460) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 1138821) (lf 3473761) (lf 8707800041680603316260) (lf 1138821)) (node (lf 1400875) (lf 917544) (lf 1400875) (lf 1400875)) (node (lf 5436416009) (lf 9371954905720602493000) (lf 5436416009) (lf 5436416009)) (node (lf 109412288176133265261412394) (lf 1044949473161969744) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 13490004103) (lf 13087522846) (lf 9076680890955053170744) (lf 13490004103)) (node (lf 105564995944592) (lf 139651667968076) (lf 105564995944592) (lf 105564995944592)) (node (lf 62127843418185) (lf 96767426265100) (lf 62127843418185) (lf 62127843418185)) (node (lf 9224480056519836713138) (lf 828737102924939272) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14026940559) (lf 107213927350316) (lf 14026940559) (lf 14026940559)) (node (lf 35737953542185) (lf 1144008871808172072) (lf 35737953542185) (lf 35737953542185)) (node (lf 761883) (lf 1130533258775068692) (lf 761883) (lf 761883)) (node (lf 2056427) (lf 747675608167006222) (lf 2056427) (lf 2056427))) (node (node (lf 1269787) (lf 79172353720336) (lf 1269787) (lf 1269787)) (node (lf 17114325175) (lf 8265042160611307880494) (lf 17114325175) (lf 17114325175)) (node (lf 1876163) (lf 1071947981182058534) (lf 1876163) (lf 1876163)) (node (lf 3195173) (lf 738672806958759958) (lf 3195173) (lf 3195173)))) (node (node (node (lf 2483101701) (lf 3195245) (lf 828753595599355942) (lf 2483101701)) (node (lf 97318390292645) (lf 100067235512366) (lf 97318390292645) (lf 97318390292645)) (node (lf 13758980235) (lf 1144030862041284692) (lf 13758980235) (lf 13758980235)) (node (lf 139104127639725) (lf 1071986464089030764) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 9887652990688889487364) (lf 13423108168) (lf 9076861034940148318264) (lf 9887652990688889487364)) (node (lf 64325255864341) (lf 783713199668396062) (lf 64325255864341) (lf 64325255864341)) (node (lf 5839167571) (lf 1098963530625744908) (lf 5839167571) (lf 5839167571)) (node (lf 16443547861) (lf 9076734907762302648328) (lf 16443547861) (lf 16443547861))) (node (node (lf 12013723795) (lf 1008911880586788928) (lf 12013723795) (lf 12013723795)) (node (lf 516123) (lf 918844280247222312) (lf 516123) (lf 516123)) (node (lf 1663131) (lf 1130511268676403222) (lf 1663131) (lf 1663131)) (node (lf 17114833121) (lf 8560226076996030562318) (lf 17114833121) (lf 17114833121))) (node (node (lf 15100797073) (lf 6715425569931664982032) (lf 15100797073) (lf 15100797073)) (node (lf 12953526449) (lf 7822320306140008218676) (lf 12953526449) (lf 12953526449)) (node (lf 7852630117) (lf 129754184507500) (lf 7852630117) (lf 7852630117)) (node (lf 3522863) (lf 1107982275423682582) (lf 3522863) (lf 3522863)))) (node (node (node (lf 13221666949) (lf 3309943) (lf 9076734924254977064998) (lf 13221666949)) (node (lf 61026049777679) (lf 123157382692916) (lf 61026049777679) (lf 61026049777679)) (node (lf 130306960662733) (lf 738675560167014408) (lf 130306960662733) (lf 130306960662733)) (node (lf 7584211047) (lf 9076428662987640897544) (lf 7584211047) (lf 7584211047))) (node (node (lf 25840603766799) (lf 16912769148) (lf 1099005860212703302) (lf 25840603766799)) (node (lf 9002839869819446395028) (lf 783713204097630238) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 134704470204565) (lf 1130511268139532302) (lf 134704470204565) (lf 134704470204565)) (node (lf 13798732086115580952630) (lf 7674584201973245181964) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 1237015) (lf 116561319690324) (lf 1237015) (lf 1237015)) (node (lf 2056363) (lf 1144031961552699432) (lf 2056363) (lf 2056363)) (node (lf 794719) (lf 138000521789476) (lf 794719) (lf 794719)) (node (lf 3326211) (lf 9002749779680795328532) (lf 3326211) (lf 3326211))) (node (node (lf 88255274414891845003001860) (lf 918813496337596432) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 97926681079912863791333380) (lf 7896107283534492270646) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9003074085041038983332) (lf 1062950677531951160) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3547567) (lf 9076870023447705403414) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10134610055) (lf 3506559) (lf 114361021104198) (lf 10134610055)) (node (lf 131404458746023) (lf 117660629778496) (lf 131404458746023) (lf 131404458746023)) (node (lf 7449665551) (lf 1062934733338279944) (lf 7449665551) (lf 7449665551)) (node (lf 1144045712696983726) (lf 792724803009429512) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 783713206178758790) (lf 112163272884264) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 100617327796375) (lf 8265060166213724373022) (lf 100617327796375) (lf 100617327796375)) (node (lf 135804653068439) (lf 738675560972320788) (lf 135804653068439) (lf 135804653068439)) (node (lf 16577896633) (lf 9076464695083194810382) (lf 16577896633) (lf 16577896633))) (node (node (lf 14429905047) (lf 109960827043856) (lf 14429905047) (lf 14429905047)) (node (lf 1135012671898681516) (lf 7896161321232462676012) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 6510321745) (lf 1130537657895387172) (lf 6510321745) (lf 6510321745)) (node (lf 3457297) (lf 7674674278363839266836) (lf 3457297) (lf 3457297))) (node (node (lf 127005875364007) (lf 112160789856286) (lf 127005875364007) (lf 127005875364007)) (node (lf 1646665) (lf 9298077853035035983936) (lf 1646665) (lf 1646665)) (node (lf 16040911015) (lf 1130534361507938372) (lf 16040911015) (lf 16040911015)) (node (lf 3359055) (lf 1098975077108449316) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 1138823) (lf 3162467) (lf 9003056033251550101540) (lf 1138823)) (node (lf 11745468587) (lf 98967589650476) (lf 11745468587) (lf 11745468587)) (node (lf 114912455598217) (lf 954875278705459276) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040943819) (lf 1071971070926241872) (lf 16040943819) (lf 16040943819))) (node (node (lf 900799099506311300) (lf 11543273516) (lf 1071957873766481976) (lf 900799099506311300)) (node (lf 7717969971) (lf 138552693194836) (lf 7717969971) (lf 7717969971)) (node (lf 62128917192777) (lf 882790748511567884) (lf 62128917192777) (lf 62128917192777)) (node (lf 68727329169461) (lf 9076626821371245559816) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 114908697043081) (lf 819754099167117364) (lf 114908697043081) (lf 114908697043081)) (node (lf 1405158271937314856) (lf 819754091852234792) (lf 1405158271937314856) (lf 1405158271937314856)) (node (lf 1810643) (lf 1130537656821645332) (lf 1810643) (lf 1810643)) (node (lf 14020088513050138345532) (lf 828759097989333006) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 1269899) (lf 7527046280379342618640) (lf 1269899) (lf 1269899)) (node (lf 1581121) (lf 7896125293534955274286) (lf 1581121) (lf 1581121)) (node (lf 1892547) (lf 1107976778201088038) (lf 1892547) (lf 1892547)) (node (lf 3162407) (lf 792724803948953622) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4630618117) (lf 3375473) (lf 9002839861568947552294) (lf 4630618117)) (node (lf 97318390243469) (lf 116559910174766) (lf 97318390243469) (lf 97318390243469)) (node (lf 59928820162629) (lf 9372081019704308629600) (lf 59928820162629) (lf 59928820162629)) (node (lf 130307497500845) (lf 1108015258624950299) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 112711552835723) (lf 14228414548) (lf 936856480001867844) (lf 112711552835723)) (node (lf 101716973740197) (lf 1008893184392364062) (lf 101716973740197) (lf 101716973740197)) (node (lf 16309215443) (lf 1130485979371716622) (lf 16309215443) (lf 16309215443)) (node (lf 139104664461493) (lf 9076897037348888281096) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1243039678052057092) (lf 963880277192015907) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 1548467) (lf 109958679560232) (lf 1548467) (lf 1548467)) (node (lf 6510321741) (lf 1130531059885998102) (lf 6510321741) (lf 6510321741)) (node (lf 2072801) (lf 6124994653782087483412) (lf 2072801) (lf 2072801))) (node (node (lf 123158188507280) (lf 810727105280507920) (lf 123158188507280) (lf 123158188507280)) (node (lf 581699) (lf 918833287546896436) (lf 581699) (lf 581699)) (node (lf 7852564517) (lf 134152231018612) (lf 7852564517) (lf 7852564517)) (node (lf 3178809) (lf 8560117995003019984918) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1543577607) (lf 3219847) (lf 9076870032243798425638) (lf 1543577607)) (node (lf 11142328850567594852366) (lf 105565330604086) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 130305886822541) (lf 96767426232328) (lf 130305886822541) (lf 130305886822541)) (node (lf 7584210991) (lf 6789068426640514777096) (lf 7584210991) (lf 7584210991))) (node (node (lf 2080497671) (lf 17046683715) (lf 8781695128555888640080) (lf 2080497671)) (node (lf 31339772698647) (lf 7896026205547059920926) (lf 31339772698647) (lf 31339772698647)) (node (lf 1098995421161226388) (lf 1130517865209397262) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 17114783975) (lf 1044912086343794700) (lf 17114783975) (lf 17114783975))) (node (node (lf 10256777031044682629126) (lf 1144031966183538774) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 4362575925) (lf 7379508371979579588652) (lf 4362575925) (lf 4362575925)) (node (lf 8523604055) (lf 1130511269615927332) (lf 8523604055) (lf 8523604055)) (node (lf 3514795) (lf 7231871355800711905300) (lf 3514795) (lf 3514795))) (node (node (lf 810742502000967812) (lf 9371900831738748370960) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 112713432342661) (lf 8265096208204882935862) (lf 112713432342661) (lf 112713432342661)) (node (lf 7047274567) (lf 1130537659237564472) (lf 7047274567) (lf 7047274567)) (node (lf 3260741) (lf 747687702794911780) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1122313) (lf 13087408144) (lf 135251742343238) (lf 1122313)) (node (lf 8781505959783715651750) (lf 139650862661696) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12322920488879407022094) (lf 1098963530357309448) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 62129722695761) (lf 7674593206973476683784) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 44531361898505) (lf 117660831105064) (lf 44531361898505) (lf 44531361898505)) (node (lf 135802505322663) (lf 9371900839435329765406) (lf 135802505322663) (lf 135802505322663)) (node (lf 135254360342678) (lf 96767426330644) (lf 135254360342678) (lf 135254360342678)) (node (lf 2007273) (lf 9076473702282449567758) (lf 2007273) (lf 2007273))) (node (node (lf 7896026205551422750854) (lf 123154966773776) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4362592287) (lf 9298167914032467279916) (lf 4362592287) (lf 4362592287)) (node (lf 15101305041) (lf 138000521805862) (lf 15101305041) (lf 15101305041)) (node (lf 3195157) (lf 9002839851673342902292) (lf 3195157) (lf 3195157))) (node (node (lf 1035927981061849222) (lf 10604118046) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5436416071) (lf 9371909865326282195008) (lf 5436416071) (lf 5436416071)) (node (lf 62129453998121) (lf 1130538759554515012) (lf 62129453998121) (lf 62129453998121)) (node (lf 3211609) (lf 8560118002699601379364) (lf 3211609) (lf 3211609))))) (node (node (node (node (lf 1204363) (lf 3309923) (lf 828759099599945766) (lf 1204363)) (node (lf 15772016811) (lf 112161729380396) (lf 15772016811) (lf 15772016811)) (node (lf 114362699776136) (lf 963882477960216652) (lf 114362699776136) (lf 114362699776136)) (node (lf 68727060930667) (lf 1062977065811017832) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 9597722763) (lf 13087653934) (lf 8707800052675719594040) (lf 9597722763)) (node (lf 12282388627) (lf 138552827412566) (lf 12282388627) (lf 12282388627)) (node (lf 123709085556937) (lf 936833944040112140) (lf 123709085556937) (lf 123709085556937)) (node (lf 13724936101521842143284) (lf 936823494653034504) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 11879456905) (lf 98966986162228) (lf 11879456905) (lf 11879456905)) (node (lf 12953526453) (lf 963869282075574312) (lf 12953526453) (lf 12953526453)) (node (lf 1827027) (lf 1130493676490096662) (lf 1827027) (lf 1827027)) (node (lf 14093884496544902529118) (lf 828740401459822606) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 10551960982613777399830) (lf 6641611572038928285712) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 175926223028284) (lf 963865985285799982) (lf 175926223028284) (lf 175926223028284)) (node (lf 1925283) (lf 107763951951940) (lf 1925283) (lf 1925283)) (node (lf 3326247) (lf 8560036930209727168534) (lf 3326247) (lf 3326247)))) (node (node (node (lf 9463472261) (lf 3539313) (lf 9002893904764476096550) (lf 9463472261)) (node (lf 130304007577741) (lf 138550143057966) (lf 130304007577741) (lf 130304007577741)) (node (lf 100344827939109294114947140) (lf 698134917183275016) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1067481769849749676) (lf 1099009161364930670) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 774698310208405636) (lf 14362894422) (lf 9076861041537218084932) (lf 774698310208405636)) (node (lf 103916265447589) (lf 7379472335485979164702) (lf 103916265447589) (lf 103916265447589)) (node (lf 1744981) (lf 1130493675953225742) (lf 1744981) (lf 1744981)) (node (lf 69826975260759) (lf 6051198665889813790732) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 12147925139) (lf 1008918479804039244) (lf 12147925139) (lf 12147925139)) (node (lf 1564851) (lf 112157702848552) (lf 1564851) (lf 1564851)) (node (lf 8389369933) (lf 1130534358420930582) (lf 8389369933) (lf 8389369933)) (node (lf 3162371) (lf 8559964871516177481748) (lf 3162371) (lf 3162371))) (node (node (lf 417827) (lf 7896026197850478526480) (lf 417827) (lf 417827)) (node (lf 1663171) (lf 954862084565925940) (lf 1663171) (lf 1663171)) (node (lf 15638241477) (lf 882806692436803640) (lf 15638241477) (lf 15638241477)) (node (lf 3359035) (lf 1044917583901933590) (lf 3359035) (lf 3359035)))) (node (node (node (lf 2617368583) (lf 3473789) (lf 936849889374634040) (lf 2617368583)) (node (lf 97318524477583) (lf 117659958689846) (lf 97318524477583) (lf 97318524477583)) (node (lf 8707854109071898132620) (lf 882790748243132424) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 110621361578709332567834670) (lf 9076464691784659927048) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 96216999387271) (lf 963877533244899358) (lf 9076861061328427384936) (lf 96216999387271)) (node (lf 93694038668630720082395158) (lf 7896071241543333707806) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 5839151175) (lf 1130533258372415502) (lf 5839151175) (lf 5839151175)) (node (lf 16577781943) (lf 8781587004781436207116) (lf 16577781943) (lf 16577781943))) (node (node (lf 10671546515) (lf 1144052856904466556) (lf 10671546515) (lf 10671546515)) (node (lf 8389107765) (lf 9297969755648862617644) (lf 8389107765) (lf 8389107765)) (node (lf 8523603999) (lf 936838890701586468) (lf 8523603999) (lf 8523603999)) (node (lf 3211529) (lf 9002758786880050085908) (lf 3211529) (lf 3211529))) (node (node (lf 8412526040113556504708) (lf 9372080975723843518480) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 117111747289221) (lf 9298167919530025418806) (lf 117111747289221) (lf 117111747289221)) (node (lf 7449927719) (lf 138001863196740) (lf 7449927719) (lf 7449927719)) (node (lf 3211591) (lf 9002758795676143108132) (lf 3211591) (lf 3211591)))) (node (node (node (lf 40134926016521) (lf 810737552788455440) (lf 1098992670099800144) (lf 40134926016521)) (node (lf 8781505959233624260750) (lf 13422690376) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5436448785) (lf 698136016963354636) (lf 5436448785) (lf 5436448785)) (node (lf 1657386792527921232) (lf 828759097586679816) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 1225023080250834952) (lf 138549404860456) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 9076653869361651925142) (lf 9298167906335885885470) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510272585) (lf 882790749048438804) (lf 6510272585) (lf 6510272585)) (node (lf 135256306679992) (lf 7231862345302922264590) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 1237129) (lf 711647908646338576) (lf 1237129) (lf 1237129)) (node (lf 8523341879) (lf 819750797209681966) (lf 8523341879) (lf 8523341879)) (node (lf 942181) (lf 1130511269750145062) (lf 942181) (lf 942181)) (node (lf 3277079) (lf 1044916484390305812) (lf 3277079) (lf 3277079))) (node (node (lf 57727112241189) (lf 11677319208) (lf 57727112241189) (lf 57727112241189)) (node (lf 4899528713) (lf 7896161336625625464904) (lf 4899528713) (lf 4899528713)) (node (lf 13282128667113555558440) (lf 138004279394374) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3359067) (lf 7674728330355460833316) (lf 3359067) (lf 3359067)))))))
set_option maxRecDepth 524288 in
private def p33020 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x9a43ca80e704da007c0bb82ef06a603c41d69188a34b105458d518f80a603c40d2918f2347097c0764269814609a4072518f89ba01e403d80f100b605e40c0816f1eca463c834879504da09c40d281c300a6039c007911500b641d482e8f651b4a368c0e1805320e2001c7f385cd03ee076c0ee85f121f20aec37f51a1803e039a8cfc2a106a545b62a2845ea08b0ecc822515185320bf2822c0f1034a4622419c35b073d1eee11a81da8f7346543dc47498e921fe428247558b72002400084c505560f448b683128e570d64879465f8e161caa277c8350f751126169805700b2016c02a805308923bcc7d284ed1f35112616980f900b2016c02a805308923c94837904109db097c8cc444981e2016402d805510663c3c3ca805900b620cc8118755089240ea252c3bd03820144013444980b2016c02a8f0f04ce411c12581a505a601e403d80f100a6039c00f8177089215cc277904b233a411432f9043082a12aa224c2d300a6016402d80551e1e069407880e7003e05dc007917504ce411c12583bd1b06360403c807b094a410c22484ed0962412c32f9151208911262988577089212a2252c3bd082a16fc25283e7108b12c4298483385a6014c0e181f10eaa016c02a88331e463c64125805500b609844228f2aa33701e403d805b00aa01440278f01000e3baa422c1c305a601e403d805b00aa014c0bc81811dd63c7c0fb85890b2617c42f58f2d1e4e197c794844b0c7e08e478080078556001a419c25f04e2092c4224007800e00042e985ad1065211602d875520d241d40d281c305a601e403d80f100a6039c8ba800f003e05dc88a805b1b4a368c169805320e2466c422857309de41dc32f9073233b112c2544845908a14c28cdc3bd09da12c483b865f20e645462e2844b07d121160e1851722f613c2252c57708921292002c005000245423bbc8570eed1d363a6884499c3338c6708530906717fc0e78817a32a208a3a0c5cd00a20f9232fc5db0012001c2d386710c1a17fc4108741102e20cc2c386c10cbd3c4640487d88eab1d54169805700b2016c0298f111f3646660e181f09e2303c40bc87951e21463e26280050002463a8a8c13b22a214128cbc7f7232b215c3c74f1180f201ec02c805b00aa014c7878eeb038607e426285ef0bd63cac7888f26a32713742824795834a03aa3a8c7510f29464603c807b00b6015402981c304c2097c7958eeb098a3c4488a8f26814f065c053518d898a3c4212dc25d04b60d4a788c009000216ac2e991908eab3c448c6875501e206b4254518d81f2016402d8055231a3c9412f9040a32317fc8a783d0a31f14143fb88570eee04da8c6c05b20dd462e282915307a146262bd81b6a30f20948c2c8350ff11d562bd8754a2eb02940734f1185a63c4403c807b140a0f0c02b805900b601dc029918522ea3e6a8c2c3c300b2016c02a807700a606948ba8f0e9e230f0c16980f900f201ec07880a900b2015403b80530eaa2814425849f085e039c8ba8f108eab1d548c1c0f1036d45d60e181f70bd6108a3c1d1750f054606323827aa2e345843c3515fa2be1e0a88ac5eb03ed1fc60e181f68eab06ac8b880f900f21d523add1150fe11d560da805500b6015c4f08a0d0322066c2a987830f0e1d6c3aa880b0fe211cc2868570a2ff1844332517180f245c41b98a02a2fb1c2c0fc85ef0be21caa8bdc5f103ed45e60e181f8a2ef06b44f547ef8fde45d6433880aa2e705040a38026a2e306ac1be89e0a2df45742b8516d8fa6215c3dc484b8a86127c22d476b90961daa8b5c8670fdd45a63eb8779906a1de2418c84b1061459e2a1845aa2a345443bb516590ae1f4a8b1c83110961f528b0c7550fe11e8642e87a0a2bf1d6c4058570a2bb4424406515b93f606ac53b51598fb220243c9515786ca44d28aac50522a71f4c8a8c8570fed43d62c390f50fa1453e3e98857104545360c9819701cd452e1bc838317054526308863ca28f20dc33d51458bda19928a1c21704ed45062ca859b0cc944fe2c4858b0cc9219633e883790ca219c41b513d82960f7c26d483b8eaa20ea38fc7050ab6194c38f513b860a44e61a3827ea26f07140e38352a26b085c12350f38e0a194c8795133885e14c2898c70906da18e438d512f80d2025c00780e6a25b01bc073512b8eaa1dbc07d477190b60e6a3abc7570ee11ec642e87b091070efc1e085309103220c4408026a217442c33f5129853243e2893c35b15014496068855d220943e610b836906a5216e88487c68ea71c0c1b086250cf620dc41c875b0ea61fbc42d87170a1643e2891c5c907cd448642a87968cdb43bc1d0466b8cd6164c336511f81a243fa075c0eb002e03b288ec7c50735446e43887cd87361d663ac87cc8f5f1d643d751198e0a156c39151178e82205c2c35113a2261c8a88ac83d10d9444e43687ab907a1eaa888c257106e1e9e43387a6a21f12c426a510d8cf61c5c885c8392213217442d510780d2039a87fc70521fd44160c88377073e0684881c7c52203219c3c150ff8aba064432983850e46068487ec86f0f13204c3c450fb90ce219287cc50d08e943de1b48244a1eb215440b50f386f2156c39190f1873e43be43288670f8943b624383a38a9e15c21d0c3a3064e0e82875c1910aa60ddc0cf50e98cae19f2873c42d08b1439630d834d0a61) (ReplayFast.packedGroup 6 0x1bf492692591fe9493692b924d2001477e0dd91dea49b016c3789015249a3f6416c9273248d4a060c08f90a4ff1f4c26288570fee142293ec60d0c5549ce939879ea4f713941f65279825205628c7c25f231d49de2cb8599004d49d61db82dd2432491c91cd2390fc549ce3e187e505ed49c60d291e2a4df1f4c42b875f010d49b622b83e488ab11542238530a4d7092c074526982fa3d2a933c66524cb1b442d142f780b648ea178c2f105ee0d4a930c05724c1496e2f0925a90a31f0c428481990ae20642c352639012213a3ecc031098613e434c874d8e9a1f62930c03109f2497e6af8082a4b7016c1db84e524b60fb292ec09f020a03a2118c0470232028411880bea4b71f743f08855106a1d743bf80830006056292cd00104023f64926cfe9038617ac92681f4a4af1bf47fa51bd897e46f28efc5e323bd022e16981f68113184431f400181120004045525585d607da929c6110cd149460c38f4aa37b130c2638fff237a3d2a8e5c21f06a5357e8e587d28d9f1414283815b0a6a154c1bb8d5e8d971b3c2c186ca9abf357c37b90130d061b3436585db1e45493e01884f8a49b47f4925c25f249340442378f02a48f06ec2f281e8875717ac1d5523b876e178427183eca3fb09848c751f180a647f4734806b00da40047c88fd923e20ff491d83b709ca0fb43f18809104e17fa8fed00f01e247f4106820500fe3fd47f48fd9075e491c80085d7076e01cc7c8805309ca0fb43f18809104e17e2923c671051a098480851fd882647f2906c797241949160c38ff4a483176416b920d239248d28fed2412002175c1db8053010e1d943b187c310121f943ce83ed23fa13947c851fd80a601cc0378fd91e0606ec8fe52438eba021a920d001005a3d2c2eb83b700a647fc41088550fba0fb427281791f2148fe11d823106a548f68b287dea477080c0c58ff4a47320243ce43cf847e030c21984571ffe00c41e75237801a005c2d3900f0b5608fc7ff8457018548d62d385fea46746d4410523188de4042917c02d02f23d2a27cc3b50b6a130c1e844f789ee147c27c522d896213d2915c6850b92168a914c1851e95489e26283d0a44b486490d8158a2470ef48915223808e47b2910c2dd2419487e017802b1d9d48761db83ed02ae486e16887e0a433178427583eca42f47fc02d9215904e484e043830390121d8a180c301067e0c0a908c03f0202462a907c05d0136002a8d4c1b9235148360dd9208a41706ec10081e723a2021a904c5d900c607a2903c1bb02520b5c0f48159240b1e6c168c8350efd0b3e1688337059d480e0b4856709e919160e0804903ad1906322858b0c814806381853f015a468c314822b10be1e8e41e87a28f4b1f3c3d251ff8bae17fa8fec0d303cd47ee2e681de8997132c298475389161d4a8fcc09f017d47de1c582faa3eb16242c586669e63122c79850a18b8a115c322509fa13a4284338909e9e63034c32b8f30a227095c3829112a3e71f0c41451f18bae176482041cd837200d411281cca3df027c072518b813e030a83ed07b20fa19c483c41f98be207e2435c3892315214e0748219013e09223dac3bd0a82150c1f442e385c621ac42987b4a3db027c06051eb832e03028f4c4b30d1d479e3ef91e590ae21028f1c09f01cd47860e28219004d477e16c81e8a3bb006c2d151db84ce042c14651d9876e019c1f64843906a210a8ebc29906a5475619d834d0485474e0e185ef0b454746890875ca39f07042d151cd810a1e3e3c791cb90ae1d7a8e4d1211041471e04291c58fba21543ae51a1803246828e1c41107f231928e0c21704e946fe6eb82ab1a2d4436381910ca37b013c1f351bb86ea0e6a8dcc35b0e2546de1da83cea36b21543ee51b38a3a14bc22d51b185b22c9a8d7c1b903991c4e3818712a35b1c0c1af8712a3570ed42d58405079d46a615585ad0072073a3dbc5ab080e17fa3cbc3130f2e21543db40c982d2159c0d340c5818a003c06451a78a8a0f4c22d51a583220e0406c81a090670dd441951a386c218a438b519d86b614e42a6919b8ae246461cf918d9022204c3e5518b842e0a0413d50458e12151c355871a9e5714fc311910c9e53070402185cb058607723a2c00b0e8a1d0a791c5710e463c6687d880a80130024000918a96570e4c32f43e18b7e0f823ddc5c10c111d568c28760889316b40e643ab83860ba40fb4007800e015c02d80591f363e9402a8ef304be03c4134c3b3051909760e181f480f70b1c0a6400781f203c402c805b00aa014c0038f2520de41040d291a2800f016402d8055000e3c3c822902280f315ac0db400780b6015402981c304d23c640038f2b04c217bc0fa400780b601541348f190386014c12e918f1e4e07d40f8858905d20bd41778f1f00b601546698cd100f201ec0bc8eeb231a1eec0038f2306a63c048cd822f03b5097602d805504d2334c6688f190386112412e8b2b05d20bbc78f825b0756016c02a8cd319a201e403d80f102f23bac3dd8f27051e44a411a8f010eaa0aac8d28f228f7701e403d805b00aa46340038f231e02466c2e687ba9657016c02a82691e32112403c807b01e2016c02a817923223c8c59384151e4e15ec8ce8b2b0ce23ca2134c0f100a606948d18268a31f070c2f581f484d3016c8c7826884db12fc1f342699b4a368c02980f1034a)) (q (ReplayFast.packedGroup 6 0x1f727ffc03b0fb93fd62e292629fd30e2c894479f8f861e7a7ecc203246d022e0fb818501153d2e217845e9e07042c073477f801e03a2045c08b031607da0adc5651655022e7a5815b2002175c7fa808b1fb2080c7f48f02879f0e5c18b408ba002056c7fa83fd1e96175c1db81f7038601b47f48f91025213941e783ed202a1f842f888350efe022c93c4fe982fe07da781cf9109ca481a767c6110b4539a601d87b7229e1f723e9c20323be1e068e485fe879f0edc8de42f18e8a1f7a0fbce6903ee016c800426d8f0205620fbc15b1cd209b41068ff5030207da175c1c305d617c40f941f79f2207dc7a5815b1cd209b4106924483ef056c734900104da08147ec81c3041a3fd47f481f700e23c0c178901505d617c40f9826124610bc60ad8e6904da08147ec80711e06003420083b7243213ac3ef82f110ae03cc3e983cf1d9d07de734812902b6400420083b704da08147ec81c3041a3fd47f48b8d202a486427587e1106a1dfc0ac82d303ee07c42f7924a971b070c912426d9cd2056c209826c9053043407247dd876a16ac91347638062021a377c199036d09b6734815b04da13742fa9001084a0edc2eb805b07da1d8c3f187dd1ffe202442a88270eba17fc91a80870b4a403c931921e84db09b4414817d0dde40547348f4b171a4002266c71909992e3602d923b238a48ba377c82904da49a41368e69200200b40ad92170b521bbc80948299f22056c2fa9001084a1394599479d876e49ea3b1c031242a1eda266c23f2141132e26684ca84db39a47fa815b0bea4004212805b171a3e44136901522f63f6491481bb02b6175c3b287630f862024414879d246a18040f3900f04964042136c05b02b6175c91d84e30fc61f7449c880910aa209c3ae87f50bfe1edc04385050b4a3ffc014826ca2f701cc0e182f922f52e36734900100b6056c2fa84251fd2111c2728fd923de2e3412f826124910f461da83d0a4a306ec0f452378376176493651ef8496056c2eb83b71cd2016c1f687dd10aa1d743ef88570fa6000404380f10052000c90f921d079e066406791eea023195c80885ed24a547c6079808483f301cc0e182f903f10f3e0788fe91cd2056c00b9237079e47c2926c5a923fd48be0168086a45348bc04352258be249528f9c6110e4a1992806c76523e617f2791d1f30ec9358603192069abb151426a4851840201642f18850979f1544791484f8bce18220add001109e2f3c73480691e0640340ad85e72461056e800815b07de40341f887f91ffd2f3e80083ff02b520be42b882e909f40040ad83ef07fe0fc47348fff008a3fa4420c11f012d1fe62df86088f7f16d4264869c8f2f080416c879723bd1db642a876c8ef7007c077458590ce1efc19944db875e0a3a0adc4db201a056c0c585848e8704a4367c4c5007604ea2cdc4c70a09161680684db200216147ec85e51cd2056c37a86fb202a404c17b84e30d061f8c404884f0d9a0b74940458582b601cc7c88e6920021bd437d90152026139417b87dd10aa1fd428284c724a10bc6016812905e2020a0add00102b601b47ec85e51fea01ac7c882d7076e014c945444789ca2f3a188c68324b10bc63ae88550ef61d943e187e50ebe215c3a183b707da055c2c280d50015056e7348ff52002056c0398fd90402495c3fc42318b3619a20adce691fea4004029800d0032005c6b08d5d1f22056c42080f1031a107c27285bf179e3f640388f0301e63fa47678231017e030411d823f07a6111c0a682a705e2405417b82db0fc61f743f0880910aa20d43de884f0fea1dfc367831085e317ac00d801d0dda0bc416581f30d16098430d85a2979f0edc5e751bd89d60b6c9124841a0023e447348ff510821fe6378901482b73e447348ff520020edc02987f909ca056c7ec8bcf840248a20add0011f22139402980711e061bc480a84f705ee0b6c3f08bcf106a07b43bf8b8d019e056a3fccf9100a6007492687f920261bb480a884185b6496a3fcc4e5076e46f428287f70ff21fd442b883510aa21043f087610ef60fb400080830afa160c001869d06160562926c5bf0b7a3ffc9309012a453179494482d7248d44561da929089b74934734900d09b6062c0bf9001250610647ff8ff51f220194272922905a60b5c88a5283a50603c40328097002601140208fff1e964a347ec84e50bd607dc169928e90a3477c34186cd10a21e7a949c6e10601136e9268e69201a1bf426d51159fb21df60e1911489b705fc3be44d789ae145c26d5291898a00ec28287f70ff6215c40487d3109e0f442bf86cca4af019c92b477da0023e443be84e51fea10647ff806525223f6416b9228a5231df48008f9109ca10647ff860500ca070c0fb82d3245348a4947c129098a056428287818f021f0c3fe477d9f2240043be8fd9251b3fd416b85e500ca0edc945c4e507da1f8441a877f02b204a4914477d8bd6070c0fb8f912002139490789c91f2217ac0e181f705a61df2907c6e109ed1df603283b7030a044c0848f4b1d9e3c0c2728129006605643be877f10ae20d43a187e1241e16141f643e7877a0f9a944d23907d94a1e2c58668a50b0d1c13a51efa3de3c0a941c17f1f2149ce01d84c502520f440ac87d110aa1dea926d24d201949b616b81e8a4c70ef4025926ca4b31f8c93186cca4af48ec91c91dea49b) (ReplayFast.packedGroup 6 0x18ea050c619014208820abc1571f1d3be68a785f885ab3be416a8efa9f131acc2684ef9a27a0b547f3451389ca3e22066c5e5076e017c0dd812900761d140669014899b10dc8d542d5813a0fbc16a8419099a3be47808eff214217940bf8ef109ca0fb43f091850a25481e26285048a27061428284c51dc913360458513227a1332900c4c5079944f6233808a9fb3139493c44cd813a0b5420c8ffd07de05fc7c7805f031606147f98f4905ae4a3c378815685ab02741f784cd1df23c1478082d5214205fc77884e507da1f943cf8fd9227945f68c287e09d9b48ec271917c90f7450437444cd81161334289c4671fad13360c5808b099a119c80144cd85aa027420e83bd07de022c04a817f030a119c8038ff31e9249347c782030b920b5c6b08ecd099a055c30885130bda1a1443d85a2a2fb1f848c28506a27b062c77e512980c63f62802d27f0f9d3b4616e84e7201d133602f81e91d9a16a423384cd20113b3602f81e90b4e119c8024ecb8a861162763c5ab03d1050e0a181329d7f16a42ff4eb9806e487265ec5b507a12fee022878b8b7e0f9216ac5d90bca400a04ec78b013a00fc0bf82d51de23c042728065030a044c0c58ee524b63bf477c82d70bca49e490d83ec85ab0b54045878b030a062c2338bfa997300ec27c4bfb81162fec427900697f73fcc7a485bf0b7a3ff426b82cf2432402216ac2d500da027401f8113012d24de2718f9485ab062c3c5809d02fe061416a8ef11dca3bf47828ef924c23c02498c4e51ac10b5604582d508ce3fca16ac2d508ce400c7a48fd70406219c91391288f17022c89e917c8b030a7c099456fa4023f8a04ec09d02fe022c8be856f1d723bfc77884391e0213945fd81851dca13142b68bfe8adf022c04e917d02fe061416a805d0116119c7fe8ecd1e920ed401b809b087204a426283cd0fa21cfc49889330adb1514269852708b5144e07a8ec91d9a3afc260c06d23f50b562338f8e82af1394273900a813b05fc2c08eb9227a022c04e8f050b7e3c044279206813b3bc465c8cbd1e020edc03284e50bae24dc1f687df0fc20b448c285070ada15bc0c2818b1dca3bf4094803324f2055c3a282d50a0a02740d084c10f16144a2c0c5810116401c3fcc5e70ff13b061f283e30b9213522c0c18b030a44f4022817f0116119c7c790031d9a3fcc7a4805d013604a401985811fae01b476080968c07180c2be86009d83047c7f34ebf9d823b447638ebf1d96498610182d709ca403a92dc06d012d16060dd82d71fb2080c0f487990b021d1292ac8210bf149367c790031fe63f5c804805d05ae080c2d481e8a00f11a42339006a48f133c891513d811644f41fb8f00a27b44f42df884f248d492e0c284d4a48f491c04552498ad2069a923c3f708d2401a922c42f014d49066ac8d5b0a6148de168800aa2770e2c89d513da27a022a918cf8d05ba3fea915d165079948a690f85ab0076208c8b283d0a44f3fd48025225a202067a90fc5ab0bf9487621c91aaa43313141578baea42f17141f2520b8bce1824399913ea4130b4c374520788ce119478352058f3e079a900cfeb04063f428fdc261234717bc12e517d88060fdc7fe51778ef2002a89ec40d07ee400a872c06f01d94056032921c8fb310243ec4fff80b2482a7c8c401242d3cae3818f2a8fa717643e9479780b21e5a223c067088d219e101924090bb0d849004857838645f242ac70f21c921461de9014909b01c47c8483d87fa493241ac2d910a120b61de922a9057019c93a481f876e4862224c1b90891207638191a2902704941344811836a45da404c5452279066e0c8819a834306440d041d1837207420e7c1b9039d0f2e1da83ca879b0ed41e641a38322068a0cfc191033d06760c8819c83d706ec0f543ed876e0fb20f3c1bb03cd1c8638287208e2b1c0c38a47178e061c5a391c7050e451f3e2038ffe8f171f3c3c547738f9e1dca3e0c8130f811fae40988108f87204c3f5474f8f861d3a3b2c7c30ec91d2e404874a8ff720243fd47e390121f8a307c83d0c1d1fa641e87e88edf20f43b7480790ba201a3a3c85d0e8d0cce42e83328fcf21743f347ff90ce1ffa3d9c8670f65206e41a884c8ed3215c3b4473f90aa1cfa307c82d0c1d201e415860e8b0f207c2c34805903a161a401c81b0b0d144e40385129003200c28947ff8ffe144a3e0c8050a251d1e400851286671f04199400b8e8e002a39fc73f00151d2e3a5800a8e9f1d3c00551ef80ce491a17bc3ff05ed47a60e091fa8b671c348f441cd8b660732064c193019146962ae91a4a35308248d443e1877a0f828dec5eb0f7504ce0ca81328d1f1c343474221838a08820f9c1c303e5077e0e081de83bb07040ee41d9838207620edc1c103b50f8e1de83e287d30ef41f4461b8e1e186a152c1c7054912f61e084bc83af07040eb41a78326069a38dc7090e350f961de83e4875701cc1d5518f80e2463a3a0c3bd0e8144c62a49130a2533f5c7fe85d91cd1428603080671df1405622683e483ef0d1c1a082fc83eb009c2cb81f483e312c4278408b83ee05fc04540ed838603b40b381f0a003057c0134f918216025a084c1090f2939a62038e688f031aac39e41e98bb206ec3c081e881173e4404580652001404e03681c304be07d2808c6710bf1403e03181bb24f2481490447dd880e))) (q (q (ReplayFast.packedGroup 6 0x4b062df841525814b0e0279246a583012c428480187a246dc29d84af08821fa440052bf820647e295ec5c125630b040ee52a7855a4a9a040c4ed01023ac2957c5b9236d4ab62ef802b01e64ac277ecefd255d4a9e2db81cea4871d940434efda54e13b47588efd1dc600ac95683a521c2434c2ee92bd01e203cc79a918f20a6490c89091b503ce1e7412587951f994af687085dd09da3ac477e8ee300564ab41d280850eba11bc8908f35231e0444829898f0cae079a95dc4150c114ae60a482cca54310b430d529d85320bfa93dc11105113bf62768eb11dfa00a4017929d20313bf695683a509da3ac495090531dfa1d7493d80869dfb43842ef8efd215e4abc08e92ad074a448494b81e71f9a092c12782891e6a08dc11d806f10a549ee93d90d28f731ee418952ad89da3ac402c805520a6463c79a4efd830e3e0c957811d075e0a3c95682372032088c2768eb1005a0e9409486fb21c616dc26382b3235e04ee77e813aa56f47143ce5275881242fc0259274a4f713b4758927b07ea012c85f52b584963ffa957d2af21b94ace2df90bea563093c04291d1a3a2079a957d29f21a54aae9558086a53f119487043a5a1c20e94953929ea5571d7c8b2927ea53f421495590df253e414c2ef90d309da3ac40fe901900a242fc10090af00521bec87184f90fa246d43ce92ad83023f32955c00d001e13b4758820520a64214869846508de437479a825f022203a21d2c3a521c14aa620090d2a54f434c27683ff1d614a96039926c874b434c2768eb11c7a38e423290dd08de3cd41d290df040a08341059053215e421480c807104be466412e82e505ce1624951c1dd03b60afc1178352874b13b47588e3d1c724214088918f20a607f41009019215e17040ee81db046a08bc15b835304c60e94146527b89da3ac41f783fb07ea49ea950d0e1253f463c783529d846e4a0a94dd1c501054a6601d82ab039d4a5e03182d724a14a562e581dc902f00f41f981cf102e47fa948c29907160bfa947c51509e94a361b49134a5170524887528982c604ca941c5c103b54a0601e85b924fe0aac3ed8751039d49fe26283d089db13b4842527ba1ba42fc93ac5bf10a149ce27283f707d949b62f585c124d71fc412e81dd1fd2076a8d1c5cd03b913b68d19053098243842768f079e0e3cd2934c41b0c1148de2e681da82b304a491b8158a3b708dc0ed51a382fe3f3486981851f06476c2768f3500be17943ce84e50fc20b4493c82d72345498e3ce84e50e931d243f042f18252026c01983b705e21e72930c449215e088c26d51dba3b6489e86f83fd21a5476e8ed9211a17e0fc4869517780760ed409491770e85476e1f784ed1e6a16fc42790e11e0f11bc869493187ee434a276d26100d2042c4988f07217e3bc486f8045012e434c8ed83ef02fe3f3403284e50f3a1f84168927905a6062c857820309da414a783d1a31262042c0348e3d1c723c1c80c80432422437c10190532026097c2c4919903b6077414c8235045e0d4c1c680eaa423010c90883ef231e106c2e0905321a643740ed85e5046e3b8c21c922724c306147c152279e1249a43e852119262042c0348097008640640c590af1e0f08240fd90df231e414a77ec7790f2124c60858069030a3e0c49890df1de242fc01d8efd008640642dc818b215e0aac0e787910ef21d0c9314efd821601a404b83ef1e0d3bc60228419012d24c60bf91db030a3e0c73490bf00d2042c022809721a60edc1f78efd1dc600cc7e684f702521e7403284e512621f7c3f088f520a61d14168825f01323bc2783cf0721be463c82990d3126317940c5817f030a42bc7e689311f05476e2e885d92026414a783d0d30bae498277ed26d24d64374913809f007e042c034809707de49cc80c85ad23b642fc1de90d30bae17f441091b51e0e1e748298fcd0386097c77e9198a3b749cc80c8069007e042c04b83ef24da49ac86e922723b6484482985d1202549ce034803f0216025c1f7926d24d6437404f82370186076c2c483d5202642fc8ed9052a4db027c01f810b24da406411b80bea4d7027c085806924d649b480c823701ce06ac147526d8412468a935c10b00d200fc9358096a42300f42d685fd104645948ca91b7235e10cc1119210a4d7027c0858069249a43842e983ef082e434c85f9261a4c249a68da879d24c705fc7e652618b5620848ff524d84ce03a2913c0690cea4384842826724b948063c681cea3b7176490091db243d4806411882122ca44843e78f83031205ec85791291f99476e33a90e1210a0ecc8ed51a3831642ba803c5d9040a079a231c059040a48ba22ec45d0a32118a784c03b24013c1e2f28067224249ac0f34f0584e217bc8bc4eff84e2468a49bc4e5126d3bf6013817101c93bc68cc80e505a606640ae4ee589761a2c09942d59046459423f91aa813b401c780900705aa02741f78eff1e0e17740bf8ef100ca13943ce87e105a201b40c2818b1dca3bf493c82d305b61fc42f88f089dff0edc03683ef0bde1fc4169818502fe3b94778806509ca49e416887e10f3a15f42eb92731e0a106477f479d80ca1e7290ec68309f21b3440d87d69f1b13947c6521b89ca05fc7c5513d85320b22803d13d200d48662f8825c8b670a842d95007a00e3f9a850c21f0b45401e16a806d011647ec80350158b26) (ReplayFast.packedGroup 6 0x4bf63d38256a5f70844115481d8a7e207297cc42b08814bde1bc865325eb156c8a352f38c3a1c6a978c1ed23ed4bbe1bc8720a3770c3c8dd52cb8ab64b2a976c35f0d2e1c52059c0b901654bae10b8283072609ea974c55d070a4b2a973c30f07354b962768300a5c7195439140b38166009a970c299059921862e283e68f831f0443052df829e0c0296ec39b25b7216c38b52d98ca6451a96bc52708bd10fe215843ea5ab052426a52d38bde07ca968c4b502654b3e0fe9026a597194c39152c984864b1e2e381dca58320ec33e52bd896213ca959c1e305c14ab62158474a55301c401352a38caa451a93dc4951e5549d605d8246a28f451c3915247a2e211d243dc5ed10f548461c2872121fa06823adc75b08e1471632e8722a2ab1c8c3ad8474a1c70d1c12250df8d8e1c8286ed13f109d1ebe3d787f2a1a71af439047c38f862182857c04d03ad42160a786bd05fd414e2e081d8a03303645894fcd8ede1e1a79ac05907fe179404391c507d93c8e2628509230a00ec3eb927e9e0f131401d915507a13c162e08eff8086076a771d2a7055a1ee2758c03d254e456427c412d825a009a71dc5e503cd357e0388f048ef701bc3bd8176997b1e4c18187a9a596021a076c5d900b2401c928829306f61ea2040c0ed010232f41339084997b020496690848f530ccc3d48256926300b49178d5f0fb91d8e2648cbc89db01c477f42e58bb21eda040c4ed1d6202043b182e520a6061c0bc90af1f9a111c8694763a4220204027876301020b9482984ed1d6207f41008205203242bc95e90de8ec73c8c7718f3509da3ac471d90df2582437407b89310ec538ee7838f231dc613b47588f3500aa104c3b180f101ee421486e844d018a08dc71d47638ec63c1e172905309da3ac479a80550eba448478390df0bb2438c928927b254642ba871c303104e0b9482984ed1d62176420985fe9e47020402782e520a63cd42768eb11e0e437c10285d924ea491c87185a90826041c79185fea4eb0b9482984ed1d623c1c86f85d91e6a08141f781070eba448402a9251254649d485742318b2a08c2951c2e520a6020416b81791f9949d60c380809e0f3cd493a84151e0d49d62df884f01d942fe016840924fd020679a8081210a0494783cf0721b9020604083b321093e0e3e2839e81033e0c2768eb1217e42bc1729053040200b479a80550102437c93a8413010d49d617290530102437c8428f8309da3ac485f90af005a3cd402a875f0eba1da48ca91212352401c80c824b0516088c11b8ee3013603cc0574081a54643748428f8309da3ac485f90af05ca414c100802d1e6a02043ae9121051a092c954408189da3ac402a8081010e03cc1f792751dc54aa6172905309da3ac41008f3500aa079c2f290d2a5473c1c79a50bf9f061bf486f82e520a613b4758841308c600b43af91650fba42fc93d86fd21be0b9482984ed1d62104c2318303104e176410285fea4f716942d685a920324b1c8715271897e49862e69270a3e30c0c042478f8f1e073a870c04d2579403634382a49e0f119c8694efd8b9a01449354e3d84ba3fa43f842e585ca42123b1c4ed00023ac230cc5cd00a20fa2300c7c707390c562eb8401005e16b480642e585ca0c52173c61904410b9607682610bde4a1c07682610bde097400681f309da3ac471e8e390c02437c106820b215e406417382e5254518062768eb101da38f471c86fd215e081c80c81db03ba08d4117829906a60e3c335431581da09842f78f350c02437c8fe800d00e607cc8698efd0ec61d842778f070cd219ac30c838f062a0c74857431585a60c1c17f8315066e0a641cb81dd050e0a34124811d08ce4372783d28701d93bf62768eb107de0fd495986088c033cd42768eb10c024aa43b1c4ed1d6201540838ee30ec638ee80c8795805e021a3b1c4ed1d6208dc02481db0b9a1d8c85f460181da09842f78e3d1c72180480c825d03e600343358669071e162c30c81db03ba08d48eb46018b5a434c181882709da3ac420091fe874b097c93d4107805601548f840eda5920c0c4138e3b21c23bf486f85d3074a18049308fcd09da3ac487083a501da414c02c8e3b020e3b8c9568f3525921d7489090851dfa437c803824b0cea4374088879481db438496780ed1e0d4b3e9648303104e38ec8708efd21be174c1d2860081db49847e680731dfa437c8708675210a437412f811101d94b360868268a59338ec0838ee3074a13b475892c92597001c00052c99c7613b475881071dc600ac1d28086a58f014494f52c5809a0b1c94a529f85860772938c05107cd498671d90e11dfa437c2e990d3256e4982937d1b50f3949861d28e3b09da3ac40838ee300ae00ac043500da01a0212913d14f236d38ee77e9226820f3bf486f84ed1d62104c083413b8276073a71bc25f24b920060819270820f041c869446b84660d4a083d0e108d611bc2328f35020e4372235c46b0052012c0248047217e40647c183a509da3ac402d8801060648ba400cefd21be42142d583a50f264a64930446ba1c211ac2378f3488db16ac400446b89da3ac4235802f203247e411b908488d7027c23590bf253e437422680c088d713b4758805b074a49bc77e90df0b5613b4758805b015243842e983a51c6e38ec043875d236a0fb4235846d08ca200277ecefd2109)) (q (ReplayFast.packedGroup 6 0x38fa9aecd6b1ba64384688535b83864d662dd83490a5618442d186fb0dea1a3a64dcc97193632cc641805b26af1314990535589424532993c33b0692414c993804d05994d4e19d83490bd6414c99387f10d5a01349a8c31b05994d3e1ff84091bb94d36017802b1911471e02d91c705ed4d2e2f38664a69305340c65347898623ca99fc5c5267d0c5602d8314a68317b48f9533f889602223d4c02b0f513b3e02d83ec927318448e94681920a323c3408dab1272366c99f8c570056083420987a90ebe0c0c8b29195104e3b3c1de8d9f1b464a6e2eb87b69d9f4a6c6cf85ab09f20b943db933d1b6e35d42e885d31b76170c34281c31d9e36ca94dc195032e129494d8d4d004e16b40e185ff0bb235d299fc6811b564cfc3408dab1272366c4829341268e06540cb8027077a367c6d185ab030a05fc67b8d2509ca3c1a9a3c045008601046cf8d4d19ee08249405341880e4d049a3533b877a108a49cd3490d0236ac482933b268e06046928195032e062c9a58027077a368c21184e512714d2e99f8daaa6931a046d5933b030206542928197263a009c99fc1c1038635346ba81ff11214cee3408dab191e4cfc6ba8b8d1b764d24692933b07fa368a99dc4e726764d2c0c58c56a6974cd40ca819704163534252804d1b3e33dc85f9153240d4cee99a933b26794d260ca85250a56064c174c2e909e205da9a3c3ef080e10349a2cd9f1b4e4d0e2e28cbca67f4cfc209840718ae4d060228d9ea67f4cfc2ec9335191e17fc99dc0291046209c8b2830326761ea462b533f83fe08146a6804318ad4cf62ea85fea67701140208d9f0f9e33da99ac5ab0b5a367c0288d4ca667074c121529b80a2013c6a691a919ed32f622583e48d0314bc0ca851d032e1a0465e8027077a4a6c6d3845b191e0ef46cf843911694a6e6478197032a1a0465e80270d4224142dd929aa647016c1038086a53718246d1841b18ae016c1de8d9f07e200dc0cb81932672020c07880f301ce331293bc201010d32f66d186810d4224142dd8cbd07de182265eccbd18ae323c0e08d4d006a070c6ba8681120a16ec93b87d1112207ec6cd929b1b3e13e437d8db6a537147429584190df60f9c0c484d4a4ef070c6ba80670bca07046a68195032644848da879d24760fb46928dbb09ba05dc17682d31b3607ec8f74cbd838235340e18d7503fa2242350c195032e49da340c905191e0d341a18015002600a465e8d9f2666315c20486a10d02179c2f585e91aea09dc6d18dbb00b24cd449dd29b05ed1a0662b8d9f081224ec2dd86811b46184402d932926724c8c041533988121d7c3ae9165236a493c17b8db70dda36ea49dc5bb069214ac49d86090942368c8a693290c2219942d193378da21bdc3475329998a11bc6d9493b869a0d0c2f385eb1b6609dc6d193290fb311bc66246a1997a367c9998c57081200a40098015120a16ec6478da7236610e499b893b0c221a062d1863b0d021c443508db70b6a1f6249dcd9f076a16ec28e83490a5636cc37b86f11b6e13443478dbb0b6a130c27c86830b46176c49d87d10c16445a99bd339266e368a99cc34d0686065c0c985e70bd609dc0775333920a32f46cf804119ee323c28e852b098a134c9998da7236610e454253338b761494295841b0c1217a46d18dbb09e20fc42718bfe997b2414647834d06760144022804f0486353462b8cf7197a4cca99bcda708ce331299ac197032603c407980e519892c5e16c8b16a6674ccc2dd83d7082a369c6d18465011236ca999c04518ae013c0288d4d0a3a14ac999844b07c2190435584d4a66700a46d380f9081e00043af91950dee1bf46db92a71b3532f610381fd1b3635d45c683ab0bd61fc46dd8d2505a6015c273927905a21f8417b8da2920b0d3419d8247120a36bc64793331b3e011462b8cbd07fe368a65ec04518ae01446a68225005214942958cbd0416081c0fe8dab1b3635d45c683ab1b7613d469284e7144532f665e81cca667323c6d789050a5e147429583c3087a118499982251a9a013467b84d3098a2a12999c51d0a5e0f0c2308c8f1b5e10f419d834d048e287a998c05b01f2020a367c2a70d9d4cbe21e840b236d4cae9958051008a313a995cc5f00863552994c197032603ba482c33b069a091c29781950a3a065c6d78c8f26523534112890508be11841de932b004d4cb606c8cc4a657070c6ba85990b2223940ff92bb1b5524166a68225032a065c482843b087a369c6cf83bd004e070c2c88d7507ca105c62b81fd11c94ca66478daf0a5e065428e81970382129401384611b3e10f445a5327832a065c0ed81c10b1e009a992c377073924160ca8197120a241c013532381e24532990c4e30e9248ea98fc2c303b14c761e084f2a637159c370817509e94c6638786170a61052e0a586b309ad1ade1de83bf08b11a9e35386b70b45444e10880d30706197488947738ee62052116c5270a4213d2114c22d065208a23e0c7030f814c5e87d92e884fb17d437f427984fa0d0413c47c18f821c5a983c6e7260d4c5623e92f6a62743bc39053118f4e0942987c5f103e54c36108885ca617072c15a53098caa4c12983c16f05fd4c161c2855f0e45451e24891468f5f171c0ed425784ae1ebc23a53038a7e1c5a980c6890979460606591808f5b1eb412b52ff8b8e07623d6c7890f59) (q (ReplayFast.packedGroup 6 0x105c637802b1c02016c20a8e1f07de065409d80870606209c41e8e33099e01ea09dc5cd00a21dec7098075082e31bc20a8e1f041a07741608dce80fb1dec7098075082e31bc01584151c3e082c2d68f911c0101d61f982e500ea3374034807c819b16dc159813a80eb0b941f980751a7201ac03ecc6f07fe380203ac0cd1bd20fcc006877b1c2601d403e8c6f005e00ac6b38ca70b9a214203ec075019a37a41f9800d0ef6384c1a6833b00fa045c0918ca7048e00d49bf407d80ea220417280cd1bd21dec70980f100fa4e546378ca7006622ba03ac77b1c2601d46378159024222064408e01029e362c2928343069214ac0c584f31b9e0bec27282d7137d05661f9807518de38041db88811b1606ec0668de900a61dec70980f1272a329c04d818b030a373c68684e505ae056203ac881029e0fcc065807700e9220617280cd1bd20fcc3bd8e1300da380463784011c3e16fc2f592ba85cb1dec709890507e6260c0388cdd110231bc17280cd1bd21dec7099395194e03cc4c64983910231bc17280cd1bd20fcc3bd8e131b16260c66e810f00de4e547008d39194e00ac79a49839b16220463782e5032603346f483f300a61dec7098e010bca24c49ca8ca701e6041c4c1875d01b244840f349318ef6384c482c1251b5d2206172819307e6014c3bd8e130a4a14ac034806d00d6048466e8d8b1c0234e427985e509ca1e7457189c90fca033c90242e5819a37a41f980530ef6384c1728c6f00d201b4035812119ba362c7008d39272a06140dd85e5194e0bc468642e591020b9470f4881819a37a41f9800d0a3a14ac105820d1ace373c2e681dd253e4e141f342e5819a37a43bd8e130b7e4aec2f58d8b04021bf46e740cd9b5e22041f9877b1c261494295812505ca31bc034806d00d633746c58e011a7213cc2f284e50f3a27243ef80cd115f061468642e591020f0c1f985250a3a14ac1728d8b00e6380469c88af1b9e061c2798d0d09a613942628bfe915f0b946c588af041a081c70f91bd1acd22be1728d8b11020fcc0398d391c02149429584e509e62cca172c03111020fcc02988af1b9e080493b875f0eba0c0c8b29121104e493c8ef82e51c6638e43768e1e915f1dec7098125248522061f88e0087e738bc70f88af1bd2101c4988ca7120a453466e83f3271e31ba1f9c3f3115e37a428e852b0082134c68684c514f10fce482914d115e37a47178e1f19ba22041f98e00910324144988ca7032a065c44080f3012e31ba457ce2f1c3e06540cb83bd272e009c70083fd115d4e5e4988ca7120a38bc70f804518de453466e8413271f03cc4b74905920a24c63bd8e13023624c2921c3af26d924c67008e2f1c3e1dec70993951bd216ac0cb8daf272e24c42199243017e088c11b8d67007a4abc3ed8751235e082c9c78c6ea4874e5c3bd8e13272a37a42d58029007e01248db8c6f1ace1f6c02d820b248524c69cb877b1c264e546f48197018200fc024804718de359c686805b041624c29cac04b27294e5e3bd8e1308020fcc6378de9007e4e5622691eaa7270d3419d8197018203140248244a723453466e4905920a1dec0928e129c5f1dec7098e01032e064c9c88905272637a42df92bb0bce38bc2378cdd0222039a9c9c77b1c2614bc28e83c308c2049425353918ef6384c700811b229a33742378e2f21ba1ccc255428984fe0a229c7c117271b00fc04b51cd8bba17942f08e2f1b1638e413082ea8ef738043bd846719b93c0e2dc803d239a46ba3bdcdaf0ef6329c08281931e064e2613380ea9e0738042328e2e905314bc28e8197018a02fc025845880030834000477b81524e2466e938d0ef620a46c5477b9e0631bc02c81e1005603e49c48cdd0ef608049c08dcf1b5e4e3c0378e011a72020c3ae91b5103e1bd471c538fa71233740cb8193021a039a414c197032601c4482825f105103be12f80eea71b3c0c2078c6e8ef73c0c6378059005603e49c48cdd010a1d7489091b5032638042f291ef24e60fb40f382d31a721374125877aa71707f40424f03a71233740548197032601a47818904a713119c7005387a53e07749c2c2c109a94e0e2af81a0a703362c1028e1ea6ff48dc6b340ef832e064c03880eea6fb369c2328da2a6f736ac2008da2a6f311a42338e04a6ef089c3d1c7a30f9133566b5820b1c45327e66a8c9f01e603d46334c9f987e03dc64f4cd5988631fc07c8cd4a6eb14bc292851d0a563354670846519a14dce0c981b6a65b35d41028daaa23b440488e4985a65a26129b8c01b003a179c9ac536f87fa318a9b6c19323114d6e30885ef06860d242dd935b23a61b5417f536b8b7618229b4c6d909e13cd62728f3496fb00b40c38c8295af17946b044478d020d3429283430a56323c2238cc501e6315c035806d1a4a09d46d184f309ca062c53dcd751a4a0d0c1a481931b360bec16b86cf95ae033c5be4447801a1494295806900e201bc62b8da31aea349407c8da7088e13cc1ff84e514f5111e01583ef0bca1e7427284470fbe3cd46cd8777040a07f40c38dab1a9a33dc2e0841503ba04a43678d9ea6cf4da42039366a6d337741fe8de4a6cf0fc46fe4cbd8b8a011420b8cbca6cb149428e852b030a05fc0c584d319f613cc6948dbf1b8613149b1c4e512994d860ca8197077a0114013535f9bda4d746e98763263e) (ReplayFast.packedGroup 6 0x3cc92f4a7b86760d2438c82cc931b220400691fb01de2632440c88118d6314c1018c5a931b26345718a7b1b8e08347074ae39ba608347114a7b88d229e666c820d199126366338c4308d231ca4c1c23926a61902493c927189e314c0fd8c5a87e7065c1f949059b1e07f46b54887920a221c635474d8e9a1efa4a5ccd9041632ea498c5ef04c2494a494cd3504163472457c2390c79220644088ae924f249c10382011a91249e6bc81fd1aa1246e6e5820b1aa11ebe10687ae920b24146c381fd1ac52416102820b1a9122be6e582051af1221e62981ff189d220610682011b0d1f76104820d189d1ebe63582071ac51d8e2f5936a899f065c0c9825f01c90fce11f80be8757171c12081da82b305fc0c281590756062c0ca85250a56065c1f987af0836106427984cf038601b401388870ec61f7444047638a561474269818b19d634b42628d2506760d243b148878a561474269818b06760d246818ddd098a368c3b1c11b0ec60b24155891a910314ac28e84d3032e065403681c3004e064c272894d110e237c44084c1231e03449ba488199ee13146cf47638236463c04e44cf8a4a14ac279818b06860d2417d8763099e0b5c0fd888109ca023c42848818a5e149428e852b1b46046c9204851832a065c4938929004d133e295851d09a606540cb8cf31b02133c6be47af83160eac1f985bb0f5e496c04b806910a233046c0884f08de363a428c7630a4a14ac279818b06920d0c17d834d05ae07ec42882751b4633142728a7b137d21462dd811b109e356465d846f1ad51d8e69081fb1a4a046c68e43f38ec60fcc92d806d0fbb047c089868087e735e41f987af823e1dee089808d0d011d8e67d8d29032a149428e852b032e10642698dbf09e6370c267c4c509ca25344a5808f004d0fce6948063037633ec292852b012e01a466484f31b8613942f283f3197a3fd46e38c9307ee0bc21f9ccfb0a3a14ac2698dbf098a0fc45ff43ab831601141f983ab1a5233ec6df8d7900c61314049936b1b8617a41f893211bb10fce2dd85eb012618221d5c52b0a3a0114269833b0692062c02182c900ee14bc292834305f60eac68e8cef1a924cac26282d701262f341f89240875714ac28e84d303f633cc6be82ab075505660c5815900860fcc2678dcb1ac607ec6c344cf899e08241018d48899f35440ff8d7887e7010c02283f3099e34a467d800d007e1a042608dd30ba601146df80290fba101c3e891b50f3a370a267c04300ee082468e8cef265616ac2038f0709ca35621f9c33b06920b246848dcb1ac60aac6f28d090a3a14ac26983ab898a292a0acc18b032a0cec28e83490a56065c0ac8d091b9636ac08d82c91ac607ec1558d87038601b49b080271bca134c262891a82b3062c0ac83ab1aea080c6cd43ab838601b49b08681022604ec172c41d012d05660c58195032e046c0ac820903fe35e40e1806d26c24d9401341598a5e0654292851d0a56065c68e8cef1aa2080c6a481c300da4d8401384d31aaa4c742629363248104ee22891ea8237010c03a407d9b4e4de4662407b8bda19a203ac2390f5d01063bd8e1300ea0fbc03d8de900fa359c01e85b9023631bc20d8e1f1c02175c02082091b9e060c69c879d0fbe459493f81891a19010603a877b1c26046c6378e010836387c03d8de900fa359c2dc83ef0082459441191fe808301d43bd8e13023631bc700841b1c3e01ec6f4807d1ace16e401e83ef032a0f4493f84bf1a1a01040a682a7102d046e700807b1bd201f46b385b9007a01d41f7811b1a72139409d93231b9e36bc8e68ecf0fbe459485f81871a1904ee03a807700f6108c7008de907de1d7c3ae9165236a493c17b8e330dda38e208dc07500ee01ec211811b00fa359c0fe82071b160eac6e7411b9c02016c03d8de900fa359c2dc803d00ea0fbc0bc92ab1a1901f6700807d008631bc02d800d0092329c014807507de046c04180f101e64e4208dc07d00ea010c03d84231bd2013468684c518de016c01483ef0ebe45943b1813b1c6501f608d92c500ea0fbc03e8e1f0ef6384c700841b18de016c08d8d0d00f637a4262813b8dda4c84040411b8ef6384c03a807d1c3e106c6378e0100f637a42e083ef06760d24719924f0fa246d417b8e390236077437a82cc823701d43bd8e131c02106c63783ef00f637a4719924f0fa246d417b8e390fb61d943eb91850986016c01890e11b9e49dc2828d8b09ca046a03ec1c100f637a403a81950a4a1474295819700fa31bc700813b1c6613442618159011e05ec0138d39263a4d8a0acc07500fa31bc09d807b1bd238042eb85ab03820fbc0ca833b0692065c686803b24fe1f448da879d1a7201ac013858f03ba060c166413b80ea01f46378e010bae01ec6f485ab07de3ca46e792c51a1a39a4783820309c613946c58e39023745ec69c407d80f601dc2fa842300e901ee3bd8e1300f6329c08d939480f71dec70980751c02105c637805b082a387c2eb83ef032a149428e852b032e01f46b384a500a2173403d8d0d02764e04106807100e6373c66e8d3909e64a7c27282f11c661354263894882771dec7098075082e31bc03e8d67032e0654252802b1c02016c20a8e1f0bae0fbc0c980870eba44848da879d1a7201bc0398cdd1b1603cc0f380d91262258203dc07d1ace01443bd8e1300ea))))) (q (q (q (ReplayFast.packedGroup 6 0x1a041748da300e21f62175c2eb02b205441448c570d0201cc0c082e885d70bac0ac8c570bd61bf417442eb8dfa16ec0a882890d0200340ee801d02b2315c0e0834d06860d2429582ff05d201c40f9827b0c22168c352868e85d335d41008d9a851301241d5415182b2315c6a68207023b1bf46cd40ef9aea35340fe8c5680c301040a880ef00c205641d24061823a018432380ef00ea013414486fd05d50a262dd823903b20a242c986ad0c790a262dd823903b201d400682f100920d341a1936b0d5a19048d984a126aa0a2208ec0ef02b21bd449386ed00ea0134175406181de056403083a50bce18442dd833b0692070403a8239009a00540ec863d26b21a9c166406181de01842dd8d8f120a390c0fe820100ea08e41788dd326ba00a40ec8ded263e0a9c2048e3f099e4d7a077c0ef09b60ba403086bd0dea1bb417680750472003499340ef85d2136c70281590ec6047429780ef0a3a14942958ce107de01841d7934d07e5136e2f591fb04c20074039935b03e50fce02a8cab1c8603cc49d43af8ec60fbc077852f0a4a14742958075009a0bc400691fd19c238147218d111bda01549ab42e985d216ec2f5876307de03bc03083af00ea08e4026804905e2003401481d90fe2260c18d8433264e1bb464d83f319d233446668cb50bb6138c88a43f380aa03cc23780831a0637743af84c524550ebe077852f0a4a147429584db00c2081c07786fd075d04760cb823f07e6047420f804b08ae031a1f9c23f07e603140258451083d0ba62f580ef00c20b4c3f881f3001a098403a82e905da1bc4674846f1c15136e65d846f24810ebe664846f1b850bb66b58e43040e1bd46e942e985a617ac3f8800d00ea1d8c1f7806102b217ac16987f100e6014c00682e91a3a081c37e8d2885d3065419d834905b60ba437e93210dee12fc165934885d31bf46e140618dfa0ba42f5876307de056407782ed189601cc8bd87f118f60b4c6218c6309c647f463985db18c6018491d87e110361b3437b868318ed0bb617485eb02b203bc62182ed03e6318c130846f18e50bb60a7834306921bc417f42e982b20bb4174818d1896314c2928343069214ac37a84f5060a31ec16e84e714bd0ba60ac82ed1896314c2928343069214ac1da89270dea13d41828c7b0bc60b742738bd905d221449b88c730cbe194c5ed42e982b21bd463d8029009e317c17483ae85db0564176817d124e0ed60268074875f1bec90e8c7685db056417682f1074b1bf449342f180a201d2176c159188e317c17482ed0df6249c03a800d0dda316c629819506860d240c982fd18f605dc16c85e309ba4452176c2e902b2311c262803b076a314c0dd85bb18ee16d427c87d10fae210c17586f518f6178c34187bf0d32445c15987110c1622bc62742eb82b20cec1a48927059a08e482942e982b20fc46314151808205640ca8193074a0bac0e485c700ea08e4026931f001a00a402881d9054e0544174932b18d6311c63b85ab080e49fc26287d70ef2461442187430f7e312c3418c7b05da464c0bb42e985d20bc40c08d3485e308140c08d2085d30ba46848e271bca16d42cd42e9840a104c6798d93075e35f20a8c04105d6171c11c81d9054e0e9498f807500a2013426b8029001a01240e481590a4a14ac17480ef171a13d417884db02a2336465a8ce5199a104c1d7c3af249d136e69a8d2d19d6351426d8d4082a305442738e2b1bea34642d5859ba17e0ebe8b4874282a322ec0a88d19075e32ca0a8c05509ae064c2cd8d091a2a33fc64184130baa493c261921d076a026c3ed8af302a21d3a2cdc3af194632bc64b84db8826493c267c6830e990ebe02a80f3013645dc6f28df10826166c3aa808285e3149429584f500524cac6238c3f1896310c63d83b50e861314094809b00ba139c3ba89490e7d0bae1d28159110e0bac6358c4f0372133c17880ef024a318c621846718cd0bc60ac82e9189603bc621805d05e205641748c4b0a4a14ac5c691fb18f613d463984e7075e4db44ec867518cd133e0ac80f109b6310c03884ce89b703c40ac87af047e136a3d7c0cb01e2490c64f42f1801a0fcc631936f187e175c1788187188d0bae1d28159110e0ba449482eb0f5e37f4038894b08de24c466a47af874a056444382e912520bac6b1802f00ae2e3471587af0fba1d7404183ff1bf91f768da82f71bf91ebe1d28159110e0ba449482eb01e2133c4a580f301ee328c707823f08a20312174c1950a4a14ac0c9807322f60ba2175c20b02b2221c175800d23f633546ac846508de022c65d8111099d0bae02b820b02b2221c1d282eb0f5e33bc01683bd0826070c29781950a4a14742958197004e490403885d712961e743f28765010603c407983f319111ebe2e283bd0826070c29781950a4a14742958197009e009c92080730bae3474272879d0fc246143d7886107d2112c21247af897e1412175c20b110e3554175818719dd0bae105852f0a4a147429587cf0fa246d43d78d71171a0bac03882612482252c2378cd48f5f0bdc6ac43a582b20e943ee87af12351f7662d87dd18d50e960ac88810b8e01d411c804d00920034014805103b247ec4c683a514f2310c639846f18c529e653c805515c6328c6f28d09081203cc04187650fb63c242198a7b0c812b8e02a8413041a33ec6498dbf0f9e) (ReplayFast.packedGroup 6 0x2174431832d17b71d641cf4bd9871a0d4a5e7c04923b52f360aa8559033d2e36311849522162bca5bec52708b12bce311930295c70f4c53dc14909ad29e614c816705fd276610b90f68b9f0f542e749c987a6135a4c6c5a30dbe07bc17e49858572092236fc6d50dbe168a4c1c383254525fe3828bce874b104c1d241278bca049a4a5c05924ed25261ff9322902f16e440b493b880e40120c7c407031d24c61c192e285db174c17649298b524cf206dc5b701b5246e1c79306920b156c88948e78abe4842231c41308c522ee0329272862b082c18a411182224932383c03b24fd183e383860e900f1c1c40347218abe1c823aac37f0ea922be0388e36910f00f4957488180ce38ea428c5cb263d20ae29e92ec903f102492747dd8b8207723ecc065103d1efe3b891ac8f5f014491b479388322fea3bdc05123d11de69748f1921d91db629b84910ae11da62a8848725b11c861c287208eab155c86f474f86b20e623a2c55f220243ec0cf82db0e411d0e35984d48df70e3414c816706321a8636d82fe8d330c341d046698ad20e5432f831d02ce4b94205460b83423f3407e45db8aa61c142b88bcf1016191c880886b019606822cdcf190e41136e28a851f099f1acc96a446d82ce0e3417d445384ee09ec04f92a8888f1b5c932440b872a49221fac44508a614c21f9c0310b563e421d7c10324450eae02c9006874b16ac77c924e85db169c80841d98be21fc20c7c2031d8d049e3ce9239252d047603685f11df9041e0ca8197024d036e15981ce818f192436440418082000411c85c706760d241da82cd03b101f62b5873c80530b5c0f44001800200a462b407b80f637e42018ddc80f70fc41fb8de080531dec08e804100520fbc03d868123d6041c22b80da80f7023c014c0410a4a14ac03e8681088e01ac27980291b56368c692807b09ca272203dd367197a10346d3402980fa1a04020802900f501f608e8041018e3fd417686a100d2063c9b385e700f9063e0c7804085db01047fa82ed023a0104083936701b50bb608e91eb0082065c05f86370c11063e08380da827705fc27a411d801a00fc3404107832e090405f40db9a9a367c01e818e818f045c09d4089807a16e48d7407b9b4636cc03487d880c300748ee4029803600742dd86110bce168c33283490a564cda000c029000201840208da301b6041c6d38089074a36cc0638681023a01ea063c0410002031c04480291b46036c0308ff51b3e063c07882ec831f01840208197018202fc2198223048235342dc818e874b041c9be408980560224647418fa36e45648d7407b9b7601ec07b8cc500e201bc6ba882b1a4901ee02d80850eba119c8da8cc500de01ea063c1071b4e01040148da301b6000403b8061083e031c2238c8f005611948e38db31b7604762f391f2818f01040148da301b6016c0008061032e022422b80c723d6088c12080f11a9a02148e3875f1b7646548d785b70dda36da083c0410052368c06d805b000201840cb811d1b3e041c0188da300b6111c0c742ed8062016c0c7d3390109047620a934281b70fbc1fa83fb268900a600686810096367c2048da3001a1a040238cf7009235340258d9f00520004030805b023a036c909879282b3040c8f141538c7602f431e40db8b724a62000c0410002036c1f78ff502b1036e06d8daa824f07040248026820f114409d80c701e2088c1208f031a99036e00080610082065c6d1805b01b60224042875f060645948ca8827020e049c063933523fd049e219845108ae369c8d58d9e820f01840208223048211246a64089832e022206dc05b0082065c07880db005200c406084571b3d036e07880610082065c06d80c1027602fc21984571b4e088c1208d9f235635343ed87510891036e07885d7187602a4030818f0096012499a8d9f1a9a036c062822308921e343c991b51e220fb48db842b0aaa11fc23640db8096367c2eb8061008211446d382d50916487a044c029006200bc6cf8d4d08ae090406340018d0200040388d750002036c340806f00c2368c79a8d2480f7349440f8dba8003368c044868100a6111c0308dab080201ec0398001005602143af875d0ed246d4662868100e601042e3801b001a007422383490a56026c23781071a7a18442f791d30cca07740ed8223016210cc31d86a70e4a1a3a083c5d70f3900062eb840100c231fc64392b7020e0004649407b80f6036e0158c8e80f73314200844700c20d0c1a68275008211bc6d9861100f6471c6dd40898d020d341a1937b1b460224125827503da01cc6d583b7088e1a040298061269a02143ae876d236a175c1f681271976322468e809b01b6054c0aa88e70e7d049e223868100a60184042875d236a175c1f683b70eda1d7c0dc8cc5191e349404d874502a6036a044c0892652368a044c077024e4d348ea868100a6111c03080410c224cfc9bd8dab1b3e02142d5875f22ca46dc33484330b120222093c44700c2064c093898512fd05666d5840b1b3d041e042810716f905468b7871680c30104030815102b24cb417682890d0201c42e3800d05d60774161801d069214ac6d18cc508de36cc30885ef23a647cc34742ed9b56082c6a6415982b2315a175cdab041a366a0a8c5bb02a207041448681003a0bac2f482ed0c22499a176cdb302b205441448c570dfa)) (q (ReplayFast.packedGroup 6 0x15a496981f918b507ce0f98aa48eef191c35e8c5a8863156c8e241f3864607cc1ad843105321ddc1bc8c9299830ddc633477788621d5c4fa86fb154d1d5e1ad912488630d6c64480f10e220a9c2188aa701e229f4255835b14c22a8c24d8757141904f60b684f682731ddc09e80030271324e649839e996b43f40cf4c9387161f1488090fb192627d42af8cb38e4242140cf4c938f8a43ec6494caf8a2e149c230475780fe03c41b9830d0eae3a440658ca782fe102c0db4ca3838e32ea63dcc7b036d1f361bc87cc992f4c148c0938299270e2c0b382ff0ab6434a0f9c1f306b632268798aa283e707cc5534c7b83260e340b382ff0dbe086e387821b06a5313e1b481d50d620b2a5a3c55f18f51d5e186807f07321d5c07e47cd90b2218c3a2c7450f992c361ad895884fb1af413e4acd82ca4002223c069012d07ce2238acd03e523863128211044d111e0f980f1161a0a6448d8b4683e7460c0f983950ad22384078828d088d07ce62d80f1051a07ca621c1d50d620b3a566c29912362b345a3c74d06b60e7c51d87c522022d1a566c29908da059c0f0840b019628ec5668a24961b0da414c8b0c983b44ac3c34bfb82be4b425ebc39916db440c0cf4aef8f661e9c0f1830d15dd2d1e4fa8b4715352d8e1c081a09217065414d90f890af038c485481d83a6051416747c3903a1f0c42b4b47819e0e046214b0d871e1c2c0c9846d02ce0d4c205821900e203a2577d2b306620942566c3751066084498887c4930b458c3154959a2023e0a49fc7af09ad215e29f8629189d1d361ba837715991ca61b483470572090a218c43119262a9c394828d0e9907e60fc885700e2102a3a6c74d03e71b6c36b81f3088d24b62c492868e532a9c5278c9308621ca2470cd5f10ae01cc0d347298e521c94470828d25a6111e5308a3b088e2832470c29905fe0bf442ec5ef04bb01cc12e444783c60c3480f4431888e2a9c5278c930e9a10c40db4727868e0ce41a68c8888631b6c36b86eb0e4e10c442e828f11c124361a383390595242e070802691c30e4c4708c830b22163c1a38339043a0b34165804d11f304fc01348e181c623840d3485d88622172470c27b068e0ce40bc82cc90bb0a3c36d86d70dd60e4c6418347067220fa3a6cc5b036d1b4614e868e888f2a9c5278c930e4a111c2e7c607195d132e3a68cb8888f2a9c5278c930e4a111c33086630c8e10c455184cb0b9e1b4437f483f85960b3441cc04d03b51b461ad85f515c61b443128679107220fc8848759168e1c5c34c853d17ad1b465b18b0d091632cc34c45cf86b61a4435285cf0c4a1c4c46188630b461d64496861386e60e7a2e7c90b121a168a265c6fb036d111e323843106b61904254844709163cac5b68625051e41ea227c62516d9111e610885d16e910c6651843106d2132c22386370c6218741ad870b0c26181436b8b2b0a4a3fa456c839f0f8e442438986910dfd111e31b863107261c2c0c9856918b644dc3788447077a220c227841c8997173c1ad84cb042e2fec38586130c0a1b5c59585251fd22b641cf87c722121bfc34886b30e2a14f4549461391c20e4c385861316561bac36848e191c2157466046d186d20e4c3858cab088e0d240e082ca8c2714942a58cc11955132e10b8bfb06d20e4c385819318b63fa489b86f10dae1b44223806112b224b499d837300ee122c1cf8e3d0f9209fc3b780cb01f910c621884cb0b8a16ec30948558e2e186e5ed88628c2712a420e44cb994610c431d85930c2606dc10b83930e16064c2b48c5b1fd21bac37884a9083a331426582cf0472320a218cca3042e0da41ad843103aa092435882cb059e0a646538ad9073e1f143e3910122122bbc0ad861b0ab2067c0aa8a6082b71b640ad461b98622bcc60e443199460da4218852b06921474292852f10aa2cac36d86eb11f20b2c0e0844688631c2c1c9821706d20d6c7f490f9226e23e414d8cb515b20e7c3e287c7220244245778431088e2cac2a5893e8863085c1b4861b0a4e14642908431165612a437886eb083a325c1f480c1130a135265ac39318b61bc4223861b086212a464b802701c632d249fc0d1034123e61ad8959125a24fc47c8af310b61a62662c4a9083a325c1f44aef95fa2bcc5774cc186b630ec4704cbb8536009a2e7c1d50c0e1ac42e74cb3a5821f22651cca3042e0da41c98cb30b1e164431b81d5048a092413380bd016e06dc2b481a7200232d62b48165034d32ce330866307261c2c9b988c71955328e330866307261c2c392864706d2328c65986f70c0e32ac29583490d1e473c1654cb3a6e632ac657c6b10dfd32ae1b490f9226e0a742d14ca386b6328a653c047072615a48f68179034d328e4ac927b127d327e2a283d316fa13423d6d1a507021eb264dc53f1511325e20e804508491d5e3ab87ca990709dc641827a99270c8c5274221885a10bc1104c8f8a3a14bc414845e991344dc850835295b30ddc1b98ad8990f01249414c8380e21fc263fc29d06a531ee06781a090a71094034885298ef012c1f44c738d12168a637c06d233131ae051822098cf03442ae81a0856f0adc1a94c5b8ad20e5432f4b47968e2c3429e86250e2d314e33185a2989f02b423f92f89897086c9504c4786e61dc2621c559034130fe245867a987703448824bfb8cc24a8242ec35b103a) (ReplayFast.packedGroup 6 0x48ae29b897097b3064c5ec5227a4c208dc22e522380960f9a90cc1c504892fb629b853517d9484e1ad8daea423053c27b52058c3a00028eac4b923a947f62048eb0a3e716fc1f351e9a206371a542c5370a6a2a126bac3691ae9477e1b586a70e3547762a484589a530a6c1a5829d1a51476e2a9915f0339050e14d81429dff171c77f51d585364a228e7c377073d473629c85371519472e3d784d3058e13428e3c3690599471616782cd06d2076a8d9c5390a6a2a5a47cc04711f131de2e28c76a35f0d641ad8a28a2f3010c04b42bf8086111a15bc2bf056d409e0d2818c9d0f3a1c80f9027041a39ba743d1791d0e080c73f5179840a0804830515982d213ca6a8c06f00e235425f7c5390a6e2fba65dd13719760d4a85fc7eb0ae138fe42d83a08c370d6c30d8cd0992f154c1bb8ba78ae21e0c0d046a3a1f6440410b82830716325a16fc019001a05320cdc3810322066a126c6a31c7d066e88087b30b0a066c12682de82d705ac0f68300965b12e43454b298b764522072d15901ca168a039c07322f12c865d38b2916420c2459642f3a17e2f1a097c2f3025d40060079000a35b003c00680e698e7220c6398530a35707ec04540e580c2008c07251a3884612aa097c12f0d171a2c1525199832227d26d9c54709a131ae88d8754986b1acc95c42e382aa0b8a611c35721e52d1e1c18b4696eb159c9164259871609625a8cb5103962dd2610c61518d5177e2ec85df0cf12dde1ab839e8f0f0d6c38b42a98da612dc27842918f420ccc154822684a31e143c383330f560a446d98250889f113c6118b770c4e30d2227cc210c46113a610cc2116e94476184911ca327440c702518186da0d4a8bbc0a522271514230911308bd45a6121861122c7171c31d51598042006c07240e9803e006407451558db248b2895c6db0cbd444e1e984aa8d1b1a3425c82a49beb0de46fa44bb89761a3a885c2a306a5004600f80110181438688090fb192d437e25984d4a1a71aac89850bf86122f7a850c42b08fe11d2842c29f05fd418e1ff85e51ffd40461fa84d0a00f00fc0c6500582ce102a800c00d01d105d61c681749f9b440c5e64f83979a2a6a788c3750e9d3c268798aa69e070d4c051c26b01450b8e1bf86c705c61d52334c6db0cd13bf60f682749da70a7c1a94ec7830a109a659c04303b9096688090fb19660d1c64b425584b20cb412a4ebb8dc205bc27b4e518d5e1a8c6294e498086063264bc385192d2f361be8bcc9c87057c1524bcb86fe4b2a5d6c05123452e9e5d68ba7061e2f2a5d6c30b061a2eb271fc6af0b4538f612382451c77012494a4e398042004c060483f87820ef4268469f8d5a152441f469b8092011c164457f8d3e15fc34d4e3786f24b2a719c359044d314e3308c529c5f0d64115483f86d620fc38d4e2b859a013416540c3802e00340614e278046005405f4e238abe0e140cf4e1f86d61ae42a3871a9c2700fc92d4e0f870a4e0a610c6291841382e23487229c0b0dcc1cc4e0190761e1a6fec5c10b7a0b3a6fcc5c30c7937d688d87229be307140e182769bdb09ec13b807123c537a603491e29bcb44fc0ed41738b8e18f2020c1730081378614c86b10d4a26326eec70f239505ce0d581729ba7194c24592f49b9f12c42a283d309a13076068848b183a35220b9c9f50e6a2a9c88f8aa282e305cc0b880269b97211403982749a930df46334c7f8e1a31fa422c27b04ea17bc3f842e78a8a2112051c0a305cd35066a08d4901e603dc7694dc786b20e7a659c55f070a440487d8cb29b7f0b242e582cc97b30a645ec47ad84221eb241fc2cb0b8e20fa110c22106a503f603b80fc9b67078417e4daf86f20e7a0bac56702ea069a3d6c6570f5936ae10490269b3f14542694d938a52146c2694d8f887a489a69cc5e71a7103ee06980fa9b171a0c2654d719ae23fac9678e869ae335c4102820b1fa1361e2ad91549b0301a403682749afb05ac9784d75868e0aec1224d719cca07fc7374d6b8b2e16743324d678bde199a0ecc4f700da0762368c4b70da61a943684d6382fe13da6afc17b059935668bd8c5a9aab1bcc62d4cb5870a157c65a93049aa30a6417d4d499ca23aec07c8f1a85d70bac62b4d4598b236741068dac9a83394472480f51d0934f66ce8d770402316269cc5e90cbd34d60d580ea9a5b20c43154d29897a14c2690c559070a1d540aa8cb49a070e046814d1d85720d4a68cc2990db60bf2020c04114e1345601f82429a2301b490c4d0d80da1fc2684c3ef0bfd01061cb80409a0719545a390fd260933561c98cd499ff155c4984cfb872243e2362c6c10d8a445c92a4cf7a61e466403984f699d70a646278fe90e1a33aa679c25106620b7a305c0d10aba182a668c35b0e2932260a7819e8083334402081f3191131ee35e872083e70d64512404198f607cc356832306d61c246688cf305323fa4165851d25e60102679c37914c2283455186990f8a43ec9654c7b83e61ab4191836b19a203c41468cf30532313c16581c1118e31ea679ca61141a28ec18681e31546407c32a92d320c533be2af89f499d70a647f4838b0e1e2632674c6b302920b3a672c5ed0dd133763968aa699b3198c5954cd58cc619846554cd1954e1cb40f94ccd80de01a40c64cc98ab24412662c3930cc609dc2f88c5a99271ae44e441f9872a))) (q (q (ReplayFast.packedGroup 6 0x1c243118901064604446568c9523f608046464111887a03cc6f78111199d22264448623110912b6387870b26b9129e384870b128e257c4a986231bd613142618d0f258a38d2087c053021e12b45ff8743094d2ffe2e0884f00ee0c141a783450e1646f413b8bff0dfa34f25ffcb3b166e195458844ad8b82213c6da810f0b82213c029805b060a1d0c37884ad1c8a15ac766410f821e2ffa9b7c6570cba304a5ffc1250b82213c9b8405397fe04845ff80430836014a5ffcbff26c705cc62c4bffa6c62ffc63853638086106c782811700a7025c02983050de2129c25587430ad63b346de4117869e0cf408b4bff98c216c49b18bff0de231f25ffcc7918c21704182870f0e1a148c28d852903821af426884f10986138c5ff894d26db18142d1536398c20c149628c490dda31f42718f06a3871c3c384863a8e8714b428d817325aa1182182c30507de1d0c9309348937f14b428d845b051211623a1c743137e01340a487dc9fb33f64632840f1bf53f661ff83f718d11d0e1828743175a4d223a1c51b0a521d0a4dfc9bf060a31b41ff8dfe937f0c14367c41307fa3192200d1c318d210046fd430580860c143ee8bad0d9e4cfc6ff4117822e048c12346cf860a2eb402187dd07e24cfc6f3430587de0c1436793650f374b6c3a046cf860a36941fb8da8860b0c143678dff26ea3692367d36d00d634c40368d8300d2334c0468523068a0d2c36781a7060e080c16b82fb13120344559430587fa0c12367c3ef0a3614a499f934524c23ca49c24305a6da0234034806b00da014c9b793751b1234dc182824b26c6179416b81eb0f360b440c28fd91a150c1669b8d8919b60d1429181a70e1e1c2c1a5852926f2199c14685ed063e0c1471684fb1b9a13ac16c86cf137d4de666d846f1c494dd69b6808d00da01a41f7834f068a1704427827f095606d4146536fa6da01a49b78dad0bce4dc66da846f198d4dbe9b6801d0e1e1c340e0932d0b4617041f88de6a6db010c1f7809702420fbc28d852926ca2eb42679260a6cf10341fb8dfea6cb4d9420183f11bf54d966ef83f71bc54d8e0c58dcca5b714b428d82f125b6117a9b0c60d0ce218aa9afcdeb02e636829aec6651c61132e34184caa6b700c4266525d8cea36d217cc70d0e1617c417c86e88c4318841e5518b88ca3692301c303104e180a082c049046e04148c541e7880201643858821104e448418181e7049619ac6ea846f199601bc92e87a919294d665ca865317214d5e3858d6aa65f00ac2d3932ea6ab10f48db41738e1e1c240b953538e1e1c243388c7102e708e40b945fb8b4e19c42fd534d8d8e376c6cc82d71a8d4d269a48c6107fe377a9a4c3f1081231929a2c3fd1b894d0e203840d1bc54cfe1fe84071bbd4cee0bf8d36a67305ec68253379b0a019c6fd53359b6a19d46d4532d8e1e1c340e083bd0b9a168a995c5d70bb2360a994c5ab0b5237ca993d261093e18628bcc06d22f14c8e248862302954c7e98f89db0c52273a98fc6270c4a274298ec4c30b6a1a72989c4e30bc21b32988c5d90bfd132e15784ca83370ddc1ab82930732066c3e2530f8caa25fa983c49d019e4bca981c3770aa6466a3d6c0d90f594bd61b08625029533563858cd4a5e7154c29c8ba69c770b0c71d4505a4c613942c185050fef1a748f287f6a5e30ab4976c4c716394b96216845ea5c700bc9c552db846e1eba96cc4e50a094b5611b8c86a3b317948ec52d384962202967c08b21463dbe1598f6e83a300f40e850bf86f2155c9899212978b154485f92ee96a32d445e24e7783f639da960ce8107e23a0a78cc5530ae23c6439045198a4e146426852bb8ac24af286dd0db098642f2246d2bb139612344e752bb8932124c5fe52b7a4fe4e322cdc5510b354ace2a284d0938f125c24e89c6a55f049408c845c8f7f0d5c31287bea4931504887522b85320c6495c4f8986b6189496d8dc69c3f1ab4933427d8a1648ac924853512e63e24957896d256625f41bc86ab226225941ac8979256e0c1c70f861d073e1f143e490fb10764bbc13e867e9c3f4adc924853512e64abc4b68e1f12d20c3c4b152b7a49248ac29a89730d5644c44b292af12da25e41ac92b312fa446e1bc911b25954ace3969248a55f1ce492452ab89624562954c60508393e2624389789c2718b49504df181b2491a68cc31b1a31324e0a48c92929300bc4a44c9b822a384a5fdc14117f520fe29c8c9a88630e0c21840db8072036a25dc2a309751f061a680010c3a0cec12340ed840a03b22edc3850bb5114e6f8845282a30d6c3e0414b8a720542096c6b3107e052c7c4812d09ad2e061bc837506e62e0294fd2c3059124fe0a486b3127e33a294cc5510aa62aea674c32319d107d60e181f4a3ab04fc8ea52979d0a07f481252238b7e488a82dc537140d408674090210402416a944c5510aa6153457d52878b920fa25b1c0cf16c549fe00b800d017d49ee02583e498ef115c63b5277a4ee2cc427e8b32a4ef140427f8b44a4e7149c28c84d4a4cf0dac38d50bfa17e21ba2cdc59b0ae149962a892ee906b417c7429025210220d483f525f867e0cd416552558aa20de48cd521983824862927cd71056e36b462c82051aed49361bc897ea49314e44bd52438a722a0291cc3470532320a871c0c103a6438c34d4143896a050a91bc4b502ed) (ReplayFast.packedGroup 6 0x108c0c48307107a208473491b50f3a060c67643078bae345c3e787d1236a1e740c18d4283af130c2628c790312345a0aec10f00060fcc2eb830502ba130c2628c791a2e05ec3db8d4324de20820aec10f265214a428d84d10bae000c0298305067a1c241a58b3111e22d2c211804302ba05ec16681dd163a171c0eb8e691a2d075e2eb83b7107a1a4c41188211cd2445c8b286211a1d05763858b4d0e122d2c2eb87010a4614a42798b4509c6139427084df1a8630e475f882322ca0f2c29f842b0e8e21a438f8b48821f000c02983050a46146c2948de7021e134471484c31662108c0ae81d702f613cc69b84e51689075e6e68e29067a0d2c685812d859a0abc58e410f80a6379c0018305258a364c68584c51662075c211400380a60c1438687090006043c6f38c6d00b604b42e592c51b26342c35d84c5058606349908dcd1c5a08048bd8d88825b014c0878de7000631b401883051c52130c40f87d10fae1f6c8da91850eca0bdc96c8e2d1a6e45ec6c4894b0de63732087c5d700060c140878c61040a35fc6d0890102e637bc6f582ed104246d417b879d1bee45ec697410f860e175c029800308461c34384812d021e0e962e592c50586364c35d410f80a6000c21185d7060e04b408785c702e6129c384870b19f20c9403e893a821f14a428d84d100a6000c21185d7060e04b41db8305021e36e46d88709098624cc6018c590b560e9440f861f0fa21bcc88b86831b79043e294851b09a2175c029800308460c14385810f1c6a31c42618205074a30146c689010ca638c2087c5290a36134402980030846175c183812d095a18ac0878c788c570c14296851b0e12130c601862b0c4a188c5b3893d17f112b6294851b09a2014c2118305120212b463a8c7926a618ae2618c00895b0c142568e4105da208c8b2932f08de32c44578ce6895b175c1d2867112021bcc256412d9a8a31740b98205025a35ec3158dd7074a19c44808dd48c570c14296851b0b964b145e78d9319fa11843f18c94860f175c029800308460c14296851b060e08341018d4518c2315428281730c56172c9628bcf1b2631242308c410fc7131421e8bf88c5731841838c790986498c626917b0dfd000e02983050086000c2e592c51e52076c0eb87e30b5618ac67e820319ea33e40b984c1046e343c6898c8505da00dc6c747e3860a014c0218003258a172c79481d70bae076c6e0935f040618746bf8da1022e13046f782ed104246d43ce846f1a5e333c12f90e48c570c14029804300064b142e59295054e075c26281db0a5a146c002893b0ad61bac6de8173024608dc23084a883af379c68584c502fe34dc27292630afa3c1a002c4e3000a4c82001c053060a000c6f38e29267616d42728f07030a342a0aec5b5060a062468587070fae46140c18d3709ca481a001c3050bae4ca40018df303ae1e746a1818300060c142eb93291be6075c3ce8d431bae080c6ca8db922f605cc2608e3502ba39020ebc3050fbe1f8c8b288270e0e345c0c48dd7040636546dc8173098238d41768e408007000c0eb862b0de60c142eb879d0fc6209c2948523029e13cc38683450e160d2c17d86e90bda25541018dd51b3a0bb40b98dd092ab35fc26192628c57075c001862b02fe348c1018d2a8c570c14387870b0c56060c4aa818919da1f3c8b2882305da451469f462b830634ba0ebc05312a21bfa001d3290bae14a428d84d1060a000c0eb879d0fc2206c31584c3098e37dc680868326260b4c16d8d0d1b821624253462b860a498a0ebc5290a3613449948003060a075c0c18d471a5e130c004c4e300124c820ebc5290a361344994800300a61bfa0aed32900860c1419e834b05da19c4237860d104620bc0ae817b059a07740eb8589044608dc809862b190210f4667415d868a0d2c17f8cb704be31ba001c5d7060a17c48bd80030f3a349c26090131a7e11bc65b40038be2343416985290a4645ec27986bd0bae11e418287090e161f7c3f087e322ca0b448c288270bf2255c0328bff26be130c27c800302b92ffe2eb867124c6130c6f784c11b41255e8bd89551a4e19c42608d3e82bb139461585031852057429c8f1892ab349c0b98d3a91034484387870d0e1623ac59d85a30be217b46bf8def0cba22024a9cb3916621a5c58d49518e121c2c1d8857b0e79253e17e82012361253603387d2927b08dc23049018e1e1c2c444c2611acd14169b18c70894f0134958412d9ba20834638411187661cf2087c2051b29014e2e08053021e044425091c30c0a0704386870f0b82168c01180610a3600543ee812d0e16199428288891202129c4a784c30de237da253c653094d24063848def1c62130c49e894f0c462542444c6f10dee391a282c5230e1614a435e84e309e212b44aa865312ad044608781110a0a148c29486bd09e21704387870d0a36070430285a300c2008c00a87dd025a3684271894d098a130c67c92c51b711416088810f00a61704182870f0e1a146c0e086050b46018401180150fba04b46d082a700ee36f437686f50a0a45ec6dc8d3d268d14166dc8d270b6a130c28244ad860a37bc7188e45006216c417b87df22ca13e43838e41258a344a088c74302e6043c02985c10e1e1c3428d8709038218142d18061004600540ed87dd046e04b446684a70ca612b444488b50046)) (q (ReplayFast.packedGroup 6 0x37ec001c003137e01d40c1812d0076328402481db1b521c2c0828cd708de44fc70c403b800626fc01d805300ea043c7088127030604b470a85ab0bae0c14387870b02ba45944118189215e0b046e482031b0a36a417688891c3106262d5815d22ca208c21e8e1b0a361c242948d0709b213245b58c190c4a17e20c1c1d71b5104b61118053000601d40878e110b560c1470a81831c321834338812d194210f44c2815c825b01d4001812c830701d40018183025a32820c1c0750006043c708803b0e1e0d3c19e870b0152091c4448d85040a080c634818b1b91049e2d583050e1e1c2c2e58da903ae2f3c70a8ca1087a05743ea88310306088c9b08e19111236141028203024d060e2e581db10a2010c6e4820d18d1049e6348f291b91043e00189bf0b82470c2e0807500a6000c182870f0e1a070470a810f0b4617a42f58e1d266e049c6508c87025b08dc6d441278b6205743e891b52475043e03a80031c2a049c70c860d00a616c42e089bf060a1c2c00a92830446043c5e78ca1087a05744a387d50ca634b2087c075021d049e38785e70e16199203ac70f0e1604b49a5812d00a601d421b8439000626fc38581271c4232a40c1913f179d060e0c182d480eb04b403a8dad0e160624133c2670cd506262338cda80eb000c4df830500ea04b41e38901000626fc093803b0cee36341028c710312119c66f43c7800626fc093812d060a0d3c19e870b05aa060c0548247078e010c6f243c79b62108433b8bfc85ab1c3c1a783450e16199433585ef04e9060e2768c911aee012401d8003040a3164034810105c904b6232800300a626fc0968e251b6a17040938e31086e16c41828bcf195a00dc0ae87d10faa1f6c8da876b0eca060c9988c74830717045e78cad0a5a148c28d85291e0a088c0c18ce101ea026c058418380861f74182833d0696463c6c885e500ce48ec45d8e451a7e1bd43768d5e825b014c2328003137e049c7188437060a17d433b8075883a2ff2029c003137e1c3c384812d1bce1704029812d1bce000c6f1870f0e1601d4339934b1bdd01d60018de3030604b46f385c10006378c4df870f0e1a07042f385a300ea326421d894280eb04b46f385c100e9075e38787090b8e08e43214189808601a408582e4825b000c6f1803b08ca119c6f78ccf09da35fc10182051b82062c63040538c7637aa01dc003007626fc387870900a637ac2e3864304723682029c0030076378c18280531bce19dc59b812d00a700ec0018305038217040298de30e1e1c3447585a30bce060e2328dee80a71704001803b1bc61c3c38681c100a619cc6f785e726ae168a03acbcf1b41014e47e936c8077000c4df83050e1e1c340e0807500761704029843705aa2cba029c03b0b8201d40298135000626fc18281c10306364c38687090d761bb41538e1d098a00120c1c1350e1e1c3428d87090a52136470d81d709920b540c48b4a807701d4029803b026a000c4df83050a361c2429481830b9613641e485d7078e386c2648b4b167a188c91443c7899a453c1e343c99c2238a421b84c91679060e03a85b100a600ec00189bf076e0c14387870d0e121c2c0e081831c2210dc5a088ef11da2d0c8db8b3f0c3e168c3e886730ba24484712911723a617b46c48e2d0d8247ba0c1c075000626fc0c184370cee2cfa0c1c0750b62000c182810f179e32840ae916510464a6a087c0031b5101d600189bf0e1e1c2403a91631c2901d6029813500060c14387870d0382364c03a85cb098a2cc4479810e80eb014c09a8d93000626fc1828075060e1324598841d024e060a03ac439140d014e28d852900a64b142688074878f175c33b921e860f38d41448cb085ab23bc9b641d789862cc203ac07500a6000c4df81271c2a4b1470d870909862d2c59e81898c462d220aec03726a9049e387870922c501d60298127086e10e403a815c830717040c18ca880eb01342e080750512060e5e78db080eb32a403a8c9082bb10e421b8305025a2cc41e383c9030a05746528c4100b64a6c41382d523e105761448e211f2231c2096c0030839049e00189bf11de0c14597870f0e1a070420e85c126d9014e00189bf060a341c0938b2f1b26014c59e841f09863ca468b4127886e10e468782891909014e0018305067a1c241a581c11b26014c2e585c11b7e345c20e895280a71c3c38685230a52014c2788d1b09c623dc599810fa552168a029cd070e1e1c2c23291451a25000e182870d0e12000c08785d7025a172c9628d930d760a9c16180530b561edc734882519fa13bc09386eb1a35049e1db870f0e1a148c38585290d7a138c4a684f111ee2d3c47a8cf523a6344c32c86530d8a0c4a029c12d0b961c3438492c51b261aec161810f0bae000c182870f0a4614a40e08d011b82014c2798d2f00ca13943ce812711ee1f846bf85a305a217c493c82db1bed014e09685cb258a07041828053000634040bf842318c2016c917875d236a220417b8df6825b043c2eb800300a60c14386851b0e121c2c29481c109a24ca40ae8df30bfe208441291b509de1e74697812d098e34040bd842318c2254c17b8ecf054e0b046fb84dd1b8222041898589241104b66f985290a361344182833d06962cc4211817b1a02060c0968dc082bb14a428d84d1021e175c0018053060a0fcc0ae81d71662) (q (ReplayFast.packedGroup 6 0xcce20183f11d3d0b0620482c0837f06c439e41bd837a06fc19943a587024c1a18bc0d11c1d0c1e1e09368860b0f0446f936911c50b962ba857911050b5623d848712850b0e2b3915885830ef420783ff216d093e75c84051df108de308861504f502162c485930c7d015602a80f7082202120f3c5ad0bf9075e2588d9f2579062635c922a83070d8431285390e2d04e6104905c825b41e4104905e820b10643fc40618ac612aa018c03d07a1000e0018031020a04b425f8060825b04140188003265a0c140968e110bd217ac09c412d820a00c4001932d060a04b470c85ef0bda04e66fd933726423872096c031020a36a40188105025a4b146838003175a0a9c18282f11c2a0bb409c8822825b00c4082830500064cb45d6833d025a0d2c16685f50ba237ec9318d331b5205ec212879a825b00c40828003175a173428d85290586129c26a8060820b15ec00187af069e0cf4384870b020a1864226844b0222091a082c003175a1acc4a88003265a17445d682a70f5e0c141a7833d020a498430c8417082a1284226844b048e04b46e68c6d194a00ac0c48d890402252c7ff8761049613bc1e7828c825b000c3d781050c3249842198415082e088c9968305025a31742828183040631540c4c5f10dfd060e63c85a90ba23afc37f88230bda20bc9b08c74825b0c14001932d020a4c9c93084150c32113422587af069e0cf4123812d041a17445d682a70e121c2c39e8397062e1ef42778303104a1ea475f9235060d04b66e28c951ba200ac09686fe82e71e74695412d8ba217b42f88dd51af60bb410281e71e6a34aa082c003175a0cf41a592b880c3186496d8da8806300c40308002820335dc1018d9c8187380c27180808063000c2e6803108f2186496d870f077a1c348e98db5000611e430c92db231502c670384e31c8900ee6d284e31b7900c623c80030c324b6c09380030b9a4cb42f684790c324b6c01d83050062041467c84a7018500c60018031265a17b423c861925b600ec5d682a7060a04040584105800600c423c861925b600ec18284c71b72040679480c39b4a36746bb80c31b7902c66dc85a91b4a35dc6de806700eb1a0c91d91e70d3900ee01880b1000600ec20c8e2105e236b201dc003175a498401d8149067a0d2c35982cc8077000c9308741006217342948f2900e900c600180310162380c1788da4806302c423c8003265a00c43cd82f100761194718403b8bce1092018c47900064cb45d685cd077a1c3c386851b0a5200c42f591d3084a49840808d45058600ea080c3050202497459b410188ca3892018cc59020a016c08080b100064cb45d683050e1636c46bb8289192200ac0968dad24ba00c4042875d22424b4c335410180064cb40808dad025b179c2328db4820331642fa800301622eb4182805b0062180c082808500560402082c0b101f204066d88289192102c608280b118b204146d280030f5e18741a7833d020a091c0808467198d04060018bad00a20ef41a58529038201a4080809f23c6129456688f902650456233846519c50416001847925b61864030cbad067a0d2c0308c348187080c92b40b180ee187423c8003265a030c08281150162179c093d18b1b6904563398dad0bce36d2082c00308f21e6c996860500ee1092061c0770c3a11e42fa86770163109400185cd060a14b428d85290e8249843cd8b3708be351471d8075894e3572030c0030b9a014428d8529270d00ee25384d4806301dc1a78351068a493c6a24003806211e44df800300c200ec70140618006377c0308dff006211e403a8077084226fc182870f0e1610dc9ad8b2f22ca08144118da51b0622241768e0680c3018403a409b8ce649f203ac0031b4a026c0018c651e0a088c6ef85c1006211e44df83050e1e1c2c0e081d7179e380c64e85b1086e05743ea8831016219cc03a40b18e1e1c3493e8e070bce250c2d1409b806211e40018c651bfe010c09380b1193a026c08f82e48137000c0828e03008601a404d8cd28163049c021803108f226fc08a823701860b9204dc0310006377c21b870b006e3ae407a809b0faa1dac05884690446379470341278006369208bc46919a50416001803108f226fc01dc1d71b4900c6001803b020a1874018812d1bfe1704632841b1e0a213c08b81271c0d04b601880031bfe018637e8003025a18140018dc50b820414387870d0382168c0308da50b82000c6ef8743179e23bc21e8c9c80c30704386870f0b82168c00a9283004a008c03080031bbe08046d28d830e86463c5e781f519a63274141843d01e62212096c3050f76014e6e28345069617a42f58e0d129e360a018c0031bbe04b401d8031020a000c1828c651c0e36944808d832656014c4a88dc480a7014c4338e69267234c2029c20300a500c609680030062381a029cda51202360a018c031020a169c00183050e1e1c2c6d289011b064cac102805900a637143e98e0d0bda4ad4333405380060c140b980531c1105ce3868709074904b608286710b4e000c182851b0a52377c6d282ed104645948f2815d0f9e32746828237258a19148e58e09054e130c2bf83cb0c522dc2093c0430c8e0c141a78523068a45e422380971b06334c13f806b049e26940d380d11595043e0c28d04820b000c70181731b4901d69a58e0680a713e48a787b68077) (ReplayFast.packedGroup 6 0x196c10a8e191ada30f401781cf089201541ae80ec83cf07a46c28d9103ce016c6c141e9800608141058d4a80af05f408b80db0dfa045402f800300ae35b46c885ad00b207a202bc17d022e036c001805700b2100418a86f31ae5015e08b817d01b604546c281e700ae060469141e78006352c01785d30cea48540f344018ba6000c02c92512242208449483150df235ba18ac5ad03d105f60c586fd022a017c6348c7508ca319208bc6fd02fa045a133c649103105f637e8115000635946c481fd140a036e37e840080bf017c6d68da9081a017c6d680031a9e16b46bb81ff0bb21be437985ff1b7236f44118821232a448406d922119f205f4693405f8e161be4379818b04ce017a093c0030b5a16a46b7405f8e163f64335824b00be049c6328c6908ce3112093c1270b5a00bc105857710420c5489083ab1b0915de98885ff0baa366218ac821104e448418183ab00aa330a093c0031a9635bc6b9820507564724494405f800635947088d891c5a336c2f1805f18da07f407b8576822f062c6364115822a24042ce8da9198e119c6d241158dfa045c08a93351b59045608b86fd062a04546fd86451c31045609381150cea381a18ac25f2599045e37e81171c22049e71284651bfd045e37e81270802000c08b808b1bf6386418a820b18d2172c32243158e162cec32e846f1622097c66b41178dfa049c20081170bfa0c544578114862b000c2328d6d18ea32b407c83148bfb000c29685230a361c2c2948c652482381c1058b3b0cba11a4588825f19a5045e2e58115022e381a2e5c06d109a042c12f877e824f049c6d4440183160fee2008e1118da0fec6ff43f99b5a36a41fc8da48b43146c2948ec08b3b1c3c38585ef04e219ba2cbc003069e0cf41218ff50c05163e01e921c8aef47449714573a6de4d622b7c70b0cba2cea0e8c6830b6e4c744238751177e18940e843a389120e8a2b1c49d2335112e00a838b042e0a647f4890b032e1f0434d80271aa23bf2114c1cb0451104600a85c712710f1e512862715450b5655390ff154500562b9801483eb10c487e91a480f70c64948401580f6231c00a82d50ac5005600a880b00f6231c0fa85fd0895005600a88d921f638dc46643c186ae4b9a182c3791b8d07d60fa82d5860a0f1c46941f5835a231c0fa88b909fa22fa0fac3c10585005600a88ac81cb085c141827a802b06c400a40258aa224c2011c49d003b0e0c9874015804a007400a802301ca10440fa40e5876606ac2e582d50866227c46685970b3a16842c785cb05aa10cc07286570c863c72219c3890502450a208c2d50b960074011865910d50efe2a883c885ab1ce416a43bd8ade18840fd8daa85ab06d416a84790ae6231c46688d90aa215da16ac1b1077e10cc1de841d0b3a163c31f82d507de0ef420f8f0501161ce420890c5217a1bdc37885b921b6002404042d5836a0b544634667870619740698d868ccb000c6ab84c31add19660d580e68c070d3c301464588de335a321c64310fa034446d464381b2034c43c462ba52e022a310d01f03fe418230fc37f12fd043608681030d0118361bb8dc6882310444ae89110c4e2512301c003048917f62a8855311c5172e2b98d6a85830a0416043bf8b3a163c1df83bd1c4e116c22e85490c7916c61ad8af28aff0c241ab9193179915de44c92f511a5141629c85048ae70c1439688d28ac714d445c448d891a12444e3443d863a10f2282c35b260513e61ba839e89c311ec2b844df800649aa26cc38d14f113363598a7a89930a9478144ad88fa4be2253c6ad06d60b3221ec299071e1a82183c35f0ee220aa182c307115a01ec4638735036206ac182853911b210f443b888f0ae20e14405843ba202319a183c43b11460d6c1838893061e38141ce9325114e0de4447866911b1129618783a0860f1f2c3f5830700f6231c45f85390a9a112e2b8843d890e233221dc30700f60ef446388bf0a7210ec3e3910919a21a4427e8a7b117110ee449835b08760c3470243058a9615442a9854d060910ee453921306b6236433491cf111d10de1c78d18860f0c1c1cb871100f61cf21e4c4930ae101ee39b873300f50b96140915680f701ec45888cd079215ec1de841f0af616742cb8665086e25144af847d0ca6386470b82e4886f16742c7863b0b2e199421b811f11b222d43298623210510de0d6888f10ee447c46c43c9919a15ec1e4861d0b1e167431e83bd0a860efc22d823f000202ec2cb866511b221dc24586531c320b92219c07b116110862b084f0882310444a18629121d10463118625120d10162b084f285830e248e0407b85820fbc00e8015080a01ec1f785970b1e1824208407b87de165c2c783f1080e100c03d8609218501ee03d82c107de048609084aa88230ef420890b9081a42da208c3fd07ee42ea202c121012d0b061f785970b1e0ef4160860907a30ffc209840921710f3e1f883fd1d390f1e35583bd078236ca160c58f0b2e0fbc16083f1080e182475042c1877a0b0474043078aca0c1a160c3ef05820f1c09284aa878f0ef49a482c1079e0fc41ff8c5f078d0f3e16083bd26920f3c63183c6879f0b041de9349269e0f1a1e5c64b21e90f262a186b6878f0efc1e083c680f70ef41e482e50af601ea1e4c3bd0af64d921e3c5770ae614c2160c2c1077a0ccc74c83f71d35)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xec02a8003067a0d2c014810102fe014c06180ed0dd60b2c0be8b1a81870d141a5817f05f604042918529024e1bac279834b008a0d1417d870d0a361c2c29486e90b12030a093c5f50dfe14a429184f5008a165c2fa80030e1e0cf4384834b258637e416485a1268a049c08a844d07f1049e3858b09161e2c2c58386c701b5014e02a803b005205fc08080530dd603b42038da081db1c2c59d834506960bec59385230a5213d49a68b3280a701541a2834b007600a40bf82fb0006040419e851b0e1214a416584d100a62c9c4a98dd71b2a0b5c6a14053a67e00ea014c03b00aa014c0bf812700be00a46bd8d2301da061467a40eda3520aac3c884ef06261bac0764029824e017c0148d2b030a33f43758ed11bb500a6014818f030a33b20c7d1a905561e4427783130dd60b646a340298b5a018c89480290f320ff48ca91a9031e4b0c682418f8e121c2c02c9342824f000c6a58d53024e05fc68f41278bb2080c00182d700c6063c6ab92c319e2358437584e71ae5014e01d8055000614b4291851b0a52049c0298d531a96080c11281e902f6347c03181d1005108960018d531a96080c1128d1f05ae4832112c0031ade0d2c19e82cb0a5a148c28d852902f6135467884c7175e07461fe924080a705fc02a834506960bec01d805f024e17d438685230a361c24385852909e6016437f86e90b1217b402981d1267d014e99585ff104244848da822500a637148948d30844b014c6c1405f841207fc6bd40538f3a34cc2328d3e8077015402f80530dee00ec0c281e8842b38241568dc48077017c02986f70a3614a401d85bf03a30114061d24b07cd02c6223809c80770d2c02f803b00a61bc41a280550dee030c17e8003067a0b2c38785230a361c24385852909a202c45d78bbf163a2f0c5d1837f03a218742dd863d09e208545dd8bab0d8e0c346ed42158e762ef424b855125460a045bd41d18a52146c268800306960cf4165852d0e121c2c10a81d081630d2c1a282fd00060cf41658665044a130c6eb8d950162391a112c34b068a0bf46e08d7f016237da10acbbf1782188c5da805908b10746294851b09a2000c1a5833d059637446f58e351ad2363426181fb1639030e001834b067a0b2c1a7852d068a146c38485290bd6326c68687630c12092417f85bf02f6134423081e9018637ac52584c31c69030e06181d116b2188c5ae41d18c5218945db40c397722d7c3138bc880a7017c02a8003067a146c384834b0a52014c62e8c510de21bdc63e82cb18f20ab406185eb0ec6182463885bf09a2318426181d11781030e63e800318a231741a2834b18aa0bf4058c1fb162d014e02f803b00aa1bc437b80530162103c294852309e2000c1a5833d0596030c1038b1b16660ab472384e31c11030e294852309e2030c6ed8dc500b64c82061c00306960cf416584bf0186375c26384c319fa370402791f281871c24103895324ee391c02b8e088163000c1a5833d059614b4291851b0e1214a46b78d73081e13c4920805b09c64c845d886971811014e00187090e16014c02c808a80a71bc401780c30b7e213c30485eb0162014c10381fd1af502c6384870b00b23f62029c34b068a17ac17e85290a4613c43858b3b00a62ccc59386c70162376c6cc856f20c5030e06187090e16081c102c0591b91030e37b800306960cf416587090e16085402c8e1b23fa378a01dc05f0186015410286f70a3614a401d85bf09a236e40be8c591b42130c2048bae842b14a428d84d10e12375c10a8952807700ec2cc860880770054386870f0de2081437b85230a52168c27885eb02fa00ec69e8b1e842b37042048c5c840b000c19e834b03cf1bdc16541178a52148c27a834b068a0bfc08b8d9c82fb000c6ce8d4f055a36e2061c05f00aa05fc0c280c3007e044c92d86f102fa1bdc0f4417d8a52148c27a800306960cf41648d9d068a0d2c17d81179a4e36f416d84e71749030e001834b00aa0cf4164870f069e14b428d87090a52090c0f38115022e05f43c984d3018616f40f48b5716b60f146f984c71a0107a600181e881871c2438781e7018507a60f48d531ade0abc67840c38e121c34001834b067a0b24294851b09a61aec061866503d22d5c5af8b5d078a188c6f541e9a37e0ab41598cfc81870054387870d0a461c24294890916e22dcc2d186230bd213cc0618b6e83cf16ec31e417d8a3614a4296834f067a000c1218115143e045e23085bf008a0f9c37b84d4822b000c6a78c91044a36c2088c5eb1a1903b616d8d9881b7000c6b982ab1a35017e6d6805500be000c6b28c6d005e37341038dff00b6036c043875f0eba46548da92a71c521bac91d8e2c81b71c24385805907f5017e0018d6500aa373419e834b00be38440c2817f0592342c1558d370a4614a49b38dff09e613945d8405f8e121c2c02cc57b0221015e02d83ff1d9901564a8811700aa1be4093405582fa045437e805f01b6045c0f481e700b2000c02a9311104e0c0c37987951ae5015608b81150dfa017c06d817d03d2079c02a8823262101560768057022e045437e805f01b605f40f385d90376465402a881881db045406d811702fa07a44744057822a036c08b817d03d2015c38586c11675015608a86fd00be036c08b817d03d2079c3858b3b0bb2000c38085ff1042209c89083030756) (ReplayFast.packedGroup 6 0x4c7c4cb89990c46266a023c4a909561054230403d822a1f0401e83891216085c1b183490d36073402382cd05921bdc0838d810382112c17587350dd6191c292852b0326284c4f08a01196a34840a784fb1415045601e83891216085c87c8fe9040a02a415d811521ee35d40ea8049039a191c1058153017644c412081ab06262aac4be89fb183a299a189c313068a14e413e83afa23e27e21a2c61f0bb627a2189c3130a722aa2189caab12fe0dfc5314241890e12244bc41538362085c01e8fe9040a0e2408a90f700920d1208ac38906c6011c1028241059e085c63f85c3007a0d2c0a98115035605620a9c09f04820b3c2e18719042e18440a98ccd06250d2e13d818f04e90aee39d81b105750d168f6859d10890aee0208976840b00f410b8363251a090c1a282bb03a6171c1c4926d086618442f3820485770e2401e90f906c6085c12182bb251a1bfc1c49341086617c491c434586c6085c1c48c7f008e04546668410822b21ac0388432808f085c01e83630712011c39487c106a5011e01e83891216085c1b18047039a045487b81d505720b1c1a9834b109e0fbc37881791b36368c6dd8db71a4a178434182db06890d2e1c48217022a43dc1b1803d05720d4c083834b017636041d7857b272a468a1d7c217022a43dc1b18389007a0ae41a981070a3a0d2c29784591b020754023842502920f9a1a5c389042e045487b8363007a0ae41a981970362438a03ac5af00e9045601e861d00023fa41c48217022a162431b83af04ea1fc40d8859c857b0f4419983cf1d3104561c4803d0c3a000487c82bd042e011c48581cd0c2208142f685e70dfd00f61b1834b0e120d3c387800300520b2c164803d0c06090c2e1811518ee1bdc31d84511d8d04561b1834b00061acc165403d86c60d2c00182c905961c3c1a7870d0712045401e827b04ea1ac4044411586960d8c00182cb05921c3c38486f71bf204544fe81851a8916861de88e48b3b005c00680c08b2f13343a08ce88aef0a649a843eb8aaa12141f584768adf3ce42728f64843f087c7094523a206469228dc31709eb1e0c1d144ef8dca1b8c02a44eb8aa62d8a260c35b10a9104610b841088a7085c0728283082309d489a8411048511261e98bd0880344048d243fb9be246921fcc2db05ae40aa1f9cfaf05b23e5a1f1c093011e009a018c5b9098a00c21e2c35b239d0eae2b081f0868b1f642759258802b00548ef4315802a328a189c0151975093600a824c82e300540b842f9802a2b32176c0151bc1093e00a8c52844b00547284215802a215a105c01519a9081600a8caa83d3005439341d1802a33aa0e6c01508a5041e00a8106831f005449c4173802a26320aec0150dbd043e00a91728203005435340b3802a02ca061c01523c1022600a91d280ab00542d14027802a009a01ec047257d00ee02283e280530054044803d018600a40e1803b0bea0154387870d021e1bfc2f8917b0b46049c2e285d702ba04046958dd51ba21e7491982ec82bb1c2c89f410f802a1c3c38685c923a6043c093c0031b8a08246ad410f800604046a98dd50416367462e85cb08de332a080c003041208346b68d4f18a2172c2378cbe8113005401e80c30052070c01d805500061c3c296870d0a46146c29480892482175c06d8101021e17c42d1882d0b4a07a48ff8821236a1e747678d1f02f63142087c5290a5a000c291851b2482036c2788b32820300a404485290a5a000c291851b2482036c02a803b007a030c2fa833d0696040435e84f117624a7c37f4101805202240018055007a030c0e1870f067a0d2c6b985f1105a0b2c58d40db8006137427184e51ae60be468f408980aa00f40618003067a0d2c04492c305922c6c00a80550052030c386870f038600f404485c90b464b0c29485230be213c406d810109c62cca080cdc50556341206dc0db1bb5022602a803b0b5a030c044821503d2175c8ff8821104e46d4181879d020205e46954101855a25246a1817b18f10226001834b067a015416580c3163500f606180290076015408085ad007a37046ef82090bae47fc4118821104e46548da830323521e744a48d011a5e05ec630403d8b5a1c24385803d1b8a175c044820b1b3a31742608dd5021e17e433a8204821f175c411882122ca46d43e7879d19fa05ec69540898bae16b41f991ff1cd231744108cfd02f646d40b9403d8b5a0824758810f024e0fcc704815d007a16b4386870922ca465401888870112073c25f82a70d76170c70186270c523042093c5ad0e1a148c384852918ca31e440b91ff054e208c8b291950062221c04484bf0d76170c3758c7109e231f431484e31811043e1048127021d0576411933d0dd63832087d281021d049e10492811d6216b440b91ff054e208c8b28031097e06140938c9b19f1049e38687091a2e321435d815d0b86343a080c0030a5a148c28d85291aa6355c92085d70202022c0c78c51024e353a0c7c20d07e5049e2d58003193613046458d6d0cea093a080c0030e121c2c02c8d4e818700ec99f8055007600a49a2800308260ff42068d5b18ca37ec1048cbd1c06030c70385d30bf6208c8ca81cd193a326c6d240c392023692014c03b00521b3c06140ed8c4a36c2061c03b00aa281402fc0030186017c6a940c3800608241018d4a80a71d641848e048053)) (q (ReplayFast.packedGroup 6 0x4c63941c3802609320b8c01302e1070600982f882fb004c17641738026093a0aec013044904660098214822f004c0e8410f802605ca080c01302b903be009810e8167004c0804055802602ca013c01300a9006e01380138036004c077811706d60bea077c0ef0232224435d85a2822f004c19a801b072e04640e1889103821aec1de81c705fa13ea077c1e710e5004e00d8119038622440e086bb077a03bc08b86f70642004c43f830f02fa3f8c832818506250c8600d86b701de0e5c39e83b1036d079e00982fb003503be00d8119038622440e086bb077a16642c881c70c12168c37886f7012a0c3c18682cb01de34f448f8917226e11b41c58693060223744898923029e16820bec8910232070c0e086590b760ab41d641178232070c44881c10d760ef40e381e680371aec1908119038622440e083bd038e22a41b286f10dee0b2c1d4801b1a7a05f40bf81168643046419046bb912207040e1811903161bf46b840cd898e00e406646818a6e19961ab92548b3f1b6462d41198766046446443f38a4620ca0e2c62503890926243865701b2095c64b41198d021cb408c41c5890e14e4886411991522354332811921e607140e0835507e6167c12446b78e6e0bea353c53f09811a868c683a28d37154433646938e160e3c89b468185f622a2332c665076622a2332c66505f519be29c83a28cdb127497a4665802621ca32cc1c3038216ba17ac5490e350bbe17a82ef06a50176094805d0e7d00be2db802f12920ab4103878e819b04a4066464980d2042c77842a18daa0a8417f4645a47a32e2321c3611c7e1c5a175c3771b8e0bac7c4463f93f220ac4f8463d832a02cc3e04621961a43aa096c12d0115114e1c5821704ea07b4384836d08a602cc0ca8ed288a70db4384838b042e1f048cf845282a7416c29a8a09072e054a176c31b05d90dee1bd8aee8c27064c67d433388120cca08ec00302390f4600192a48683151c1e8418986d606220f4c34103d1180e2e08cb28bff18c462545fd8006353a148c35d052105ce1c5817285db0e2c17645e1869234a211cc239244d13be1b088e083a30c6c0e842b780060ada10fc323186907a61a781e882a70ddc2ea850b112213bc3e2910121f6067c0d0821f029e032c5058bcd14021cb4355831d1426283c67f93050e4227fc32386bd071644ec17f86ff03de0cdc1508152843f12c41bb85d50a1614cc0cf814f043e1ad41ee84d0843f175410f8a130bfa21c43ac84ef8d5644c42f0421f8baa087c8d289fe843f1594448821f0e4a48b210fc5651656087c27745fda5d2283a24cc499093a2cda2fdc2590f89178e2b58739036d17864fe860d1405175629c8a1084af0dd4285850d08ea095c3f9832917b51006200880a8b930a7c0b091f68b870db431c92748b5b1c248c045ab87260d4a1f9c35911290b8e14982e2803716b400d42bb86ee44745e640218cda4c22009c2bb01e21c24009836d004244dc9b983b30b5900861d483710042004c1b681c5038217241c8838d0b860fcc2d582490c3a232446a889b0ba715444c145ab8b920e4400980f11c720a342d545c3857624ac010895b00822474497835706120e643e290fb0ba502fe1ab856280431cc4009836d07621722009c0f10026008405f85c28ba710c448a40fb891203ea2e5c3d30839170e2e188a90e5a170c15d870901e24dcc2e5913706aa232487988d48b97172c1c8839511aa2254482889a8b9717242e1c3b30b85172615d918289f713ec48c830d122d0aee39781ad0575170e0e281c106ce090c00d42bb9116232446a82bb21fd16f629c84c08b43195465a459f8c3a22a446488d505f64bdc31c847d11651566186839c88db070c0e3831d08d910ee1bb8f8887e7127446442fb85f622941f988cf038233a421d88c306b60dcc450830907361f2c3f588cf0a7243b4464445186120fe61ad8c470e290fce46788b70a7a0bec4528373038e07041f986910d2e228419182cb06d222547c488c887e7233c45b853d05f62294467835b0e2a218c3ac861285f7233c0e1831d08a222f40e3846d111615641ad82fb029e0ddc4ac819e85f7070c0e382fb06020e3c35e90bf11a90ec60c9870b072a44da190c01b11510c4e1598f6281db03b418983f31f450c4e16e83f9203d03b683383f91f5d006e1d483b10642006c384859f0b2218f418985bd0b4203b447f43138b3e1644384863d0dee170c384817d062636c22e1c17d12050c8600d833d038e07042e1832103cd170e00d85bd112103b607688fa8b7b070c0e08dad1a9e07fc6bb45b98e4619cc2b845a1838607042d043ad8b72399200dc1c5038e0eb41a981b1003516ee7f7902903fa3a2217ec6f105f916e61008fd08b5f3f8c73f81fd203d006e009801b004202fc34045ad838a071c1b29219240a0d4a2d5c63906da48622d2cf5f09863d5a2d1c5990b22070c0e083bd1fc6407c30481fd012a39fa21dc1b310e606d42d188a9087616921d0c309074110ee1bb843b16ed16960d6888a887710ec3e245a383661cdc43f8921036a06b448c875711b9055e49b815689f70c2c187892488a305bc94943d18d56443a1e7c56522a90d1615587b923510c4e4908625123d0bae3e2850b24490aee068888a848311f495642058d724a2a0a9c549043e1c6c2dd8054822b120424389ca820f) (ReplayFast.packedGroup 6 0xc8430285e90bd6162480f8081021f05ec18080ed056502060408e6e801316d4004408180b60b6c8149321097e130c9309020809b011c1db86f70dfa0c8430285e90bd6179c2c485d1076606140408269009a00bc08790371ce23f4c27183a6821f0ec416d8e631cf60ab427186830b6e163c3668e731092013c8f283350d3901362f385eb0bd2181419086fd0dee011c0c2808104d20ecc0148589009a20e408782b9058a08bc09182b3051a0ed41d88d9706a611bc1318f14876b35e41a9826308de3c321d8c30d02f213dc2718be284d3415c82a82691cf2016c99084bf0986498481e4081830a011c37b83210bce174403383b103f6080404082d905660ed408782ed1d650ed603382ed1cd5043e1d986fd0b2616242ca804d10720ae4091810f0519020619083b1040207ec3028185076600a42f485e70b1239b475a83b5009a20e4091808105720a34339861323123aba1d8c605030a0ecc02380290dee1bf419085e90bce16242e883b1009a20e415c82c5045e10dc6ec90b306a6048c1468263089711bc7904437808e0b7603386f70dfa179c2e8923b09c61f843f2881b0f3e0b7436686cb03d61a0c32a90b085bb011c2e885e70bd2181419086fd0dee06141d8804d00ce0b740bc814926423ee493084c31f610ec603383b707c648ec27187df0fc2206c1338ff90d064c4c0bc83b087c73a5c0fe8ffa84cf06ec0fe8e931d2a1a0c2db82670d910ec691881fd1d2e0b7473043a78d060bdc0dc85b7018f1f7c3f088191036031a19ac4bf09860f9c73942db80b6081c9908fdf097e130c7ea804f07cd00be73e8fe1207200bc82c4269a06a39e41038fdc809b01343ee40478bd60c8437e8047066a09a41d8817905b509a61f185eb06421bf402383350762181401485e704d208040fe8dc31fe60ed402690950fba4a0c33982b9058a08bc8488353074e048c409857b0c2606da1f1c5eb06421bf402383350762181401485e90bce3a946318e8f1cea3aa40fd82d91cce0acc1da804d1d461f7494186731fd2204c74f4335866a3a0a1d8c0470dee1bf419086050bd217ac2f383b1205e39d4824904b1eb2081c2658fd720764b543a08bad24c21ebc17891310a8a357493983690797117c28f82cd067e197c02c43b1808e1bdc37e83210bd2179c13483b103f608047538ea91cb6399c26583ad1d310ec62f385e90c0a0c8437e804704d206ec37b85d11d1e426484d8f6d03fa1a0c2638ff3075a135c84589350b6a0f2c38343ada5aa1bdc302874124c21ebc178854524e6048c22f857b22250dc614c810e84d3425c1008ea4849b085c13f41238766181414181af0e5a15ca035c33f2271011e37b86fd064218142f485eb0bce16241b883ad00d613dc0c282690c0609343c98649008a0f9c1d8854524e6048c65e844d0af6011a1e2c10b088d09a6167811f9e0a08bc1b482cd067e047c08582be823f09fc08f826880d71bdc37e860502f601ac1e282cf1e0a074c42043c580d618140bd86f70dfa17a42f385890c0609343c986491de201141f38545221e048c1d8c3c5013a0ec40fd9096878b46ac848424d849a07ec80590091e92132c7fe424da132426c7b68ff3049a422a1d8c3b108d23c7a1d8c1fb08d23c021d6c3210bce17ac2f486fd0dee0dc48179049208e412c16d817b00d63d64265903b0c923bc4787812308d2410216dc5e90bd6412c8178f9b06020b6c15943718dee1bf42f485eb20ba408c83b81fb05b23f9c15986031e0a0c0414c83691abd0cd682e820120450bf63e587eb0f8a43ec1bc85510a7216e42de41af85fa06bc302912721e506be17e86050bd6179c2fa833517d2194c0d78add25d243fc43680cb107609e414186790c4a2d920d7c71d035e1cf219ac6050bea452c5c18655259607d44368add107619f424381af17c90bf630285e90bd6179c1d882fd17d62fa419a8c5b0a722b742a992f50ae22d944059101062246945c1431187260f1217ec3b10c0a17a42f585e70622316c1d6854f05fa0d6c29c850525ea466c55f837106ea0f1456542fd875a153c2f485e718b618142fa8ae905fa2e4c8748e0123490bf630285e90bce316c5748377064217ac37e82fd056610dc1808bb3029e0c3c1ab8bd686230ec43028c1506b617ac2f38311181e14e42a792f523362da41b88375172a0f161419142862318141888c14876318142438335075a30546078605062317a42f586fd035e2bac1e283770aba0fcc3e28b9522020bf4188819e875b18142f485eb0bce316c3998c0d15ca0f141bb855d07e61f145c79101033e1bf417e8311829e0c4219acbeb0e662f92190c60514090c4618082b285fb18142f485e70bea0bf439b872d150638dc329886d10e220ec3ac867d0d32121c59a42fd85fa0c4459c8ae90d32316c3e28c1521f638da188c2fd06210c4e0b484f686230dcc1ad839f0f961fac1888c5b0e662b9429c90ec86230d6c87983970e7a06b457542fd86e60bf459c835b073e43cc3e28b3b2202056c5e68b3285fb0dcc18686990f8a44045e6855d05fa067c9088c0885fb0d6c879855d17ae053c27b8c0b0e66301c17dc4870a090be631186a685db138c188923a8567181452c424f9f66138c7dd424d8566362a112c5a90d39004e0098452842b004c31e41e780260f8a0e8c013089500560098014838f))) (q (q (ReplayFast.packedGroup 6 0xa4688487030f0e0a448dc439986b60dd41cc87c70e063e2431282110f7e0a4628782908217195c08544738a6e00c20e2c361038911be1af932288db1224040425784ae1c52234d101062d114e24e85da84a30e140c88705168e033c10888e70d7a0942225d0fb18f509062ae865701b246948b88240886f154423d842b234a036432e924687c70c8c62143cb86f243c449843c58f0244c21dfc37906b243c421843bb890e0ee6329924c876f121c97a43b58702121c06c92f2846b1a4411a431f86ee47a48d242fd85fa484a01ec281063e00f21d8c7b30f4e0dcc0f18cf283f30f5c20f40ed85a607e407643ad8d5a0dac2bb43358dba1b4c01342dd8c6a1c6a117c169079d047e08f88c505ba14e44688739119622ac11782dd0a720eb2195c6b315c50b7646584870a9e0cd487686470ca6195c405880d11ae22748b5910907260b74065832b075b1cb4468432b87760ee438181830ffe225c197832b01ca21ac43a856311550cd62438334874f0f4c250851908b50dc63128642866b43b43f783b70772153c23843218e1212c4355901120890bb61ca80c885bb0edc1dc854f08e508be46b8487045d0b6e98284691c1d0b662168026857303bc00d83df09a50ace35c913084d3139c390422f8ab60edc1dc822e823f06b408f426785320c6448d411f823e223212bc6910e2e08d630e8c9e80270a0c009411f8e6e047a117ce370ca61d6a0fbc35b264907ae31184c0823f234408f835b0366157461d88748377139c85f41a78dce13da08fc1b51155043e06980d1159d042e06983750912153c12b919b07460ca497e880a818f04640d340838c7e279a040c0590a1a199a03ac53f077d018633e8837260901661c184890cba25fa026c3752335011e29b83be80630d6492a402f89ce138c7d94009975a1acc9304005821e013402383b70dee1bf419086050bd217ac2f385890ba2002402c8005206e42d403384e324761f7c3f09165103600bc7fc803104ce423402283e7097e020a017c067264212fc262926121190016004810f009a1bdc37e83210c0a17a42f585e7000a41640fd8201203a3adc08f8602800b0c8437e86f7009a043c0048059008e18142f485eb0bce17442718061000a0b3c7ef8207055639ec6b18bb0800b138c02c86050bd600bc1858005097e1314930903e805f17ac2e882b3222a40fc5d6802f0f5d0186271806703f60b648ec9321222a1f843f284bf10361e7c36581eb0caa406c93090c080b317a42f58f771ebe3e1c0fd820105b23d3c72e82b30c063c14017c23525c10026087804d008e1bf419086050bd217ac2f385d1005e002402c80611eaa3de472b806703fa3d145d682f124c20a9c7b984bf00e901860308f610402397a030c0611caa016c1038f4124e24c8202cc64900b202047ae846f1dcd02060308f8508de3bba030c06709c61a0c16c826880b33dd42378ee8801300bc087804d008e0edc37b86fd064217a42f585e70ba2135c02c80090376019c0308f791eea3dac2718683247616d406340618bd207ec03084c31e8e3dec3018f0505b208d497082b280c307ec03385e90216180c9908f5080b30164004c5a51ec200247ab405980ce016426180611ef2395c91d923d103d018603382012642397a02cce5904023daa017c10f009a011c37b86fd064218142e884c724c600bc03081fb04020204157805909ae2ebc16783b317c20b6c18682b282170b3c30285eb0bce3c14021822f046a0f1497082cd05660cfc0f1827f17150166087804d0dee1bf430285e90bce01640bf8f95075a3f3a02cc5e91cda4b543a08bad0f5e0bc49308235226249cc6ae8545059a117c28f833f1a720162030c047005e019c263810f009a1bdc37e86050bd2179c0309321021506be898873c8217179c2f486fd008e01340878083064242cc1d683e28107019c3249321089642ca030c067098e135c0419321216611bc79086570ca611940858b8b180a42940308b2a8107019c26381af005a4c84859908f0b6a32e479187db0ad61d942328083214a03c425541af9d2e3a34322923a805f131c08780470dfa17a42f5802f207206bc004902c835f17ac2f4903909c6131c3a485e70bd640d42e88ecf08de39c43248f0c805f011c263810f009a0c8430285e90bd6179c04082af20ae00bc125936f021e1cd439681af051900be37b86fd0c0a17a42f585e705720e5c18682b303ee0b6c167802f175e2de426b838b0c9209fa16dc60505b608d49708bad09ae2eba16dc5930b1216548298371050d0ae615c84d707662f8215cc2db0f5e498411182b885b70b3c1d98ba8857349cc15c82cf25aa1d043d782f11aba44c42a2823507950ae65bc8ba908662d5a087c04d008e1bdc37e85e90bd6043c8159029203e02047a9410f809a011c37b86fd064217a42e8810f1ed2419c84484c70402498c745817f1f5d043e023804d0dee1bf408780671ec641942639320821f011c37b85e70ba20b6408741238532471a087c06709c648ec3f087e510361e7c98986cb03d61a0c32a90868103131c1578004809b011c37b86fd064217a42f585d1009a0204033810f0246080416c82b3060205ec1768e8884d3496491d4123821e011c16e8080821f020402686fd064217a483385e90bd608040878e8a810301342f485eb2056013402386f70dfa) (ReplayFast.packedGroup 6 0x5a42b386d10cca0c8c39e86ad01021ae436e85b9094d020602c81750ad6199439e86b7091206dc11680808dc7145c5be46d586e60dd44d0405980b21aa40ba856b0d6e1cf2354c56b0cc901662b581b702d2159c95e80588d4f11ec4e9467d8bd21092253d2670a2e13ca02cc56b02ea199419181b702d247542b38059018e2074356873c80b315ac254856b0cca016413e86cf0d5215ac0ba86650d9e0c8c0db816904fa0da439e86ad103a129c06486a70cf91ae635c837c8d531b8c28086a8894f15ac39e86ad0dc60c8c368833f24be129c30c81850a021aa421386d50de21ae2332c707036d01662b581b7045a01622e9c37906e62b6a0d7c77704a903f624e85d280b315ac0db8175035e016424486b723660e8c407876f01f9152654a810b146d06be02c81750d6e46cc1d188150eb215241dd8707035d01662b581b7150a0e8c407876f091205d402c80fd87224754191816901920464065814501fa063202cc3a3102a1d64405916b0cca0164380ca3d0776290202cc0590ddf042c55546658a9e1cb436c82ed0a92316c065810b0c8e428451a457393d213ac5174549955220cc51e437d8daa1bfa190c9fb09d6290218bc9f709d628f20d7ca4110662ab20d3c549002905d60ba896d0ad606dc0d3854f035e0c5c258817504fa15cc98d897b12d611441d086910f96373c3f584e112e10c5e0d3817504fa25cc18b897d077625e218bc27d0e5a25ec4bc882b22ba43b20d3c96902eb0c840ba81a713d603442a7837d1016440418b819d14ee19660a783ce86fb0e8c337853714ea434c53541a7845a05d61908175091229b44f5853501a2146c36491db14ee0df40a781a714ad05d6190865914da14d41d1880b101a43ec884882b14ea05d43968a5714ee2f2c539465986422912321c53714b50c86244856b064206da2b9c36d02d2190a190c56703261bbc1ab86650a6614dc29a857306da19648798a9506422a2a32cc72d0ace064c54c8321151d15ce2998567032646cc8e684b10cb215cc27846658dde0e8c405881521f61d641d086650e5a05d438046658e0e1c643328aac8e330e8c40a875907422034884880b21f620ac38c84b126361c0653383792596298a377c56b036e159c0c986ef0a6614e429b853514a62924525836d06411bbe1d1880b21f61c843968a5506f24b2c52841af835e25b40d781150ad61bbc0d7827d12d225842a78571102a1d641d0896b02eb1b8438081748dcf14e453a46498a6a29b20d7c56b035e06da2b9c6dd0c910b0e16f818c845b12c416141af8ad61b9c2b584ab091208b4390872d02d206bc38d8081950a02042808bf1153200745c24081950602045c1422d8e421cb4244856b095605a438d8573035f44c431c8549035e08b48ee845f017a448a38dc1690ace064c10b8391019216b43808ebb165a13ca2b9ca850e3615cc54147218ad61c1c39e471b8a02292c38cc66515311c1e36c82ed0e03069427b46f986b62ab237ac045242d1b9e11781690e7a0db432146e393ae275400e89a88d5326944e6801d139506be36c86eb035d0b761b686a905b91b7e36c84f68dab0db430286f70b721c6a061c0c3016e006a367c48708f6273a366c357009916ae38582170b5515de3668577130d1b36187830d135d1b2e24889c08d93154c5d346c59dc23abc0798f328d830a942ca87f08d770de4405874510291ae628b928e8c6f18dc31880268187030c00d4461a58e118235bc6ad22611a9e1f486190b7e1714429469d8dd61bcc166469380063472341c6050c0e009a063c391018d03fe3b980fe8cfb1074333c6f109ed190e5ba86432089196698c85fe8c9312c40e183350c8b0f7495940c381864912321c6350c5e0cd22b9c573249901ee0b7807a8c2705b4309463f905612748b7463d8a6a14dc57643f986121a5c1fc44cf89621514267461382c6006a2bbc309131114660d582d08a23166416889750e622a7455081ab223e27ca168ca9d14de25d428882d10a3215dc3298aa08ba3127c1e9841e85a3166439782d08a2306b416844418bfe009a168ca9b153a0b442cc897514de1104511835921e62a82220c49d06da11042a48639208a387c550851124aa14d4548451186ae2932220c5bb07762a82168c72d0b31002e168800a84570d6424e8537015a189c2e8876d0a2211043f687590f4a08aa2e8c359101a20543d08759045708ac1968dc6845702b4313822a8b7714dc54345b98c6a18bc01345b586ae0f2a029c81506ae014a2d1d141054916662cc8a9e879313ac880880b0aa614dc1e445998b3206d42d145a587be135a2d1c59912ea06b4537835b224a27ca2ccc5a3072e16622d1ca9b036e29bc4ba85a306b614e4550848924a9168e53785a306e619a452f45a392ea12241ad85390a9e466a2ccc59914de2a6c4ba85a30a9e2a741db8a228b4714e40d58735153a27cc2298aa08b430e8c3c18d488b3329bc0d58a9b12ea28e429c89f309eb13d42754461975a11822c8c55322be13aa234c37706b60e7c23487c48aef15dc87e91191541163e34e84d39086134a2c3c70d233d15de63389f28a330de41bb8afa823f20c428c405d823e0172005c11f0015156e08f873e8a33047c40144fb823e161a269c11f1009132e08f91168987047c3a5449581a6195c31184951e5619ec19483272221)) (q (ReplayFast.packedGroup 6 0x4fc5308d210d322a6c0eac7c5039b112c354413f8026032c16a4021835204fc551836d035246644fa855f06f21c145068a3b0caa0f2c984802106520d5c434886d061a293c3d5883b14c21ab491582531d762a4c1018a9b0a7619e403084af086a1d1a0a8c3c7262904fe51d8aa303e633bc1e5401586da085c122913507261c2c48581d5039a198c330820b0a3a0052095c3b10ab104361c7912a81af0e3c8a8929d10ba197a06ac13f028a006a057ca7119ba06a407880ae80ab1b6c1c98283042e0a8417f8173066e0a7c02a40afa33227d45518aa511821b4c1bb883f0c4613cc111842b08fa15740a8885910be44043f4819f034212b421f812b01aa035c05741038506085c1c9836d0026040c06f810d226a171c2c385b902e607bc18846d393ea2a8c5528a2506ee20fc7c446cf93ea2a6c5128a611f9a18320e9c1d300351b2e97d87a31e211b062a084d486f70dec2acc7c506ea15622d6c283226916a62bd909c89d3157464441f78eb207da269c487130508962d484d30449100623d840086730874349417185320e340c985ad04320da410d817086630d1c19c82cc856b0d5c0e58e3306620ad2042c08522fd05c618d86ad189e38ac080817125390cbe382842b0ca61c7c965847109d20cbc3a341d18eaa27a208bc11706a20742270c54f00a61382354d1012422388a349c38b23ad156e06e80df003502be01b855b015d074618d81d08d1f0d6c4fc405580aa171a346c657038919962488493135518ae2438af08c534ba44f245d3a34a27ea2dec54f09c116963298ad08b471aa403943b1861a0ec21d3c545074d138629b84e0822b122408a458d89121b3a162c2c50d2515ce0a385a4876f153c1db44a786ae129a2a5c3770ba514a6024851080df01bc400419b8612066a292c37717ad0d16104834483a30da40e8452186b62a3228ac48714e513ce311878689bf14dc51a448d86ea123225bc6230b7912660a7843c815f1d9c057440187021002246c6290b7911ae1ba8dc688c328f471b8a40864314dc2cd40898da21ac401340598de613da024c3210112016423081ab0092032c4be896121fe25e2190c32108c31cd402c4321811209f402c81ab064225f40fa896085830b040454433808a0fa2208c53702e90c9609e80c2864326ac4c083178ef226b2172c2af098e2e8a16fc6ed08450b0681281ff20f10ab61568f6e855317a427b42378dd613520fec08b046e3a440fe9030846f081c73b41dd808a4a1a07fc08b017b02f410481fb209902f684e81ff2061022602c873506ca022410b803d05020e2407f8049235a02f46f691e3227e01bc0ee84f72682091205ec281042e0d9496482e480930e24140803d042e1cd41b2886b0092450489f834b0822091405e81dc80930b0443585ef07120a0410b87390e6a0d9411b859d228244fc1a59393048a012426f4089811203ac07fc1ab00b1022604480590e721cd4346866b05520c5c2ff81ab064a3aec047809319ee030c25c91d502c603fc37b86f109761a0a07fc2df00ee0ef494a8dcf2366122427985150a42152c2308571015203fa18bc2a90d1a022402c87390e6a15ac0d58321062e0ea63788d62862f12a475d8cf7064a0ef40bf841d175a186426d92bc8553016439a866b0d1a022439c8365062e17fc0d583251d760b7c67b8e870bea1bdc37886831b9e04f425b868f097646cc1a380c3017a350412384790c3a0aa427b854b029e15c4407883b0cfe043c8ed86cb159d0c5e02c87350e72473424481ab1d760c5c199c5510aa627ea190c6650ae50b7e244833283af162480a40899d760222096c52b0a51022602c8029025a0d94140838903ae022419281ab007a085c39a82df23420c8403886c1229a0d4a190c2810866437474342df80b200a4096836505020e240eb808901960c940d5803d042e1ce424c91a105be0d4c345900d054a1bfc2c685950c110b7e295852509e617540a791db13c1075e10b8d81012e010c68a40899d760c941c48281007a085c39a884502da063416f80890a4a4af2096c0591a6a15ac25580590e6a1ce40d583250d1a075c09686f11ac6350405e80b70c2613da096c48900b20ea439a873903560c9434681d71d7600a41b2866b0bfe0c840c2817f066604b46d38043012e13dc00c86dd0da60cd431b85cd07c61174345846a86674a642ea87190ae216444058b13262e2c52190ccf71d0e4a642ea831683af075c19086f1091a15cc75d8cf70e0e358c31587410b8240843048333000a2e420ebc48d0ae63aec67b8e87025a010c3a0809702da0614335870703ae168a2b9d1cd0e3216444ff4321a3ea213a11bc389042e0d9417285c7046e18ea18bc5711016440487d83210ae62f2c18b45a3946e1404519408987120d9443582c10b46450489f8ddd0111168e1c48217108a21ac00c85a28e332aec557801d15711a361d980588b8f091c2e382428a5314a434683528e0f12243838f310d951c1e0678f1a8d9711b458146b9893a124c5cc46a98bd6097490740738de217ac03984f68ccb12742498b3e894f0d7c53a440181b21b220bac49100390166354856b02ea1cf4356870900b201e42b3839112160c8c0b4881d018d081620090ec8103151c102405980b202044e189a304fa05d42b58665138a1cf400e86b70d9502060ba856b036e) (q (ReplayFast.packedGroup 6 0x18cc3168027066a0c8c26786ff086a181428081f5182510d60fa8c2e81db035c011847501da092421a443fa60600741ac8a2a886b10fc1ba8434887f1364040872d0c7a10fa26cc4910c5510fe00e89fa81db0924267843f06ea0dac35686b70e5a0bd42a7861d09b22bdc564848701d913a64f1818313f113661ba876888eb035c01189eb08ea13645f7820489b302045f6820488eb008c06b89eb08ea136226dc1f514ed136626791b30409134e24e8590876b0ed453a44af8a6a2a5224ac24901ad11d6040844b8c92081221fc9f90a9e121c29c835b009910d64f784b713f1050e1da8bf481af28b4012c023004a035c0a1442b8532087a1f5c1b10a51050e04689e5036214e44b3851b1481035e39a8024811b1ce451f4025804a0234518843514810236011802513ca28c42258a2f004a008c1f589e5146210ac06b8475011a10fc5cf408d86ee0d6c2a9832326462c3487581a1179a053c0658b9b172e050c0a486b3101202340c64475804a008c4f28a3108560ddc58690eb029e0f3c51b444b86ee10f40a78620885710ac36c8377161a484487543a789fa14a206bc52906ee0d6c2a9853909fa0e9c26d80d7087e2dfc2b189a0887f0ddc5868bcc874f0e9c4d443eb804a008c1f5443585fa28f21f5c3eb13c910ae27e8a3887d728c451e83770a723e2450a43a78ac62e72012c023074e009451f43c786ee4642012c6b709be2794012872d0d6e137c3804025970e1cb401243a7927e28fc518872d074e1c021d8c0050dfd023604680c2874f14d451b439ba31a18321c6d0fb0c522902012c7791711008e0118025035628c2011c023004a06ac522437194a6285c3368a50804706a40d58025004625b4396838d06e20b4427f814914e629d453486b3092a2724535438d86e20b4427e8a6c86e301240d5872d14ea29cc3468a1a866f12240698474865b25ec4b2868d12f10cae4bd8979038a259206bc31b0db6035a011c1a900450c462698bf28047009401140758cfa1ba2011c1ab12da29dc03a802314e501d653b896d14ea0ae4024821314de295c3aa886f0fd60c4403a8a6a8623084c52b875510da458432e80d309fa0fac536832b14d10ae64828a1a856b25e44bd818312c908862968220804b06a4012429189222f1212ac5510caa189c8a3421b877e28a20e5c219248905d627e8a3682e3153c11440fd845a0b42076c3590a6a466a012c0ed004a14a407e8175133e1adc0b8872d04fa269c36a89a1135a19940e5417581fa009407689690d6e1cb413e897912e205d44be40fd804a14a407680fd145a1adc0b8872d0d72137c5c08a2f0396290207ec10b14a20dd429486b702e21cb45558a8b0912298c29b81ca804b03b407e821b12ce259423587c521f60094396897c843703f4076810b0e5a28543958a4081fb03f44bc41cb8d8e166a07eca3d01da1cb42368aaa81db03f407681cb0a5225a4516849d06ea467452941cb81fa03b40e589951372267c0c1885b08d5072e07e80ed021628b2076c0ed0426086c0e5896706b614a42a685390453121c02641cb86b614e4294854d093a158c02681ca843725ec0858a3e81db086c1148a3f0a721bec07689930daa3e22076c21b0df60e5c1458229147e127407685990a9a4674336837316a903b6191826702d21b640768a2e84530dd48d7839f0f961fac085827d21d9086e10d8a3f05fa290210dd1af06ea0e7c3e290fb004a2ab429c8f89145503f607e8a3c84270da41918193071a0a6426c8c4f043604020e5c373145d03f64bc80fd0a520dd45548489233903f64bc91af09f21f2c3f5866f1551008e01180fd0a66187470f41bd86b20f2a0d1c56526d1066e2a282b88323494c2c49148804306c40108a7082af0584842403387a600cc8d340218042293a09bc31d0319008601081f3154900ce216845d1bf20e9a010c1a900422a8c1ab8f0880430084141874d0065017632b80d904aa068c0f092de806700841418357073e1f148808a3b234a27d2010c02106ae0cb41bb8ac5156e2bf40e584a50c4a4dda010c19b06ae0e7c3e391091056055c010830f141900861ab839f0f8e442441587b10f4200840198ac5156e072c57a86250f7e0ad4348813513920cdc0928ae50906022a019ca2506ae1c0c1cf87c7032206f4884882b0f621e843e2910106e20bac312850b141a0a4415a82290342084c019805d02521dd409b415786ae0e7c3e291010db600845a88afd185a15740cf814f079e30c419b815683370ec4590828315b20d5c1cd87c5060e44043818a3b13ea0c445308a930cb2066a1d8ca25164227d456c835707361f14880830707620bac0a786cf079e2a4a1d8cad9185a0ec427483ce87632bf4618857f17b90b6622e916d07ba0b62010c3b300410e763788c5a871f09846ac434b9d560ff474f404f809e0f920e5c1cb15890856384828300263fa406f821483e733741a581f306da02ec31c85ad035227d40fa8a3a869706c4010429f853e050496841f3836207cc53843378ef64bfc95741f383e62a8a0e5c1cb156d07ce39681f31e110ca635a864486233e0c53041a78c66069a17fc3590d950b5619f82a1868e0a741a541518bf60e72057c35b06120a443004021951229c4057802115460de417c8aa4827f0de4635402194e202bc0108aa303521c744fa8a0d02a2) (ReplayFast.packedGroup 6 0x9462a7853504a21f2c3f5857104aa0e8c3958978860b12945094031948a00c450b42f594ee1d5452b425180620e841828a668063295410d8030846b1d5487783a0827f0c2409f421b891225a20dec231099106ee21884608313121c23a4061890e194c030415389fa27c2021c93f054e010c00e84fd02a6008c4f841538312054c49f91b282a706241538043004a0e0400e81bd02a613f449f8a6d152e3e2454a41538e6a06f40c482a7008600941c0801d0a9a054c27f84fd04360d84128930303761234260861b08f22a645418235151d0946153804309b6009210dc2a700860094556821b14e9054e0de8189054e0c8c021801d004a0d8c0a98299070e087c27e81b1152e2a644b9836104a1054e1538043003a13f40a941bd854e010c00e84fd127e28820c4c2a7008600742a680250e720bd429a872d099e10fc0c48649153206f425744cf944228ac0c48d2114310bd617a8739054e010c00e854d004a13f426781890e5a2a6454a81bd14d9133e1538043003a13f4396843f854e010c00e8153927e054a19acc171262306a188c72d14ed0bd61538043003a13f427f8739004a28845138a1b143a1cb421f84911926287a021c93f0085069e4fc89f70cda2582078c58d1392045203dd10914ca060c5314043808603c44f1807b0e5a03c45108a27145614d43bc40f1808603c4076807b13e227dc17a89eb06b213f428083230e5a27cc0d389fb13de124492a42f58e7201ea0d3c1a706222b9a078c07b01e20bd419a83ad952a1cac54c4335866a0c8c1ac85530a6a0dac5558a630d7634842b88a9d09e6069c23a436b8a6a0d6419cc48726050cd6191836b0e1203541d642f581e20bd454c8a6d152a06c488f897285eb03c403d853505ea29cc55581b1070a0ce44bc42f58a6a0bd40d8877914ed0bd602185e2834f1b44356836b034e0bd4316833507631a0c37f43118da21ab41b581a705ea18b40138335076103c6396807b808601ec4f1831100f603c44b28a2703620bec50d431180f628a20dfc3230da21b640ad86630cc205cc0448dfd0dfd01ee07891b3008606fc4fc89f112c20c8c27e8501036227cc4f689eb00f605642a58f8913ed06fe18891b3037e2aa422dc779155906fe18880f10ad606fc21dc3b712f10c4619191b30e6a133c21d8a75152e0ddc27e850106220564540443b8646133c8d9843b08b5133e2798a9502b213f454e445b8646116c27e8501099e05641db8bf2899f0edc5f3445b876e2fc20f7c735036d03c60f791b3064603c451084fd0a02288c50e81590a3628aa078c1ef0aa603c4267851d0646154c8d9826702b2122422d92f509e5133e0f7855301e2133c28ec59909fa145e54a866d152d133e0f791b300f6116c2a9866d0a362aaa0f7c0f12366010c28b81ef158213f45638ac3093a1cd403d8ac9099e2af228bc0f10646010c4fc851713ee1a6c4fd407b8dc201ea28bc9f109fa14042cc89ed02b31b4436c815b0b9e05ca034c06902b1116e2d08a64872314e4514433989120344364433182aa1492150c7f10bd6109206ac2991afa05a406a41ef8ad6010c0db4169832e0ce2021c1a903560e4402183230cd20b340f780e101c60354167833102d23c1437f86d70e4a3434147827682d30c8c02181ab02d207be166866906460e44205816502f20cc4147884482d3038407180d5204d010e02181ab00f902ce090845a80871c241b580430532059c18c8d7d17b247dc10e81ef01aa02ca021c1ab0d5a05a4021893f05a20a6e27e897280871224021893f03561ab40b482d109fa153454285711016205487d875914ba1d545a6869914ed010e0d586ad06460dac1c881a70d3e0bd4147829b05420384071811901aa0b3c021902682d30c8c2b3816923aa031c0a28e49059d037e385839312160da414180bb01be1f042d540df86d2085c14180bb016a0fac12385c701be006a27ac42d0d05133e329861e82a72a646908a5c81bb054c50140b5843a037421780b5014d037e06f82a0896f2a7c5e68a64834f16242c581a685970a643498003059511ae28b92d6859b1ac435286eb08d502ce1c881931bba02cc166446b82e6316a1f5c283042e0da49994275921a09d21c1c21d248909562438aaa83770dd423581bb16d9007600e83eb0046035c04089f3153a1eb4511408181ae020429b840104a90ad688482b484ab007404080d7004606c402482550e6225844f1930d13f109564f189fb13ee0e0c12a4081803a06c4040432d83ea2aaa040c4b701ae0cb426791cd01022a12267c4f5040a273a196c0d7096e147426780490659147639c801c865b46cc27a832c896f007406b802303621cd425b896089f3197432b8b0289b313a44fb44b788da27ea21ac53503ea2a620a1c53913f103b629a89f0803b03b454e80ed01ae008c0a189f3070200745378a9f096e2a1a00ec5bb150e1244396801d1541050e07680d7004610d41248142886f14e454f431194463e2454f41438286154c1b586ad0e5a0bd45fb861d062110d621a8af90a722b7c41987cb0fd643b221acadf0d6e1cb45619289037a2bea076c0d7004603b4539843513ee10dc8e684d906b62aa2279ca950a0229fa26cd30308eb11ec545443793ee1cb45458437155510d601180d701da29cc4fb84350a4620cc55444358da20dac356872d05ea))))) (q (q (q (ReplayFast.packedGroup 6 0x2ab404283cf086d021605a84dd09fe12dc540831d0db601ec2508084826b04d40218a1718461cb4515415f89fe139c932815e826b02b405381670e5a010c1bb860d0f8a43ec0ae81350c1a1f1c3d8835901ba0ce209ad2e9154103761ac83411d7604d40c3829306124c2c06e41678c1a1f1488090eb21f602b427f84e724ca1cb40afc0951505057639680a0814f00344fb800d02ba0de44fd80a70e5a050a0aec00d0086279c1ab839f0f8a1f1c87d910909b24b2c0abc72d13f5050629b89ee825f0d5c1e34107801a278a077c38101b2120436440e9801a27aa071d10121f609a471140ad815a00343248a1b13d629cc1db8779062229d2070c309066102b605680e101c6289c510853521da1de44068a2b22121cb44158a2881c702b407180e9152a18343e3910903060c4a074c0e1073614d430687c7221220ac876872d1551038e1d680ad0736154c29a857106ee18343e2910121f606848768e0b155503860218a5114960dac50b40ad801a03b4053c00d13c627dc876872b13f6003440691090e5a13a2050ca512596295203dc31d02d60e2c0ab801a806329dc53992e913d500360d5800d0ad200c495580a1035216340d48519008606ec1b780a10352031403d800d072a1c2c0c9856b09521904145907b020e029c07480ad01c21c940de908102ce139c7d340e1873a41f2053cca71a8101ee018800d045e02840d4858d0ad612a405380e300620384077804303760dbc00683950a3201ec097809303ce07041478bfb053e0a8c1a38cc5190604540b983d909ad04be07180e101de0e543858193204e107c6aa83db07b209ac00d910b02e50456375815d18b501ee2a680a1239a00342b8880d102a1d6433484ff00f5029e0d4800d0ad60bb428c854d081605e40b38ca7014206ec8e6804306de03141ca870b0062064c254858d0ae2203440a875909fe01ec08a83db07b210940e0839d043a05cc05383530d0e49ca03dc043148e29a41d0807b16c104560cc840a814306ac018822d0142122408a40a1825e06ec0d4851903520a2c2b5804300620034050802306de0e5438581930db605040af840b01d240048fc868b04420d4c610911282bf0f4c0bc817f05be27220a0c56b095641bc37586f309ca41fc82f8fa7055e05e47b3412f808606ec00681a9006215ac0a0836f072a15a4385812f0816038407180ef0dd605920a0c5450ad2316c0ae85730282135c26a83dd096605ca0a0c14102f2031a08ac00d035200c40dd815f032211e408a83d3083a0e743768b29193d06460dd81a9001a316c323832a82bf06ec0d4815f0a3105962a284d509ae12d41ef80c682bf06a413e854d038904be2a2819302ca057c09780b31bba0d4c293821d01de07041ef84d70dda37e48898459007e468a050cc5b06de0e543858193032208c405081df081603a433482a483bf059c72140a186a608840509112838b15c415a880c83771cb4006419982fe107a07ec179028e050406340b38a8a14c4217819a801b06ac01881a9001a03f2042c14707be401c2b6400d801a06a42c6856b095203140cc81ab016606ec04281c5151611cc51341c580861cac50b8681143d06ee8ad8a2b155608ac54740b3835606a40ef40ad9516289c3e18aa8810b29ac50d8a730c4e02b43298edd010a3b7a046ca2b155619b4556400d835606a400681df004607141ab8361073e1f1487d81bb0dde2902006c56b006206a404681ab030e059c14f831d001a077c24482b1018e147c0598a7306f2467455486ab256613fc1e98a7e8167153415c80b307220eec50d40b38cda1cac53a400d8a8a003c006814707be066c0c68527007e024c05942b98062010c3558573018e147c95983d3070e1cac6118a16856306ac0ef854d14562aac3368aad0d5615cc063851f25660f4c27f8a8283bf25f44bc89650e5625b20c3ca671432298c3958a56827f3e9c272906e81e33f1c27290ca811b06ac0d4803106aa03c404681c506ae04fc377830481e306ac2b5873d006206a41aa80430d5615cc07881870a3e12d4063418780621aac2b981a906aa06ac2a280430ad60ca46ae84d103be061c1e984ab022a022c1df90a3056213fc541813f14d103c62b981ab034a06040bc81c10706135c4e480f10ef6113404582ad077e428a0e2c2b912d902365208a15147a0d74329813f038a023451843bf86120e1e27f8a6886ab010c4b48a55142e29441bf8dd30c3a18945298739208a29141aa90f2812b02541e984a1083d028e24389aa8063028c1c38031014606a42a48972806300c41df81a90a3215340518031035225cc5108a950cda0c4e3968a96825b1cb453a40a380620c4c176804303560e5439686d90b3e0dbc90180a30cd204b21dfc1ab05da010c396836f072a19a40ad86d9014604b490143a3887625ea189c1a903560c4a1b1c3730ac50c4e27e82d0806300c45108a9906c606ac53683791b8e1f1487d92650d7a0c4a1b1c03106c60e1e0d58a6c86c700c45488a991442010c5258379046a371c52e87c5063a43ec932816715222824187802e857329dc15c8a3086c30dd41bc8a40860b25f44b283bf12cd00c60d481ab09fa0b4475d803084a325f41d188150eb20c12018c0430a6a06ac018819904a2295c8ad896d06fe12244bf865314e5094629a804304a2259450c86a10741) (ReplayFast.packedGroup 6 0x4c8c31183270d92067c065814f010a00745e6843d14ad02161b48283042e4bac000820b095a02a42e34083810229ac522800d002a0572040ca45001a037c06b83b50566112a02ac013148a004c53b81a913d629cc02a805d8dce1de202ac01314ee06a44f5855314e6003435b8a6b08221db4518880b042a43ec17a81cd14dd004e0408013035227dc0428aa90106015454583570b7a20543ac9325061e283a02ac35700aa28f429c91a501de1e1453f9109094202ea02ac55306ae02d402a8a9501662a740708a630db601ec5078091028e0c3c02e813680ab003429c84fd0d2e2a74228815b0db2298c09e816f063a0152041c013035227dc040808515522aac04a85390aa60d5c00680830ae2062423c85390902029c53f88590177095c4158a94810b004c0d489f7010200343968aab010a02561968a3c810b0d5c14182170b862a2c2de808390161aec3518a6280270204041816b0a72004c0428249147d0216040808302d6004c8e691b3012a02140598436810b14e48e691b306ee154c1ab85d507820c3c3e285252202053c04240958102020c0b580130a72308c55640138102020c0b58357001a004c39685350a6e154c2b5809522621e0421a8a368027003429b8283042e170c0c3800d0a6e154c14182170b860d5c87f8653019637d4009830914b5025651a83cb151d020e04180950352050a04ac72d010614dc04a800d0ad644c40d4878101d9020e040808306ae06a40b889e4812b06a44f74083801a0a0c10b81a9010605042e18142810700340d48357054e02544fc83bb13f6153c8769323101a20544f791090eb202d40418cd107421a444f485730269025610b82830b8627bc1dd89fb020613844f44081810203a405d8a8b012a003414180e901762a2c0408157155214e45288553022e298c23d8571141e205418681f6817703a40408157155214e4528800d01760fcc06b40bb81760d6c1b48283042e037c2d687c104862aac30e80030f0e1a4c3e68a6282af294400686b71516055c04ac09501ad055e0068015042a2aac5318d21153a073440585bc81d302042a980e902ae1db440691090b62294c2a9876d101a44242d888150eb214dc248845b14221a645328ebb0335055e074808102ae0bec529415781d202040ab849483370ddc2a985050ae2202c880819f093212da0abc3770aa6003403e80df239a14840c4919a81d30204074815702bb090406b415781020ddc2a980e90eda202c0ab90fb02b9055e00685370922325c0658013002a154c3b688150eb214dc3bc8a130d32299a074c00d01d2292424a800d002a08545478a5b1a422a1c50381d50d3103a61b680bb0c7216b424a4081835227dc4f3819b003a0094040854d06ea055c0a189f906b64c8c30d804d13de1a4424b80e915c627b20abc19b004a003435b89ef0822055a0cdc00d033627e41ad81a113de153c99141a181be0bf44fd419b801a085c14185c3002a05041dd89fa802b1c2c14183930172242c00a855b0c3a18d416a800121f102ce385856509620f3c0b1816d0166066a056c80d102a44243ac83a10159035618c80d48333153c19b415f86ea094a0a9c55d07f502e605c83ea81031374040408d8446023200ec2a7003900c605b81ca804b0a9c012400d811a057c1c8815312ca00c4046800d13c6146c39a8a2a811b06640d380310e72154c0d08735011906860cc81a7034214e428d41a180621ce40cc81a1034f00c439c81530745068688f8aa8820f041c0d08031037a069c0a987350aa614d40dd8a270c7e28a20dec72d006206c40d08107037628ac29a851a837714d44ce87791331069e0218a16820f041c0d0c00d034227c40d385530a2e00c439881a1034e00344f88a99223e2a520d3c1a102a625ca0d1c4f90b490686018873502be06640d085530a6a146c04641a180621cd40a9819912fa14d43bc89788333054c0af81a1001a06620d0c7350061066619981a68323456c0e889f283070dc44b4415f8e7200c20a9c1b1006103a60a989f280e301c415040dd82c20a7a056ca6510562972018c00d0ad600c40db40a7a20243ec16d40958a6e100202ec14f0a4900c6053855300ba02b40068a1b006229cc28a92f5025900c65398a7700c200c453540618a6e1de2018ca7714e6154c28a80310ef2194c436850d22c211c404a8a6907fa0182053c0e900bb029c06e805d147a0c7c513405d81ba029c02e80ac8167065c059412f8a8e135202ec05d0492285202ec5530c1a1f2c3f5876d00ba1eb451a405d8c1a1f1488090eb029e1f1c884818306b2154c006805d025e0f3c3968a9e825f44041c683cb0ba5017630687c72212060c3e2910121d61e9c87d84ff179a057c09783770aa60c7439686db00ba28fa097c09514b1037606e812f014e289c545839b0b7904d636d807a81bb04bc0538377015a289c06e813502ce2a7209ac35909fe29fc39684a1155214e412b885b1b8d03760978a27014e010c528839b0aa602b409a8a9d012a29fc30684810f8e15c43d8853901ba2aa209ac4ff012a29fa097c0a7026a154c0218191143e285c097876c8323154c30687cb0fd61db43e3910903062a3439581878e5a2a3a0b3c4b1034504d605380ad008604d40b38391142e05ae09790ec82cf18343e2910121d6053c3e3910903061f2c3f590ed0e56)) (q (ReplayFast.packedGroup 6 0x13f4006801d236625cc0518a6d03562a5422989f08147031c54a40918046153400e800d042e01344be8aad0a720d7c04d80a3029615c41cb838905020d9430e880b0356091c8ad910122d637b406886470121028e0268a77155a14e4128408d8046153400291cd011a028c05f807d035612242b8880b01c627bc23789f6817f008c2a6897108de25e2051c023011a2a344bd804710162054071875913f206ac53a837907822842046c04d011a2ab2002c7390026001406b80d5001a008c11a83790aa2028c4b58a6321a6190c05f40d581ae001406a40e186fe1b1c24e859a81ab25b4026800d004613f417a8a6d10de434c3f5804714d5001600980e109fe13f406b800d063a03541ab800521e62a52002c36d0a8e1aac82282dd0c5e04042d986ff0b720ec40028a7e81ab0db453680d514d1035e00980d7009a299c4be8a7706e6013400680230a9a13f454c90d31556015405f40d7809a0034011836d09fa13fc54c8a83063a035635590450c6a18bc08085b3076101f6026807c815b007402690fb21c20642051c23512d6297429a80c714c5026e0268254804b0d9c0068217226218e41408e3c803b0074011c00d002614a200ec01d03560074009809b015a03a40128023001a033c06a80d7004a028c4d5827d077102b601284df0b1a02b44d183b9135503a601281748137009404d40d7947e28f429c80c681ab009451840ad804a137c05640c78aa20de405f40ad8aa2009400e802314620de405f8a3c804b02b4063846d0049031e063801d00460094009855106ae0f2c4bc40cf809a15ac1e240c7802625b2012c01d0356004c00685290a9a007401180250a72014c06b84890d99023602680130e2203b42cc854d151e11bc555402581d20074011804d001a004c04680cf06ea14a42a68025018e02fc06a40e9803a008c026801300aa0034294854d011a0dd406b86cd017e124c61340d78026031a056c1ab0039023600e81ab00a501560268537151d0076009801c80a7013453b4025809a14d454c401d803a0094029846d13c9014e02689fa804b258400ec55300a6010c1b48025003a015404684eb07921e2443784fd09fe02b469080d701d2087c2668299089103a627e8a9481af010c1b4804d17a610ac19a40ad809a2aaa046c97900ab014c012808d1a06134c1d28535015a0152046c01d00860da404680c71a4210ac4b5408d85360072029c053147a035c88f808c81af026c029c08d08da01340298aaa81ab013461783a7020d014e046805309a60e9429a80ad815a013400680cfa1a62ab2056c04d1531023604689ab04fa013418b408d83ea01344ee827d0409014e029808d013602b488f8b98815b03b451c804701c6202a04dc04d14810236076804d09d60f2406787850f12442443780ad0e2214e41d285990b22309c5db894111ce4c141af808d0d7e1b0c32d87150e2e1a5408f809a815b13ac3c4886f019e0f242a9804d00aa340c4738c25183e1af436384fd09fe00345e9833517fa0c7435585470b660df202ac3c9009a2a3a029c55300a6015406b89ab08de269a02ac97100a6154c02a841101d1015602689d3137611bc4ee405392ce02b402a873900a5031e026897c80ab154c026805513a626cc2da89ce80ab03b44ba85530a6e031c20889b701c61f1402a898e818f01344dd86a70d9902b602689df13b610444e84053809a27144e189c10822268a026c70b00a6013402183931216025410b836901f6064c2b48c7f06460b3440e8119018e05e41f181731b960e3c13f409586d20c640b480d5053244f46be81d2809b004c00680ad012a0134294821b01de46741b98669148502ee01881c0815b01343968a52812b013439a8a4480a7004c026802301dd013607d80bb0026003429480950cd201344bc8a6300a619ba026c04d0cd2004c0068529012a14e439683570a9a15a42b5846f021612742b1814b0ae20dcc30e80ad14b6043408a85730382040a085c96b00a643b2026c013001a14a404a853906ae15340858979147a1224026410b8026003429480950a720d5c2a6810b093a158c02683730cd228ba085c22912cd0256009872d06ae15342b48aa912f6042c51f866914ca0dcc2b191b3239a13fc08a8095248502ee07d873500260034294812d09fa1cb425386e70a9a15a42b58a730a2a25b4536846f029615c4535861d101a043488487150d2215cc0e080bb1462040e07e8164817715342b8880f10761dbc405916b0a8a15a40c987350e1602ec27f8102825b1cd4096410d8062027c8bb410387a629a207dc01301df1cd403c40ed80920032074ca8b12f228f41e489f681c314a400640bb8cae03ec0cc867b015210a430e8caf0a6100ce2508032816b372c161409181220672053cf3309c63c9204ac0fd139102462728476810b05842c0408390b2095a040c5690219018627c81a3159d01761b4821e80ab0d5c8dd40138362004c53981a913d6015402e80810dce29d425380610aa611bc53580b521da202c4069101221220ac38a8a6d0d2202cc2b98a6f179a04d452b40818e5a0172030ca3114e6145410286570a1a054a02ec013035227ac5398a7700ba29dc03081f5146101860068a770506085c2e1806114d5015600981a913d6154c539800d148a01540408a6b0a6e12443b6880b101a44043f3808314ea) (ReplayFast.packedGroup 6 0x10340234125828e060a020c379008100862df802082331cdc0b540af86e602ba083c079038d013e2df804e802b1ccc00a40c98806011a044c16901f5005600a8395019200540d286de802b07bc75d873501ae005408c816700e602fc1fc8054802b005402140738a7a02fa00ac3230e6604d439a873301ae1ccc0d48015037e01ca03ec14f05d501ce0b58022802b1ccc0b58735002a056409a81a901ae008e07d80a307e6038200ac733026a1594039807d02b6198404486d102e61b6400a82610dfe011c2df8136802b01cc39980150aca01f40ad866101121b440b986d90726008c8ea81450dfe156c2e08274804705ac37f8b290b7e0234023812502ae008c2418107217901ce0a581450292099c39980470e6a1b6426e819300e61bdc0c88053033647cc0cc419b82f613da0ccd021080620d20a5c2670e661cd436c814b03271bfc1638cf703220ef4029414b808e159439a86d90dee064c32f834324be052c0c8813789ee05ec09b4193925a213a0c8c28702820a320c4c4e509c63eba0c3cfa509ce41da0c1cfbf09ce43420bac6531321054e15e8427008d0186030815282e3123c023416b821604d20a5c0030e82498422182e6818f109406340e59216025206fc407008d031e0a58046817304dc023c04701721cdc54040b9817229a40da8046817302e45418733008d02e605c80df13d902e606380b92425037e0d68046818f06cc02340b98f8a4404660896e809b06c402640838e6a03540d581b1015a038488f808c807b06cc00ac08d01721c2c1c9890b0ab6050400a80df06d2039404180a9018e03ec29f8623095a1fa442f85b1007a035a0b2c05503c6028a08ac04306ae035a07ec4e51f4502ee08a856902d603f40b281a5017505ae08a857282d316c4063415da13e057485686772151057684f815d0cea429a0aec673213d018603080d90ca62c520abc60926d616fc9574153a0322ae20a8c61708bd052e0a5840f081a0fdc750414b8696104c1ff90c2805f00bc84d414789c613947e54143a06e07fc04d4141836606a414180a301c20a1406b810b07e603ea09ec65301a904de960840907fe41a206dc13713c606b406d413781b604f406d8a270e6604da09ec1b312c904de88f8a2a80030d3419d80010c3a09144144135802602b2096c1d726d502ce1ad92dc8047043401180b306ee046441f808d03d6031a059c1b101ad01261f980a2804704340d880d706ee0f0c08c808d07e6028c011804900860d6c1cf90f30f8e035488480b3105602fa011c35b099a04b405f802301b504b606f811fa1e6035208cc10b01f504360d480e08043106402283e6800b0014010410b800a07ca02bc00500ad041e002844e8207001449d40fb800a2a92077c0050a0d03b6002850281d3001428440e3800a2a6a070c00513e9036e0028a2481af001453840d5800a2a9a067c0051181031e0028a88817f001454940ad800a25da051c005147502360028aa2810f021c04681ff1f6e139484940a18412080c7ef409ba0a2405c0fd90aa8123036c27282091a55023681784e51f31021e7c68ff28107085c8b4913480fb1b9466c40798e1a1c3c0134055800a2982029c005141901360028a71009300140d981f3154a009600281b3149e00940d981a9000a0d6c54d89f505762982012c0050366293c00280250db60c740d9802115362834187906709c64172012c005009206cc01081f3009a2f1c6198c3706ae0de42ab81a915fe0f2c0128ba1063a05441878b52809b06cc024800506b63c22024c00503662a8a023c00514f900960028bc7004a0b8c5ef4043800a293a020d2cb10e21d643a74025800a0bca011c53d1f1100761c581ed250a35f2009c005008100361f78086800b15ac02680050086007401e800d0e221cf2006c049004a00140218023003a00f4026856b002600343aa886f10e21fac3ac80470d321cf400280430d6e281a006c02500920014021800d0426298c53286b700fa296a009c049004a00140218013001a084c011827d12f625e44b586b70d8e0a444b84049809214e4012800500860074009800d0426008c01e8a5714e603844b64049804a0014021801d002600341098023007a29d452b8a7312da1adc1bf86c7093a0c845354025804a01241ad8539000a010c009800d0426008c2a6804d12fa299c1b18aaa80930014021801d007a014a012c0050086007400682130046153401e804d155a29dc533809b0d6e01542b888150eb21a64509400d800a004c021801d007a01e2002c013000a020c006801d009206ac012853912d2294422989e681070124012800514a20bf45224025800a294c39c8005148a29440268a55004a00340678a4900fb14dc1dd4025804a1c440248551000a292c1d38182804b001452980490aa20014525853512d2294424e8571101643ec00e804d00fa00945228379014101f600285510a6a25a4528849d0ae2202c87d8023101a45ac1978a48809300140268a54800b004c01184ff001a001400e808d0122028c05f835f00fa0e5c1c482810356020c29c80230a9a00740068217009215ac24485711016203487d80e3015a44244fb87150e2e1c7c348861d0d7a15cc086807a8107007414083890a72085c4b789610bb6438423c8082817f25ec55480bf03560eba05fc4a721e629d2051c0910046))) (q (q (ReplayFast.packedGroup 6 0x2b60dd800481571744002402d805a16bc0fd82071cdd02a67da81371f6d0296052809f1095028e387834f06a20cf418d817d0595028625c8404813705c401e8978809b0134050809a811b055c0a380c91d3102260b3816912f1020e864814b21b102068498021211501f60d9800480e711ac2024055836a0012029c55706f243c4977404d82863fe2024ce370ca62192023c189030d010e8c3819a8083150c7a5403d82b211fc5454035806a3a6c0a790b6806b011c0a28e9e8067071427840258af6054a011c1b30219004e86a814b2189001602080330026001406d8025007a020c06b810b00450096020802500660384009810d000a036c06a81170069010604180d7006603841bb801300860234020801501aa4ba443887590782014a012c02500a900d60fa80a2804b009406a808301ae004c08580fb06b6014c186911b0119009604180d70026042c07d835b0066038400280db002a038c0128155007a028c06c812b00a500ce0d480138066035404180ad0026045406b90f3011900ce01a80330cd20152019c0ad0026010c04180d706120dcc00280db07421f1c884803301460054071857f01c2023439680fb01120c1c05d80be8067020c06b80ad0026010c1d087c50f4e4404069819d00a6020c06b80ad04960b4c009811506f605940d740058066010c09a80330086001402a81a901c20c64086808302d6013406a80fb01ae484c3e2825900910136041800500aa00cc0218135035203840b580fb01ae023403e843c806700cc0464035810606da019c035006602b201ac10b0082005401a4041854e013201ac0830e7900ce04180d706b200cc08f800500aa1cb4040900501f6191c06587528067020c8c140058106035c002808d01f605ac02183090e5a010406a4005811a020c06b8005061a014a002c6250106035c381837306b2033c3a780b30f8a1f1c285850f107e01cc29e87a70f42442438980050066028c1cc821109de16140af85b7052e1934328858e8067020c06b83730e9e1f2441d80350106035c1b9874f0f9220ec3e290fb220202a439180d502b600cc61f80ac8153020c06b83730e9e1f2441d87c50f664404067813d02b6038c01980ad179a038462d86bd0c96193c24582e10cfe0a4c14b8224806706a40708bcd01c5001604180d70c4a0dcc3a787c910761f1487d80b300e620fc2858223019e07840e880a30066083c01a80a9027a078400240a981061c8c06a8005872609dc002828e806b191c33d867908f217d42e581668067033c04180d70c4a0dcc3a787c91076177c1ac87c722121c4c3d087c5016601cc41f850f0a1a1c4438182231c5e02bc2c28227015200d414a82970b6e074c0e781e503fe19fc32584fb098602ac0b380330159073e2db80cf039e1e3432584ca83a7177c4038679099607fc90041d18c4a0dcc3a787c91076177c1ac87c722121c4c3d080b30a1e14343e2870305fe0e6410884ef03c600d42c285b7052e073c3c684cb0c9a183a0d0d205191d067e0d080df033d04be2e2863b025e10ca078c0f109ce138c7de41cb8396139c2718ef2839b0aac7c041cb9e5a139477b41c789ca42420decf2509ca3bd20d8ced502963b6a0ccc1991e5e051c7934199826e052c792417b81a22ae20a6d249246e1b020a0c2c5029904863cf87fc82130424742814f20dd04260a381571d05016e13680ee805b00b401bc121006e3f9c20c8feb0bae06c40848f8b01de1fd48da805a8213048401b8fe708323fac2eb81b102f6022c037c1411175016e0d8817b011604840c9846708ca019c77d8fed1fa209c408440378362048401b8ec91fce016c037814183961f82037c17b011622ec7c5846700de3bea02dc17b1fce022c0a084671df500de7f28121036200dc0bd808b08720664262805a833303b48a9819882f7048420d84171fd63f9c7f281031e86071c090841b1fd6105c7f28fe70bae040c7a1817b1f1603bc03281bc8397461407741c789ca05ec7c541219fce071c0a381210115071e7f3814b1fd605147f287930042051c04584430bfa353425181c7036214420e3c56105cd06c690d8fe680b706147a1402d9cca3f9c0a781b1005a071c272805b1f1506ee2bd80c680b745ec7e88201039500b60168f8b09ca071a016c1bb02f2016c7a1802d001a1d848c281cd1fde131c07441cd836201dc37680c6839706047f141bb83763f9420a81c709ca3e2c0d88feb03963f8c106917b1fa20734413830308c605e47a141cd907a1bac7f741cb838e13940c08f8a838f06c40dd8fe500b601dc0e2841503823faa0e2c6f1018d07062eb81bf81de06f68be8192837701dc1e1842303761f448da82f70de23fc20ddc0770786108c40f8fef0dda06c602b8ff0828317742f28fed09da3f42017c24f09ca00ba072c38b01c9043608580fb011a00160868141000a14f40d883771f12036a0d8c3b301ad00160028141127e02fa0cac197032a079a0d5c2f91421069e79e84e51ef906962738ec283470da412341a1a0da0514838419f829641a20ceccc101c1066e1f785f881df0fbc077419987de0f32076c3ef01d903a61f780e883270fbc1f640478812011a0c1c5f7008d01fe03f804682d3121402341678906011a0acc49b008d055e2078046829f0ffc023414b87fa011a0a3c3f7008d05161f88046826f) (ReplayFast.packedGroup 6 0x38c033819e81c7019c06e8479083903760c2806701c602fc06e40efa0e213947d440e381c601f402a841702fe002c09f82d081c702fc0339079029641ba033c07d00aa019c071405980fa0162076c4190025038e00582d081bb41ac83c81031ecd033668685f1008d02c64f0837702a502a64b181ab156a447c5a140a583160c0204bc3f507d1022604484e30349022676284e51db1020e03e82d080c705fc043406180aa25b202ec1b1028e04dc76b404d809a3b540a78e4c809b055c0a38e4a807b01f404b403b81a6115201cc14702ae3a3c73a81fb1ccd00862bb89bd13160c2c4d8401d8d8a03d407c8e528027015403e808902fe002c03e82d101ae0114078801d0b1217a42f685f107ce03840c2818b088e06f40098979009a05ec13c806b01fe0a3c02e8bac8027037c05280f100fa004c0c1813f02ea046c375808b19d2010c0688ab0803b01f416880f101ae06140c5803d0042038c00e4021808a4984010912307ce0b3c076401d8076035c03e82d101e21ba41698185031600f40d380e1008a0f7416c80dd004e01a403185ff018619ac036801d21ba2f3c05880ff0dd600e4041403d8076038403e82d101e2035c022886108ae17148bf803d01c61ba401380a901ba18540de9245003601b477f8609051e0b04052827900c102a6070807d225d020e04180cd1dc602a2071c4b30d0a049a01ec0cf0bfe18dc0e190de807701f4022803b0dea1e2c3a083e500aa165c35780d701c60b440c2817f031600f4076c08b0086294489f80138026029433880dfa18613947e2404380864b3a050c5e722fd0266147824d0321024604c814f0121026605f809102ae4312048c0bf1d46051c756408d999a04f2040c08101b204b2040c0bf002e1bd40564073808e0b42037c03501be00d4288817f0de20224078406782fe1bc4023406382264ada01ac08d0069016e0bf802e809b043c4bc4043855a0732005c0df02fe053402d84170142079c00a8065009a002c0218021030a137403190431eb23f5c8d4919701dd01963d78619016e010202dc04d0016010c06f817f029a008402281851d76498489181d91fae41247cd90431eb20824066404d8016010c06f817f00fa053401080450316061407084dd009a016c032844724c2448c167814b1e263f6c82882ab098e03ea032c4dd030a05fc06f814d0042010c005804d00b613dc20b801500ca41347cf806f0afa160c375905101de0abc26387f680cb175c07787f50ff646d4413819300ca3e747d086770b4e066a02dcf371eb601940e0814a809b05fc031400b82fe037c050804d03ce026402181430a56053401084f70786062c0c284dd00b602048198f711f6e04740ec812900ca3fdc1699279037200e4005405b82fe010c0c5805b00c640ba02dc17f009a010c0c5805b00c73aec0ec405b89ba3e6403281c0809b010c06f817f029a00840c58ebb03b240bc0a59032808705fc06f814d0042062c021804d00b6051c0a5811e80b7010c26e85e500ce06fa026c0430bca019c26e81bf0086037c0bf807d029a0084022818b030a038426e8ebb0296111c9309123059e013479f8f931f920aac0fd92ec809b0b3c0f082d700b607ec02682e51e99016e16b8ad713122acc0688eec8087037c0bf807d029a0084022818b030a038426e804300b63aec223926122460b3c03180731efe400c86781fb019901ce16b8203201e262455980d11dd5018e79d8fbf1f1e3f0c10192f080b7010c06f817f029a00840c284dd002a016c7df8fc10bb2080c2d3809101dd016e0a6802109ba018c16b80731efe04a402d4073a2520484077404382fe01f406f80a1029a01141e1818b030a015426e8f6d1f6602042ec813b082e079c00a9091212a169c33b80432132077403980b7051e4172021c4c7008603b209dd26122463fcc84c81ff0199037e06f83a9017e107206fc17f09ee1bc4064c0bf002f005c09b80de802f005c0a380c92171005e0a290ba801f003c00b809681f727c406889b481c703ec07184b1030a08dc09d4145828a430a06fc14b01be42da085d05d1d06408c3cb90768167033c0cb913280b301644b8848b1515016623f847d12f1005607080550c3a036400a815b00b202cc5708b01160a0de46e940b380b2005406c8aad070a01640ad80d90c3a374c554405982b6015402c80b308d2057a059c05902b6005402a875714ed016600a80e113f6042c07080590c3a0d6c6d783790f8a1f1c26090fb2212142c29e871325de27c434886bd01661bfa0afd11f14e5056e06c805500fa25e400a897b12da25f41ad90f282b3261c5588b23164a11a458c41558316031a02cc18100b1054e0d58a068047008c14740a5814a04dc0a590c6814b43340a390d6800b029400240a181420012039c07300090106020800482a3482c002414da57600120a1c405000904f60a68004826b459c002412b9d960012093c6c10009047e2d48004822f0eac0024115a4920012086c7b50009042e408800481f7158400240e38a820012070c1ad0009036e24f800481b31cdc00240d78e66001206ac5790009034e2ba8004819f150c00240bf8af6001205dc0050bde150c0c78151004d02ce00285610de207c204dc421000902468c38d0880bf049c02f917b012100f601e809b12e100960128004815f021c10481fb1f3d)) (q (ReplayFast.packedGroup 6 0x18603e81588067034c019405d80fe009a00cc019004d004603e801080b701f42ce405581a61782029cb8d004d014603e91ea800f001c013404781a2009a022c07d0189010e0798026808301f4060403f8916009a017c07d0a9602a4186806900a600bc5ea403d807227dc01380d901ae2aac2348aa880730154539805513d600e406b8a768073447c01340318df24412017caab05f22ab2016c0e3006d009e06b80268037006c061809f0081009e03e802f005a03644bc80271c6d00be03e897c805b01f4030402790e21d6403e921312f5009677284ba80430724021401f81b607e200bc41d002d007687983570d1e04644f3400f81460392004c603175a00d2002ceaf09c63a7a001c1170136488c23540018002001406d8003083a03343414003800a036c00085cd00a22eb43d78369001200c400780dd003a031c0c2808f032a0c5434e87af175a0da400f800321f200dc132825b0be5007e02a8191006d007600085cd0f5e001400780db0c0a037200cc6c5003a3af407b8e4e801f035c007800501b600042e68bcf006e031c028866b0c0a019a007c0010f5e08cc2e68bcf00122eb400280db000601f402a80e5003221146c08dcb04f6031c0b9800e803300042e68bcf000a036c00c8037018d00661c983430002000c5d687af01ca002401882a700a2001406d807d00aa106400783d10c2609e4168887b0646042c00c805720ce0804815400f8cce0b4403a8046801300141e980010f5e2eb402885cd01b60384001807d00aa46840758095042e00240638071001e0194073912d003e4b54010827300ce19f4154807280430c8c0c6814105d2315a00fc217019e117c0d1852f04c60b1415b8ccc801f001406d80010f5e002406386050c6d002603e80cf000a036c0708001011e37a48ba845f05e200da002c001000601f400282bf001e2eb43d780e1234203ac04a9261175a03840a4807d057e0c8c004808d0319003e05f8034800b000403e80bf001e00d400b800522f20544782860304f2133411c400f817e00045d687af06d249840a4805100fa0154191821f0026063419f8349018e0f440a880990211001602a8191006e02e2000c07d001e000400f806d1de2001405f806e800b0004007801f0222038403e806d1de217ac0c2805501b6024c0028021004618dc06186e30109008601b8000803f000400f8036800b0014883401f8002003c05f8025003e17a407680e100aa008c0c8807d00160b440c2818b004e08fc11e8135085e441c0bf806b03960294078802f01120b2407a8020804f038402a80230322061403e86e308ba37a405b806f02fe01ac09981e6803f0154011801f00fa009c2df868300dd009602a8023003e1a0c0a8401f8b16164c21685ff0c6249a4082812a80333a0c2718e8a8003003c05f80350b7e1bc401283d7015601f406b86050d061bf40168039003e07a400c80a1017609c4137803d24fe1df475d8000807b276405b807b016a0a82000c05500fa0b4405f800f004a1a0c0168039006a16fc05583d70c0a1bc400f801901760004137827103d201e40238dcb02c212f401d401f80fa01542d1825d00e5006603e80390bfe068401a85bf00f21bc40f492a1002a034c04b84bd003e006403d877c807301540c8802304c217fa016c00f017e00d42df80250c0a01e437e86830de20f5c05580e100fa015401689270322008c2ff80dd04ca4e2491f803b02620c9425e4025801e02fc01a85bf0c1217ac37e803903f9003e007803d018e1134012403d82fe015403e800b05a2062c007803f01c237a4022806d007a036c20e809d07aa115c02d802f0be234440f48027254247ec01b405b80da015403e800b05a2082401b8125004647ec2f88440808b021c02e8044801f01f402a80ad0016062c168800f00b605fc043805d8412080c2898fd680b702b40c5807d00160154168806300aa02b40c5807d00160b440bf8045808a02bc0fd84e52085011680184e51f25003e0568037001e036c20e83d5015a015403e800b05a2062c0c8802304be037404e85f1008a082402d404580aa01f400582d102fe0492007c07d001e25e40c18055015a002c168817f017e059c06f400f80fa02b4007800b01c2441c05f818b00fa005c02e8199013a011407a925b0179038e1d9802281bb033c013863725c90336067842d21ce0a2409a406986b62992033c0270bfe076a014c07907aa00a201ac41f0069017e05f905e806f05fc0c280fb00fa037423c806701c6107402a800b05a215bc0238195031603bc03482d3019a00dc08e805e819b0d1407e813880bf01a40c580ef01f6015403e800b05a2038c06e847900ce10740bf804700be0ef407c8bad0f5e172404a4069831603bc07d805500fa002c16880e301ba11e4033841d02fe011c02f80e10126023c0ca8185019a0ef45d687af0b9a043402c83d301f203fc03491752342117c98080d3012d03fe06182791dca082c67240f980fa03ec06e847900ce038c20e80f912f203840c5810f01d63c5c1018f0a81df01f4033805502fe002c07782d081f703740338147026e41c2071c0e3141e03e606e847901aa03e40ca801281f3019c06e817f00aa01f400582d1008e061406980ef0cee19d407d84e51f5a03e47d540fb830a41cc83a80f98b8a18442f686eb020e149c222812e81c7) (q (ReplayFast.packedGroup 4 0x1e437e80d901060014003805b00220114025804102ee0864091803500960144004808b0042018410381fd00be08ec1774007817e00043788039007a1bdc00b801d000a00d401281790dfa17d406c80190196001c30c808b059e0084529835b00a6004a003c029000e00ac25f80e90ffa1d94006802d00ae4204852918f0402413a016d06f2122463c100904080533b5402b8ee08033001405380190086138c76a40258de20e5c02c80f109ee020a00ec397001605fc041805901e1005e00086f1017e00e41cb803d02ce005c005817f01e2020a00bc081007a000437b86f10dfa02fc01c8091006a059c06c83970e8216fc1f0804f011649ec08a85970042020c5298005009a0d6c3118043002733245694001817e000405680130191000605f800102fe1092000c0bf00021092007c555003a011c87f8030800300e405f803d001600b400b803f01ae055403b8037072e020c0008191032a024c04780df01e21af43758067001e00a41ea80250dd218dc06e838b003600ec098923e804b0614344802500c6079a007c0d9016200bc104800f175a022a033c1c71f69000606c85950b12164c01f80f10d7a17b4080854b00ce000431d802f02b9019e033801d803a2aea00bc0bf002d009e3ab802680cf182c013406580fa01ba031c0d30165) (ReplayFast.packedGroup 3 0x708039007a0e5c05f80010dfa1bc437b8007007e001426e800b002a13dc0b1816f02da000c30287f1106a008c00f801a8007000c0324005807200f405f80010de200fc1cb808301e200e401e8397017e035406b80010dfa1bdc00386f1007e05fc0bc80090106001402e80d9001d00262fa80d9083e0f5c024800d0012022c0108a53004e2b52006c9c90c0e471414e84f500a9001e02c8039072e02fc0008017004a05e406b86f10dee007430286fd01b200d40038ebb02da00cc25887f10c3207f404582cf00420182003c039017e035c00086f10dee005c00e8035072e00940bc86070c0a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33020 : (runProg 6 (evenMask 217) (s33020,get4 s33020 0) p33020).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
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
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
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
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4285 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4289 := (m.poolC true [19, 42] [16] 0 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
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
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [10] [12, 60] 0 1 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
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
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [12] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [60] 0 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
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
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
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
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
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
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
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
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h14 h24 h39 h44 h64 h76 h78 h80 h84 h99 h103 h108 h120 h124 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s33020 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3735,(R Z7531 u99 99),(R u1 Z3 1)⟩,⟨Z997,(R (R (R Z5076 u14 14) u78 78) u84 84),Z997,Z997⟩,⟨Z1828,(R Z5770 u120 120),Z1828,Z1828⟩,⟨(R Z2653 u60 60),(R Z6582 u99 99),(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨(R Z162 u12 12),Z4010,(R Z7665 u24 24),(R Z162 u12 12)⟩,⟨Z1229,(R (R Z5155 u14 14) u78 78),Z1229,Z1229⟩,⟨(R u39 Z2035 39),Z6032,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨Z2893,(R Z6819 u24 24),Z2893,Z2893⟩⟩,⟨⟨Z380,(R Z4308 u84 84),Z380,Z380⟩,⟨Z1410,(R Z5308 u120 120),Z1410,Z1410⟩,⟨(R u44 Z2253 44),Z6196,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3105,(R Z7086 u99 99),Z3105,Z3105⟩⟩,⟨⟨(R u80 (R u76 Z597 76) 80),Z4770,(R u80 (R u76 Z597 76) 80),(R u80 (R u76 Z597 76) 80)⟩,⟨(R u29 Z1567 29),Z5531,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2493 49),(R Z6414 u99 99),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3430,Z7269,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3793,(R Z7568 u24 24),(R u65 Z29 65)⟩,⟨Z1091,(R (R Z5095 u14 14) u78 78),Z1091,Z1091⟩,⟨(R Z1867 u99 99),(R Z5807 u120 120),(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨Z2742,Z6656,Z2742,Z2742⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4138 u14 14) u78 78),Z7708,(R u65 Z226 65)⟩,⟨(R u93 Z1293 93),(R (R Z5182 u14 14) u78 78),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2069,Z6072,Z2069,Z2069⟩,⟨(R u124 Z2973 124),(R Z6850 u99 99),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R u80 Z397 80),Z4462,(R u80 Z397 80),(R u80 Z397 80)⟩,⟨(R u124 Z1452 124),(R Z5347 u84 84),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u109 Z2319 109),Z6242,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3234 u64 64),Z7126,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R Z748 u16 16),Z4814,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z5579,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2518 113),(R Z6456 u24 24),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3528,Z7327,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3843,(R Z7597 u99 99),(R u65 Z63 65)⟩,⟨Z1140,(R (R Z5114 u14 14) u78 78),Z1140,Z1140⟩,⟨Z1948,Z5956,Z1948,Z1948⟩,⟨(R Z2784 u120 120),Z6692,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R Z295 u78 78),(R (R Z4169 u14 14) u78 78),Z7763,(R Z295 u78 78)⟩,⟨Z1347,Z5215,Z1347,Z1347⟩,⟨(R u44 Z2140 44),Z6118,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z3012,Z6918,Z3012,Z3012⟩⟩,⟨⟨(R u76 Z489 76),(R Z4605 u120 120),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u93 Z1490 93),(R Z5388 u84 84),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2356 109),Z6282,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3318,Z7202,Z3318,Z3318⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4850,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5636,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2552 113),Z6496,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3591,(R Z7365 u99 99),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3878,(R Z7637 u24 24),(R u1 Z101 1)⟩,⟨Z1181,(R (R Z5133 u14 14) u78 78),Z1181,Z1181⟩,⟨Z1975,Z5992,Z1975,Z1975⟩,⟨Z2828,Z6768,Z2828,Z2828⟩⟩,⟨⟨Z340,Z4236,Z7844,Z340⟩,⟨Z1382,Z5266,Z1382,Z1382⟩,⟨(R u44 Z2194 44),Z6154,(R u44 Z2194 44),(R u44 Z2194 44)⟩,⟨(R u124 Z3035 124),Z7014,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R u76 Z541 76),(R (R Z4751 u14 14) u78 78),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u29 Z1509 29),Z5444,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2409 109),Z6372,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3355,Z7225,Z3355,Z3355⟩⟩,⟨⟨Z936,(R (R (R Z5057 u14 14) u78 78) u84 84),Z936,Z936⟩,⟨Z1759,Z5710,Z1759,Z1759⟩,⟨(R u49 Z2589 49),Z6538,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3647,Z7499,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3756,(R Z7536 u99 99),(R u1 Z11 1)⟩,⟨Z1004,(R (R (R Z5081 u14 14) u78 78) u84 84),Z1004,Z1004⟩,⟨(R u44 Z1833 44),Z5777,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R (R Z2677 u84 84) u120 120),(R Z6592 u99 99),(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨(R Z166 u12 12),Z4044,(R Z7685 u24 24),(R Z166 u12 12)⟩,⟨(R (R Z1250 u84 84) u120 120),(R (R Z5160 u14 14) u78 78),(R (R Z1250 u84 84) u120 120),(R (R Z1250 u84 84) u120 120)⟩,⟨(R u39 Z2039 39),Z6046,(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨(R u113 Z2933 113),(R Z6826 u24 24),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u80 Z384 80),Z4342,(R u80 Z384 80),(R u80 Z384 80)⟩,⟨Z1414,(R Z5315 u84 84),Z1414,Z1414⟩,⟨(R (R u44 (R Z2268 u12 12) 44) u60 60),Z6210,(R (R u44 (R Z2268 u12 12) 44) u60 60),(R (R u44 (R Z2268 u12 12) 44) u60 60)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7093,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u76 Z605 76),(R Z4787 u84 84),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u93 Z1581 93),Z5541,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2506 113),Z6428,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3465,Z7307,Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z35,Z3800,(R Z7575 u24 24),Z35⟩,⟨(R Z1118 u24 24),(R (R Z5100 u14 14) u78 78),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1871,Z5841,Z1871,Z1871⟩,⟨Z2754,Z6664,Z2754,Z2754⟩⟩,⟨⟨Z247,(R (R Z4146 u14 14) u78 78),Z7719,Z247⟩,⟨Z1316,(R (R (R Z5188 u14 14) u78 78) u120 120),Z1316,Z1316⟩,⟨(R (R Z2080 u103 103) u120 120),Z6084,(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨(R u124 Z2983 124),(R Z6854 u99 99),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R u1 Z408 1),Z4492,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1470 29),(R Z5358 u84 84),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2323 109),Z6250,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u128 Z3246 128),(R Z7140 u99 99),(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩,⟨⟨(R u80 (R u76 Z808 76) 80),Z4819,(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,⟨(R u128 (R u80 Z1642 80) 128),Z5598,(R u128 (R u80 Z1642 80) 128),(R u128 (R u80 Z1642 80) 128)⟩,⟨(R u49 Z2524 49),(R Z6464 u24 24),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3538,(R Z7337 u24 24),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3852,(R Z7602 u99 99),(R u65 Z67 65)⟩,⟨Z1146,(R (R Z5118 u14 14) u78 78),Z1146,Z1146⟩,⟨Z1961,Z5964,Z1961,Z1961⟩,⟨Z2789,(R Z6719 u24 24),Z2789,Z2789⟩⟩,⟨⟨(R Z299 u78 78),(R (R (R Z4174 u14 14) u78 78) u120 120),(R Z7773 u99 99),(R Z299 u78 78)⟩,⟨Z1354,Z5221,Z1354,Z1354⟩,⟨Z2156,Z6126,Z2156,Z2156⟩,⟨(R Z3020 u60 60),(R Z6947 u24 24),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R u76 Z501 76),Z4649,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u93 Z1494 93),(R (R Z5399 u84 84) u120 120),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2363 109),Z6350,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3324,(R Z7206 u99 99),Z3324,Z3324⟩⟩,⟨⟨Z883,Z4862,Z883,Z883⟩,⟨Z1730,(R Z5648 u120 120),Z1730,Z1730⟩,⟨(R u113 Z2556 113),Z6504,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3617,Z7385,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3882,(R (R Z7643 u24 24) u99 99),(R u65 Z115 65)⟩,⟨Z1186,(R (R Z5138 u14 14) u78 78),Z1186,Z1186⟩,⟨(R u39 Z1987 39),Z6000,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R (R Z2836 u103 103) u120 120),Z6798,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R Z349 u103 103),(R Z4275 u84 84),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1394,Z5275,Z1394,Z1394⟩,⟨Z2203,Z6162,Z2203,Z2203⟩,⟨Z3051,Z7042,Z3051,Z3051⟩⟩,⟨⟨(R u76 Z545 76),(R (R Z4755 u14 14) u78 78),(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u93 Z1531 93),Z5472,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2424 109),Z6384,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3373,(R Z7236 u24 24),Z3373,Z3373⟩⟩,⟨⟨Z960,(R (R Z5061 u14 14) u78 78),Z960,Z960⟩,⟨Z1763,Z5715,Z1763,Z1763⟩,⟨(R u113 Z2603 113),Z6550,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3675,(R Z7504 u24 24),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3762,Z7542,(R u65 Z21 65)⟩,⟨(R u29 Z1044 29),(R (R (R Z5086 u14 14) u78 78) u84 84),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1837,(R Z5784 u120 120),Z1837,Z1837⟩,⟨(R u113 Z2708 113),Z6608,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u76 Z178 76),(R (R (R Z4126 u14 14) u78 78) u84 84),(R Z7697 u99 99),(R u76 Z178 76)⟩,⟨Z1254,(R (R Z5172 u14 14) u78 78),Z1254,Z1254⟩,⟨Z2044,(R Z6056 u24 24),Z2044,Z2044⟩,⟨Z2946,Z6831,Z2946,Z2946⟩⟩,⟨⟨Z389,Z4364,Z389,Z389⟩,⟨(R (R Z1436 u12 12) u60 60),(R Z5330 u84 84),(R (R Z1436 u12 12) u60 60),(R (R Z1436 u12 12) u60 60)⟩,⟨(R u45 Z2303 45),Z6218,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3158,Z7099,Z3158,Z3158⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4798 u84 84),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1593 93),(R Z5547 u120 120),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2510 113),Z6436,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3493,Z7312,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3813,Z7580,(R u1 Z39 1)⟩,⟨Z1124,(R (R Z5104 u14 14) u78 78),Z1124,Z1124⟩,⟨(R u109 Z1917 109),(R Z5853 u120 120),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2770,Z6676,Z2770,Z2770⟩⟩,⟨⟨Z270,(R (R Z4152 u14 14) u78 78),Z7727,Z270⟩,⟨Z1325,(R Z5195 u84 84),Z1325,Z1325⟩,⟨(R u109 Z2110 109),Z6092,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u124 Z2987 124),Z6876,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R u65 Z452 65),Z4553,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u29 Z1477 29),(R Z5375 u84 84),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2328 109),(R Z6260 u99 99),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u128 Z3294 128),Z7148,(R u128 Z3294 128),(R u128 Z3294 128)⟩⟩,⟨⟨(R u80 (R u76 Z820 76) 80),Z4827,(R u80 (R u76 Z820 76) 80),(R u80 (R u76 Z820 76) 80)⟩,⟨(R u128 (R u80 Z1651 80) 128),Z5611,(R u128 (R u80 Z1651 80) 128),(R u128 (R u80 Z1651 80) 128)⟩,⟨(R u49 Z2528 49),(R Z6476 u24 24),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3564,Z7343,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3857,Z7620,(R u65 Z71 65)⟩,⟨(R Z1169 u24 24),(R (R (R Z5123 u14 14) u78 78) u120 120),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1966,Z5976,Z1966,Z1966⟩,⟨Z2794,(R Z6736 u24 24),Z2794,Z2794⟩⟩,⟨⟨(R u39 Z309 39),(R (R Z4183 u14 14) u78 78),(R Z7785 u99 99),(R u39 Z309 39)⟩,⟨Z1359,Z5234,Z1359,Z1359⟩,⟨(R Z2183 u108 108),(R Z6134 u99 99),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u124 Z3026 124),Z6953,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z524,Z4668,Z524,Z524⟩,⟨(R u93 Z1498 93),(R (R Z5408 u84 84) u120 120),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2385 45),Z6358,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3328,Z7213,Z3328,Z3328⟩⟩,⟨⟨Z908,Z4874,Z908,Z908⟩,⟨Z1736,(R Z5668 u120 120),Z1736,Z1736⟩,⟨Z2575,Z6516,Z2575,Z2575⟩,⟨Z3632,(R Z7489 u24 24),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3886,(R (R Z7654 u24 24) u99 99),(R u65 Z126 65)⟩,⟨Z1193,(R (R Z5143 u14 14) u78 78),Z1193,Z1193⟩,⟨(R u39 Z1998 39),Z6012,(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨Z2841,Z6807,Z2841,Z2841⟩⟩,⟨⟨Z353,(R Z4285 u84 84),Z353,Z353⟩,⟨Z1401,(R Z5281 u120 120),Z1401,Z1401⟩,⟨(R (R Z2236 u99 99) u108 108),Z6180,(R (R Z2236 u99 99) u108 108),(R (R Z2236 u99 99) u108 108)⟩,⟨(R u128 (R u124 Z3083 124) 128),Z7054,(R u128 (R u124 Z3083 124) 128),(R u128 (R u124 Z3083 124) 128)⟩⟩,⟨⟨Z550,(R (R Z4759 u14 14) u78 78),Z550,Z550⟩,⟨Z1553,(R Z5490 u120 120),Z1553,Z1553⟩,⟨(R (R Z2459 u16 16) u64 64),Z6394,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3397,Z7242,Z3397,Z3397⟩⟩,⟨⟨(R Z983 u84 84),(R (R Z5066 u14 14) u78 78),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u44 Z1820 44),(R Z5734 u120 120),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u113 Z2616 113),Z6558,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3684,(R Z7510 u24 24),Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3767,Z7559,(R u65 Z25 65)⟩,⟨(R u93 Z1076 93),(R (R Z5090 u14 14) u78 78),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1860,Z5800,Z1860,Z1860⟩,⟨(R u113 Z2720 113),Z6616,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z194,(R (R Z4132 u14 14) u78 78),(R Z7702 u99 99),Z194⟩,⟨(R u93 Z1281 93),(R (R Z5177 u14 14) u78 78),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2048,Z6064,Z2048,Z2048⟩,⟨(R Z2967 u60 60),(R Z6839 u99 99),(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨(R u80 Z393 80),Z4426,(R u80 Z393 80),(R u80 Z393 80)⟩,⟨(R u76 Z1442 76),(R Z5341 u84 84),(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u109 Z2315 109),Z6226,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u128 Z3195 128),(R (R Z7109 u24 24) u99 99),(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩,⟨⟨Z724,(R Z4809 u120 120),Z724,Z724⟩,⟨(R (R Z1627 u16 16) u24 24),(R Z5555 u120 120),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u113 Z2514 113),Z6444,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3500,Z7321,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3827,Z7586,(R u1 Z43 1)⟩,⟨Z1134,(R (R Z5109 u14 14) u78 78),Z1134,Z1134⟩,⟨Z1937,Z5890,Z1937,Z1937⟩,⟨Z2780,Z6682,Z2780,Z2780⟩⟩,⟨⟨Z285,(R (R Z4164 u14 14) u78 78),(R Z7735 u99 99),Z285⟩,⟨Z1341,(R (R Z5204 u84 84) u120 120),Z1341,Z1341⟩,⟨(R u109 Z2122 109),Z6113,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2991,Z6887,Z2991,Z2991⟩⟩,⟨⟨(R (R Z482 u12 12) u14 14),Z4568,(R (R Z482 u12 12) u14 14),(R (R Z482 u12 12) u14 14)⟩,⟨(R u93 Z1486 93),(R Z5380 u84 84),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2332 45),Z6274,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u128 (R u124 Z3303 124) 128),(R Z7176 u24 24),(R u128 (R u124 Z3303 124) 128),(R u128 (R u124 Z3303 124) 128)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4836,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5623,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2532 49),(R Z6484 u24 24),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3582,Z7350,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3873,Z7630,(R u1 Z91 1)⟩,⟨(R Z1173 u24 24),(R (R Z5128 u14 14) u78 78),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1971,(R Z5984 u24 24),Z1971,Z1971⟩,⟨(R u39 Z2801 39),Z6754,(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨(R u39 Z320 39),(R (R Z4188 u14 14) u78 78),Z7805,(R u39 Z320 39)⟩,⟨Z1369,Z5253,Z1369,Z1369⟩,⟨Z2187,Z6146,Z2187,Z2187⟩,⟨(R u124 Z3031 124),(R Z7007 u99 99),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R Z536 u12 12),(R Z4696 u120 120),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u29 Z1502 29),Z5434,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2395 45),(R Z6366 u99 99),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3339,(R Z7218 u99 99),Z3339,Z3339⟩⟩,⟨⟨(R Z931 u84 84),(R Z4890 u120 120),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1752,(R Z5694 u120 120),Z1752,Z1752⟩,⟨(R u49 Z2579 49),Z6526,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3639,Z7493,Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z147,Z3984,(R Z7661 u24 24),Z147⟩,⟨Z1197,(R (R Z5150 u14 14) u78 78),Z1197,Z1197⟩,⟨Z2030,Z6020,Z2030,Z2030⟩,⟨(R (R Z2862 u24 24) u64 64),Z6814,(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨Z366,(R Z4296 u84 84),Z366,Z366⟩,⟨Z1406,Z5301,Z1406,Z1406⟩,⟨(R (R Z2240 u99 99) u108 108),(R Z6188 u24 24),(R (R Z2240 u99 99) u108 108),(R (R Z2240 u99 99) u108 108)⟩,⟨(R u128 (R u124 Z3091 124) 128),Z7082,(R u128 (R u124 Z3091 124) 128),(R u128 (R u124 Z3091 124) 128)⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R (R (R Z4764 u14 14) u78 78) u120 120),(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u29 Z1557 29),Z5511,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u128 (R u80 Z2477 80) 128),Z6406,(R u128 (R u80 Z2477 80) 128),(R u128 (R u80 Z2477 80) 128)⟩,⟨Z3417,Z7246,Z3417,Z3417⟩⟩,⟨⟨Z988,(R (R Z5071 u14 14) u78 78),Z988,Z988⟩,⟨Z1824,Z5754,Z1824,Z1824⟩,⟨(R Z2649 u60 60),(R Z6570 u99 99),(R Z2649 u60 60),(R Z2649 u60 60)⟩,⟨Z3729,Z7519,Z3729,Z3729⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3738,(R Z7533 u99 99),(R u1 Z5 1)⟩,⟨Z998,(R (R (R Z5077 u14 14) u78 78) u84 84),Z998,Z998⟩,⟨(R u44 Z1829 44),Z5772,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R Z2654 u60 60),(R Z6584 u99 99),(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨(R Z163 u12 12),Z4012,(R Z7678 u24 24),(R Z163 u12 12)⟩,⟨Z1230,(R (R Z5156 u14 14) u78 78),Z1230,Z1230⟩,⟨(R u39 Z2036 39),Z6034,(R u39 Z2036 39),(R u39 Z2036 39)⟩,⟨(R u49 Z2895 49),(R (R Z6820 u24 24) u99 99),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u80 Z381 80),Z4318,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨Z1411,(R Z5309 u120 120),Z1411,Z1411⟩,⟨(R (R u44 Z2263 44) u60 60),(R Z6198 u99 99),(R (R u44 Z2263 44) u60 60),(R (R u44 Z2263 44) u60 60)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7087,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u76 Z599 76),Z4774,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u29 Z1568 29),Z5532,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2496 49),(R Z6416 u99 99),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3460,Z7285,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3794,(R (R Z7569 u24 24) u99 99),(R u65 Z30 65)⟩,⟨Z1095,(R (R Z5096 u14 14) u78 78),Z1095,Z1095⟩,⟨(R (R Z1868 u99 99) u108 108),Z5809,(R (R Z1868 u99 99) u108 108),(R (R Z1868 u99 99) u108 108)⟩,⟨Z2748,Z6658,Z2748,Z2748⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4140 u14 14) u78 78),Z7709,(R u65 Z232 65)⟩,⟨(R u93 Z1299 93),(R (R (R Z5183 u14 14) u78 78) u120 120),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2071,Z6078,Z2071,Z2071⟩,⟨(R u124 Z2975 124),(R Z6851 u99 99),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z398,Z4466,Z398,Z398⟩,⟨(R u124 (R u76 Z1455 76) 124),(R Z5350 u84 84),(R u124 (R u76 Z1455 76) 124),(R u124 (R u76 Z1455 76) 124)⟩,⟨(R u109 Z2320 109),Z6244,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3235 u64 64),(R Z7128 u99 99),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z750,Z4815,Z750,Z750⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z5591,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2521 113),(R (R Z6458 u24 24) u99 99),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3531,(R Z7332 u24 24),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3847,(R Z7599 u99 99),(R u65 Z64 65)⟩,⟨Z1142,(R (R Z5115 u14 14) u78 78),Z1142,Z1142⟩,⟨Z1951,Z5958,Z1951,Z1951⟩,⟨Z2785,Z6694,Z2785,Z2785⟩⟩,⟨⟨Z296,(R (R Z4170 u14 14) u78 78),(R Z7770 u99 99),Z296⟩,⟨Z1348,Z5216,Z1348,Z1348⟩,⟨(R u44 Z2150 44),Z6120,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z3016,(R Z6923 u99 99),Z3016,Z3016⟩⟩,⟨⟨Z495,(R Z4608 u120 120),Z495,Z495⟩,⟨(R u93 Z1491 93),(R Z5389 u84 84),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2357 109),Z6284,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3319,(R Z7203 u24 24),Z3319,Z3319⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4855 u120 120),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1712,Z5637,Z1712,Z1712⟩,⟨(R u113 Z2553 113),(R Z6498 u99 99),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3613,(R Z7367 u99 99),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3879,(R Z7639 u24 24),(R u1 Z102 1)⟩,⟨Z1182,(R (R (R Z5134 u14 14) u78 78) u120 120),Z1182,Z1182⟩,⟨Z1976,(R Z5994 u99 99),Z1976,Z1976⟩,⟨Z2831,Z6793,Z2831,Z2831⟩⟩,⟨⟨Z343,Z4252,Z7846,Z343⟩,⟨Z1383,Z5271,Z1383,Z1383⟩,⟨(R u44 Z2197 44),Z6156,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z3037,Z7029,Z3037,Z3037⟩⟩,⟨⟨(R u76 Z542 76),(R (R (R Z4752 u14 14) u78 78) u84 84),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u93 Z1527 93),Z5449,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2411 109),Z6378,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3357,(R Z7227 u24 24),Z3357,Z3357⟩⟩,⟨⟨Z941,(R (R Z5058 u14 14) u78 78),Z941,Z941⟩,⟨Z1760,Z5711,Z1760,Z1760⟩,⟨(R u49 Z2590 49),Z6540,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3649,(R Z7501 u24 24),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3758,(R Z7537 u99 99),(R u1 Z18 1)⟩,⟨Z1005,(R (R (R Z5082 u14 14) u78 78) u84 84),Z1005,Z1005⟩,⟨Z1834,Z5778,Z1834,Z1834⟩,⟨Z2681,(R Z6594 u99 99),Z2681,Z2681⟩⟩,⟨⟨(R Z167 u12 12),(R (R Z4122 u14 14) u78 78),(R Z7688 u99 99),(R Z167 u12 12)⟩,⟨(R Z1251 u120 120),(R (R (R Z5161 u14 14) u78 78) u120 120),(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R u39 Z2040 39),Z6048,(R u39 Z2040 39),(R u39 Z2040 39)⟩,⟨(R u113 Z2934 113),(R Z6827 u24 24),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z385,Z4350,Z385,Z385⟩,⟨Z1415,(R Z5321 u84 84),Z1415,Z1415⟩,⟨(R u45 Z2297 45),Z6212,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7095 u24 24),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u80 (R u76 Z608 76) 80),(R Z4788 u84 84),(R u80 (R u76 Z608 76) 80),(R u80 (R u76 Z608 76) 80)⟩,⟨(R u93 Z1590 93),Z5544,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2507 113),Z6430,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3467,(R Z7308 u24 24),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3803,(R Z7576 u24 24),(R u1 Z36 1)⟩,⟨(R Z1119 u24 24),(R (R Z5101 u14 14) u78 78),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u45 (R u39 Z1873 39) 45),Z5842,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨Z2757,Z6666,Z2757,Z2757⟩⟩,⟨⟨Z250,(R (R Z4147 u14 14) u78 78),Z7720,Z250⟩,⟨Z1321,(R (R (R Z5189 u14 14) u78 78) u120 120),Z1321,Z1321⟩,⟨(R (R Z2081 u103 103) u120 120),Z6086,(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨(R u124 Z2984 124),Z6857,(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨(R u1 Z421 1),Z4494,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u29 Z1471 29),(R (R Z5359 u84 84) u120 120),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2324 109),Z6252,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3263,(R Z7141 u99 99),Z3263,Z3263⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),(R Z4822 u120 120),(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨(R u80 Z1646 80),Z5601,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u49 Z2525 49),(R Z6470 u24 24),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3540,(R Z7338 u24 24),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3854,(R Z7603 u99 99),(R u65 Z68 65)⟩,⟨Z1148,(R (R Z5120 u14 14) u78 78),Z1148,Z1148⟩,⟨Z1962,Z5966,Z1962,Z1962⟩,⟨(R u39 Z2790 39),(R Z6722 u99 99),(R u39 Z2790 39),(R u39 Z2790 39)⟩⟩,⟨⟨Z300,(R (R (R Z4175 u14 14) u78 78) u120 120),(R Z7774 u99 99),Z300⟩,⟨Z1355,Z5225,Z1355,Z1355⟩,⟨Z2171,Z6128,Z2171,Z2171⟩,⟨(R Z3022 u60 60),Z6948,(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨Z505,Z4650,Z505,Z505⟩,⟨(R u93 Z1495 93),(R Z5401 u84 84),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2382,Z6352,Z2382,Z2382⟩,⟨Z3325,Z7207,Z3325,Z3325⟩⟩,⟨⟨Z894,(R Z4864 u120 120),Z894,Z894⟩,⟨Z1733,Z5658,Z1733,Z1733⟩,⟨(R u113 Z2557 113),Z6510,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3618,Z7386,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3883,(R Z7644 u24 24),(R u65 Z116 65)⟩,⟨Z1190,(R (R Z5139 u14 14) u78 78),Z1190,Z1190⟩,⟨(R u39 Z1989 39),Z6006,(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R (R Z2837 u103 103) u120 120),Z6803,(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨(R Z350 u103 103),(R Z4276 u84 84),(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1395,Z5276,Z1395,Z1395⟩,⟨Z2209,Z6170,Z2209,Z2209⟩,⟨(R u128 (R u124 Z3079 124) 128),(R Z7044 u99 99),(R u128 (R u124 Z3079 124) 128),(R u128 (R u124 Z3079 124) 128)⟩⟩,⟨⟨(R u76 Z546 76),(R (R Z4756 u14 14) u78 78),(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u93 Z1533 93),Z5474,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨Z2435,Z6386,Z2435,Z2435⟩,⟨Z3375,Z7238,Z3375,Z3375⟩⟩,⟨⟨Z962,(R (R Z5062 u14 14) u78 78),Z962,Z962⟩,⟨(R u39 Z1770 39),Z5716,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2605 113),Z6552,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3677,(R Z7506 u24 24),Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3763,Z7543,(R u65 Z22 65)⟩,⟨(R u29 Z1050 29),(R (R (R Z5087 u14 14) u78 78) u84 84),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R u44 Z1838 44),(R Z5785 u120 120),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u113 Z2713 113),Z6610,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u76 Z182 76),(R (R (R Z4128 u14 14) u78 78) u84 84),(R Z7699 u99 99),(R u76 Z182 76)⟩,⟨(R u29 Z1255 29),(R (R Z5173 u14 14) u78 78),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2045,Z6058,Z2045,Z2045⟩,⟨Z2953,Z6835,Z2953,Z2953⟩⟩,⟨⟨(R u80 Z390 80),Z4370,(R u80 Z390 80),(R u80 Z390 80)⟩,⟨(R (R Z1437 u12 12) u60 60),(R (R Z5336 u84 84) u120 120),(R (R Z1437 u12 12) u60 60),(R (R Z1437 u12 12) u60 60)⟩,⟨(R u45 Z2312 45),Z6220,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z3180 u64 64),Z7101,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4799,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1594 93),Z5549,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2511 113),Z6438,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3495,Z7314,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3818,Z7582,(R u1 Z40 1)⟩,⟨Z1127,(R (R Z5105 u14 14) u78 78),Z1127,Z1127⟩,⟨Z1924,Z5855,Z1924,Z1924⟩,⟨Z2777,Z6678,Z2777,Z2777⟩⟩,⟨⟨Z276,(R (R Z4154 u14 14) u78 78),Z7728,Z276⟩,⟨Z1327,(R Z5196 u84 84),Z1327,Z1327⟩,⟨(R u109 Z2115 109),Z6094,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u124 Z2988 124),Z6878,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z455,Z4561,Z455,Z455⟩,⟨(R u29 Z1483 29),(R Z5376 u84 84),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2329,Z6264,Z2329,Z2329⟩,⟨(R u128 (R u124 Z3296 124) 128),Z7150,(R u128 (R u124 Z3296 124) 128),(R u128 (R u124 Z3296 124) 128)⟩⟩,⟨⟨(R u80 (R u76 Z821 76) 80),Z4829,(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨(R u128 (R u80 Z1652 80) 128),Z5615,(R u128 (R u80 Z1652 80) 128),(R u128 (R u80 Z1652 80) 128)⟩,⟨(R u49 Z2529 49),(R Z6478 u24 24),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3572,(R Z7344 u99 99),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z88,Z3861,Z7625,Z88⟩,⟨(R Z1170 u24 24),(R (R Z5125 u14 14) u78 78),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1967,Z5978,Z1967,Z1967⟩,⟨(R u39 Z2795 39),Z6746,(R u39 Z2795 39),(R u39 Z2795 39)⟩⟩,⟨⟨(R u39 Z310 39),(R (R Z4184 u14 14) u78 78),(R Z7789 u99 99),(R u39 Z310 39)⟩,⟨Z1360,Z5238,Z1360,Z1360⟩,⟨(R Z2184 u108 108),(R Z6136 u99 99),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u124 Z3028 124),(R Z6974 u24 24),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z525,Z4672,Z525,Z525⟩,⟨(R u93 Z1499 93),(R Z5410 u84 84),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2386 45),Z6360,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3331,(R Z7215 u24 24),Z3331,Z3331⟩⟩,⟨⟨Z926,Z4875,Z926,Z926⟩,⟨Z1749,(R Z5676 u120 120),Z1749,Z1749⟩,⟨(R u49 Z2576 49),Z6518,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3633,Z7490,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z3978 u14 14) u78 78),(R (R Z7655 u24 24) u99 99),(R u65 Z128 65)⟩,⟨Z1194,(R (R (R Z5144 u14 14) u78 78) u120 120),Z1194,Z1194⟩,⟨(R u39 Z1999 39),Z6014,(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨Z2843,Z6808,Z2843,Z2843⟩⟩,⟨⟨Z354,(R Z4288 u84 84),Z354,Z354⟩,⟨Z1402,Z5292,Z1402,Z1402⟩,⟨(R (R Z2237 u99 99) u108 108),Z6182,(R (R Z2237 u99 99) u108 108),(R (R Z2237 u99 99) u108 108)⟩,⟨(R u128 (R u124 Z3085 124) 128),(R Z7059 u99 99),(R u128 (R u124 Z3085 124) 128),(R u128 (R u124 Z3085 124) 128)⟩⟩,⟨⟨Z555,(R (R Z4761 u14 14) u78 78),Z555,Z555⟩,⟨(R u29 Z1554 29),Z5492,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u80 Z2470 80),Z6396,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3399,Z7243,Z3399,Z3399⟩⟩,⟨⟨(R Z984 u84 84),(R (R Z5067 u14 14) u78 78),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1821,(R Z5739 u120 120),Z1821,Z1821⟩,⟨(R Z2626 u99 99),Z6560,(R Z2626 u99 99),(R Z2626 u99 99)⟩,⟨Z3688,(R Z7513 u99 99),Z3688,Z3688⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3769,Z7561,(R u65 Z26 65)⟩,⟨(R u93 Z1077 93),(R (R Z5091 u14 14) u78 78),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1863,Z5801,Z1863,Z1863⟩,⟨Z2731,Z6620,Z2731,Z2731⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4134 u14 14) u78 78),(R Z7703 u99 99),(R u1 Z195 1)⟩,⟨(R u93 Z1286 93),(R (R Z5178 u14 14) u78 78),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2049,(R Z6066 u99 99),Z2049,Z2049⟩,⟨(R Z2969 u60 60),Z6840,(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨(R u80 Z394 80),Z4444,(R u80 Z394 80),(R u80 Z394 80)⟩,⟨(R u124 Z1443 124),(R Z5342 u84 84),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u109 Z2316 109),Z6228,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3209,(R Z7110 u24 24),Z3209,Z3209⟩⟩,⟨⟨(R Z745 u16 16),Z4811,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R (R Z1628 u24 24) u64 64),Z5566,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u113 Z2515 113),(R Z6450 u24 24),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3503,(R Z7323 u99 99),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3829,(R Z7588 u99 99),(R u1 Z44 1)⟩,⟨Z1135,(R (R Z5110 u14 14) u78 78),Z1135,Z1135⟩,⟨Z1940,(R Z5907 u24 24),Z1940,Z1940⟩,⟨(R Z2781 u120 120),Z6683,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z289,(R (R Z4165 u14 14) u78 78),Z7742,Z289⟩,⟨Z1342,(R Z5207 u84 84),Z1342,Z1342⟩,⟨(R u109 Z2128 109),Z6114,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2997,(R Z6889 u24 24),Z2997,Z2997⟩⟩,⟨⟨(R Z483 u12 12),Z4593,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u93 Z1487 93),(R Z5381 u84 84),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2334 45),Z6276,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u128 (R u124 Z3309 124) 128),(R Z7179 u99 99),(R u128 (R u124 Z3309 124) 128),(R u128 (R u124 Z3309 124) 128)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4837,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5632,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2549 113),(R Z6486 u24 24),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3585,Z7351,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3874,(R Z7633 u24 24),(R u1 Z92 1)⟩,⟨Z1175,(R (R Z5129 u14 14) u78 78),Z1175,Z1175⟩,⟨Z1972,Z5986,Z1972,Z1972⟩,⟨Z2802,(R Z6755 u99 99),Z2802,Z2802⟩⟩,⟨⟨Z321,Z4200,Z7809,Z321⟩,⟨Z1370,Z5257,Z1370,Z1370⟩,⟨(R Z2188 u108 108),Z6148,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u124 Z3032 124),Z7010,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R Z537 u12 12),Z4706,(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R u29 Z1504 29),Z5436,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 (R u39 Z2396 39) 45),(R Z6368 u99 99),(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,⟨Z3341,Z7221,Z3341,Z3341⟩⟩,⟨⟨(R Z932 u84 84),(R Z4899 u120 120),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1753,Z5697,Z1753,Z1753⟩,⟨(R u49 Z2586 49),Z6528,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3641,Z7495,Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z148,(R Z3986 u84 84),(R Z7662 u24 24),Z148⟩,⟨Z1198,(R (R Z5151 u14 14) u78 78),Z1198,Z1198⟩,⟨(R u39 Z2032 39),Z6022,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R (R Z2864 u24 24) u64 64),Z6815,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R (R Z4298 u84 84) u120 120),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1407,Z5302,Z1407,Z1407⟩,⟨(R Z2241 u99 99),Z6190,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨(R u124 Z3093 124),(R Z7083 u24 24),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R u76 Z593 76),(R (R Z4766 u14 14) u78 78),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u29 Z1564 29),Z5514,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u128 (R u80 Z2481 80) 128),Z6408,(R u128 (R u80 Z2481 80) 128),(R u128 (R u80 Z2481 80) 128)⟩,⟨Z3422,Z7255,Z3422,Z3422⟩⟩,⟨⟨Z991,(R (R Z5072 u14 14) u78 78),Z991,Z991⟩,⟨Z1825,Z5755,Z1825,Z1825⟩,⟨(R Z2650 u60 60),(R Z6572 u99 99),(R Z2650 u60 60),(R Z2650 u60 60)⟩,⟨Z3730,Z7520,Z3730,Z3730⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3739,(R Z7534 u99 99),(R u1 Z9 1)⟩,⟨Z999,(R (R (R Z5078 u14 14) u78 78) u84 84),Z999,Z999⟩,⟨Z1830,Z5773,Z1830,Z1830⟩,⟨(R u124 Z2662 124),(R Z6586 u99 99),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z164,Z4016,(R Z7680 u24 24),Z164⟩,⟨Z1241,(R (R Z5158 u14 14) u78 78),Z1241,Z1241⟩,⟨(R u39 Z2037 39),Z6036,(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨(R u113 Z2921 113),(R Z6821 u24 24),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z382,Z4334,Z382,Z382⟩,⟨Z1412,Z5312,Z1412,Z1412⟩,⟨(R (R u44 (R Z2266 u12 12) 44) u60 60),(R Z6200 u99 99),(R (R u44 (R Z2266 u12 12) 44) u60 60),(R (R u44 (R Z2266 u12 12) 44) u60 60)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7089,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R Z4785 u84 84),(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u29 Z1569 29),Z5535,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2498 49),Z6420,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3462,Z7288,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3797,(R Z7570 u24 24),(R u65 Z32 65)⟩,⟨Z1114,(R (R Z5097 u14 14) u78 78),Z1114,Z1114⟩,⟨(R (R Z1869 u99 99) u108 108),(R Z5812 u120 120),(R (R Z1869 u99 99) u108 108),(R (R Z1869 u99 99) u108 108)⟩,⟨Z2749,Z6660,Z2749,Z2749⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4142 u14 14) u78 78),Z7710,(R u65 Z233 65)⟩,⟨Z1304,(R (R Z5185 u14 14) u78 78),Z1304,Z1304⟩,⟨(R Z2078 u103 103),Z6080,(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R u124 Z2976 124),(R Z6852 u99 99),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u80 Z399 80),Z4470,(R u80 Z399 80),(R u80 Z399 80)⟩,⟨(R u124 (R u76 Z1458 76) 124),(R Z5351 u84 84),(R u124 (R u76 Z1458 76) 124),(R u124 (R u76 Z1458 76) 124)⟩,⟨(R u109 Z2321 109),(R Z6246 u24 24),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u128 Z3242 128),(R Z7137 u99 99),(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩,⟨⟨(R u80 Z755 80),Z4816,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1637,Z5592,Z1637,Z1637⟩,⟨Z2522,(R (R Z6460 u24 24) u99 99),Z2522,Z2522⟩,⟨Z3534,(R (R Z7334 u24 24) u99 99),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3848,(R Z7600 u99 99),(R u65 Z65 65)⟩,⟨Z1143,(R (R Z5116 u14 14) u78 78),Z1143,Z1143⟩,⟨Z1956,Z5960,Z1956,Z1956⟩,⟨(R Z2786 u120 120),Z6696,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R Z297 u78 78),(R (R Z4171 u14 14) u78 78),(R Z7771 u99 99),(R Z297 u78 78)⟩,⟨Z1350,Z5217,Z1350,Z1350⟩,⟨(R u44 Z2151 44),(R Z6122 u24 24),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z3017,Z6930,Z3017,Z3017⟩⟩,⟨⟨(R u76 Z499 76),Z4616,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u93 Z1492 93),(R Z5397 u84 84),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2360 109),Z6286,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3320,Z7204,Z3320,Z3320⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4858,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1723,(R Z5643 u120 120),Z1723,Z1723⟩,⟨(R u113 Z2554 113),(R Z6500 u99 99),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3614,Z7371,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3880,(R Z7640 u24 24),(R u1 Z103 1)⟩,⟨Z1183,(R (R Z5136 u14 14) u78 78),Z1183,Z1183⟩,⟨(R u39 Z1983 39),(R Z5996 u99 99),(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R (R Z2834 u103 103) u120 120),(R Z6794 u24 24),(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨Z347,(R Z4254 u84 84),Z347,Z347⟩,⟨Z1388,Z5272,Z1388,Z1388⟩,⟨(R u44 Z2198 44),Z6158,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3042,Z7039,Z3042,Z3042⟩⟩,⟨⟨(R u76 Z543 76),(R (R Z4753 u14 14) u78 78),(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u93 Z1528 93),Z5454,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2420 109),Z6380,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3359,(R (R Z7229 u24 24) u99 99),Z3359,Z3359⟩⟩,⟨⟨Z944,(R (R Z5059 u14 14) u78 78),Z944,Z944⟩,⟨Z1761,Z5712,Z1761,Z1761⟩,⟨(R u49 Z2591 49),Z6546,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3651,(R Z7502 u24 24),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3759,Z7540,(R u65 Z19 65)⟩,⟨Z1009,(R (R (R Z5083 u14 14) u78 78) u84 84),Z1009,Z1009⟩,⟨(R u44 Z1835 44),Z5781,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u49 Z2682 49),(R Z6596 u99 99),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u76 Z172 76),(R (R Z4123 u14 14) u78 78),Z7694,(R u76 Z172 76)⟩,⟨(R (R Z1252 u84 84) u120 120),(R (R Z5163 u14 14) u78 78),(R (R Z1252 u84 84) u120 120),(R (R Z1252 u84 84) u120 120)⟩,⟨Z2041,Z6052,Z2041,Z2041⟩,⟨(R u113 Z2939 113),Z6829,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u80 Z387 80),Z4352,(R u80 Z387 80),(R u80 Z387 80)⟩,⟨Z1418,(R Z5322 u84 84),Z1418,Z1418⟩,⟨(R u45 Z2299 45),Z6214,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7096,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),(R Z4789 u84 84),(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨(R u93 Z1591 93),Z5545,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2508 113),Z6432,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3488,Z7309,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3806,Z7578,(R u1 Z37 1)⟩,⟨(R Z1121 u24 24),(R (R Z5102 u14 14) u78 78),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u109 Z1905 109),(R Z5843 u120 120),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2768,Z6668,Z2768,Z2768⟩⟩,⟨⟨Z263,(R (R Z4148 u14 14) u78 78),Z7723,Z263⟩,⟨Z1322,(R (R Z5192 u14 14) u78 78),Z1322,Z1322⟩,⟨(R Z2082 u120 120),Z6088,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u124 Z2985 124),Z6858,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨(R u65 Z441 65),Z4496,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u29 Z1474 29),(R Z5368 u84 84),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2325 109),Z6254,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u128 (R u124 Z3291 124) 128),(R Z7143 u99 99),(R u128 (R u124 Z3291 124) 128),(R u128 (R u124 Z3291 124) 128)⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z4825,(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R u128 (R u80 Z1648 80) 128),Z5603,(R u128 (R u80 Z1648 80) 128),(R u128 (R u80 Z1648 80) 128)⟩,⟨(R u49 Z2526 49),(R Z6472 u24 24),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3542,(R Z7339 u24 24),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3855,Z7606,(R u65 Z69 65)⟩,⟨Z1160,(R (R Z5121 u14 14) u78 78),Z1160,Z1160⟩,⟨Z1963,Z5968,Z1963,Z1963⟩,⟨Z2791,Z6723,Z2791,Z2791⟩⟩,⟨⟨Z302,(R (R (R Z4176 u14 14) u78 78) u120 120),(R Z7783 u99 99),Z302⟩,⟨Z1356,Z5230,Z1356,Z1356⟩,⟨Z2180,Z6130,Z2180,Z2180⟩,⟨(R Z3023 u60 60),(R Z6950 u99 99),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R Z510 u78 78),Z4652,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u93 Z1496 93),(R Z5402 u84 84),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2383 45),(R Z6354 u24 24),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3326,Z7209,Z3326,Z3326⟩⟩,⟨⟨Z906,Z4867,Z906,Z906⟩,⟨Z1734,Z5665,Z1734,Z1734⟩,⟨(R u113 Z2558 113),Z6512,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3619,Z7390,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3884,(R Z7646 u24 24),(R u65 Z117 65)⟩,⟨Z1191,(R (R Z5141 u14 14) u78 78),Z1191,Z1191⟩,⟨(R u39 Z1994 39),Z6008,(R u39 Z1994 39),(R u39 Z1994 39)⟩,⟨(R (R Z2838 u103 103) u120 120),Z6804,(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨(R Z351 u103 103),(R Z4277 u84 84),(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1396,Z5278,Z1396,Z1396⟩,⟨Z2231,Z6172,Z2231,Z2231⟩,⟨(R u124 Z3080 124),Z7047,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R u76 Z547 76),(R (R Z4757 u14 14) u78 78),(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u93 Z1535 93),Z5476,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u44 Z2440 44),Z6388,(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨Z3382,(R Z7239 u99 99),Z3382,Z3382⟩⟩,⟨⟨Z979,(R (R Z5063 u14 14) u78 78),Z979,Z979⟩,⟨Z1789,Z5718,Z1789,Z1789⟩,⟨(R u113 Z2612 113),Z6554,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3679,(R Z7508 u24 24),Z3679,Z3679⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3764,Z7544,(R u65 Z23 65)⟩,⟨(R u29 Z1057 29),(R (R Z5088 u14 14) u78 78),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1856,Z5788,Z1856,Z1856⟩,⟨(R u113 Z2714 113),Z6612,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u76 Z185 76),(R (R Z4130 u14 14) u78 78),(R Z7700 u99 99),(R u76 Z185 76)⟩,⟨(R u29 Z1266 29),(R (R (R Z5174 u14 14) u78 78) u120 120),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2046,Z6060,Z2046,Z2046⟩,⟨Z2964,Z6836,Z2964,Z2964⟩⟩,⟨⟨Z391,Z4402,Z391,Z391⟩,⟨(R (R Z1438 u12 12) u60 60),(R Z5339 u84 84),(R (R Z1438 u12 12) u60 60),(R (R Z1438 u12 12) u60 60)⟩,⟨(R u109 Z2313 109),Z6222,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3181 u64 64),Z7105,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4800,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1595 93),Z5550,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2512 113),Z6440,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3496,Z7318,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3823,Z7584,(R u1 Z41 1)⟩,⟨Z1132,(R (R Z5106 u14 14) u78 78),Z1132,Z1132⟩,⟨Z1927,(R Z5864 u120 120),Z1927,Z1927⟩,⟨Z2778,Z6680,Z2778,Z2778⟩⟩,⟨⟨Z277,(R (R Z4156 u14 14) u78 78),Z7730,Z277⟩,⟨Z1328,(R Z5199 u84 84),Z1328,Z1328⟩,⟨(R u109 Z2116 109),Z6102,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2989,Z6879,Z2989,Z2989⟩⟩,⟨⟨Z459,Z4563,Z459,Z459⟩,⟨(R u93 Z1484 93),(R Z5377 u84 84),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2330 45),Z6270,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u128 (R u124 Z3297 124) 128),Z7165,(R u128 (R u124 Z3297 124) 128),(R u128 (R u124 Z3297 124) 128)⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z4831,(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5618,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2530 49),(R Z6480 u24 24),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3575,Z7345,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3866,Z7627,(R u1 Z89 1)⟩,⟨(R Z1171 u24 24),(R (R Z5126 u14 14) u78 78),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1968,Z5980,Z1968,Z1968⟩,⟨Z2796,Z6751,Z2796,Z2796⟩⟩,⟨⟨(R u39 Z315 39),(R (R Z4186 u14 14) u78 78),Z7803,(R u39 Z315 39)⟩,⟨Z1366,Z5246,Z1366,Z1366⟩,⟨(R Z2185 u108 108),Z6138,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u124 Z3029 124),(R Z7001 u99 99),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z531,(R Z4680 u120 120),Z531,Z531⟩,⟨Z1500,Z5419,Z1500,Z1500⟩,⟨(R u45 (R u39 Z2393 39) 45),Z6362,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,⟨Z3335,Z7216,Z3335,Z3335⟩⟩,⟨⟨Z927,(R Z4885 u120 120),Z927,Z927⟩,⟨Z1750,Z5679,Z1750,Z1750⟩,⟨(R u49 Z2577 49),Z6520,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3635,Z7491,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R Z139 u99 99),(R (R Z3979 u14 14) u78 78),(R (R Z7656 u24 24) u99 99),(R Z139 u99 99)⟩,⟨Z1195,(R (R Z5146 u14 14) u78 78),Z1195,Z1195⟩,⟨(R u39 Z2001 39),Z6016,(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨Z2846,(R Z6809 u99 99),Z2846,Z2846⟩⟩,⟨⟨Z357,(R Z4289 u84 84),Z357,Z357⟩,⟨Z1403,Z5293,Z1403,Z1403⟩,⟨(R Z2238 u108 108),Z6184,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u124 Z3087 124),Z7060,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z557,(R (R Z4762 u14 14) u78 78),Z557,Z557⟩,⟨(R u29 Z1555 29),(R Z5499 u120 120),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u128 (R u80 Z2471 80) 128),(R Z6402 u24 24),(R u128 (R u80 Z2471 80) 128),(R u128 (R u80 Z2471 80) 128)⟩,⟨Z3412,Z7244,Z3412,Z3412⟩⟩,⟨⟨(R Z985 u84 84),(R (R Z5068 u14 14) u78 78),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1822,Z5741,Z1822,Z1822⟩,⟨Z2628,Z6562,Z2628,Z2628⟩,⟨Z3725,Z7514,Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3771,Z7564,(R u65 Z27 65)⟩,⟨(R u93 Z1082 93),(R (R Z5092 u14 14) u78 78),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R (R Z1865 u99 99) u108 108),Z5802,(R (R Z1865 u99 99) u108 108),(R (R Z1865 u99 99) u108 108)⟩,⟨Z2734,Z6624,Z2734,Z2734⟩⟩,⟨⟨(R u1 Z201 1),(R (R Z4135 u14 14) u78 78),Z7706,(R u1 Z201 1)⟩,⟨(R u93 Z1287 93),(R (R (R Z5179 u14 14) u78 78) u120 120),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2050,(R Z6068 u99 99),Z2050,Z2050⟩,⟨(R Z2970 u60 60),Z6842,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z395,Z4450,Z395,Z395⟩,⟨(R u124 (R u76 Z1449 76) 124),(R Z5345 u84 84),(R u124 (R u76 Z1449 76) 124),(R u124 (R u76 Z1449 76) 124)⟩,⟨(R u109 Z2317 109),Z6238,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3211,(R Z7114 u24 24),Z3211,Z3211⟩⟩,⟨⟨(R Z746 u16 16),Z4812,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z5568 u120 120),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2516 113),(R Z6452 u24 24),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3505,Z7324,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3830,Z7593,(R u1 Z45 1)⟩,⟨Z1136,(R (R (R Z5111 u14 14) u78 78) u120 120),Z1136,Z1136⟩,⟨Z1943,Z5938,Z1943,Z1943⟩,⟨(R Z2782 u120 120),Z6684,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z292,(R (R Z4166 u14 14) u78 78),Z7743,Z292⟩,⟨Z1343,Z5210,Z1343,Z1343⟩,⟨Z2133,Z6115,Z2133,Z2133⟩,⟨Z2999,Z6899,Z2999,Z2999⟩⟩,⟨⟨(R (R Z485 u12 12) u14 14),Z4596,(R (R Z485 u12 12) u14 14),(R (R Z485 u12 12) u14 14)⟩,⟨(R u93 Z1488 93),(R Z5383 u84 84),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2335 45),Z6278,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u128 (R Z3314 u120 120) 128),Z7180,(R u128 (R Z3314 u120 120) 128),(R u128 (R Z3314 u120 120) 128)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4838,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5633,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2550 113),(R Z6488 u24 24),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3586,(R Z7362 u99 99),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3875,(R (R Z7634 u24 24) u99 99),(R u1 Z99 1)⟩,⟨Z1179,(R (R Z5131 u14 14) u78 78),Z1179,Z1179⟩,⟨Z1973,Z5988,Z1973,Z1973⟩,⟨(R u39 Z2807 39),Z6761,(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨Z329,Z4202,Z7810,Z329⟩,⟨Z1380,Z5258,Z1380,Z1380⟩,⟨Z2189,Z6150,Z2189,Z2189⟩,⟨(R u124 Z3033 124),Z7011,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z538,(R Z4716 u120 120),Z538,Z538⟩,⟨(R u29 Z1505 29),(R Z5439 u120 120),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 (R u39 Z2397 39) 45),Z6370,(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,⟨Z3351,Z7223,Z3351,Z3351⟩⟩,⟨⟨(R Z933 u84 84),(R Z4900 u120 120),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1755,(R Z5698 u120 120),Z1755,Z1755⟩,⟨(R u49 Z2587 49),(R Z6534 u99 99),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3642,Z7497,Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z154,Z3996,(R Z7663 u24 24),Z154⟩,⟨Z1199,(R (R Z5152 u14 14) u78 78),Z1199,Z1199⟩,⟨(R u39 Z2033 39),Z6024,(R u39 Z2033 39),(R u39 Z2033 39)⟩,⟨(R (R Z2865 u24 24) u64 64),Z6816,(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R (R Z4300 u84 84) u120 120),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1408,(R Z5303 u120 120),Z1408,Z1408⟩,⟨(R u44 Z2243 44),Z6192,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u128 (R u124 Z3096 124) 128),Z7084,(R u128 (R u124 Z3096 124) 128),(R u128 (R u124 Z3096 124) 128)⟩⟩,⟨⟨(R u76 Z594 76),(R (R Z4767 u14 14) u78 78),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u29 Z1565 29),Z5526,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2490 49),Z6410,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3424,(R Z7257 u99 99),Z3424,Z3424⟩⟩,⟨⟨Z992,(R (R (R Z5073 u14 14) u78 78) u84 84),Z992,Z992⟩,⟨(R u44 Z1826 44),(R Z5757 u120 120),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z2651,(R Z6578 u99 99),Z2651,Z2651⟩,⟨Z3732,(R Z7522 u99 99),Z3732,Z3732⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3741,(R Z7535 u99 99),(R u1 Z10 1)⟩,⟨Z1003,(R (R (R Z5079 u14 14) u78 78) u84 84),Z1003,Z1003⟩,⟨(R u44 Z1832 44),Z5774,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u124 Z2668 124),(R Z6588 u99 99),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R Z165 u12 12),Z4028,(R Z7682 u24 24),(R Z165 u12 12)⟩,⟨(R (R Z1249 u84 84) u120 120),(R (R Z5159 u14 14) u78 78),(R (R Z1249 u84 84) u120 120),(R (R Z1249 u84 84) u120 120)⟩,⟨(R u39 Z2038 39),Z6038,(R u39 Z2038 39),(R u39 Z2038 39)⟩,⟨(R u113 Z2928 113),(R Z6823 u24 24),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z383,Z4336,Z383,Z383⟩,⟨Z1413,(R Z5314 u84 84),Z1413,Z1413⟩,⟨(R (R u44 (R Z2267 u12 12) 44) u60 60),Z6204,(R (R u44 (R Z2267 u12 12) 44) u60 60),(R (R u44 (R Z2267 u12 12) 44) u60 60)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z7091,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R u80 (R u76 Z603 76) 80),(R Z4786 u84 84),(R u80 (R u76 Z603 76) 80),(R u80 (R u76 Z603 76) 80)⟩,⟨(R u93 Z1580 93),(R Z5538 u120 120),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2505 49),Z6426,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3464,Z7290,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3799,(R Z7572 u24 24),(R u65 Z34 65)⟩,⟨(R Z1117 u24 24),(R (R (R Z5098 u14 14) u78 78) u120 120),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R Z1870 u108 108),(R Z5813 u120 120),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2750,Z6662,Z2750,Z2750⟩⟩,⟨⟨Z244,(R (R Z4144 u14 14) u78 78),Z7718,Z244⟩,⟨Z1307,(R (R Z5186 u14 14) u78 78),Z1307,Z1307⟩,⟨(R (R Z2079 u103 103) u120 120),Z6082,(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,⟨Z2979,(R Z6853 u99 99),Z2979,Z2979⟩⟩,⟨⟨Z402,Z4490,Z402,Z402⟩,⟨(R u29 Z1468 29),(R Z5353 u84 84),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2322 109),(R Z6248 u24 24),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u128 Z3243 128),(R Z7139 u99 99),(R u128 Z3243 128),(R u128 Z3243 128)⟩⟩,⟨⟨Z776,Z4817,Z776,Z776⟩,⟨(R u128 Z1641 128),Z5593,(R u128 Z1641 128),(R u128 Z1641 128)⟩,⟨(R u49 Z2523 49),(R Z6462 u24 24),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3536,(R Z7335 u24 24),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3849,(R Z7601 u99 99),(R u65 Z66 65)⟩,⟨Z1145,(R (R Z5117 u14 14) u78 78),Z1145,Z1145⟩,⟨Z1957,Z5962,Z1957,Z1957⟩,⟨Z2787,Z6704,Z2787,Z2787⟩⟩,⟨⟨(R Z298 u78 78),(R (R Z4172 u14 14) u78 78),(R Z7772 u99 99),(R Z298 u78 78)⟩,⟨Z1353,(R Z5218 u120 120),Z1353,Z1353⟩,⟨(R u44 Z2152 44),(R Z6124 u24 24),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z3018,Z6946,Z3018,Z3018⟩⟩,⟨⟨(R u76 Z500 76),Z4620,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u93 Z1493 93),(R Z5398 u84 84),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2361 109),Z6288,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3323,Z7205,Z3323,Z3323⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4859,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1729,Z5645,Z1729,Z1729⟩,⟨(R u113 Z2555 113),Z6502,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3615,Z7375,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3881,(R Z7641 u24 24),(R u1 Z104 1)⟩,⟨Z1184,(R (R Z5137 u14 14) u78 78),Z1184,Z1184⟩,⟨(R u39 Z1984 39),Z5998,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R Z2835 u120 120),(R Z6797 u99 99),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R Z348 u103 103),(R Z4265 u84 84),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1391,(R Z5273 u120 120),Z1391,Z1391⟩,⟨(R u44 Z2199 44),Z6160,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨Z3044,Z7040,Z3044,Z3044⟩⟩,⟨⟨(R u76 Z544 76),(R (R Z4754 u14 14) u78 78),(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u93 Z1530 93),Z5466,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2421 109),Z6382,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3372,(R Z7230 u24 24),Z3372,Z3372⟩⟩,⟨⟨Z959,(R (R Z5060 u14 14) u78 78),Z959,Z959⟩,⟨Z1762,(R Z5713 u120 120),Z1762,Z1762⟩,⟨(R u113 Z2602 113),Z6548,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3672,(R (R Z7503 u24 24) u99 99),Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3761,Z7541,(R u65 Z20 65)⟩,⟨Z1042,(R (R (R (R Z5084 u14 14) u78 78) u84 84) u120 120),Z1042,Z1042⟩,⟨(R u44 Z1836 44),Z5782,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨Z2705,Z6606,Z2705,Z2705⟩⟩,⟨⟨(R u76 Z176 76),(R (R Z4124 u14 14) u78 78),Z7695,(R u76 Z176 76)⟩,⟨(R (R Z1253 u84 84) u120 120),(R (R Z5164 u14 14) u78 78),(R (R Z1253 u84 84) u120 120),(R (R Z1253 u84 84) u120 120)⟩,⟨Z2042,(R Z6054 u24 24),Z2042,Z2042⟩,⟨Z2942,(R Z6830 u99 99),Z2942,Z2942⟩⟩,⟨⟨(R u80 Z388 80),(R Z4356 u120 120),(R u80 Z388 80),(R u80 Z388 80)⟩,⟨Z1424,(R Z5326 u84 84),Z1424,Z1424⟩,⟨(R u45 Z2301 45),Z6216,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7098 u99 99),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z618,(R (R Z4795 u84 84) u120 120),Z618,Z618⟩,⟨(R u93 Z1592 93),Z5546,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2509 113),Z6434,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3489,(R Z7311 u99 99),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3811,(R Z7579 u99 99),(R u1 Z38 1)⟩,⟨Z1122,(R (R Z5103 u14 14) u78 78),Z1122,Z1122⟩,⟨(R u109 Z1906 109),(R Z5849 u120 120),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2769,Z6674,Z2769,Z2769⟩⟩,⟨⟨(R Z268 u14 14),(R (R Z4150 u14 14) u78 78),Z7725,(R Z268 u14 14)⟩,⟨Z1323,(R Z5194 u84 84),Z1323,Z1323⟩,⟨(R u45 Z2084 45),Z6090,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u124 Z2986 124),Z6861,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u65 Z446 65),Z4534,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1475 29),(R Z5373 u84 84),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2326 109),Z6256,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u128 Z3293 128),Z7146,(R u128 Z3293 128),(R u128 Z3293 128)⟩⟩,⟨⟨(R u80 Z812 80),Z4826,(R u80 Z812 80),(R u80 Z812 80)⟩,⟨(R u80 Z1649 80),Z5610,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u49 Z2527 49),(R Z6474 u24 24),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3543,(R Z7341 u24 24),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3856,Z7610,(R u65 Z70 65)⟩,⟨Z1167,(R (R Z5122 u14 14) u78 78),Z1167,Z1167⟩,⟨Z1964,Z5974,Z1964,Z1964⟩,⟨(R u39 Z2793 39),Z6729,(R u39 Z2793 39),(R u39 Z2793 39)⟩⟩,⟨⟨Z308,(R (R Z4182 u14 14) u78 78),(R Z7784 u99 99),Z308⟩,⟨Z1357,(R Z5231 u120 120),Z1357,Z1357⟩,⟨Z2182,Z6132,Z2182,Z2182⟩,⟨(R Z3024 u60 60),Z6951,(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨Z512,(R Z4660 u120 120),Z512,Z512⟩,⟨(R u93 Z1497 93),(R Z5407 u84 84),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 (R u39 Z2384 39) 45),(R Z6356 u24 24),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨Z3327,Z7212,Z3327,Z3327⟩⟩,⟨⟨Z907,(R Z4872 u120 120),Z907,Z907⟩,⟨Z1735,Z5666,Z1735,Z1735⟩,⟨Z2574,Z6514,Z2574,Z2574⟩,⟨Z3620,Z7393,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3885,(R (R Z7652 u24 24) u99 99),(R u65 Z125 65)⟩,⟨Z1192,(R (R Z5142 u14 14) u78 78),Z1192,Z1192⟩,⟨(R u39 Z1996 39),Z6010,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R Z2839 u103 103),(R Z6806 u24 24),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R Z352 u103 103),(R Z4280 u84 84),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1400,Z5280,Z1400,Z1400⟩,⟨Z2234,Z6178,Z2234,Z2234⟩,⟨(R u124 Z3082 124),Z7051,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R u76 Z548 76),(R (R Z4758 u14 14) u78 78),(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R Z1552 u78 78),Z5488,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u44 Z2446 44),Z6392,(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨Z3395,Z7240,Z3395,Z3395⟩⟩,⟨⟨Z980,(R (R Z5064 u14 14) u78 78),Z980,Z980⟩,⟨Z1818,Z5723,Z1818,Z1818⟩,⟨(R u113 Z2614 113),Z6556,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3680,(R Z7509 u24 24),Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3765,Z7554,(R u65 Z24 65)⟩,⟨(R u93 Z1070 93),(R (R Z5089 u14 14) u78 78),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1857,(R Z5798 u120 120),Z1857,Z1857⟩,⟨(R u113 Z2719 113),Z6614,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z190 u84 84),(R (R Z4131 u14 14) u78 78),(R Z7701 u99 99),(R Z190 u84 84)⟩,⟨(R u29 Z1267 29),(R (R Z5176 u14 14) u78 78),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2047,Z6062,Z2047,Z2047⟩,⟨Z2965,Z6837,Z2965,Z2965⟩⟩,⟨⟨Z392,Z4422,Z392,Z392⟩,⟨(R (R Z1439 u12 12) u60 60),(R Z5340 u84 84),(R (R Z1439 u12 12) u60 60),(R (R Z1439 u12 12) u60 60)⟩,⟨(R u109 Z2314 109),Z6224,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3182 u64 64),(R Z7107 u24 24),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4804,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1606,Z5553,Z1606,Z1606⟩,⟨(R u113 Z2513 113),Z6442,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3498,(R Z7320 u24 24),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3826,Z7585,(R u1 Z42 1)⟩,⟨Z1133,(R (R Z5108 u14 14) u78 78),Z1133,Z1133⟩,⟨Z1936,Z5868,Z1936,Z1936⟩,⟨Z2779,Z6681,Z2779,Z2779⟩⟩,⟨⟨Z283,(R (R Z4162 u14 14) u78 78),(R Z7733 u99 99),Z283⟩,⟨Z1335,(R Z5203 u84 84),Z1335,Z1335⟩,⟨(R u109 Z2121 109),Z6108,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2990,Z6881,Z2990,Z2990⟩⟩,⟨⟨(R (R Z481 u12 12) u14 14),Z4565,(R (R Z481 u12 12) u14 14),(R (R Z481 u12 12) u14 14)⟩,⟨(R u93 Z1485 93),(R (R Z5378 u84 84) u120 120),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2331 45),Z6272,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u128 (R u124 Z3302 124) 128),Z7175,(R u128 (R u124 Z3302 124) 128),(R u128 (R u124 Z3302 124) 128)⟩⟩,⟨⟨(R u80 (R Z827 u78 78) 80),(R Z4834 u120 120),(R u80 (R Z827 u78 78) 80),(R u80 (R Z827 u78 78) 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5621 u120 120),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2531 49),(R Z6482 u24 24),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3581,Z7347,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3868,Z7628,(R u1 Z90 1)⟩,⟨(R Z1172 u24 24),(R (R Z5127 u14 14) u78 78),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1969,(R Z5982 u24 24),Z1969,Z1969⟩,⟨(R u39 Z2797 39),Z6753,(R u39 Z2797 39),(R u39 Z2797 39)⟩⟩,⟨⟨(R u39 Z318 39),(R (R Z4187 u14 14) u78 78),Z7804,(R u39 Z318 39)⟩,⟨Z1368,Z5252,Z1368,Z1368⟩,⟨(R Z2186 u108 108),Z6140,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u124 Z3030 124),(R Z7003 u99 99),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R Z534 u12 12),Z4692,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u29 Z1501 29),Z5433,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2394 45),Z6364,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3337,Z7217,Z3337,Z3337⟩⟩,⟨⟨(R Z930 u84 84),Z4888,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1751,Z5688,Z1751,Z1751⟩,⟨(R u49 Z2578 49),Z6524,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3637,(R Z7492 u99 99),Z3637,Z3637⟩⟩⟩,⟨⟨⟨Z141,(R (R Z3980 u14 14) u78 78),(R (R Z7658 u24 24) u99 99),Z141⟩,⟨Z1196,(R (R Z5147 u14 14) u78 78),Z1196,Z1196⟩,⟨(R u39 Z2002 39),Z6018,(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨Z2852,Z6810,Z2852,Z2852⟩⟩,⟨⟨Z360,(R Z4292 u84 84),Z360,Z360⟩,⟨Z1404,Z5297,Z1404,Z1404⟩,⟨(R (R Z2239 u99 99) u108 108),(R Z6186 u24 24),(R (R Z2239 u99 99) u108 108),(R (R Z2239 u99 99) u108 108)⟩,⟨(R u128 (R u124 Z3089 124) 128),Z7066,(R u128 (R u124 Z3089 124) 128),(R u128 (R u124 Z3089 124) 128)⟩⟩,⟨⟨Z564,(R (R Z4763 u14 14) u78 78),Z564,Z564⟩,⟨(R u29 Z1556 29),Z5501,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u80 Z2476 80),(R Z6404 u24 24),(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3413,Z7245,Z3413,Z3413⟩⟩,⟨⟨(R Z986 u84 84),(R (R (R Z5069 u14 14) u78 78) u120 120),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u44 Z1823 44),Z5742,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨Z2647,Z6564,Z2647,Z2647⟩,⟨Z3726,Z7516,Z3726,Z3726⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3773,(R Z7567 u24 24),(R u65 Z28 65)⟩,⟨(R u93 Z1083 93),(R (R Z5093 u14 14) u78 78),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R (R Z1866 u99 99) u108 108),(R Z5803 u120 120),(R (R Z1866 u99 99) u108 108),(R (R Z1866 u99 99) u108 108)⟩,⟨Z2736,Z6654,Z2736,Z2736⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4136 u14 14) u78 78),Z7707,(R u65 Z221 65)⟩,⟨(R u93 Z1292 93),(R (R Z5181 u14 14) u78 78),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2067,Z6070,Z2067,Z2067⟩,⟨(R Z2972 u60 60),(R Z6848 u99 99),(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨(R u80 Z396 80),(R Z4454 u120 120),(R u80 Z396 80),(R u80 Z396 80)⟩,⟨(R u76 Z1451 76),(R Z5346 u84 84),(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R u109 Z2318 109),Z6240,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R Z3232 u64 64),(R Z7119 u99 99),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R Z747 u16 16),Z4813,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R Z5573 u120 120),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2517 113),(R Z6454 u24 24),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3506,Z7326,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3832,Z7594,(R u65 Z62 65)⟩,⟨Z1137,(R (R Z5113 u14 14) u78 78),Z1137,Z1137⟩,⟨Z1945,Z5954,Z1945,Z1945⟩,⟨(R Z2783 u120 120),Z6690,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R Z294 u78 78),(R (R Z4168 u14 14) u78 78),Z7761,(R Z294 u78 78)⟩,⟨Z1344,Z5212,Z1344,Z1344⟩,⟨Z2136,Z6116,Z2136,Z2136⟩,⟨Z3011,Z6903,Z3011,Z3011⟩⟩,⟨⟨(R u76 Z488 76),Z4604,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u93 Z1489 93),(R (R Z5386 u84 84) u120 120),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2337 45),Z6280,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3317,Z7182,Z3317,Z3317⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4843,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5634 u120 120),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2551 113),Z6494,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3589,(R Z7364 u99 99),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3877,(R Z7635 u24 24),(R u1 Z100 1)⟩,⟨Z1180,(R (R Z5132 u14 14) u78 78),Z1180,Z1180⟩,⟨Z1974,Z5990,Z1974,Z1974⟩,⟨Z2809,Z6762,Z2809,Z2809⟩⟩,⟨⟨Z332,Z4232,Z7835,Z332⟩,⟨Z1381,Z5262,Z1381,Z1381⟩,⟨(R u44 Z2191 44),Z6152,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u124 Z3034 124),Z7012,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R u76 Z539 76),Z4732,(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u29 Z1507 29),Z5441,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2398 45),Z6371,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3352,Z7224,Z3352,Z3352⟩⟩,⟨⟨Z934,Z4903,Z934,Z934⟩,⟨Z1756,Z5700,Z1756,Z1756⟩,⟨(R u49 Z2588 49),(R Z6536 u99 99),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3644,Z7498,Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z160,Z3998,(R Z7664 u24 24),Z160⟩,⟨Z1200,(R (R (R Z5153 u14 14) u78 78) u120 120),Z1200,Z1200⟩,⟨(R u39 Z2034 39),Z6030,(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨(R (R Z2866 u24 24) u64 64),(R Z6818 u24 24),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R Z4306 u84 84),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1409,Z5305,Z1409,Z1409⟩,⟨(R u44 Z2247 44),Z6194,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R u124 (R Z3102 u108 108) 124),Z7085,(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R Z4768 u84 84),(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u29 Z1566 29),(R Z5528 u120 120),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2492 49),Z6412,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3427,(R Z7259 u99 99),Z3427,Z3427⟩⟩,⟨⟨Z993,(R (R (R Z5074 u14 14) u78 78) u84 84),Z993,Z993⟩,⟨(R u44 Z1827 44),Z5768,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R Z2652 u60 60),(R Z6580 u99 99),(R Z2652 u60 60),(R Z2652 u60 60)⟩,⟨Z3733,Z7523,Z3733,Z3733⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33020 ok33020)
