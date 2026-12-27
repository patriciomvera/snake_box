import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s39296 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326251) (lf 891790797451083790) (lf 57349)) (node (lf 84122774184073) (lf 1008913530995081268) (lf 1153051262549065832) (lf 84122774184073)) (node (lf 17114341567) (lf 8265096193911231774748) (lf 17114341567) (lf 17114341567)) (node (lf 942181) (lf 138000521658388) (lf 942181) (lf 942181))) (node (node (lf 13355835527) (lf 3539297) (lf 11140530214) (lf 13355835527)) (node (lf 10847144907794660253730) (lf 6420151563962208682000) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 48933703852103) (lf 900815587817930792) (lf 48933703852103) (lf 48933703852103)) (node (lf 16577781927) (lf 1130533259848810532) (lf 16577781927) (lf 16577781927))) (node (node (lf 1171471) (lf 1008913528579162128) (lf 134156257230956) (lf 1171471)) (node (lf 97318524510375) (lf 8265042144118633463824) (lf 97318524510375) (lf 97318524510375)) (node (lf 123159329702032) (lf 9371909854331165917228) (lf 123159329702032) (lf 123159329702032)) (node (lf 7852433461) (lf 138004279394392) (lf 7852433461) (lf 7852433461))) (node (node (lf 46731190509573) (lf 954849988058832926) (lf 114361021169744) (lf 46731190509573)) (node (lf 16577454231) (lf 139648178307096) (lf 16577454231) (lf 16577454231)) (node (lf 778333) (lf 9371900862525073948744) (lf 778333) (lf 778333)) (node (lf 3187075) (lf 7674737322161552801800) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1204359) (lf 3522875) (lf 134150351650836) (lf 1204359)) (node (lf 10478164998020038606860) (lf 1008913531800387648) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 106115624304816) (lf 6641602572536254922782) (lf 106115624304816) (lf 106115624304816)) (node (lf 1892547) (lf 137998776074262) (lf 1892547) (lf 1892547))) (node (node (lf 79791760605869319544422404) (lf 3482023) (lf 15570698344) (lf 79791760605869319544422404)) (node (lf 57727112224777) (lf 7822122127965194256400) (lf 57727112224777) (lf 57727112224777)) (node (lf 99135164195684672269221896) (lf 1144019866924613672) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 9224444023324234301610) (lf 1130537658029604902) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 96217938911371) (lf 10939990040) (lf 1062939679261130788) (lf 96217938911371)) (node (lf 106114751783085) (lf 7822122132363240767512) (lf 106114751783085) (lf 106114751783085)) (node (lf 64327403610133) (lf 123156980039726) (lf 64327403610133) (lf 64327403610133)) (node (lf 1684415537855905878) (lf 140754334679156) (lf 1684415537855905878) (lf 1684415537855905878))) (node (node (lf 117108525670533) (lf 1335336) (lf 140753327489132) (lf 117108525670533)) (node (lf 516147) (lf 9371657643955939688476) (lf 516147) (lf 516147)) (node (lf 1728667) (lf 698140414741495816) (lf 1728667) (lf 1728667)) (node (lf 3211529) (lf 792711609138135052) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4630618117) (lf 3227975) (lf 129752439291926) (lf 4630618117)) (node (lf 855771350710796430) (lf 1144024269602144328) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 55531042054213) (lf 98966650126366) (lf 55531042054213) (lf 55531042054213)) (node (lf 7852564549) (lf 13154607172) (lf 7852564549) (lf 7852564549))) (node (node (lf 1138699) (lf 3375485) (lf 108864805060676) (lf 1138699)) (node (lf 24741897609229) (lf 9664004112) (lf 24741897609229) (lf 24741897609229)) (node (lf 1044949476249731208) (lf 7084333445201925619756) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 8523735087) (lf 127553751547960) (lf 8523735087) (lf 8523735087))) (node (node (lf 79724190736521) (lf 878296495806578716) (lf 1044931881714122790) (lf 79724190736521)) (node (lf 1990835) (lf 1143997876691861528) (lf 1990835) (lf 1990835)) (node (lf 48934106587159) (lf 9371846808334429126708) (lf 48934106587159) (lf 48934106587159)) (node (lf 140753999134952) (lf 108860778528776) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 87421443301523) (lf 11543273516) (lf 140753863868472) (lf 87421443301523)) (node (lf 2056371) (lf 7822194192156302082076) (lf 2056371) (lf 2056371)) (node (lf 6510338135) (lf 1130531058946473992) (lf 6510338135) (lf 6510338135)) (node (lf 3293461) (lf 1153012773467504652) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1006706695) (lf 3424599) (lf 140747555405846) (lf 1006706695)) (node (lf 88255274414894044227608610) (lf 963886881576763476) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 12027736550504451858498) (lf 116558836432926) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 7047274567) (lf 16510050422) (lf 7047274567) (lf 7047274567))) (node (node (lf 24740957888517) (lf 878287698908119056) (lf 13959364688) (lf 24740957888517)) (node (lf 130304007577741) (lf 8264925050528321617936) (lf 130304007577741) (lf 130304007577741)) (node (lf 16040648847) (lf 7896071249239915102252) (lf 16040648847) (lf 16040648847)) (node (lf 202317522337872) (lf 1130534361507938372) (lf 202317522337872) (lf 202317522337872))) (node (node (lf 1204243) (lf 1008913529384468508) (lf 11811881016) (lf 1204243)) (node (lf 93091568025198314593222676) (lf 98966247473176) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1108007568553853078) (lf 116561118134336) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1720444884563509310) (lf 1153012773199069192) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 7895918115861830975622) (lf 963865988708352046) (lf 8560226107782356140102) (lf 7895918115861830975622)) (node (lf 12953559213) (lf 9371756723147742019612) (lf 12953559213) (lf 12953559213)) (node (lf 1843297) (lf 1130531059214909452) (lf 1843297) (lf 1843297)) (node (lf 3490079) (lf 114358739402766) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 286727) (lf 3359023) (lf 1098956382189322254) (lf 286727)) (node (lf 84122707067016) (lf 900827140743299136) (lf 84122707067016) (lf 84122707067016)) (node (lf 12819226783) (lf 9371954881531346681884) (lf 12819226783) (lf 12819226783)) (node (lf 843843) (lf 1130512368053829652) (lf 843843) (lf 843843))) (node (node (lf 7305658333200028598407) (lf 3260771) (lf 11140792358) (lf 7305658333200028598407)) (node (lf 11745419399) (lf 83572547584016) (lf 11745419399) (lf 11745419399)) (node (lf 48933166964745) (lf 1144009971319816232) (lf 48933166964745) (lf 48933166964745)) (node (lf 13282128667113555558440) (lf 1130538757407031332) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 25840603750411) (lf 702645109250031640) (lf 17181818990) (lf 25840603750411)) (node (lf 131403519221927) (lf 123154966773776) (lf 131403519221927) (lf 131403519221927)) (node (lf 14430150867) (lf 9371756733043346669614) (lf 14430150867) (lf 14430150867)) (node (lf 134706483601589) (lf 138005084799064) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 99516071190675) (lf 1008913529518686238) (lf 127555160834136) (lf 99516071190675)) (node (lf 135252682358934) (lf 8265105198911463276568) (lf 135252682358934) (lf 135252682358934)) (node (lf 12765570287955020955674) (lf 117661971955796) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 3260675) (lf 1153030365385375752) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1335435) (lf 3473729) (lf 936845489449074708) (lf 1335435)) (node (lf 846763051944411276) (lf 13422362659) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 140750441922736) (lf 7822194193255813709854) (lf 140750441922736) (lf 140750441922736)) (node (lf 1925283) (lf 1130533258909286422) (lf 1925283) (lf 1925283))) (node (node (lf 110510650499207) (lf 3277173) (lf 16510222454) (lf 110510650499207)) (node (lf 10920940896786378440712) (lf 6420178585559972954128) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 110514274869385) (lf 1008916274136809512) (lf 110514274869385) (lf 110514274869385)) (node (lf 892973) (lf 138002669371472) (lf 892973) (lf 892973))) (node (node (lf 10671480967) (lf 954846689523949592) (lf 8560172045895129923620) (lf 10671480967)) (node (lf 864788446912544912) (lf 6641539518842936737816) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 102762974726248130400632852) (lf 9371900848231422787630) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 17114783975) (lf 792711608869699592) (lf 17114783975) (lf 17114783975))) (node (node (lf 7822122132367603810436) (lf 123156241842216) (lf 1044943972181000248) (lf 7822122132367603810436)) (node (lf 11584834534455200006170) (lf 864776894657396764) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1810525) (lf 738675560167014408) (lf 1810525) (lf 1810525)) (node (lf 3178765) (lf 90169349013516) (lf 3178765) (lf 3178765)))) (node (node (node (lf 9463472261) (lf 3375433) (lf 17181098006) (lf 9463472261)) (node (lf 8191210140077751713934) (lf 14228676692) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 97926681115941660810297348) (lf 9371756724247253647390) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443580645) (lf 16845946950) (lf 16443580645) (lf 16443580645))) (node (node (lf 5033287691) (lf 3473789) (lf 129755526299716) (lf 5033287691)) (node (lf 11068532857727317475340) (lf 6420241635954756255760) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1663115) (lf 7895990184446622285868) (lf 1663115) (lf 1663115)) (node (lf 16040943791) (lf 138004682096696) (lf 16040943791) (lf 16040943791))) (node (node (lf 114908697059465) (lf 864780749122306076) (lf 1044926379994841126) (lf 114908697059465)) (node (lf 64325255864371) (lf 94568200896536) (lf 64325255864371) (lf 64325255864371)) (node (lf 65426781003799) (lf 139650057355316) (lf 65426781003799) (lf 65426781003799)) (node (lf 17181868264) (lf 129751499767816) (lf 17181868264) (lf 17181868264))) (node (node (lf 10671562903) (lf 954857684640227372) (lf 1153030369411907652) (lf 10671562903)) (node (lf 1548349) (lf 7379481341585722294300) (lf 1548349) (lf 1548349)) (node (lf 6376054815) (lf 1130538755527983112) (lf 6376054815) (lf 6376054815)) (node (lf 3326231) (lf 1062926485121597452) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1543626759) (lf 3359067) (lf 11006312484) (lf 1543626759)) (node (lf 99517413499013) (lf 1144030862041055299) (lf 99517413499013) (lf 99517413499013)) (node (lf 12027736550504384708614) (lf 7896161313535881281566) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7449927719) (lf 2097403) (lf 7449927719) (lf 7449927719))) (node (node (lf 95117487743115) (lf 9663963152) (lf 135253889826896) (lf 95117487743115)) (node (lf 8707709976289488486564) (lf 98965710602256) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1071978771065159822) (lf 7822320301741961707564) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 7986896979) (lf 138001997561926) (lf 7986896979) (lf 7986896979))) (node (node (lf 10134659219) (lf 89620801191966) (lf 891820490170613828) (lf 10134659219)) (node (lf 134702859460757) (lf 7822284261949826400280) (lf 134702859460757) (lf 134702859460757)) (node (lf 48934106603545) (lf 7896161332227578953792) (lf 48934106603545) (lf 48934106603545)) (node (lf 141304358887615) (lf 1062946278210371592) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 48929945346069) (lf 864790095440904244) (lf 140750776631366) (lf 48929945346069)) (node (lf 12684992669) (lf 8265006121918684200988) (lf 12684992669) (lf 12684992669)) (node (lf 1585320401457348696) (lf 16845488142) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3309861) (lf 135249460641806) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 548883) (lf 3424565) (lf 11812372500) (lf 548883)) (node (lf 253979) (lf 13087801408) (lf 253979) (lf 253979)) (node (lf 1441187619047702584) (lf 864777994169024542) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 106994141370981130044981282) (lf 1071941933398343700) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 40133315338247) (lf 3211625) (lf 134151559610406) (lf 40133315338247)) (node (lf 31338833174565) (lf 9371630615761105649680) (lf 31338833174565) (lf 31338833174565)) (node (lf 44535120437257) (lf 954862082686615592) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449976939) (lf 1130511269750145062) (lf 7449976939) (lf 7449976939))) (node (node (lf 96216999387275) (lf 810737553325326360) (lf 747687701855387684) (lf 96216999387275)) (node (lf 131404458746023) (lf 9371954874934276915216) (lf 131404458746023) (lf 131404458746023)) (node (lf 14430134419) (lf 8265006131814288850990) (lf 14430134419) (lf 14430134419)) (node (lf 1103514964915290292) (lf 1071984265065775208) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 117110136283283) (lf 94568939094056) (lf 135251742343256) (lf 117110136283283)) (node (lf 35737953542185) (lf 6420178592157042720796) (lf 35737953542185) (lf 35737953542185)) (node (lf 2056413) (lf 139652339056726) (lf 2056413) (lf 2056413)) (node (lf 3326211) (lf 1044909887320686600) (lf 3326211) (lf 3326211)))) (node (node (node (lf 7158066364012550996100) (lf 3178821) (lf 1153055654958497812) (lf 7158066364012550996100)) (node (lf 8117414155484147122316) (lf 954873077803057219) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 581699) (lf 7379481342685233922078) (lf 581699) (lf 581699)) (node (lf 1876069) (lf 16845668388) (lf 1876069) (lf 1876069))) (node (node (lf 110511187370117) (lf 3211639) (lf 13959299128) (lf 110511187370117)) (node (lf 3154468875) (lf 86871082516496) (lf 3154468875) (lf 3154468875)) (node (lf 128107132035269) (lf 15033172008) (lf 128107132035269) (lf 128107132035269)) (node (lf 130307833233580) (lf 138005085290612) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 1187857) (lf 1008895936929988632) (lf 1153030367264423972) (lf 1187857)) (node (lf 105564995960976) (lf 8264852997332330070040) (lf 105564995960976) (lf 105564995960976)) (node (lf 121510330671253) (lf 7822284277342989189172) (lf 121510330671253) (lf 121510330671253)) (node (lf 2023655) (lf 675614716802023432) (lf 2023655) (lf 2023655))) (node (node (lf 7822230220957885309060) (lf 139651063988264) (lf 1044949469739221048) (lf 7822230220957885309060)) (node (lf 1548443) (lf 963856087935942684) (lf 1548443) (lf 1548443)) (node (lf 761941) (lf 138000521560072) (lf 761941) (lf 761941)) (node (lf 3244303) (lf 108861046964236) (lf 3244303) (lf 3244303)))) (node (node (node (lf 10000375941) (lf 3342667) (lf 82469278122006) (lf 10000375941)) (node (lf 417827) (lf 15033720928) (lf 417827) (lf 417827)) (node (lf 125907571875973) (lf 7896071241543333707806) (lf 125907571875973) (lf 125907571875973)) (node (lf 15906676933) (lf 2056280) (lf 15906676933) (lf 15906676933))) (node (node (lf 13624270987) (lf 3383707) (lf 17181474884) (lf 13624270987)) (node (lf 97318390292621) (lf 94567664025616) (lf 97318390292621) (lf 97318390292621)) (node (lf 14966988999) (lf 98967589650476) (lf 14966988999) (lf 14966988999)) (node (lf 17114718383) (lf 1130512371275055172) (lf 17114718383) (lf 17114718383))) (node (node (lf 114910844559501) (lf 900827138327379996) (lf 1153029267886997542) (lf 114910844559501)) (node (lf 31339638464533) (lf 6641611576436974796824) (lf 31339638464533) (lf 31339638464533)) (node (lf 103367511432038939215151126) (lf 8265105214304626065460) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 208914994790492) (lf 738665109437841416) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 14429659287) (lf 1008913530458210348) (lf 1153035866970128452) (lf 14429659287)) (node (lf 532541) (lf 8264925057125391384604) (lf 532541) (lf 532541)) (node (lf 17114603743) (lf 10403020812) (lf 17114603743) (lf 17114603743)) (node (lf 3391773) (lf 1153051256375050252) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4764917767) (lf 3539291) (lf 11006574628) (lf 4764917767)) (node (lf 810742502000967812) (lf 1144031961552699459) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 15503909063) (lf 9371909846634584522782) (lf 15503909063) (lf 15503909063)) (node (lf 16040927463) (lf 90170355810340) (lf 16040927463) (lf 16040927463))) (node (node (lf 95118293082253) (lf 954842291477176336) (lf 15972810840) (lf 95118293082253)) (node (lf 8707709976289488437388) (lf 7379562399781945344016) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 6510223433) (lf 116559775957036) (lf 6510223433) (lf 6510223433)) (node (lf 16443662547) (lf 1071965573368102982) (lf 16443662547) (lf 16443662547))) (node (node (lf 7748434236364146507923) (lf 810734798842003486) (lf 1062957276011003972) (lf 7748434236364146507923)) (node (lf 1098981675319574676) (lf 109961363914776) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 53332287332425) (lf 9371909865326282195008) (lf 53332287332425) (lf 53332287332425)) (node (lf 9445881521099197104318) (lf 1062924286098341896) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 31337759285257) (lf 12080144436) (lf 1062963868517204048) (lf 31337759285257)) (node (lf 4362592287) (lf 7896107269240841109532) (lf 4362592287) (lf 4362592287)) (node (lf 141302345490641) (lf 1071941932995690510) (lf 141302345490641) (lf 141302345490641)) (node (lf 3227943) (lf 7674593210272011567118) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1204357) (lf 3277113) (lf 114359142055956) (lf 1204357)) (node (lf 1269899) (lf 954870336271843392) (lf 1269899) (lf 1269899)) (node (lf 175926223028280) (lf 963857187447570462) (lf 175926223028280) (lf 175926223028280)) (node (lf 1876163) (lf 10403102742) (lf 1876163) (lf 1876163))) (node (node (lf 40134926016521) (lf 3285391) (lf 13154779204) (lf 40134926016521)) (node (lf 57728185999399) (lf 6420169578360718196752) (lf 57728185999399) (lf 57728185999399)) (node (lf 57730333810761) (lf 900825483422728232) (lf 57730333810761) (lf 57730333810761)) (node (lf 16040960235) (lf 1130531060959739942) (lf 16040960235) (lf 16040960235))) (node (node (lf 9731956871) (lf 878307490654584856) (lf 96768029556772) (lf 9731956871)) (node (lf 8781442908838841073806) (lf 6641530511643681980440) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 48933972369429) (lf 8265042160611307880494) (lf 48933972369429) (lf 48933972369429)) (node (lf 13798732086116386390102) (lf 1130537662861443182) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 99516071190661) (lf 98959536488483) (lf 1108013063494090856) (lf 99516071190661)) (node (lf 1405154423310975000) (lf 86871887822876) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 2056415) (lf 9371954912317672259668) (lf 2056415) (lf 2056415)) (node (lf 3482023) (lf 1153049057083326472) (lf 3482023) (lf 3482023)))) (node (node (node (lf 2483101701) (lf 3293509) (lf 108861718052886) (lf 2483101701)) (node (lf 10551960982613777399830) (lf 963880284506996808) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1630403) (lf 8264925058224903012382) (lf 1630403) (lf 1630403)) (node (lf 7047258149) (lf 1441947) (lf 7047258149) (lf 7047258149))) (node (node (lf 900799099506311300) (lf 3342711) (lf 15972810808) (lf 900799099506311300)) (node (lf 15772000427) (lf 774698303698042896) (lf 15772000427) (lf 15772000427)) (node (lf 1044949476249747652) (lf 1144030862041055272) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1957999) (lf 138001997414456) (lf 1957999) (lf 1957999))) (node (node (lf 44531361882121) (lf 878288799225069596) (lf 1153049058962374692) (lf 44531361882121)) (node (lf 1482931) (lf 864774695634141208) (lf 1482931) (lf 1482931)) (node (lf 1098999269653364884) (lf 109963242962996) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 17249001717) (lf 91268592222216) (lf 17249001717) (lf 17249001717))) (node (node (lf 47830836371475) (lf 864785690750451747) (lf 135247849783352) (lf 47830836371475)) (node (lf 1564827) (lf 6641602571436743295004) (lf 1564827) (lf 1564827)) (node (lf 15101304989) (lf 1130512367248523272) (lf 15101304989) (lf 15101304989)) (node (lf 3490065) (lf 129751768203276) (lf 3490065) (lf 3490065)))) (node (node (node (lf 13221666949) (lf 3424597) (lf 1153029266813255702) (lf 13221666949)) (node (lf 1466531) (lf 17046986878) (lf 1466531) (lf 1466531)) (node (lf 1026930679425286276) (lf 7822320294045380313118) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15369543845) (lf 16846258284) (lf 15369543845) (lf 15369543845))) (node (node (lf 24740957888523) (lf 3539327) (lf 129755660517446) (lf 24740957888523)) (node (lf 97318390243469) (lf 6641611572038928285712) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040681671) (lf 9371756731943835041836) (lf 16040681671) (lf 16040681671)) (node (lf 7449944145) (lf 1044942876092203076) (lf 7449944145) (lf 7449944145))) (node (node (lf 7674638247921714299016) (lf 954852741669879836) (lf 1153049059096592422) (lf 7674638247921714299016)) (node (lf 93089501971846011145191444) (lf 7822203197156533583896) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1108007568553951430) (lf 7822320312737077985344) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1711431637323710524) (lf 792724803009429512) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 10671546503) (lf 11677319203) (lf 1153051260133146692) (lf 10671546503)) (node (lf 4094009373) (lf 98966515908636) (lf 4094009373) (lf 4094009373)) (node (lf 14967038111) (lf 1130512367516958732) (lf 14967038111) (lf 14967038111)) (node (lf 3522845) (lf 11812323342) (lf 3522845) (lf 3522845)))) (node (node (node (lf 11208302727) (lf 3440993) (lf 134151425392676) (lf 11208302727)) (node (lf 8412526040113556504708) (lf 5756068777307456864272) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 44535120453701) (lf 963864884028997672) (lf 44535120453701) (lf 44535120453701)) (node (lf 16577847527) (lf 1130512369127571492) (lf 16577847527) (lf 16577847527))) (node (node (lf 774698310208405636) (lf 963849490866397200) (lf 129757942218856) (lf 774698310208405636)) (node (lf 11142328850567594852390) (lf 9371810759746200797200) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 15101206729) (lf 7896161321232462676012) (lf 15101206729) (lf 15101206729)) (node (lf 7852679253) (lf 138002668650576) (lf 7852679253) (lf 7852679253))) (node (node (lf 29139004497941) (lf 900806791725080606) (lf 108863463030854) (lf 29139004497941)) (node (lf 12013854871) (lf 9371846792941266337816) (lf 12013854871) (lf 12013854871)) (node (lf 12691792317210438565960) (lf 123158724870216) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 141304358772929) (lf 882780299661443080) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 10330428896601853558792) (lf 963869287243235380) (lf 1153055658985029712) (lf 10330428896601853558792)) (node (lf 8523341855) (lf 117658213859356) (lf 8523341855) (lf 8523341855)) (node (lf 140752589668572) (lf 16845537300) (lf 140752589668572) (lf 140752589668572)) (node (lf 3457321) (lf 936826793187803150) (lf 3457321) (lf 3457321)))))) (node (node (node (node (node (lf 155653) (lf 3375405) (lf 936826793724870670) (lf 155653)) (node (lf 84122707067016) (lf 1144013269854748707) (lf 1153055660864077932) (lf 84122707067016)) (node (lf 1564847) (lf 9371900838335818137628) (lf 1564847) (lf 1564847)) (node (lf 827459) (lf 85222083723284) (lf 827459) (lf 827459))) (node (node (lf 11208417415) (lf 3162467) (lf 107763280150566) (lf 11208417415)) (node (lf 88859811084653856798556166) (lf 6641512492847125954576) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 57729796874311) (lf 11677319208) (lf 57729796874311) (lf 57729796874311)) (node (lf 15503777959) (lf 1071946881670430756) (lf 15503777959) (lf 15503777959))) (node (node (lf 17043571204107) (lf 1144003925214478352) (lf 135255768875116) (lf 17043571204107)) (node (lf 131403519221931) (lf 9371846788543219826704) (lf 131403519221931) (lf 131403519221931)) (node (lf 1728595) (lf 9371954890327439704108) (lf 1728595) (lf 1728595)) (node (lf 13724904574675183108148) (lf 138004547862616) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 46732801187861) (lf 963859941058854942) (lf 1044949474571255888) (lf 46732801187861)) (node (lf 16577257623) (lf 7896161310237346398232) (lf 16577257623) (lf 16577257623)) (node (lf 761883) (lf 8265105225299742343240) (lf 761883) (lf 761883)) (node (lf 3195139) (lf 891787498916200456) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1335431) (lf 3350935) (lf 135249863294996) (lf 1335431)) (node (lf 85837127663780156267462668) (lf 1144019869408149568) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1153027620231151792) (lf 7084324430306089467934) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1892515) (lf 1130511268676403222) (lf 1892515) (lf 1892515))) (node (node (lf 79791760605869320014209030) (lf 3178869) (lf 15839133804) (lf 79791760605869320014209030)) (node (lf 57728185999369) (lf 8264843985735028801552) (lf 57728185999369) (lf 57728185999369)) (node (lf 99135754527527676485877768) (lf 13422362664) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1941613) (lf 16845766712) (lf 1941613) (lf 1941613))) (node (node (lf 10671480971) (lf 10201096216) (lf 140748494667812) (lf 10671480971)) (node (lf 97318524526737) (lf 8264843990133075312664) (lf 97318524526737) (lf 97318524526737)) (node (lf 64327135043605) (lf 139649654702126) (lf 64327135043605) (lf 64327135043605)) (node (lf 17114783987) (lf 76974940848136) (lf 17114783987) (lf 17114783987))) (node (node (lf 117110136348821) (lf 1597480) (lf 1062957271447273528) (lf 117110136348821)) (node (lf 516139) (lf 774704900767809564) (lf 516139) (lf 516139)) (node (lf 2056395) (lf 1130485978969063432) (lf 2056395) (lf 2056395)) (node (lf 3260681) (lf 81373255860236) (lf 3260681) (lf 3260681)))) (node (node (node (lf 2483200005) (lf 3260743) (lf 130851950936086) (lf 2483200005)) (node (lf 999886538786652302) (lf 14227767331) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 11953940565910847266882) (lf 7822230222052832739358) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 7852564517) (lf 16845930564) (lf 7852564517) (lf 7852564517))) (node (node (lf 1006739467) (lf 3391869) (lf 114362363281476) (lf 1006739467)) (node (lf 59926403915789) (lf 954842291477217296) (lf 59926403915789) (lf 59926403915789)) (node (lf 1663051) (lf 7379481350381815316524) (lf 1663051) (lf 1663051)) (node (lf 13503584176538450182190) (lf 138004279394360) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 97316511015053) (lf 878297595318222876) (lf 1062946280223637542) (lf 97316511015053)) (node (lf 16308920467) (lf 6420241640352802766872) (lf 16308920467) (lf 16308920467)) (node (lf 65426915254343) (lf 116560312827956) (lf 65426915254343) (lf 65426915254343)) (node (lf 17181884660) (lf 114358336749576) (lf 17181884660) (lf 17181884660))) (node (node (lf 10268893331) (lf 13087637548) (lf 7674737355146901635140) (lf 10268893331)) (node (lf 2056363) (lf 7895981168451274506268) (lf 2056363) (lf 2056363)) (node (lf 8523620447) (lf 1130533257969762312) (lf 8523620447) (lf 8523620447)) (node (lf 3162391) (lf 936845488912203788) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1543577607) (lf 3211609) (lf 1153051257046138902) (lf 1543577607)) (node (lf 88255274378863047984037892) (lf 1008922877850550356) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12027664485213765386246) (lf 117658348077086) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 7047274535) (lf 16846340214) (lf 7047274535) (lf 7047274535))) (node (node (lf 9887580933094851559428) (lf 89619861667856) (lf 127557308317776) (lf 9887580933094851559428)) (node (lf 130303739076749) (lf 9371729694952907980816) (lf 130303739076749) (lf 130303739076749)) (node (lf 1071978771065159878) (lf 8265006130714777223212) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 202317388120144) (lf 1130537660042870852) (lf 202317388120144) (lf 202317388120144))) (node (node (lf 1543675923) (lf 1144003926019784732) (lf 127555160834104) (lf 1543675923)) (node (lf 99517816152213) (lf 8264952076524132401176) (lf 99517816152213) (lf 99517816152213)) (node (lf 9076798001593970114710) (lf 117660629778496) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1720444884026638398) (lf 96766150508552) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 1253401) (lf 963865983540813870) (lf 8707800060372300988486) (lf 1253401)) (node (lf 12953559197) (lf 105563585773596) (lf 12953559197) (lf 12953559197)) (node (lf 53332690018385) (lf 1130537656284774412) (lf 53332690018385) (lf 53332690018385)) (node (lf 3522847) (lf 127552879132686) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 548871) (lf 3408175) (lf 1107963581578280974) (lf 548871)) (node (lf 10268885128) (lf 12885426211) (lf 10268885128) (lf 10268885128)) (node (lf 17114325167) (lf 774706000279437342) (lf 17114325167) (lf 17114325167)) (node (lf 876611) (lf 137998642118676) (lf 876611) (lf 876611))) (node (node (lf 1122313) (lf 3309923) (lf 127554489745446) (lf 1122313)) (node (lf 15503581351) (lf 7822104113566684741648) (lf 15503581351) (lf 15503581351)) (node (lf 57729259986953) (lf 864790088797028392) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638257865) (lf 138000521805862) (lf 15638257865) (lf 15638257865))) (node (node (lf 25840603750407) (lf 711652308504789016) (lf 135256305746036) (lf 25840603750407)) (node (lf 131404458762415) (lf 139647641436176) (lf 131404458762415) (lf 131404458762415)) (node (lf 16309199059) (lf 105564793733166) (lf 16309199059) (lf 16309199059)) (node (lf 16443547861) (lf 138005219033176) (lf 16443547861) (lf 16443547861))) (node (node (lf 117108257235091) (lf 1144003926154002462) (lf 129754184122456) (lf 117108257235091)) (node (lf 135251876954262) (lf 9371954879332323426328) (lf 135251876954262) (lf 135251876954262)) (node (lf 1827037) (lf 123159530176596) (lf 1827037) (lf 1827037)) (node (lf 3285391) (lf 936823495189987336) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1597579) (lf 3506497) (lf 936830092259754004) (lf 1597579)) (node (lf 990878240020267148) (lf 13422362691) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 140750441906352) (lf 8264916051025648255006) (lf 140750441906352) (lf 140750441906352)) (node (lf 1990851) (lf 1130534358420930582) (lf 1990851) (lf 1990851))) (node (node (lf 110511187370119) (lf 3309941) (lf 2097328) (lf 110511187370119)) (node (lf 10920940896786378424328) (lf 6641539514444890226704) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 128107132035271) (lf 1144024264971190312) (lf 128107132035271) (lf 128107132035271)) (node (lf 7315693613) (lf 16845766744) (lf 7315693613) (lf 7315693613))) (node (node (lf 11745222791) (lf 954870333587488792) (lf 8707745998485074772004) (lf 11745222791)) (node (lf 105564995961004) (lf 86871619387416) (lf 105564995961004) (lf 105564995961004)) (node (lf 134704470319301) (lf 9371909855430677545006) (lf 134704470319301) (lf 134704470319301)) (node (lf 17114783959) (lf 81372987424776) (lf 17114783959) (lf 17114783959))) (node (node (lf 7822230220957885309074) (lf 123158389325864) (lf 1107994367903711288) (lf 7822230220957885309074)) (node (lf 1564861) (lf 900805692213231644) (lf 1564861) (lf 1564861)) (node (lf 6510321749) (lf 1130493675550572552) (lf 6510321749) (lf 6510321749)) (node (lf 3195149) (lf 91268860657676) (lf 3195149) (lf 3195149)))) (node (node (node (lf 10000343173) (lf 3457353) (lf 96767090032662) (lf 10000343173)) (node (lf 303139) (lf 14362001443) (lf 303139) (lf 303139)) (node (lf 11953940565910645915652) (lf 7379562407478526738462) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15638241477) (lf 16846028880) (lf 15638241477) (lf 15638241477))) (node (node (lf 9597722763) (lf 3506557) (lf 130855037943876) (lf 9597722763)) (node (lf 11068532865973856059404) (lf 6641602564839673528336) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 15772246155) (lf 8264925065921484406828) (lf 15772246155) (lf 15772246155)) (node (lf 17114718439) (lf 138005084799032) (lf 17114718439) (lf 17114718439))) (node (node (lf 114910844559503) (lf 864776894858919964) (lf 1062940778772758566) (lf 114910844559503)) (node (lf 29140480991253) (lf 7822194189957278826520) (lf 29140480991253) (lf 29140480991253)) (node (lf 65426780905495) (lf 7896161325630509187124) (lf 65426780905495) (lf 65426780905495)) (node (lf 2089211) (lf 135249057988616) (lf 2089211) (lf 2089211))) (node (node (lf 118208171548823) (lf 963864884029186092) (lf 936856480538820676) (lf 118208171548823)) (node (lf 4362575925) (lf 95667980976156) (lf 4362575925) (lf 4362575925)) (node (lf 8523603999) (lf 140747891343368) (lf 8523603999) (lf 8523603999)) (node (lf 3408153) (lf 1153029266142167052) (lf 3408153) (lf 3408153)))) (node (node (node (lf 2617368583) (lf 3391835) (lf 107763145932836) (lf 2617368583)) (node (lf 125906229502117) (lf 1144030866671910996) (lf 125906229502117) (lf 125906229502117)) (node (lf 14430052551) (lf 8265096195010743402526) (lf 14430052551) (lf 14430052551)) (node (lf 7986798663) (lf 747687708499165220) (lf 7986798663) (lf 7986798663))) (node (node (lf 95118293049483) (lf 10939924496) (lf 17181573200) (lf 95118293049483)) (node (lf 8707655931444491223180) (lf 7822230214356251344912) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1071978771065127054) (lf 7896107278036934131756) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 7986896947) (lf 1044943975603830854) (lf 7986896947) (lf 7986896947))) (node (node (lf 12013707411) (lf 774708756708950046) (lf 936856486444400708) (lf 12013707411)) (node (lf 134702322458773) (lf 7896071238244798824472) (lf 134702322458773) (lf 134702322458773)) (node (lf 53332287348809) (lf 8265096213702441074752) (lf 53332287348809) (lf 53332287348809)) (node (lf 9445881521099734106334) (lf 140749300629512) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 31337759301641) (lf 878307492533633076) (lf 1153051260267364422) (lf 31337759301641)) (node (lf 864795044384964764) (lf 9371810766343270563868) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 1585320401457348688) (lf 85221681070094) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3326245) (lf 17181032462) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522869) (lf 9932570644) (lf 77978150488493595035746308)) (node (lf 1286299) (lf 954868679756480547) (lf 1286299) (lf 1286299)) (node (lf 1441187619047702584) (lf 900806791724859422) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1892581) (lf 1130534358286712852) (lf 1892581) (lf 1892581))) (node (node (lf 22541129293829) (lf 3260777) (lf 135251071254566) (lf 22541129293829)) (node (lf 22542605918217) (lf 5829873768000938803216) (lf 22542605918217) (lf 22542605918217)) (node (lf 57730333745221) (lf 963869282075574312) (lf 57730333745221) (lf 57730333745221)) (node (lf 7315742795) (lf 1130512369261789222) (lf 7315742795) (lf 7315742795))) (node (node (lf 9731956875) (lf 810731500307120152) (lf 8560036937906308562980) (lf 9731956875)) (node (lf 131403384938639) (lf 702645107438092312) (lf 131403384938639) (lf 131403384938639)) (node (lf 16309182611) (lf 9371810776238875213870) (lf 16309182611) (lf 16309182611)) (node (lf 2023543) (lf 1130537662458789992) (lf 2023543) (lf 2023543))) (node (node (lf 86321931657349) (lf 107213926793256) (lf 17181311064) (lf 86321931657349)) (node (lf 35737953542169) (lf 6641539521041959993372) (lf 35737953542169) (lf 35737953542169)) (node (lf 1810587) (lf 139653010145376) (lf 1810587) (lf 1810587)) (node (lf 3350935) (lf 1062924286098604040) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1089541) (lf 3195205) (lf 90170020102166) (lf 1089541)) (node (lf 1302559) (lf 954873085252239432) (lf 1302559) (lf 1302559)) (node (lf 614467) (lf 95668115193886) (lf 614467) (lf 614467)) (node (lf 7315726437) (lf 11141341222) (lf 7315726437) (lf 7315726437))) (node (node (lf 110511187435657) (lf 3252619) (lf 720952) (lf 110511187435657)) (node (lf 90068884478223274941366282) (lf 7822131135164449013776) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 114912455598217) (lf 17046683688) (lf 114912455598217) (lf 114912455598217)) (node (lf 15906717868) (lf 138005219508342) (lf 15906717868) (lf 15906717868))) (node (node (lf 9346855575561) (lf 1008913529116033048) (lf 1044925280483475492) (lf 9346855575561)) (node (lf 105564995944592) (lf 9371657641756916432920) (lf 105564995944592) (lf 105564995944592)) (node (lf 134704470204565) (lf 7896071253637961613364) (lf 134704470204565) (lf 134704470204565)) (node (lf 2023639) (lf 8707538817509052563464) (lf 2023639) (lf 2023639))) (node (node (lf 1237015) (lf 783720896249823267) (lf 1062963868517138488) (lf 1237015)) (node (lf 2056381) (lf 1008892084880736284) (lf 2056381) (lf 2056381)) (node (lf 6241820701) (lf 85221278416904) (lf 6241820701) (lf 6241820701)) (node (lf 3375377) (lf 114358605185036) (lf 3375377) (lf 3375377)))) (node (node (node (lf 11074117765) (lf 3195219) (lf 1062931982679736342) (lf 11074117765)) (node (lf 1351843) (lf 15033172035) (lf 1351843) (lf 1351843)) (node (lf 125908377182341) (lf 8265006123018195828766) (lf 125908377182341) (lf 125908377182341)) (node (lf 15906676901) (lf 15570526312) (lf 15906676901) (lf 15906676901))) (node (node (lf 7453250302387237781643) (lf 3408255) (lf 114362497499206) (lf 7453250302387237781643)) (node (lf 95119232770189) (lf 7822194185559232315408) (lf 95119232770189) (lf 95119232770189)) (node (lf 16040730823) (lf 7822230229749414133804) (lf 16040730823) (lf 16040730823)) (node (lf 1144045712696983726) (lf 1130517868833275972) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 114910844559497) (lf 10940022812) (lf 8707800042780114944038) (lf 114910844559497)) (node (lf 64325255864357) (lf 7084333434206809341976) (lf 64325255864357) (lf 64325255864357)) (node (lf 135804116164807) (lf 9371909858729212428340) (lf 135804116164807) (lf 135804116164807)) (node (lf 208914994790460) (lf 8560027915313891016712) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 10671546515) (lf 810743601377476654) (lf 1044942872669519940) (lf 10671546515)) (node (lf 4094074925) (lf 9371729701549977747484) (lf 4094074925) (lf 4094074925)) (node (lf 15101321375) (lf 16845471756) (lf 15101321375) (lf 15101321375)) (node (lf 3440925) (lf 82472901722126) (lf 3440925) (lf 3440925)))) (node (node (node (lf 4765048839) (lf 3318163) (lf 127554355527716) (lf 4765048839)) (node (lf 1026919682631049378) (lf 1144031966183538774) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 14430036103) (lf 9371954882630858309662) (lf 14430036103) (lf 14430036103)) (node (lf 16577798375) (lf 137999715598372) (lf 16577798375) (lf 16577798375))) (node (node (lf 95118293049477) (lf 954842291477438480) (lf 16375513176) (lf 95118293049477)) (node (lf 1433647) (lf 105562780467216) (lf 1433647) (lf 1433647)) (node (lf 53331750363153) (lf 117659287601196) (lf 53331750363153) (lf 53331750363153)) (node (lf 16443662515) (lf 1130534361642156102) (lf 16443662515) (lf 16443662515))) (node (node (lf 1220629) (lf 864780749256523806) (lf 1071964475265761348) (lf 1220629)) (node (lf 1098977826827436180) (lf 7822320290746845429784) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 53332287332377) (lf 9371954901322555981888) (lf 53332287332377) (lf 53332287332377)) (node (lf 9408965512754617893054) (lf 140746615619592) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 48929945329673) (lf 13087703092) (lf 140751447720016) (lf 48929945329673)) (node (lf 8523358271) (lf 8265042150715703230492) (lf 8523358271) (lf 8523358271)) (node (lf 141302345474257) (lf 1130534357884059662) (lf 141302345474257) (lf 141302345474257)) (node (lf 3260711) (lf 747675609374965774) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1335429) (lf 3359035) (lf 9932832788) (lf 1335429)) (node (lf 1286173) (lf 963875879145463872) (lf 1286173) (lf 1286173)) (node (lf 175926223011896) (lf 1008893184392364062) (lf 175926223011896) (lf 175926223011896)) (node (lf 1876131) (lf 16845553686) (lf 1876131) (lf 1876131))) (node (node (lf 40134926082057) (lf 3375473) (lf 13288996934) (lf 40134926082057)) (node (lf 57727112241161) (lf 6641530507245635469328) (lf 57727112241161) (lf 57727112241161)) (node (lf 48933703852041) (lf 12885426216) (lf 48933703852041) (lf 48933703852041)) (node (lf 15906726091) (lf 1130533259983028262) (lf 15906726091) (lf 15906726091))) (node (node (lf 96217938927759) (lf 900803493190197272) (lf 96768029818916) (lf 96217938927759)) (node (lf 8781505959783715651726) (lf 7084252369413516525592) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 64327135158293) (lf 9371846805035894243374) (lf 64327135158293) (lf 64327135158293)) (node (lf 1684415537856004198) (lf 1108016360619688046) (lf 1684415537856004198) (lf 1684415537856004198))) (node (node (lf 117108257235077) (lf 98966985670696) (lf 140753059053672) (lf 117108257235077)) (node (lf 1405158271937216536) (lf 7822131141761518780444) (lf 1405158271937216536) (lf 1405158271937216536)) (node (lf 1826971) (lf 9371954913417183887446) (lf 1826971) (lf 1826971)) (node (lf 3514795) (lf 1153051256106614792) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4630585349) (lf 3342661) (lf 114359276273686) (lf 4630585349)) (node (lf 10551960982613777399822) (lf 1008916280780783688) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1663171) (lf 9371729702649489375262) (lf 1663171) (lf 1663171)) (node (lf 7852630117) (lf 2056368) (lf 7852630117) (lf 7852630117))) (node (node (lf 900803497552822404) (lf 3449251) (lf 16375513144) (lf 900803497552822404)) (node (lf 11745452171) (lf 783705503087001616) (lf 11745452171) (lf 11745452171)) (node (lf 936859236700815496) (lf 1008923970718318632) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 8523735147) (lf 138002668585016) (lf 8523735147) (lf 8523735147))) (node (node (lf 1225023080250851340) (lf 89620666974236) (lf 9003074047650059616292) (lf 1225023080250851340)) (node (lf 12148170899) (lf 900803493189976088) (lf 12148170899) (lf 12148170899)) (node (lf 1098995421161226388) (lf 7822320306140008218676) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16577896681) (lf 11812274184) (lf 16577896681) (lf 16577896681))) (node (node (lf 47830836371463) (lf 864785697394393132) (lf 17180590136) (lf 47830836371463)) (node (lf 2056383) (lf 7084324429206577840156) (lf 2056383) (lf 2056383)) (node (lf 14832803997) (lf 1130517864806744072) (lf 14832803997) (lf 14832803997)) (node (lf 3522833) (lf 134149814779916) (lf 3522833) (lf 3522833)))) (node (node (node (lf 13221798021) (lf 3539285) (lf 891795195497594902) (lf 13221798021)) (node (lf 1351717) (lf 17046683715) (lf 1351717) (lf 1351717)) (node (lf 8412670170696942895236) (lf 7896107270340352737310) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1892455) (lf 15973179502) (lf 1892455) (lf 1892455))) (node (node (lf 15944059559941) (lf 1597475) (lf 134153707094086) (lf 15944059559941)) (node (lf 130304007577765) (lf 7084333429808762830864) (lf 130304007577765) (lf 130304007577765)) (node (lf 13624729743) (lf 7379562415175108132908) (lf 13624729743) (lf 13624729743)) (node (lf 7315726417) (lf 1130531062973005892) (lf 7315726417) (lf 7315726417))) (node (node (lf 936845489248256140) (lf 954848888547205148) (lf 1153051258119880742) (lf 936845489248256140)) (node (lf 93091568025198314593337380) (lf 9371729699350954491928) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 999917328870719638) (lf 7896107289032050409536) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2089087) (lf 747672308692598792) (lf 2089087) (lf 2089087))) (node (node (lf 118208171532423) (lf 11678277678) (lf 1153052359644790852) (lf 118208171532423)) (node (lf 499757) (lf 7822230220953321111580) (lf 499757) (lf 499757)) (node (lf 2089183) (lf 85221547114508) (lf 2089183) (lf 2089183)) (node (lf 3359007) (lf 9529917454) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13355786375) (lf 3473761) (lf 135250937036836) (lf 13355786375)) (node (lf 1368103) (lf 5829855753602429288464) (lf 1368103) (lf 1368103)) (node (lf 48933166964805) (lf 1008900880973791272) (lf 48933166964805) (lf 48933166964805)) (node (lf 16040911047) (lf 137999715860516) (lf 16040911047) (lf 16040911047))) (node (node (lf 774704907479523466) (lf 963877532305375248) (lf 130857453863016) (lf 774704907479523466)) (node (lf 11142328842320922066958) (lf 109960827043856) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 14027399313) (lf 8265096202707324796972) (lf 14027399313) (lf 14027399313)) (node (lf 7852679221) (lf 1130533262801600592) (lf 7852679221) (lf 7852679221))) (node (node (lf 46731190542357) (lf 10940039198) (lf 1044943977013116998) (lf 46731190542357)) (node (lf 16577355943) (lf 116558433779736) (lf 16577355943) (lf 16577355943)) (node (lf 12691760790363645214744) (lf 139651399532616) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 17248821441) (lf 8560172030501967134728) (lf 17248821441) (lf 17248821441))) (node (node (lf 10330573011789929414664) (lf 963869282075697204) (lf 140753326932056) (lf 10330573011789929414664)) (node (lf 1581247) (lf 123155772080156) (lf 1581247) (lf 1581247)) (node (lf 1153045214564942032) (lf 1130493676355878932) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3162411) (lf 78071231610894) (lf 3162411) (lf 3162411)))))) (node (node (node (node (node (lf 548869) (lf 3391789) (lf 9002947934765865107470) (lf 548869)) (node (lf 84122707067016) (lf 1144013272338382900) (lf 1153055660998295662) (lf 84122707067016)) (node (lf 1564831) (lf 8265105201110486532124) (lf 1564831) (lf 1564831)) (node (lf 827427) (lf 137998641856532) (lf 827427) (lf 827427))) (node (node (lf 13355901063) (lf 3195235) (lf 108862791794726) (lf 13355901063)) (node (lf 10847144904496058220550) (lf 7084234350616960499728) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 44535120453641) (lf 954858784151683112) (lf 44535120453641) (lf 44535120453641)) (node (lf 1908841) (lf 1130534359360454692) (lf 1908841) (lf 1908841))) (node (node (lf 17043571204103) (lf 1144021517400522768) (lf 17181802604) (lf 17043571204103)) (node (lf 105015240155303) (lf 116557896908816) (lf 105015240155303) (lf 105015240155303)) (node (lf 5839167571) (lf 98967723868206) (lf 5839167571) (lf 5839167571)) (node (lf 16443662549) (lf 130852286480472) (lf 16443662549) (lf 16443662549))) (node (node (lf 83418980840614172431630340) (lf 963857187447791646) (lf 1062963873080770640) (lf 83418980840614172431630340)) (node (lf 104465551376534) (lf 8265096191712208519192) (lf 104465551376534) (lf 104465551376534)) (node (lf 778323) (lf 9371909869724328706120) (lf 778323) (lf 778323)) (node (lf 3219847) (lf 8560181037701221892104) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1597575) (lf 3375425) (lf 17181081620) (lf 1597575)) (node (lf 103914386137229) (lf 1144019866924638272) (lf 103914386137229) (lf 103914386137229)) (node (lf 140750441922748) (lf 7379472335485979164702) (lf 140750441922748) (lf 140750441922748)) (node (lf 1990891) (lf 137998776336406) (lf 1990891) (lf 1990891))) (node (node (lf 79791760605869320014209028) (lf 3195253) (lf 15973351534) (lf 79791760605869320014209028)) (node (lf 10920724715757726105608) (lf 9371648630159615164432) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 114912455614661) (lf 954873077803057192) (lf 114912455614661) (lf 114912455614661)) (node (lf 893035) (lf 138001864065092) (lf 893035) (lf 893035))) (node (node (lf 11745222795) (lf 13087473688) (lf 7305793448880598712356) (lf 11745222795)) (node (lf 106114751783057) (lf 711652306692849688) (lf 106114751783057) (lf 106114751783057)) (node (lf 102762974726248130400632900) (lf 7896161322331974303790) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16577880279) (lf 792710509358055432) (lf 16577880279) (lf 16577880279))) (node (node (lf 117110136283269) (lf 116561319460904) (lf 140750642249784) (lf 117110136283269)) (node (lf 516123) (lf 783712100156768284) (lf 516123) (lf 516123)) (node (lf 1663131) (lf 10402988040) (lf 1663131) (lf 1663131)) (node (lf 3293449) (lf 8707529812508821061644) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4630683653) (lf 3293511) (lf 134150485868566) (lf 4630683653)) (node (lf 999903581552459926) (lf 14228414548) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 11953868501719538221060) (lf 7896017198347805163550) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 6778560549) (lf 13288128539) (lf 6778560549) (lf 6778560549))) (node (node (lf 2885787659) (lf 3416479) (lf 13154058308) (lf 2885787659)) (node (lf 11068316684945203691532) (lf 1008885487810969616) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 1486246156182241290) (lf 95669054717996) (lf 1486246156182241290) (lf 1486246156182241290)) (node (lf 17114718443) (lf 138004547862584) (lf 17114718443) (lf 17114718443))) (node (node (lf 114908697059469) (lf 810737553593761820) (lf 1098975077242667046) (lf 114908697059469)) (node (lf 1482805) (lf 6641602569237720039448) (lf 1482805) (lf 1482805)) (node (lf 48934106488855) (lf 117659824472116) (lf 48934106488855) (lf 48934106488855)) (node (lf 16510779624) (lf 9127526408) (lf 16510779624) (lf 16510779624))) (node (node (lf 118207768879251) (lf 954857684640038947) (lf 891820484265033796) (lf 118207768879251)) (node (lf 2056347) (lf 8264916049926136627228) (lf 2056347) (lf 2056347)) (node (lf 6510338079) (lf 1130534357481406472) (lf 6510338079) (lf 6510338079)) (node (lf 3277079) (lf 96766419206156) (lf 3277079) (lf 3277079)))) (node (node (node (lf 2617319431) (lf 3277145) (lf 91270471270436) (lf 2617319431)) (node (lf 88255274414891845003001860) (lf 1144030862041055267) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12027736542807803314182) (lf 123155906297886) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7986864231) (lf 2097179) (lf 7986864231) (lf 7986864231))) (node (node (lf 9887652990688889487364) (lf 810737552788455440) (lf 129756331606096) (lf 9887652990688889487364)) (node (lf 130304812884109) (lf 7084360451406527102992) (lf 130304812884109) (lf 130304812884109)) (node (lf 999913480043151502) (lf 9371810775139363586092) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 7986913395) (lf 140754334285892) (lf 7986913395) (lf 7986913395))) (node (node (lf 3422740499) (lf 1144000075715338268) (lf 129754184122424) (lf 3422740499)) (node (lf 134702322573477) (lf 7379562404179991855128) (lf 134702322573477) (lf 134702322573477)) (node (lf 53332287348821) (lf 123158187999296) (lf 53332287348821) (lf 53332287348821)) (node (lf 14093884494345342271550) (lf 936845488643768328) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 13745439023113) (lf 1008913530592428078) (lf 1044943972181147718) (lf 13745439023113)) (node (lf 12685058221) (lf 7822284264148849655836) (lf 12685058221) (lf 12685058221)) (node (lf 12986944728738600517712) (lf 1130485979371716622) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3178789) (lf 129751902421006) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 548875) (lf 3457327) (lf 82473304375316) (lf 548875)) (node (lf 10268868744) (lf 12886237248) (lf 10268868744) (lf 10268868744)) (node (lf 17114325151) (lf 783713199668396062) (lf 17114325151) (lf 17114325151)) (node (lf 942147) (lf 1130531059751780372) (lf 942147) (lf 942147))) (node (node (lf 13745036271623) (lf 3342691) (lf 129753513033766) (lf 13745036271623)) (node (lf 127005338427527) (lf 7895891089861657165840) (lf 127005338427527) (lf 127005338427527)) (node (lf 48933703852101) (lf 900818886352863272) (lf 48933703852101) (lf 48933703852101)) (node (lf 15638241481) (lf 91269867438118) (lf 15638241481) (lf 15638241481))) (node (node (lf 9961448974183116652550) (lf 89620398538776) (lf 17181868148) (lf 9961448974183116652550)) (node (lf 131403519221903) (lf 8265096187314162008080) (lf 131403519221903) (lf 131403519221903)) (node (lf 14295916691) (lf 7822284274044454305838) (lf 14295916691) (lf 14295916691)) (node (lf 16443547829) (lf 17181925464) (lf 16443547829) (lf 16443547829))) (node (node (lf 99516339626131) (lf 1144001175226966046) (lf 130853695766616) (lf 99516339626131)) (node (lf 135252682260630) (lf 711654505716105244) (lf 135252682260630) (lf 135252682260630)) (node (lf 1810643) (lf 139652204838996) (lf 1810643) (lf 1810643)) (node (lf 3293443) (lf 8560226073697495678984) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1335443) (lf 3522881) (lf 140747421188116) (lf 1335443)) (node (lf 990895282651873428) (lf 13423370312) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1597507) (lf 9371720695450234617886) (lf 1597507) (lf 1597507)) (node (lf 1990819) (lf 1130537656955863062) (lf 1990819) (lf 1990819))) (node (node (lf 84122371432581) (lf 3342709) (lf 13153894456) (lf 84122371432581)) (node (lf 1400875) (lf 7084261372214724771856) (lf 1400875) (lf 1400875)) (node (lf 114912455614601) (lf 14227767336) (lf 114912455614601) (lf 114912455614601)) (node (lf 15906717924) (lf 138004279984232) (lf 15906717924) (lf 15906717924))) (node (node (lf 11745353871) (lf 963853888912908312) (lf 1153029267752779812) (lf 11745353871)) (node (lf 97318457409680) (lf 7822131139562495524888) (lf 97318457409680) (lf 97318457409680)) (node (lf 117112149942421) (lf 9371954891426951331886) (lf 117112149942421) (lf 117112149942421)) (node (lf 2089207) (lf 82472499068936) (lf 2089207) (lf 2089207))) (node (node (lf 7822230218758660702340) (lf 139648916504616) (lf 140750776483896) (lf 7822230218758660702340)) (node (lf 1548467) (lf 10469310492) (lf 1548467) (lf 1548467)) (node (lf 794717) (lf 747682759421771784) (lf 794717) (lf 794717)) (node (lf 3244301) (lf 11812306956) (lf 3244301) (lf 3244301)))) (node (node (node (lf 11074084997) (lf 3244363) (lf 891795194289520662) (lf 11074084997)) (node (lf 319523) (lf 14362001475) (lf 319523) (lf 319523)) (node (lf 125908377215173) (lf 105563719991326) (lf 125908377215173) (lf 125908377215173)) (node (lf 15638241445) (lf 720923) (lf 15638241445) (lf 15638241445))) (node (node (lf 13624254603) (lf 3539325) (lf 134153572876356) (lf 13624254603)) (node (lf 11068532865973856010252) (lf 7084324422609508073488) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 14027415751) (lf 9371729710346070769708) (lf 14027415751) (lf 14027415751)) (node (lf 140203773452463) (lf 138005219033144) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 97316510998665) (lf 878307490923020316) (lf 140748628885542) (lf 97316510998665)) (node (lf 64324987412517) (lf 8264916047727113371672) (lf 64324987412517) (lf 64324987412517)) (node (lf 103367511432038939215151174) (lf 8265096207105371308084) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2056435) (lf 17180983304) (lf 2056435) (lf 2056435))) (node (node (lf 10268893319) (lf 1008900880973791267) (lf 8560226106682844512324) (lf 10268893319)) (node (lf 4362575917) (lf 7822203199355556839452) (lf 4362575917) (lf 4362575917)) (node (lf 15101321431) (lf 140754333794312) (lf 15101321431) (lf 15101321431)) (node (lf 3424537) (lf 1062926485121859596) (lf 3424537) (lf 3424537)))) (node (node (node (lf 4764852231) (lf 3440987) (lf 108862657576996) (lf 4764852231)) (node (lf 125905692565637) (lf 1008923970718318659) (lf 125905692565637) (lf 125905692565637)) (node (lf 13490512007) (lf 9371900839435329765406) (lf 13490512007) (lf 13490512007)) (node (lf 7986798631) (lf 1130494776941264932) (lf 7986798631) (lf 7986798631))) (node (node (lf 86321394720901) (lf 9664225296) (lf 15570108504) (lf 86321394720901)) (node (lf 8707709976289488486540) (lf 8264952072126085890064) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1071978770662473870) (lf 8265042159511796252716) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 7718199347) (lf 1130531063107223622) (lf 7718199347) (lf 7718199347))) (node (node (lf 14161191059) (lf 783715955963707422) (lf 107763951403076) (lf 14161191059)) (node (lf 846776247694688404) (lf 8265006119719660945432) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 53332287348761) (lf 9371900858127027437632) (lf 53332287348761) (lf 53332287348761)) (node (lf 9445881521099734106302) (lf 936823494652919816) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 48929945346057) (lf 900818886352986164) (lf 1153055658313941062) (lf 48929945346057)) (node (lf 1564735) (lf 109961632350236) (lf 1564735) (lf 1564735)) (node (lf 1585320401457315920) (lf 1130512367651176462) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3162407) (lf 6125057700878335901710) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1106053) (lf 3178809) (lf 107762072190996) (lf 1106053)) (node (lf 1302683) (lf 954868685058244672) (lf 1302683) (lf 1302683)) (node (lf 1441187619047702584) (lf 10603528222) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1925349) (lf 1130537656821645332) (lf 1925349) (lf 1925349))) (node (node (lf 22541666230281) (lf 3309929) (lf 17181229094) (lf 22541666230281)) (node (lf 57727112241189) (lf 702640709391581200) (lf 57727112241189) (lf 57727112241189)) (node (lf 48933166948361) (lf 1008905279020367912) (lf 48933166948361) (lf 48933166948361)) (node (lf 7449960523) (lf 137999850078246) (lf 7449960523) (lf 7449960523))) (node (node (lf 87420906365063) (lf 864780748853870616) (lf 8707610890496253411364) (lf 87420906365063)) (node (lf 7010555477762724118670) (lf 6346382606463792283672) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 8929188018558074372242) (lf 109962840309806) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 69826975260759) (lf 1130538761970434152) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 99516339658901) (lf 95668450738216) (lf 1062977067220303976) (lf 99516339658901)) (node (lf 31339638497305) (lf 7084261378811794538524) (lf 31339638497305) (lf 31339638497305)) (node (lf 1827027) (lf 8265105231896812109908) (lf 1827027) (lf 1827027)) (node (lf 3416479) (lf 140746615881736) (lf 3416479) (lf 3416479)))) (node (node (node (lf 872488965) (lf 3227973) (lf 11812388886) (lf 872488965)) (node (lf 10551816850382935736334) (lf 963880277192015907) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 680003) (lf 7822203200455068467230) (lf 680003) (lf 680003)) (node (lf 7852597349) (lf 16845684774) (lf 7852597349) (lf 7852597349))) (node (node (lf 684626317392527492) (lf 3277175) (lf 15570108472) (lf 684626317392527492)) (node (lf 11745468587) (lf 8264852992934283558928) (lf 11745468587) (lf 11745468587)) (node (lf 128106595131529) (lf 963886874261880872) (lf 128106595131529) (lf 128106595131529)) (node (lf 130307833233580) (lf 107762541953080) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 44531361898509) (lf 1143997876692082712) (lf 140748494929956) (lf 44531361898509)) (node (lf 1466419) (lf 783709901133512728) (lf 1466419) (lf 1466419)) (node (lf 1098999269653364932) (lf 8265006135112823734324) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 17114783987) (lf 1153003977105915912) (lf 17114783987) (lf 17114783987))) (node (node (lf 17044108140563) (lf 810742494416699427) (lf 140751447654456) (lf 17044108140563)) (node (lf 1564851) (lf 1144000075715117084) (lf 1564851) (lf 1564851)) (node (lf 761885) (lf 137997836550152) (lf 761885) (lf 761885)) (node (lf 3408145) (lf 9395961868) (lf 3408145) (lf 3408145)))) (node (node (node (lf 13221601413) (lf 3375445) (lf 1107967979624529942) (lf 13221601413)) (node (lf 1368227) (lf 15033983072) (lf 1368227) (lf 1368227)) (node (lf 1026937276696404162) (lf 9371810767442782191646) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 16443547845) (lf 16846225512) (lf 16443547845) (lf 16443547845))) (node (node (lf 1155085) (lf 3473791) (lf 13288276038) (lf 1155085)) (node (lf 130303739125901) (lf 8264916043329066860560) (lf 130303739125901) (lf 130303739125901)) (node (lf 14027382927) (lf 7896017206044386557996) (lf 14027382927) (lf 14027382927)) (node (lf 7449976937) (lf 107762542116932) (lf 7449976937) (lf 7449976937))) (node (node (lf 792713258540826760) (lf 10469531676) (lf 140748629147686) (lf 792713258540826760)) (node (lf 64325255864341) (lf 7379481339386699038744) (lf 64325255864341) (lf 64325255864341)) (node (lf 118211661586583) (lf 9371954894725486215220) (lf 118211661586583) (lf 118211661586583)) (node (lf 208914994659388) (lf 8707601867903835865096) (lf 208914994659388) (lf 208914994659388))) (node (node (lf 118208171532435) (lf 864786796906020910) (lf 1062957271447437380) (lf 118208171532435)) (node (lf 4094074909) (lf 7084360458003596869660) (lf 4094074909) (lf 4094074909)) (node (lf 1827031) (lf 138000521592844) (lf 1827031) (lf 1827031)) (node (lf 3473693) (lf 90169483231246) (lf 3473693) (lf 3473693)))) (node (node (node (lf 9597689991) (lf 3375457) (lf 129753378816036) (lf 9597689991)) (node (lf 1026915284114751620) (lf 1144037459110920227) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8486466154191170060422) (lf 810742494416699432) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15638257863) (lf 1130511269615927332) (lf 15638257863) (lf 15638257863))) (node (node (lf 6346382602072256233604) (lf 954870333050617872) (lf 16509747288) (lf 6346382602072256233604)) (node (lf 61026049810471) (lf 7822284257551779889168) (lf 61026049810471) (lf 61026049810471)) (node (lf 5436416017) (lf 123156845821996) (lf 5436416017) (lf 5436416017)) (node (lf 9224480056519836713138) (lf 1130537660177088582) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 29139004465171) (lf 878307491057238046) (lf 140750643134532) (lf 29139004465171)) (node (lf 9002857884217955877012) (lf 7896107267041817853976) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 48933972287513) (lf 116561655005256) (lf 48933972287513) (lf 48933972287513)) (node (lf 17249067233) (lf 7305793433487435923464) (lf 17249067233) (lf 17249067233))) (node (node (lf 48932092846101) (lf 954862087988478004) (lf 8707908152260916215888) (lf 48932092846101)) (node (lf 4228243487) (lf 9371846795140289593372) (lf 4228243487) (lf 4228243487)) (node (lf 1153045214564942032) (lf 1130485979774369812) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3309863) (lf 936845489046421518) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1597573) (lf 3391803) (lf 127553281785876) (lf 1597573)) (node (lf 10478020865789331144716) (lf 963877535526600768) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 141300197744817) (lf 1144001175226744862) (lf 141300197744817) (lf 141300197744817)) (node (lf 1925351) (lf 1130493676490096662) (lf 1925351) (lf 1925351))) (node (node (lf 79791760533807327459983364) (lf 3408241) (lf 13960085584) (lf 79791760533807327459983364)) (node (lf 31338833158153) (lf 7379400270195359711248) (lf 31338833158153) (lf 31338833158153)) (node (lf 57729796874249) (lf 963875879145439272) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906726059) (lf 1071947981182058534) (lf 15906726059) (lf 15906726059))) (node (node (lf 10671497359) (lf 900827138058944536) (lf 1062946280089419812) (lf 10671497359)) (node (lf 8781505959783715618958) (lf 7379400274593406222360) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 64327403610181) (lf 116559910174766) (lf 64327403610181) (lf 64327403610181)) (node (lf 1684415537856004182) (lf 1130538762373087342) (lf 1684415537856004182) (lf 1684415537856004182))) (node (node (lf 117110136316053) (lf 98960543219752) (lf 1071986465498316908) (lf 117110136316053)) (node (lf 516157) (lf 7895918118056491204636) (lf 516157) (lf 516157)) (node (lf 1728715) (lf 1130480481410842632) (lf 1728715) (lf 1728715)) (node (lf 3547567) (lf 1153055654153191432) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1409392645) (lf 3162439) (lf 10067050518) (lf 1409392645)) (node (lf 86441664369572064459407374) (lf 1144024264971190307) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1728707) (lf 7084360459103108497438) (lf 1728707) (lf 1728707)) (node (lf 7315693637) (lf 1269816) (lf 7315693637) (lf 7315693637))) (node (node (lf 900803498022609030) (lf 3187075) (lf 16509747256) (lf 900803498022609030)) (node (lf 15772016811) (lf 810727101253877776) (lf 15772016811) (lf 15772016811)) (node (lf 1044945627757707400) (lf 1144031961552699432) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 8523735143) (lf 10402594872) (lf 8523735143) (lf 8523735143))) (node (node (lf 1225023080250851336) (lf 107212853018652) (lf 1153051257985663012) (lf 1225023080250851336)) (node (lf 16308936883) (lf 10200875032) (lf 16308936883) (lf 16308936883)) (node (lf 1098999269653250196) (lf 7896107282434980642868) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 17249001705) (lf 9127264264) (lf 17249001705) (lf 17249001705))) (node (node (lf 10256777027746147745798) (lf 11543085091) (lf 1062977062656868408) (lf 10256777027746147745798)) (node (lf 1466539) (lf 7379472334386467536924) (lf 1466539) (lf 1466539)) (node (lf 123160135106716) (lf 137997836812296) (lf 123160135106716) (lf 123160135106716)) (node (lf 3178773) (lf 135249326424076) (lf 3178773) (lf 3178773)))) (node (node (node (lf 7231862348606289805445) (lf 3359063) (lf 936831191771381782) (lf 7231862348606289805445)) (node (lf 29140078370853) (lf 17047249022) (lf 29140078370853) (lf 29140078370853)) (node (lf 1026937276495052932) (lf 8265042151815214858270) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7449944167) (lf 16846274670) (lf 7449944167) (lf 7449944167))) (node (node (lf 24740152582149) (lf 734170311808974864) (lf 135253218738246) (lf 24740152582149)) (node (lf 103915728511117) (lf 95667175669776) (lf 103915728511117) (lf 103915728511117)) (node (lf 16040845511) (lf 105564659515436) (lf 16040845511) (lf 16040845511)) (node (lf 202317522370664) (lf 1130533261996294212) (lf 202317522370664) (lf 202317522370664))) (node (node (lf 936845489248256136) (lf 954870333855924252) (lf 108863462883384) (lf 936845489248256136)) (node (lf 93091568025198314593337364) (lf 7084360455804573614104) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1108007568553951382) (lf 8265042170506912530496) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1720444884563640414) (lf 8560036922513145774088) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 14429708439) (lf 11677491246) (lf 1153055658179723332) (lf 14429708439)) (node (lf 499741) (lf 7896017197248293535772) (lf 499741) (lf 499741)) (node (lf 1826975) (lf 137998105247756) (lf 1826975) (lf 1826975)) (node (lf 3408159) (lf 107761669537806) (lf 3408159) (lf 3408159)))) (node (node (node (lf 10134610055) (lf 3490145) (lf 17181212708) (lf 10134610055)) (node (lf 56628003282983) (lf 684626310882066448) (lf 56628003282983) (lf 56628003282983)) (node (lf 57729259987013) (lf 810743593928343592) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040911015) (lf 1044925283906158628) (lf 16040911015) (lf 16040911015))) (node (node (lf 774704907278172292) (lf 1008885487810928656) (lf 135255500439656) (lf 774704907278172292)) (node (lf 11142328850567594852366) (lf 7822320286348798918672) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 15101206673) (lf 9371900847131911159852) (lf 15101206673) (lf 15101206673)) (node (lf 7852564565) (lf 1130537660848177232) (lf 7852564565) (lf 7852564565))) (node (node (lf 46732801155093) (lf 10603749406) (lf 1062958375522631750) (lf 46732801155093)) (node (lf 16577355927) (lf 117657945423896) (lf 16577355927) (lf 16577355927)) (node (lf 12691792317210438467608) (lf 7896161336625625464904) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 141304291655872) (lf 8707745983091911983112) (lf 141304291655872) (lf 141304291655872))) (node (node (lf 10330573028832560988168) (lf 963877534721294388) (lf 140753461166168) (lf 10330573028832560988168)) (node (lf 12953575599) (lf 139648446742556) (lf 12953575599) (lf 12953575599)) (node (lf 140752589668560) (lf 1130494775867523092) (lf 140752589668560) (lf 140752589668560)) (node (lf 3244331) (lf 882783598196326414) (lf 3244331) (lf 3244331)))))) (node (node (node (node (node (lf 155655) (lf 3457325) (lf 9076734911060837531662) (lf 155655)) (node (lf 10268885140) (lf 1144013269854871604) (lf 10268885140) (lf 10268885140)) (node (lf 2089151) (lf 9371909845535072895004) (lf 2089151) (lf 2089151)) (node (lf 942183) (lf 1130511268542185492) (lf 942183) (lf 942183))) (node (node (lf 13356032135) (lf 3228003) (lf 114360350015526) (lf 13356032135)) (node (lf 10847144907794593103878) (lf 7379382255796850196496) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 57730333745223) (lf 1008901980485435432) (lf 57730333745223) (lf 57730333745223)) (node (lf 7047028777) (lf 1130537657895387172) (lf 7047028777) (lf 7047028777))) (node (node (lf 25840603766799) (lf 734172511369134104) (lf 135255903092846) (lf 25840603766799)) (node (lf 97318524477583) (lf 117657408552976) (lf 97318524477583) (lf 97318524477583)) (node (lf 102158438002440724053245970) (lf 8264952088618760306734) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16443662517) (lf 138004682096728) (lf 16443662517) (lf 16443662517))) (node (node (lf 86321931657363) (lf 963877533244899358) (lf 1071971072335528016) (lf 86321931657363)) (node (lf 135252682358950) (lf 9371900836136794882072) (lf 135252682358950) (lf 135252682358950)) (node (lf 778267) (lf 9371954905720602493000) (lf 778267) (lf 778267)) (node (lf 3227907) (lf 8707754990291166740488) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1204363) (lf 3408193) (lf 96766955814932) (lf 1204363)) (node (lf 121506572181645) (lf 1144021520621748288) (lf 121506572181645) (lf 121506572181645)) (node (lf 1153027620231151792) (lf 94568603549726) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1925315) (lf 1130531059885998102) (lf 1925315) (lf 1925315))) (node (node (lf 84122371432583) (lf 3228021) (lf 16376004724) (lf 84122371432583)) (node (lf 10920940896786378440740) (lf 711647908646338576) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 128106595147973) (lf 963880277192015912) (lf 128106595147973) (lf 128106595147973)) (node (lf 893029) (lf 138001998282822) (lf 893029) (lf 893029))) (node (node (lf 96217938911367) (lf 954852741401444376) (lf 882795692824231972) (lf 96217938911367)) (node (lf 106114751766673) (lf 6420178589958019465240) (lf 106114751766673) (lf 106114751766673)) (node (lf 102762089264516544363790356) (lf 8265096203806836424750) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 2023667) (lf 78074452492296) (lf 2023667) (lf 2023667))) (node (node (lf 6641530511650192507012) (lf 117660831105064) (lf 108857557303352) (lf 6641530511650192507012)) (node (lf 417835) (lf 810733698323644444) (lf 417835) (lf 417835)) (node (lf 9224371956932425629850) (lf 16845438984) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3326217) (lf 8707538819708075819020) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4630814725) (lf 3342663) (lf 135249997512726) (lf 4630814725)) (node (lf 999903581552459918) (lf 14227767363) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 11953940559313576148996) (lf 8264952079822667284510) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15906709733) (lf 13288824902) (lf 15906709733) (lf 15906709733))) (node (node (lf 2885804043) (lf 3441021) (lf 127556503011396) (lf 2885804043)) (node (lf 11068532865973856059428) (lf 1143993478645350416) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 1925323) (lf 7822203208151649861676) (lf 1925323) (lf 1925323)) (node (lf 140203773485231) (lf 130852286480440) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 97316511015049) (lf 878300893853155356) (lf 140749300875302) (lf 97316511015049)) (node (lf 31339638579237) (lf 7379472332187444281368) (lf 31339638579237) (lf 31339638579237)) (node (lf 65426915254295) (lf 123157382692916) (lf 65426915254295) (lf 65426915254295)) (node (lf 17181884648) (lf 127552476479496) (lf 17181884648) (lf 17181884648))) (node (node (lf 87421443301511) (lf 954857689941966892) (lf 8707755023276515573828) (lf 87421443301511)) (node (lf 9224227824150015983770) (lf 9371720694350722990108) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 8523604055) (lf 1130537656016338952) (lf 8523604055) (lf 8523604055)) (node (lf 3293463) (lf 1062946278478807052) (lf 3293463) (lf 3293463)))) (node (node (node (lf 4764803079) (lf 3293529) (lf 11812503588) (lf 4764803079)) (node (lf 88255274414894044026257412) (lf 1144030864524427348) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 98531217821732469624815622) (lf 139648580960286) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7449927751) (lf 2097307) (lf 7449927751) (lf 7449927751))) (node (node (lf 86321394720907) (lf 864780748316999696) (lf 130855843250256) (lf 86321394720907)) (node (lf 6936768500368374268044) (lf 7379508356586416799760) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1071971074081079438) (lf 109962706092076) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 7852679219) (lf 1130517868967493702) (lf 7852679219) (lf 7852679219))) (node (node (lf 5570224147) (lf 1144021518205829148) (lf 17181311032) (lf 5570224147)) (node (lf 103915996881045) (lf 105563317338136) (lf 103915996881045) (lf 103915996881045)) (node (lf 48934106603593) (lf 139650862661696) (lf 48934106603593) (lf 48934106603593)) (node (lf 141304358953199) (lf 1044931879700856840) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 31337759301653) (lf 1144021519413788718) (lf 1062958370959065158) (lf 31337759301653)) (node (lf 12685058205) (lf 7896071240443822080028) (lf 12685058205) (lf 12685058205)) (node (lf 12986944728738600517712) (lf 10403037198) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3195173) (lf 130851414065166) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 286739) (lf 3277107) (lf 90169885884436) (lf 286739)) (node (lf 237595) (lf 12885450816) (lf 237595) (lf 237595)) (node (lf 1581121) (lf 810734797835272222) (lf 1581121) (lf 1581121)) (node (lf 548899) (lf 1130533258775068692) (lf 548899) (lf 548899))) (node (node (lf 22541129293831) (lf 3178857) (lf 130853024677926) (lf 22541129293831)) (node (lf 1035923583015338118) (lf 8264825971336519286800) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 57729796874309) (lf 12080021544) (lf 57729796874309) (lf 57729796874309)) (node (lf 128108541542600) (lf 137999849816102) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 87420906365067) (lf 774702703288090648) (lf 17181884534) (lf 87420906365067)) (node (lf 96218744414351) (lf 9371900831738748370960) (lf 96218744414351) (lf 96218744414351)) (node (lf 16309215443) (lf 7896071250339426730030) (lf 16309215443) (lf 16309215443)) (node (lf 16443416757) (lf 1130533264412213352) (lf 16443416757) (lf 16443416757))) (node (node (lf 117108525670547) (lf 1144021518340046878) (lf 134152230699096) (lf 117108525670547)) (node (lf 1107989973884518550) (lf 6346391615862070296604) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 1810635) (lf 123159664394326) (lf 1810635) (lf 1810635)) (node (lf 3318163) (lf 1153035862943596552) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1597587) (lf 3547567) (lf 1153051256911921172) (lf 1597587)) (node (lf 990895282651873420) (lf 954873077803057187) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 565315) (lf 7084333437505344225310) (lf 565315) (lf 565315)) (node (lf 8929278100447367282850) (lf 11007123492) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 110510650499205) (lf 3162487) (lf 13288128568) (lf 110510650499205)) (node (lf 3154485291) (lf 7379409277394614468624) (lf 3154485291) (lf 3154485291)) (node (lf 128106595147913) (lf 14362001448) (lf 128106595147913) (lf 128106595147913)) (node (lf 130307833233580) (lf 138004548419692) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 6420178585566483398790) (lf 963877532842246168) (lf 891802892078989348) (lf 6420178585566483398790)) (node (lf 864788446912544912) (lf 7895918115857467949080) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 134705007206597) (lf 105565196386356) (lf 134705007206597) (lf 134705007206597)) (node (lf 16577781975) (lf 7674521149379438624776) (lf 16577781975) (lf 16577781975))) (node (node (lf 7822230220957683957892) (lf 139646432993320) (lf 114355115524152) (lf 7822230220957683957892)) (node (lf 1548459) (lf 954848888546983964) (lf 1548459) (lf 1548459)) (node (lf 6510321693) (lf 1130494775062216712) (lf 6510321693) (lf 6510321693)) (node (lf 3162383) (lf 9395699724) (lf 3162383) (lf 3162383)))) (node (node (node (lf 13221568645) (lf 3293515) (lf 936831191234314262) (lf 13221568645)) (node (lf 352291) (lf 14362894422) (lf 352291) (lf 352291)) (node (lf 117111478853765) (lf 7822284265248361283614) (lf 117111478853765) (lf 117111478853765)) (node (lf 16443613413) (lf 1269848) (lf 16443613413) (lf 16443613413))) (node (node (lf 11476787339) (lf 3359103) (lf 135253084520516) (lf 11476787339)) (node (lf 97318390292645) (lf 7379472327789397770256) (lf 97318390292645) (lf 97318390292645)) (node (lf 16040730827) (lf 7084360466799689891884) (lf 16040730827) (lf 16040730827)) (node (lf 16040911023) (lf 17181925432) (lf 16040911023) (lf 16040911023))) (node (node (lf 114908697043081) (lf 900805692213452828) (lf 8707745999584586399782) (lf 114908697043081)) (node (lf 64324987412501) (lf 9371720692151699734552) (lf 64324987412501) (lf 64324987412501)) (node (lf 103366625961301253300994070) (lf 9371900851529957670964) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 2056427) (lf 6125057697579801018376) (lf 2056427) (lf 2056427))) (node (node (lf 118207768879239) (lf 1008900885470511148) (lf 8707800059272789360708) (lf 118207768879239)) (node (lf 4362575901) (lf 7895990175650529263644) (lf 4362575901) (lf 4362575901)) (node (lf 1843423) (lf 1130484879725854732) (lf 1843423) (lf 1843423)) (node (lf 3375389) (lf 1153049057351761932) (lf 3375389) (lf 3375389)))) (node (node (node (lf 2617434119) (lf 3490139) (lf 114360215797796) (lf 2617434119)) (node (lf 125906229436549) (lf 1144031964036055126) (lf 125906229436549) (lf 125906229436549)) (node (lf 118210990497927) (lf 8265105202209998159902) (lf 118210990497927) (lf 118210990497927)) (node (lf 6912794663) (lf 138000521789476) (lf 6912794663) (lf 6912794663))) (node (node (lf 95117487743109) (lf 13087408144) (lf 15838576728) (lf 95117487743109)) (node (lf 8707709974640019669132) (lf 9371756716550672252944) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1712209) (lf 9371846803936382615596) (lf 1712209) (lf 1712209)) (node (lf 16577896691) (lf 1130533262130511942) (lf 16577896691) (lf 16577896691))) (node (node (lf 14161207443) (lf 810737553727979550) (lf 1044942877501489220) (lf 14161207443)) (node (lf 1098981675319574692) (lf 9371810764144247308312) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 48934106505241) (lf 8265105220901695832128) (lf 48934106505241) (lf 48934106505241)) (node (lf 9445881521099733975230) (lf 1044909887320424456) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 48932092846103) (lf 12080930868) (lf 1044949469739286608) (lf 48932092846103)) (node (lf 4362592303) (lf 7822320292945868685340) (lf 4362592303) (lf 4362592303)) (node (lf 1585320401323098192) (lf 1044920335231418382) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3211559) (lf 738668410120208398) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1138821) (lf 3211577) (lf 108861583835156) (lf 1138821)) (node (lf 1269907) (lf 954868679756505152) (lf 1269907) (lf 1269907)) (node (lf 175926223028284) (lf 954849988058611742) (lf 175926223028284) (lf 175926223028284)) (node (lf 1990885) (lf 1130538756333289492) (lf 1990885) (lf 1990885))) (node (node (lf 40133852274697) (lf 3244399) (lf 1441848) (lf 40133852274697)) (node (lf 31338833174537) (lf 6346382602065745772560) (lf 31338833174537) (lf 31338833174537)) (node (lf 57729259970569) (lf 1144013269854748712) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449960491) (lf 1044926383417786406) (lf 7449960491) (lf 7449960491))) (node (node (lf 96216999387271) (lf 864774695835664408) (lf 1153012775078117412) (lf 96216999387271)) (node (lf 8781505959783715651750) (lf 6420169582758764707864) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1744981) (lf 7896107279136445759534) (lf 1744981) (lf 1744981)) (node (lf 69826975162455) (lf 1130537662727225452) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 117108525703317) (lf 107214061027368) (lf 1071984266475061352) (lf 117108525703317)) (node (lf 35737953443865) (lf 7379409283991684235292) (lf 35737953443865) (lf 35737953443865)) (node (lf 1827019) (lf 9371909876321398472788) (lf 1827019) (lf 1827019)) (node (lf 3449251) (lf 8707908112678497615880) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1409359877) (lf 3260741) (lf 10066788374) (lf 1409359877)) (node (lf 10551960965571011592206) (lf 963880277192015939) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1614019) (lf 7895990176750040891422) (lf 1614019) (lf 1614019)) (node (lf 7047258181) (lf 1441819) (lf 7047258181) (lf 7047258181))) (node (node (lf 7379382255801213173892) (lf 3309943) (lf 15838576696) (lf 7379382255801213173892)) (node (lf 11611234443) (lf 9371657637358869921808) (lf 11611234443) (lf 11611234443)) (node (lf 128107132035209) (lf 1008922871206674472) (lf 128107132035209) (lf 128107132035209)) (node (lf 15906668716) (lf 138001863180344) (lf 15906668716) (lf 15906668716))) (node (node (lf 44531361898505) (lf 1144021517937393688) (lf 8707908128071660404772) (lf 44531361898505)) (node (lf 11289920812058490978322) (lf 810731499300388888) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 990909030104334484) (lf 9371810779537410097204) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 17114783959) (lf 90169080578056) (lf 17114783959) (lf 17114783959))) (node (node (lf 47830836387863) (lf 810742501865848876) (lf 127550328864824) (lf 47830836387863)) (node (lf 1564843) (lf 6420241642551826022428) (lf 1564843) (lf 1564843)) (node (lf 15101305045) (lf 1130511267736879112) (lf 15101305045) (lf 15101305045)) (node (lf 3457297) (lf 127552744914956) (lf 3457297) (lf 3457297)))) (node (node (node (lf 11074183301) (lf 3391829) (lf 882787996242837526) (lf 11074183301)) (node (lf 1400995) (lf 17046683683) (lf 1400995) (lf 1400995)) (node (lf 954873085387358340) (lf 109961766567966) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 16443547813) (lf 15838961772) (lf 16443547813) (lf 16443547813))) (node (node (lf 15944059559947) (lf 3506559) (lf 127556637229126) (lf 15944059559947)) (node (lf 103915728511141) (lf 9371720687753653223440) (lf 103915728511141) (lf 103915728511141)) (node (lf 16040730767) (lf 8264952087519248678956) (lf 16040730767) (lf 16040730767)) (node (lf 7449976913) (lf 138001863344196) (lf 7449976913) (lf 7449976913))) (node (node (lf 936828446616682632) (lf 13087506460) (lf 8707908129171172032550) (lf 936828446616682632)) (node (lf 64324987297813) (lf 95667712540696) (lf 64324987297813) (lf 64324987297813)) (node (lf 135804116066455) (lf 109964048269376) (lf 135804116066455) (lf 135804116066455)) (node (lf 208914457788476) (lf 1153011673687425032) (lf 208914457788476) (lf 208914457788476))) (node (node (lf 14429642899) (lf 900827139535339566) (lf 140750642413636) (lf 14429642899)) (node (lf 499765) (lf 7379508363183486566428) (lf 499765) (lf 499765)) (node (lf 17114587351) (lf 85221546852364) (lf 17114587351) (lf 17114587351)) (node (lf 3490077) (lf 91268994875406) (lf 3490077) (lf 3490077)))) (node (node (node (lf 10134560903) (lf 3408225) (lf 130852890460196) (lf 10134560903)) (node (lf 1026919682161262724) (lf 1144037463741677664) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1646665) (lf 11543085096) (lf 1646665) (lf 1646665)) (node (lf 15638257831) (lf 891802896575283236) (lf 15638257831) (lf 15638257831))) (node (node (lf 702640716170477700) (lf 963859940119330832) (lf 2097240) (lf 702640716170477700)) (node (lf 61026049777679) (lf 8265006115321614434320) (lf 61026049777679) (lf 61026049777679)) (node (lf 6510223377) (lf 139649520484396) (lf 6510223377) (lf 6510223377)) (node (lf 2007157) (lf 1130538759688732742) (lf 2007157) (lf 2007157))) (node (node (lf 46731190509587) (lf 900809546275553310) (lf 936857585956028486) (lf 46731190509587)) (node (lf 1098981675319459988) (lf 8265042148516679974936) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 53332287234073) (lf 117661166649416) (lf 53332287234073) (lf 53332287234073)) (node (lf 17249067201) (lf 7674728314962298044424) (lf 17249067201) (lf 17249067201))) (node (node (lf 48932092846089) (lf 954862082686738484) (lf 1153051260938453072) (lf 48932092846089)) (node (lf 8523341871) (lf 116558702215196) (lf 8523341871) (lf 8523341871)) (node (lf 123709958095056) (lf 10403086356) (lf 123709958095056) (lf 123709958095056)) (node (lf 3326247) (lf 1044931880103510030) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1138823) (lf 3506491) (lf 129752305074196) (lf 1138823)) (node (lf 10478164998020038606868) (lf 1008911876090257472) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 141300197728433) (lf 6420241643651337650206) (lf 141300197728433) (lf 141300197728433)) (node (lf 1990887) (lf 138000521674774) (lf 1990887) (lf 1990887))) (node (node (lf 79791760605864921497911300) (lf 3457393) (lf 1441880) (lf 79791760605864921497911300)) (node (lf 57728185999397) (lf 85771570872336) (lf 57728185999397) (lf 57728185999397)) (node (lf 57730333745161) (lf 1008911876090232872) (lf 57730333745161) (lf 57730333745161)) (node (lf 16040943819) (lf 1130534359494672422) (lf 16040943819) (lf 16040943819))) (node (node (lf 11745239183) (lf 10200834072) (lf 1044925280483213348) (lf 11745239183)) (node (lf 8781505959233624260750) (lf 85772107743256) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 48933972254741) (lf 117659421818926) (lf 48933972254741) (lf 48933972254741)) (node (lf 1684411689229664342) (lf 1130538762775740532) (lf 1684411689229664342) (lf 1684411689229664342))) (node (node (lf 99516339626117) (lf 105564055535656) (lf 1099008063262589036) (lf 99516339626117)) (node (lf 499755) (lf 8264852999531353325596) (lf 499755) (lf 499755)) (node (lf 2056403) (lf 1130484879457419272) (lf 2056403) (lf 2056403)) (node (lf 3178761) (lf 78074720927756) (lf 3178761) (lf 3178761)))) (node (node (node (lf 2483134469) (lf 3211591) (lf 127553416003606) (lf 2483134469)) (node (lf 105014031999119) (lf 1144024264971190339) (lf 105014031999119) (lf 105014031999119)) (node (lf 1613893) (lf 7379508364282998194206) (lf 1613893) (lf 1613893)) (node (lf 7315693605) (lf 2056248) (lf 7315693605) (lf 7315693605))) (node (node (lf 900803498022609028) (lf 3219847) (lf 2097208) (lf 900803498022609028)) (node (lf 1417261) (lf 900799095143464976) (lf 1417261) (lf 1417261)) (node (lf 1044949476249747592) (lf 1144037459110920232) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 7449927727) (lf 16845045816) (lf 7449927727) (lf 7449927727))) (node (node (lf 1225023080250834952) (lf 774708756574732316) (lf 96768163774502) (lf 1225023080250834952)) (node (lf 1466515) (lf 1008889885857480728) (lf 1466515) (lf 1466515)) (node (lf 1761367) (lf 8265042163909842763828) (lf 1761367) (lf 1761367)) (node (lf 17248985321) (lf 107761266884616) (lf 17248985321) (lf 17248985321))) (node (node (lf 10256777031044682629126) (lf 11544059948) (lf 140753326932024) (lf 10256777031044682629126)) (node (lf 1466523) (lf 94568469331996) (lf 1466523) (lf 1466523)) (node (lf 1826911) (lf 1044920334828765192) (lf 1826911) (lf 1826911)) (node (lf 3277077) (lf 17181016076) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1105927) (lf 3408215) (lf 1062931982679998486) (lf 1105927)) (node (lf 29139809902597) (lf 963886874261880899) (lf 29139809902597) (lf 29139809902597)) (node (lf 1630279) (lf 9371846796239801221150) (lf 1630279) (lf 1630279)) (node (lf 7986815079) (lf 16846323828) (lf 7986815079) (lf 7986815079))) (node (node (lf 24740957921293) (lf 734172510832263184) (lf 17181491270) (lf 24740957921293)) (node (lf 130304812916909) (lf 7822203192758487072784) (lf 130304812916909) (lf 130304812916909)) (node (lf 14966907023) (lf 7822284272944942678060) (lf 14966907023) (lf 14966907023)) (node (lf 202317522370640) (lf 1071964473856475204) (lf 202317522370640) (lf 202317522370640))) (node (node (lf 936845489248239752) (lf 963877533110681628) (lf 114361021104184) (lf 936845489248239752)) (node (lf 93091568025196665124454420) (lf 7379508360984463310872) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1108003719927611542) (lf 9371846814931498893376) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1720444884563640382) (lf 8707610875103090622472) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 14429642887) (lf 13087653934) (lf 936857580050448454) (lf 14429642887)) (node (lf 12953559221) (lf 8264952078723155656732) (lf 12953559221) (lf 12953559221)) (node (lf 17114587295) (lf 1044920335097200652) (lf 17114587295) (lf 17114587295)) (node (lf 3440927) (lf 108861181181966) (lf 3440927) (lf 3440927)))) (node (node (node (lf 11208351879) (lf 3514795) (lf 11812519974) (lf 11208351879)) (node (lf 56628003266567) (lf 6346364587667236257808) (lf 56628003266567) (lf 56628003266567)) (node (lf 40136939708425) (lf 864786790262095912) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577781959) (lf 1062939679260966939) (lf 16577781959) (lf 16577781959))) (node (node (lf 774704907479523460) (lf 1008895936393117712) (lf 17181769832) (lf 774704907479523460)) (node (lf 11142328850567594819598) (lf 7896107262643771342864) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 123709085524113) (lf 8265105209906579554348) (lf 123709085524113) (lf 123709085524113)) (node (lf 7852564533) (lf 127553751547992) (lf 7852564533) (lf 7852564533))) (node (node (lf 29139004465157) (lf 13087522846) (lf 140750777352262) (lf 29139004465157)) (node (lf 12819161239) (lf 123155503644696) (lf 12819161239) (lf 12819161239)) (node (lf 12691792317210304249880) (lf 8265096218100487585864) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3162371) (lf 1153029265873731592) (lf 3162371) (lf 3162371))) (node (node (lf 10330573028832560971784) (lf 1008905279020367907) (lf 140753863868504) (lf 10330573028832560971784)) (node (lf 12953575583) (lf 7896161312436369653788) (lf 12953575583) (lf 12953575583)) (node (lf 140752589652176) (lf 96766955577364) (lf 140752589652176) (lf 140752589652176)) (node (lf 3309867) (lf 1153029266276384782) (lf 3309867) (lf 3309867)))))))
set_option maxRecDepth 524288 in
private def p39296 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x16642725233a4660bf2402d31910094c7e32892728f031e044474263849600fc1618262a63b032c097531b8baa169a8c3c0cb01f146168c291870daa460a98cc8c511a54c4e0c793128ef30ff43bc45ff8b1617fa98bc5cf0bee17fe2c784e288bb10dc2db845c8bfb17fc2c585fca62b16e4966482191b20ea44178820a62716ec20d42478812091a117c213045d4c462e985f6a61f032c07b530d8432084c07b450b8a161bd2985c83f114b22fc452530984ae0adc01853078ece1b4a977c06725dd4c161fe8420907b1e7c3c0c781107a1192981c0230c5d4c0633784658862119297fc30b0ed21b4a97ec43100e6119a454c89911514bee19c83c6a5f3095433e862ea5ef173c27252f58cfa01e414747e78fce4bce45f87a0a5e348e444752ef8862119404f92ed907a22f43cf52eb856a0c52974cecb06a23852973c8c710b322ec42c52e5849649f413348c387de104a3cac8c30f2a21dc2f452e3879e1052970c3d10ea5111e2178446a5bf197c96ec43108c14b6e45e883ca5b3419c96bd0a1052a41fa96ac24b04c54b4e03b80b6a5a30f5c3a946f18e9a1bc2967c42f0c6e123c22352cd8b9e17da378c6f10b4d4ad61a8863900860992957c63709261a2240ac3990fda22f440a40cf856a033c09752ad82d206a293bc1cb0bb2092207fc5df081a1dc207dc0fb002e03fa91ec40524793f767ee85e8a4cf1d2c2eb87370edd439e200874b0e461ddc3b7508587de4aea7f3c3d10b5a17047f1c5eb1fbb105c7edc87d10fe20aa122c215048915462e885508ef30ad4190831a8aa31d2c3bc842b88021dc2214c5510f2e1f7a0d8c20f0bd2148410f41ab835600640d840bf88560eac21440bd817e005405e478580b2115a3c1c0130f0a1e0a40bc0cd01f11f362f587c18ec61e2e90e88748ee70c84933439b91761f32048c40b2565023e3258454811b1934347400980c6019403380610262023404780911fbe40e484d908500be0c1c96390d706fe0de48578e491c8e00240008331065a103c15f83e107360f1c40b82cf0f0a41b43f3863904c5155612a828e812304e40318061012240ec26a8fd2812304e40338061012215547f0928d21cd1556048806109aa134c7f3409182720194030805f012242747f09087060e134612a8683051d0246047808d01220194030805f255a13449578555258e13547f14555860e3f8c25592b525811346047808d0122019403092af0cba1a1435c843900be1a0c1c1837f09aa37a46f38fdb1fd21f0423a84cd09a214fc2aa85a70ee61e2c1cd8747081e17cc3be47c1894a49dc7ee476d880e1db23c7c78f0f814b2e1c4855d067214240d752c98a5614bc2d352c784aa19dc1474819819e0c3c097478b902a20643c0878b115e224c38f86010d114a76005800125394b161a083c6a5871c3c3a252c1887212ac33a8474a57f0ce41c352bd80b206b295dc3d1082d4ae69508816a56f22f444748658f1621942bd52b583a22cea959c74b0ee54ac644c8818a55f13547eb52ad8272019c0309288a55710dc22e52a98ca21152953c65108b94a9695286889be7133426885550b4d37c66f98df10b4d4a969508890a547196402d8458907321cc41c52a1917e1f9a3f5c51f16e505ae0b583c68f271e4c3f540d38432034a94fc30506020f1a94ec6370d1249d422446f3913221921b2c3650cae1bcc388529b89aa134c18d479d8fc617ac3ce8880a5270ebc18d47dba5261f6a94cc6b906354a5e43a85eaa41f16e4907529587d208b2949c8d110e94a460d0818f00614a3e0c5819b006108b62dd822ca51b135c27090d2a51721842f55289a13a3f6426a909a848f177410a812d048d4a1e3a585db0da21dc23d6c8b30f5949de32e9276a4ff084c93f47bf91321efa409c79d10254a1645f883290bb234442e52838fa221da940c8c51009218691388768f2f1e5c430527f87c608ba93ec83910e61fa293dc3e124bd49e62bd8833117e218a3b6c74b0ed949de00580010c6e111c3449275906622fc44852738d321aba44fc89f0dbd49c640888bb118d49be15a8316a4db1f5c465526b81aa1a8c92f48cf91861aa43ca889d0dc5227e46788d111351e663cc889ea4a70f649295269a43a2302933c3e1084149961c79263877a0c7a930c25704b20f1a92fc2b505d9497641387d1918a1f423dcd24b08251e6e3cd87b88ff71e043fd82b2a4b710ec21e85a6a4b314142a85229a4521b8a92bc1730dee14e292ac6a90595494e2da86a90ead494619c924f856a0f941e3524d841e16d410f524ba44e209a924c3e7248f065420d524586620bb2921c22f04560f9c0d652418b6a1d5291fc19d041948f610a81c9048948ee32a845aa47322f43f6523791b248d6209882d8f3a20b2441c78111061842919c763101b2354450880c90132344404523182d200c2917c215048d48b62848538a4571b7c3ab9229913a489e46288c2a44b08441f884170476488e412922191a21f6a90fc8d70fc321fc3f0521d91a2233a90dc0d505d948661d68386a42f0f7c210521587ca0ba2909c4172423233c4688824a41f0fa4117520d879e083c20b80df105608843ebc79b0fad482e3e888c50f6908b610981970459106e109822c8833106c1ce8418a413083c2d783cf043d17be10885c507e208e22f6c5ef0b0217b2903c4c709c5) (q (ReplayFast.packedGroup 6 0x207a411c87f10f91e2641187888f23208c3c847a790461e9a400c87310011e36439878c908b21cc42247c790e61f1a425c8a110951fe645087f88f6f22843db48119176204240ec8c510391ffe46287fe909b2344426433791320cda435c8991169203e459880e8ffb22cc3fe4507917e141a3d5c8bf0f551dfe45e877e8c232234308486991161842429c8890c21214644386108b1321c42c4484f90da1622426c8690b11207e4378588903b21ac2c4450790a6141a262c8510989203e42684c49003213c26243a9903e0ea23ffc81d07510cde407833685671ffc15947fd8ffa0aca3c4c8010565004e3c480128f0f1e1c009477f8efe004a3c6c78d00251e463c88012a753084c9d4539980da4e629c9c5b926214dee039937a871b10e41c6533189124e4a97ac253266118fe12a92f48a171d3428542638c7e098a980c073260149de10a9276a56b0a7c95a4785886e1e123b9c3fd0ee510ae3a5842aa55310dc95452a7886e4a9a047c437011d501633b808c903301fc40c520f8426483a0b8c21702e11bd63a686f48ed71d2c3b5476f8e961dba3b8c74b0ee108a610982288457084c1154231842608c213cc25304f109de129827684e7094c139427584a609d222bc43708ad1a863a786a088eb10e423a4515887a1452138c25304e1090e10a8242849308541244241842a0902920c3dd2481116621b845888ab10dc22a53c18bb64f02442c67f11094e7603f939c81ff1d2c07f52a3886e4a8a7f6c06d00e63fb2a01c3bd076e0e1a147c0310c420a3a230c66108624da423054018a1215629ffc1c100614ff60a680b4a7f7043c01853e789264f9a142c663049a4bc414253f980f20954183828e85e313242d342eb85d60ebc17853f78b1e13a29fac173040d4fce0a380b4a7e31ccc2ae5365808a4d929f7c58b256f163c27247ed8cc21fb495b9332a7db19449d15251880649429f5c34503591fde41187f6a7af0a649eb47ed849a1fb414252078d32481a9f4c5d701211e063308780a7cf0114957927526c94f9603c80baa7c70a649be92f1a5e21a229f0c783107d4f7e2ea855ca7bb0bcc0864857918a215a9b2c42f0c6e4d929edd25d08214f3621893cc8a63009c0d7452d8a6214b2224c42f08914f661268284a7af09343318284850709349cc82f7050520f6330883ca7ab04cc04f53d38cc211929e8c03703e602829e7c12500614f362a28466a79703342d353c98c6a4cca9e3c69b0b4d4f1632793c38d321ab29e0c6d101214efe97980a0a77b1fdc30888231119137e26f85a6910b10e4042855708e91f3602c84588f930fcc275c5c30f99003e33286910e3e22c445c88bf104622143e48611001e06f2273c4e70b2e13aa40ac297102a4df23d7c8bd0f5d225e4598896a7770304086481b91a2206c1d453b98a3e01140c253b790824e629d9d3b301394eae2a293aaa76b208c3e452738c8e49ca9d9c7a71046211c231c43108c54eae21882970cde4eac9bd4833885e20ca9d8c04b016d4dde039937726f54ebe399838a90cf080405d453d809602d229dc53b0b1a14f2419c51f008a15ec4318867117e21cc41988b70892180438f53a180e64e829bbd3770fed4eb6399855e88b710dc22d53ab8fea119a420c10d0f6221029d4c5bb04554e9e2ce85970ab14e1e41988bf00e64e1a3e1c0450a3e058c22481bd106222f43e153a58b3a15629d1c43700aa11629d0d3750fea4df29bcc06726f202829cfc8330a3e22fc431857ea73b0c1c963539b8c42188c01847f58fea21129ccc66708c94e5e0e8820aa72b1c8c317539380ce4dd29c8c5db25654e3e253868ea71b22fc4428610a717228c457c8bd115d4e26979809ca70f20fc98040a5a6f20272051c0a3000202929c2c7d10fb94e0e15e83c6a70313840ae52f3a5e620ca390c225035d1c7639086070e394dfe01d8560a6fb09343368284a6f709343378284850721143fa8282a6f31e9c9bbc823108e4c029bac4310cd6150c233537386124b1a9abc40d0bbe091216ec81526ad0b4616e82d1078d4dc6942883e8feb21cc3fa536f8c4a1b4a9b6c2e101f14dae3198688a6d31a2496d888e8ac310bc320851d0891157e2af85950ac14d9e284855ca6cb147c224523b886e48ea9b1c66b0a96119a9b0d33300ce22549afc0a10f4b21cc3d2535d80ee02ea1c6c67f00f611d21c5c38b076a0e329adc0490282461a95ac24b25694d5e12693568f6322cc3d85359802a07829abc66300de0a123e2c8990f890dde27e92cc86e70ddc1d68372a6ab08442e183f90ec2487c11c53538baa11ac2ac53518b6e4d3e2e685f6a69b072c2ec855ca697065c2dd85388bf7173c2fd528788164a1a9a4c3d107b6333a9a3c049016a4d1600f80f8a6874d0c80981f321654d0e0f881f720351db6396876ca6834d049a19073053a42d29a1c2a1054641a29a0cf471e7a0a7c79b533fa21a41f41ab9024a67b094c0298270a6770fc42e28fdca6734ce480d90b303ce40f299cd339202607bc806533983ea07a481b533782d2069a35bc5b70bed1ace35b86150d654cd646488079142201a999c6610d110bf615782fca663196413c452d8a5a169a997c6990da54cb627b922b8b5a48aa995c0cb01e94ca60918030a4571aa4915532788060e12992c16903c14c8e30986150da54c863bd85fca633) (ReplayFast.packedGroup 6 0x7140b8548d83864c22a45c04d00f251e2a44c64d04e9521e950889126654c6e284931aa7bf14249ef54858b2a17daa41c0470c8a52041a8883b0f260992a40c51f089151fe387853aa8fb080405a547b80ee02e2a3cc6770c9a51de2aa827724a209d2a3ac65904ed51ce1f08421076e0bb2a38c4b70d1d51be02784b3017151b632c8274a8d70b6413a546983d2519e9e6854510cb219442153e182c6030c01e843127c24f32a32c04d04e1518e95a86392549518603c80b4a8bf17542ac545d80f612bc05c545b8bba0912a2cc04f096a02e2a2bc66328694fae023844904ca145c9f553d180ca0a6c9e85413808a504a9fdc683023e1552892c16927f64c92189c3132249514e2028388a89f513c96e53cd80e24f32a10c3fb0845507e2f49415903a21daa05c33906d94e863408554a4870d04285506d8e1e1c34955506b8b36169427250338c8e4f0a468c079248514ce29992aa82c3234422f816100f2490c833500f8c3a1ab2468d06711a2403c83684af20e5403e0b08079225e502c83748bb8e1e14d243ec3ff117515f62db92cc82c3419c7ea90652742514c838906f11a2093403584772602210c379906b201e20fc3d59285086212bc2be9421015e05347d49415018601040718783088a086c0b08517035115f6a0f887d00ee40cca1884f70afa07bc834542191a241ac80784af284240cca18906903de2a32807c477201e41c2a2ac2f30659403e98088430de620fc94281e3201e080481985450af6147483c873f20f9403e807907d008a158439f9078a82b403ca0a8fa8a0d712d4835542180ee5082a29c8d1274212bc8365451880e0f1a9d0d3a120e1513e3798842a87b4dd42a1943ca7434e84832544b8fa24822a24c3af045d4e86839944911a211dc836906927424c02a24d06528923f529ebc06f27ad5086a1080b4a89341cca259448a89b21343e742e185c21acaa25c29920d14e7e9cf882ea893234403584a908ee41ac57f9072a88f17843be544583721dfaa21d2db26014da633084650c6e4da2a1ac6370d112bfe31b828491a3234403c8aff017a02ec02488b328694b3e31a8688a253010496748d191a23f527f6c641089123468328fed11a244a4a13906d00da19bc98088470fee139c338886f0c2a0a1c17986d30e5a0e2aa20c041088d44a67f68aff11a2510c8949440a8873fb48195441a8462cec65381b7182544a6839912920d150fe95880128f631ec40865437809e44caa17c07b017539e61f1841a95ff3fb4468942f15fe50dc73c543d90861bcc2be4affa0de226457f943109ee360aa1dc0cd01ed50e619d8170a85f39e4a179437829a419aa17c07b27e7012405c48d1a0de4fcc468542b80f202e2a14c2550062503619f8170a267192c22c5129853241923d8c7b10f0d449e2cb85f69cf341bc8939427285223447f693ef280e39e4324853520e241b48359079285e14746be5127a0de507c893942911a23fb42738aff20d2029c0ad912f2856419231fc3090c7d449e03d941b281a41ba468c8d100f622848949127091e44caa14d4290c9639e6a138e78a867116422b86550a7150b62e98242a85341bca0f942927e650b403c9433286b490c0ad54339fda2bfe57f9431a0da50be8388545206550b6a1493f320ca41a4a15d42b053241caa15d37720d948ee299923aa85301ec23a8613009e1162a13c07b1141506633884e6a7e7506403d93f320dd50962ef8248a8335064450864b1cf321bc2734e779cee39e42d35419a83241ba932c40324c9508e2ee82429fdb3fb4a11541d8c8e1a3aa07c07711793fb6a1280771fda2284a07804b0092013ca0e906ea84b01dc7f688a1281e013c468906ea84701dca079421803222f2a0ec0ad283a507e7ea81351f51507657f93ef280e226429b8b0115fa15948384fed80ee3fb4834512989321234894541b8cf611d2a07d40f20d15066839849920e1505e3a486ef0e8d503e03b906f017608047f688a109ce4fbc9f994070ce21a3c80790710c961924835853706e641e428f83551a753fb6838906f20e6503c273906d1fda44bc8334fed8cc212647f6906508ca4e8614c93a125b641ec447887120fa1ce483c436986d214d2a0ac03d2827147c22254118ca21162a07c4750cf65036839940b8db241daa04c1691179501e2ca859d09c94ff62018386a7e741c4240906ca7c7039c01853c98ef602fa9d5c8d3244e494a9b2c5d3245d4d8e2dc83e7045d4d863ba85fca56f16e41155255a59a173c9fb524389ce44be18491258cfa1552468c8d1225e11e489348d1891a120489248c58bba103491748bf8f7e004a45ec1e1080a22ee2ee922e916b1cfc05f48b38d0611d2450c67508e9226696685cf256d1f0e0f487c2836316bc0d847cd886e1f32446c48b26c1222e10992429113198c9f142838cce0a0a40ac0651029221e03993aa90ff0f6c92a487d80924ff2439c07527e521c624393c890df19c4347486d88624d8a10fc20f043d08d610882348477084411d426184960982133c24b04cd099612582648443083c1104223841e088a10ec20f0439110e2178442888b10bc222444b885e112a11ec211047908e61088238846f084411b4287849a0a1a233c43108cd0a06126828088d310c4234482f89264d923f1c82f0fc51f6641787d88f7720bc3dd481f90fe))) (q (ReplayFast.packedGroup 6 0x1c9c1c4561d8e561562443c489110d586e30c861b00615866328804f09661162b0bc1d12c194b9e0be92e6ac2b012c1035613895e1a3ab08c217043210dc02780308f07094c0268030888b4a143c181770889583e17386b2ac1b1ccc1c4538f8cea4e3a6e5c73d1b95582e323900f0d1d582628f8864ac0f13ec097560587620efca7795eb00ae0dc213cc05704f123d647d856511e9580e32986acac0314744d255ff80b24cda233c06708cd57f634c92f8abf713ec0af55f9886e10e425e465f8cbe1a22afac067053a57d2afbc2972beb07dc050539b842e08649cd55f38cee1a3aaf7d5ef04c557c69728446abdf1fa43d28008abdb1714ae3428f84aa0a3aaf5c217043209d41298619006157a61f8841490cb150c4329374a98b1a0c04394c4abcf19443278534abcb176439981dd0ab9578e3a7869f0b4d578612b82550629577e2dd80d10196169c1d9822ea8ff16bc93841a5834a51fa0edc1d503b600c2aeec5c3041e16bc40e427986d609e2aedc4050bb2077412255d98b82170c6b855d7880a072412055d58bb2072c12155d38bb2072c12255d1880a076412055cf8b5e56faae6c5af2b7e4a0c2f455cb8b5e56fc94185ea827717b409d87bb8f762202ae4c59d0b2e1572ae3c23b059b1f6c2f442c9859a0e7c16455c5a43a48841fc959304761ae408084ecab8714242ea846b26a6156cae0c71303664d52adfc3d901be088262ac5c30b8a3152973c5b10e021d6497395bd8a0a15a429455bb8e5a101cadcc5db0edd56de0ca8372ab6b0f34ab846258c9e1abc1afc6250e2109e632b8278863b0e9c1af4319863a0edc18c55b38baa07142ae55b1832e4ea2ac5c3e72b1556be39593c0ab5b03540ab55abaaa21d5aacac7372b2956a60d981010479569e0cb8536ab4b073c10555a38b724922908d2110ec156862888170ab3f0ff4196559d809602e2acdc77b2a0156663bd8424aadb55b446355978d82564aacac1d10711564e1fc85cb0ec556462e885f8ab1f1324069558d87fa0c94210558b832a08a2ac4c65304e9561e2da86a92aea1d5aa98c1732a6155ce1fe9572a6df187c9b755858b720ddaa69c2af29a5560e1ef8424a533040494c55819036200c16342738ca609caabfc3e329d155f61ef94e8aaf716dca8055798eee4a1aabbc3e3084955d615788c111922024403879905f20b1c14a86dcaae70c9490b5571855e0b2aab7c5d10eea17e2ab6c8590a5155562649554aad70a2499355698dee4902ab3c3f30ec155961fd8420aac70f5c3808754aac30fa40788229030e064ca7e858f014e00c4984953d028e034aaafc1b327e955660779558aabb0ad4191811f0da2102c18d44138722104aaadc6c10ec555660748030aaaf1dd4a9655558226034aaa9c33906e1554640f88caaa9f1ee43aa554d8e2606cc1c5554b882655269258756aa8f067429c55458b72483c20d805101d6061c018435d87ae0d743aa55438caa1162a9fc3e92a7d216e19f88138a1a05c21b0c85b10260d82aa0c7d910b554fe2dc94fcaa7b03c4114953d05d948a62dc951e8ea348a43a8553d85ce064ca9dc65304ed54e61ee85b50d461d5aa9bc19506e154d63cc86e0884f0f841908426aa6714242ad55318dee0dc2a97c0f1045154b627e85fc8bf713f42fd552b82e60dcaa94c19d06e1549e2db8376aa4b01fc018489f8d82227aa91c473039e157aa7bc51529b5185e30b94f6aa4316e43bd951f8b9e17e2a8ec8cb1046179244fc89f0ec5546e2e9923caa331aa49299335058d53fe20494feaa2f0fe43b09515a43e08ea938c179043d0d76938835caa270ef417455118a1214d2a87c3b705d154360d1841aaa1749a43aa5509903e235a213c3fd084d541e1fe831aaa0b16e473c55038ef61f2aa80c5cd0bf153fe08d93648f9716dc2fc41f98f9607e2a7ec0f1045d1f2e3e887caa9f70ae435654f980b25042a7bc6250d5953d61fd9216a9e7015c13854f183661c4c1c454ef8c9a09caa76c27304e2184c00a8554a9d716e411754e987f610922bfc51f0afe1bcc02288372901539e1009324a4f307d428f804524f21122a72c64d009a09d2a71d427095e074405d5427895e509aa70d4b306a64ae2a6fc1f1293a1f9c05154dd808e52cc93e8560a9b701440d78213044e169a3e6c64b0f9948c603e9230a9b305b401854d78f3e48e4a6b40098142002405154d78cc601949ec53bf807607dc9df85609fdb148c7f6431380fe0c4aa6ac6630d111c860288721035e49849f154d39036200c16554d180a609d2a67c81b11821d4aa66c65704e5532e20e83c6a71f192c9c754b78cb252daa64c7e704c94fae32293eaa98f1764917472180a21c82a62c65900b651daa61d2510aa9530602b865706d609daa5fc85f0a9952f602a8456a977196402d92aaa97300ec05054a9860e52a29eac03500c24f52a5bc05b08b552d632584b12745529602d9478a477016491d44df8c96529226dc4db09bd52ce1a9864304c952c63228446a95f12c434754ad8cea1a3aa55c339071152a60a5832ca5734ae41cc5443a8861e7aa53c08328f152962538458a94700d409994a180c24e64976809ca93f1dfc3d480e4a93b01141a88264a93701bc9ec54998cae09daa43c04708fa521c13254978672100c1c454958b161572a49c61304e952461f2925ea91f) (q (ReplayFast.packedGroup 6 0x5cc37b853aad1b172411d568b866242aab44d67f18115a1e20283c6ad0b06cc103546b80a651aaa86c3e72a195a0e0ce853aad0316d4adf567fa4a616d493695beacfb0e5c20c567b8c5e59acb3cc28b070d59de3549104aceb0ef4177567386c60bbab38d251066159be37c938cacdb0bac17782b5066159ae39387310c5d514e19c9452acd30f9c20d56678baa13a2b32c46b0abd598e1fb889eaa330f74a8c5561ac6e558277fc47d1dfd1fd633787f48fd712543f555df8426577aafbc0652bed57d624495f4abdf00fcaf753b780da4edaa43c645290d4e7e249939e95ff124c57f536988fa4da2b30c65508a9556e1fb955a834716ec0d152598b824962acac4072b294b9e1eb92e6ab671444ad9565f8a12569aa8bc5cb2a2d54de1f39536a4e30f549384009806a00229e8c49f27a152be32594aea7f7021c9fd54b1807e52c2a40c04529014db602a936c8a0f10d4283433784a20cda159c24f05651e2612787888ff7093c3fd47fd849e1ff2407c433101d131621984c4900310cc40056498b9659229cac3dd27291ca62ed87289dd701ec775565d808e52c2ab1c5b12ac5596e24a937e9fdb01147f654e780ee539aa7ec3e929f954362dd950c90db01c4436565987fe4d92968c7b925a1595e1f1822cac831774b2045338caa14caa36c05b28d950de25a94369167021c45952f580b64bd2b29c3f924424874b29565587fe574ab29c5cb2c9208e438981b30ab94fb695193ed05cd594620d822f01964a42b27c1a104615936466964b905a4212b24c3f90ec154c61ee85b50fa2489c10f95312481591e2d8817b07ba087ab22c5d1080e1dbab21c3cd08215906204812d049158ee2e185e88347068c3878538aa8b0fa4aa2563781e2562ab19c40506720724b15c72d071137762e085af0bd1376e6ee8ddb0b4d588e0ee9422885310a411c48bf818600f445f561f8b9206dc11c5611823a055ab04c5c50bd613ac43a86b924421de4b02c101047556262ee9547823a48baa92c5e92a271e2c3b052598aca4962a6fc5df081a1dbaa4ec70f2a8d50960e4840507094fae18b831b019654929eec3e52a260dba9cac5b504411ca636587290ed54e2611087d9119a1d5a9afc7750ba24c0e395876aa5ab1b1431752c187ba088278dc72927293c4620694249e0b193cafe4eff807618dc44686610c6e4ccc01d8891111e4a1496d84490ad2119a778c0390c722232775c4ad2c613b7e94292a127d514ce02c85329db312bca1b4ec1808e19142244aff85322bfa3fad3cd0fea526a75ece411c9e11ec723428380e60a0a75ac0470c8a4b5273ec6470d5939c601293029cd737c40f8935f0fd1384633b847728391fae0f987ea9c071914a6f4df18c8a52726f7cdef150605ec54d4def830605f453c4dd78c6e111a6dfc4a5254536ce94587569b5321843ab43b9877238e26d0c4772545169623684ba8773395c6d983b90b4a590473545a58b4a166c6df8df71bde36846e58dd69b4337bc6d483b90e763684ac482db002a58126ebcda91bde0ee46eb8da09bdf44bc01280832c3d375e6fb84771b7e16942cd85930b42562402b8ddf002a4dcc6f88f051de23c6c7088edf1d8e01840fb96089b53166c35c8df71b7e16946d48dcb895613a26d4cdbf0b4a166c35c84ec9b433a0c14e8ec6877336a46fb88331b7e16841dc8da101060e0c9a993732c6616942cd92c109d10ee641981b307720efc6e583889b5320cc6eb8da91bd7015cac44ddf80b656226ebcdd70e760ee41df83869baf20cc1d883bf1b520dc416d94ee9b6736cc72b4dbfac5601fc6df4b8380fe2e0a6dfc14b170536ce4198dd71b6639f4b1d4db39b6658446df4dd7906636b4ac482db00ae014c00a803300b644bc73894a91b4a20cc6d68deb1bde01846eb8eff1d82377c76c849503ee030c099809d29421e7c77587af27ba13426ebc0612c460a8c7018dd71d6a3af40f9882f02664e22738cdad002a44bcb1b4dad9ce236fc6d682991b6537be76382a31e2137ae6f782a31bd536a67358da91b5a0a446d9564185b61acab1ec11f02ad58de2cd85a52c5613a274bc05102ad3a3671e82a31ca539c674b96369cd739c414e82971cd539c674682931ce158ee76082a11ce139f61518e7cac6f3b0414d8e8c9d2f0a8c14b8e96ac230a7c1518da89cfb36fc14e8e7c9c3307441034df78cee50725c1c219042a0c1c09748339c7258f45c18077042e0854b1d8255070619dc31f96111cc2507472d8e410cca11dc25796371c9e391c0f094e70a86078c4198df6970758f471c8b831c3258eeb1d8e329c3358e402582170762084c1dc8593077e168412a80792c220e2439d836f0a6a06ba5c1d63d1c3258ec719825500f219dcb08941d095e081c5c1563b9c7a0a44b1d563f897202e2b1ece3d1ca60a7cb1dce2f1c7258e60269588ac6f166c2d084af0ab158d632394ac9707166c2d081b30ab6164c29b8e471706393ab0dc2170432586a5c1cdf717063902ac4c2db2b112e0e2a2851f03d22e0ab19c5a50b364e749b984ecac63053c9f9562b860e01fc897962aac5f0a4c04f4783842e08643c1562d8b9608eab15c5a50b3613442715629879e16bc99d56278b6a0f743ab5625a4461052b11c497093e3b52268c08709a158864038828917f22fc0c2561f8d320ee41df864725f2) (ReplayFast.packedGroup 6 0x369c16d9461017212cc72c81e30402394423b8e430c6615fc6fc4dad93ca32c409883391b5a5d8aa6fc6812e3d36b610a833907ca07240ec96c9258e4d0416783c71b4e38fc1518e5493cb5dacbb994df07ca109419c83870e660e141f2873d0e7227941b894e71b59537ebb98c8718363ce4bae8cbea0cb01d483280b4a5ab05cc1b65065802e04ba3b8c77708491ca62ed872925aa1dc279cc3f529bd3cde79b829d052e419279bcf3905223cdabbad77505320a5c7a35775a1160a8c79c5773aed608541f289e508495dc687790f10daa43b24f2c3e506725c441c3975d2b2a1cc439c86d306de094c167966b078e29dc4f286c11cb907e61ee81f924995dbe1b183c6aedb13d409e576b82620cc2b64c3e500ee5b2405a576983925d8ca12576782e608228a6d14d1ec20a7488b57398bba0914b9c922eaecb0a7c832576387121a042aa807f04815d861f294612d9309a4b644fd380fe020c7e9575fa37641840f58f94aebb0ce4badc72d070d49161ee9244aeb3012417357578e261d92ba9c083225d5c6e1f283c72e36066498440cf878e01f406749a9856a0c5493781010d7226a4b1656d584d64f7290fd21f2ab546368c691890daa462aa6fc6c12d4a26a690f95928123103c04849318e5a537a094c5210ea90246b998091042604a4b6a97532ce224c41cb89a8adab5b543ad877d217d5d562e3955aae675cccb6ac131068a5b52ba9c933072e26aaba8c1dd07115d3e28481a2ae87501c2ad4f999eae0a547cc567186725654928874d2e85024609880910eb61df47338e692ce242aab99c75b0efa5ccab59d24d248205ccb5956c980960db25bbc09501322dda048cd932d921d2c205833924a25c8c2cd872d01220c241c3574d817a3cf2b64c12902625d3cb6e83312d920f3cba6574f9b26177c206922f06721cb4b4c8313070d5d3620b9245104d5d2e1e88754ae9302f47a657478e6e4acaba2c1b32cc95d0e19c925108061d3cb3d57418396081ab9fc5d511655cf6387819d06e55cee1f2967506d95ce60e09328857b0af4b5c46a1898e1b1435055b5ac4256d2b9bc46b097508760b9819d043e08742d980df19f55cd61db82eeae6704c4b4557319cd24982b5dc07500fa0812094d6bb02620ccc094572fae5e30aa094c12921565a4c3be572facfe2e7ab96c46b09cd5cae0e7846f0abd5ca6b249727a43e08e2a78d64929e208e2b92c827082d5c8612c96b6ad775aec3ad877d1cce5c840945299ab264a64b1657239c760b4ab5dd6bb1b255c867349250ade749b49ca56bbad2604a2b4ed2270fa216d49ca875701aa1a8ca4852478da25aea169ce3924a104a609882d30efa5a740948d20a48b489c3e883e50b6a54c49ca8757077a4912094c2d307a25c841f98417104e489c1f2877d0252562c92390ab05b216a4b7995b682530b4c094572185a6364ab8fc07f0aa95c561c584d127595c463a782b9078d56561f2826b0e1a0dba094c3ef07ca0ce41e88417104a209c910921d2a623024094971f2b2904a619c8405284a07241c487130d021d842df824902521552b85c6b909d15a962e596a48f371e6c09e5595ac5a2e7a9ffc1c727fd54de03a80b885a70b4c19c9595080e1d2c1e896f12dba105c412882724424a04913970b04260f9c0ca9537078e0db437b82ad04b61d542d4858104620354b8882c50476041c665571190fe30aab85d715199659fc5e856a38d520abc16342d38e960ce420396332e165b741f283d1082e209c91395312e3e084c0ca9537078e0db437b82d32d455c2eb1983392b2a5b741f283d1082e20944139221244e54c4b8895372e165bcab88d71117a1491606a86a324895c7e5cf810717a15c76b75924cae370f941e3836d04d24c22b8cc26b0e1a0dcab8ac825104e48843e89714ae2f1cb4b4c5715ae2a5c44b7c968119fd5c566159681173d4ca60949328ae27488c11c5711973e5be4602547b841a51ec103570f8dee5c36284934aae17160411d8c64ae1316d43ab5707866a206ab82c3f504755c0e9138756a79f04ac9e75701842e0cec92756ff8b6a0f74b7b821eadfb1a34b68c70d0e89049e09396d0adf709a40cc8372adf3041c1fa968cadef49b492056f5a63a00548c356f38dee1d52b78c5df24795bbe2de85a6addb06340cf8030add7497420b56e983925902b73d223082d5b964138418adc70dcca36853aadc3488c11d56dd87de0fc461c56d59b265b543969391880e4e42b6acd931a8e5b54b4587690ece5b72b6fc0d527295b7619c8389070e5b6e33e96d981061552b6bd10921fe1b5488256d5ad26364ab69c3bd075e0dbab68c12100615b3e0c48030ad9b16c43ab56cb867a1bd2b64cbb316460e5c84b56c786de0dc402b8274ad8b1aa467a56c38dee1c3c3aa92410b623002b60c5b517f55afe3ab96bd919a20b420b56bb88165a6415a812d2c820e0c18f53e98e564fa2b5cc4c70d415ade19d8030ad6b54d441447418e1a1d02b59c6f706e91e6e3cd882aad63106cb56822ead5f014ca4456ad80a203e2b55c22f083601448c356a9a4ba1062b53c1391f595a96083823aad471d542d48230ad4359d41ba569f878e498415c862ead3b0cbc855569b866642aab4cc5df081a4acab4bc6a921451b36366862eaca316ecb2856958d520ccc85156938e5a4f02b48d2412d1f)))) (q (q (ReplayFast.packedGroup 6 0x564c0d987130d724992c0dc6b9063d5d1e2039746b03319d43175817875a0e22c0ad21d2ab50d2e1a582c4ae07421491288270b025c0ac09c4070e5a1ddc3b758118dee48b2adcc4070e5a1ddcadc57ed87ba5fb2c07c38704f60be2c06c17502fe1e42c05c6b90e261d72c04c3f1082d601e17398058ca65feac01c0533003193413b57ff86821c1428557fd8602500abfdc04d04ed5fe6910921d29e20ef494c42ff856a49ac46987dd253107e60bc81f885f70bfc1d182faafef08e42a38760ae2b1ccc0e89714afeb193417557f38dae1d5abf8c6f70e855fbe0e893deafdb1f44913924d06aa4902bf5c64b0a755fa63248710afcf0d5c92057e58e161d22bf1c3d50b66060c10f57cd8a125f32935c3dd0b6a1f44913926aa5330fe494c57e18096069a935d39524d61d5abefc7d1043d5f7602d947486b31f4c4088358af970e448b357ab8032008405a57a58e1618babd1c5cb04715de6014801b01ed5cbebbc90b4ae5310f421b8534ad93014c028836cad8704dc79d5689af462092b16c3cd058d1b3636386ccac1b13b4235850085970f3416555eb802a06a2a68c37100ae0dbaa30c01f002a03e27aec5cb07f208e2794c049285536661fc962c81233d74123809097170f9ca684b77af7601341b640919eba5a4c04897dc843b06ccb0640919eba100c1ef84250eee08741ef8f5d08061094a7a8339012257ac109950d27065f2c7948b8b28c25b241c387330e7a1ce41b8836f29ce4c94a368d99010a5ca425e8c1b18d631745bb86a90aea3e4a6ccccbf1b32366c04a86a90ad23e4aa30c213253e1aa472c4f299eba0ce420182132706024409889d1139e30ac7948d032f6e5ca4bd5929f28c2369aaf5c3df1eba100ca7a821d06720244098972f2d125b0cb9497a506e20dbc144830100ae57aca3083c71b4e39643548f28843b0f7c7ae8403084a0ce404894d10eee0872a68c19529a2562a10ec3df1eba100c19c80912e5e5a24a7896c30f9e08741b857dd812204c41999762afb71acc85b57cd8e2615729a2c049268a02e210ec21d2f9a2f1210ec09107ba0872becc1f71f355f2ebe597a4ad871bdc7ae840306720244b4496c329e22f144609240afaf0c243b657d5812a2dfabe9c56f1add54ae37b952aafa319343248372af9f11acba15689ad12340abe6c7cf2d022feaba1c5d52e855f2e32786ae84df067c1378372af9348dc3b157c78576563ab66c25704aa0c5a5c5c3db16622e2c5c294f10d525b32be2c7990db95f0e263931aaf830f6c354887f2f7f4cd43a957bd8bae4acaa8ad59307f2172ca8a57bb86da195c13a57b98ca61ababdbc3390e1a1c1cb3d53838e9e4e0ab61c3db06721bdcb6196f7118253c460446cf8d921b3c31757b58d72564a7e1c1d903a600c2794cb4d012a31ea746ce8d1e5204cc09b8fc2ab6b56d4b9957b38a22169ab99c3cd082d3d767ae9732af63294452a8030a9a3195ca68836cad9b2304b6654f18b960fe4910921d29e1195e1b6865706e15ebe35990a2af5b1c4c2b157ab87ce067c1b9805304515ea699a8758ad0f0ce4b4357a786de0f1c12d82ad058d10a62e4856908515e961b786532d8d5e8e90e9648af2b5e543ab57a187e6105abcfc2af05895e763bb89308ee310043b8579b88021ddcac15799a4964902ba8c3392ea15e5e1ff922eaf2b16043b157938bba48f2bc8c7d711ad5e3e15780df2d021f54403887eaf1b1aa43a956f7adee5a027aec09102620cb4a7a4f5b87ea0fdc6394f4f9eb63d3c14f8f5caf175b24bc4d3a107115e1e2cf85910a6d5dd6bba8f3d21020a6c85a57858bbe496abc1c50121d5482e905813eaef716ccbbd5781a63a0054987577f838e508abbec5b3079e5dee0bd821eaef30a54840428dab1e1b3c018828d063d4b5612d92d4aad70b641b6550f839a55aa211d50f08455d661f282692eb15dde1ff84248cfb19f436957298b960fe419c83872d921c4c0d997289b97372c27657738b2e5dae07580d2aec71df485557618e1e4aaa068c3dd249902460488d6507f60342b65c50f0e4a1c1cb6544298a0a10a2b93c6d1063d5c7e1fc85cb2e4e564a068c09101a235924d4c3f913515c6e270855ead3b0f74b4e40d18ee60342b64c33907095ace1ee96b2a91b091403e922ea7370f940cf80f304513fd605a8f99009608a27d0d07f1fb20bdc8524f99809202d2794cf291f4204e47fa4f658b16163c276457f87ca15fa792cdb11d460a8c7564e8d9e523c9409a8f649b5b3a8c74582971b61288623585d509c527961de82e681a3024406889e507ca10846888a210262327c71d8e3906720f1c6d683890d02155403f95d11fb2041c6294dada12e0ce404185550cee428414f82a320ce3cec134948d2d9127961f28421144204c464f8e3b212e38e483f829706720e1479d80772d92070cb8d47839f323d822bfc26b0c920dba068cdad2ed6279465883e5084a0ce41f2959501a20e2434087270e7a155403c8e712e223a346d240d1867209541f2813101064b1c897855501a215fcbb0934104d20b3c16d939b078e396472a86d51cb915fe310833907ca070c3c1934104d20b641678031273615fa3c1c3e504020db413482d9059e1e0c018857f878e168c06940d1810644bc96384d11706206409783c7002e03442cc8e3f1caa138c14f82a31c62) (q (ReplayFast.packedGroup 6 0x5e82c72c4390d0622ccb65862eb1c715dc2b88a8ab1c315cc6ba58df80ce4da2542ca850ae62bd219dc5110675637624a94dcb1b74a8c22a87850caa0dcac6cc6490c9a0dbac65d8cb08ad116e325845ab1af635c5b4856d1ad1635e2b9856516d563561f9911ab1a716bc2d58bf6b1a3170c1f998cf87a23f727b3c05b1ecd633653d8573156554962e19524b1970f9c0cf8055045163261f3972106e20dbc12996ecb18f0f44af458c58366447aa47c3f5223d1c264df80df12a50cee19d948e859b171416682368a171c24285572fae5e41a2c61c017002a04bac60c5db2d3210344428244ad3f0f94b4f58bf8092056ab67c0512d9d5b0e8ef91ef09163e2ab53d0ed0cc24352a28c04b2d9e02ea7d9c04b06e91cd6203873530853c9e7938f231f6604cc7a14f23826a04dc791514980f63f8602680b89e4f3f847cf81391e4d3f667ec96c32139447e2e282cd0471444e06f8b98a2230134a9b4f6f8e960ce4a284f538b8217a27a8c06f05093d3e7a98f6f1ea20a541508f4e9edf3d4c15182991e9d3d467a8829b22213d4e7a98f6f05220a747a74f6fa2920a4c7b74f53a23e444c14b8f52ad4306640c493289ecf0f9402a80592d413d6684e96a71e75154e2a9913f22820a8c7ac45538aa63d9c14c8f628aa70a6c14b916289b7154c26d58bd8396156ac5dc29120cd62e61f382132d6f4984b5b83c6b16f208c2f558b5a4961062b5ec6f722370f44b5e974a9f8b3f14161911ab16717141f887db8bd61f6c11d58b187ea57b2ae3c5c507e2571ac57c59d09d962b641185ecb15715cc57e58a98aee025c27984a08f371e6c20c58a787b6330294cd21d24420ad41918403253162962dd94fcb1430474aea589d804200540d757a5823a575a382c7052f49200e4019570b0d71014ac4586387e60fc463957c5823a2312ac3c3f52c3d1d66add875891ab5f1446a4803b02a200a3acd57f309e1d646aa8c9517be561cc3183e12841618e66b86a90d664682ac3d547188e0fe4193832519ae341c7adc6c107b2561a3acc3fb309e551cb7290bf29d202fc1e483e1064a618c3ac8c09173e2f145e883f90b9661aa3acd8633142340c696825d055e16d43548f5b2d466274403834911921d62c50d8633142172c1fc8d2119ea61ae360825d2d8a0abc1639581250261aac31ccbf183631ec64383f90b96618c469955ab1474a3c10658a1983630ac61c989f84ba54661579518b09f017c584570987ba1f4491393952e120354c27589d87aa16d4354881b2b0223041a98758aa8f17741ff9546b13749a43ab58998c9e0d7e1af86acb12f113429a5895839a0a241c5529fa67a53cc114437b86f64a7ac49c6a925cd62460cb8230acbf16ecb2f4e6b807639aac47c5bb045d6206c2a98810c5d6236079988b832608a29bbc47726ed62261f19776b10f013405a5885804e008409758819ce200ac097587f82f63532c2fc4e109ae12e2c11c259005a008c0f0838eb03b1954388442b8bb6134c215483390660bba02fd5bb00bd5f5612e8c9eadcb083c1088b9eaad70654ab5958a901b203417d524d8e1e54a202fcd9300be02446a3405fb0be61fc02f924d310a5b946b283f30796105c4139227104a48841f4956318ca362c2e58239303a065c2dd964f03660a2411880eb10b65ec2b72cc651e723482926d87f026242ac19882f330be0afc6b283f30796105c41288270fa2489c5fd80912fc639942da97e70eae1d549ca924d20fa1a9c352834f01ae036c40d87891076112cbee90d080bf61fcc2f81312dca0fa4855833105e65f547a680bd1fea11dc02f846d00f2437c84a866f2602211c3fb8286afab5f54658564f8b760fa4079964eadcb61fc658988117f6608c3e896e51ac962160989883a156091c198588187220e545b6587fb0fa617ab52c3f72d4961f61f094e8b06b05e4c1a57f988065fe2c3dc34f0ffd567e12e907ca99f567c21242c187a60b041a98347299d61e639981e0b0ef09748335425a84a0c1caeb58758baa594ac39c3cb079a335ac38c1c9040d4ef60ee9640850309349de8280b0df0f443ab586da8060bba287c7250a1e1562bbfd3292efe00c2adec17d2b7961ae469880b0eca1c4c1d35869855e0f4c3ff475987ae1d62b06c5d52c1a599ac33c017004e06b23a9d2270ea6619694087ff069a0b1ac31c2af07b64a043ff83472d4561863998742b0bf1accb629104b0bb0e4cb549270b0b741a4bf3d7e72499616684e84d71189615e2c0821eb0ab00a4011812eb0a7101c2ed984b0d8a4acac28c72d2565613e35182eab09b0f540bc835924e1612e2ed862f1e361b2c95958498e6e4d9ac23c051034d61161d682ec85ff0c841fe83e105fd610e1a08386a7ef162c9fb57c987e65f22c20c4ad016d144e28986f4b07f60bc3b1583d804e006407b583ba442487494c4779825a1de2c1cc7010b6205f41ae582387aa608c5bf58378a021392c08d24d248205ccc08583582fa3002bf8d2410e265fc2c19d7e324da558ac17c3dd305d60c61c993db24e160be46988d9305b5fb491a582b89ae0902c07c7330e8d0e9e1d38335301d60a61ff8420b04f184c3695825867e0e22c11c1792499608646087cf07aa49341a79240b037488490e8d992b260404c0d581f8b92366ac0ec3f30b96489420b8101104a488490e82392c92) (ReplayFast.packedGroup 6 0x2d1c6ab83f30e2618c41a68a3d07a2171cab388d9105a104c6514a3d991a56dc1cb979316bd0d3639687330e7a1cec346864d0c8e192c2118b471aae1c4c1a68d4132a234f21a6c68d0e5a1ccc39e873b0c9a192c2118d5707a21c4c5ba8cab1b0a28fc51e8c5f072208441f885c9083246948e09123104a209c12f834d244259743ff8239047620c406381bb28892dd61e883f3236a65445ba8ca718b60e5c91b9648a36b4cfc1f98173236a065cca88d7d0b621c0488d51b587e66544b8e8bf0968f355c1a286310e2646d4adb95f1072e1ccc396833916ea2de4aca836f07e6171c5a383e70ec21aa458e88d3244e589aaf8c7130e661cb46539951195556de8d291bf22461aa402395f0a36b56dcb9e91b4ae3b0f44b8e5953add648226c2c7330e5a36128dac733236a2fc439683390b6a3614aca83f32a9233aa8dac72d0e260ce4aca995119de360435491b4b2a30fcc2e39211a422639aca7c7d101a1653692e80d0b16f170cc5b9566b09f054c05c5781a34a0d4c89655138c96193489a912d22621254a138f56a9b716dc29a52e582e614ea3c5c5c50bd61e2cb24444388863dfa93ed27d1eae0a447b9527da29a3dfc459847b1f1147e61f1988ea3a35ddc05f83e1065946d6ca99202a23b6274ace5115a22a3d547b882911ebd445688e829d052e445288ed1210526452a7c7c29d22393d863f4851d1072112a79ad53709d932b62e195128c2b011c28e835332b1110e896829d2349108e93e8cad0c96191c326868d0c2a18c439d86730e7a654435491f91f1e46d405e91d10886108c1908f3488871aa45b88afb012a3dfc7ab8f731f3a011c28e8443072a4b9279ac0bd1e6a2a2404c8f7f1eae3dcc23d82911f1213447b051d199ce3cd45a451b5817e65341938cf119ce15d45a44f8f8d5247447c78501236a339c2bb8b48a3a35b148da984e9f1f3e3c8e884f119ce46d619384229f1f02f4cab8f8f20de0a748da51f98d52536cbc08501309e655c8e8d06f23a247e4ca780470a3a6566972844ab2af13c427b8afab29f41bc8fc835323695e0635480bf064e5b14673856b0e6633caa6dd321329a653c27e93c92a3e16342c5858f0b2216e4cab932127920cb4bc083e1041a082cacc8169076e536c1775957864265566788cd130662efabc0d3c90b9e0cb41f09599076e10041ff82ef0da65e0477584ecb2a31cf43239104b21b01e42aa55eb82a602fa93eccad0c9a1a3439e95eb24fa58568dd9615226957ae656873d0c9a46ec89a829122aa464caf59615853a3e52af5c07927420c94346838327bb5854a15527d817a44d48dd829122aa464c03c8325274132b632586470c9a1a3430a873b0ce61cf46565205804257aa211c3e108453cd679a81f7092a469279acf7f1ee611ec0f78f89110a3cd2830c47f03d647a44429060a3e749f42254cada40a65446518cb1195a16b427891f30aee15ac59e8caf2caa1cac284992f182a32ccc868534a3e7328c65884f123f644d48ff91bb23e61aa41a9850118ee323c19393dcb2a36544380994f191d654e8fd851d23b165466518cb10ae247fa902d94d329e323c656870124061aa463b83e1084e5664641840119661b4c3609204b29f63f4ac1594d8b6e6532c86c58b3219653629a85950bf144c6898847b2259652e39988b2a5a30f2c35492d0b29316dc91655e7802e005405898a2a78f579c356874f278d4e1606893850471651e93893852c3d651627c92ccaa530ce4a94554987a21aa4aa4973290430abc410955aaadb558c380956cb2870f5410f594180fe4b1ac9fc3f90479638ec7184e6af8f22c438f56cd905a1062ad3c5bb2b4d3bc61508ef0abeb00e4afa4f29829a3ca2b60c5ad2d8151fe1ea947e8a270494be343438686144a15ec6c90579535e14d94d68fdb01cc3f6560987f25822222c42f08894faeb6693eaab570f44ad555c58b965712a9ec3e92a794f8603693e0a24b01f489247c3885e1f0a6d9c5ad1b6535665fc856517ed2d96c9f8d590ae62d92c9fc5770ae22da2c92c3cf324964f6589856d17615b5632496d4a9b316ac3e048bb8e6615623e0c5c30f8217a20d2c70f2e52069445d94d90a7564ee7bc848f1f2164e691d836cb26f0f6c3aa593589d2132407e593387b20882c98c1d1275964be2e185c5183964b61e8933a9b5336a42f45927b24e28e42b28a32b2570664134836cb253007c00a80fcb24f15ac2b88a60b24b4f6c110433b83120ceac91c5c30b8a170463859218b5a17a2c8fc6552555647608398b0b237170c2e28ab6b2330fc4b0f591781064c9290dd531272a0ef490d52e387e24b8ab82c1072e0964562cc85a309d1644e2ea855ab22314ccb6958af8b2a62bac87c08508e96436b299296b2171a0c31758e3acce11d2543d8e3150d32d665a8ca50aca329a65ac5710ad632d2c84cf6708ad641e2e18fe2b20b0f3c7f159038c2611d2c80c59d0b1e14e2c7fc3d9043d62dec5b88d6aa27544c2f558fd876a0eac1b758fb832a08329d2d3a509d963e62f68fdb083163de013801901f163d60b681a8b1db094cc7658f38a861182c72c5990b46138a982c25531c9142e1ef9304867b0cf428558f1892e472ab43c2152d0d62ae1f282d931e12a1ec558a86b1e30dac11458ef879e0882c76c25705d163ae2d58d60b1d322143a258e787a2))) (q (ReplayFast.packedGroup 6 0x166422f859f0e261564326874f0e9a1644129868b0c5e39c4015801d300206947528eab0a86298428f851d1c025304758446581260c5c453864d087e1d3c3a6859104a61a2c3178e7100560074c0081a51d4a0d140458eb30e7611941c18eab1d6236b4b00446588ca3aac7588e1f03ee190428e860688cb3b2c75f8e210c8214740f6860681274bf418b88a70c9a1a14277845f087e1d3c3a685990b220f042cf82530d1618bc738802b003a60040d28465012623bc4d18095124a1b8444d921d2b2625fcc5e8a4f2eaa50944ef44658e962972049c6670d72019c232883f250a024c39e873b1dca3c349bf8f208127117c2cc859f0ab2168c2cc8dcb09f24e74017801d0056268c64086a7149e23bcbd88a490aca024c2238ed699033a6c14b8ec4862f229c21f8da11b9a0c5c97e834d0e960eec1d985010cce019c232883f08be10c42cc859f2b3215646bd86bb1cb21a9c5148d771aae4e3438a9950862f1934437808b087e0f0c1dd874b280a0c5c6d68cab0d8232026e6c64d10de39726d0cda1029638ea453c64d114e52746e68dc2a93b193422f85a30b3212dca72886f1e0244442764da18b32117c326886f1b413c061e183b31e0137366db863d293a5e046e4873d1b995e066e38db70c9a117c21f874f0e9a16642c8859f04a61c4c29a8dbd0ab214742a18d7d14c252de345862ea93b36dc21f94c11b3e36f439d8db51b92150c93c48a78e9e1ab221fc8a7087e39246d384891ca136ee6dd8db91dce126c7744dbba93a36ec2408dbca93b12142448ef89e03053c0a982ec914f229c03b807907760f041c24da18b4613b2453c43f08ee229c21b86190c42476c3478f011dda11ec76d48a788ee013405c83c30b46229c6d096310292034a453c04d08ee02ec05c83c10b3e094c01897811b4258c44539451038605c26d0c477009a02ec21f85910b3e3684bee949d296d46d67748f01090646d2bc0c43f08ee054c9518da19b425e0477484791df15e06246847b1dcd36867688ed309023b5a453c3c3076609c413b865305d910fe21f8da11c85003645188a711061eb400680e4a88b4bf4752443f84a61d343a78439087e18bc33d9781091e124c24b84772f723714a228db0af73452477c81531d5510febc08493092e10fc23b91ed2f7201ec6de57b9af7201346de57b98c26135432984751b4e10e41e185a30766094c8a48eeb0176054c06982ed00620cec13857819caa57c6129864d2be149f603181eb24f95abe3a7874d0872642ab17c54325b958566dd84991b7957c63a7874d087260628c3c05305b2050c8c355b789161fb2446c6331119544e36a9102a97300d409c809e8f03122c032878090e321c475f52fd8e9e4bf2a22c74f0daa370c97ec2db2f7149f624b94b8a3fb3c042458dbca3e747cc6de8ee908fe3b5a8f9d1f31b6e122476851f388f612546dc51eda3da3b5c2478ef8a3db124c24c8ed2a3d31cbc2ac51dd9c92121c72851dba3b611f42438ed6a3b73ba42498ed0a3931d3c3a68253086e196431751c19d8a586475d51b59e06586477c51ad8c6e18d47714fe180f23f828d2c63708fa4cca8c9c3e30451455628e86410e0545462a1866b0e3d3a5e0258e96a29b1b04275513189ee041c82c512d87e217147f1506187b61aa46d950598b8a16b43ed4fff8b8a36ca7bfc3e124d50d361a68f7e9f97209c4158f898fa2489c4118f7383624902452c5d307fe0912431c64532b11fd614887f48c0f519c2a286070af61c0c452886290cf01dc02588669ec33d847b98f889f3b4a84a5947e78fce52ca7cac47704ce3dfe339868e9eaf453414b82911ead3dce8e4849523d13d867b08f9508fe475a7b0c47b09123dfa5bac29129c12d1e01c962e947b07b42a2857a946f0b64b5748398cde4bf2234c73d217d099e41c846904ce0d34325864d0c621cec39e913121a211ec02391ad23da3d84a594839946e110a30ac4f1196111a62218a3708d21cf48f444698e7a46ec39e873b0c960d3422191d708f2464c30a846923fd18560a990e088d31cf4326826708861a3432591d7226a011c05e81e329c1110e325873d0886475c39e84431f2a1cf4346834d088646ec133864d0e7600ec89a906129c247fa221c267069a192c323864d0c621cec39e84431f3612548ec4443888612548d281f723ba44b401c94e088871aa47ab8f9d1efe147475a804723e5099e1a6864b0c9a1a3439e82670886585424a873324f9099e39e873b0c8e192c23491d7085e28f43268631226a47fc8fd824b0522011c1a986a50d52464c8aa82670c7e1f943f491fd0e6620e4a13844b23d21be4333888288d328f4325864d0d1a18c439d873d168e1aa430a91dd225a5e04148917522a24e74794863f07063ffc7e591db20b21ccc034803f284e099c8e487e50a8a199c96d84688c2b2d1c3548a3d069a1cec39e873308f618c4a1395130c2a47b25a3c34d0c96191c39e91d908f628dc8f54a3d869a192c39e91bb234a12547b9834d0e7a46ec32591a508f646b451bc733284d28d6834908105263cf2211c04704cd0d36346872d1af61c4c39e873b0c621a3432686470c96108c5a38d570e660d3451e83d107e62dd46538a35146e0e4420991a5238246fc89188250df61a9490e965d0ebe20c46c2c6bd11052dd639e873b0d1a1934323864b0846) (q (ReplayFast.packedGroup 6 0x13bc21b8439097616d42f48e151c9523d64958a610ae613dc47a892e925715942b6892b09ee23d605988f49c97293c2b68e1f89ee249405988ee9c2b385421e93530e56297270ac4ef086e387c5248e151c4f1f44913969101a1387e70f83dd0fa2489c7b94e1f89de3856469843b087a4d4cc058a209c2749b4b134e0f8fa2489c0688523248137b621b843d0b6e37b4706c5371beb1bdc0b996fe9bdb10dc21e94da9bcb5bccb134de18a3a147cb7f4dd9886e4342225c5230895370633b864b0d1d36c60be8179175d368e6488ba702f62cda04fc061026e127404f49a980c600e40f5829d0141229e20192c690e30f6c35485ad0ead1fb61908f7e8f0318f4a20443f887e43b4870848321a914be29790390a8e4372297c5450a86411a295c52b202a1474810452b8a42147c86644678a6e550c29c443f887e438c24390d2887f126424090d6861b193c22a852f0a564f1c35686b30be21a7428085db0efa0c9c1f093ec80a71a64c1386ac80070c3472580032fba014c32c805b2ec1014e00194bb00064724bee8345087e145c02984b3096212943f68db51d863afc7658eb90c6a019c2338ecd0d023a3c14d878110e11fb60018053094a12c425983b32fba0f041b8819d239210fc45386811caa26a46e38db91b5e18d414c87ec93530a8c3408b3d03ee3c247748e950c6a56da453c00300a612c445349a383ee3942453d2c32fb9224e1ee87b92c4d1cee74582991d45119e372937526161c0a232c4a925450c36277800323920c34af88466861b000cbee94bb23921cc49614053a546000e00180532be23a9c02980032be20c34277874f0b4616643a592fd1dde1b5c6f28ef280a7014c2328e548ac30c1cc8a44658db60c360018e4b00a61a8c2b0873b08ca3bb41868dc088cb1934af88db9096e53944378f0108ca3bca39dc56100061cec77688930d16000c75c864d0e9e1d34129862f1346094c3a6874f0c9a18bc00e9489005e00ac7388003052e3a9c749939d28d60a3c6f68dd9064604cc4774893811a0eec1e08673106f19dc1c3473babe239542b0c5610e76392a3e2c07728f91cee0018e4909a639722b0c6d500a5119602686b90b46166479a430d812638ea029c46500a504b62b09275255d024e25681532291014e4538eae800f0f0c1dd929b09a1000e049800308be1d3c2d1874d0b321d2c1298da3000e1934338862f003a522436984e506260c3409683bb0e9629744d4897e800f368c3e28003000e3ab44538f0f0c7a10fc33e8e991126461c6fa8de0800f368c029867d0006229c003845f0b46166436d8e9b0536370c39d84e480a7000c4538da30f8a117c21f88370626014c894883125b64c0436d8e9a80a70c4c6ea8e8b00a6001c001845f053636c403a81412c7d37d69c394408f8b1d3c3e28edb0c9a37d43568edc9beb1f1476d80031da6117c3a785a30b321d2c36b8ee11d4a379633886d3061a13926d1c45f00066392449c45f106f168c98c47c580063b4c75292fd0db63b7239dc04d00ea051cb1f460780da4f4a233c67131c9024e0018e4a800f000c4d1843f1946117c3a7874d04a612e432694b6800710fc72880030c0e198400394c11c864abc9f3888f25b64f346fa80931c2e0e0c9808dfc81271984b1740078c0e19840018e510126117c21f85910b3e14d48d6873b1dc61a24447889325b64ac49e68e23000e148470387c5097a36dc6408467068a15a41cc8eb6800f3b8c2cf85910a6a10fc1d983c1194a12f43e28e07000e3ada39dc6070006394477f859f0b2214d4330843f0e76147428f8dc71c2a1f149578e2d111e4b6c9e6473b8c0e000c21f8661253a4da2003c37106aa3242001ce510126117c21f8003097a001c76d8dc100ce1ceca6097871c1a1fac0f9851f041221947618f15052e0e0c74c473b8126001c76d80031b8200ec728843f1e261474b2d8831106e20ec96d86f30f4e4cc451e8f151c4e0e0c74c95f71d85001e003809300063c946da92fd05361cec74786d50cfa3b22003c6610126394422f8003097a10fc15182991b6e36bc00394c12f0e367c28f8d74800f36dc6e3851d1b9a368c1c187448007024c00194c11caa37940038e05053237f470092fd0c7e383c36a8e129bcb024c72a8eb71dca0a647488ea50c7e1b547704007887e024c72880031caa1984417883125b6001c6f287391d9d3796b178ecc800f10fc0498e51009a000ca4c83451caa20bc41892db106e1efc0fa93b9000e4f4a001c093000639523e2c077009a0ecc2c88201310e4ab40a7822e8007000c76582991d423ac497e863f0af33c5c36a8f188007000c0dfce35053238fa001c59f0b2214d400180930e89000e3308e51087e1a041c18003279a387c31f93f91c564e646f240038b3e117c2cc8e510706156c38984ef087e1d2c41f8843250a1f14379857900e23acc772851d0ac2000c0df4ee5a88a3b72759c6610daa3acc28e8ee10c7e3a92759cdcd1c7d15e61c18eb31c3e1b5431f8e2a837f15146cb8579037e16b43c54eb39c3e4bf47144dcd83de519a6e5c6d51e0d36b6033803703e202826d0d3871fd9320665287011919222603988888cfb1d3c3a583090cf9229e3a796028e773b141518dc28ccf1b5472c460781263952232d2fd1cb10c5e9428446834b054c05e4093862e13ec18b809308ca) (ReplayFast.packedGroup 6 0x1c048104a638e0241e2530c52b203528eeb1392692b2528061ef955293fb1034ae949f38672101cb1549e7a15e3cf424590b493a311fc7a349ab87a2553a3dcc3d70f72558a4d3d24b2ac52696059820c9313497410f4961867224f61fd838492034a0c2f648fb87ee1f02315c4f70bd5089e47d8a1112020d146ec86210c32009400e862b086e10f413b8227135624ac4b095a714c61c4438090bb20f20a4412e90a7212227441908554844f240411384010eee55dc21283e10c3200741a28277125641f449e825d1281089e113895691eb24ac4b342278c320074480834504ee10e43158437087a569c38889a5044e29ac2b2993114e5089e480843d086e569c2e182270e022922113c98912020d143158619087a10dcad38711042616b41eb8e5f221a1d5411388cb24b6208c2ea88f4934b43cc859835320e1262648083451bb2383430c84390c5628ec4c4965714661c4438090f33262649a4c4ce0d12a1240648089479c1a28b2480c8fb1422255c495890113e649240ca8227041a55dc05f80b3076a0ff4ab5832c92673cdc51a490187c60f7c4a348fb91f627cc49983d11256240449e8391082a57a41f989392de2259a4afc877244e558a499c3d111f6240449985ad1e2610dc21e95a712ba269c4d285c12ac6218447a495d87221062499cdd9140226ac1c884152bd20fcc4c496f114ed240647d8dd9086e10f4413922712ae240450095a72ac6298a480c9571056208c413922711f63c4c21e85ad2e961bdc9a588f50b822984ab189fc91eb38344f38439086e17a42f584ef11ea12ea47dcf131256376421b88fb12c2257c2d685c11266209c415922710465d2c2f486f70aca5a0c4ae48f591ea649a47dcf13087a068c4808f350dee06542d684371e423c3c2e088fb14c214ac2f64f219e422202787c4370bd214ac5244901868a37647068a3b1e1e240279ac5ad2e962334790c82d12653c662b285e893cf28e4c938f529267639c1e8840f125624cc4b396f1301224e2499c3390c421864012801d04260f9c0ca97bb06da000ca3b92511e2a24cc4f34f15880e5d72789c43932613c3e05998fa9e1b1df43a14f01836617ba707d5670e26383a776d59312fd3b9626b85fc9dc30c8493d49519256254276dc7110e91270e35489c29dab14bc81e4ecf87fe531a738c3fd25d538367388ecf090e383423b86210c3210dc34790c69d9f10dc706843921813836738847b092610e470690d69d8716e42fc4ebd8b16106a758c77d21ed39c630c84770c421a3c21b90c51d6210e486a4863808e218a707c439087a517a46dc5d71ce110b621c843d1175089e313861912ae1ab46ec8ebd044e16ec2c985910b1611dc31086190872009431587110e721cfc1a28901085a435487790f5216643b435386a91112270ca619088885b10f421c85591492159452742279d7a189c30c89570d5a16ec23b8439085a10dc70790c521aa43bc87986a70d4a236c52485230df2406c1138fb50f0220c4441866b2d4e1cf487a4e0f8b7616a46ec802f004a007421b802b11de5ec452484f70a5615cc7078227124a21dcac592272ac627ca75ec6270b16188421c802f004a10dc21e84fb0bfe4fbc713811f09761b4c0598767062615640f0838a9d6729242b9892492af24ac4ab4ead881248ba6ecc92b1bb216e44ab4dd9a59a13e451685f1887210dc6ec8ead1d7a17c2756c4391c9211f47068e548be33ab42f884391c1a10fa2f8c43b087a17c42f985a69d5b37646f6c43921be11ec87b4dd99bb210e421b8dec925724ac21c84371c1a3ab486090c7090e4312756c92b1c1a3ab423d8eb188fa43b2756c92b0872383486b849321a9383623b86210c321a3a6f6d0c1090243126f0ce1301a136ce12782510ffd29561fa913092674214513492b945a24ac6d98e0d14aa37b453198331bc224047568a63043610e4017801d086e12ec0598933035205ec8154ead9c1a37b452a8a633066240427d8a2c9bdb29546d9892b1bda3ab46f08a489d5b43842f990f69bdb36cc6f68de11ca2393c2e7925a9bdb292452acded14a93a4e1ef8e91867254c252ace0d14a939c621c843d2c39389e27d8e709c1b24ac2da8e0d1c1f17ac2df8eb09c1b36cc21b88771c1e3a426d9c92b145a0f742da820f085a376474984fb125e236c4778e270b7e176c2ea85dd1c1a17ac6d98a5d149e25fc43a86a70d4a1e2c1fc85650a0a1c5438b95ed109a2144081880e9c4f24ac6ec892f0b6a086c21b8eb110ee1f449138e2701a249042de8a490a423ab2758c439087a17ac2e085c3149e587452e4ead9dae3b5492d4e0d886e16fc49585b50b1638342f588771d23389c5244e0d9d2624ac6ec8a2d086e10f427d89013066298c70697289bb33a446ec84370be217cc7218e4124b53a663eb817301a13a4e4958e91886e430a495c92b145939c621c843b0bba39c2745c7d310b2149a738c11d09c9387e47d85e89c2b0fcc20a492f805e009400e802b2f6124ae495892f104e3852480c9010122280270ac4ef087210ec52a93211422639c84285cf09c6297436889de925f10dc3e892271c4e03449208a491c1e1484862492b89de10dc21c84bb125e24ac43b87d11c4e2924b238e1e930f13dc477492f8b7e10f421c88bb11f717042e285bf09de10e421d898709ca047427b88fa9257))))) (q (q (q (ReplayFast.packedGroup 6 0x26c60328b46931f000c31c86351d0d261eb0a849d093e3be22b0c56109a125fe2c8859f286525d630d86ac92cf000c1e183b32c1d22b60018e3088471b943219155115a1e4c354842292af0d4c6464951809601dc10080b6929b0eec1e08713070d251e1f883cf0b5e250eb75822092730e4c8664937a10a488cb52492f89ee3f8a495c3bd075e0db248cc05b28da5244a3a44438ce6110c347490581864eda470c25d0591222600e80ed27c51bbe81b8f3d03ca404a35ac01d1d2e00c4319c0e7034d17c66d88da2885b635c216443d803a194cafe443980324d6221bc6ef308510b66b58d6f0ad22db2113c4fb09810076113801c85f3152c86a402b8796104a012c11b2bad007689885f1125600ac00e88e105f2259c2d683d109ee009200ec42d11120072012c5c300560fcc7f1401d80561ad417c892f07e6170c21e85f10872009400e84370b5a0f4405a84bb09de3f8a216c6f7085910ee41295e8885b0be401585ad2e962304465921d104610ec2df842d14e510ee01586b51c1a17c421c8025003a10dc2f584ef087618cc51c443b85f2383c27b890480571ad4495802b123225342b6857305f2287450c8a272e9e22242e189eb0dee0f5c2d687551182232c9108823087617aa46dc4f731f11ad60158937142110ee46d8439087613bc27185d50bba1ad249bc94105f224dc2d68939110220b420c8397136125062d698d09273236c21c843b0bd217b42df84ef09c524be49b857314d523d627b85ec91df512c43b47798236102436fc2b506460c6a313c3cb0c4d1ad60158919144e25d492c8a1c8c4f0e4c20a46198bb23ab22f8c5f1125e0be430c802b0efa37b22f8c5f10c3344c401586191412389c01582f9144e25d41fc891911b610e421d84fb1442139c50e85ad020215b4af646198c4e28b446d84390c3213ec2ff461985f2178435a94fd0c311ad621c88db09f6139c08f810112fe23ba313c5dd0dbd186631386190d6a00ac3be8eec8dbf085417c88db1d5a389c52089d707e625442d686c11cba1f0492d85bb087918861e78e14828b0a74735402b828a18841938dd9125e236c3bc86df12fe00ac4a388f5128223ba47ac1450c420c9c313861901e21ab4a3948ef927223d44a1921f1b311de6aa3862191de1de40a283211c7218823bcc6df1c96084c3108dd9125e261c3bc86df12fe16b42f58875243a2974aad89de8c4305141f088db0c4e188430c8025003a0c8415a89470d5a255c4c747799bb224bc17c87791bb2261c497477994ba1de44e187791bb224bc2d684eb07ee277a3bcc14511b61de2725cdd9125e13dc2d688f5005e250a4e1c6c113bd265e04a813c93270feca55428f8b86556a017c3f7229900ae0a28773005e009400e802b051d251e1fe832124dd250608088db1f42250a48ec0f105cd05160a28940916b0f64bbd443d9c1a247209dc573027509d68b28f8f1ed105164e18dd9125e0be431386190d5e0f8c1138e4b09de009400e8145087a3d941968307048e09d405a9115132510f66ec892f05f2189c30c86af1c9613bc0178025003a00ac0a9832504ea265c1479114828b251c1f18e4b028a13ec7b24145887a0f8c1138e4b005e009400e802b028a464c0d6850b08420ffcb03443d9c9649742dd927f029e054421b843d128e14d445a95f8a4bb16ec1f1802b2d6149661fc961ea2b31e0c14982a122b1250636f8e4b09de376449788f50b8625024c9c993325e418291ad4cf017d250649589409ecb236c21c802b1eca5ac2410c3f7104129ce2e185c114e547d6c1d9296932f264c4d889970d52170cb314f579eae42fa8e4d51d10e13ed608f84e69d670f8cab24e4b9bb224bc7258eb309e228b2759ce4b0c42186434786270c321ad44e18e4b087210dc8f191cf1f6a47d2725c6270c321ac47598dd9125e261c46d843b0872139c51084370976376449781471c96427a8d6c5c320c145260018e7b1cea14747434145803a00ac0a280f89c3f0f0c70f51319bb224ba519c5b10a0a05f4ab6491d946615cc48e50e587be50823aec5c30eb9424638090309d5b046c7564f19b136564a789c3f12e653bb64e191049d67270c8724e7187de105a70fc00305d1293e1fc87c0949302cc0ae498fa8ee0ba24bfc5c30b8a263a4abc00307860ecc19082e8924b0c8473848db8d721b7c31386210da6255c12388db1dda235c3f088231bb224bc2e18439086e10f44bf83f9047206ccc898a4f2c3e2494ad38a490b563c6246dc6df14b922262dd972890bb0f8c21046df9bb224bc17cd0912f3a2844848840d0bbe091411390911c1a5f144ab89871e2616ec46d85a903661cb4b4996990d723acc70f887510f62204404885d0f3220b436f86e105f2293a319c0b509750e7e08d88c485f3170431984191492141492c854f1112277c1f782f9073e105a2f3c5af0bcd4336c8c92232bd14246b498227005e009446d81e10e5a00bc012801d00560a3c1c54a399472247281cd223210925068308940947315b451c502b8b5e0f3c8964fed8b5a0f448964e1f9c3e17b27edc3392f7537b621b8ded21a13ed623e8a2c9eff10047bf49439256250a49cc92b12713dfe3bb95769ea73f6c20a4f13842a3c4a2f3c5e7250651fa79ac3f5328d3c8638796829e271d2cbc24f0fafc65504294435d86ba23341d0923494ef) (q (ReplayFast.packedGroup 6 0x39ec75f8ed70af2199c3d088910cbe221471289a905b9197e0018e7b1d7e0a7c31c865f1e15199e00186831cf515e60018e7b1d7e0a7c31c87e91dd1069600381bf049639a40d288ad0c7215e475b8ed1053e19849998891111e225495092db0f4a4ad49e695f51c0e388c4338db68af338fc31c829f29ba15e44a68eff1dea1a0c333494d8c7236e43f4d33311221a0e942965c8af315e472446679122197c39c8ef68af30a7ca4186390cc24ccc448888f250a4b6c9e686670af23ca4700466788b6386a2bcd4411b9d116e0b4820100963b7a0d2c8ad037e0954b5780070496116c0d285790cfa390c14f86310cce3ad43f492a10f4a2244957865f0cba371478e927d110a38aa333c2bf0d66199c72e45799d6e36d402382a10cfa3b2432e86d5025a3b143278eca88b73a8c00e81bf11661a0c003825504961a143a7859907761d2c2cf829f09a232acaf2873318261d14b2997b70e0a230464695631949001e0df824b000e476c22d849f092636dc0d28ea488b7476c76b849705bb15e46de4007849606fc12a800705ba5abc3288f0308b615e60d28eaa88b7261c2698dca85bb1a1477491fd236a1b54783867d1d55001e24f84870932001c6dc8ee72c323bbc16e86d51de50b7633e8ea6800f126424f82dd000e261c5048ea8800f134c0038dc485bb0954b578651093e1b546e18a6b000f001c0d2c8b3141206940a981d127b906fe1258e6900060f0c1e283b3078206fc16e8579130e25344bf845b13d636ac6de8dc7092636dc32a923b061a4e8c1b68d9f1b86367417789c293d7000c1e185a3078a0ecc2cc85910782167c24f84971cf63c2476b865524760c349d1836d1c163c0c1778ddb13870d441618c7492ff3afc24f8db4929b36bc24f8e9488b70f041dd894d1b7a121c22d8db9110a0e124a6c003037e127c2458e7b1dd200e4a59845b0fca221491c93d71c4921962e188c11196487441187630db217aa2bcc24b00060b747348e3f0af236f473d8865129a25fa2bcc003037e369c71881f71de2253431c8e491cc622144f542dd87760f04734824b05ba15e41c2473b8172108427e877c8af3000c39d83b30782219c1b689c30af2290464691db110a116a2bcc8670b3e16444e1853700060f041d9836d07861d34388864f05d215e40248a3918ed15e61d9859100ee16641dd874b017210843be84fd0bed0b7612582dd1c7e15e443388ad1ca229746fc898fa56a07d41a892b892ff1ce478545799ca238d471f8e1b00de2bfc721804f247625fa16ec24b0006168c2cc85910b3e263c2bc8e731cf639b414c82dd1482219c70e806f15fe0a1473a8499090e41bc73b84d32c323a1436a8e8085bb000c7398e6d053239ec5398e1d03de0b72539c0031d0e39ec1e083b306de1a142d185990b22167c43385391bf6148469d84870e8a221473b457984961a142bc8a7310ce29045a38745110a361475085211bf92d1e2c8859f0782219c29c8a4100060ecc1b786851a7663a45a34d85849615e452e898f168e32d6a6a8891254209940008284968f270c8ed4a7394ba1a144ab8745110a3ba4a438ed71387013c9ae820112fd15e612589c30af229744c789eb9c6a3d4470d457993d613bc2698e51092615e47648eb70daa47022bcca5d1c6a386c33181ef29361fcc958839914e60d4cb0c857893d701ec1e0800307660dbc3a7874b23da013c4f5867b0da62d1c64091ed2822108c5354c81864602e25a3c95709322d1a4f5d1ed009e1a142d18745071a27acb334a6b9e06126477d49c39386092a52ec29f052a3a3a4e1d1dd1c9238fc7288e350fea386a41bc8371159255e75f83531e1120de52e8e3e8ac33bd41a98eb8849739547348e3b04961cf439f845b00060f041d9836f07860eec2c8859f0cee3ca46fb868f05de0e2432588670a6a29042118edd1a863c0c28e8f1688471aa4668424b9caa39a4001824b1b6a36ac6de84430e7e37246e3835308b619dc6fb868f1b86192c2118db688b70eec1e083868497395471d8e6908861cfc12584ef106e116c6dd849b09224e3c76b445b90ca116c651829d05263a3c33e856090cb000c1e083b306de3afc784829d12ad116e2cf85990ab2000c1e083b306de116c14e8c8d194e0d4c78f85431de9116e2cf85990ab2116c2c88ecd1d72150c6538d7d052614d46e08e8e88b7000c1e083b306de145c4328ecb0a4214747028eb700b2116a432c29d03ee320465a8f1f13863bd241bc00307820ecc1b785a30b3216442cf8e731cf63a1c74481f7093620dc2ac8e7700ce150c43287011a7920de2c8859f271e14d48a48d748497000c71884430496192c34783c1077620da125c74f14d639f41254a6b853a38fa125c59f0e7e164429a800307820ecc1b78a6b1b62397c01c824b07761d2c1e083530c8652cc6408c97133a32443f291f30df2134c6c281f70ace2cdcb0b8c929b0b3c0c78386a51b0936c677c8efd31ba3b4a5a3cebb06a63bf2539ceb706a63b8a535c59f0b2214d47658c811d7e3adc24a8db494bb0d4c72f4a41800629047398e8706aa37ea520d2e906a60d5c7024a39800639bc6ea82c31d5d28b65fa8d4130663602513d83318b128760018e8906a2385a50cc6550e892846a5892f32971282631f856093d7051ca9b49df8dae589a4ebd59d040d270e03384892879) (ReplayFast.packedGroup 6 0x26dc7528faf1d5204c412a8259081e3eb41948403070e243449d96810fa2209cc73872d135924361298fa91ba6186c00d8257004618b40148d8513360e4c1a9890d1f7656c43884ea384263a8a754c9b702623a9e00d802901f23a9a21ec43d212d3a9e12a82531f523eac1488fae9d4b04c400d802901f1397ec0d8824870b0e14531d879070d291679681ef1e8928d685189c78586419a4dbc9b7134126ee4f78701148926de06a81310c36095400d80230c5a094c51a8f370e1202d4ac595b10e2226dc4f78a4504ba298a4dbc61b0c5a1c4410989b7138e0e4438089bb1cbe3a8e1fd83e324c128d651a86290c36094c83482c30d5e42da51ac0d50262186c12a801b004618b41298a350e1202d4ac595b1136e1c444e38701217510f612a8253317641fa18dc403056a0c6c10983e9078e0cfc1a0843d01d603cc0184ea180fa02149f74e978d522b423ddc13d0f7617aa74ac0911601255e96c899085a70ce4169874d0006387c4ab836e9d1f007c00a80f69d13589411c4e879e424a8cb9e4e55803e005472a4e7daa061c4273dc5b1103938761f896e72e091dae3ba85d10e561dacab785fd0b1a387273bc3f1079e484a73ac1b70ada447a739c11d28450076204801c9cdf16e4ab74e6daca62092735d74309ce06cc35c971e9cab174c53581150485392e2b685e89c530f8c2dc94eb1c52106a724c5dd1c8748bca4689b09c6317046dc4daf8a2207542ae4027804e00846d74e2d8ada3772715c5cf0abe1574269858d0be938a64528dd52cb1389e1e896be9c4b1e54ab14e2388d6644a21ec2b50879388615a86df064610f618a925f087a0b9a092c2b501d60494ac74e1d89a6156270dc3cf1312188270bc7d1244e604270ac173329d383e29c95ff0a69383691085ee9c1714249a9476b8bae1daa704c3f31c0f0f2c2da9830803b174c9b2801d0489381627c85fc9c031f4491380d124ae1d526fec3f32a4937ee2dc95909bf316cc0c18f0e885306dc2144ded8d961b142bd4a11892228423f2d4b30dca1f94457871e91ff017c47f4de385be1aba6edc5db21cd376605880ab00611126a039352808301042244dd58196014400e4dcfa45e372e1d5822e9b93187419c861f0c261fa26e3d6a92b7d371639696449b871a6433d857a9b831bc496487109b7b43a47f481371e951a4e1089221109a206c11d80c90d2620041594dbb87a260226dcc5ab0bd122fe06888bf27290f061e083b300060db43884db78b9a50026dac5db098e1b14274401d803a48c26d8c01d2bcd36be00e98c89b570074b4f4da9803a5c826d3c01d2d41367e00e98a29b3b0074b5b4d85803a62e2652c01d2d9d31d600e9450968f0074b764705803a1c1257fc01d1f8529ce00e977e94d700749ff4a5d803a612a520c01d30a528e600e97b68d9f007436746cd803a1b32146c01d05191ca600e8728943b0074b9c4a09803a4f3a4f5c01d2651049e00e812693870074b3849b1803a59424c3c01d27d525fe00e8f1a92af0074782494d803a55123f4c01d2cf51cee00e966a83b700740ed4721803a4a3a340c01d252119f600e87208ccf0074aac465f803a5582319c01d224918c600e94288c5f0074984457b803a18ba018c01d006115e63318065053a4f643318639053a4bc22b0d4d71361138e2eb930282930524a9b4461809e12a422c430d826e4bba16ec05728f1098e2d685c31b51092e28281bf8b6255b20d2c04f08ad001e13182dd034a001c0df824b0d0a39a418687453296168c1d9859907761d2c230831309ca19f479280790ac111862d1859909da138c03f94df060e047ca378f24861b007412a868500061d3c1e185a30e9a0f141d9859907761d2c1e0865524765abc97c862f06da196c388851708c2020c27684e3061a4e8c17794a91e4a1586027873a88c3000c2d185990b22167c230829f1cee373470e44619d723884a348e0484c706940df825504c65abc32a800307820ecc1b78007191a0954b578655106d098e00e82dd034a001c0df825504961a14001874f0b461d342cc85910b3e098c73b866108c20d142bc86810c5e18c4999888f25b64f342b045798b3e168c00185990b2239dc2bc8e730e9a1d1432a923b0e2237ec28b81f5289e15ea230c1bf05ba098c2cf85a3000616642c88e770af2092c0d280070d0a0ecc1e084610e26156469e99390e89118600e81bf05ba098c2cf85a3000616642c88e770af2092c00382550e9e1d3474486810c5e18c423045798006150c2a28e890ac30e0c70e4263834a001c00183b30782098c91d836d191a00741258639037e001c3a6874f04aa069413186550c5e48ec34082dd0ac263cc75c83511c11158650e8ecc84c7007412581bf034a0954342874f0e9a098c328862f0d021d12131c24b0c7206fc16e80070d0a098c77786612666223c96d8745279a0e0c714426380060f041d9836f049618e40df82dd034a001c2bc85611482198499980591122223c44a92a125b61e9413193cd1c7e007412a83532bea378c7168dc7010605a410080310c6602da2bcc00307820ecc1b7800719190b760d280070496000c1d983c11cf63afc31c829f0af23ba4999889125424ad4705923b05b915e612580031cf63afc14f81a5000e06fc12a83b307825abc32a82dd86de255c64641a5800e06fc1258003034a))) (q (ReplayFast.packedGroup 6 0x243620985b908360d14129907704aa423c12c90b906de0a4439f90fb21e2243423b84932476432a3b4c6290c463ae43b484030da53ae685586290c460c2c20386d29d5318a430d8ea89d6f11d42734eb5879e0fc42e2902b082e04d4b704ea7879e654a752c3cb125d397600d8023005a00a427b97b09cb70fccc83444988d611224eac9d50d82288a71ac4f7229938ce1d5825704a625d4177814d1c1726846fac25504a624ca46ac8d52b2525d631489749b730f742d6995306ae446a53bc25504ae096471990951c6a532a51ac99107ba16b412b825307c2265419082e731da03543519388942b1bfc37d8610940b1f4443b8e2c93eb0f3c1f885c513d33f2c20b493d8dee24f24f0d8b524a5274e12b82591cb639741e349cf87e2552207ccdc501f103fe07f8ee5118903e652c80f912a5271e08e89b789fa495207cc40f01f2094c4db86f706e605cc06889bb8fa2209cc7349b78b6a63524c1c25904a60dbc6fa836c92ef1cac705496f946a3ee44e38fac92c726dc1d0983892b316b4ba54957af3210524a2c3cf27b65df22fac5cd0be924f60b999489263170c3b149278ae636e2473c5ad2235239647288e7124d239675288e513e9240e1fd890292431714b8248218b96208248ac6a9137d241e27f86b69207240c48380bf04aa096439e838692231d8c36b85ea920f0954129895692071aa4314861b0d5e428a47bc6a9139d239e4888183120d237e27c932091bb173ca81445d89fe4c82209c02d0826006c07c88dd07c6069c3bd861b0c5a239c2e98e7d2a0617e422e88f71222241c493818311bd23de75a89f512b205e446f48e781f2104c49e48dd81f21deca7443858c52186c12b82532ef21ab417740f9882603e446e88e72a4e24544f4861b003600b43168711035a0e1450a48df9376408246ec8dd01f2248246ec4130c36006c016862d034e23743888ea711be25144fa817b2efa258c3e888f7104e639c50248df91be05f4472c17912b1237e81087011b8a278246ec0f9082616dcab7952711ca237446f8e09120524862dc837711d523de3ba8930870b05f453b43298b72651207cc13101f20e14314861b0d5a091c003821504a61014194926107d25de419882ea870b25bc3ba99450c36006c22e85b70b723ae207cc61b003603e422e994501f2186c00d845881f33aec098801b005203e407b85b9328a3adc4cf40f9882625bc3ba89211d7604c447b85cd0eea104c3148623003600b401480f701f24c342dc83e9083606b49a795110a121ce42ae8977070a1b4cc2a83bb130523de47b89d29d773aec90783289d7725bc3ba81310826095400d8023005a094c0d38eb90b6e14ecca2873f016e3d3c4d04eb9805a104c00d81a70c3618b43888ea71d6a3aea4b7c13112de173c2dc95010426104c00d802d0c5a1f2c0d6888b0a2a106c1d983e9102e169a4b7ceb912de00b4209801b034e186c31687111d4e3aec9558eb49d7728544f089f49d73104c2e887cb1d4e186c3168711005a006c0d3825325563ad499f89f49d6b3a945304ea788263a9c49344139d6a2684209813109f23ade311861b04aa006c011825301721a3c7a74eb59d6a4c544a94eb59d6a1dd452c8eb50ef628341e783f3082e209c91392411d6e15f44dd4eb788261f44913813101a249040b9820d0dee008ca37853b13753ad64d085fd1d5f188c30d825504a641f484a8295052643fca388f4c93f341f485f835113f13ab63e892272fda616a754c6ad31d9260e6f993a492ef095412c93fc92df173c3e5493f8d5225aa471c6a9127d104e4bb88e312de25dc2098983133e1decaf593209307238c4bbc8eb0826188c30d825504a625bc059868f25b2054c9908a0c92df08341bb801b005a16dc2dc81ae88273ab4475951b12de0f44311861b04aa008c129896907223a8c757841312ee11d434786871e9e46a48db8153090246c2209c2551d46260c1c8825904a613fc05985fd1e9e1dd42348ea913160e1c20985c708062094c0a896c9d5f188c30d825504a64b6488c913f0d1e0a4c0598f629d5b36ec4129221243a3ab452c8dc58eea3712756c2551d573d74aa6964894df5a147ae4a638b6e55ba49ec255004600b412c83fb14c624f2533d2270fa20f5cbf697e7224524f612a8259127927864ac8e0914cd23de0f1802d0046078412a83cb07263aa420a882524424874755898314de564c6cc96490d720404389926511ee24dc4f04eab9d520f2c1c98415104a48740f182551272262c2e397552ace25b438984033045274e0f1802d0046078412a825911ca27a44b78a05126e4c9c4e94ea987e20fcc4c54dd387e626de4db956293f30d4cb7f496384aa3a9c6e9877512c660cc4f4896f140a0fc42e59385036606dc9d789f892c725144a489630b621c04c6a4dd39d4e186c31685170e2200b400d81a71ba642444a24dd39d5227a44b7977d0f9e4884c8c89f907e2374a754c7010c3618b428b871120613a9e4889833120d3a960bd817d12893a8e0e893ae9ba709546e293af140a06ccbd14dd18b9e13e42fa4cb587aa60c24dbc8cd105a189a4cdc4a90ab124ee2eb9848870b0954011802d04b20e12486c63919690ca609889b706523a9c4c84329936e095c12c82531d523a946e98fa91ba23ebc194899f07f63a8c1e3893b07be266c1a996f68653) (q (ReplayFast.packedGroup 6 0x20f46d640a5a1ea029483d830d21ba00dc87e86610526408c85e829f28c50c3687a80a520f6408c01b90fd052612a485e829f06a232343a2870d08c10a4e02790a9006e43f423b848709324374874807b309d029687a90a9006e43f405284870932437404990e8814b43d4052846521b902968549639220600dc87e80a502931b6c87440a5806e43f43308659215251ac7de804f204612cc0a981491fc202e47f4909300ee09349f09046806f00dc854408980b641ea021c485061900de01b94371e9500de87a8043204600dc0f980891fd2192c05294b5096221bc9c78fbd220e437424494a2814b3fa404590e91b7a126c052938f21b90296030809d0f3e4b6c98094a121264dcc8834089a04643d40f9803700863fa4030808b0112411c042808321ba424c24482931b7a0292149c64b296a12c44378fbd2946441a044d02321ea07cc01b8043011606cc102808b21ea158483d8a8d212602241498675094e2ceca57849b21d12a367f48061011619dc04394af21ba14bc6de84892765158600a808b21ea3fa451b8fbd0266137c044855f0a5e19dc54694af02ad010e811804300ea020403f8f4b21ba424c01b90f51672122477992ed1071010e87a8e61008641ec02d90dd1d96424c81185611e9600dc24494431de757dc85e405b80b6137a2b0c5612151010e81180432126372e9ce90a88087010c86e84a709c2135488390e90dae58d48814043a15215847a5804310e63bec149937890e707cc87a456180ea051ca2c4139a15204e47de80cb02864db46e5413990e63d2c24e81390ac121ce854804f1de621cc87a90dd090642f414a86630fea518c77e4ef3809e42a40a380751de53bf68118201208d3bd60278ef49df7122487a4ef9a90643d222dc66f00e6116c3f793d89def157c2978ca69deb01ec779c4a9017138ee71d90930c7e441c85e829f20f658e4a894e3b853242f26e5c6db2205322e31f8c0f8db2441a447c661234a4f9c447902325b61f149e69046967301f4040852e966f1c9c1a08388940b099cbf2499d8e863e543a44999848609042c58dca873312549df42d387b662d43ab421d88060c8caf082b5062a0a2471d831b0dbe0b4c71086b91c720f1c1f0821d29fe588c1cc95d7133228144ce8b39166e1a4c59f4a0597522ecc1f985ad327a1f024cec5b5133a322c64a8c9307e615b43e0499d8b6a38249388c9f140a32724cccc97176a32fc65e8b410ecb2814a3f469387e6170cc1f4399873e087620183232bc20ad418a82891c4238ec71c83c707c20c6c36f82d30d720e646088c8b17525574650971f1942087459c83f90b9606cc1c487130eca234c3e88541a7ea034210ec3f90b9616d40bc9947270a087464e4399981e557420183232bc20ad418a82891c760c6c5d683230806578415a83150dbe0b4c1448e210d7215041f8971f2b2653c446b982f0f9e20943f08999133a4e5406886211b32030c0b1803d03ce0e64034943e8a8316d41f884030646578415a83150512388436f82d3192e60cc65a8cb91682585c65e85412a4e32fa2a0c5c907e2100c19195e1056a0c541448e211c7638e41e383c9057e0bcc76f85412abe08e22a0c5c90b6a0fc4b7f9385043e1f3c3e887d9104e21dc46684151bba589c1a485410d25303e20183232bc20ad418a82891c760c6c36f82d3171a0c8c15a8c0f0806578418a82891c421b7c35c955d183a0fcc704982f164a1d8cb0b85c7183138ee1918e3a9c43100c1d6833f0682199c71042d387ca0b4a777c1d108d64eb2776c46b1dd304040d997429dcf02cc1054ecd8bae3b32772c7332fdd3b8e22682269dbf0f44b734edd879e209441392210fa217bc0f4821e850b0fdc7ad406f80de0a1276bd6372a790f063a683c092730f2c49c4ed38006531216ec00305b93b461ef9776889701142254ecd83a26122765c00329493afe00194a68beb16dc2fa4ebb8b6e37423e2c04b0f8936be2ec8dae804f00640134eb987f64afa754c5b72a21181e24186069d0b172cc9f4e818006522a70fc64d2ff5380e1d98e1e9bc7000c7404db980063a1252ec3d330c90b0616182c0874f0e841d3428d8c460a323f4c4030fd111160228444850b0a641424a39880628e24eac3ef2b69260e9549908923b101c52e490387b65a8a47fc29d1c051fcea8698ca8ed3191cb6a46f586821bd238dd7f910491b9e41286268cd310043bb926687db5cf4a368f2085eb3d4c2f44261867e070c993423f875656220b2c25704b21d2c20083c682970fa448e412f87de103c1798165025e562412b8e691cce09641e390ab04a641f420786230c3618b41978dab07d2104c4f789531b7223fa097ce671cd218a4311825704b205941e3812f221256ec369412f84aa4254314861b004600a417b90ab1fd604bc0a590eb0dae378c8824165921a0bcc3b48165080e27520b2c255212a1da448682f71fd61b0417a8e6507da0f444819085104a209c910881b244e05948248235047e101c4c5416587a21da412a90950cd2094c83e806f02ca4f643f787f3254221ac38d910f13060d1c19b86010dce5e34130471b8dd61c6a4c1c7690d7218a430d84690d5a5b5a4bac825082d2436201899512071da475790eb0dae25d488247698ed244241d5890d083a3aa4481490d8ed20eac203877d0826243407c89831291) (ReplayFast.packedGroup 6 0x19d40464039806a424c00490cf0076016c01c883a80b700dc83d8009219e42a451b8fbd21ea1e04a0991031bd6408a01cc7a7131d00de01b80390f42011694280092cba433a01cc0352126002486780370076263a01bc0090112433a01ac009219e00d481180371e9600e483d90a9273a3fa403090bd0112051201cd0a9007200dc7a5939d146e3fa40998fbc8073016c01c80371e96002486780352046011433b90a9273a3fa403080630f421e8c95086f3217a019c83d808d08ee12ac87a90dd0a3e28f4a5090472ea6441a033c29d1be1018e00490cf0112027202dd0a9006a408c00490cf006e3d2c874849100b642f447f907b007201149ce8a371fd23ef403080c3013a1e8494287ab088e038c302844480b7372c6de4039806e3d2c01a8873204500de00490cf006a408c02286771cc23a0403c907b258e0bcc01b8fbd1b963fa4061803921d204d4854863f220e016c07282c3220637dc23b84af120a437202dc7ad106a1b5ca588e11220500e625b941d22060b0c00490cf28e2192485e910b06a2148c43140378012433c7308e8120f6191403c92c7080600d4811804900b600dc9ce8313061e05044c3945d285602d486e8477038643d482380710071016e25b9630806f3fa40248079006a43a401b805b21ba12bc10380ba80b7411c0348009219e3984740907b0c8a00d4811845f08f243d401cc52f0f8500de0248009219e3984740907b0c8a01e401a902329c6437423c90f5290220c496d90a9273218fc883403584aa00247308e63006a14fc01b80391e9601e4025942721ea4b1c201852f02d208043e294e706f200c4319922f057616542c58597078e034c11286b506d24ab201cc03721d200248678e61011600ec2488039208e018c02d907b05ba530485e807f221607ac6de8641013a0c5c3d0405b8072411c01b90e9217a00248678491007601bc02d4039806e43a433b82551cc205a404196d9217a0b74179803920f643d40fb80671b963fa2033c009219e124401d8061026e28440508fbd0f3e01443d793bb006100de01a86770012433c01b8f4b00da12ac87a90dd0a5e019cb6c90bd00720e6402d406f93520a743f3406da1ea00dc7a58009219e00d429f88b321ba11fc33b941d22060954730852f01065b6485e82dd00da00e40fb907b1fd257bc41e4037806a14fc25b942721ea219c29740359b963fa401b80351e9642f433b806d09a25b6486e904703d601bc14e80a3811a41ea037c009219e11fc6539715167501b633b90bd0012433c730803900da437404382dd20f601bc044c49521e901be00490cf0d1e192488594dd21e901b633b8009219e00ec23f90a906120234883868f20f64e64324883f1f3a442a01bc0351e9642f47308477006e437404384d121ea0b7401c907b0012433ca6e805ba216010e39f910e80733984731829d20f642a402b948930020c141b1924e806f00d47a5806708ee42f400490cf21ea118c41f8847250a1e9cb2d95f52216530483d403584aa01e402592c705e600d443381690f8a11dc25780310262044486e80c11fd201b44208462806b01e496384031cc23a0483d9047292e0e2401a8477095e43740388009219e118c341883e806b012c12a8079067e00c41de92c708063984740907b21ea00248678e63285602ec0888e21006a4374a1397ef0cfa555201ac45f08f6157c6538d3d04ba33aa004c0091e9600d4a1b90fc806b00247a58465096600d402190a9006e2344849403788ca00dc4228895007241ec31c8477052a5352021c03920f600247a58465096643a485481391916424a01bc0091e96119425990e921ea11dc01a90dd0cc200dc9e68607208e3fa43e28147215100e623280091e9612cc87486db2206377c854403580123d2c76c84a908c1002603790fd007241ec004805b21b9002601b806f21fa00e483d90bd1cc2016404490471d7e424c14b90f503ee094c24480351fd237547de80090f3e48e49bd4035807241ec03790fd1cc200dc02c8089208e3afc849866f21ea122485e82970506441c33890a9146e52bc7de90e9006a010a044c03700de43f487a803920f642f40fb808b1cc206cc105808921ba221c84982dd00fe1584854408980de43f40448039806e01bc87e90f500b2137c86e8533221642f432180392bea0d4c14e94c880df01bc84984a521ba43d4051907b1de207dc85e40a388ca43d40379093094a43743308477096252ec04190bd0a2e3734823406f8536119423b8037217a15e4854907b04a622345468fbd05b24bd413c910b0c6a01bc8238dd501460544a5d950d01f5028e23b808b1b7a028c0fb90f4911b198c2328477111a00da546c03508ee263eafb90f4894b021c25244b1896242a2446c7a50a662254967910a896312c432cc2a3217912c625290dd21ea42f401b81f71de241ec32c946b1bd63ef488180351119129623284a521d212c4607483d9baa3ef2258d12f215111963428461806e48ec3a24293a20e054c149430d8cc2029486e4037806e42f2149c6d921d10296331865d2126441c043912e806f00dc87e90f5014a3d2c81182a30526263c83d4293806e43f487a80a51e960a8c14990dd093e42a48118e611da6424c33193d10f4a22549b5910305b636fc87486d9263e441a149d02321ea02947a5803721fa127c03390bd0546)))) (q (q (ReplayFast.packedGroup 6 0x107c20e86af122a395c0719260803702846fa814d0046027c00d4023805a37d40a4801b814237d40a3832b028a00b401b81530c52188c30d82550d5e1df4209891501c6006c97f92548037095400d8257004600a418f8d850d7203e44b989491476288a0a4c0a1028e054c31486230c3618b412c8e3306460524369877d322a36ac2094149814238cc12a82592eb5027e12b8253076220ca01bc0a1048e5624719832a805b028412a8253006e09e401640378142188c30d825504a6054c27d868f029100b6314861b0d5a0954129802d050650dc0b2402d806e027c129825705de0f946fa80a104aa094c0a3802d02cb0a5483e402d8c46186c00d802d0d1e02cc25781a727de501c812853711c900de05086290c46186c011802d0506054c0a3814d0526059434780b3095e12d4358816d052211a422488bd122a47dc8ec91eb220600dc831416582ca0a4a14ad0ff052a42520b2c6290c361ac40b2429384a641f2141c25304aa3d5a13cc14d1ead05960b682951f9e0594900416d84aa456c7e08165858626fa0a4d1590f06445c14d9138828b095412b840b2e4d04e62e1812c826f0f44996413587ee38d2099c3f70b5a38d2097c5c51c3904b627b906081eb16b4a8e9562818315947ee40a587ca3dba051c1b32f59028605080a50182028c07a877c8147028450680a3018223ac07c8953070a397452889a107ca40ac6fa89ef12f6022c1c888c502021e6a060c0a10662028c1f48213014a0284060877d0e96102c93040c18036008c20995a3016a382a052c0a3014223ac05280c101eb03e450640c180be13dc8758eaf133e094c7348e670c46186c316825912a604bc4868dab13f227ba052c0a10146084c1f48a0d025e2434b9840a38666028605083e1003600a41f180f5083e23ac3848fbe81430fec05186290c4603040b286d3014226b44ca86c113a5028606083fb014649840b286290c461b4c12a80a114b21b044ed40a3818202941fd821512d225b421280a30eee262a060c0a50c52186c19086af0182085449f8e568183186c31483210d5e02941fd825524c2030407186a9048e25aa071cde31d360a4476240c1848e25a2052c3fb0c52186c06082f306421abc07180a524c229dc4568e591c7e1aa41488990814b094c1098e5711c61aa447b8a771c5e029451a40e387f6038c930877b1ccd038e3bd8e68818308cc1fd88eb0c52188c30d862d3102276c0838de71bd24982052c2911c79028e314862304aa094c3ad86d30d8202849308ec71d3a0a4474140a19b723b241488e9e813f095c12983e905dd02762d68e268127488490e8eaa81131734be6407f83de07ac7a240638e0a018a038c73326cd01bea3680570a7501b629684532c35019e28485d508e247a2031c5bb0d0248b2022c2691b51010e1bf8379078d00ee1298031057618bca498554807318d47a8403788f259749b8886c806b01a406187b080130024867803521fa00dc24990f4806f00d40048037219e3d2c01d90fd008600e44484043806a00248548043219e0114a1a90fc80c33af41224037a15200d487e8063220605240228037006a43f40048061219d018eb1c907b00c6441c31f9093006a43f43318009219e011c02293c5221604b487a4063806a43f400490cf008a00dc36c90e900c3054c25690f5111e4372022c03521fa01847a58e3b215100de01b8f4b008a018601a865921f9011600490cf006a43f431b806321ba011434480a52151011603190dd0012433c01b8f4b007600d487e88950f4a011403090e8808b00d487e806321ba011488184d30daa441a022c0451f7a0b848544045806a43f400490cf006e3d2c4489285112a1e9403190dd22524f5402290e880c7002486780371e9600d4c6f90fc80c3027c7f484e1181d011626a8fe8808700d418690fc806f43d401b803521fa010c86e86610012433c77b886727ce408a01bc03521fa00dc83d829f217900de01b909321523f8401a90fd0c7e0a4a021d0a9006e424c459973f00f2095400490cf006a43f479484d10a2643d40209023105e20ec3c98043009a41ec95a90bc808701e412a93e50062074419f95a08083012c433803102da157201bc03720f6010488196392151010601b907b009a00d487e8009219e1b6c85490e90126054c86e80b900824a143c08fbd05b25182020c073107e4f4a01bc03521fa0a540228891006d00e69428dd6806f0024a2b90ce806b010c811804120f600e401b8f4b006a424c00490cf217a0a4487a8061095e43743fa845b208d018601a8043204600dc7a588670715010e01a9093008241ec01c8009219e42f41488ef8808343d401b8f4b00b64374a728253007200d48498009219e010c81194c100c2442c29f855f0c82147441c807702d21f1441f8667250a0102021c0430072002486790bd2216190493c853f00c501060208fbc80c700dc7a580352126016c86e80390012433c0309023008636848854061a17a00d484980371e96016c86e866f29ca387c1f280390012433c73194c1221614746e6904729ce500cb43405b8c9a19d4b0940398012433c23b90f508f6437433a80a3006e3d2c00490cf21ea11ec86e848d21d23bac7de84770cea507488182c32152054ca38945d0c92012c885852b20460d5c4314037a17a00e401b907b0012433c23b847f21ba) (q (ReplayFast.packedGroup 6 0x291a3fac43508621fd2431c84f0ef648a443188dd12b5218e420884f10c616fc2e3950314bd218e431884f11ba26041fc877b041e10d421985b5103a207c46988cb2fe21d82431c84f0ba6540c523485f8b8e153a420c841109f022450748418ef62102423c0d10b6a5132420c54d085e43dc868957b08aa1e145238655204a14848864783948e595c491478192fa5954491454f886a10c42a74721918a1384c6045d1a44e1f44068893d2481038e2e69366811302242e895850a9a13f41bb858f0e421474c5080e28ba30224ac289230f0615345158a5b12aa17443ba87cb0f011e0e27e95850a9a28ac4aa878312fa174c35b87818f02291a3c1d58512aa172c1088435086616d442687830f9e5df241ec5b11c4d20d63e187e78a8e5922044c08911da20d449187210a9a28ac3f3856f0aea2934523883b8e661a0a41ac8ed0112248c2a68a2b106a15bc2ba8a4d148e20e628495e4906b248c2a687e7145520ce00385a68113546c4be821107e21c842dc95a32ade27c452d83cb0b96105c38488250b62488490e8a471eba4a540d989c10d66022435487a321dd1e0e1e88433086a084440f88cb0eaa0fcc40e87dd10561834301961f0c4e1e0c9c58702803b0fa490780eb083603cc00e482f828e082a3f3c131085e10c404b8f45218a1f9c86a47f58d0252fa3f4c45708aa0054c8147e7809e01ec05b47a7830e0de23c0c5750e751c864be872112aa08443d3878114b51e9e3d383f12a9215344e0821107a210bc21a8433210a446c41288270dee21343e892270b92087c52681733292291cab185210eea27c44c191d68f4f1dd43d347e389fe4d822a6c4f90a991e6e2b0841a8e7710bc21a85b302f63a2cbbe454d8e761f8c3f3879b0b6a083c2a6897d148e1c24c7385c7104e29343e8977d01a2248c0b997408fcf17f43ba8a5a8fc716dc2a6931112f9153e340885f0a9d1f0e1088435086616243f182388a9b153470247ad8de6040411d95170fc21c4c46b97b509f21b3e23593a7144115363bd854d0eea1b3c2e585c914e20ca44b2846b144a0fc43d68a69128a0e5c4d747ad94e21ccc6db46cf8ef615343ba87ad0f860ca44b287e70b621b3c4ad47e784221c223e1c7ad0652252a044ca5b149a0224ab347ad842210d421985b507ba213440e87cf104a23043ee80d12ef649c43aa81730dee1eb43d881b703ce57a450b994914351ec67ae823907e228923d6c1730f5a3d745008a068f5b10bc21881e903ca431486a84a91e891eae2dc85f68f4f4a1c4ee47a58e564d4a3d1c54732a115362a6879b89f24c84507454d8a9a38123c1c60d0c12234c38f96488a9b153410899450b521e6c3ba8783328a1e862c6879f8e664d4a3cdd9450b7216a42e784f90d6e084421a84330b9221343e788c12e961e6c3ba8a6912ca1484068479b88660844ca285a9086a172440e87dd11a60fc4bfb473bb28a16e44aa454d8a9a1cea3cbc0b302ad1cee218873b14991e4e10884350866172c7358e7b02021f746cc478394e21e062e587088e7711ac86a472981660822390c5b512a91c2621a84330b121c1641698e68de711ac73546cd8eea1cac9a9858d1ba115362a685c9042210d42198dc5126a0fe43668589103e1f8c46b95930d7213e4b0292548a9b1b342e48211086a10c4219884f103e21643cb88cb0a9e15340d987130de617f4105842f086212b425991c48de73b9c21784350ef6082c10386f302e61d1429386f724825d2c50b89552cae283a379c0b1085e10c425a945d23891b3e2db99448d9b16a4ca246b58bb254ca358c3df25f51abe19c865704ae52aa344c7570b62363200dc0670b76084c235801a8d07019c2ea85bb042614242ac9353003711cc003931b098e132400d4681886610d440e45858ae6558c0df88cb0b0a208c493466f81022282333c45b2892034a331c18708b51986148937c80e701cc23d937526e23b0232fc5d306fe091232cc5c30b8a31b2322d6470ae6240231fcf6b052e451a31bd699080e5ef421c46358a8e150c82646339d2a34fa316c2bb01a518a601881a7035a03acc47405780ae6002311c3e9045d186e1da92628c0f20ac4118825243a0fcc2e185ad12220272302c89b113a487491397948bf7413482a854320a116562ca85fb163a060c5b945fb82f205f45f7459597ae2d7c0bd8d3a8af719cc133947080c705047cc401b8036018a020c01b008115e600d8e488ac3006c6ea451d8036395226fc01b1bb112c600d8dc2894b006c6f6401d8036007218dc01b0635119600d8dc888c7006c7214461803638a222dc01b1111111e00d8db0888b006c6d3443d8036367a209c01b1949102e00d8c748733006c5a3438580361c121bfc01b15fd0de600d8a7286d3006c5354363803624721a8c01b14810c5e00d8a38861f006c367430d80361b32182c01b0e510b8600d8a1c85bb006c5044295803627aa093c01b024d0a4e00d89c28507006c4d84279803625fa12cc01b0fd1095e00d873a83b7006c0ed425580361c82129c01b0d0105b600d866682cb006c32f4149803625320a2c01b0c6503e600d857a8063006c01840e38ba6271c08e941b09c9006e00d843d13410286114822b0756027e2c58244806f1cacb4c402d87ee48ca014c4f120c1008e2db85fa8037268405086290c360954016801b064e) (ReplayFast.packedGroup 6 0x248a452c00b041e10cc21a842b0b5e17142c4882d301122763848a5a88c71c24231842a8f2705cc3c747098e1210ac00585af113a1f643c9821f02e62294c38897c914b002c2198435085616bc3c98709113a1f6410f81732bba1f74537479387ba002a384c9230856002c2d784350866083c2e1941f0ae622743ec92710e1222941fc88ab13020e944fb81dd0f2522ae005842b0b5e22743ec839d043e05cc38488a113e1229621a84330856002caee88d30b861d8c2d7820f10ee17ac40f88cb13bd1c265078709085522863878a00913b002c21585af041e10d421985c30b11221e2ed8ddb060a28143b746f58dea03e2217c7d310b210ba392c72f0e4a03e239dc42b001615cc39d48478a1261d23fac1d1275e64c4b9f80708f271ccc4c9478f8016083c21a8433108d1ad60e5893a8aa302cc193815e8343171cbe44089844a06842a885610506020435a400b8112294c0058954874b1e3c2b983a48f1f24a42b68a5e8ee35ccc3fa88248dcf655c2f545dfab92599a2a7ca170ae6245a0edc47332250336341801b2b82644a005c54f03b6002c066446388c615cc2b68a690cd2297a231c935125219a41d2c5651259033606689230ae6291a066c0cd07c60e942b68771107629c21d2c3e30ee224d2066c5ad086a10cc373878f126a245c2ef840d019a118c49683e90b82243caa486a9074a56aa3c7d50d0b5a15dc2b6878f0bbe103423183e9019a286c4fd89cb07260b4e35482d2819b177c066872b0a121c842ac478f947e033453846e7aa1a16b421a84330f1e263449a8a25140e08442e283f1109a1b9a3c7d50d0f1e16b421a84330f6208442e2884d0d0220943ee8793122e24b441ac5ef0a8e1cb400447b1921615b44c247938ada286c4fd8393318d1e3e395868286bb0f442d6835d12b108fe3c788ab0e05002e2a781db14b608fc5238565149a08fc3c985650b5a183430489fd0e56002438c88b9276a002c2e2897c8017078c4be801100160fc40de87c28f271e4c4438a5a8f271e4c7bf8a710aca29a211fd657141e065c2d6823f0b8a0fc4b4287c2847f08b41d5823f2ba625f211fc23f0f071704526423f8a2e16b411f822d079210d421984f7125e17ac1d2941483b716b42a785c303b629342b68565106a1ec43c1823f0f02283a11fca4712fa23b411f822c906b15b449147b1886a10cc10895090f611c2620785c30eb616b438480890efa39923d8c3f910691e4e50d8565142d1e061e883f30b8610c62d6892e83b7076c2e185ad086a10cc218822d2e1a0eac1e486f72ba61d54460884d042225f2218c1db0a9e291caed843088df032c10296bb009200c2218c57103c6170c2d68431032a11bc10381b30f020fe43e1446fa492162c2c6897d0b861d6c2d68435086608441fc881d11a61f743b087130aba06cc3d844318b8616b42188435086627b44bc956304225542218c5c30b5a10c443a88c10bd6558c277897108d61e4a218c435086210cc237489b832a0cecac5845b039e029c10241db8b8616b42a784350866248c2bb8573107628c4aed898104220fe442688750b8616b421a84330bd613bc0ed881d11a61b3e3b087630e261ae436741db8862076a237c84d03b711ac72240cd8bb2543428485bb042611bc916841b0a6e08ac38583ab0766113c6e08245019a076a237c5d90a12063c0d085512bbe076c018846f0d6915462ec85090b76084c121922f1b9e076c1dd93ca8a9f15442a7842a912b0fa4a97454f8b5a170c21a84330a9d10be21784350b56149a448c7130d05223e39b974709b2158a446d39b0529212620687372ea115464aa85510112296c424888d14da19a450f488d8b5a221c50d877710e662244c248878cd2283a424c089110e294c424897d2f8a23b2443c42b110e2226424898511ea21dc4409227105a21c484289cb248e278a443c72b2782221c415882311e9221e84289dc90e710d421982110b8a507a436c51103aa0634a1c48498b8a2122433c3e90451218e0e181cd08b5217e4cc8855822a043c018484984222122427c3ff05c1212621984350b5a507a420c409024e09023fac3332ff1199e2d984050b76090491781d30b2e116c333854c8b670454ae845518856170421a84330b5a153e726941e8a9b094c9d444d78efa017a250c3e307fe118a215c08914a5027e1ff809f1cf102262508a5b109e022444684310bfa10ac86a408989ae128444680890a9a219c2b38a3f1bf6253a26bc841149a213c25084d70aa217242a783fb036602242d9820f111a53a41d6886d0711153e04485b3041e153a2a8c0890a9a159c6e28a3e89af25f42508a5b109e59642a685510e42135c443843121a512864278089085e10d44338889041e16cc431885509421fd42b3885f0a4e14940d9817303061bdc4528a0112e11fd642780890a9a25e445281b310be15a4a8d891a8943219c04488890b66083c43187cf111a213c2a684a12fc655f44f644a191120fe443385c7011216cc10786810fba587c43188551092086c443842f086a10c42b384a110be1fd4293808b03661c4c0b9820310e52226446888912a922363bd884e910f213c3bd8886911355fc427488789de17f2439c84f011224240c18993122521b638987f490cf21045264863886a10cc2e3884c8113219c0448863144a298c50b486791ba))) (q (ReplayFast.packedGroup 6 0x2c1c2078d1f30ba0fbc8428d452236389c41383e50dee1a8c3e898ef2efa034406a8d8902e616dc29d8539066259b47b3850d05da4a8c14a83b70c5e13e412480771d1922265838889113b371468f8d91126e318a444cbf90c730fa435a43a996fa18e41d48d6290cb025cbb643a9960e2fe406e88890ef6219463183a9250e36421d4c00507ba083c17f83f9113a1f3c3ec87d7243a2334b2495932482589c33286910c761b9438f88b1271a093c12883a891132c1c5fc80dd1a3e222479c886518c5222606e8d910b9e604a432c5d30ef63b443e581ab204a05e40bd8d4a8cbb05ec9c246399ac6548406e45bf83da41222c1c77b2e9115e6a5e8785256d10461f386b481bb03746c742d38b6a49c209bd22730de04dc97042cb87d215e2132c3d107de104441395490d520abc96881378b06297206ecb7d160e13dc44485bf160e16b4aa482d3026e21c435483a3072e0e4c46488cb100e1e6441182cb2c5a1b8c47a80dd0c72099432e857725491f0e1cb8393192516fe44487c30b7e2194455924719e5219643288ab85863642432cb0719e6347c842882b104623d42b983e9081a2192444c8891ac52296264976a8f871f0c5be48a390ee2204bf696cc8f8716fc1238d1f0b7e2c1c44487c3118a04045fc8d6307ba0fbc8429953105220ac3db882309ee04f40f988f48f87091c2d68bf911461f0c69584f70c111f0e842882b104613dc3e148a39ae204d468748899b1e222412385be913b5a0467948898b7e5e7458384f71b22347c2d6802e90cb15e46c447c38b5a17ac2e18d908b7f363c2df87c32d262192439c5c5025921962d685bf160e648c4398865160e16fc3e18873324616b46b88b6b07f21df47338e6909ee04b482c85eb0f1613ac670810110ea21dc38986b924421f449138f5d036632749329251012a0a246998f4d28fe558c05a8be72c9e35a2439d9230b5a314463883d107e624ba3e1cb070b5a318c2e287c310cb0fc440fc3d1125d1f0e52a8d0e825f0f4409747b19d6a251a2dfcd8f0b7e1e0e63187730f051e3e27b96088f071714583812d19e51c8e93588768b7f2c1c39185bf1a3e295458345bf8b7e3dfc5ce45bf965e1e0c2df98128f070f7427b85ad0bd621dc3e89227043e49c49208173188a1bdc50047238ede1cec391887524425a9468f476f986e04cc638473b94aa34aa391c5ad0b8618aa38cc993322e3ae2384d2532496590a35ac5b929d6106c028865f880a197c06593648d031ddc05f43058bb61dbc391830486eb4a8c1ba460fb15a232a306c3f32426556a303c6072109181630288650db9182e1f78fe28c130f7472d460380d2162608484358fa210d22a8c775250d153e1f884638b5a552221ac00507ba16d4068822102c600f4a4f443387be10be19c9531002110ae317958e80df09c4a66806e874b5f7429d439f87f20f2c30384168587181cc73423f8642142a0d8c3ab29e100463ee88d32c923d74006c7130366264a005c45b311500163848a5b000a291c005873b124606c44fe823e8017002c0d8823f0e565a641ee8005081a00340e5971b24ed0036008842b0016245c2a7977b02f610ba002c1b12e2e00140d881dd12750016002801108561b4400685c10586286a006c00b001a10ac2d7820f086a10cca0f856d14990036006823e858742144f1423f800a06c4008800b085616bc10784350866293450785c1109a21d42f5908509ee27741cf88ec801b06c435a8922800b08fc491800b085620ac4118e2d149a1824306842b001620ac4118e2d0e12180c0028517104e1f442d79271244e490438188a3115e1c643958008800b08fc41387d10022002c1ee8005142e5dec48b40058856002c2d7823f036220ac41182c3104e1f449ca80d5244e0f743ab86a324821cacb4c80110c1e183400286090c06182c1d2892924e2494c4f8870313925b2c00683e5094a04c4135966c874b08fc39d892285870044215800b074a377452f8a1b0e7624b211fc23f104e489c3e8882503621034005842b0b5e083c21a84332482034442685c12ba606c4008842b14be286c29097c5111223e211fc8250362002c21585af041e10d421986b50f0621320d8c1b112f9004611f842b001616bc21a8433041e0044a0f85c10b122272008c89d0cd200440d88985047f0b0c44e40118016227423181e3085616bc107860d0022001421a8603086617042b2878f103e232c92086f70eee1d243a1846906aa08fc0c244638e12296c2a881b108560b0c33487b08587002c21585af041e118c3408877058617aa231c463085516260d88669130915463848a5b0856002c2d784350866083ca0f84638b8219a452642c38856551c27b88ec8363002c21585af10e610ac2e2800b0b5e083c21a843305860f742c4881f0d021f644658877044249042f580d50362229450b846309de10ac005925309ee13c44e488f30aa228c23c9c64b09490b0e21585c5001616bc10784350866207c46587932ad20b0a3c9c42b0b8a1e4a161c00b07ba002c1078433086a10ac2d785c5103e232ca9c800b085616bc2e28433086a083c29d881f1196589c005842b0b5e17142198435041e16243ec822101aa22744528a0f0f860fd44ee8ee114024bd44e082c30eee41f23e1c00b085616bc2e28433086a083c2c487d9043e1f0c0d981e9040e) (q (ReplayFast.packedGroup 6 0x143c39593a70bc2583436284a5127e5b42436cc8514aa305a2ecc0870e56175c2af89650aba11cc2888968845b175c447408986260e3a043c22d161621b411685ad12e20224043964f12b616ec28485d9019a2abc2bb8a7a8bb358ec6fe88770e26489cba586f70a6a44cc3a240878b5a176439981d132623a8c4b280872b6625a22ecca8731a1022604485d912e221b4116923d150e25024bccb050ae22bea4b9caaf0ae22aca4b8c22d15e521b6777886c92db0404379486d907608b44b68a8512d621b4c6689710e265d142f08f5d0fba489c4ac86f71e1925c6382964892d72a442b98b0e90db21b44b5822d12da2a141f985c30e264842436c86d2c451c1638288d892db1784758496b921a4d4a4b4c8410c45256e4ad965e92cb1634a4a495baa865c324aac58d0c45254e28499128b0b2a445878aef02fa2a44587858515dd253e1de9672871f0ce41c7494dacc2260a4a5d5951b552526001976e928f4af402584bc927f1a2c34680f8927b11c4397855e926b05f42c2492d8e7a157a494c59f0ab113ce2798d569247163c069491da74e12f4c1b491bb15e644a48bc1d1292d006e284801b322524160e78904908303ac4204911aac613dc9454891839e156c03d8204903f1754c8995c10ab108b641d8911045a207c6b389170b8a084c5c0889110ea488449082931a45245e1f885c517022244440882d0c4e3522448c9271b19033628480cc903f244440f8890921b0fa42c685110c46106c07981ac9123244448685ad122e1f8446b88912c91245e6cc8101122e13bc27986f31aad245e2e285eb108e21d2486c22d122263ac4868875244248747ae96490e26245a48ac91510ed245e0d9822d0bc2157c758846b16c923e603d9840845b244411688f91fda13cc7778d7a91f3359c116c911045a207e2d683f90b8a207a007d21d2c9248842f7895930de1b9431d800e845b24442f08eb111f20fa41168d611a5e17542b895631aae230423596530b3a571248ad22712273584ab18d2e922324446338781189a24462f0877d3105243e1e88e5a921b170c2f48d610ae62d9a485c70118c12426239855e920b07140184901838a061c10348f9a73623e247fc03109be569247cc1950676562c0758031039e081a47bc2e705d6191ca7d488d8b1a49fa044c3e90b76188c044841a90db21b444640cb91da57540e5855f1b5e4d34040858d0062032c31148f5aba60ed4aea81cb02460de43d395a0901b1b04406828e8f3b17143ce892091e7008400a81ac91c71ae4c57442b831e10ac12948ad8a2600c21a5d28107960fbc157834b30d121060798030881339dcb24412787a25fb4af4406188120ad41f488ed00c2210409383692ee648ba030c1c1030e0182454c3d504411cee3a187490af6110a381c743133a0d361a687488493092445488ad04361c0c583877b084e1cea454c2490e0622b458388e311e636444548c6291e7086c58384012b320f8439dc0fb0e761acc3a68fb891c71dec8e848ad8e060924a908bf88493092438188e30aa2358c1e88b0711e616d412382a51c4e446c20b8d9118c6292c31d8825104e172c73b92210fa259243b1823b04724e5406886e50cca1a44082810301b622b2479c3d1048e0a945fc85b92b46651447984171b22351441288270b96488491382392ac606cc6c48197252a56c49a2820491e7091c63148e58b7223b41f481490836007c3d348e391c6358c3818249160e364468f89372a36318a471cdc50e07363c3818b0711ca1c0c58388f30b5a0f4447148f3ade20922476c3e9311923ae622870118d123962d683d109ee44b463148e389ee396c6c8487fa66a21fa46ec28f24d2558a3c1c0eb0b1a0de41b481708e071c0c6b18249160e1e0c048805f1aa21ddc6cd88dd19fe59fc3548c052cae0f8c6ca870119764a7c12e90790c4a41d246ec3fd07c20c84c14885d18de0bfc60248d19eba564c3728665020a22b60b1878d10d11e0e123878290a749ac43b862a8d5f1f4490d444587ca085419c81c9080a575cb8884450d5d0b5e16782d7078d1dbe39f83728e7733cc06f8bf88e07358c583870310a61cec3b788a99e72347a44ec195040d1dbe3b78c6e8e77366c39d8c7090a71ddc02f8d1f14aa318a381c7030d661d3419690a28e9b1aa4679470387fe092458383e12eee1ddc6c882e1077e5b0468f83f70d82363c27b84ea877f064c0799192849309245be43b1915a23421d4c5b130dd09261d48249081e1accb4a8cf285531c0c454885284bf1d3496242498752227406e82490aa22c1c15482a507a22fe412f84170b6a32d41df83b1104e54c46a242a9854a084c12f42a587e60fc4638425f856a0f4420b8825104e20a4910921d244e1fe45258d9118c6564c6cc8f5d0d721af435d8101020604140da840305260c7c6a28caf04f60e4c04a82a9054a1b5412f92e10f22234244ec247049100762dc801c806b1aa444e4005800a00d2468c005142922fe00288be915f0014b374281800a0a02456c00530191e1e0028786802700140094791800a1e423bfc0050efd003e002800e90a300144284869800a21a2455c00527191846002861090a700144294883800a220a3c6c0050f19222615b837e84930ea420780dd04921acc1978888913b0f44083970291135a5c679424991122c1c44e85cf0b6a) (ReplayFast.packedGroup 6 0x262e027991e92f7006cc07405394425cdc02992ab297601541774819810e0ffc00d83e10849006e0438773010e262c00d88190116021c080866912f659542d688b7135313dc3dd497b8036206403a80b52bb6630a494d24117f92066406846b0baa021c00d866907c2576c436897b1706537c40c93ad1252010a490d3431e563cf40fa8f448037006c4c648b78b861714633401bae2a006a436c4f7116d006e043880d0cd20f8400d873308d659949a98077315e3e64897988700a661b200dc0871d9e1074406801b0cd21ccc2ea846b2cca4d4c224850f10da077c28498af09de44bc4909323257e5dd449997dd00ae1c4429590b31e8a0a5c84449218b5a248468e486d89ee21b24d0c613201d267e30f868e901b021c3b997151019263e3ee92210fa2489c43a8f72901b263c08080870cd220324bdd8c32eea24cc39e8eb93001203605e85e10a02655c3cd8f43216207dc4bd8099052e2d544068b7892f716b44bd8b34931f5c544cf498594c243cc29190c4916f16b445b486fa64621ba436d92f0b5a263c4c285eb0f3a21d45d28c890c8a211c436499f817a17842d685011fb2655c2f08501017a021c3cd8ecf1e4e3d0c85882d903ee41bc14e898482d7085c0b5469b8d36599a4ced4171db5266626785a68f4311ac2ea87a089970ae401884cb13011e8622487a109ce501c4cac72f1323578c36949798e861d1c3248978931f30740178c0c931b262c043401b810e006c4c5c3e12ac9242698e807d1211261e49f84be8037021c00d987c930b2cd43ce8b2492f317543a3855926a611c4347401b810e006c9cd841d07c2194c07582d912f20e6423981df275922de45b879d1905260ea9a887a92f3175420d836d06e616346d4873908e61562329c5d5010e084c1f0822f0b1a0ce439983872b2a5c449a993050ab110de399843685cf0bb432982e68037006cc3e8086886f1d0c3a386490e22187c21b96d9166d1bc637897e8921b1424486401b810e0f8400d883786425592335c28903be4eba00dc0870cd60f8498985bb24fe210428482130cd2175400d8683278e020c03b87390e7a0df4bba8535130610741688979106e31f24c1c3e108420edcbee82e892f3107416884f70b5a20dc4bc49818062210406948a5856e2292335c66b1a3a1cccb8a890d26a61e6c2b88d148cd713dc2d695db010e19a43ce97150cd525fe00183e1059e532a335c5ad005e19aa4bec4d10cee5b649d6497b805e2d02490c6590bd621d49108921005e31b24bcc02f192d25c624f84931eed25a61ee88d31f12235a4aac9272506591a48ec4b9009e12fa043c955123a021c7348e6724a12556b45891d923a1caca23491d8bc21df404396cb067256541a84845908a319a45bcc3310d704d4633484589ee396a421cd8d02f62e0241fcd6d1a6e5f8c5f54737ab86359a093c877110220b4093471d8e3a2c3a335cc6d189224d4599408f809e5042043c0870a12023c3cf85e10cd5023e04385090bc2023c3d2877c8e3b2a94c198aee8cd7655cbc14601961e00bc56f45f18be2180423e89d08c03435c24b8f408be34304863848b1e7d11de10b97b2831f013c02c8204810f021c777818e84db01640d7418f8bc21404cab90eb011f17843be85e10a02655cad783312139021e04385e1031e11ac04781ab0baa14fc399850f0be2002423b944721ee437c33592dd107e210c942886b22a218043729481221a6074868418f811e021c0d585e104da063c2f8c77d204909b60478087035617842d6877d09ee43dc8128b650b2a15c42bb8b210c122e1a047c087011e11ac23b873700121754ba386cb0d8a56bc3ad81ab0a7e143c38e893f094a22dc42285f1031e09b450c985e8be3407496f901684db5994aed891d04da0cc4b6c92d90be12476b3281df08d617542f087450caa02d448e45f190da368c2f88183162510fe0d5843e8e4302f4793408f810e06ac047843f950e406c0c7cdef15422a2c0bc8aea811f021c2f0872b2b5e06accab85012032165404790e10ae215dc5968a5516b1023e46296990e424a3421f90e1011e11ec861408787d2063c04385090b76593c0cb895b046203ac4a8c9051c451fae25f84bb0f27192c95545d987d200c442085d88c5311ac51097370f2612fa2ecc1930461021e043818f0e5656cc31485d92e561e9442089548bb325e43cd418f810e063c2ec8629010e175c39587eb02d2254423587a50a1e4e9c2c68623121a158442084ed00ee020c36284a5127e09ac7a78ac092a318a4447479b8bc21e6a3f5c7eb0b1a4d4c447c5e1150e1e6e280995721c118a604383e90f3616ecb27893b031e065c48280eb0461063e49d872b0bae14242ac80850b765d3cb2783e90fd6063c31447eb87d2106a3cdc0870e561e6cad987eb0abe259423989688fb717143ed47eb810e1cac3cd95b3039e21043f5895526a51fae043872b0f3656cc0e788412b5e17843f582010a02219e1988f588fd7021c395879b2b66073c42088668f37021c39585d70bc217643cd888f0a02655c4a8808512e203cca5e80b7203243847a187eb218525c604385d90f36223c433495187d215641148511280e01f4420488f8bae17840b48951111e021442085011e4e1384ba3488f8e56175c2ac89550ac21404a03479b8e560fa49a9858d0c4624343cd85d708d6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1f8441d492b87ee0a3c360802f149e234c46b971f09de13c43e887e103d220ec06889d3019a27ba491cbf72b862fb2477cd0524e22f2a41dc5c507ea08ec77682388e6f06cc0d145e388d6028a0d1c4fb2f9d028e90e92210baa57147ae80a32c9102d62e185eb10ea48842ea95c50f163d74051c59d0145003e2f18737001e02d4aed81a3130216b448e89d1107615dc2b98c57019a35d241dd63b0f8221dc91386d730dd068eaed8737016a24742f1800f09de11ac2d689811076170c36788d711b21f84411882d2c76249c31388ef0a12068c0668c4091df248c630483b98ce26442b9883b1b1902d62f1800f09de1cdc47795db016a1cac4e589c10d0616b449589c98aee6382495c5c5125617a24e0c4f118ad23be00784ef016a26fa421c1e711dd178e39b800f138227242f089c10efa1cdc4c083d10baa003c23590f70bc615cc42188bb8a1222ea421c8430c1a34724e0c7372bb6260400789f109e227bc4e58c57210a258c4e049f1801e13bc05a49c9939627244e849ef89e22fb24c0c00f09de1cdc5ab89bf0c0e02d45c0462f8c5e2602005c01900151e9e0c987a692c716bc76e49498726258a043d36f010d0d9e1b38948929f0f944a749ed8aca38c2358c3fb0d6100e614c803893d715a4519464180360922031c07500c5119620184648897190422549e387ba3ab24efc3dd1c2d255e1e7895693bb0fc474442dd87ba3f2a146c2dd0519276e1f8911e93b30a7ca7049d39aea1b042b994d893a313c46bd49cb89e234524e4c5c309e22fb44e1c3cf0c19210e48e8bfd10863a9a4e0c4f118ae58a45f649bf89e22dc24d8c3ef07e230ca4c8d5c71dd2447a4c6c3ef07e60fc461d496b80362b42491d8c703de17ba48ec3ef07e6348a2efc8d30fba5924ac98f5d1b321c4c35c81b30202177a39bc00f0e6e243e2788d568e6f003c2778b672bb602d42f0877d21ee15cc62687371ac102d62ea846b0a1e1cac3d29665274e11242888a210c5201f4362893f123a00c408980b48ca70fe432948af82f24e123e4cd2f126a3582329c46b0baa488490e823b047204040d9972d280e1ae4bab85628b0b57b43e081010b09003eaed853f121e194c49185ad12d6003c4c685c507e217ac440882d0c4e264468285ad316e1f2433285c50bd621dc913853f2e9e276468e986f2e961a4437e86e5115e5f1a4c8c5ad0b8a17ac440882d318e0e5c644498d8b5a30ec1f985c307a217ac440882d082a0e5c606400f96b62c9c1f985c30f9262cc2f5887510ee4884913823900d2003a4b5c5ad16ae30cc2e283f10bd621d443b888124421f44416823912d6631c1cb8ba4927716bc5e549239a16194e2d689230ca6248c48795db1276319a4b5c3cf2412079caf44923921e576c49185af31d631346b380cd17c5248e017890f1acd08b623584fb20d608b2487c90f124617141f8896b0b5a17ac43a8881244220b411c81b316ae189c4f98d0492d7248c48785ad127717142f5892bac962202491c90f2bb62cac61990851056208c2f685770ae6315c4bb8c60921f342c2d695db189a0fd42e285eb10ea21dc9109227047206cc4f9893b12251efe3df801291f713ecb9648c38d062032447ce97013922360178d6690330f940d442a98dca0aa23d0c17b1a611d761e688c28d5f24943978448833f0f9c0cf82288ca716b44874645961618fe3608adc8c0348bc1db89231b9d12c6b65870d01f1021e99184b08037021c3b9801a8353489c0d445858d725cb221fc04d009624acbac401bae2a006a168c63f22cd006e043801b30f9075602792aa835354e4357401b80362632038c6c111f5006e2ea80870cd2006c2d681a90a12019c038879f017a0b440ea4071adb201c2168d775011a24ca0eacabf15762b1c278802e8353006c16881d52bb6630cc42906503522484544441d92d20a3a0eac01b05a216b42ea80870cd25e5cc8d841d08d607542778601132217ac43a921d0eba2a943228a90883b006c04382d1083a1614399801b150e02f421f90b31e8a4afc151897d21d9161655f8ac314fa2a54278864485a320ec043801b05a2576c447873326a6242444642d1810e006c2d68213083a175433497973236223c23587a109de26442f58875243a1d742c2896b0ca60ce472882d08ebb20640d9875c935f1d3cbe14991955200bc55b44cbae220cfc265492588d641ac23585d52e5a131ca03899092370414081878c808b034c02282ee86370c84492828906351d762af891b0e261ae43ae49a983d641724cac6472fe9260e1de81710c5d25ee2eb974692f352ecc8844a390f6212c25148e38a1221b440f80b6916f0adc069486d809e012c29b481f80ee01eca994819903e238cb8f480d901a3632116c5d5098e139c27294070ac608b44ca44c788d64fba0eac5d509ce13949d384c703a920366a489351701075633c930680a7175412281d50529006e043801b084e021c00d83e12842014c284801b0e6625e221bc72f04ce1a3a029c087003620644bd880d0d1610dc34685d508d6143c07c86850cd20f8443688b700a510deb6c873307f6264c21b48b7810e19a440c88b712f6203434685d508d6143c34580f9098e16b404584b709ca04044d44053916e131c15c85ad1eae014c16d84ef2d7217ac35c8982935b5cbc4d682992ec926b683982912115) (q (ReplayFast.packedGroup 6 0x563465783db10e2347c3609574901b16b4425880d0d8e1e6c43b87d1244e282492981ff184d212e2d685c3001e2fe463183dd12aa1ba46c48d63108649c40688d4502e62282421c5c30f9e1f443ec921d10ee2334ac997f30bd520ee16589128ae715cc5f1480d97fa1b1c5cc46678eda3c54b6d89f285071004396981729d1043e2d98667021e0a0c2a68253075a03b422d837f10251f2612e8fa886cf1c04ade42cf87ca085420283392aa653441b797112b2a0d9c12b82ce8f371704725474b842a029404496d284d7489c3e896b281131d2c1f29687056e101c19c82152e2209ac134827906fe5a640448f1087830f84193877728410db615d8962859f2224a29416b82d606b2165c405059500ee20283392b2a0f9410a971104ae52ac0e981d903664afc04a81fb02e6554c1b6870f078209a401d968683ff0f94748409f813e07fa0fec3e32aca53a41ff82132a1a0ce4167939b2e2256544bf825725560dbca298eb90e7e1f1426884bd0f35027e0fe81730366027a1b8c083258d0b3e19c959507c20dc4450836d07820b3cb43422b801e092208dc325023608aa3c5c3e31075090635c93f68457101491782410b1616cc33381d308b6222c0aa804b04551c9608c80a902b11bce08c89f08d8f0fe473a4507876a54c2033c3f51ce9003e4c8800f1702003c033814b85862d9a007c00f2b5e052a1b2c92f1609052e03385e10efa052c00d80672d35052e00795af0a0e1bcc007814b06c9186627885ec86cb1864173836508c633da1b2c26f0e4a1ccc30c82e70d0616b41b2866b872e0e4c64743658b865f2417a86b9045a2722173c3f307e2319a137c7330806084c1f3846506725b2ca4b866b270603e40eb83170cae09bc018836f05760d9a0a5c00f0a0e052c9f486c705cd052e007850700ce17843be82b507d20c8c0a580030426100c3999251078e24941b287428e4b0f341e58cd08de7019c379801b19ba2bcc007812d2b5e170c6b346f380ce003c379800f00ce141c2e2878b19ba21c483095af244e1c923c5c213052624943e446f38c323132283c78b0a0e1bcc00d8bbf001e20341238b98901b1714789882510561ccc91088230bde249c0d993df17ed1bce283878b001e1ba412385af00362ac4613920d07e61bca3c5c0670a0e006c0078af319ba2f8c2d795bf0fa2091c62685c52b9656bc392c4ef0bbe359a283c00f0c32141a390c0b5104d1b26aa48cf68a0f141c00786c90e4256bc5fe47218dd21bcead78c668dd30f3c2d785c507e220342f482f51086447a364c2c30a0d1616aa48c268a0f003c30c806717c6003c62685c512aa358428395af1acd15ce9388d2e8a0f17142d785070bd6570c48745078a1221d443b96530b16277a05ad22710e1019e03386691702170c05a801b151211060968b48836b13dcae540b580ce19a45c0800f0c322cac08f80b509de1bcc4df40b580ce003c30c8b2b0b5a19a45c085c32c1241845a44067801e091c05a866900ce006c5858c6710e633da05ac0670036170c05a8c27019b04b455840b580ce16142b985ad09ee03341fc82110b86006c29f85e10f1613ac3ed80b50bd61ae435e86bb0202117c235887710f658344e4884b0986447c40e81b50dd21c7c4588507025a26f467388ab088262a22b9c5ad0ae516161fc8067003617842d680fb0ae613dc3ed80b5020211ac28087208ae70fe436484ef32ae570c2c2857316091b268d6896a813713bc2ef4067801e0ff419286690136319c42e866917fa16b42e28923124e17ac6c684ef13a21424033822d08d6047c9a986c927de1c941c29896924721dc3e8947f1d26352204dc00f0136128e1928eb2813716b44918b990baa170c3998c1512aa318428493530ab2270462b845f0bd615dc04d86870945248e0078325023e16b42e187332ff221d446089270bd217ac2bb84ef0892248c17f925319cd2836430887094132e649388c409187230c5df4a0796922a24ae58b1e88a3114426049fb866a096cc2649f780ce0e124f8c0a902b9274e08f86f2932356bc007498187e65cca4b1c40325f50b9e1f480f10646497c35683e9056a03c4173414b856a052a495c111022e00c2492c3e9056a03c4191964f029654ec92f480d879e20344b195e90f9e07bc70648fb875649aa406d209079e258c0fa95e88bcf3c4c5dc44a18d7208b608f88fa827703548c9405383664e12007c053001e24ac116805315ba006c09c8cc480a716b4116800f00a62a2409a85e680a71754116800f130224943348b0b09ee1e7463383ff2f2e12840808d8d101a014c09d80d5033d183e27b860f10e12496116875b12492606116801b001e19a44c08b0b19ee59fc5fe49818cd2249603885770ae604d42e1896b0c8a2bec58282af005e00b403384ef02022492461d27119a108b62d6800f045a230c495c6691a45230e007822d16ae551c61988c307f213ecae185850ae63472461d547186617144e59061198a22ee1f0883b864e5592116c5ad1076003caa3822d0cd2319a116c83b001e08b42f3c669170108b641d800f0baa19a411685770ae635ec6c6846b117508b600786690b8a20ecc58948f020206cc1fd8733045a52ac4e88d490bce230c5fe483b8b5a0fdc007954710762cac360802f0f8227042b98c610a121e7a41dc92b051e00bc46b84ef137e) (ReplayFast.packedGroup 6 0xfc41e889291a8e58dc1f2833917f654c4b9249299aca0fc41e8893517f65b0420b911b104e1bdc3e88928926b4a546c587b9072232c2494c3d1043e05ccbf18d8b0e5a490c3a297eb06a1249e35996c5124e1df46b28cf5056e32c4494885b1a8d24a61c891be856f0fc415b4927ad2635941f88cf52d8a3484aa489d52d8216c406a95b11b152496078885510be071c3174923823200c2477c0a70415236e27d815c91a313ec52448c3ab1239cc1db81c1038e0da40b69554917f39cc08e81c1038e05b40aa4151828605449fb46a185721a82458d5b1032e218c10343a790120e9c40d488987221ee243cc40730a121a6053803090b70ce45c5484b816648fa379c4fb0de520ee20392bf29565b6c959483783120664018479789f61e5a406c1b32ecd0adeb60954884a30adcaaa424f849e094440d47c789f21f1a400c5b92b351ff6934955a8f8f11ac2ff934e8f3709a4018474b866e004a383ce73023a3a849fb941b27dd1b1e36395708dfb1b0478c46d194ba209a363d6210eb9195e2e995028a7316dc29c443ba53210ea2bbc7011bf115ce1ee8e0085770ebc15d96b088130f9cb34818d08b608ba1ced2372acd0e3e84f90a1092642621aed1cd23de12547c6431b8b961832165cb1b16d2060c5ae416796fe059c16586b30ef659dc5a442cb8ef661f20b3cb7f1b8a059a129c163117d0776395935f036638aa0b3cb8116ce0b2c0ee8b7f31ce209490e81671656576c1238b7d2eaa2d5a0b3ca8931ce209490e922107a2247c10885cb244a24dc7ae96492b260404082810316ae06cc38986650d721aec932828902ce2dec0718b7d0a8e094c5a483330d661aa48c54253824a06f20b3c5b131aa1bf40b341bdac9e094c42d803082cf639c41298d50dca21a43e38801109a15240b381bc85972d9c0ee83f316fe54fc5a495490b62173c27e86b716f507765c082cb16ce0fcc1e88b7f123e2c7c544820f0b6a59fc5a498e731aa389c41288270dee1a9c352921d10121f4410f822102e6035c18d8b2b042a07745ab93bd16fa171cca887630cca1b94149885116c21ff4c3d41dd880a1b04baa875f16fa1c4c0ee9623329204045bd82fb306609ec1c78b6086370f442da98e7104e1f4411080d701b6087c412921d24420fcc71386a50d4e63542e5840911a24892165cb6707e60f445bf8b1f0b6a55245a482cb165653fcaed8b5716fa171c30642cb87a2172c3068b57013f4a644128dba811306cc071406790e23312013c00f007602240138067059609242d6879b10ee2204913882d013e0294c3786a90739027e044802700ce16b4007809f00760b2c124879b10ee489c052826a85974d5c2d988c503a6116c0cfc19f10a9043e27b8adc80cf027c0138089001e019c08785ad0f3621dc4409227105a0b2c489410f86362204416810f059719ac20c410f863621dc91382cb04d5019e1248d45021e24d46c4402780ce0ce404483e70076003c39689f31e2a020c0f09325004e195c3838350863716b43cd42cd8d5221c499a88e080cf16b4007803b01120b347bf879b10ee2204913882d10e2019c6208c4d184e27ac842857318c2249461940678f3621d4910803b2d26019a166cf7f0492358c6318d450b5a0f441f889490b8a0e4c4ee8edf2a92189c11d8d8905ea33cc41581010b7615dc0f4872d01e20fa4b2788231aee0d7411885eb0dee13bc9218db508560d4449f80a91dc5046e08d8bd902fa2fda08dc17902f6350a044c03b001e027c08d808917c616b43cd8881105a59f45d640898b5a003c01d809f02361e6c166831b10ee489c044826b10ee489c440882d24a60e76b3e8c7684d721c466e4089867202241f2826a863716b4007803b013e046c3cd88770fa249c4440882d1a5e4214b4988ee859b16b4007803b013e046c3cd88770fa249c4913887524420b34b1386a91d220f94613991919b9019ec8c80671a150b3669799191411046e2d68d6317f21ba4631811b1a8a1cb4b4c80a519e655241f786d11a3d029619c82150e96029415c95950e0e0d8a08dcd63196a0fbcb498d1e813f56e401dc00f0236364401d8d670ada1704c908881105a59f4659403b801e046c6c8856d0b5a1e6c43b88790fa2489c1cd887119ee0b34633831b0f162c2c659803b012a027c6a4431b97fa24a406892710dee05cc5008d48859b0f842d6879b10ee489c43a92210ada06dcb0f8067059a0e7469181010eae0c84351926b1c060c6c5fe45738ada24e41c988db156107f69348870823716b4363800f101a15cc08d879b10ea48742b68877244e0a3c10a88711282337468582931075046e2b986c7001e20343cd8879073621dc9138875243a15b41478871023620dc0fe884a906f21c441b884b848e331241bc3e3106e341456e8c83012a027e1ca809e82371e2c08d8cc483fb08fc0fe4573801e1b1c406879b10ea487443b856d1096489c3e88215051e21c44a08be30ae6342c66e833924a20f94001826a9097003c363880d0f3621dc9138875243a0854147887110960f7c7488bbf05262f2a425d22710e21f44461877311dd203612495471ac6181c1238d1e8d8f16b4406884b0ada1b1c444894118992226363879b10ea48741478c3310ee489c4388c2707d220da425c00f10960b0c6b1484b801e203463183f904920f8c3c58cf30e9a))) (q (ReplayFast.packedGroup 6 0x3c4c5db40fd8b5a64b2052d793014a03f40e395471a15071e07e81c701fa2884bcd80fd014a2d4c1dd8445049215b456d84f70bda21ec3db88c50202265c63f444595b613dc00d80371982629c35c922a877700ec5a940fdaf2603f213fc27f05f5070606f8cd081fb03f40138b6082e304b45dc4135b26e49045dc411587fe217207ec1152c6603f2091cbbb17ca2f9c438886113d9045607e979b014a28c207ec0a5024604d4aa38d6702e2576408a82150bc2287408e85dd2b1239cc50b83b507560eec0e0844509de2754b6480fd099213a49b785152ddd1116c758d63051e235c4118a34826b048c51d8123014a04d457c84f7147216bcb3f8ce5003657642f5924510ed04d62228a39026a2b349d5828e826b16bc09a4a39947228ee22283ff065a485a51ccbe3032a59a42c5923c946b1794519c5651ac1288e36086a907b655d44384123944602940918a31804e2d9a091c027163e0ffc42e83df0bba5e5ca4681230732464c8c3940a83fb2a5c0fe828e945721c454b4a239446029401d954716cd288e01d8a110b5e04d454449718e1e0b3a1bcc56d0aca2e1a052c971014a34120e3c02716a1029605297c5014a288c4b88a2b17b2002e08e85dd2b1239cc1d581c1038e116c005860106f128ae5078d48944b2f742b28bda924b2254a7e88ed030e163c49249d5ab120edc73996112aaa2752511ca232f8a0292511c97100762d824b8c971142a287a510c03b16ad287e0138b56943b0fb450dc3e501b928669368870942b101419c976892e30294be289708c3315c430c497192e2029450a8a1787ca562446183b5325528563038a11804e2e02507c5c3138525c60528971141e0456924958b01da039c08a4a0f814a283c4b8417182e206640b881cb040b02b41024a0f8b5a56241d583b507a20fbc8428825243a283c5fe90852a62209a507c11d0bba39cc0e389311cb61ae427784e9099220dc1b480ad041925c61f780270c0e25c24e4c04926551c862e182dc814b02944e487210c822ba44fe82c32de234224fec4f707de3f9a390c0a5139227f4565872115b127f605289c91a0a13dc207934907de39c4412921d051e16b47f39549049227f466c49c9888a27224f3c5af079e24ba4e4d633081e0cbc2f0976292ff06a446948498e4e5ffa06ec70f2a5102960138a89004e03745a882c316b621240528b4290930b0c5ad812d0b82212412440dd87de13dc2f0800f1fce0372390c721210925c62318b4e90771cb441d42fd90f21ae417e482f87a60fd41a34821ae0e53c22a9c97f22321a14a3294ed0aa50b1ebd482c68ea70f5c3a946ef880e1cb4326c1c3304918de1f89085104a209c910823b0c0608e221dc3f1071316d4aa44347855e1aa41a343518d520abc09b434786920d1c16094d2869356041a4831baf7e0b1a039c07319610b7e09b882680e70b7c039832719e901ce6a382df00e60c8c67a407380e661ac6b283cb06350b7e03982bf0d665b1416f83250712351c19282bf2d8a1acc12e8e7f227a44841ca816706a21cfc89d83490876575c0e4882e88770f4c6328d211042364a1a8c2a12e2a0d421c4d46529da53bc14c42df857e5b14359843b0efa0b7c8df429b899618da039c0730eee193214cc29b07120a641518f5e8713455c14b8f9685430e24150829d053e3e5a150cf71054246f2326c75900e50e26890913705463d52039c43b05be0e24039864d146e10ec16f81e3029a0cac65880f101de24cc96380210106069c377464d88760b7c039864d07130c8c35983888c9b053419582d9268232c2265c4cb12e20d72265c48d0932126c7bd4351828e054c0b04073887601cc16f835106460e26b6290b686a3132c039832b06a24b1c33b96d9002a101cc00872d07120eb4b3a43518656132c03984070e5a1cd4a018387075a0bbc3268350935b43bc7a481f3203d132e21d84cb05be0c8c03990b7216a32c44d684d10db642c40a989e709f635e24d6d0b52eea054c36d90b0853746f47b8829b2295264680d900d03da3caa34ccf8d2d86121c7c04637b2763e2a265d69306550b7e5078991193d0b6e04281e080e71a8c35982df05b626844d6941d0c8e1ab434c876d08760c8c0f18073258e008400a8079124223ccc5281a680e71cf421d8cb1141e132c4998517286e12bc84090ad20d242cc85780730011132e39e843b1962283c1dc81e30c6e051c05484cb04522722265c4cb035518de4998cb08997101c1c58637099526b635989a1135a32c2507c395072e34d24d6c32305b626b42aa8079268126b616d89ac94135f4c6ae49f1802a069a4efc4fb0d5d27260f181ab1392404cc3f8bde8ac707340e1816c882717544828562848702ccafd4171abaa0cec42a411586d216342c5824504860ed408a8855082605c24eac0ad06d1204e5bb8202867f0cfc0c588128c435a2431049c9835660d4809499187263252401c2af005a0404b318991100526fe2778156932313bcad6497fa2c653bc88c431b9b26319418d8d2092ab058c0c080049253172cc0f46c7879a1b1a45fc8c3015a22fa493c533044d1c6e38d84148877059c21d97a518c910ee49389290876364a49ac323056a3b5a21dcd650876351cb1b83e506722feca9888271b7510ee6b283d1126a34846588391087524d62e58d6507a21832494c9271aca) (q (ReplayFast.packedGroup 6 0xc9c90b83b50802493430c85ad0b8a22346c8841d1b110cd6052809b040a00b4631888f07be33cc2d686af066a0354ac58bf8911f00b4283433587b20abc1fa821124a6230446488cb1036201c3eb833512064b5410f459d8b5e15062e284b1941a17a20cec4ef244e177a016c205001e167404d802d096206744d28e868963226c33485ad02620f7c4468541064e12c4447897f2b2d223e52b8d8d1af615c43ca4541913619a42d6888d07ea223c36095972e3e1504469488f8b8a33dc6c6805300ce35ea446cbfd0d8200bcb8f89ef03663b9a2a0c7d103661502016c59d040a026c33485ad0b8a1e74322896b16160abc017802d09de25b4cab487f8b5a1e745508b0f15a61b041ee86a91e3107f60fe8aa490f7210c10f459d840a026c052859d001d21ae46788708b3b19a443585ad18ce00bc27789c10b3a27a44d280b30a665cda434c0ad10d121ae33485ad10d62ac23a6c56104151c863078a928d932adc5d0967f18591abe157887f10e11866b1b86408a3f0f744c742318ae2317c3908b96840b0814124809b014a318c28f8d630a0e08c45fc451f87ea09246b185072c6e1d3404e423187ea0f3c8158ea7082e13c40b98825046235da283c02716f90b462e28249005221c46ad80b3132d08c605992211e020822102c09b014a0814007823105a216b43ce85070a3e16764318e868a3f167430c800f0962147a30cc5ad0b8a0fbc1e8860d0d91167600796cb0c523a1c28fc3d10b5a1e742e283ef225a105c27889ef05ba2542283c01b065e111674b97ae85a308c400783ef1136006c2d6879d111d08c611882d107de2e641e78ea7082e05cc412882710564874411828f18ce489c2d685d5001e5b2c39586291d0e11141f29719094a141c95942d18462003c84282d10b3a25dc7434231801e178444d974f032a006c197851f046242142cec825243a0a3c633451f8bc21404cab98db205246048b5851f18c108c639583e72d961e94b7e858d0b3a129411896f52c191116357861908891abe9298c2485a316b41f7801b065e4214413922705a2427c753954911ce148461442d190e22e3a102c09b014a313400785e1136616b4102877d05a2359c017890f10c612c62ea833b2d9611ac27d86af016627a425f81192e6e14cc49f816d2976481cb9d42d185a2243c44642d1801e11ac27d86af016612fc08c92c706560b4464d42058b5a26cc007833b07ea1714b65872b0c52243c2f5887510f648843cc8239036624f42af8473096205b41288837040a00c2258c72b0d66288435c86c509621d1434286e094431cac2ea96cb25660ed41d583b72d7212c407c98d90e8927a623584fb0d5e02cc25d8119022652ec41b8372936716b43ce8af2932f230446592210fae08e440680d08dfb1aa41ed86fc8f3b13dc3ce46298f4a13ec2ce86288f2b16bc1fa85c5223e57b42f48069021221dc913879492a328bc21d863690c714242ea846b09f602cc25d844f12a21324430c11309c91e569298434888b55246144241973631b432c89c283530f3470e409b801a3412033c5711471003650f80a501361e5403383df0b5a348c2e18c3307f20034b1b8327179606a43ee88771eba36642f581b3020213bc103820b02b6014c05380e9081500366198d230b5a019c1ef842f0c820f7c00689db01ba2f32006c3f90aca447c006952480cf30cc12080670b8a11144308cc507f2171443184f11a2a014e4d280b302e6014c10548638b8a4182430cccd0052494c68d88cb1d322692222c5c512d21114ac98861021e572c32248618b8a086c2d68ac909ee265c2f5406780ce09061f68d1c80cf218c2d689b32492065444d8d2307f2019c27789a510c257b43e08101048126ce2e28bb717a600a435483db20c221c45e4826309de23043298565179d218e08780678b8a16b42f58877244e019a430c5650ae2345a3cad79b0137287c052809b10c6342c4c6879510c20f9406e82c31a5121864309637136617141e889e893670b0c5e9479590c6029450f809b1a1626341f28c3b0f2a037461a47958b861e542b29715186d218e0528c331a160fc44f981b31dbe17ba430c64110270f442d688608f2b0f442d68fdc8137287c1f68a3b143e02944d9809a838f0ce41f381952b16218c409409b81360fc41e885ad147a1e540e38a3f10c3159499d41c78b5a0fc451e83d10b8a226c4f481c68f2b171416184448137344c5108cc10b8a1e54430856520c2489c04d8d0e9477029450f89b3185e26342d68c2f2a92307a4d9c3ed186628ec68583f10b5a28f44d98a3f0aca63144f94a3faa9233224d9c1311a16226c39589b2947b552466349b387e216b4aa489b31dbe15c42f79745198528ee6198d0b021e3fb2510c3ed1a191b3e2d783f10b8a21d443b92210fa21b3a314c0b30c511b3e2f7823b0d9e48224aac793097d1b3e4aa98ee838f0fc42e28a21176e2f340e38bd3079a4cec89688250ae213bc90e86cf179128e62d6887109e254724edd2490b22065410983df07f60ce475982d72815094e0348253043d26ce2e285ad0bd221dc91388710fa21e545db89b307a2571c4ed822100d2030c21a4a3589de194a510c5af0b562f3250bc1f503de4e124cbc87710ea0f7c1fd83391d2253c45e947958b5a1e54430c87119811116571812d19990eeebc48960838f) (ReplayFast.packedGroup 6 0xce492680a3001a0fd443f84331806288c5d74433868a00441ef8339249a028c00683f5005a170421980531b0113961fd833907be0d1400683f5002200b42e0991d223e17a40d9887510ee264c4b094f109ca3a4455244e591de4e82118c345014600b42e085e910ee489c4388123868a028c00683f5002200b42e0853f046227cc0d9911f04724884412830d2576048a186c7770ccd08c61a280a3001a0fd4008802d0b8214fc4a0896b0ad615944dc83d107da078c2f0823119d21ef45e089c5061a13924dcc345014600b44b58941002214fc091c3ed024525ae4a08345014600341fa802d0b8217a4c67887710ea0ce45dd8ce5036306c4748494186720d1400880a3005a14fc1ef924d128228844f6823108662f024a0c3fb07be0ce443a887729e23a445e347bd82462b4c3d88bc08f5f0f74129474b825a2a4a390c8c1119648843eb86e78472094e91082110476093c12940a380220fb405146cf8006502a30cc5ad0dcd10be2e18c668147028c42d8010846333f42b28d008247337c2b28ce0821b17142f584ef09e225ac4e98ce681b31ec42d783f10b8a5ccc7538825104e48843e885ef047664cc034816301c203640c2810d0f5e1ef205ac93f0e89028e05a80a3048e309a051c231016a028c0918a97178e55cc2174123846202d409189f5058633f2186c7130a31048e1ee82310b8a02d405185ad05e6048cab98ce51372337c421887b0a3e08840c0830c8247004405180b50b5a08c409185c515a62b5c28f85650ae23d7443d8b07159e06cc0b9833b14220822091c3dd0b8a0bcc2f4887510ee48843e89227043e08843aa8173007a1bdc091957319ca26e466f830d82ee28ba118c0b5177e02d411889f519e104a61ee87d1244e04a410f42d187e20f742e282110bd2571c88f88770fa236cc3678252846302d4051823105a255cc66f85650ae233841868cda85a32b4c56685650cd22c1a118c3dd0b8a02d405185ad0bd221dc3e89227043e1d540b986f7024655cc66e412394022b3205ac0a3048e048c11880b5152655cc5ca969312822e8205ac231024616b4123801105a202d443b963b1bba245c63842d1848e048c11885ad0962170416845418b8a17a443b88750422447caf68db3103601a43a54231824608b62d685408247091c0088123045a2e6c2b28917173908b609180a3048e18641168725156631b44669573105a2604627422d848e028c09186190aca15c451995730e4208b462582311302317a390d92318a20b741529732845b004405996cb045a13ec2358a3b2e6d1866630856505a356bc63141238c320b4405185ad0e4255cc4e781228e43171455080290aca1c82091c123131e2faa390c5c504922a945158a9d20c228d4460461985a255e42d689cf2b5e048a28cc0b31e1a265cab444e5a6aa545c30c964885a3028c2d68a3d0e420d1400883d903c60b44929843b1182232c6b68a1324421f5c51f42d18022171410885650ae228cc08f92530876418446088cb244e13bc3eb98ff0a32213426184e505a20fe46b844e58baa177c272846b1abd28f605187212ae628cc2198b0e946700442b28917160d1c86abc95af087628cc6b140a3947a1c842e285ad014617a443a9221148e5a4c5e383f92a4a3d7438981b3292d291e51e87210b8a16b405185e910ee21d43d8969306723a4c20194f119c92906beb8f1481471c842e285ad147a29045e085650ae22f0c5de830d178e11ac05188750c55290609887b1148256bc12485652af2337a520c3450022078c2e283dd09ee17ac43a887724421f4491380d1248214844e28cfd147f3d741298d98947b21cc3904a3b897e192c18749e98b8a06d2390c247184e04c439082472cfe27a409c86c8922f1ccc48b49e9973615942b88249172e0c36b65872b061a4fa2390c24713d21c845c749e98b5a59fc1238c2909ee17b443b87d1244e03444f481730a461bdc1b9946d21890c36b7e830c945f3d740028d98944337744f68bc09423137c07d85129237246c1594a0d86de000c3e049e9a48264dc5c74851a226309a3e0c3392a1e20dc1b6c21906d9166e1919722802300441a280c1047f178411f82932e46166c733877d1e2a0c2443c47a3842217a443a922110ee0fe43e095251b323d746d986910cca1c542a48851283e032440740118f46004401385ad13d22d9c1f8954916910046bcd80112a1a1e8c28389e9068a03041fe802717020ce4a78887513da08124f4c027165500463d180272f362cac0088a10885f0b0c5dd401187be00442178b14802321c4913801090f716b41ee887a931f1714438819d833a4182283c00f0a0d25fe001836e92ef16bc58f496dafbe21da4a8c48523c910b69c1831686f301347d943358bc210b41bc85650ada0fcc19a48cfb1b25b1a44dc3d90b5e087a447c4f715111e8e1a282470181118e1cc82288183029404d802d0182009cbcd846316560f7c5c080111d222c7a231d50d0b5a2e0423180708e4b21c461446af87de42143d197128c335e4412940c1805a026c052802716ce0304595821107de170407e85650b5a0f448428edf104e5a3411c87d11b66094c58f40c196ce543406080fd08c715945bd40c187de17042d68b2d07a2030220ec4fb0e490cd62318b4a840b009c5bd402d81360294102802d18c60cd428383df0c82)))) (q (q (ReplayFast.packedGroup 6 0x44bc1c344318a9e01a42d697930146648c218850f134a02cc0b9820b038606bc02888711182232c90e882318c6179412584ef18da057caad8325186910c6bc984308a9f5e4c47a450f944e2e5a279c183049510c6c918a38819b140475b4069819a33740669793189a1714034812d15e50e861fc95ed0a8e545a034c0a3019a34bc03483a11ac61aac6b08197275203541668c9a87433a8c9cb890100f25c54056845b1159033606683a109e60f441f885c508622b42279c4f30a1e02cc9cb450f8146033466883a10b8a01a419f8ce705ea33c2279c0a3019a01a46688cf30d5622c467843a1af260334613435b8bae11ac2878628867f065c28487af27510bd6ab18571067e232a066c0cd01465e4c034854f0b5a0bd41ad8ecd09e50d6e6208c610e0263544738c672b5e26c217ac2f5032e597c9d4805501ce256c482872885eb310463082f5118e204460a8701079a09741c8835b07421ee2279cab1079a211219fc823324103362a7979318c65e4c2e080cd00d222c42a7979301460cfa1d1c6ab15650cfe19f8c6286a326944e0433f98821aac63042f592b2242c62042b78b822bc42d6856b0bd109ae3299221243a0bd412441a3989231b44448c1c81b335b4c198d3680d301a4bc980d9056e068c08f8c4d0b8a040468583f504761f74913826a858b0fe41fa8d12856f03645f140e18d0e21aa06cc0d901c2179c2e2806902020fc411d9221104a4b8c3d882b701462b2c1c88ab8856f038403482b70b8a04041f8823b079e0fc4b7342b7af26309cbc980690146310408f8350821b070c19f40e180d20404bc98b990b8a0fc411d9221104a3c4c5df406981c23374bc9806901c2043407d80a3189a171457980df2b963e7c2798f231a5e02c464d82710f91068e66e8c4d0b8a06d4579410d97c60386086979300d203843d8885101f6028c6208c270b5e63bc3e888270faa201c7df87b1079e48346e3894107460b141a98fbb13721ce49e0410d80d22b4408685e1056d0436bc9806915610386bc9810d173213dc5df83cd01c104360348a9e81c316b48964069821a01a42f68cdd014634bc685989f193501c62e285af0bd201c4070410d8b3a17b4086806903465a4c3de47e7932e21c23deccdd0b5e0bcc2e281310146359c07085eb121e570c6b187e7016616bc44d993302e6035439486210a261ef44b0c1c30061257e01e817512ba23022cec5ed021a01a42ce8cdc81c321d49108f5d10ee1f442d783d9113664cc070816312bb488410883f9049e28ba310c1cd041117b60348be2821b01a4bc98c4c80d301a42f385ed01b2171409889bd0c6e331206cc5e7087617b2034c5e700d2068c28b85ed01b223bcb49851701b216bc098862119e6049c0868cf68c430f3c2e28cf718ee0e444ee85470c4123be0518cd081b30f3c2d782f307e21714108813103c603647898ea7104a209c0bf817524421f442f7823b31de36cc00245ed8a9e2efa2f3c5e72f26028c6208c2706a325044138c3313620d422f3d7930bce17b43dfd793184d17b6bc995492d260b9a0c2cc3f0ad63112034c1a30b5a061428b80688bcf16bc5cc418592d6028cbc98c41030a20ac4118ddd0bda318c43189c0830b257460a40698b8a17a4440882d10ee1f441f8911f2b8e078c789806907964cea034c0690146179c4da920931de00f40b1818501861efa0d1c1a31ac2068c051895f11de1f6446680a31225257e0d18be291df257c4b047e78f9e1cde910921d05eb1f9c7ae41a392fe634c0d182f50e6e33c41f881831d4d1cde4bf98d303460bd41e783f10b8a04c47898825104e40ac75392210fa213bc278818302fe05d42f7823b044235d452180d5000a02cc17989ce85eb028c66885c5014627142f485eb1e2613c44128d431a7248842b285ef0e6e35120d1cbbf31a6274c17a88ef31a617142f58f13104a35644f792211e02068a4e9c0a317b1273e1958158938b0fc4440882d2e6523be440882d12ba23ba4dcc2e72e6525febc988f512d660cc630496baf262e62120c98d1d4e060c1208c3492c35f8c667495f913635840c18d2e9283421461948f58146310217ac3f10b8a0f2c2f482f511020e4441688ef87e25ccc5d1487fb12a100c32680308f7b02c402ec44f0a76533402e47af832e16ec9a585370e164e8a392c24715b918260da8cf688df04b45e341cb89ee16bc30440a1abaa072c47a8019032611bc05046f987de24ba357c2490d57257c4f64667abb60922302d2531595150627b91c889cb0974bcf424b8aca092a219c19901620832118c97f2f4d048e12380a4814716b41a280a3046200342198123014a31341f795488963090462742318866048c1a280a3005a029400680112f360fb4118856518da1c9435486c107ee0f6c302443382460d1405180a5184d048e008885b024508c62e084b0824716b41a280a3001a0fd4008802d024610cc11885650a820fb4aa48be488675e6c09183450146003401685c10022078c21984e50aca150433386af17f9199e00883ed17c915061a280a3005a159400683f50b8200440f183dd0e4221c2272c5c10bd22204416908509ca2fac1ed82630d561e8a272c5c10bd221dc91387d110ea0fd488f81b92bda042415783dd25821ebc07092410df21502219c123068a028c01684e50ad615941ef83450022) (q (ReplayFast.packedGroup 6 0xfe46cc891b1035014e07a805319e103d607a8053027223bc2e285ab12222b4207ac05301ea01a41f1958d11de04d446e8cc4826b014c07a80691efe33da07ac13900a601a409a80f509ce17142d58911027503d60298139026a60cc03481710cd2014c09c81350b8a028c13a8bc301ea092c2788173134a2ef20b8c06900a604e409a85c530662f1cab188c1243a556cac98237176d04d62e280a31772147c1ee89b5042216ac03481711596295427b809b0bd63ffc43b86a50fa2489c0949395043e04d406d80d702ee146ca0f81812af233620c0cd99098a04143c84171814626d4034813102e23364334877719aa02fc2b283250f2a026a0b8c5c512d2147c1ee85ab10f6556c4218d991eba05dc0c08005272904ee54b8ad702760f54218413b952e2b3c1ea8571033904e63df805380a65e4c09c806902763dfc32c812c80a75e4c09c806902763dfc32c805301462acc57585ad1efe2c3c1fc83e310e21bf44608adf243a1d845618713059a03541148513032621fa09dc13900a601a4bc980a302e221cc09d4171956617142d6802910e22bf446088cb104617a40b882490cd2178c38e41718e6e56e438e413b973606d42e086590cd231a209cc13b0b8a05c409c8053025a01a40e2831b1dde2c1a18dc24b02e6464c06a82cd158107160518ae8827701a40b8813900a65e4c7bf81c5027610bc096413b8e02558c35488c710220c6c553817302760b320e2c0691efe16acbc980a3155631242e185410aca3bbc6224171838a014c034831d02e2116c273c6690d5d116e02981c5063a05c4c1980530272071418e81710b8a11bcab186ab1182178c12441718b8a028c0da8170863b04e40e2805300d2028c18e845b0cd21ddc12485650e021aa4273445b814601a40298139038a0c741e9871d08b610c60ce97e30aca10c43e7445b9456230435584318bc62c1a18ec8711182232c41189ed160e19a42f18aee838b16ac02980692f26028c18e81c5086219a412485c10aca1502218d8330bbe1d2a18eca9330662aaa18dc3db154e097418e831a838b2e4c0da85c30b8231243348c44833b16ac0c1854e8273014cbc984310ae207142b2824900d23dfc051819d10e604e462f419d8ae225cc573991b16060674ab141c5af2610c40348053014615c42b2845b0492143c33481c488b72f5c57389e9187d10c6029843100d23dfcbc980a308b6183c7bf85ab3236389222dc60f323600a4573443180d216ac02997930862116c3348e250bbf170c2e286c886a364bc1a8445b8862014c357443180a610c422d45d79f8a462a273d1ff0c4a47ea218c0a32f26014c03486690862128c8599071053a3d1488e8e18894753cca32820c88b7028c12485c113da21dc91381712b9a18120b8c171153510c6c978abd036a2e9a147c74d041908b6059874d1349014ebc9806900a63dfc11684a30166082c0d989a5030e16b42f383d318c2363435488711e32230435c92211d0a13ec080879709ce11b422d422d845a159402984a30b5a0a3c0599397086201a2147c06900a63dfc1f1958d094626940c3819301665e4c43888c1243a175c1479397186d175e63888ff0226277a251d79300d2014c7bf822d07c656342ef85ad0bae31846c684a30ad61bf469245e78146350a2efc5710baf16b462b8d7b0dfa3452261c5c50fcd1286354887110f61bf44af8de4858f17140144237864a563435c83af058d07164c78a2c80cf567c60940538986019c02983d3045a01a40518237306616b42e281c5094200a46be44a18ad621c446087372b7228b211bc27517fe15ac4388bef118202cc4d29221041606cc0e181af00a208dcadc8c0284eb15c42b2956317e2230405989a52442082c0d981c3035e0144adc8c07046f3a140808796838b02cc2e289a5041605cc0d981c3035e014410f87cf0fa2488443b82370bd604044df406780a608b4034979300ce07143bb80bf064a09d42b28c17313e30d213acc19313e30da0e2d79300a608b443888c1243a1aa403480a3038a31a4636856b2eaa143c61a80b3134a0c94a798c170d6609d20e2c56518c5019e5ce85651735014e11680692f26028c0e280530cd2019c33485c510e2418401488cb244e13bc3eb889b02e626942ef8a2c80cf0f6c2d685c517c2019c35486fd1e32128404d405381465e4c034822d038a28942e285d70eee02fc192809b07ea014c38186252ced175e2eb8d4b1a9e21c42f2c7371181175e2e285710aca34f46a9859d87f2014a0e2cb9318860f642b88565187e311405989a51dce19a40e28c49035e170c02886a90506026c19282428a9f17144b685e8845b08b4034854f0947128cb8a454f845a130e034939703a21ccc751993107f6386405980ad0c9a5cfc965435194722eaa163c11f2a0d08b6034822d0b5a0d44163843187c63dfc6c8958d0dfa347a163c0a300d210c42d683e3058e3dfc6c6958d0dfa3472163c0691efe14142e2821100d23acc19282c707f2558c12580f5118205cc277921d109a39e48c989310986162c0a1970a858f0f4c3548d2319661c04157825d058d10c62d683e31efe3524ac686fd01350d46bc980a318823184631824b0b8205cc1a880f485071b04401426394721aa41318bf480cf2f6c0338bd6845b08b403483fb08621cb43bb876d017e0a0ca7481cd075a) (ReplayFast.packedGroup 6 0x267c388419d90ee1f449048875244217bc91383f1079e17142d7824b248206742908252833b0fc42d7824b05a1014ec358c4d30d600bc0ce832300a60904162802484d71b6c3528064848300bc01283cf0b5e083cb8a8241186627041f79085013a446c7538825104e20a435186f702e6093c3fc86a10a76305422686db0d4a09e40328c41067a24fc9614065841e5fb41a783570ffe0a9c15582b100ca09f41d84241936216bc142990480a700941e7986b005e0674191821b131a105c415882304d60904029809a84d70094c35826b1382218c012819d005e0c8cc35992304e909ae1e785af1cb6319a029c053005a27b4258419d833a00bc45f8c4c833b09ac141819d004a16bc059811f09f6056406a98ef0fb223343e88877005e0ad445f986f18c260cc35189ed18824854a5d973718c5067601782832aba22fc217802f050622fc4e08025023e55742d785eb10ee09c40ce83f309d61ae447d86de84d700bc141955d117e09ac772992284d700bc1418025023e557445f85af04d602cc27d815901aa63bc3e888770bd637941638a1b18810b1e36b869318cd09ae01285af138217ac1358876850700bc45f8c4d005e22fc0128283058b0b142e0802d18c260cc62042c59866318416e9084850b17046314283804a00bc45f8c33050642146208819104d0a0e1f785af005e0d148428ea72236209c0b986f7074a5c2213acc331386319a138c881105a21dc01297ed083109ae01787d1244e5c24904924125465a3a029c0530135098e6ab856b1ac50946bee968e84970f5443b982d110108de2d7854f101a447a029c053187a283c62441c7918603bc4ea41c58b8616bc8fa419dad3a31220c0ce8712990096012802f07c20c9c0c0816501e208a41df818582aa061c0348922830300bc01283e1064e60a43408181173216b44464181979600bc01283e12b1900960178025124a03c4b1b893507d208a494a8173030231340c28d2e8303009401780f107d208a40c394fd0b5223b40b2818107a201a4018811902ae13bc8964181804a00bc07883e9045205cc94a9637124a05940c08c40804b00945f141778e5a21e436286cb070a490c05a40dd8b5a0f2c896402581ba00942d683f10b8a0f2c017819d02ee2f2c305841713de2094910809d223608e435186f703661a84203872d166e02d20bbc177033b0b0c5fe4025804a0674be28b98833b61ac5c886071741009601780250586067206ecbd9038a071c04d80dd03fb176c41d40dd838e00b401783e501ba181c4098c02838f166c01741c580a62e620ced55d174106162e289131a163584460824b05ea48746b18d572b2e0d6c6b3418198c2092c9cb8c6282ef557401741298b6a04a20b8c88f02cd058600182d6827716c41b3413987e20b1209ad637038d04b6013897681d3009450a40e18b8a24a206bc5ad02cd030604d8d0680530afc014406f868a0302016c345005900361a2800c8077078c01d406981d20942013c1e3004d01161de804480cf251c0d6405dac9e10aa029c025014900be014979300d2014cb2b802f184e171402e80a315a22efc66889bd07ba13dc52a8fff0bd61a9443a88770fa2489c45499432482036c06b817302ea1bdc1a7853b01ea4bd467b877714cd00be09a80670b8a014c01780690052595c5df859d19ed019e01487be805f014c0348139026200a403480532cae5e4c61385c500ba028c67b8bbf19a2339c1ea84f1108621ec11085eb007a05d4017887480bb16bc5df402f805e2572014c06900a604e4014806700ba171403780e12b9e572cae687cf09de09ac30440e180ce00a4029805d00de0384ae1824900e321c42f2807081c32c2c037c06707b216bc02e89a502e6286410f4067805221cc03480530272014c03480672cae28ac460921d00ba00a40fe8aa51532592438980fb0a26111c43f406780d2014c02e80292cae028c05986b300ce1a043bb832500de08443548f9b237e44f414e8ba7105e2e92033c05300d2595c5fe806900a6595c02e80b3041616b40d9802907b61aa443886fd1e32230435c92211d0a04043cb806701aa026c1668ba480cf0ff419292932b19017601480e113d201740338afa81c3017401485c500d2014cb2b8067025a2a7202ec06900a6017420087770e061c2c182405d826200a4051805d0b5e0f6407082c7191a128465540e18146078c02985170052017403380e100d201bc12e906930ee0c9409d83f90986051c0a987f502c104ee108882f1a3503861ec85af0b8a350443883f90e41019e163802880bb01a401480532cae5e4c051806707a6038402e83510ad61fd45d840e18b8a2fd44388263131e230439b8bf080cf2e9c5eb805d89e20382014d79300520174b3f8ab080bb01a4029965712d500a6034802900a65e4c051806701660174b2b87771882269485f907d04ba05cc1a996ff1719019e01480692f26028c334877721ee128c0c2907d00ce09742b58c1880bb09c499e94f300b900a603480532cae5e4c05184a3005202cc22389a50416062c0bb8c4107a604ec2e1817112660dc49a04177864a24ac46d402982ee0604c3b83250276170c0148b97050a30c20c0d92f0052304a0bbcc49187e170c014413580d2100409a805282e33034354828282772e8461d989f183904e620081358eee221a07ad2210422))) (q (ReplayFast.packedGroup 6 0x945c040dd801a02940128071001e09243558d8c801b02a40064079804a00ec599402987d2090c0758197021a210431084df00f20adc0498874801b0094014800d18ce04cc619402d804a319a014cab1001b00a40068a55005a028c50d8010805b028c15f802d001a00442e2809d2ab61b0446988d72e3e1f8441181b3037636644f6810911e210d444e8aa081371524262884c80531714007802914aa026c08785ad07ae09242f5887510ee489c3aa87570dfe037439b87a281bb0094691402995ba171404e85ad001e2c1c012806f00520374574864511d21aacaad971f160a234c1d081bb2cae042421a8a9e81bb171457983d10c1a02760128b0a80df009c5444065ae020f941b687c10672502ca87879a806f009c620806116c10096b4980a9004e0094052803700ca026c0e2802f0c8227f45584065804a026c01b812f004a026c01b8065013a0f940378641004a026c01b83ef01fa239c2b286f72a522c1204ec037004a026c0978ae880cb1714051802f168a06a45414037815256e401280a5189a009404d95b9136500960138025048e0372012c0dd2f8a019401280dd2b7202740bb88a304c609243208037065e13dcc2c42638b5e17040b885ea82ef0094544409d80ca00941358a79162e13dc1f785ad2a923f9c3208b1480cb0094adc8b66804b037413182850b5a00bc92383cb2b72009432085c1024e019456e860b02ee655a032d5b9004a00bc32085c1024e1aac1e58adf11e20fbc842860b11ce0274753882710521a9436d87f900ca2b0a142d5b9004a00bc32085ad248e0f2c2e0826b17961be454f426381ba0a14adc8025005e190435585ad0b822bcc27b8d610bd621dcbf6802f2b72009400d840d2e2e07240bb982b04c646ba142d5b904d62f8a06ec0a9052a5a4c06e41278b5a0a9a06ec2850b8216b41e5826b01ba2ac409382a7914618aa093c6f9172103762e085ad07960fc449786ab01ba049c6ee83f11dbe20d206ec26b154203740bb84f115390a16054828484d702a4013826b052b003c124426b8b820a9c12b826b08820a52102c00f040a092214ac26b054e095c14a80270b5a29fcaa483ef2d262a02135c2a704ae0a5432080270b5a17040b885eb110220b41358418840b1aac10242aba52a00ba153c295054e00bc01381711fda2caa153c01b049217041538295079616b41558ab109ee17ac440882d1ce25a4c61942ab852a05dccab80dc854f003c12485c1052a16b43558c6107e20f2c1b2429581520a14adc8a3104af095c0174285ab7216b45799693189a1e7468542838d562bd2007c00f003600ba13ec0a9151109d60088a8284af09d40c387a704ae007c420427591da0b841da83e904521e0c20d42578bba064c0c387a7052a1802129c2572cf1090e2dd9890847701dc0f0423787aa0d1412d97dd25ca0d64ca1422d85961e840dec17902fa2f920a5c5050aed04b60e1940c815301c4adc80a880e306742838027033a2e04054814b064a3acc054812d004e06740988b1f00e20bfc5a4414b804e06745c0819d004e04b45ab80d70152052c58f878b0dfa2d220a5c12d033a009c06b8131123e1b04acb86fd2e3e234c0dd8589074102a6013819d16ce02a4b49814a8153009c0ce81bd0152141a0dec01116c102a60ce802701ae04b41f8814b0b8a04c45ab891f0d56552476f80dd0c6e1cb45bd8b490bde08ec27784f1163e446c03481b302022dc437b81bd1b6a490c054846d130d052e0ce802717020674013814a825b06740138b2b2a8e06740138b2b048e009c0ce8b672f8a067401381c5025a08dc28385e10efa067401380d70796003c2e08b5707de42ac7ee822d066908de09698a5046d04b60ce8027165606740088027025a2d840ce802716ce090c013819d04a62d244f0826b87222cf2129c027163d090e923819d004e2c7c3bc86b9048504b6013819d038a06740138b67033a04b40138b1f0a0e0f2c0ce80270b82094c5ab83ef082e3a9c41388290ff2247c59e911b04d6389a129c02716ae17ac1f7824a84871a4c5c04237833a01bc007889511e60474a048e72845b629419541c580de0294594419d805e22ec01240d9840e082c053825480a723441168242804b00bc06c8323033a014c01285af2aba047c0e280b309f6056406a83dd272a210c6b341c5805e0364191955d056a067402985c5004a16bc48785eb1ace21dc47d81c481b300bc012821b04a609f4029819d016609d406c85db09f601a4059872d0dde21e441d86c50d9608dc0e696d900621cd41b1893f08a108de1c58729313a155206cc1391ada03641ee802d0aca08da13ec253033a09d40bb8d6684eb094c02983f90eb6171401285e10a321c4c9aa96490366234c70a872884a7067402985c5004a16bc13a82530a7e00b448789150bd509d6772825382620094029819d1a16282c1318794833b094c029802f0646047c1f88025079e16bc0ce80b309f6056406a8942833b00bcaae82f30b8a00942d781e3026206742f582c313a1094e01280530b8a00a4098825304fa09d4059828505860a0c1ad82a70aca60cc0168d44854f290c31b8d1c850b0fc41e7823684fb014c12980250b8a00a4098827d058605dc141ca570c6e348a0bbc5db02ed09f60148275939617142788a290c6d09c6c198d2884a740ac0124241933a) (q (ReplayFast.packedGroup 6 0x31ac38085b113560e4460d403780de00dc012840f07ae01c47379295065e427c1f88417104a1cdc6914071801a3484037c037004a01bc94a840f065e065c95b80d507ae006c73783f10422427c8088417104a209c39b834b15ad01be2e483d71c3a015e0068b08806f0f5c012803700360fc420b8827244e558c68e4037960a16c4380802507e2446a012c0252a42342c0129521189a0094a908037004a39bc02b40618ace06fa02bcf391acd00ee3548cdc806f0094a908af2804b00340128c531872595c7bf8c6b18e6558c2e387fc804b0094014c00d1a4100960068211004a041c1fa80292cae135c94a8ce3055e1aa43a9880b0bb60bf2014c025004e00a4017c00d1b1500a60068f7f07ea041c2e485052ac62304910921d047a06cc1038173037e151cb248d92804f00346b24025801a0f5c57b8ae1156a595c2e48f7f161a2c4438085b12a16556a00dc5c91c3900460068758801f0eac122400d801e028c11f800c801f02a400d800f00c20044b3f8cd08037003c013801b002200a45b0400f804e00440078025006d00a6320856d0051009e00d8011001a00bc1f08321004e60a401d82ff188100ee008801b005e0f840068321004e60a42d6800f15361e3c5c9402780e2170400d800d005e0c841f085ad0022003c0128aef10a62f8200dc011003601bc02b8027007501be0078025002200345778be11a6e1ec41238c488037006c02b80610022072c697406180222ba202bc011001e2a6c3c08bd480370044007800d004a2bbc00d8be0804f009c0e58b5c8077004413a8ae50dd2048c555403780762c6200dcd370f625ba462440118152006c008803700ae009c06b85c3001e00340b88a070bd6072c43b87ed1461015e008806e806f009c0078b1e803700dc008c0570b5e01c42e0802f001a006c049805700f2006c00885af00e2170400684f70bd621d439b80608037015c03c802f001a006c19083e105fe60a4558401b80ae01e403885c1004a17843be801b15e60fccc17824b0ec21c4c3a389f90c321a342238276803701e402b807100360a0a03cc0570b5e01c42e0802f001a027403c810901270c841f0885280f301c42e0812680af004403885c1005e003c00685ad00ae01e4049832107c260a427b85eb10ea1cdc5cc409380e2015c03c85ad0b8213dc2f588750e6e01c42e0800f001a5ba40d48b9480f3003c54f4057801e05da01bc02701f900b62848e0f27bd006e1f9801100e215942e189e716090046054801b002200dc2d7802d0b8617a443b87d128fe00a402b95cd1691015e3e8947f151100b600d8011006e00a4016822a805300340148640806f006c008803700ae16b42e185e910ee489c03c8027001e183c58a4079801e28aa02bc773001900de0078025154a00dc320860f178d00de0078025154a00342e0877308dd0046008801b8036170c1eb80250bc216b42f48877244e1d543be86f723761d241aa8353205a015c89a401b8126029401b80b50c82092400d95db0f6201e205ac0250eca37744518b6e806f00945488af9006e1d9433340a5812601c46ee88772fda42ca049c00f004a2fac2f0877d23760e445da4061add2170c0d48c4c806f009454886e9156d00b601285c10eca2a44ae68b4e80530c841f087231bb9006e007802517d62be467295cd001a00941238c5480230294006400f804a00ec016801b002200a406b800f04a22d82007c061006e006c0168029001a003c1238b2a801f1acc06b85c3026205c42f58875243a003c00684030bc20fe43ed96492b26024ca7881010e261ae4144828b06820af406683850169018600682b50036035c01685c3005204c40b885eb10ea100c5188321307604545954037803600a40988011040a2d82016c0251702006e014801b005a0184006802f056a0fa401b821301b9018603080710b5a17040d440dd832a502c001896280c300340178061014a3132016c01b001a00bc030802c803700a42d680dd00e20fe42e0800d005e0ad4098801b0bc2100c27b85eb0fb632b4275887502021c4c35c922130363d74144828b03660494066864d10fe137c0c9820881bb0374006802f07d2084c012812f1a9206543679250825f0fc403885c11d49037600680251ace02963b9802e805302a4544809d001a084c017877300520b0c1498ae480530274006802f00c200a41f980a50b5a00bc1f4824301d6593c0cb85bb001a043443f85d90e26188465680ab32ad0296038839f074500a604e800d005e0184038828300522ab2038c02f033a1902006c0250076037450f800d0266551c06e80710b8604bc0e281b50c8202941ff85dd109e48bc0cd8101041a111c045995712761eea0dad793168606d458b40a5825e0034bc980dd001a029458b84f316b10716006954701ba5e4c540413380e204bc09980dd12760712128c5c3035107162e180dd001a029468581a987e63a92099c07101ba02a41618ada825f0374006825716ad0376012803b025e0374006954700de5e4c00640dd81ba04be0998070821f07241c540dd84fa003405283d700e206742e1860d15e501c6012803b01ba00340528345004a01c400782490d56043c2e083d70b5a04bc0bb84f70bd621dc3e8922713c60344128875482ef00945fe412f804a01c404e410f804a3632084c0251acd037606e82ab01fb) (ReplayFast.packedGroup 6 0x1afc13f409f801a038404f802b026203744ff8bdf1aa2311c2e4843b0c6e335caae80c081bb003404f80e1005601cc098969301ba049c099c00d17f5049e00685db10f21ae4b4996dd080e1cb4b728131022a049c1c897ed104e421464341278b6a0afc1e892e3324a255c4498825104e035435186a51012093c3e880d102ea05fc1a7881b055a031417680e5075a1ea41c3877f0ff609ec08582fa822b003463240dd801a5b74b728115173e2f445e286a901ba0abcb2186d125a1045600696dd0b6a55246158cff199627340a440e1af8a027e006802b07a25e940708d5517be354462385c70876183466b809f01810386006802b2f4a01cc006986307a21df40708c0518122e7c2e3860d17a2047c38d97f90722209410e973317890386006986307a216d4c17954901c2047c2018115024e340cbe5821c824f003438d8391043a31ea08ac00d18de31cc61585c70ec61ae436f40e1801a618c2da954902620454070812714ea18dc69641278b6a1d8438996bd0e8504560068c6f18e65d5461c40b5801a2fccc198d7e814b00346a3402baaae02d401597a518cd00ae052843b005502d6052802b016a10ec1f9820f079a1c246a28391068e347ca7f8c18816b02d42e383f324a6230490e97550ec61ae44e389b7023e30ca05acf13104a488490e8d992b26040435c89b6805702d41e68be10d52173c27e86b70d122334416951b17420fc40158bb4816b02d4bd28b98816b13f41f98bd9016a047c92a86b92b262364416802b175902d61bb85a907e60f3435486fd2a960e445d240a5822a02d40528d530b9e13f435b98331b2d02961f9812719e6173c27e86b7014a23ac6229241119a20b40158c18824f173c27e86b7079e172c3068133023e049c92a83230d7231e466a83912f9104ce69298331a0904be0a79806816b02d467b8115016a029409781330b9e13f435b898d04e21adc09881a30b9218dcc198a648293172431b413399b204cc0528c48826716d45018cd9079e078c09883f10b9218dc68483231b76427c4128827025248843e886e6816b045405a94ff023a13f405283770e0e049619588d0816b04cc61385c707e60f3c0a484fd023e049492a830b06060c2405a4149879e183466241338b8e04cca93812f079e1834c198d1c8267171c1e7860d1a0a04be191812789fa04961bb811f27de4954468815d014e506a091ce1f0e890456bd28b9907e22f645d683910f72549c5fb40dd842220ba054c52f05f20022052c4fd038d0286050802504920ca439993971c32548c0c980b88143003401a80250492028455a80cb15da2b541f8800d004a092405287b925a25c3c58640a5801a02a201ac0250492084c01a85bb02465c3203cc0250492575403c95d2806b00d40528e6f004d029600680cb0d6600d426b85b9259a13bc194857919ba34bc6b08d570e0216c435490ef2192124c3a84035806a0ca40128249067e028473780cb01ba309c17380a518c1037606583d101ba33441f88417134e33c206ec035065215e41f885b901961acc96684ef1e2620a43cc80a51aea024c87786e30926432201ac00d004a092406580dd014201bc39595af2dba1a0c01a406f801a135a01ac417104e489c08a803500de311a08ac00d022900d620b8827244e049401a80c0824b003410895631a4e20bc1324123935e27da08accd72ac633ea084c29b099604241ae849123a5042624e98f081fb003467197d51a69037600698728197009412480910ee65c52048c0250492032c0484039a12e41fc81a90a1071e00e485340cb91da0fa439981d110fe2594075822e812300941248733004a092406580910baa2424311858d0ab2259426a83e904520804907886700ad0246012824911da0fa445289050abe57244b2841b08e60242038c00d00e22bb2048c193030e18ba012c00d004a568c048800d004a568c58440a58b625522012c0a5004a0ca400380dd01fa065c94a9345041903f601280a501ba16e496685cf065214fc07e810881bb4adca7585130326061c06e4109814a16e401282bb080614fc10998f728c24fcc1068193044a205c12f94f681fb173c20185b904260fa415a814904be0f1c0108289025614544cc861a81bb00c41d6950e816b397c20b40a5801a351c01280a507c61dcc94f80b5019a035e006825d2d8a1acc83a40cd801a32c205ac00d0ee633d2054c39115890296006802500ae5a4c26b409d87e61dc2012c09d2b460094682809d2b46009405285c7015223949c984ef07ee108c44f40a9814a0274ad1802501523ce462040a9813a568c0128ae8814b027473795a3004a352204ec00d004a02740608ae101470034048409d804a02747bf97930146276c42d40a3801a2bb46238f391aa90276bc9800d004a02741f381952a1a554c37b8091001a2bdc58683d10b6259343aa409d801a2bb46238d3520725be2049c6a919e101e61d596aa80e3558c5864025af260092030c00d1b2500de2828060804b00dc012840f00e201e494a832f1866065c95b80d51cde4a548428e3720222094413921d06965d546164079801a065c20783d72dba30e494a95b118560cbc06a82af0d525f0436383551bfe0d1a038c037004a01bc737898d00e230d43dc8391181901c6012803700de39bc8428825104e487491395632eaa31b2037c00d2dba))))) (q (q (q (ReplayFast.packedGroup 6 0x27c6ab8d611ac600dc69742d7828e00e40a980a70166053410380ad060222dc48282d68603163c89342d79132506c4db42c792ca4b320a8d3232e3256543b48151129d0ab6ad1816685370fcc1ce4299836e4122147c16d132909ce3548de084c3034c43441c789fa62840e341938a3a174c2dc8663032621546e7424b89fa1ada11ec5d3120d071e3838376824b13f40e3811d2a8e53fc092422f87e25b9cb46420399e205ec0b341cb8eb6103c0e58bbf07ce080c35a82258d661df41ad91048407309c6dd83d10b9618341f988252442487411c956703661c4ca4b8cc48397072c2da83f30b0a36ec0d8c339104a06c441341cbb0d60fcc38282492eaa171cab387630e2a1c5c35d8cc50b6a083c1e883f3081e0cccc73911b1c4e209441386f70d461a9c12787d1110603449ca883102e603542258373123242620cbc77b1da1035e19c8a0d2aa501c60a0828e806713e40cb40058b620cec71340038052001406683210516028c05280030642035a008c21704c20dec326400580520c940018203047a0c8414d822f077209cc1d082250022001412382d6802301c4929965704950016014823d00220c94001822f04060ee4190829b07b609cc163821104ba1ddc0e583f906920ab42e583a1044a0ff446088c91196488490e88070fae5924ac988e10e261ae406a864d312a144c0188299060e3d74002824b0326464a002c03306823f54002817501a10a6618f95a9071500461fe9583002109ce1fe83df067210b41b7423d84060c84bed4203864a0c84200400386420d6c1ff805f06420f4c139841f29e651944d6823d04e6395ca3294f329de000c13a834b0532080c1808042847b4a7ca3294ef04e6102c14c967f0479102e1398e57253e5194a7980030602010cb3f8203054d0ffe190832507fe1006354829a87ff0f4c19282c7045e0c84a66946529e653bc139800305320c041ff91bf205e0d5490143ff9cae107c4d68043040608921e9c3250787028c02b43bf92664b1c9a043bda0263cf41d9d7ab2fc10ec6012880104910e967d28fc903ea3f321d0c2c7072a08ba1cfc0df17f90dfe3548cf686771aa45df43198d52309a0aad5db02a907661ad97ae82ab0ffca2d9547049200940e981d9117a551c124802503a607640b3846102aa464c420935b06b61acc4d6415588c2551c0ec80cd0492009429e805702ce02540518f3d072a0292097c40506fe516a06cc27f036e09c205ac059255500e645d8039025e02d406e812f01b20c640aa856304150c660348119106e0832151c28f02bd04be06c806900e604bc42584fb134a20dc0cc846d12aa1692097c073117604bc19181c383fa1df2097c07301b206040978185a1fe42fc7a690d10546125c115412f80e606041a2832301b2078c22190bf1e9a002440a9095036a13447b040d980d221a40b280a7016600e445d81c301ba102c103403980d217540e88ee7272e02b4434833b0a2201cc01c84710e5e104a05ac8ed02ca03c41f481850451010605a81a2807301a4056890502ca03642de803900d221a428880ad120a644c266847707660f0c0978e02807301a4056890510d21444c89855d329601a4056890501b221a428880cd3226081c0b285bd0746029c71c92d90006169c02084d906320e3c034886907460e7c01c92d9074208aa1d1c4372b650e8630a909c807301a4056890530065f74a4c8038873f01a44348511015a24140538e3902ca056c1cf8003300a0104ad08983308901062888040873f01a44348511015a24140538e3902ca0bac1cf95a112ce01060c580410b7a136cc89439f875a27921c7c0a70aa90d660fa835880031b943f2871f000222e43fb8660870b43b42a290d686e317240db865c801b0034b6e4367801a60d21b2c00d141101ce006807282cf00340b34363801a18ca02fc00d00bd0d76006986286b70034b624359801a4e7a1abc00d16610d4600689cc869700345a64341801a23f219fc00d19950cd60068d94863b0034635431b801a2e12185c00d1ad50c260068d26860b003467f4303801a360a17fc00d1b1d0bf60068d6e85f3003462e42f5801a2e7a170c00d188d0b760068c5285af003455a42d1801a2db2166c00d13fd0b2e0068cd6858f003457642c5801a2d8a161c00d1a990aee0068d50856f003469a42b1801a3552155c00d17110a9e0068b228537003456a4295801a30aa145c00d19e90a160068ce28507003467d427f801a2cfa13ec00d192909de0068c8684eb003463d4271801a306a135c00d193d098e0068be884bf00346044257801a2f7a128c00d1801092e0068aa28487003465f423f801a32da11ec00d176508be0068ac4845700346544225801a2a3a10ec00d17a108260068d10840b00346b941cb801a2c420e2c00d1a0506fe0068d86836b00346bc41a9801a2c020d1c00d1a7d06760068d1883370034676408987f2172c2e888d30fba592411c87130111065e2e587ac832b2fb46bd8d571c1234e20bbcf4d0b7e43da0b8ce8f2c6101b62dc92490069007e00f84c900d9053e293952b0a4905261e883972bd1049e5d680df18ed042e27c936081cb01ec23a40e18b7259a206ec00d013e3592062c5b507a24b8cc9289571126209441386fb0dfe1a94404824f0fa203440ba817f069e206c06280e50f521dfc3fd88830216) (q (ReplayFast.packedGroup 6 0xf40da40db86da619a01ed2290ef6006e6ab803d1af6036c00d81b481b7345406d85510369036e01e8d7a813b0fcc3138825243a0e4c2e589392c920b0c4ee403d87e606541a7803d17da0f3c20b8a291376315c41288270b963ce4910921d0566489c3b18761244a08e490698ef043e1af435d81050206036c0b180f52c4e1e4437586a70c2100f61a78195194600f41f981b5081e01b40b3967d104a488490e8c570b963ce413782392c9234540d9871301c635d404e8dd31a710d3e01e8afa832b00f457d8233194600f40da840f069e2fb44dd8194869f01b40b380bd012a3cec00ec331003a0cca0cac21b0566065201ec34f06ce00f41f78367069e0f3c1f9929912e90fbe1a783cf06ce172c3068d1486cf61ac62b434f836a56145f643378e861bc43a342c383661c4c0718248832b04c410d98ef18ae06e4c738827036a1d6c10d840f244e490437b951b059e06540b342b38b6a2fb2153c1732a0a1652137c39707a20ffa0e0c1c115d1095e4288ab0849f2fdc06f8cf0845f05940b3422d8b2e17e20eec1dd072e0e5415b41dd84d60e4c13e41bb83760a9c1628183063506ee1b382c304ad06e61168ce6813b084c1378293013a100200dc77501fe1dd4a96877507a20fbc842882515f6315c9108107003608d40ee82488187151486d403d8876339a009c5b50b920fc410883d1045e105cb8e8e272236209441386a52442093c3e88239272a06ec0dc80c3007a004c21a878d0f0e006c159880f0ffe2074376834f066d0246a9f8090880337140e58cee87ff43346bb43fd87a20fc4b73991887a70f4c3bb803900ae5e4c1f0956500060fd60308f3902290f5601c83c287770ce41fd83ba87a7017c01c8056813b103c04e407189fe01c20f4c1e913b90f2e1e883db050901f69ab807d11890ef61de82b7079e095a1dec3cb07aa098a0f2c13103c90dee07d8fad03cb0dec14541db82aa04520c6c395012a0ef20b0c16103b606340f28f82877f1f2c0d543b9ac920c1ebef88d280e30c1c059807102b90e8635482ca873f465436b919687330c9405f877b07310e763548c7687330c94ac683e103b10dee02b80df02650de61cf8b0a845b2bec06f8bec837b08b40de8bd4800319b4000437587de00a21b5c0a507261ee4017436580de0d22161c17b05850d26c358056861361ac1e1421d81820874bf1830886830f3c4c48e7085bf0fbc15782df0eb90c8eb60832302650c9e162839104fd0c8ec2e80a4860f02cc27f815e85af2e64c8c8bf884531b04acb971f2a2a180c46941fda09e3db40f691ae83cb076c2418f9083b705840c6849909023e120c6c49d093625420c2cf150ef9058634c96c3093e12248f041518b1a521205ac635235501fe1d59734808b194405a402bb0d605441bb8327008a00ac0b3807f02a654fc19185fd0b1a173c35b8c4d1ac2342c5f183f506e20f74bbd8d630f9e1dd4b298d66808b01fc0a3815102a6226403d85fd06ee16a42e786b7060254fc0a6802b064661ac1e889b1082e20944139221243a1f44913804517320b5c5e5404582ce6174bbe8d4318c234741f299192b2e61bc3aa8d891b1a1a8c37b86cd008a0de405d4151b0d60334193802700fe054c0a6814700e605840a8967d104e1f44191800d072e051c0a98133128a03440b9818527de501cb608573005d0616191800d026601cc0a3814d2d8200bc4d586f7320201ec1f289ab11261bdc351853b008a12a41ba416187ca01a4a7e8229073201ec9f741518056059a03fc02b02ce061427e85fd0eea06141bb84fd03ca0584191807f10de582c2ff8151295901fe191818509fa0ddc490807f0056173c35b9205031a16340b081e5129a05cc193810903b607f44e397751756304c64c82d987e25c720fec02b0d6e4814270941b02ae03bc95693f083b713f41bb88990bfe040408e86b918ae54546bd418d89a244bc2ff418583ca248419383230056058403f81fd0efa0634386870f06d648ec9028185258e1a3c33a81da831b1d0c221874880ff24840f2816100d20c9ca9f80f1073204640ab807f315606343be873a831b0794a7e858b064620ea03fd4fd0b52162c2c681e512420634034839901e24e6c0b087f32a7e0f94191832700fe020c042883b03b71df47ab8f61045501fe42f81db067220ec1b7877d0dee5d7c824836500fe00344d541e5805601cca9f85cf09fa1adc0f24161805613ec0b080732a7e173c35b825582ce07960d5892082c313ec01583e503ca54fc2e799450bfa1adc2c6859302ce0ce4c358921240a1e7c992825506de52ec0b084c1114e1cf41c542558e7e249a0f9c1f7207907961f2802b06460c9c0f280f105b2033419c940b06de0efc387920483cb13ec0ab80371e2a1df47a690f7212a42fc0fb829704fd0626153971d05a105964c8816503ca07cc81e41659e8a07a4796403789a2650425f402b8072059401b8323064e54b427e837700d2062401582551182487468595970eea359a12ac25512250b5eacb877517f90626193986b189a00ae1bb806909fa54fc01b8327031200ac12ac20d04163a8441b4189806e4e5a0b2c1650b6e00e20b2c377007100de01c8147029a054c05980ad014e0c0445b8869006e09542db850d08cd00de01c8147029a054c18088b710d20b5c0c481730166059419183272e2a) (ReplayFast.packedGroup 6 0x67ea8c8351038a08a414a413580e60ce4c35802b053e04d4201819f050a0c2c17e82dd04c6494c1f688c105a253c40d18a410409067e0e983ed0266067c1f88271052a0d5c1cb89e083a70a0c128843b0639067e1e88417104e1f4438780d102e65b8a09ac0730056543409a819f061608fc18d83cb072e0c2c18e90cd0669067e20285b30812162c122922f03a6050c0cf43ef88064afa1ecc55f095a0b1a1eac52b130909e607d8278818743cc0619044874f0e9c86b90ed05f2431a1e3c3c706920d7487043c7a18a0a3c86143bd8292438a1dad0f721a20d7487f43a7874e0cb41ae90c0874f435418190c4873f651427c84c6870b173c4304383a836044c4db42ed87ca0bb2116c58f04590e068b7917b05f246221bcd16d065a45a21b6c385207d0dae07e806e86cf02a4124401b892a006a1b1c68700350d76249801a8133026400d434f89ea006a1a6c49100350d26247801a868f126c00d43378ade006a198c48b00350cbe244801a865b121c00d432b890a006a193c48300350c96240801a864711fc00d430388fa006a17cc47b00350ba623c801a858b127c00d428f8932006a129c40304a50006148800084ff00ac147419387ce118a0c3c1870325027e207809e8143103c050423582822722036c13100d900d60988034843b084441041fd87b60d1a0f4c5b9256e012c44541bb8b9616d450b81e91c35008601089f0831310e499b4149891a006a07ec76b01fa06240a4805702ce09fc099819b2d8261720c4cecd2bb6052407e805703fa19a439595af001a09fc1de8417104e1f44913821d031206ec08382e12ac60c720ddc1d10abe599422f801b09ea0a7c9444189877a105c41487b7104a48840dd818904ca041c11a88650366599400d426584ca0b8213fc1fd01fa015c33480352b5e09f448687a50036140427a829f213909f61ad86b3065e428a132c3571c0e0bd207ed5af01fa00e4c358149001a07f4395816706461a0c1b541498cd2009a07ed71503fa19a407e827d04fe09ac13b82750726099207ec66903fa01cc0a482d101fa07742a941498cd261ac1e5897b0d72101c0fe872b001a00a417482e105960b141088149055e0e9c41242e983fa01cc1c8909685670d6c1d4802e83fb56bc15941b9837207f2161d075211a000488042b385661dac33481c285675b2c39584e324ce0ed41d584a5054f63643a042a1ad6a421214fc32b00560cc214ec5750035088e02f805680e31174345868d09fe17f439e873f00e200ac359832b09fe054415e86f4824b13fc059820b134a05a40b9807100560c043f180e309820214a5d80590a6600c43a285cf259a044cac2812507060df427485a902ae06bc7a7836f0d7203541ce83c904462ed478c8b8c8447384c11141b5805602cc359835b019a06d415094bb044d06d60158073019a0d6c359832b016606d47cd91bf053a0a7c89e41b58d1a00ac0da877c853f00ac2199488815302a476a4097812e006a13cc6b304ae0c647dc426fa30a0e7c8c286d90db64672115c561124108961bc8cf6838307045ec41bf841a24840b34023804642820dcc1b903ee26a2084c1090982006a0ded0a321421b6c84e41b99f1607bc79741b5a7821acc15e82788353245cb8a41a38146015c3be89f30a7e61ac0c28083264a06dc0d181a900564f0419541a9a022425c0fa909e8347068c35c86792e3e06a43b3877c8353028c02b986b1cce4124734872d07021c9c19c820504be252c1ae83890389068e051805703461cb41c0872706721cc43be8e671cd2252c11241a3a092410c39e903d207e40dc0fb86d91e5a40d40a9903a833b380c17489fb078d066e05180a4832b078c0de416382f205ec669416181060e1a082c31706e5040e0ee832705a1038e25f8161003501062f8801a807b0f5414a4023a13a1b64852401b8036065469c8103004600f41698bec8047040c0da877b00461f3c9108041007a038c0b18105032b06d407ac77b2af9038e07180f5036a1dec0118041007a041661f8657054e067207ac1b5032e315a071c023020a06d43bd87330e8e1d0c32480e32be63ae2071c7330cd206d43bd80230f9e48846a08f5d0366038c07a4105836a1decabe8d3c80471f3c91081b5020a1dec0cd810302c609240ca8701004635f20b1d25902c5066e0208167033606d432b877b007a2fb40bc8345008206760d59024833706d43bd81050fb223343e7921d007a2fb462d819b1af65d549298c31084e30920cdc1b50fa621640828c5b0276298c62c41958fb2233401e924117d9058e6e28d7a820b06d43bd81b5068a1ccc3a387430c9255ec12041038082059a07ac5cd0e661574ae489650b420cda05fd83d308d010602080bf069a1d0a05fc10301ea010405f86490d1e187ca8f858b1cf902fe0818041017e00f40828427064a53340dc80fb0d663edc7d78fb91f520a7c1ce4105808203d499080bf09fa61f41964103808255f207ac03d17da03d40d4810300825a043ea880701be0d8c1ec80bf0456139400140f5820a0be40818041007a2fb42da80bf000603d403941058082017c1a4410387a6066a020c77b02060fec01e96171dca0ce402041038ef60f4c0cd803d17da0c0c3bb81bf24a61aa446088c9243a201cbaa819d00060e6428580570346037c470822a81eb1bf4bcd81be807b))) (q (ReplayFast.packedGroup 6 0x44603984ff0bfa00440f18265005612ec071864b00aa522439f92ab06e654340c8903d3252078204fc071002202040db853f03c609940398337022e098c07181110672027c51b85fd12421cfc39e932531fa058204fc07100e64d8c29f8011010206dc0698337022e098c01586b3024a027c096c37f0dae5c7a04fc09f1f25049601586b300223e2c8d791f103e208e208bc07309fa045c0848675321e415c82e834d1e61045e14280728223416c82e832b1e61034e6e28072813f0cac8f3407184be00ac12e80110102068c03880d3013e2efc5ea8ba902fa2f9204fc25d002206540db85c900e64e1406883f90fa6027c42c813b1b8a35b2069d919219a1f741cb83930fa22e9cb238c90813f09740398dc51a6d020604f808100220994015807304be2efc5c986a925ce549c630409f84ca0974626808104ca0ce45cc801104ca00ac039950d01c20f9c9b1831918c205cc06a85690a0a16c4c3788c71192216440385290dee0dbc12d82c9184d0206040809f01a6045c132802b0221045e0088397329a1062088c2731815034e0088265005605cc0bd8c610e1e5b8a04fc26504ba3132040c26500e23184008856904ca00ac040977d0fb223340a5925318410206008826504ba00ac6119893187901c613d8072802301cc0b3807109fa01cc180808104be0974015829f07d6027c00881470222045c21e826a8023100c0ab862d016621a40038010813f01cc0a6857d04d5020612f807304ca0974015868529de098c2fe829f080602040a1814d1b8a1cf49cb97fd041606fc32683eb0d66027c02881af04561adc72b859900860c7c49986b918222354650408184ba098c14f840300e60c042fe873d2ffa1934b1e814704c101c60b38071014e054c0a6814700e600ac0a88301010221a441b812c81030ce4069862d076e0ebc5bb82012f1501c60b38073055a082c0df923f036607440e68837010244bc092807127f64952038c19902e600ac07186b3047209b43c98070824b06fc0b981b3005601cc27f83830d6608e4136408180e6082c0e681bf106e074491f825d010213fcc6d83830082110c1f7829e810301cc10581cd037e20dc180838500e6082c0df819903a248fc0408071094e0492038c07300e2089a040c8b300e600ac04084750b9e094433f811312c20e2a040c081047d0a16a9387e884f716dc1bb807284db1e14136423984ca00ac115831906760f441f88417104a209c91087d130ae08e2136c26d1f0e3e4c17c8f7c84db09b48ea832f238d09b600d832323cd09460ab8251326909ae10581bf021205a4136426584ba091c14f426389fa01ca115c25d005600ea0b1c163177d07e67a2832d1e8107262c5858d27e1048e6b08d8d02462fda0ddd4bd034a057a091c3f3079e06ea087c141045503761da85f3078e098a060c733257d02d63879860807b0c3401e90c705d2435a01ec349064e4302006c027007a015c09980fd04920f0cb49872d038659fc009800d118a5a640e4810f0202138435c827b06ea04cc2da83cf082e446c412882710121f4417d80d101820d5405a400d826616d41e7800d00520b8420b911b0682209c37b8173041a048c4f1403dad26070c07e986b001a0374039813303f20e2401e41f9879e602421d88270026206418241c3ad26070c081828502660994c35805726ae06cc16c82d1056e07e404a826a85b361ac02b8419104e1f440688167052b05e40cd4265850a04cc07e829505ba003413242958b6a0a544f0801305b20aac0bc82ba852b0b4410482b71e6a0bf2142c133078603f4c35829505a2082417e82dd2b0e1f74913925303fe0a1214ac3dd001a278420a882703fe0a541a590cd06090cd6359835b2341070e0e195ba85eb0f8402b80732ac9076e14a81db00065e3c17a431d81e223da18dd17522fe0c8c7b5430da1a6430c18190e282d70ad4201925102d50c2e1c0837906060d748bc42dfa13e150c84d4289814600d20d6d19323f206b20e9d497257e0a240e942b3ac160e9a157cf4105f23cfa012c02504910a2ea1d92f685071cf40714263a18e0ef4876425fab0a01ca12ec07309fa4c82128c67b09c211d411fd92902ad08c665c8bb506e232f20bec3db04ba0e540be870106c204ea05ac5fb016a469c2a591b8816b151405a41b58b9a16dc2fc8509329214dc32a8739037e266c0da41fd9e7a42cc0f6903683a710e49928fda836b116491d886d037d067e2dc80252a02092209bc3df246904d635483f3055e0b7c09b81fd11a6161caad406588060192074d1e305f2473a039c073033e074c2078339026a145c01580e92a1e119448b835b056603340da88c906c611d43cc86e30dba13bc35c8fb481d300ac1ad81d300e6067c074800d107a04d20cfc1350b62074c11885170056059c1ad86b3056661ac72b88c91196201c3eb977d033e0034aa4419f80e6074c11883cd0672100c09983e72706067a118c02b0515074e015828b30d601cc09a85b103a60bcc01381150dfa0c3403041d38006009a082c2bd0209067e18b8230826b01cc0158135033e0f7c017870f06721ccc46792c283470f741ed8bbe833f04d401795db01fa018408a83f9108e209495d8026826b61ac039802b026204d4001802f2a1a0f7c19c870f07da22841b7871904b61cb40cf8bbf05ea097c48188052b2d) (q (ReplayFast.packedGroup 6 0x4869cb802481ff04540308f39005100d6001810703b5004e02b80fd049200d409980270026045201ac057014600d40b380fd0492009c1fe8114802759fc00940f38ca2075206bd4bb05d619449e1406587ca019406b874f062d03b69059394818b175ccaa40b5818a64c405a9396818b03140e884fd03924b32062c0c501e603b401c80fd01eb1df419a40f3818a0fec21083ad2c2d03169cb8005018903b61b58056818b64c405ac4732b3a3862050c347064a05247ba409d800a515400140918cae1dec38788a1016a1c643a48731140a3aec347401d81222ba404e801d15e50276050809d153e0f3c0768ab107e2024457481b1082d02860798056813b015c079809115d203b45588339013a4874a789593080618fa04ec09115d2015cad1816701da2ac441280f5318d024604e816701fe2c2c0908af301da2ac402b809115a2028421d8a9e81232bcc0768ab107f2084402b82bf01222a7c06283911581048607f8b0b00ae1decc3e8057033e03b455883f9068a084456880fb1d2e1acc7e891bf0582128c89e40ff9b8a015a04ec057013a03ce6e28b0a813b0f5c0768ab100ae03cc5798949013a2c12079c0ed1562015c0798b0710022a7c0449833160903ce0768ab10b960fe402b81b7115e548454f40ed80ae174c0768af301fe059c0798ae92bb62c1ca8189eb160903ce02b80ed032e2bca076c0f315d203b4585805701fe059c7048a9f0c722b4409a872481ff546c02b40f380ae03cca8d816681e7015c0798411153d03ce0768b0b01e603d61cb8ac081e716d470483f3079e23a402b88931c3625144ab863b02e62c1437b99490492171c0d0829b0d22199415440ed80ae1dd407f80568143568c050405580aa057a075c32d1f61039e0058114805f00bc0a4835d230500be8b5828f22dd002e017979d005e002c006402f86ca00bc0aa81331072039c1e9816712e261ac02b82490336045c16987cf243a03ac0019755031a090a075c365005e055407383d302ce61ac02b89710336045c07580ed048503ae1b280e7005e20e4c35824900ae055409983d302ce25c40cd82d30f9e48742da81171bc21a8c07585c72ab6015c08b827701db02541ca8f630766409a075c3e102aa04cc2028215056a0c840ce83950199039e123836502aa04cc073986b2cfe015a073c33f038a00bc41c83050b8e0d940aa81330b6a61acaad83c311a60b2c3e89271014900be0059793005e61ac11181c30ef90296bc98166805f00bc0aa986b0266015cc19819a80fb025c05e8f4480f30dcc4c581be80eb0e7cc2f87c6803b03d402b400fa2ba412c2a291608017055400e800b0122174c2dc8079030e4adc20d80ed01ce0da4007400b803a0554144800b00ad007603e830930d6007403a8167212e3cec0fb909e803b055400e407d80fa029407980eb025d02960b38155024204c403e934701490486c35807d02aa048407981228243015c32f807d824201f4907986b02aa048e1998444824301f4907986b00ea059c0aa80a586661acc79d90a3012a0e7203ed86b02ce055402b806f118a01f407e8249014a27ac01785bb0a9a188c090827c80eb01d403b87c51f324ada03ac5d3285a091403a83ab1fe9045e14a813282230cbc19682f91e764284a1b909881d33e9c7e681ef1f91020604080e900b643bc09184e10222012403d94270ce2395c092812d000e1cfc08b8555062202ec21b8e1903523b94326867c825b020487791f702924762092d1b30292468a091d12b029241ba08bc11722a605248a741178a7e0a4439e82c322050446002815a81d304440748149064a471a088d1f123aa0ba48f340818222001425b84d30101044627d84d3219243e418190d8820b138413740e3800a057a069cdf3321d027e7fc8ff1200a00048034081a2e245f417c918a80e701cc7a290c506464352039c2af00360cbc8604071a1663cf400d90ac805700ac8e58f77065e470a015c02b00360c8c8ef402b9f020be47c540118be620ca002c0730b9e13f435b8071000a020412e802b0022097c6708d6917ce22d43ec88cd00e200ac040825d24a63382002c0731b8a0994038808104be00ac0028cf918c210ec5ff40058102099403882a50056097c00883d1082e209c3e8977b00090206039837700561acc039958501020044132825d0b1a16dc07e809f01a643bc14e812318c1034e03984fd073e4d4c23581470505027e07e858d00e656142e6826500560c6419d822b06fe0fc41ee8e6d082d020604080730bfa00ac359801100e613fc87b829d01264412040d57b00e501c6096807100561acc877802b0d66004404081b70a7e099482094e7216e07d480f40718022034c039809f09fe01c4040826504ba00ac09686b3036e14fc0718f3303ee414a071c6b303c610e4071808505b64c940b78105021241b41b9853929750416a448105053d038e0f1833908721acc25d80e30c965224955829f0e1e100c1b9932501060e1c39e97d9237d034e039809f09fe00ac03880d3002202040db853f03c6099408881250872045c25d80e30c965224955870f06e605140ab41178a7e09940408011036e034c039809f09fe045c092412d81a601c4040853f002200ac115837f3232072c91088251301049601586b320ba04b482f411180220994088903d022f078c04293251241) (ReplayFast.packedGroup 6 0xdcc0ea804d0e8a155cb1f41d581b21cf402d85588083083406c80a302a2010439e8559095e582a020c0f501e2083407980dd041a081c07a80f30972155c3a2804106bd07460678060839b431486a82e921c107260e48325029245a20e4d17705f245aa0e3c64904ce1d0a017c02f231102468bc918105d245b2001c09100050046008800281bb037400141b5836a000a0cfc19f000507161ec800283870a2c00141b191be000a0d6c1e9000506a629c8002834308b4001419da62e000a0cdd315000506661df8002832f4bdc0014195a6c2000a0c9c2c70005063632b8002830f065c00141858f56000a0a8c151000505f6ac2800282df08f40014161aa02000a085c10b0005055e4db800281c3038400140898112000a019c033000501b6036800282ab15e400141539d86000a0a6d34f0005052e2fa8002828f117400141459b8a000a0a1cdb7000504ee73e8002826b3aa40014133aa06000a097d321000504b6a758002824b55ec00141218f96000a08bd56f000504569e48002822754fc00141079132000a081d393000503fe1bb800281eb4d4400140f1a59a000a073c6b7000503662e68002819f173c00140cd8b6e000a059c4f9000502b63ba8002814f1dec00140a38bfa000a04ec5f9000502562fb8002810717cc00140818b72000a030c00300c202cc002808121aa015435b90e103760ba486240818006018405984fd0006001435b81bb00eb01d486982f9218501d6192814921810186001806109fa54b40a88301284e4d4405981c70cea02b489980a7074610dca0e873f0d1e1dd4434855d04fe044c0d9820131c60f5435c808118c25c7c1bf4061800602cc00280550d6e17dc0dd80dc80bf434c14790d680bb0c9419690e280af092c00140478006167c2c88599078a168c023405589fa000a023c5f9328a0042020c6470c9e1d1201cc557001d00d603a8002805342cc81b8545215d009e6f9940880430d3c00e400f897a0102006cdd10005002eca280038006015c00783990052003c010800300ae002c3c581328017039c005800d00420afc0018027059a08a4158402781ce00d400582d30f9e4874030400f80aa002e001805700420f0407e800d006a002c00782dd00ba0252007c00300ae00841e08027001e0f5c07e80350726017a007c0fd0042000c02b83c1001a00d415b82bb07a20774866400d801a011c4f980831e290036023800300ae008400680f1019e003c002877d2336107401c40478006015c010800d01e2011c0c9409587a2017a006c0cf00190186acb8060808f0084001806900ad00e61b180cc806b059c00180570072008600186b306b6015c00290a2801f025402386770006015c002800f07f60e642aa96d910ba00d401086772db264341174035a1ca1cf44c9400f812a00d408190bf012a00d40818469001e4f043be400f812a00d408180470cee000c02b8005321a1344b6c8f63209625f400780d922c100d602386770006015c0028035321a155426896d913e61df437980a2806b03d401a873f067202741f388ce81eb000c02b955d00a903660f682aa8147011c33b800300ae0014347864b0635025602386770006015c04a838f0cee5b6410540958006015c1cc800500725a4c07a4047812a011c70f80a3019f000c02b800529e9028e04a80471c3e000c02b8005030a42aa023c0470146033c006c00d00a9033e023800305e9028e0018057000a0fa418e409d801a1df2023c00300ae0014023809d08d20fec90c9564813b1acc04a94e50006015c0029067008e02740668291228e1cfc8a2835307420f7cc7e8420813b0254a72800300ae0014833809d0266011c00591a122861cfc39e87770522467c881827504e2090c32186e50cda0f742da8f190dfa1aec140409d808e000c02b80051d65011e04a94e50006015c002906706b61acc07a94372342450c78a91710e7e011c8b2919f03ba2dd204ac0cd0006015c002907f212e0a5c79d4067800a057202fc00b022a433417f40558efa00d60018057002f00148554015800a013c02a4013802e0054024854c8007000c0b3803500260f4c099806703b100d600983d306b61acc098821b03ca03ec04e8fc68027017c09880130412091c01a401380be04c400582dd00263ce4102405f80be103c098877d0016004a037c097069e04fa02ec39300160b82001c1310006002c01ac01300dd000e07380a3006a066c08b81330262017412481e3046606dc04a80030b6a3cd204ad0350312404202ed5db022a0dac07e805d07f604c404a800308420f841bd409584660fd202ec36b006b3acc04a805d00ce04c401a8582812b0ca402e406780ba04c41d8405d8262088c00182f302aa1ddc07f403582620554045812d006a00940b38095012e019c75980031242048c0b48439014606b4138810700b9019e0968131006a00940b380950492055406c405da64a15847e980851fae4ddc7ef4035825a0f8c01a809d2ac900d602e81e3025a055409883c3012e00d41fd83e3042624349a98e23024a0df4067405d811604c40904035811604c4090812d0262088c04b81e3025a022c0aa8eb31242048c05181d703be00d4486884100ba11ac9a9873d00cd00d61ad86b3006a3f92096c08b026204b4090c12102cd04b699084f9012d04964d18e3e8247022c0fe81eb03e5)))) (q (q (ReplayFast.packedGroup 6 0x1d0a017c0a1034900ae066800a801b003493980550096034c0158081030a040c0a68319001243bc031809080570034025805302ce00ac0a3810b005e0c641ce837f00760cec0b783f3072e2514049402f801a49cc069805302ce00ac87790b703de07dc0fa90411e92407c0b484af015e021c017945e80970154051802b02160034029816724e61a3439e804a80c7150c26e90d88097051c0258055000a1ae40be811f061e1124031803b0346359cb8f8f19036e16d45f3406387a2018c1bf916507e20e5c424823080c75c7c2e581b3036e5f24a4b87c280971ae409c817d0096018a029c02b000a014a025c3d1017600cc2e5808d00965f2205dc37f01ba389a031c03b03462f8c2da8f191acd00360158055000a0034031938101c50236b8f85cb036e5f241cb8bb080c740cc015810b00aa001425781d1015e02340318106811b19c417580c51c3e02ec369400d8056015406680f3001a12d429a873f0145003601580550ce240cc079800d0976113c3468005002e1cf439f81a900a603f419e819101f21a7c15c808d02da015408c819681fb06a40668113034e085c1a180f9019e578a006c0cd0056129c29a873f001903ce02a8150811b0154002808d05d60bb427097dd0975038e02a800509761fac07780d681bb16d45fe40cba136044484f40c585d65244c0040bb85720bb202fc001041a013ca3d405da61e070a02dc05f00ba016a02fc05f21a9027e0938ac0812305f4124408d800a056203ac0050179019e354816280c3000405e405ba1da0c9c870404b8b6a0f74b8f959303ce0c1a000c0cf0002015400280e7037500ae0159437000100be28498f48057000402a80e301fe0334a5e400180aa001402580a302a20004015815d01c604ac06c873d0aba15840df400180aa032c000814100aa0184051801b00960014098812b01fe016c07e8081023e04742eb82eb198a26f46138bbf045233da000c1d100aa028c030804b005e001405d815b0256016c024873f0a7e3fbc9f2873d20123fcc80580011ff5018602580610cea0242030c055014602d40b38337053a01d4025802f0e7e1cf4033808d20de024403080c5013d019e02a80b502ce01d403380e3021e06e205ac055000a0744151806680eb05241a380751e7d018602a80a30282006c025800500b602d4175896f19e1012e06e80fe805f0184025802e80c303cc0258061000a048c0468101284e14fc00b873f0e7a46448c7906700024582080c10100aa041a091c10100aa19d4a0c40f38202019a025c10100aa00140ae8075009607440b380f303ea015485840f380aa4062069c05503a901d6069804b8096015403a404b80960744a1740d383a2059c069814903ea4052069c149215901860808061018a034c0a4908281a7015484340c580ce074402a8005317e4f92030c06100aa4382030c0d3069243b4048810100ce05f402a8675284e018402d81d1000a42249f2868f283a012402589952fa20312033c05500cd034e002916c81230154002809081773ff480082e9200500be02a800523020154002802f069245b205ac05501e50186030814a811f393c1968e4680230364066850900220272043d40f10aa08ea041ce411c9e0d74729407188724b4a01ec4d51be622f2013c08509aa009a00dc01b007a023c159403d807a006c4d080e500af00d405e401b837e53e400d960b0211006e0df94f91342001c041807100e6006c069820b02ce048c522401b9c82369400d8e4e808307e4162833121a900f602a803d0082033c09d80ff01ba054439e855d0255010605689a1007a04ecc8780ff01ba191c020811f016901064d0800501fe021c9fb86b3019e015cc87804102ce155c042810f02be02ecc4c960b0e8900f609d8137007904ee00a9410826f40cc0ce40bb887e02ea05ac6ad27861a6a050c0d9019a238a048c1c9012100ae01580a1005602d47bc82e91f0504ae00294270cde0572079c0cd01e1032e03a81cc80ff19c40ce813701e604d433b8673000a04ec14f83330e7e032c0b8807f000a067419980cb02e20a7c123939101162684010818b020204aca9b91112b3a5becb3683d5079231840cf813d0039067e3d987b50f6e48843e888291b32602441f418b8c3a184c30d8252827703cc0394137826a001419986130ce2033c04e80cd08aa26840028135034213b40cf819d00e600140b891110e7659b41f28240826b19c4309861f000a04bc05381a1033e1cec09a80cf09da04ecb058171026d04d609780a70e7619c4309861f000a0834a60820b014e068406784ed0276582c2b0813480ff0ad40678f210242387c39f960b0a7601fc025818b051904de8888135826e01fcac140f3a86e1f340df40b580560cac1a691c48157086417840618e7e04d201ac0d90156018407980a302a202d401a84af0e7a15620eac73d014502ae07980d900ee01ec05599130b1a02740c9c92d074d018603080b1016902e6053874680c303cc06c8061017212dc01a40f381b2018407980f5103e51ba079ce1901b2018477a8201322605442598784808b2f8cc6a8bfc808303d4020804502a20364079810900c208042ad807b006a5672079c0a30e7a064c020820101ea0114b9b960a8083028c020873f01ea083407980f1006a0372020c041041a081c07a80f301b201840a888910146) (q (ReplayFast.packedGroup 6 0x23e405b80770325009e0678005001602540078167012e05540038213124201cc79e80271489008e0678095000a0244007803302cd007626a8022801b00349ef4011802203d2009c0130091003e007806c8007029c00187330172071c3a181b1006a1a3c33a81430481000e01680cf00020074001805d014e054c00780fb1d1e109c1dd8f99017e0592016c0a730fa033c000801d00060174053815304921acc01680e905320c62016c00104ae000414c8248803b033c000805d07f6029c0a9800f10fa06340c38425049209540cc83e1046a012c0e0801d13d6093a001c00f005a017449080cf001e10e405381530312000c9564033800200740f180b3066e01f200bc001003a2f8cb498bfd07e6010c0d99641127a2eb45cc8dbb108e00cc413882917ee008404c801700ae0d8c91387b70752558c09f801b037e3d1c19d8bd901aa253c2bf868e80874884b498bfd048e00f65f183f32f462e62015c001007a358401582492e9e02245f1402b800200ac00e803102ce025c0db9259066e1f7c1cd81fb017a05cc0df402b807a00ac6b0403d87f200f40198042807b000400e8f391a1600f45f183e704260fe4119803102ce0244214871308060a4c0e94043800200c4003801d1e72342c01e8be307ce084c28b80e100a204b201ec0010a2e00c40b3801d043605ec01e80b3012e0a747a28047203500f600080cf00620fe40b381512c8e0dc43e79653049100c60188037828a359a018c001003a01b45f183dd0b6a083c5059793189a59fc79c8cdd1a1600dc04482490806019469780430f9e2304c10821f0eaa05cc37b8355007a08dc018404387f2172c910921d043a36647ae87612b26031c34b8789013500c60868849056a0f742da87cf118208843ab80d50d460bbc28982bd075a543c12c8453006100f606683f90b960f742da820f0a7614dc37b85032dfe49040ba817f1182488490e884d043a3664ac980c90d2a246a01bc001003a5e4c626806d17c63584c198d2f07f2172c1ee85b5004a06cc7ae93850fba05cc913803b0eaa1bdc1ea402d80025eac11d4023842a00f4a1140158d0600b2006c0cd1be6050a002c01d0003015406780e7006e000400a92a6800300040068055000a010c0ad985f0045010e0678055006e1acc0348001001a042405789a10016164c2c8818502a2065407380050de602d40a082e505aa055c997805b0356100c18a80430c61016e01b8055001a04240a08157032a2684997859b0d6500360678055006e1acc03486170002002c2c98591030a028c07380050de602d439f800d127e17fc34e84af02be095417182e501de63f46ce40378002015405180b502ce0014031805f02ba089c08f80370e7a016c1c5405f80ce003402f406780aa000400585ff095e017a031c055032a000406780e7002a4aac03184a9020e067408f932280c7015400a8001019e039c955864b000a057408287ea80bf015400281bc80b70154002815d021e057a00bc00100b6005c05e405d801e059a02dc1770416059a028c05101b605acb564049803201240d6403d810a00f202cc00f00a70a7c0044047a40a4ec201fcbfd003a0894076403587be0fec19c8733301e030415395f2803f1acc12780931f71002601a80b5001202c40104009801200e4031803f2fba419c05a803928f612a401a84ef03360024067805d033a041c073831325ae035c00f403f8072002450e909700a600eea5d8078806b00e401f8009006a02cc01d403f806a12cc84e4035801200e401a803f2302460c01d832d009e11648bb861301c900fe01f803900bd00fe004830b09a6135401a80090616039432d88b3071a02d412489a1008e46341ae803e808f45bc8cb8ff7233245048ca824d00d60bdc14387ef0fe2225c31e869111561c54361403fa2de45cc8ba86d5003645c2004c0b5001200d41244009a86e427c84c80090a7e509c17c909a801312dc29f942701461cf416f8008807746048b5918322be0d6481440398402005a012c0170415007e00780fb0666027c7d64017803e1c4c0e880170e66009200bc017015a081c0b99793001e00e45f18b9917fa0f44b448028807303441ee87cf0fa2487441380291ace5924626402985ce105a00fc01f0162081c0e881c5004a092405480290716134443f94970a6100a6015801f83a2007c03d89d6803f005c00f873d03a2157c1b3401f802e006c067800703a2078c1d3805b031e115c951845912a61954124802501860db4a18808f040e00a400f852d13b203dc267803f01d65dc200bc0a3016600d400b80cf024206941d3838d0e8d005e0518017006a509c124857b0151003e09780b3008e04540078039284e00ec09a9470808f003c01c8047074e0e3405c4047819e003c09981a4801f045401c8005004a011c007800b016616442c980cd02120834105816900b206bc4bc86b0801f011c05380b90e9208341058533110a003a023c047014e04540e381b100fe1a3a023c047095604ba023c6750072643c1054039807206c405381c7295a00e405381610b1a06c421b945e807300d4105820d008e06c405c87850071011e10581cf008e03640668509015610f2023c591008e03c2029d09f00a64042031d09f2022425c029d0a106b24262020c0411e8e43b419790d680971acc1d280671f4500ee3248267014e) (ReplayFast.packedGroup 4 0x340058021013a006c08b83d1001e091c0148825104e48843e88011004a06cc0688173037e022c004803f1eba09e2004c0250fa203440b981bf00ee002491392410dee004c640804d009e278c29d83d51a85004e0c096df00020f9415a80250a260bbc134947b007220dc04280728023001400083d1005220a43db88270fa2059c04b977d00de004400980bd1b4a0a4a009c001000a037c06a8279044a007c04481ca802300140008167012e19acba6400f80020034003800b022e348cc7388270fa203440b981bf017a003400381171a46639c41387d101a205cc02c81be800f0004179800b0042045c001800f02e606fc02980cf0002002c08b8021001e05cc0df8007012a02740b39339002201dc03880b7036a00bc026811b0ede020c6f983a6801f000c0078d6717fa16d41a0400f80061b041fb800f17c60f44842860d054220942c08685243a01143af86f70e261d12007c3f70d8216d41ee800f01a10046067800102ce001c04a81bf267201dc05b8019003a01d4065400f8f9e1f543ec921d0f3223343af86e10eaa1c4c34286f70e8900360058005001e0184009800d000a003c0b38091066e025c7a2400d8002001400780070426049407a801101420034266873d0081004e0678001000a003c011800b02aa027404a80270026))) (q (q (ReplayFast.packedGroup 3 0x140b3800d07e603342d485930b2202041e7920d2f42209c3e8821f02364944101400d800a033400683cf2f42209c3e8977d1a3a3ce4630400b800e020401281b300160022006c00501022e6449b8bca801700940d980cd0b520f3cbd08825104e48843e88857244e3d74068924118c204a40b981830a46146c37b83d5188252ec0a740098eb600f41e892230051001e08b8003001a001c0048be317fa2f2c1e897a1048e20945cc9221002e0b5c7ae816703660092004c001001a000c0038117001200c46b38d0b02ce16d41ee8247189a0fe40158d2f02f260ccca396ff0772358412486f70e260052004c0cf0002) (ReplayFast.packedGroup 2 0x5ec6978cdd2dfe00ac37b82cf1899000600383f3000200241e797a1104e029400285a9079e1f4410f920d019a02040f1811b03fe080a004c00107e61d6c00380cd0b5202040228bf71c4e1bdc380833b059e2f62000c0070102002c0b3800d0012033c00083f30b1a020495d8b99104a594c0db8248801b)) (q (ReplayFast.packedGroup 1 0x352448e829319ed00261e88417104e1f440668d8d0b52087c0b9911b0dee60cc1ea803b1a9100060028001000e033404080311ac22f8c0b398332cfe) (ReplayFast.packedGroup 0 0x18001006e00140008007019a164c04081451b1a2ff4c1980092cfe)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39296 : (runProg 6 (evenMask 217) (s39296,get4 s39296 0) p39296).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2504 := (m.upC 48 0 [32, 16] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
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
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4261 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 62] [16] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4669 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 23] [12] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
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
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6381 := (m.poolC false [17, 53] [12] 0 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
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
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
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
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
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
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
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
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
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
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h24 h38 h56 h62 h64 h80 h84 h91 h92 h102 h103 h108 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := (R u91 Z1360 91)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have good : Claims4 f s39296 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3525,(R Z7138 u108 108),(R u1 Z3 1)⟩,⟨Z593,Z4452,(R Z7836 u64 64),Z593⟩,⟨(R u93 Z1583 93),Z5173,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2492 49),(R Z6188 u24 24),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u65 Z127 65),Z3764,(R (R (R Z7412 u16 16) u80 80) u92 92),(R u65 Z127 65)⟩,⟨(R Z958 u27 27),Z4737,(R Z958 u27 27),(R Z958 u27 27)⟩,⟨Z1823,(R Z5330 u84 84),Z1823,Z1823⟩,⟨(R u113 Z2616 113),Z6384,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z300,Z4032,(R (R Z7480 u16 16) u80 80),Z300⟩,⟨Z1175,Z4863,Z1175,Z1175⟩,⟨(R (R Z2082 u102 102) u120 120),Z5498,(R (R Z2082 u102 102) u120 120),(R (R Z2082 u102 102) u120 120)⟩,⟨(R u62 Z2965 62),(R Z6632 u108 108),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z477,Z4227,(R (R Z7660 u24 24) u108 108),Z477⟩,⟨(R u91 Z1405 91),(R (R Z5028 u38 38) u102 102),(R u91 Z1405 91),(R u91 Z1405 91)⟩,⟨(R u45 Z2297 45),Z5773,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3318,Z6848,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3596,(R (R Z7199 u16 16) u80 80),(R u65 Z25 65)⟩,⟨(R Z695 u16 16),Z4536,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R (R Z1653 u80 80) u92 92),Z5209,(R (R Z1653 u80 80) u92 92),(R (R Z1653 u80 80) u92 92)⟩,⟨(R u113 Z2513 113),(R Z6252 u92 92),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z165,Z3830,(R (R (R Z7428 u16 16) u24 24) u80 80),Z165⟩,⟨Z1005,Z4761,Z1005,Z1005⟩,⟨Z1840,(R Z5372 u84 84),Z1840,Z1840⟩,⟨Z2731,Z6440,Z2731,Z2731⟩⟩,⟨⟨Z340,(R (R Z4086 u38 38) u102 102),(R Z7517 u92 92),Z340⟩,⟨Z1229,Z4914,Z1229,Z1229⟩,⟨Z2152,(R (R Z5554 u38 38) u102 102),Z2152,Z2152⟩,⟨(R (R Z3024 u27 27) u60 60),(R Z6708 u64 64),(R (R Z3024 u27 27) u60 60),(R (R Z3024 u27 27) u60 60)⟩⟩,⟨⟨Z503,(R (R (R Z4278 u38 38) u84 84) u102 102),(R (R Z7681 u24 24) u64 64),Z503⟩,⟨(R u29 Z1473 29),Z5072,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2324 109),Z5966,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3352,(R Z6889 u24 24),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3645,(R (R Z7302 u16 16) u80 80),(R u1 Z42 1)⟩,⟨(R Z771 u80 80),Z4588,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1726,(R (R Z5238 u38 38) u102 102),Z1726,Z1726⟩,⟨(R u49 Z2530 49),(R (R Z6310 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z194,Z3873,(R (R Z7444 u16 16) u80 80),Z194⟩,⟨Z1101,(R (R (R Z4790 u38 38) u84 84) u102 102),Z1101,Z1101⟩,⟨(R Z1870 u108 108),Z5420,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u56 Z2796 56),(R Z6510 u92 92),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨Z380,Z4132,(R Z7572 u24 24),Z380⟩,⟨(R u93 (R u91 Z1293 91) 93),(R Z4951 u84 84),(R u93 (R u91 Z1293 91) 93),(R u93 (R u91 Z1293 91) 93)⟩,⟨Z2193,Z5616,Z2193,Z2193⟩,⟨(R u124 (R Z3100 u92 92) 124),(R (R Z6784 u16 16) u80 80),(R u124 (R Z3100 u92 92) 124),(R u124 (R Z3100 u92 92) 124)⟩⟩,⟨⟨Z539,(R (R Z4335 u38 38) u102 102),(R (R Z7731 u64 64) u92 92),Z539⟩,⟨(R u93 Z1495 93),Z5095,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2383 45),Z6008,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3418,(R Z6970 u64 64),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3719,(R (R Z7382 u64 64) u108 108),(R u1 Z89 1)⟩,⟨Z905,Z4652,Z905,Z905⟩,⟨(R Z1786 u39 39),(R (R Z5278 u38 38) u102 102),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u49 Z2578 49),(R (R Z6342 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z264,Z3980,(R (R (R Z7461 u16 16) u80 80) u108 108),Z264⟩,⟨Z1137,Z4821,Z1137,Z1137⟩,⟨(R u103 Z2022 103),Z5458,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R (R u56 (R Z2865 u24 24) 56) u64 64),Z6556,(R (R u56 (R Z2865 u24 24) 56) u64 64),(R (R u56 (R Z2865 u24 24) 56) u64 64)⟩⟩,⟨⟨Z406,Z4172,(R (R (R Z7636 u24 24) u92 92) u108 108),Z406⟩,⟨Z1333,(R (R Z4982 u38 38) u102 102),Z1333,Z1333⟩,⟨(R Z2240 u108 108),(R (R Z5718 u38 38) u102 102),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z6817 u64 64),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z560,Z4398,Z7770,Z560⟩,⟨(R u93 Z1528 93),Z5126,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2435,Z6080,Z2435,Z2435⟩,⟨Z3465,(R (R Z7074 u16 16) u80 80),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3536,(R Z7155 u108 108),(R u1 Z10 1)⟩,⟨(R (R Z615 u92 92) u108 108),Z4516,(R (R Z615 u92 92) u108 108),(R (R Z615 u92 92) u108 108)⟩,⟨(R u93 Z1593 93),Z5186,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2497 49),Z6200,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z139,Z3771,(R (R (R Z7416 u16 16) u80 80) u108 108),Z139⟩,⟨(R u91 Z979 91),(R (R Z4742 u38 38) u102 102),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1827,(R Z5339 u84 84),Z1827,Z1827⟩,⟨(R Z2652 u60 60),Z6396,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z314,Z4051,(R (R (R Z7485 u16 16) u64 64) u80 80),Z314⟩,⟨Z1181,(R (R Z4871 u38 38) u102 102),Z1181,Z1181⟩,⟨(R u109 Z2110 109),Z5520,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2982,(R Z6644 u108 108),Z2982,Z2982⟩⟩,⟨⟨Z488,Z4236,(R (R Z7667 u24 24) u108 108),Z488⟩,⟨(R (R u91 Z1409 91) u92 92),Z5042,(R (R u91 Z1409 91) u92 92),(R (R u91 Z1409 91) u92 92)⟩,⟨(R (R u45 Z2312 45) u61 61),(R (R Z5796 u38 38) u102 102),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3323,(R Z6855 u64 64),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3617,(R Z7230 u24 24),(R u65 Z29 65)⟩,⟨(R Z718 u80 80),(R (R Z4553 u38 38) u102 102),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R (R Z1657 u80 80) u92 92),Z5215,(R (R Z1657 u80 80) u92 92),(R (R Z1657 u80 80) u92 92)⟩,⟨(R u113 Z2517 113),Z6276,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z174,Z3847,(R (R (R Z7432 u16 16) u24 24) u80 80),Z174⟩,⟨(R Z1014 u24 24),Z4770,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z1848,(R Z5377 u84 84),Z1848,Z1848⟩,⟨(R u62 (R u56 Z2749 56) 62),(R Z6464 u24 24),(R u62 (R u56 Z2749 56) 62),(R u62 (R u56 Z2749 56) 62)⟩⟩,⟨⟨(R u103 Z344 103),Z4095,Z7525,(R u103 Z344 103)⟩,⟨(R Z1248 u84 84),Z4924,(R Z1248 u84 84),(R Z1248 u84 84)⟩,⟨Z2159,Z5571,Z2159,Z2159⟩,⟨(R u124 Z3030 124),(R Z6736 u24 24),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z507,(R Z4294 u84 84),(R Z7699 u92 92),Z507⟩,⟨(R (R u29 Z1483 29) u61 61),(R Z5077 u84 84),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨Z2329,Z5974,Z2329,Z2329⟩,⟨Z3372,(R (R Z6932 u16 16) u80 80),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3652,(R (R (R Z7306 u16 16) u64 64) u80 80),(R u65 Z62 65)⟩,⟨Z776,(R (R Z4596 u38 38) u102 102),Z776,Z776⟩,⟨Z1736,Z5246,Z1736,Z1736⟩,⟨(R u113 Z2550 113),(R (R Z6316 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3877,(R (R Z7448 u16 16) u80 80),(R u1 Z207 1)⟩,⟨(R Z1118 u24 24),Z4799,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5425,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u103 Z2829 103),(R Z6520 u92 92),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z386,Z4146,(R Z7582 u92 92),Z386⟩,⟨Z1311,(R (R Z4957 u38 38) u102 102),Z1311,Z1311⟩,⟨Z2205,(R (R Z5624 u38 38) u102 102),Z2205,Z2205⟩,⟨(R u124 (R (R Z3104 u92 92) u108 108) 124),(R (R Z6788 u16 16) u80 80),(R u124 (R (R Z3104 u92 92) u108 108) 124),(R u124 (R (R Z3104 u92 92) u108 108) 124)⟩⟩,⟨⟨(R u91 Z544 91),Z4343,(R Z7740 u64 64),(R u91 Z544 91)⟩,⟨Z1500,Z5105,Z1500,Z1500⟩,⟨(R u45 Z2395 45),Z6024,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3430,(R Z6987 u92 92),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3733,(R (R (R Z7400 u16 16) u80 80) u92 92),(R u1 Z99 1)⟩,⟨Z926,Z4671,Z926,Z926⟩,⟨(R Z1791 u39 39),Z5292,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2588 49),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z276,(R (R Z4013 u38 38) u102 102),(R (R Z7466 u16 16) u80 80),Z276⟩,⟨Z1143,(R (R Z4829 u38 38) u102 102),Z1143,Z1143⟩,⟨(R u103 Z2027 103),Z5466,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u49 Z2907 49),(R Z6576 u108 108),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4190 u84 84),(R Z7643 u24 24),(R u65 Z434 65)⟩,⟨Z1352,Z5005,Z1352,Z1352⟩,⟨Z2246,Z5732,Z2246,Z2246⟩,⟨Z3246,(R Z6824 u24 24),Z3246,Z3246⟩⟩,⟨⟨Z569,Z4426,(R (R Z7781 u64 64) u108 108),Z569⟩,⟨(R u93 Z1534 93),Z5143,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z6112 u16 16) u80 80),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3495,(R (R Z7080 u16 16) u80 80),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3566,(R (R (R Z7190 u16 16) u24 24) u80 80),(R u1 Z16 1)⟩,⟨(R u45 (R u29 Z634 29) 45),(R (R Z4520 u38 38) u102 102),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R (R Z1627 u16 16) u24 24),(R Z5197 u84 84),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u49 Z2505 49),Z6218,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z148,Z3794,(R (R Z7420 u16 16) u80 80),Z148⟩,⟨Z991,Z4750,Z991,Z991⟩,⟨Z1831,(R Z5345 u84 84),Z1831,Z1831⟩,⟨(R u49 Z2682 49),Z6412,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z329,Z4070,(R Z7490 u92 92),Z329⟩,⟨Z1192,Z4897,Z1192,Z1192⟩,⟨(R u109 Z2122 109),Z5537,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z2997 u126 126),Z6658,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z495,(R Z4254 u84 84),(R (R Z7671 u24 24) u108 108),Z495⟩,⟨Z1424,Z5059,Z1424,Z1424⟩,⟨(R u109 Z2316 109),(R (R Z5806 u38 38) u102 102),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3327,(R Z6863 u108 108),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3632,(R Z7291 u64 64),(R u65 Z34 65)⟩,⟨Z722,Z4563,Z722,Z722⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5225,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2522,(R (R Z6296 u16 16) u80 80),Z2522,Z2522⟩⟩,⟨⟨Z182,Z3852,(R (R (R Z7436 u16 16) u80 80) u92 92),Z182⟩,⟨(R u29 Z1056 29),(R (R Z4775 u38 38) u102 102),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1856,(R (R (R Z5385 u38 38) u84 84) u102 102),Z1856,Z1856⟩,⟨(R (R Z2783 u102 102) u120 120),(R Z6484 u24 24),(R (R Z2783 u102 102) u120 120),(R (R Z2783 u102 102) u120 120)⟩⟩,⟨⟨Z353,Z4102,(R Z7538 u64 64),Z353⟩,⟨(R (R Z1252 u84 84) u120 120),Z4932,(R (R Z1252 u84 84) u120 120),(R (R Z1252 u84 84) u120 120)⟩,⟨Z2180,Z5601,Z2180,Z2180⟩,⟨(R u124 (R u91 Z3034 91) 124),(R Z6772 u108 108),(R u124 (R u91 Z3034 91) 124),(R u124 (R u91 Z3034 91) 124)⟩⟩,⟨⟨Z511,(R Z4312 u84 84),(R Z7706 u92 92),Z511⟩,⟨(R u93 Z1487 93),(R Z5082 u84 84),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u62 (R u45 Z2335 45) 62),(R Z5984 u24 24),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3385,(R (R Z6937 u16 16) u80 80),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3670,(R (R Z7346 u92 92) u108 108),(R u65 Z66 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z4602 u38 38) u102 102),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1754,Z5262,Z1754,Z1754⟩,⟨(R u113 Z2554 113),(R (R (R Z6324 u16 16) u80 80) u108 108),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3881,(R (R (R Z7452 u16 16) u64 64) u80 80),(R u65 Z233 65)⟩,⟨Z1124,(R (R Z4804 u38 38) u102 102),Z1124,Z1124⟩,⟨(R u103 Z2008 103),(R (R Z5434 u38 38) u102 102),(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u103 Z2833 103),Z6536,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z395,Z4152,(R Z7596 u64 64),Z395⟩,⟨Z1321,Z4966,Z1321,Z1321⟩,⟨Z2212,Z5638,Z2212,Z2212⟩,⟨(R (R u62 (R Z3179 u61 61) 62) u64 64),(R Z6795 u92 92),(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u91 Z548 91),Z4352,(R Z7747 u64 64),(R u91 Z548 91)⟩,⟨(R u62 (R u29 Z1504 29) 62),Z5110,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u109 Z2411 109),(R (R Z6042 u16 16) u80 80),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3452,(R Z7030 u64 64),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3741,(R (R (R Z7404 u16 16) u80 80) u108 108),(R u1 Z103 1)⟩,⟨(R Z930 u84 84),Z4691,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u103 Z1808 103),Z5302,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2602 113),(R Z6358 u92 92),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z287,Z4021,(R (R (R Z7470 u16 16) u80 80) u108 108),Z287⟩,⟨Z1147,Z4849,Z1147,Z1147⟩,⟨(R u56 Z2047 56),(R (R Z5474 u38 38) u102 102),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u113 Z2927 113),Z6586,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z455,Z4203,(R Z7647 u24 24),Z455⟩,⟨(R Z1356 u92 92),(R (R Z5012 u38 38) u102 102),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨Z2253,Z5742,Z2253,Z2253⟩,⟨Z3261,(R Z6834 u92 92),Z3261,Z3261⟩⟩,⟨⟨Z579,(R (R Z4435 u38 38) u102 102),(R Z7798 u108 108),Z579⟩,⟨(R u29 Z1556 29),Z5151,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2469,Z6154,Z2469,Z2469⟩,⟨Z3501,Z7099,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3585,(R (R Z7194 u16 16) u80 80),(R u65 Z21 65)⟩,⟨(R u109 (R u93 Z664 93) 109),Z4528,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R Z5202 u84 84),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2509 113),(R (R Z6234 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z160,Z3823,(R (R (R Z7424 u16 16) u24 24) u80 80),Z160⟩,⟨Z998,Z4754,Z998,Z998⟩,⟨Z1835,(R Z5363 u84 84),Z1835,Z1835⟩,⟨(R u113 Z2708 113),Z6428,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u103 Z333 103),Z4080,(R (R Z7501 u24 24) u92 92),(R u103 Z333 103)⟩,⟨Z1197,Z4908,Z1197,Z1197⟩,⟨Z2140,Z5546,Z2140,Z2140⟩,⟨(R Z3020 u60 60),Z6692,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z499,(R Z4261 u84 84),(R Z7676 u24 24),Z499⟩,⟨(R (R Z1437 u27 27) u60 60),(R (R Z5064 u38 38) u102 102),(R (R Z1437 u27 27) u60 60),(R (R Z1437 u27 27) u60 60)⟩,⟨(R u109 Z2320 109),Z5846,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3335,(R Z6873 u64 64),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3639,(R (R Z7298 u16 16) u80 80),(R u1 Z38 1)⟩,⟨(R Z747 u16 16),Z4568,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5230,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2526 49),(R (R (R Z6302 u16 16) u24 24) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R Z190 u84 84),Z3857,(R (R (R Z7440 u16 16) u80 80) u92 92),(R Z190 u84 84)⟩,⟨(R u93 Z1077 93),(R Z4784 u84 84),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1865 u108 108),(R Z5402 u84 84),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2787,(R Z6500 u92 92),Z2787,Z2787⟩⟩,⟨⟨Z366,Z4124,(R Z7556 u64 64),Z366⟩,⟨(R u93 (R u91 Z1281 91) 93),(R Z4941 u84 84),(R u93 (R u91 Z1281 91) 93),(R u93 (R u91 Z1281 91) 93)⟩,⟨(R Z2185 u108 108),(R (R Z5608 u38 38) u102 102),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u124 Z3079 124),(R (R Z6780 u16 16) u80 80),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z525,Z4325,(R (R Z7716 u92 92) u108 108),Z525⟩,⟨(R u93 Z1491 93),Z5089,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2359 109),Z5996,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3397,(R (R Z6941 u16 16) u80 80),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3710,(R Z7361 u64 64),(R u65 Z70 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4618 u38 38) u102 102),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1761 u102 102),Z5270,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u113 Z2558 113),(R (R Z6332 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z255,Z3886,(R (R Z7456 u16 16) u80 80),Z255⟩,⟨Z1133,Z4813,Z1133,Z1133⟩,⟨(R u103 Z2015 103),Z5442,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u56 Z2846 56),Z6546,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z402,Z4162,(R Z7622 u64 64),Z402⟩,⟨Z1328,Z4972,Z1328,Z1328⟩,⟨(R Z2236 u108 108),Z5710,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u62 (R Z3183 u61 61) 62),(R Z6806 u24 24),(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩,⟨⟨(R u91 Z555 91),(R (R Z4385 u38 38) u102 102),(R Z7762 u64 64),(R u91 Z555 91)⟩,⟨(R u29 Z1508 29),(R (R Z5118 u38 38) u102 102),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2421 109),Z6068,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3458,(R (R (R Z7070 u16 16) u24 24) u80 80),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3760,(R (R Z7408 u16 16) u80 80),(R u65 Z117 65)⟩,⟨Z934,Z4733,Z934,Z934⟩,⟨Z1819,(R Z5321 u84 84),Z1819,Z1819⟩,⟨(R u113 Z2612 113),Z6368,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z296 u102 102),Z4027,(R (R Z7474 u16 16) u80 80),(R Z296 u102 102)⟩,⟨(R Z1170 u24 24),Z4858,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u103 Z2061 103),Z5488,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u62 Z2952 62),(R Z6604 u108 108),(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨Z471,Z4215,(R (R Z7653 u24 24) u108 108),Z471⟩,⟨(R u91 Z1400 91),Z5020,(R u91 Z1400 91),(R u91 Z1400 91)⟩,⟨(R Z2263 u60 60),(R (R Z5756 u38 38) u102 102),(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨Z3300,(R Z6841 u108 108),Z3300,Z3300⟩⟩,⟨⟨(R Z586 u16 16),Z4446,(R Z7816 u64 64),(R Z586 u16 16)⟩,⟨(R u29 Z1569 29),(R (R Z5159 u38 38) u102 102),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R (R Z2484 u80 80) u108 108),(R (R Z6176 u16 16) u80 80),(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,⟨Z3512,(R Z7120 u92 92),Z3512,Z3512⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3527,(R Z7145 u108 108),(R u1 Z5 1)⟩,⟨(R (R Z612 u80 80) u92 92),Z4465,(R Z7847 u64 64),(R (R Z612 u80 80) u92 92)⟩,⟨(R u93 (R u91 Z1590 91) 93),Z5177,(R u93 (R u91 Z1590 91) 93),(R u93 (R u91 Z1590 91) 93)⟩,⟨(R u49 Z2493 49),(R Z6190 u92 92),(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R u65 Z128 65),Z3765,(R (R Z7413 u16 16) u80 80),(R u65 Z128 65)⟩,⟨Z959,Z4738,Z959,Z959⟩,⟨Z1824,(R (R (R Z5331 u38 38) u84 84) u102 102),Z1824,Z1824⟩,⟨(R u113 Z2617 113),Z6386,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z302,Z4046,(R (R Z7481 u16 16) u80 80),Z302⟩,⟨Z1178,Z4867,Z1178,Z1178⟩,⟨Z2083,Z5502,Z2083,Z2083⟩,⟨(R Z2970 u60 60),(R Z6636 u108 108),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z478,Z4230,(R Z7661 u24 24),Z478⟩,⟨(R u91 Z1406 91),Z5036,(R u91 Z1406 91),(R u91 Z1406 91)⟩,⟨(R u45 Z2301 45),Z5774,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3319,(R Z6849 u108 108),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3613,(R (R Z7200 u16 16) u80 80),(R u65 Z26 65)⟩,⟨Z696,Z4550,Z696,Z696⟩,⟨(R Z1654 u92 92),Z5211,(R Z1654 u92 92),(R Z1654 u92 92)⟩,⟨(R u113 Z2514 113),Z6256,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z166,Z3842,(R (R (R Z7429 u16 16) u24 24) u80 80),Z166⟩,⟨Z1009,Z4763,Z1009,Z1009⟩,⟨Z1843,(R (R (R Z5373 u38 38) u84 84) u102 102),Z1843,Z1843⟩,⟨Z2734,(R (R Z6452 u24 24) u92 92),Z2734,Z2734⟩⟩,⟨⟨(R u103 Z341 103),(R (R Z4087 u38 38) u102 102),(R (R Z7521 u64 64) u92 92),(R u103 Z341 103)⟩,⟨Z1230,Z4916,Z1230,Z1230⟩,⟨Z2156,(R (R Z5558 u38 38) u102 102),Z2156,Z2156⟩,⟨(R u124 Z3026 124),(R (R Z6716 u16 16) u80 80),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z504,(R (R (R Z4280 u38 38) u84 84) u102 102),(R Z7692 u92 92),Z504⟩,⟨(R u29 Z1474 29),(R Z5073 u84 84),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2325 109),Z5968,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3355,(R (R Z6902 u16 16) u80 80),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3647,(R (R Z7303 u16 16) u80 80),(R u1 Z43 1)⟩,⟨(R Z772 u80 80),(R (R Z4593 u38 38) u102 102),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R Z1733 u38 38),Z5240,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u49 Z2531 49),(R (R Z6312 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3874,(R (R Z7445 u16 16) u80 80),(R u1 Z195 1)⟩,⟨Z1114,(R Z4792 u84 84),Z1114,Z1114⟩,⟨Z1871,Z5421,Z1871,Z1871⟩,⟨(R Z2813 u39 39),(R Z6512 u92 92),(R Z2813 u39 39),(R Z2813 u39 39)⟩⟩,⟨⟨Z382,Z4136,(R Z7573 u24 24),Z382⟩,⟨(R u93 Z1299 93),Z4952,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2197,(R (R Z5618 u38 38) u102 102),Z2197,Z2197⟩,⟨(R u124 (R (R Z3101 u92 92) u108 108) 124),(R (R Z6785 u16 16) u80 80),(R u124 (R (R Z3101 u92 92) u108 108) 124),(R u124 (R (R Z3101 u92 92) u108 108) 124)⟩⟩,⟨⟨(R u91 Z541 91),(R (R Z4336 u38 38) u102 102),Z7733,(R u91 Z541 91)⟩,⟨(R u93 Z1497 93),Z5096,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2385 45),Z6012,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3422,(R Z6974 u24 24),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3726,(R Z7391 u64 64),(R u1 Z90 1)⟩,⟨Z906,Z4656,Z906,Z906⟩,⟨(R Z1787 u39 39),(R (R Z5279 u38 38) u102 102),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u49 Z2579 49),(R (R Z6344 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z269 u38 38),(R Z3986 u84 84),(R (R Z7462 u16 16) u80 80),(R Z269 u38 38)⟩,⟨Z1140,Z4825,Z1140,Z1140⟩,⟨(R u103 Z2024 103),Z5459,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R (R u56 (R Z2866 u24 24) 56) u64 64),Z6560,(R (R u56 (R Z2866 u24 24) 56) u64 64),(R (R u56 (R Z2866 u24 24) 56) u64 64)⟩⟩,⟨⟨(R u1 Z408 1),Z4186,(R (R Z7637 u24 24) u92 92),(R u1 Z408 1)⟩,⟨Z1341,Z4986,Z1341,Z1341⟩,⟨Z2241,(R (R Z5719 u38 38) u102 102),Z2241,Z2241⟩,⟨(R (R Z3235 u61 61) u64 64),(R (R Z6818 u24 24) u92 92),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z565,Z4399,Z7771,Z565⟩,⟨(R u93 Z1529 93),(R (R Z5139 u38 38) u102 102),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨Z2440,Z6092,Z2440,Z2440⟩,⟨Z3467,(R (R Z7076 u16 16) u80 80),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3538,(R Z7156 u108 108),(R u1 Z11 1)⟩,⟨(R (R (R Z616 u80 80) u92 92) u108 108),(R (R Z4517 u38 38) u102 102),(R (R (R Z616 u80 80) u92 92) u108 108),(R (R (R Z616 u80 80) u92 92) u108 108)⟩,⟨(R u93 Z1594 93),(R Z5193 u84 84),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2500 49),(R Z6208 u108 108),(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨Z141,Z3773,(R (R Z7417 u16 16) u80 80),Z141⟩,⟨(R u91 Z980 91),Z4744,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1828,(R Z5341 u84 84),Z1828,Z1828⟩,⟨(R u124 Z2662 124),(R Z6404 u24 24),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z317,Z4055,(R (R Z7486 u16 16) u80 80),Z317⟩,⟨Z1183,(R (R Z4875 u38 38) u102 102),Z1183,Z1183⟩,⟨(R u109 Z2115 109),(R (R Z5533 u38 38) u102 102),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u124 Z2986 124),(R Z6648 u108 108),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z489,Z4250,(R (R Z7668 u24 24) u108 108),Z489⟩,⟨(R (R u91 Z1410 91) u92 92),Z5050,(R (R u91 Z1410 91) u92 92),(R (R u91 Z1410 91) u92 92)⟩,⟨(R u109 Z2313 109),(R (R Z5797 u38 38) u102 102),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3324,(R Z6856 u108 108),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3618,(R Z7265 u108 108),(R u65 Z30 65)⟩,⟨(R Z719 u80 80),(R (R Z4555 u38 38) u102 102),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R (R Z1658 u80 80) u92 92),Z5217,(R (R Z1658 u80 80) u92 92),(R (R Z1658 u80 80) u92 92)⟩,⟨(R u113 Z2518 113),Z6280,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z176,Z3848,(R (R (R (R Z7433 u16 16) u24 24) u64 64) u80 80),Z176⟩,⟨(R Z1015 u24 24),Z4771,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z1850,(R Z5381 u84 84),Z1850,Z1850⟩,⟨(R u62 Z2752 62),(R (R Z6468 u24 24) u108 108),(R u62 Z2752 62),(R u62 Z2752 62)⟩⟩,⟨⟨(R u103 Z345 103),Z4096,Z7526,(R u103 Z345 103)⟩,⟨(R (R Z1249 u84 84) u120 120),(R (R Z4928 u38 38) u102 102),(R (R Z1249 u84 84) u120 120),(R (R Z1249 u84 84) u120 120)⟩,⟨Z2170,Z5576,Z2170,Z2170⟩,⟨(R u124 Z3031 124),(R (R Z6749 u16 16) u80 80),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z508,(R Z4296 u84 84),(R Z7703 u92 92),Z508⟩,⟨(R u93 Z1484 93),(R Z5078 u84 84),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2330 45),Z5976,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3373,(R (R Z6933 u16 16) u80 80),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3656,(R (R Z7332 u24 24) u92 92),(R u65 Z63 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z4597 u38 38) u102 102),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1737 u38 38),Z5258,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2551 113),(R (R Z6320 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3878,(R (R Z7449 u16 16) u80 80),(R u65 Z221 65)⟩,⟨(R Z1119 u24 24),Z4800,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u109 Z1917 109),Z5426,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u103 Z2830 103),(R Z6524 u92 92),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z389,Z4147,(R Z7583 u92 92),Z389⟩,⟨Z1315,Z4959,Z1315,Z1315⟩,⟨Z2209,Z5632,Z2209,Z2209⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z6791 u16 16) u80 80),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z545,Z4347,(R Z7741 u108 108),Z545⟩,⟨(R u29 Z1501 29),(R (R Z5106 u38 38) u102 102),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2398 45),(R Z6026 u64 64),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3433,(R Z7000 u64 64),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3735,(R (R Z7401 u16 16) u80 80),(R u1 Z100 1)⟩,⟨Z927,Z4672,Z927,Z927⟩,⟨(R u103 Z1796 103),Z5293,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u49 Z2589 49),Z6350,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z281,(R (R Z4014 u38 38) u102 102),(R (R (R Z7467 u16 16) u64 64) u80 80),Z281⟩,⟨Z1144,Z4831,Z1144,Z1144⟩,⟨(R u103 Z2028 103),Z5467,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u49 Z2908 49),Z6578,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R u65 Z440 65),Z4194,(R Z7644 u24 24),(R u65 Z440 65)⟩,⟨Z1353,Z5006,Z1353,Z1353⟩,⟨Z2247,Z5733,Z2247,Z2247⟩,⟨Z3258,(R (R Z6828 u24 24) u64 64),Z3258,Z3258⟩⟩,⟨⟨Z573,Z4428,(R Z7790 u64 64),Z573⟩,⟨(R Z1552 u126 126),Z5147,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6126 u92 92),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3496,(R (R (R Z7081 u16 16) u64 64) u80 80),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3570,(R (R (R Z7191 u16 16) u80 80) u92 92),(R u1 Z18 1)⟩,⟨(R u109 (R u93 Z654 93) 109),Z4525,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R (R Z1628 u24 24) u64 64),(R Z5198 u84 84),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u113 Z2506 113),Z6220,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z153,Z3797,(R (R Z7421 u16 16) u80 80),Z153⟩,⟨Z992,Z4751,Z992,Z992⟩,⟨Z1832,(R Z5346 u84 84),Z1832,Z1832⟩,⟨(R u49 Z2687 49),Z6416,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u103 Z330 103),Z4071,Z7495,(R u103 Z330 103)⟩,⟨Z1193,(R Z4905 u84 84),Z1193,Z1193⟩,⟨(R u109 Z2128 109),Z5541,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2999,Z6664,Z2999,Z2999⟩⟩,⟨⟨Z496,(R Z4256 u84 84),(R (R (R Z7672 u24 24) u64 64) u108 108),Z496⟩,⟨Z1425,Z5060,Z1425,Z1425⟩,⟨(R u109 Z2317 109),(R (R Z5810 u38 38) u102 102),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3328,(R Z6864 u108 108),Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z35,Z3633,(R (R Z7293 u16 16) u80 80),Z35⟩,⟨Z724,Z4564,Z724,Z724⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5226 u38 38) u102 102),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2523 49),(R (R Z6298 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z185,Z3854,(R (R (R (R Z7437 u16 16) u80 80) u92 92) u108 108),Z185⟩,⟨Z1065,Z4777,Z1065,Z1065⟩,⟨Z1857,(R (R (R Z5389 u38 38) u84 84) u102 102),Z1857,Z1857⟩,⟨(R (R (R Z2784 u102 102) u120 120) u126 126),(R Z6488 u24 24),(R (R (R Z2784 u102 102) u120 120) u126 126),(R (R (R Z2784 u102 102) u120 120) u126 126)⟩⟩,⟨⟨Z354,Z4104,(R Z7546 u108 108),Z354⟩,⟨(R (R Z1253 u84 84) u120 120),Z4936,(R (R Z1253 u84 84) u120 120),(R (R Z1253 u84 84) u120 120)⟩,⟨Z2182,Z5602,Z2182,Z2182⟩,⟨(R u124 (R u91 Z3035 91) 124),Z6774,(R u124 (R u91 Z3035 91) 124),(R u124 (R u91 Z3035 91) 124)⟩⟩,⟨⟨Z512,Z4313,(R Z7707 u92 92),Z512⟩,⟨(R u93 Z1488 93),(R Z5083 u84 84),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2336 45),(R Z5986 u92 92),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3392,(R (R Z6938 u16 16) u80 80),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3699,(R Z7348 u92 92),(R u65 Z67 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4603 u38 38) u102 102),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1758,Z5263,Z1758,Z1758⟩,⟨(R u113 Z2555 113),(R (R Z6326 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z244,Z3882,(R (R Z7453 u16 16) u80 80),Z244⟩,⟨Z1127,Z4806,Z1127,Z1127⟩,⟨(R u103 Z2009 103),Z5436,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R Z2835 u120 120),Z6540,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z398,(R (R Z4154 u38 38) u102 102),Z7607,Z398⟩,⟨Z1322,Z4968,Z1322,Z1322⟩,⟨Z2229,Z5642,Z2229,Z2229⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),Z6800,(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u91 Z550 91),Z4370,(R Z7748 u108 108),(R u91 Z550 91)⟩,⟨(R u29 Z1505 29),Z5114,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2412 109),(R (R Z6044 u16 16) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3454,(R (R Z7053 u16 16) u80 80),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3756,(R (R Z7405 u16 16) u80 80),(R u1 Z104 1)⟩,⟨(R Z931 u84 84),Z4692,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u103 Z1809 103),Z5306,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2603 113),(R Z6360 u92 92),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z290,Z4023,(R (R (R Z7471 u16 16) u80 80) u108 108),Z290⟩,⟨Z1148,(R (R Z4850 u38 38) u102 102),Z1148,Z1148⟩,⟨Z2048,(R (R Z5475 u38 38) u102 102),Z2048,Z2048⟩,⟨(R u113 Z2928 113),Z6588,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z459,Z4210,(R Z7648 u24 24),Z459⟩,⟨(R Z1357 u92 92),Z5014,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨Z2255,Z5746,Z2255,Z2255⟩,⟨Z3263,(R (R Z6838 u64 64) u92 92),Z3263,Z3263⟩⟩,⟨⟨Z580,(R (R Z4436 u38 38) u102 102),(R (R Z7802 u64 64) u108 108),Z580⟩,⟨(R u29 Z1557 29),Z5152,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2475,Z6156,Z2475,Z2475⟩,⟨Z3503,(R Z7100 u108 108),Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3589,(R (R (R Z7195 u16 16) u80 80) u108 108),(R u65 Z22 65)⟩,⟨Z671,Z4531,Z671,Z671⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R Z5203 u84 84),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2510 113),(R (R Z6236 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z161,Z3826,(R (R (R Z7425 u16 16) u24 24) u80 80),Z161⟩,⟨Z999,Z4755,Z999,Z999⟩,⟨Z1836,(R (R (R Z5364 u38 38) u84 84) u102 102),Z1836,Z1836⟩,⟨(R u113 Z2713 113),Z6432,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z334,Z4083,(R (R Z7505 u24 24) u108 108),Z334⟩,⟨Z1198,Z4910,Z1198,Z1198⟩,⟨Z2146,Z5550,Z2146,Z2146⟩,⟨(R (R Z3021 u27 27) u60 60),Z6694,(R (R Z3021 u27 27) u60 60),(R (R Z3021 u27 27) u60 60)⟩⟩,⟨⟨Z500,(R Z4262 u84 84),(R (R Z7677 u24 24) u64 64),Z500⟩,⟨(R (R Z1438 u27 27) u60 60),Z5066,(R (R Z1438 u27 27) u60 60),(R (R Z1438 u27 27) u60 60)⟩,⟨(R u109 Z2321 109),Z5856,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3337,(R Z6877 u64 64),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3641,(R (R Z7299 u16 16) u80 80),(R u1 Z39 1)⟩,⟨(R Z748 u16 16),Z4572,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5234,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2527 49),(R (R (R Z6304 u16 16) u24 24) u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R Z191 u84 84),Z3861,(R (R (R Z7441 u16 16) u80 80) u92 92),(R Z191 u84 84)⟩,⟨(R u93 Z1082 93),(R Z4785 u84 84),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1866 u108 108),(R Z5403 u84 84),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u56 Z2789 56),(R Z6504 u92 92),(R u56 Z2789 56),(R u56 Z2789 56)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R Z4126 u84 84),Z7558,(R (R Z377 u16 16) u24 24)⟩,⟨(R u93 Z1286 93),(R Z4942 u84 84),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2186 u108 108),Z5610,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u124 Z3080 124),(R (R (R Z6781 u16 16) u24 24) u80 80),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z530,Z4326,(R (R (R Z7717 u64 64) u92 92) u108 108),Z530⟩,⟨(R u93 Z1492 93),Z5091,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2362 109),Z6000,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3399,(R (R Z6943 u16 16) u80 80),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3715,(R Z7363 u108 108),(R u65 Z71 65)⟩,⟨Z883,(R (R Z4619 u38 38) u102 102),Z883,Z883⟩,⟨Z1762,Z5271,Z1762,Z1762⟩,⟨Z2575,(R (R Z6334 u16 16) u80 80),Z2575,Z2575⟩⟩,⟨⟨Z258,(R (R Z3938 u38 38) u102 102),(R (R Z7458 u16 16) u80 80),Z258⟩,⟨Z1134,Z4815,Z1134,Z1134⟩,⟨(R u103 Z2016 103),Z5454,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u56 Z2852 56),Z6548,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R Z403 u80 80),Z4163,(R Z7626 u64 64),(R Z403 u80 80)⟩,⟨Z1329,Z4978,Z1329,Z1329⟩,⟨(R Z2237 u108 108),Z5711,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3211,(R Z6807 u92 92),Z3211,Z3211⟩⟩,⟨⟨Z556,(R (R Z4386 u38 38) u102 102),(R Z7765 u64 64),Z556⟩,⟨(R u62 (R u29 Z1509 29) 62),Z5120,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R Z6074 u108 108),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3460,(R (R (R Z7071 u16 16) u80 80) u92 92),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3761,(R (R Z7409 u16 16) u80 80),(R u65 Z118 65)⟩,⟨Z936,Z4734,Z936,Z936⟩,⟨Z1820,(R Z5322 u84 84),Z1820,Z1820⟩,⟨(R u113 Z2613 113),(R Z6376 u108 108),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z297 u102 102),Z4028,(R (R Z7475 u16 16) u80 80),(R Z297 u102 102)⟩,⟨(R Z1171 u24 24),(R (R Z4859 u38 38) u102 102),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R u103 Z2063 103),Z5489,(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨(R u62 Z2953 62),Z6612,(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨Z472,(R (R Z4218 u38 38) u102 102),(R Z7654 u24 24),Z472⟩,⟨(R u91 Z1401 91),(R (R Z5022 u38 38) u102 102),(R u91 Z1401 91),(R u91 Z1401 91)⟩,⟨(R Z2266 u60 60),(R (R Z5760 u38 38) u102 102),(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R u124 Z3309 124),Z6842,(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩,⟨⟨(R Z587 u16 16),Z4447,(R (R Z7826 u64 64) u108 108),(R Z587 u16 16)⟩,⟨(R u93 (R u91 Z1580 91) 93),(R (R Z5160 u38 38) u102 102),(R u93 (R u91 Z1580 91) 93),(R u93 (R u91 Z1580 91) 93)⟩,⟨(R Z2485 u80 80),Z6180,(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3517,(R (R Z7121 u92 92) u108 108),Z3517,Z3517⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3528,Z7149,(R u1 Z7 1)⟩,⟨(R (R Z613 u80 80) u108 108),Z4466,(R Z7850 u64 64),(R (R Z613 u80 80) u108 108)⟩,⟨(R u93 (R u91 Z1591 91) 93),Z5178,(R u93 (R u91 Z1591 91) 93),(R u93 (R u91 Z1591 91) 93)⟩,⟨(R u49 Z2494 49),(R Z6192 u92 92),(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R u65 Z129 65),Z3767,(R (R Z7414 u16 16) u80 80),(R u65 Z129 65)⟩,⟨(R Z960 u27 27),Z4740,(R Z960 u27 27),(R Z960 u27 27)⟩,⟨Z1825,(R Z5333 u84 84),Z1825,Z1825⟩,⟨Z2628,Z6388,Z2628,Z2628⟩⟩,⟨⟨Z305,Z4048,(R (R (R Z7482 u16 16) u64 64) u80 80),Z305⟩,⟨Z1179,(R (R Z4869 u38 38) u102 102),Z1179,Z1179⟩,⟨(R u45 Z2084 45),(R (R Z5512 u38 38) u102 102),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u124 Z2975 124),(R Z6638 u108 108),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z483,Z4231,(R Z7662 u24 24),Z483⟩,⟨(R (R u91 Z1407 91) u92 92),Z5037,(R (R u91 Z1407 91) u92 92),(R (R u91 Z1407 91) u92 92)⟩,⟨(R u45 Z2302 45),Z5778,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3320,Z6850,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3614,(R (R (R Z7201 u16 16) u64 64) u80 80),(R u65 Z27 65)⟩,⟨Z714,Z4551,Z714,Z714⟩,⟨(R (R Z1655 u80 80) u92 92),Z5212,(R (R Z1655 u80 80) u92 92),(R (R Z1655 u80 80) u92 92)⟩,⟨(R u113 Z2515 113),(R Z6268 u108 108),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z167,Z3843,(R (R (R Z7430 u16 16) u24 24) u80 80),Z167⟩,⟨(R Z1010 u24 24),Z4767,(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨Z1845,(R Z5375 u84 84),Z1845,Z1845⟩,⟨(R u62 (R u56 Z2736 56) 62),(R Z6456 u24 24),(R u62 (R u56 Z2736 56) 62),(R u62 (R u56 Z2736 56) 62)⟩⟩,⟨⟨(R u103 Z342 103),(R (R Z4088 u38 38) u102 102),Z7522,(R u103 Z342 103)⟩,⟨Z1235,(R Z4921 u84 84),Z1235,Z1235⟩,⟨Z2157,Z5566,Z2157,Z2157⟩,⟨(R u124 Z3028 124),(R Z6719 u24 24),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z505,(R Z4288 u84 84),(R (R Z7696 u64 64) u92 92),Z505⟩,⟨(R u29 Z1475 29),(R Z5074 u84 84),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2326 109),(R (R Z5970 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3357,Z6912,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3649,(R (R Z7304 u16 16) u80 80),(R u1 Z44 1)⟩,⟨(R Z773 u80 80),(R (R Z4594 u38 38) u102 102),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R Z1734 u38 38),Z5241,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u49 Z2532 49),(R (R Z6313 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3875,(R (R (R Z7446 u16 16) u80 80) u108 108),(R u1 Z200 1)⟩,⟨(R Z1116 u24 24),(R Z4794 u84 84),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R (R Z1894 u38 38) u39 39),(R (R Z5422 u38 38) u102 102),(R (R Z1894 u38 38) u39 39),(R (R Z1894 u38 38) u39 39)⟩,⟨(R u103 Z2827 103),(R Z6516 u92 92),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z383,Z4138,(R Z7575 u24 24),Z383⟩,⟨Z1307,Z4953,Z1307,Z1307⟩,⟨Z2198,(R (R Z5619 u38 38) u102 102),Z2198,Z2198⟩,⟨(R u124 (R (R Z3102 u92 92) u108 108) 124),(R (R (R Z6786 u16 16) u80 80) u108 108),(R u124 (R (R Z3102 u92 92) u108 108) 124),(R u124 (R (R Z3102 u92 92) u108 108) 124)⟩⟩,⟨⟨Z542,Z4341,(R Z7734 u108 108),Z542⟩,⟨(R u93 Z1498 93),Z5097,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2386 45),Z6016,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3427,(R (R Z6975 u24 24) u108 108),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3729,(R (R Z7398 u16 16) u80 80),(R u1 Z91 1)⟩,⟨Z907,Z4669,Z907,Z907⟩,⟨(R Z1788 u39 39),(R (R Z5280 u38 38) u102 102),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2586 49),(R (R (R Z6345 u16 16) u64 64) u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R Z270 u38 38),Z3998,(R (R Z7463 u16 16) u80 80),(R Z270 u38 38)⟩,⟨Z1141,Z4827,Z1141,Z1141⟩,⟨(R u103 Z2025 103),Z5463,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u49 Z2895 49),(R Z6568 u64 64),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u1 Z420 1),Z4187,(R (R Z7638 u24 24) u92 92),(R u1 Z420 1)⟩,⟨Z1342,Z5002,Z1342,Z1342⟩,⟨Z2243,(R (R Z5720 u38 38) u102 102),Z2243,Z2243⟩,⟨(R Z3237 u61 61),(R Z6821 u24 24),(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨Z567,Z4404,(R Z7776 u108 108),Z567⟩,⟨(R u93 Z1531 93),Z5141,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R Z2456 u64 64),Z6108,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3488,(R (R Z7077 u16 16) u80 80),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3540,(R (R Z7173 u16 16) u80 80),(R u1 Z14 1)⟩,⟨(R (R (R Z617 u80 80) u92 92) u108 108),(R (R Z4518 u38 38) u102 102),(R (R (R Z617 u80 80) u92 92) u108 108),(R (R (R Z617 u80 80) u92 92) u108 108)⟩,⟨(R u93 Z1595 93),(R Z5194 u84 84),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2502 49),Z6212,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z146,Z3774,(R (R Z7418 u16 16) u80 80),Z146⟩,⟨Z981,Z4745,Z981,Z981⟩,⟨Z1829,(R Z5342 u84 84),Z1829,Z1829⟩,⟨(R u124 Z2668 124),(R Z6406 u92 92),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R Z323 u39 39),(R Z4058 u84 84),(R (R (R Z7487 u16 16) u64 64) u80 80),(R Z323 u39 39)⟩,⟨Z1184,Z4884,Z1184,Z1184⟩,⟨(R u109 Z2116 109),Z5535,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u124 Z2987 124),(R (R Z6652 u64 64) u108 108),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z491,Z4251,(R (R Z7669 u24 24) u108 108),Z491⟩,⟨(R (R u91 Z1411 91) u92 92),(R Z5057 u84 84),(R (R u91 Z1411 91) u92 92),(R (R u91 Z1411 91) u92 92)⟩,⟨(R u109 Z2314 109),(R (R Z5801 u38 38) u102 102),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3325,Z6857,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3619,(R (R Z7277 u64 64) u108 108),(R u65 Z31 65)⟩,⟨(R Z720 u80 80),(R (R Z4556 u38 38) u102 102),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1659,Z5221,Z1659,Z1659⟩,⟨(R u113 Z2519 113),Z6284,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z178,Z3849,(R (R (R Z7434 u16 16) u80 80) u92 92),Z178⟩,⟨Z1042,Z4773,Z1042,Z1042⟩,⟨Z1851,(R (R (R Z5383 u38 38) u84 84) u102 102),Z1851,Z1851⟩,⟨(R (R (R Z2781 u102 102) u120 120) u126 126),(R Z6472 u24 24),(R (R (R Z2781 u102 102) u120 120) u126 126),(R (R (R Z2781 u102 102) u120 120) u126 126)⟩⟩,⟨⟨(R u103 Z346 103),Z4099,(R Z7530 u64 64),(R u103 Z346 103)⟩,⟨(R (R Z1250 u84 84) u120 120),Z4930,(R (R Z1250 u84 84) u120 120),(R (R Z1250 u84 84) u120 120)⟩,⟨Z2171,Z5580,Z2171,Z2171⟩,⟨(R u124 (R u91 Z3032 91) 124),(R (R Z6764 u16 16) u80 80),(R u124 (R u91 Z3032 91) 124),(R u124 (R u91 Z3032 91) 124)⟩⟩,⟨⟨Z509,(R Z4310 u84 84),(R (R Z7704 u64 64) u92 92),Z509⟩,⟨(R u93 Z1485 93),(R (R (R Z5079 u38 38) u84 84) u102 102),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u62 (R u45 Z2332 45) 62),Z5978,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3375,(R (R (R Z6934 u16 16) u24 24) u80 80),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3665,(R Z7344 u92 92),(R u65 Z64 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z4599 u38 38) u102 102),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1752,(R (R Z5259 u38 38) u102 102),Z1752,Z1752⟩,⟨(R u113 Z2552 113),(R (R (R Z6321 u16 16) u80 80) u108 108),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3879,(R (R Z7450 u16 16) u80 80),(R u65 Z227 65)⟩,⟨(R Z1121 u24 24),Z4802,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u103 Z2004 103),Z5430,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨Z2831,(R Z6528 u92 92),Z2831,Z2831⟩⟩,⟨⟨Z391,Z4148,(R (R Z7587 u64 64) u92 92),Z391⟩,⟨Z1316,Z4961,Z1316,Z1316⟩,⟨Z2210,Z5633,Z2210,Z2210⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u91 Z546 91),Z4349,Z7742,(R u91 Z546 91)⟩,⟨(R u29 Z1502 29),Z5108,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2409 109),(R Z6028 u64 64),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3434,(R Z7017 u108 108),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3737,(R (R Z7402 u16 16) u80 80),(R u1 Z101 1)⟩,⟨Z928,Z4675,Z928,Z928⟩,⟨(R u103 Z1798 103),Z5297,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u49 Z2590 49),Z6352,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z284,(R (R Z4015 u38 38) u102 102),(R (R (R Z7468 u16 16) u80 80) u108 108),Z284⟩,⟨Z1145,Z4833,Z1145,Z1145⟩,⟨(R u103 Z2029 103),Z5468,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u49 Z2913 49),Z6580,(R u49 Z2913 49),(R u49 Z2913 49)⟩⟩,⟨⟨(R u65 Z441 65),Z4198,(R (R Z7645 u24 24) u108 108),(R u65 Z441 65)⟩,⟨(R Z1354 u92 92),Z5007,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨Z2249,Z5737,Z2249,Z2249⟩,⟨Z3259,(R Z6831 u92 92),Z3259,Z3259⟩⟩,⟨⟨Z574,Z4431,(R Z7795 u64 64),Z574⟩,⟨Z1553,(R (R Z5148 u38 38) u102 102),Z1553,Z1553⟩,⟨(R (R Z2460 u16 16) u64 64),Z6136,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3498,Z7082,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3581,(R (R Z7192 u16 16) u80 80),(R u65 Z19 65)⟩,⟨(R u109 (R u93 Z660 93) 109),Z4526,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R (R Z5199 u38 38) u84 84) u102 102),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2507 113),Z6224,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z158,Z3799,(R (R (R Z7422 u16 16) u64 64) u80 80),Z158⟩,⟨Z993,(R Z4752 u84 84),Z993,Z993⟩,⟨Z1833,(R Z5347 u84 84),Z1833,Z1833⟩,⟨(R u49 Z2693 49),(R Z6424 u108 108),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z331,Z4078,Z7496,Z331⟩,⟨Z1195,Z4906,Z1195,Z1195⟩,⟨Z2133,(R (R Z5542 u38 38) u102 102),Z2133,Z2133⟩,⟨Z3011,Z6668,Z3011,Z3011⟩⟩,⟨⟨Z497,(R Z4258 u84 84),(R Z7673 u24 24),Z497⟩,⟨Z1427,Z5062,Z1427,Z1427⟩,⟨(R u109 Z2318 109),Z5838,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3331,(R (R Z6868 u64 64) u108 108),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3635,(R (R (R Z7295 u16 16) u24 24) u80 80),(R u1 Z36 1)⟩,⟨(R Z745 u16 16),Z4565,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5228,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2524 49),(R (R Z6300 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R Z188 u84 84),Z3855,(R (R (R Z7438 u16 16) u80 80) u92 92),(R Z188 u84 84)⟩,⟨(R u93 Z1070 93),Z4779,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1860,(R Z5397 u84 84),Z1860,Z1860⟩,⟨(R (R Z2785 u102 102) u126 126),(R Z6494 u92 92),(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩⟩,⟨⟨Z357,Z4119,(R (R Z7551 u64 64) u108 108),Z357⟩,⟨Z1254,(R Z4938 u84 84),Z1254,Z1254⟩,⟨(R Z2183 u108 108),Z5603,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u91 Z3038 91),(R Z6778 u64 64),(R u91 Z3038 91),(R u91 Z3038 91)⟩⟩,⟨⟨Z513,Z4317,(R (R Z7711 u64 64) u92 92),Z513⟩,⟨(R u93 Z1489 93),(R Z5087 u84 84),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u62 (R u45 Z2339 45) 62),(R Z5988 u92 92),(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,⟨Z3393,(R (R (R Z6939 u16 16) u80 80) u108 108),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3707,(R Z7351 u92 92),(R u65 Z68 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4604 u38 38) u102 102),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1759 u102 102),Z5267,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u113 Z2556 113),(R (R Z6328 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z247,Z3884,(R (R (R Z7454 u16 16) u80 80) u108 108),Z247⟩,⟨Z1131,Z4808,Z1131,Z1131⟩,⟨(R u103 Z2010 103),Z5437,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u56 Z2841 56),(R Z6542 u108 108),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R Z400 u80 80),(R (R Z4155 u38 38) u102 102),(R (R Z7617 u64 64) u108 108),(R Z400 u80 80)⟩,⟨Z1323,Z4969,Z1323,Z1323⟩,⟨Z2230,Z5646,Z2230,Z2230⟩,⟨(R (R u62 (R Z3181 u61 61) 62) u64 64),Z6801,(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩⟩,⟨⟨Z551,Z4378,(R Z7749 u108 108),Z551⟩,⟨(R u29 Z1506 29),Z5116,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z6056 u24 24),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3455,(R (R Z7068 u16 16) u80 80),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3758,(R (R Z7406 u16 16) u80 80),(R u65 Z115 65)⟩,⟨(R Z932 u84 84),Z4705,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1815,(R Z5314 u84 84),Z1815,Z1815⟩,⟨(R u113 Z2604 113),Z6364,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z294,Z4024,(R (R (R Z7472 u16 16) u80 80) u108 108),Z294⟩,⟨Z1161,Z4852,Z1161,Z1161⟩,⟨(R u56 Z2049 56),(R (R Z5476 u38 38) u102 102),(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨Z2942,Z6592,Z2942,Z2942⟩⟩,⟨⟨Z465,Z4212,(R (R Z7651 u24 24) u64 64),Z465⟩,⟨Z1358,Z5015,Z1358,Z1358⟩,⟨Z2257,(R (R Z5754 u38 38) u102 102),Z2257,Z2257⟩,⟨(R u124 Z3296 124),Z6839,(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨Z581,Z4442,Z7803,Z581⟩,⟨(R u29 Z1567 29),Z5156,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R Z2482 u108 108),Z6172,(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3505,(R Z7110 u24 24),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3591,(R (R Z7196 u16 16) u80 80),(R u65 Z23 65)⟩,⟨(R Z692 u16 16),Z4532,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1641,(R Z5207 u84 84),Z1641,Z1641⟩,⟨(R u113 Z2511 113),Z6240,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z163,Z3827,(R (R (R Z7426 u16 16) u24 24) u80 80),Z163⟩,⟨Z1003,Z4758,Z1003,Z1003⟩,⟨Z1837,(R Z5367 u84 84),Z1837,Z1837⟩,⟨(R u113 Z2714 113),Z6434,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u103 Z335 103),Z4084,(R Z7507 u24 24),(R u103 Z335 103)⟩,⟨Z1199,Z4911,Z1199,Z1199⟩,⟨Z2150,(R (R Z5552 u38 38) u102 102),Z2150,Z2150⟩,⟨(R (R Z3022 u27 27) u60 60),Z6696,(R (R Z3022 u27 27) u60 60),(R (R Z3022 u27 27) u60 60)⟩⟩,⟨⟨Z501,(R Z4263 u84 84),(R Z7678 u24 24),Z501⟩,⟨(R u29 Z1468 29),Z5067,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2322 109),Z5956,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3339,(R Z6882 u64 64),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3642,(R (R (R Z7300 u16 16) u80 80) u108 108),(R u1 Z40 1)⟩,⟨Z750,Z4585,Z750,Z750⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5236,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2528 49),(R (R (R Z6306 u16 16) u80 80) u92 92),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z192 u84 84),Z3866,(R (R (R Z7442 u16 16) u80 80) u92 92),(R Z192 u84 84)⟩,⟨(R u93 Z1083 93),(R Z4786 u84 84),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1868 u108 108),(R Z5407 u84 84),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u56 Z2792 56),(R (R Z6506 u92 92) u108 108),(R u56 Z2792 56),(R u56 Z2792 56)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R Z4128 u84 84),(R Z7560 u64 64),(R (R Z378 u16 16) u24 24)⟩,⟨(R u93 Z1287 93),(R (R (R Z4943 u38 38) u84 84) u102 102),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2188 u108 108),Z5611,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u124 Z3083 124),(R (R (R Z6782 u16 16) u80 80) u92 92),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R Z536 u27 27),(R (R Z4333 u38 38) u102 102),(R Z7718 u92 92),(R Z536 u27 27)⟩,⟨(R u93 Z1493 93),Z5092,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R (R Z2381 u102 102) u126 126),(R Z6004 u108 108),(R (R Z2381 u102 102) u126 126),(R (R Z2381 u102 102) u126 126)⟩,⟨Z3412,(R (R Z6944 u16 16) u80 80),Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z87,Z3716,(R Z7370 u108 108),Z87⟩,⟨Z894,(R (R Z4620 u38 38) u102 102),Z894,Z894⟩,⟨(R Z1763 u102 102),Z5272,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u49 Z2576 49),(R (R Z6336 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z259,Z3974,(R (R Z7459 u16 16) u80 80),Z259⟩,⟨Z1135,(R (R Z4817 u38 38) u102 102),Z1135,Z1135⟩,⟨(R u103 Z2020 103),(R (R Z5455 u38 38) u102 102),(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R (R u56 (R Z2862 u24 24) 56) u64 64),Z6552,(R (R u56 (R Z2862 u24 24) 56) u64 64),(R (R u56 (R Z2862 u24 24) 56) u64 64)⟩⟩,⟨⟨(R Z404 u80 80),Z4164,(R (R Z7634 u24 24) u92 92),(R Z404 u80 80)⟩,⟨Z1330,Z4980,Z1330,Z1330⟩,⟨(R Z2238 u108 108),Z5712,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R (R Z3232 u61 61) u64 64),Z6812,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u91 Z557 91),(R (R Z4387 u38 38) u102 102),(R Z7767 u64 64),(R u91 Z557 91)⟩,⟨(R u62 (R u29 Z1510 29) 62),Z5121,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z6076 u108 108),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3462,(R (R Z7072 u16 16) u80 80),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3762,(R (R (R Z7410 u16 16) u64 64) u80 80),(R u65 Z125 65)⟩,⟨Z943,(R Z4735 u84 84),Z943,Z943⟩,⟨Z1821,(R Z5327 u84 84),Z1821,Z1821⟩,⟨(R u113 Z2614 113),Z6378,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z298 u102 102),Z4029,(R (R Z7477 u16 16) u80 80),(R Z298 u102 102)⟩,⟨(R Z1172 u24 24),Z4861,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u103 Z2065 103),Z5493,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u62 Z2963 62),Z6620,(R u62 Z2963 62),(R u62 Z2963 62)⟩⟩,⟨⟨Z475,(R (R Z4219 u38 38) u102 102),(R Z7655 u24 24),Z475⟩,⟨(R u91 Z1402 91),(R (R Z5023 u38 38) u102 102),(R u91 Z1402 91),(R u91 Z1402 91)⟩,⟨(R Z2267 u60 60),Z5768,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R (R Z3314 u120 120) u126 126),Z6843,(R (R Z3314 u120 120) u126 126),(R (R Z3314 u120 120) u126 126)⟩⟩,⟨⟨(R Z590 u16 16),Z4448,(R (R Z7829 u64 64) u108 108),(R Z590 u16 16)⟩,⟨(R u93 Z1581 93),(R (R Z5164 u38 38) u102 102),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R (R Z2486 u80 80) u108 108),Z6184,(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,⟨Z3521,(R Z7130 u108 108),Z3521,Z3521⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3531,Z7150,(R u1 Z9 1)⟩,⟨(R (R (R Z614 u80 80) u92 92) u108 108),Z4467,(R (R (R Z614 u80 80) u92 92) u108 108),(R (R (R Z614 u80 80) u92 92) u108 108)⟩,⟨(R u93 (R u91 Z1592 91) 93),Z5182,(R u93 (R u91 Z1592 91) 93),(R u93 (R u91 Z1592 91) 93)⟩,⟨(R u49 Z2496 49),Z6196,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u65 Z130 65),Z3769,(R (R Z7415 u16 16) u80 80),(R u65 Z130 65)⟩,⟨(R Z962 u27 27),Z4741,(R Z962 u27 27),(R Z962 u27 27)⟩,⟨Z1826,(R Z5335 u84 84),Z1826,Z1826⟩,⟨(R u56 Z2647 56),Z6392,(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z308,Z4050,(R (R Z7484 u16 16) u80 80),Z308⟩,⟨Z1180,(R (R Z4870 u38 38) u102 102),Z1180,Z1180⟩,⟨Z2107,Z5516,Z2107,Z2107⟩,⟨(R u124 Z2976 124),(R Z6640 u108 108),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z486,Z4232,(R Z7663 u24 24),Z486⟩,⟨(R (R u91 Z1408 91) u92 92),Z5041,(R (R u91 Z1408 91) u92 92),(R (R u91 Z1408 91) u92 92)⟩,⟨(R u45 Z2305 45),Z5782,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3321,Z6851,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3615,(R (R Z7227 u24 24) u92 92),(R u65 Z28 65)⟩,⟨Z715,Z4552,Z715,Z715⟩,⟨(R Z1656 u80 80),(R (R Z5213 u38 38) u102 102),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u113 Z2516 113),Z6272,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z172,Z3845,(R (R (R Z7431 u16 16) u24 24) u80 80),Z172⟩,⟨(R Z1011 u24 24),(R Z4768 u84 84),(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨Z1847,(R Z5376 u84 84),Z1847,Z1847⟩,⟨(R u62 (R u56 Z2745 56) 62),(R Z6460 u24 24),(R u62 (R u56 Z2745 56) 62),(R u62 (R u56 Z2745 56) 62)⟩⟩,⟨⟨Z343,Z4094,(R Z7524 u108 108),Z343⟩,⟨Z1241,Z4923,Z1241,Z1241⟩,⟨Z2158,Z5567,Z2158,Z2158⟩,⟨(R u124 (R u91 Z3029 91) 124),(R (R Z6733 u16 16) u80 80),(R u124 (R u91 Z3029 91) 124),(R u124 (R u91 Z3029 91) 124)⟩⟩,⟨⟨Z506,(R Z4292 u84 84),(R (R Z7698 u92 92) u108 108),Z506⟩,⟨(R u29 Z1477 29),(R Z5075 u84 84),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2328 109),(R (R Z5972 u16 16) u80 80),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3359,Z6927,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3651,(R (R Z7305 u16 16) u80 80),(R u1 Z45 1)⟩,⟨(R Z774 u80 80),(R (R Z4595 u38 38) u102 102),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R Z1735 u38 38),Z5242,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u113 Z2549 113),(R (R Z6314 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3876,(R (R Z7447 u16 16) u80 80),(R u1 Z206 1)⟩,⟨(R Z1117 u24 24),(R Z4798 u84 84),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5424,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2828,(R Z6518 u92 92),Z2828,Z2828⟩⟩,⟨⟨Z385,Z4140,(R (R Z7577 u24 24) u64 64),Z385⟩,⟨Z1309,Z4956,Z1309,Z1309⟩,⟨Z2199,(R (R Z5620 u38 38) u102 102),Z2199,Z2199⟩,⟨(R u124 (R (R Z3103 u92 92) u108 108) 124),(R (R Z6787 u16 16) u80 80),(R u124 (R (R Z3103 u92 92) u108 108) 124),(R u124 (R (R Z3103 u92 92) u108 108) 124)⟩⟩,⟨⟨Z543,Z4342,Z7736,Z543⟩,⟨(R u93 Z1499 93),Z5101,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2394 45),Z6020,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3428,(R Z6977 u24 24),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3730,(R (R (R Z7399 u16 16) u24 24) u80 80),(R u1 Z92 1)⟩,⟨Z908,Z4670,Z908,Z908⟩,⟨Z1789,(R (R Z5284 u38 38) u102 102),Z1789,Z1789⟩,⟨(R u49 Z2587 49),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z275,Z4006,(R (R Z7464 u16 16) u80 80),Z275⟩,⟨Z1142,Z4828,Z1142,Z1142⟩,⟨(R u103 Z2026 103),(R (R Z5464 u38 38) u102 102),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u49 Z2902 49),Z6572,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u1 Z421 1),Z4188,(R (R (R Z7642 u24 24) u64 64) u92 92),(R u1 Z421 1)⟩,⟨Z1350,(R (R Z5003 u38 38) u102 102),Z1350,Z1350⟩,⟨Z2244,(R (R Z5724 u38 38) u102 102),Z2244,Z2244⟩,⟨Z3242,(R Z6823 u24 24),Z3242,Z3242⟩⟩,⟨⟨Z568,Z4420,(R Z7777 u108 108),Z568⟩,⟨(R u93 Z1532 93),Z5142,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R Z2457 u16 16),(R (R Z6110 u16 16) u80 80),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3489,(R (R Z7078 u16 16) u80 80),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3559,(R (R Z7188 u16 16) u80 80),(R u1 Z15 1)⟩,⟨(R u45 (R u29 Z628 29) 45),(R (R Z4519 u38 38) u102 102),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1606,(R Z5195 u84 84),Z1606,Z1606⟩,⟨(R u49 Z2504 49),Z6216,(R u49 Z2504 49),(R u49 Z2504 49)⟩⟩,⟨⟨Z147,Z3793,(R (R Z7419 u16 16) u80 80),Z147⟩,⟨(R Z985 u84 84),Z4746,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1830,(R (R (R Z5343 u38 38) u84 84) u102 102),Z1830,Z1830⟩,⟨(R (R Z2677 u84 84) u120 120),(R Z6408 u92 92),(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨Z328,Z4063,(R (R (R Z7488 u16 16) u64 64) u80 80),Z328⟩,⟨Z1186,Z4888,Z1186,Z1186⟩,⟨(R u109 Z2121 109),Z5536,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u124 Z2988 124),Z6656,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z492,Z4252,(R (R Z7670 u24 24) u108 108),Z492⟩,⟨(R u91 Z1412 91),Z5058,(R u91 Z1412 91),(R u91 Z1412 91)⟩,⟨(R u109 Z2315 109),(R (R Z5802 u38 38) u102 102),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3326,(R Z6862 u64 64),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3620,(R Z7286 u64 64),(R u65 Z32 65)⟩,⟨(R Z721 u80 80),Z4561,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5224,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2521 113),(R (R Z6294 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z180,Z3850,(R (R (R Z7435 u16 16) u80 80) u92 92),Z180⟩,⟨(R u29 Z1044 29),Z4774,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1854,(R (R (R Z5384 u38 38) u84 84) u102 102),Z1854,Z1854⟩,⟨(R (R Z2782 u120 120) u126 126),(R Z6476 u24 24),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨Z347,Z4100,(R Z7532 u108 108),Z347⟩,⟨(R Z1251 u120 120),Z4931,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨Z2179,(R (R Z5599 u38 38) u102 102),Z2179,Z2179⟩,⟨(R u124 Z3033 124),Z6771,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z510,(R Z4311 u84 84),(R (R Z7705 u92 92) u108 108),Z510⟩,⟨(R u93 Z1486 93),(R Z5081 u84 84),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2333 45),Z5980,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3382,(R (R (R Z6935 u16 16) u80 80) u92 92),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3668,(R Z7345 u92 92),(R u65 Z65 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z4600 u38 38) u102 102),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1753,Z5261,Z1753,Z1753⟩,⟨(R u113 Z2553 113),(R (R (R Z6322 u16 16) u80 80) u108 108),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3880,(R (R Z7451 u16 16) u80 80),(R u65 Z232 65)⟩,⟨Z1122,Z4803,Z1122,Z1122⟩,⟨(R u103 Z2006 103),Z5432,(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨(R u103 Z2832 103),(R (R Z6532 u64 64) u92 92),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z392,Z4151,Z7592,Z392⟩,⟨Z1317,Z4965,Z1317,Z1317⟩,⟨Z2211,Z5637,Z2211,Z2211⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6793,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z547,Z4350,Z7743,Z547⟩,⟨(R u29 Z1503 29),Z5109,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6036,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3451,(R Z7026 u64 64),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3739,(R (R Z7403 u16 16) u80 80),(R u1 Z102 1)⟩,⟨Z929,Z4690,Z929,Z929⟩,⟨Z1800,Z5298,Z1800,Z1800⟩,⟨(R u49 Z2591 49),(R Z6356 u24 24),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z285,(R (R Z4016 u38 38) u102 102),(R (R (R Z7469 u16 16) u80 80) u108 108),Z285⟩,⟨Z1146,Z4837,Z1146,Z1146⟩,⟨Z2030,Z5472,Z2030,Z2030⟩,⟨(R u113 Z2921 113),Z6584,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u65 Z447 65),Z4202,(R Z7646 u24 24),(R u65 Z447 65)⟩,⟨(R Z1355 u92 92),Z5011,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨Z2251,Z5738,Z2251,Z2251⟩,⟨Z3260,(R Z6833 u92 92),Z3260,Z3260⟩⟩,⟨⟨Z575,(R (R Z4434 u38 38) u102 102),(R Z7797 u108 108),Z575⟩,⟨(R u29 Z1555 29),Z5150,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R (R Z2461 u16 16) u64 64),Z6146,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3500,(R Z7088 u108 108),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3582,(R (R Z7193 u16 16) u80 80),(R u65 Z20 65)⟩,⟨(R u109 (R u93 Z663 93) 109),Z4527,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R Z5201 u84 84),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2508 113),Z6228,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z159,Z3821,(R (R (R (R Z7423 u16 16) u24 24) u80 80) u92 92),Z159⟩,⟨Z997,Z4753,Z997,Z997⟩,⟨Z1834,(R Z5351 u84 84),Z1834,Z1834⟩,⟨(R u49 Z2694 49),Z6426,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z332,Z4079,(R Z7500 u64 64),Z332⟩,⟨Z1196,Z4907,Z1196,Z1196⟩,⟨Z2136,Z5545,Z2136,Z2136⟩,⟨Z3016,Z6680,Z3016,Z3016⟩⟩,⟨⟨Z498,(R Z4260 u84 84),(R Z7674 u24 24),Z498⟩,⟨Z1430,Z5063,Z1430,Z1430⟩,⟨(R u109 Z2319 109),Z5842,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3333,Z6869,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3637,(R (R (R Z7296 u16 16) u80 80) u92 92),(R u1 Z37 1)⟩,⟨(R Z746 u16 16),Z4567,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5229,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2525 49),(R (R (R Z6301 u16 16) u24 24) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z189,Z3856,(R (R (R Z7439 u16 16) u80 80) u92 92),Z189⟩,⟨(R u93 Z1076 93),Z4783,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1863,(R Z5398 u84 84),Z1863,Z1863⟩,⟨(R (R (R Z2786 u102 102) u120 120) u126 126),(R Z6496 u92 92),(R (R (R Z2786 u102 102) u120 120) u126 126),(R (R (R Z2786 u102 102) u120 120) u126 126)⟩⟩,⟨⟨Z360,Z4120,Z7552,Z360⟩,⟨(R Z1278 u27 27),(R Z4939 u84 84),(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨(R Z2184 u108 108),Z5607,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u91 Z3044 91),(R (R Z6779 u16 16) u80 80),(R u91 Z3044 91),(R u91 Z3044 91)⟩⟩,⟨⟨Z519,Z4318,(R (R Z7712 u92 92) u108 108),Z519⟩,⟨(R u93 Z1490 93),Z5088,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2356 109),Z5992,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3395,(R (R Z6940 u16 16) u80 80),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3708,(R Z7355 u108 108),(R u65 Z69 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4617 u38 38) u102 102),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1760 u102 102),(R (R Z5268 u38 38) u102 102),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u113 Z2557 113),(R (R Z6330 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z249,Z3885,(R (R Z7455 u16 16) u80 80),Z249⟩,⟨Z1132,Z4812,Z1132,Z1132⟩,⟨(R u103 Z2013 103),Z5438,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u56 Z2843 56),(R Z6544 u108 108),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R Z401 u80 80),(R (R Z4156 u38 38) u102 102),Z7618,(R Z401 u80 80)⟩,⟨Z1327,(R (R Z4970 u38 38) u102 102),Z1327,Z1327⟩,⟨Z2235,(R (R Z5708 u38 38) u102 102),Z2235,Z2235⟩,⟨(R (R u62 (R Z3182 u61 61) 62) u64 64),(R Z6805 u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u91 Z554 91),Z4384,(R (R Z7753 u64 64) u108 108),(R u91 Z554 91)⟩,⟨(R u62 (R u29 Z1507 29) 62),Z5117,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u109 Z2420 109),(R Z6058 u92 92),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3456,(R (R Z7069 u16 16) u80 80),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3759,(R (R Z7407 u16 16) u80 80),(R u65 Z116 65)⟩,⟨(R Z933 u84 84),Z4708,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1818,(R (R (R Z5318 u38 38) u84 84) u102 102),Z1818,Z1818⟩,⟨(R u113 Z2605 113),Z6366,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z295 u102 102),Z4026,(R (R (R (R Z7473 u16 16) u64 64) u80 80) u108 108),(R Z295 u102 102)⟩,⟨Z1167,Z4854,Z1167,Z1167⟩,⟨(R u56 Z2050 56),(R (R Z5480 u38 38) u102 102),(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨Z2946,Z6596,Z2946,Z2946⟩⟩,⟨⟨Z466,Z4214,(R Z7652 u24 24),Z466⟩,⟨(R Z1359 u92 92),Z5016,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨Z2260,(R (R Z5755 u38 38) u102 102),Z2260,Z2260⟩,⟨(R u124 Z3297 124),Z6840,(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩,⟨⟨Z585,Z4443,(R Z7811 u64 64),Z585⟩,⟨(R u29 Z1568 29),(R (R Z5158 u38 38) u102 102),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R (R Z2483 u80 80) u108 108),(R (R Z6174 u16 16) u80 80),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,⟨Z3506,(R Z7112 u24 24),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3595,(R (R Z7197 u16 16) u80 80),(R u65 Z24 65)⟩,⟨(R Z694 u16 16),Z4535,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1647,Z5208,Z1647,Z1647⟩,⟨(R u113 Z2512 113),(R Z6248 u24 24),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z164,Z3829,(R (R (R (R Z7427 u16 16) u24 24) u80 80) u108 108),Z164⟩,⟨Z1004,(R (R Z4759 u38 38) u102 102),Z1004,Z1004⟩,⟨Z1838,(R Z5368 u84 84),Z1838,Z1838⟩,⟨(R u113 Z2719 113),Z6436,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u103 Z336 103),(R (R Z4085 u38 38) u102 102),(R Z7516 u92 92),(R u103 Z336 103)⟩,⟨Z1200,(R (R Z4912 u38 38) u102 102),Z1200,Z1200⟩,⟨Z2151,(R (R Z5553 u38 38) u102 102),Z2151,Z2151⟩,⟨(R (R Z3023 u27 27) u60 60),Z6704,(R (R Z3023 u27 27) u60 60),(R (R Z3023 u27 27) u60 60)⟩⟩,⟨⟨Z502,(R Z4270 u84 84),(R Z7679 u24 24),Z502⟩,⟨(R u29 Z1470 29),Z5068,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2323 109),Z5964,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3351,(R (R Z6886 u16 16) u80 80),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3644,(R (R Z7301 u16 16) u80 80),(R u1 Z41 1)⟩,⟨Z767,Z4587,Z767,Z767⟩,⟨Z1712,Z5237,Z1712,Z1712⟩,⟨(R u49 Z2529 49),(R (R (R Z6308 u16 16) u80 80) u92 92),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z193 u84 84),Z3868,(R (R (R (R Z7443 u16 16) u64 64) u80 80) u92 92),(R Z193 u84 84)⟩,⟨Z1095,(R Z4789 u84 84),Z1095,Z1095⟩,⟨(R Z1869 u108 108),(R Z5411 u84 84),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u56 Z2794 56),(R (R Z6508 u92 92) u108 108),(R u56 Z2794 56),(R u56 Z2794 56)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z4130,(R (R Z7567 u24 24) u92 92),(R (R Z379 u16 16) u24 24)⟩,⟨(R u93 (R u91 Z1292 91) 93),(R Z4947 u84 84),(R u93 (R u91 Z1292 91) 93),(R u93 (R u91 Z1292 91) 93)⟩,⟨Z2189,Z5612,Z2189,Z2189⟩,⟨(R u124 Z3089 124),(R (R Z6783 u16 16) u80 80),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R Z538 u27 27),(R (R Z4334 u38 38) u102 102),(R (R Z7726 u64 64) u92 92),(R Z538 u27 27)⟩,⟨(R u93 Z1494 93),(R (R Z5093 u38 38) u102 102),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2382,Z6006,Z2382,Z2382⟩,⟨Z3417,(R (R (R Z6945 u16 16) u64 64) u80 80),Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z88,Z3718,(R Z7378 u108 108),Z88⟩,⟨Z897,Z4651,Z897,Z897⟩,⟨Z1765,Z5276,Z1765,Z1765⟩,⟨(R u49 Z2577 49),(R (R Z6340 u16 16) u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z261,Z3978,(R (R (R Z7460 u16 16) u64 64) u80 80),Z261⟩,⟨Z1136,Z4819,Z1136,Z1136⟩,⟨(R u103 Z2021 103),Z5457,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R (R u56 (R Z2864 u24 24) 56) u64 64),Z6554,(R (R u56 (R Z2864 u24 24) 56) u64 64),(R (R u56 (R Z2864 u24 24) 56) u64 64)⟩⟩,⟨⟨(R Z405 u80 80),Z4168,(R (R Z7635 u24 24) u92 92),(R Z405 u80 80)⟩,⟨Z1332,Z4981,Z1332,Z1332⟩,⟨(R Z2239 u108 108),Z5716,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R (R Z3233 u61 61) u64 64),Z6813,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u91 Z558 91),(R (R Z4388 u38 38) u102 102),(R Z7769 u108 108),(R u91 Z558 91)⟩,⟨(R u93 Z1527 93),Z5122,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2424 109),Z6078,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3463,(R (R Z7073 u16 16) u80 80),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3763,(R (R (R Z7411 u16 16) u24 24) u80 80),(R u65 Z126 65)⟩,⟨Z955,Z4736,Z955,Z955⟩,⟨Z1822,(R Z5329 u84 84),Z1822,Z1822⟩,⟨(R u113 Z2615 113),Z6381,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z299 u102 102),Z4030,(R (R (R Z7478 u16 16) u64 64) u80 80),(R Z299 u102 102)⟩,⟨(R Z1173 u24 24),Z4862,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z2074,Z5494,Z2074,Z2074⟩,⟨(R u62 Z2964 62),(R Z6630 u108 108),(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨Z476,(R (R Z4220 u38 38) u102 102),(R (R Z7659 u24 24) u64 64),Z476⟩,⟨(R u91 Z1403 91),(R (R Z5024 u38 38) u102 102),(R u91 Z1403 91),(R u91 Z1403 91)⟩,⟨(R Z2268 u60 60),Z5769,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨Z3317,(R Z6847 u64 64),Z3317,Z3317⟩⟩,⟨⟨(R Z591 u16 16),Z4449,(R (R Z7831 u64 64) u108 108),(R Z591 u16 16)⟩,⟨(R u93 Z1582 93),Z5172,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R (R Z2487 u80 80) u108 108),(R Z6185 u24 24),(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,⟨Z3524,(R Z7136 u64 64),Z3524,Z3524⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39296 ok39296)
