import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s42381 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195179) (lf 12348883000) (lf 57349)) (node (lf 7896026202252887867526) (lf 1008901980485607470) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12953526453) (lf 918833291573428276) (lf 12953526453) (lf 12953526453)) (node (lf 9224371956932425629850) (lf 1062939682415673380) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 13355835527) (lf 3514795) (lf 118754235842640) (lf 13355835527)) (node (lf 417827) (lf 7526974222785304559632) (lf 417827) (lf 417827)) (node (lf 581699) (lf 7527172407557188288576) (lf 581699) (lf 581699)) (node (lf 16443613413) (lf 138001863278660) (lf 16443613413) (lf 16443613413))) (node (node (lf 95118293049477) (lf 810727102260609040) (lf 95118293049477) (lf 95118293049477)) (node (lf 6936768500368374268044) (lf 8264852997332330070040) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 118760746287240) (lf 1130534357749841932) (lf 118760746287240) (lf 118760746287240)) (node (lf 17248936113) (lf 91268592222216) (lf 17248936113) (lf 17248936113))) (node (node (lf 3422724115) (lf 918820090991370268) (lf 3422724115) (lf 3422724115)) (node (lf 31339638579221) (lf 7527082315773431414812) (lf 31339638579221) (lf 31339638579221)) (node (lf 16443285653) (lf 1130500273559961622) (lf 16443285653) (lf 16443285653)) (node (lf 25636552814) (lf 90169885884436) (lf 25636552814) (lf 25636552814)))) (node (node (node (lf 1138823) (lf 3277113) (lf 852048) (lf 1138823)) (node (lf 10330573028832560988180) (lf 1008913530995081268) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1548443) (lf 1008918478260535372) (lf 1548443) (lf 1548443)) (node (lf 14967038111) (lf 137999850012710) (lf 14967038111) (lf 14967038111))) (node (node (lf 110510650499207) (lf 3244397) (lf 110510650499207) (lf 110510650499207)) (node (lf 125906229502117) (lf 900814493138354192) (lf 125906229502117) (lf 125906229502117)) (node (lf 125907571875973) (lf 10402988040) (lf 125907571875973) (lf 125907571875973)) (node (lf 7986798631) (lf 972886381565771846) (lf 7986798631) (lf 7986798631))) (node (node (lf 25840603750411) (lf 711652308504789016) (lf 25840603750411) (lf 25840603750411)) (node (lf 11142049619144025096206) (lf 6715425574329711493144) (lf 11142049619144025096206) (lf 11142049619144025096206)) (node (lf 12248998395249496195084) (lf 882790748645785614) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 9224480056519836713138) (lf 882780299124572168) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 86321931657363) (lf 878307491057238046) (lf 86321931657363) (lf 86321931657363)) (node (lf 6936804533563976614036) (lf 8265060165114212745244) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 103366625961301253300994070) (lf 1130538756467507222) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 3326211) (lf 101165136543766) (lf 3326211) (lf 3326211)))) (node (node (node (lf 2483134469) (lf 3162439) (lf 135255768875116) (lf 2483134469)) (node (lf 972878684850651272) (lf 1008911876090257472) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 532541) (lf 8265006131814288850990) (lf 532541) (lf 532541)) (node (lf 942181) (lf 1130511270421233712) (lf 942181) (lf 942181))) (node (node (lf 1006739467) (lf 3162487) (lf 1006739467) (lf 1006739467)) (node (lf 8486322024707295297670) (lf 7084369458605781860368) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8486466154191170060422) (lf 137997836943368) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7315742795) (lf 16845176912) (lf 7315742795) (lf 7315742795))) (node (node (lf 96217938911367) (lf 878307490654584856) (lf 96217938911367) (lf 96217938911367)) (node (lf 167129056133136) (lf 7896107267041817853976) (lf 167129056133136) (lf 167129056133136)) (node (lf 14966907023) (lf 1130538755930636302) (lf 14966907023) (lf 14966907023)) (node (lf 7986667575) (lf 107761535320076) (lf 7986667575) (lf 7986667575))) (node (node (lf 6641530511650192507012) (lf 107214464712756) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 11437512781245968695334) (lf 8264925058224903012382) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 53332287234073) (lf 1269840) (lf 53332287234073) (lf 53332287234073)) (node (lf 3162391) (lf 11006509092) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1006706695) (lf 3293523) (lf 1153052358302613552) (lf 1006706695)) (node (lf 990895282651873420) (lf 774702708455309328) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12819226783) (lf 7527172400960118521908) (lf 12819226783) (lf 12819226783)) (node (lf 1892515) (lf 1130538758212337712) (lf 1892515) (lf 1892515))) (node (node (lf 42333143965709) (lf 3408255) (lf 42333143965709) (lf 42333143965709)) (node (lf 101166882259080) (lf 6420169582758764707864) (lf 101166882259080) (lf 101166882259080)) (node (lf 48933166948361) (lf 1130494775330652172) (lf 48933166948361) (lf 48933166948361)) (node (lf 15906676909) (lf 138004547862632) (lf 15906676909) (lf 15906676909))) (node (node (lf 10035244958226898321416) (lf 107213927710748) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 11879686289) (lf 819749700650844188) (lf 11879686289) (lf 11879686289)) (node (lf 12470512451469747699730) (lf 137998642053140) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 17248985273) (lf 108861181181966) (lf 17248985273) (lf 17248985273))) (node (node (lf 87421443301511) (lf 117659287601219) (lf 87421443301511) (lf 87421443301511)) (node (lf 31339772813337) (lf 7527172388865490616350) (lf 31339772813337) (lf 31339772813337)) (node (lf 778267) (lf 2097307) (lf 778267) (lf 778267)) (node (lf 3440927) (lf 17181229094) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 90119) (lf 3178801) (lf 108864805060676) (lf 90119)) (node (lf 13745439023113) (lf 864790095440904244) (lf 13745439023113) (lf 13745439023113)) (node (lf 12953526425) (lf 900819992575541302) (lf 12953526425) (lf 12953526425)) (node (lf 1810637) (lf 1098968479434702884) (lf 1810637) (lf 1810637))) (node (node (lf 1122313) (lf 3228003) (lf 1122313) (lf 1122313)) (node (lf 1466531) (lf 6420178585559972954128) (lf 1466531) (lf 1466531)) (node (lf 1630403) (lf 8265060184905422045248) (lf 1630403) (lf 1630403)) (node (lf 16443547813) (lf 138001863475268) (lf 16443547813) (lf 16443547813))) (node (node (lf 6346382602072256233604) (lf 864770297789153296) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 8707709974640019669132) (lf 864785696656195608) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 15772262603) (lf 1130538755796418572) (lf 15772262603) (lf 15772262603)) (node (lf 15973843120) (lf 108860778528776) (lf 15973843120) (lf 15973843120))) (node (node (lf 12013707411) (lf 1008895937198424092) (lf 12013707411) (lf 12013707411)) (node (lf 64325255864357) (lf 7379517370382741323804) (lf 64325255864357) (lf 64325255864357)) (node (lf 1098997070428668052) (lf 891797948437413910) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 2105569) (lf 107762072190996) (lf 2105569) (lf 2105569)))) (node (node (node (lf 1204363) (lf 3350935) (lf 16509747280) (lf 1204363)) (node (lf 101715094462613) (lf 1008906378532118582) (lf 101715094462613) (lf 101715094462613)) (node (lf 1564827) (lf 7379508373079091216430) (lf 1564827) (lf 1564827)) (node (lf 1585320401457315920) (lf 137999850209318) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 84122371432581) (lf 3211631) (lf 84122371432581) (lf 84122371432581)) (node (lf 56628540203047) (lf 6641611572038928285712) (lf 56628540203047) (lf 56628540203047)) (node (lf 8412634141899923931268) (lf 747682759421771784) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16040911015) (lf 1062958374113345606) (lf 16040911015) (lf 16040911015))) (node (node (lf 87420906365067) (lf 783709901133471768) (lf 87420906365067) (lf 87420906365067)) (node (lf 131403384971407) (lf 7896017195049270280216) (lf 131403384971407) (lf 131403384971407)) (node (lf 130305886822541) (lf 85221681266702) (lf 130305886822541) (lf 130305886822541)) (node (lf 1675403390463279156) (lf 7969885227341442498568) (lf 1675403390463279156) (lf 1675403390463279156))) (node (node (lf 10537312403) (lf 900827138461597726) (lf 10537312403) (lf 10537312403)) (node (lf 9002857884217955877012) (lf 819749700785061918) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 135804250415255) (lf 11141341222) (lf 135804250415255) (lf 135804250415255)) (node (lf 3547567) (lf 135249997512726) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630814725) (lf 3293511) (lf 6789149506826970382372) (lf 4630814725)) (node (lf 1286299) (lf 963880282359513160) (lf 1286299) (lf 1286299)) (node (lf 12953559221) (lf 7896125293534955274286) (lf 12953559221) (lf 12953559221)) (node (lf 843843) (lf 138000521101360) (lf 843843) (lf 843843))) (node (node (lf 5033287691) (lf 3342711) (lf 5033287691) (lf 5033287691)) (node (lf 12416589991) (lf 8264961079325340647440) (lf 12416589991) (lf 12416589991)) (node (lf 57729259987013) (lf 1130537656016338952) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040960235) (lf 138004682096720) (lf 16040960235) (lf 16040960235))) (node (node (lf 6420178585566483398790) (lf 918823944382414872) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 11879702701) (lf 8265105198911463276568) (lf 11879702701) (lf 11879702701)) (node (lf 122059348295822) (lf 16845537300) (lf 122059348295822) (lf 122059348295822)) (node (lf 16577781975) (lf 9396092940) (lf 16577781975) (lf 16577781975))) (node (node (lf 30238650343447) (lf 105564660326464) (lf 30238650343447) (lf 30238650343447)) (node (lf 135801968418983) (lf 7527082316872943042590) (lf 135801968418983) (lf 135801968418983)) (node (lf 14564384921) (lf 851995) (lf 14564384921) (lf 14564384921)) (node (lf 3326231) (lf 135250937036836) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1543626759) (lf 3490135) (lf 1153029269094957112) (lf 1543626759)) (node (lf 1288081172555055126) (lf 7084234350616960499728) (lf 1288081172555055126) (lf 1288081172555055126)) (node (lf 1441187618913452080) (lf 8265060178308352278580) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 8929278100447367282850) (lf 1130512370469748792) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 86321394720907) (lf 98966985793588) (lf 86321394720907) (lf 86321394720907)) (node (lf 11611234443) (lf 7379400274593406222360) (lf 11611234443) (lf 11611234443)) (node (lf 57729796874249) (lf 1130511268005314572) (lf 57729796874249) (lf 57729796874249)) (node (lf 1957999) (lf 138005219033192) (lf 1957999) (lf 1957999))) (node (node (lf 10035389090457605734408) (lf 810733699330375708) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 12953460881) (lf 963864888726962204) (lf 12953460881) (lf 12953460881)) (node (lf 16309215443) (lf 1130533258775068692) (lf 16309215443) (lf 16309215443)) (node (lf 140753999134904) (lf 129751902421006) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 118207768879239) (lf 810743593928343587) (lf 118207768879239) (lf 118207768879239)) (node (lf 106115288719541) (lf 8265060166213724373022) (lf 106115288719541) (lf 106115288719541)) (node (lf 1810635) (lf 792723704772952100) (lf 1810635) (lf 1810635)) (node (lf 3178789) (lf 11811815472) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 286739) (lf 3309875) (lf 135253084520516) (lf 286739)) (node (lf 48929945346057) (lf 900827139937992756) (lf 48929945346057) (lf 48929945346057)) (node (lf 499755) (lf 900825490133680192) (lf 499755) (lf 499755)) (node (lf 6510338135) (lf 792724804284579878) (lf 6510338135) (lf 6510338135))) (node (node (lf 9739988966106397196292) (lf 3178857) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 10773348927598900822020) (lf 7379409277394614468624) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 11953940561512800755778) (lf 8265105227498765598796) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 7449944167) (lf 1130534361507938372) (lf 7449944167) (lf 7449944167))) (node (node (lf 7527046286980775231620) (lf 963849490866135056) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 26941189349391) (lf 1008900884732313624) (lf 26941189349391) (lf 26941189349391)) (node (lf 1679437) (lf 16845488142) (lf 1679437) (lf 1679437)) (node (lf 7986913395) (lf 130851011411976) (lf 7986913395) (lf 7986913395))) (node (node (lf 7748434236364146507923) (lf 94568603738142) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93091568025198314593337364) (lf 7379562406379015110684) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 65426915254355) (lf 972862741730230294) (lf 65426915254355) (lf 65426915254355)) (node (lf 3187075) (lf 9932963860) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1597587) (lf 3473729) (lf 130856380121176) (lf 1597587)) (node (lf 119307280490633) (lf 918839882200645667) (lf 119307280490633) (lf 119307280490633)) (node (lf 2056371) (lf 7084369475098456277038) (lf 2056371) (lf 2056371)) (node (lf 141302345490649) (lf 1130534359494672422) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 110511187370117) (lf 3309935) (lf 110511187370117) (lf 110511187370117)) (node (lf 10847144912192639614982) (lf 7895990169053459496976) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 98531217821732469624815622) (lf 1130504670667014152) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1108016365720617126) (lf 1098987171132375110) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 96216999387271) (lf 878300893584719896) (lf 96216999387271) (lf 96216999387271)) (node (lf 8781505959783715651750) (lf 7527091320773662916632) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1062962225558880396) (lf 85221681463310) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16443547829) (lf 972852293282758664) (lf 16443547829) (lf 16443547829))) (node (node (lf 10537345173) (lf 1008895937332641822) (lf 10537345173) (lf 10537345173)) (node (lf 65424767508531) (lf 963864888861179934) (lf 65424767508531) (lf 65424767508531)) (node (lf 9076798002144061571222) (lf 16845832248) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3326217) (lf 1153030366324899862) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13221568645) (lf 3244363) (lf 1153018272770555942) (lf 13221568645)) (node (lf 1286173) (lf 963882476215304227) (lf 1286173) (lf 1286173)) (node (lf 12685058205) (lf 7379517383576880857140) (lf 12685058205) (lf 12685058205)) (node (lf 106994141370981130044981282) (lf 138000521297968) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 11476787339) (lf 3375485) (lf 11476787339) (lf 11476787339)) (node (lf 11879620745) (lf 8265006115321614434320) (lf 11879620745) (lf 11879620745)) (node (lf 44535120453641) (lf 698139315498287116) (lf 44535120453641) (lf 44535120453641)) (node (lf 1941613) (lf 118757658525784) (lf 1941613) (lf 1941613))) (node (node (lf 44531361898509) (lf 1008889885857439768) (lf 44531361898509) (lf 44531361898509)) (node (lf 106114751783057) (lf 6715326497336932417564) (lf 106114751783057) (lf 106114751783057)) (node (lf 1071978770662473870) (lf 1130494775867523092) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 1112522164304265398) (lf 738667310071709708) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 47830836371475) (lf 109962706837576) (lf 47830836371475) (lf 47830836371475)) (node (lf 7010591510958326464662) (lf 7379517371482252951582) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14564384921) (lf 16846258284) (lf 14564384921) (lf 14564384921)) (node (lf 3375389) (lf 107763280150566) (lf 3375389) (lf 3375389)))) (node (node (node (lf 4764917767) (lf 3490139) (lf 891820483728162884) (lf 4764917767)) (node (lf 999886538786652302) (lf 8264825971336519286800) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 141300197695665) (lf 7896071254737473241142) (lf 141300197695665) (lf 141300197695665)) (node (lf 7047258181) (lf 138001058168888) (lf 7047258181) (lf 7047258181))) (node (node (lf 112710479093899) (lf 702640711203520528) (lf 112710479093899) (lf 112710479093899)) (node (lf 8633859947400709554314) (lf 774706007527112728) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 119310502125765) (lf 137998105182220) (lf 119310502125765) (lf 119310502125765)) (node (lf 1958123) (lf 1130538762373087342) (lf 1958123) (lf 1958123))) (node (node (lf 792713258540826760) (lf 864776894858919964) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 12282405043) (lf 7084333436405832597532) (lf 12282405043) (lf 12282405043)) (node (lf 16443400389) (lf 10066550806) (lf 16443400389) (lf 16443400389)) (node (lf 140753864687800) (lf 17181032462) (lf 140753864687800) (lf 140753864687800))) (node (node (lf 118209782145171) (lf 864786790262095907) (lf 118209782145171) (lf 118209782145171)) (node (lf 12953526455) (lf 864786797510000686) (lf 12953526455) (lf 12953526455)) (node (lf 1827019) (lf 882795697320525860) (lf 1827019) (lf 1827019)) (node (lf 3326245) (lf 130853695766576) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1138821) (lf 3424567) (lf 13288407110) (lf 1138821)) (node (lf 48932092846101) (lf 963869287243235380) (lf 48932092846101) (lf 48932092846101)) (node (lf 1414163271698956314) (lf 918844286689706056) (lf 1414163271698956314) (lf 1414163271698956314)) (node (lf 6376054815) (lf 1130511269750145062) (lf 6376054815) (lf 6376054815))) (node (node (lf 9740205143287027277830) (lf 3309929) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 12148056197) (lf 783720902826508304) (lf 12148056197) (lf 12148056197)) (node (lf 125907840344261) (lf 1130481580922486792) (lf 125907840344261) (lf 125907840344261)) (node (lf 7986864231) (lf 1130538759554515012) (lf 7986864231) (lf 7986864231))) (node (node (lf 25839664226315) (lf 1008913528579162128) (lf 25839664226315) (lf 25839664226315)) (node (lf 61026184060943) (lf 7379481339386699038744) (lf 61026184060943) (lf 61026184060943)) (node (lf 59928820162629) (lf 1130494775464869902) (lf 59928820162629) (lf 59928820162629)) (node (lf 16577896691) (lf 7231952413996934955016) (lf 16577896691) (lf 16577896691))) (node (node (lf 15944596496389) (lf 810734798842003486) (lf 15944596496389) (lf 15944596496389)) (node (lf 134702591025317) (lf 7527172387765978988572) (lf 134702591025317) (lf 134702591025317)) (node (lf 65426915254295) (lf 1130533258909286422) (lf 65426915254295) (lf 65426915254295)) (node (lf 3260675) (lf 7969732111551181389844) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1409359877) (lf 3195205) (lf 15838576744) (lf 1409359877)) (node (lf 972861642219094152) (lf 963875884313002048) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 9224227824150015983770) (lf 8264961095818015064110) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 140752589668568) (lf 1130538757541249062) (lf 140752589668568) (lf 140752589668568))) (node (node (lf 13490069641) (lf 3228021) (lf 13490069641) (lf 13490069641)) (node (lf 12282290311) (lf 7379508356586416799760) (lf 12282290311) (lf 12282290311)) (node (lf 127008023060679) (lf 1130512367248523272) (lf 127008023060679) (lf 127008023060679)) (node (lf 1621353597059760200) (lf 118757658394704) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 11745239183) (lf 878301993096364056) (lf 11745239183) (lf 11745239183)) (node (lf 8781505959233624260750) (lf 7527136356769936703512) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16040681671) (lf 1130534357884059662) (lf 16040681671) (lf 16040681671)) (node (lf 7986896983) (lf 90169349013516) (lf 7986896983) (lf 7986896983))) (node (node (lf 99516339626117) (lf 95669055676462) (lf 99516339626117) (lf 99516339626117)) (node (lf 65424633258023) (lf 7084333437505344225310) (lf 65424633258023) (lf 65424633258023)) (node (lf 1777753) (lf 13288128539) (lf 1777753) (lf 1777753)) (node (lf 3244303) (lf 96768029491236) (lf 3244303) (lf 3244303)))) (node (node (node (lf 11074183301) (lf 3244369) (lf 1153022671488221232) (lf 11074183301)) (node (lf 103914386137229) (lf 1008923970718318659) (lf 103914386137229) (lf 103914386137229)) (node (lf 12953575599) (lf 7379562419573154644020) (lf 12953575599) (lf 12953575599)) (node (lf 1876131) (lf 1130534360165761072) (lf 1876131) (lf 1876131))) (node (node (lf 15944059559947) (lf 3506557) (lf 15944059559947) (lf 15944059559947)) (node (lf 101166882275492) (lf 8265060158517142978576) (lf 101166882275492) (lf 101166882275492)) (node (lf 48933703852101) (lf 16845471756) (lf 48933703852101) (lf 48933703852101)) (node (lf 15906726093) (lf 1130534362850115672) (lf 15906726093) (lf 15906726093))) (node (node (lf 26939175837705) (lf 734173611149213724) (lf 26939175837705) (lf 26939175837705)) (node (lf 11879686289) (lf 7895918118056491204636) (lf 11879686289) (lf 11879686289)) (node (lf 53331750363153) (lf 1130511268542185492) (lf 53331750363153) (lf 53331750363153)) (node (lf 17249001689) (lf 91268994875406) (lf 17249001689) (lf 17249001689))) (node (node (lf 84023517546404981246148614) (lf 112161730093132) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 9076653869361651826838) (lf 7379562407478526738462) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1777817) (lf 16846323828) (lf 1777817) (lf 1777817)) (node (lf 3490077) (lf 11140923430) (lf 3490077) (lf 3490077)))) (node (node (node (lf 11208302727) (lf 3408225) (lf 972885278631592004) (lf 11208302727)) (node (lf 1335331) (lf 6641530507245635469328) (lf 1335331) (lf 1335331)) (node (lf 1153027620231151792) (lf 8265042165009354391606) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 7315693605) (lf 1130538758749208632) (lf 7315693605) (lf 7315693605))) (node (node (lf 112709673787525) (lf 94567664214032) (lf 112709673787525) (lf 112709673787525)) (node (lf 130304007577765) (lf 7084261376612771282968) (lf 130304007577765) (lf 130304007577765)) (node (lf 118760746303684) (lf 137998105378828) (lf 118760746303684) (lf 118760746303684)) (node (lf 1958063) (lf 81372987424776) (lf 1958063) (lf 1958063))) (node (node (lf 96766755192968) (lf 900805692213452828) (lf 96766755192968) (lf 96766755192968)) (node (lf 16308953267) (lf 8264925057125391384604) (lf 16308953267) (lf 16308953267)) (node (lf 14564237461) (lf 1130493676490096662) (lf 14564237461) (lf 14564237461)) (node (lf 208914994790460) (lf 1153018271159943182) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 118209782145159) (lf 918829992434565166) (lf 118209782145159) (lf 118209782145159)) (node (lf 1515703) (lf 1008901985586118702) (lf 1515703) (lf 1515703)) (node (lf 2056403) (lf 972867689868099620) (lf 2056403) (lf 2056403)) (node (lf 3260711) (lf 107764488110136) (lf 3260711) (lf 3260711)))))) (node (node (node (node (node (lf 90117) (lf 3326251) (lf 134152767569976) (lf 90117)) (node (lf 7896026205551489900678) (lf 1008913530592428078) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12416622745) (lf 963869287847215156) (lf 12416622745) (lf 12416622745)) (node (lf 1843421) (lf 1130533259848810532) (lf 1843421) (lf 1843421))) (node (node (lf 11208417415) (lf 3539297) (lf 11208417415) (lf 11208417415)) (node (lf 1351843) (lf 7895909104260166680592) (lf 1351843) (lf 1351843)) (node (lf 614467) (lf 7896107289032050409536) (lf 614467) (lf 614467)) (node (lf 15906676933) (lf 972885282054144068) (lf 15906676933) (lf 15906676933))) (node (node (lf 112710479093893) (lf 878300893047848976) (lf 112710479093893) (lf 112710479093893)) (node (lf 8707709976289488486564) (lf 783720903363379224) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1663051) (lf 1098963530625744908) (lf 1663051) (lf 1663051)) (node (lf 17248919729) (lf 96766150443016) (lf 17248919729) (lf 17248919729))) (node (node (lf 5570207763) (lf 963856087935901724) (lf 5570207763) (lf 5570207763)) (node (lf 64325255864371) (lf 7896017197248293535772) (lf 64325255864371) (lf 64325255864371)) (node (lf 1098999269854691524) (lf 1130504671606538262) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 25636552798) (lf 91269397528596) (lf 25636552798) (lf 25636552798)))) (node (node (node (lf 1204359) (lf 3359035) (lf 15838576720) (lf 1204359)) (node (lf 10330573028832560988168) (lf 864791194952532022) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 2056381) (lf 1008923975818674262) (lf 2056381) (lf 2056381)) (node (lf 1826975) (lf 972868789379727398) (lf 1826975) (lf 1826975))) (node (node (lf 10268778631) (lf 3260781) (lf 10268778631) (lf 10268778631)) (node (lf 8412526040113556504708) (lf 918828891647868944) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15369609413) (lf 16845438984) (lf 15369609413) (lf 15369609413)) (node (lf 6912794663) (lf 1130522267014070342) (lf 6912794663) (lf 6912794663))) (node (node (lf 25840603750407) (lf 94568939978776) (lf 25840603750407) (lf 25840603750407)) (node (lf 11142328842871013457958) (lf 7084360455804573614104) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 112713566560397) (lf 1130511268139532302) (lf 112713566560397) (lf 112713566560397)) (node (lf 2007157) (lf 7969876220142187741192) (lf 2007157) (lf 2007157))) (node (node (lf 99516071190675) (lf 900806791724818462) (lf 99516071190675) (lf 99516071190675)) (node (lf 9002857885867424759972) (lf 8265105201110486532124) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 103367511432038389123694614) (lf 11006148635) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3350935) (lf 108861718052886) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630618117) (lf 3211591) (lf 135255903092846) (lf 4630618117)) (node (lf 237595) (lf 1008913531800387648) (lf 237595) (lf 237595)) (node (lf 4094074909) (lf 7527172397661583638574) (lf 4094074909) (lf 4094074909)) (node (lf 827459) (lf 891809493645049904) (lf 827459) (lf 827459))) (node (node (lf 2885787659) (lf 3211639) (lf 2885787659) (lf 2885787659)) (node (lf 11879637157) (lf 7379517363785671557136) (lf 11879637157) (lf 11879637157)) (node (lf 1646665) (lf 1062934733338279944) (lf 1646665) (lf 1646665)) (node (lf 7315742763) (lf 129752774836304) (lf 7315742763) (lf 7315742763))) (node (node (lf 10671480967) (lf 900809545872900120) (lf 10671480967) (lf 10671480967)) (node (lf 11879702701) (lf 8265042148516679974936) (lf 11879702701) (lf 11879702701)) (node (lf 16040648847) (lf 140747891392526) (lf 16040648847) (lf 16040648847)) (node (lf 13798700558169410289718) (lf 108861046964236) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 1237015) (lf 100067102187574) (lf 1237015) (lf 1237015)) (node (lf 11437512781245968695318) (lf 6715425577628246376478) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 1549287205854838808) (lf 2056272) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 3211543) (lf 118758262374436) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1543577607) (lf 3359063) (lf 1153056756349190192) (lf 1543577607)) (node (lf 8117414155484147122316) (lf 6420151563962208682000) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 864796144030826654) (lf 7896107282434980642868) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1925315) (lf 882806692436803640) (lf 1925315) (lf 1925315))) (node (node (lf 42333143932933) (lf 3441023) (lf 42333143932933) (lf 42333143932933)) (node (lf 1400875) (lf 6641530511643681980440) (lf 1400875) (lf 1400875)) (node (lf 57729259970569) (lf 792718755963994124) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906480301) (lf 138004682096744) (lf 15906480301) (lf 15906480301))) (node (node (lf 10035389073414974177288) (lf 783715955829489692) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 12953460881) (lf 864785696924631068) (lf 12953460881) (lf 12953460881)) (node (lf 1761491) (lf 1130522263658627092) (lf 1761491) (lf 1761491)) (node (lf 16443449529) (lf 9530114062) (lf 16443449529) (lf 16443449529))) (node (node (lf 100615985504407) (lf 123156846370912) (lf 100615985504407) (lf 100615985504407)) (node (lf 35737953558553) (lf 7896107270340352737310) (lf 35737953558553) (lf 35737953558553)) (node (lf 1558297153620230170) (lf 2097403) (lf 1558297153620230170) (lf 1558297153620230170)) (node (lf 3473695) (lf 101166881374256) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 286727) (lf 3211569) (lf 13153992772) (lf 286727)) (node (lf 31337759301653) (lf 878307492533633076) (lf 31337759301653) (lf 31337759301653)) (node (lf 1581241) (lf 918834391085056054) (lf 1581241) (lf 1581241)) (node (lf 1810589) (lf 1130537657895387172) (lf 1810589) (lf 1810589))) (node (node (lf 40133315338247) (lf 3260771) (lf 40133315338247) (lf 40133315338247)) (node (lf 1351717) (lf 6641539514444890226704) (lf 1351717) (lf 1351717)) (node (lf 1663171) (lf 8265105220901695832128) (lf 1663171) (lf 1663171)) (node (lf 15369543845) (lf 1062957274601717828) (lf 15369543845) (lf 15369543845))) (node (node (lf 7526974222789667537028) (lf 900799095143686160) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 8707709976289488437388) (lf 900814493675225112) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 13758980235) (lf 698140415144149006) (lf 13758980235) (lf 13758980235)) (node (lf 140753462198448) (lf 9127460872) (lf 140753462198448) (lf 140753462198448))) (node (node (lf 14161191059) (lf 1008892084880957468) (lf 14161191059) (lf 14161191059)) (node (lf 64325255864341) (lf 7527091322972686172188) (lf 64325255864341) (lf 64325255864341)) (node (lf 1098999269451923604) (lf 1130512368188047382) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 2105537) (lf 108861583835156) (lf 2105537) (lf 2105537)))) (node (node (node (lf 1335435) (lf 3375425) (lf 2097232) (lf 1335435)) (node (lf 119307280507029) (lf 1008913531129298998) (lf 119307280507029) (lf 119307280507029)) (node (lf 2056383) (lf 7527082325669036064814) (lf 2056383) (lf 2056383)) (node (lf 193520556818520) (lf 1062940781927301158) (lf 193520556818520) (lf 193520556818520))) (node (node (lf 9731907717) (lf 3244399) (lf 9731907717) (lf 9731907717)) (node (lf 10846928735012479320070) (lf 6715398548333900709904) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1630279) (lf 1130494775062216712) (lf 1630279) (lf 1630279)) (node (lf 16577781959) (lf 1130533262130511942) (lf 16577781959) (lf 16577781959))) (node (node (lf 96216999387275) (lf 878297595049787416) (lf 96216999387275) (lf 96216999387275)) (node (lf 105015105872015) (lf 8264952076524132401176) (lf 105015105872015) (lf 105015105872015)) (node (lf 130306960629901) (lf 137998239399950) (lf 130306960629901) (lf 130306960629901)) (node (lf 2007283) (lf 891787499989942280) (lf 2007283) (lf 2007283))) (node (node (lf 12147925139) (lf 963857187447529502) (lf 12147925139) (lf 12147925139)) (node (lf 9002857885867424645268) (lf 864785697058848798) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 135804116066455) (lf 16845684774) (lf 135804116066455) (lf 135804116066455)) (node (lf 3178761) (lf 7305658333195195957270) (lf 3178761) (lf 3178761)))) (node (node (node (lf 9463472261) (lf 3342663) (lf 1153018272636338212) (lf 9463472261)) (node (lf 1302683) (lf 963880277192015939) (lf 1302683) (lf 1302683)) (node (lf 12953559213) (lf 8265060175009817395246) (lf 12953559213) (lf 12953559213)) (node (lf 876611) (lf 972874286937866288) (lf 876611) (lf 876611))) (node (node (lf 9597722763) (lf 3449251) (lf 9597722763) (lf 9597722763)) (node (lf 11879637129) (lf 7379562399781945344016) (lf 11879637129) (lf 11879637129)) (node (lf 40136939708425) (lf 1107970729612066824) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906726059) (lf 138005084799056) (lf 15906726059) (lf 15906726059))) (node (node (lf 1187857) (lf 918817891968114712) (lf 1187857) (lf 1187857)) (node (lf 12953460911) (lf 774706007795548188) (lf 12953460911) (lf 12953460911)) (node (lf 130855441318030) (lf 738675560972320788) (lf 130855441318030) (lf 130855441318030)) (node (lf 16577781943) (lf 134149814779916) (lf 16577781943) (lf 16577781943))) (node (node (lf 47830836387863) (lf 105564659540032) (lf 47830836387863) (lf 47830836387863)) (node (lf 105015642742935) (lf 7896017198347805163550) (lf 105015642742935) (lf 105015642742935)) (node (lf 15101272279) (lf 1269864) (lf 15101272279) (lf 15101272279)) (node (lf 3375385) (lf 17181212708) (lf 3375385) (lf 3375385)))) (node (node (node (lf 2617368583) (lf 3277145) (lf 1153030368606601272) (lf 2617368583)) (node (lf 1288081172555055118) (lf 7379382255796850196496) (lf 1288081172555055118) (lf 1288081172555055118)) (node (lf 175926223011896) (lf 8265105214304626065460) (lf 175926223011896) (lf 175926223011896)) (node (lf 1876069) (lf 101165472284728) (lf 1876069) (lf 1876069))) (node (node (lf 95117487743115) (lf 109962102112323) (lf 95117487743115) (lf 95117487743115)) (node (lf 15772000427) (lf 7526974227183351070744) (lf 15772000427) (lf 15772000427)) (node (lf 57730333745161) (lf 891797947766325260) (lf 57730333745161) (lf 57730333745161)) (node (lf 7449960495) (lf 1130534364192292972) (lf 7449960495) (lf 7449960495))) (node (node (lf 79724190736521) (lf 819744752848519196) (lf 79724190736521) (lf 79724190736521)) (node (lf 1466419) (lf 1008900885000749084) (lf 1466419) (lf 1466419)) (node (lf 14430134419) (lf 1130534358286712852) (lf 14430134419) (lf 14430134419)) (node (lf 1153056760913395896) (lf 130851414065166) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 118209782161559) (lf 810743601377476654) (lf 118209782161559) (lf 118209782161559)) (node (lf 12416639157) (lf 8265105202209998159902) (lf 12416639157) (lf 12416639157)) (node (lf 2056413) (lf 1130500274499485732) (lf 2056413) (lf 2056413)) (node (lf 3195173) (lf 118759067680816) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 548883) (lf 3391797) (lf 17181474884) (lf 548883)) (node (lf 48932092846103) (lf 918833285130780707) (lf 48932092846103) (lf 48932092846103)) (node (lf 499739) (lf 918839888643194944) (lf 499739) (lf 499739)) (node (lf 794719) (lf 1130500274633703462) (lf 794719) (lf 794719))) (node (node (lf 79791760533807327459983364) (lf 3211625) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 12148121765) (lf 7526983229984559317008) (lf 12148121765) (lf 12148121765)) (node (lf 97926681079912863791333380) (lf 698134917183275016) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7986815079) (lf 1098986071620747332) (lf 7986815079) (lf 7986815079))) (node (node (lf 7527046286980976582788) (lf 963849490866397200) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 61026184060971) (lf 6641611576436974796824) (lf 61026184060971) (lf 61026184060971)) (node (lf 59928820162635) (lf 738675560569667598) (lf 59928820162635) (lf 59928820162635)) (node (lf 7852679219) (lf 135249057988616) (lf 7852679219) (lf 7852679219))) (node (node (lf 1220629) (lf 107213927727134) (lf 1220629) (lf 1220629)) (node (lf 93091568025198314593222676) (lf 7527136358968959959068) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 48934106587159) (lf 1130522263792844822) (lf 48934106587159) (lf 48934106587159)) (node (lf 3195139) (lf 134150351650836) (lf 3195139) (lf 3195139)))) (node (node (node (lf 7158066364012550996100) (lf 3506497) (lf 134154915053656) (lf 7158066364012550996100)) (node (lf 119309428007061) (lf 918839888039215168) (lf 119309428007061) (lf 119309428007061)) (node (lf 1400987) (lf 7379517380278345973806) (lf 1400987) (lf 1400987)) (node (lf 141302345474265) (lf 1098969578946330662) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 13490004101) (lf 3482023) (lf 13490004101) (lf 13490004101)) (node (lf 12282355879) (lf 8264925050528321617936) (lf 12282355879) (lf 12282355879)) (node (lf 14430052551) (lf 882790748243132424) (lf 14430052551) (lf 14430052551)) (node (lf 1621353597059760200) (lf 1130537660177088582) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 9731956871) (lf 819738698689306648) (lf 9731956871) (lf 9731956871)) (node (lf 8781442908838841073806) (lf 7896026202248525037592) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1062970472097464460) (lf 137998239596558) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 2007221) (lf 78074720927756) (lf 2007221) (lf 2007221))) (node (node (lf 99516071190661) (lf 1008893184392585246) (lf 99516071190661) (lf 99516071190661)) (node (lf 31339772698647) (lf 1008900885134966814) (lf 31339772698647) (lf 31339772698647)) (node (lf 9076770979996205891734) (lf 13153894427) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3195149) (lf 140747555340310) (lf 3195149) (lf 3195149)))) (node (node (node (lf 10000375941) (lf 3293515) (lf 828753596270444582) (lf 10000375941)) (node (lf 1279038238836817932) (lf 963882476215304259) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12684992669) (lf 7527091336166825705524) (lf 12684992669) (lf 12684992669)) (node (lf 1892581) (lf 1062946279485440048) (lf 1892581) (lf 1892581))) (node (node (lf 13624270987) (lf 3391869) (lf 13624270987) (lf 13624270987)) (node (lf 12416491657) (lf 7896107262643771342864) (lf 12416491657) (lf 12416491657)) (node (lf 57730333745223) (lf 1130484879725854732) (lf 57730333745223) (lf 57730333745223)) (node (lf 7315742797) (lf 138003205652568) (lf 7315742797) (lf 7315742797))) (node (node (lf 26939175854089) (lf 1008889885857701912) (lf 26939175854089) (lf 26939175854089)) (node (lf 12953460911) (lf 7084261378811794538524) (lf 12953460911) (lf 12953460911)) (node (lf 53331750395977) (lf 1130500273425743892) (lf 53331750395977) (lf 53331750395977)) (node (lf 17249001717) (lf 81373390077966) (lf 17249001717) (lf 17249001717))) (node (node (lf 47830836371463) (lf 109962706092099) (lf 47830836371463) (lf 47830836371463)) (node (lf 9076653869361651925158) (lf 7527091324072197799966) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1843417) (lf 15973179502) (lf 1843417) (lf 1843417)) (node (lf 3391773) (lf 108862791794726) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4765048839) (lf 3539291) (lf 891820485338775620) (lf 4765048839)) (node (lf 999903581552459926) (lf 5829873768000938803216) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 869299194305118384) (lf 8265006136212335362102) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 7047258149) (lf 1130533261190987832) (lf 7047258149) (lf 7047258149))) (node (node (lf 112711552835723) (lf 878287698908119056) (lf 112711552835723) (lf 112711552835723)) (node (lf 95119232770189) (lf 6420178589958019465240) (lf 95119232770189) (lf 95119232770189)) (node (lf 110514274869385) (lf 972862741059141644) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040943791) (lf 1130538762775740532) (lf 16040943791) (lf 16040943791))) (node (node (lf 79724123619464) (lf 878307490923020316) (lf 79724123619464) (lf 79724123619464)) (node (lf 12148170899) (lf 7379481341585722294300) (lf 12148170899) (lf 12148170899)) (node (lf 14161584277) (lf 10403102742) (lf 14161584277) (lf 14161584277)) (node (lf 2056435) (lf 747675608838094862) (lf 2056435) (lf 2056435))) (node (node (lf 100615985488007) (lf 864786796906020910) (lf 100615985488007) (lf 100615985488007)) (node (lf 106115288719513) (lf 900815594529030190) (lf 106115288719513) (lf 106115288719513)) (node (lf 2056415) (lf 1130511269615927332) (lf 2056415) (lf 2056415)) (node (lf 3162407) (lf 134152230699056) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1204357) (lf 3506487) (lf 135253218738246) (lf 1204357)) (node (lf 48932092846089) (lf 963869282075697204) (lf 48932092846089) (lf 48932092846089)) (node (lf 1564861) (lf 963880282963492936) (lf 1564861) (lf 1564861)) (node (lf 778271) (lf 891803996086911014) (lf 778271) (lf 778271))) (node (node (lf 9740205143287027277828) (lf 3342697) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 15369412773) (lf 810742500590780432) (lf 15369412773) (lf 15369412773)) (node (lf 112713432342661) (lf 698139315229851656) (lf 112713432342661) (lf 112713432342661)) (node (lf 7449927751) (lf 108857020432411) (lf 7449927751) (lf 7449927751))) (node (node (lf 17043571204103) (lf 734172511369134104) (lf 17043571204103) (lf 17043571204103)) (node (lf 61026049810471) (lf 7527055291976643887128) (lf 61026049810471) (lf 61026049810471)) (node (lf 44535388872717) (lf 792718756098211854) (lf 44535388872717) (lf 44535388872717)) (node (lf 16443662515) (lf 828737103596027912) (lf 16443662515) (lf 16443662515))) (node (node (lf 29139004497941) (lf 819741998096760862) (lf 29139004497941) (lf 29139004497941)) (node (lf 103915996881045) (lf 7896107269240841109532) (lf 103915996881045) (lf 103915996881045)) (node (lf 65426781003799) (lf 1071941933532561430) (lf 65426781003799) (lf 65426781003799)) (node (lf 3285391) (lf 738671709728833556) (lf 3285391) (lf 3285391)))) (node (node (node (lf 2483101701) (lf 3227973) (lf 16375513192) (lf 2483101701)) (node (lf 972878684850667668) (lf 963875879145463872) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1548349) (lf 7379562416274619760686) (lf 1548349) (lf 1548349)) (node (lf 140752589652184) (lf 140754334040102) (lf 140752589652184) (lf 140752589652184))) (node (node (lf 13490135177) (lf 3277173) (lf 13490135177) (lf 13490135177)) (node (lf 15503646887) (lf 7527082309176361648144) (lf 15503646887) (lf 15503646887)) (node (lf 118210990497927) (lf 85221278613512) (lf 118210990497927) (lf 118210990497927)) (node (lf 197919140266056) (lf 138003205521488) (lf 197919140266056) (lf 197919140266056))) (node (node (lf 96217938911371) (lf 864774695634100248) (lf 96217938911371) (lf 96217938911371)) (node (lf 1450033) (lf 7896071238244798824472) (lf 1450033) (lf 1450033)) (node (lf 13624729743) (lf 1098963530759962638) (lf 13624729743) (lf 13624729743)) (node (lf 7986896951) (lf 91268860657676) (lf 7986896951) (lf 7986896951))) (node (node (lf 10537312389) (lf 107214062059566) (lf 10537312389) (lf 10537312389)) (node (lf 65424633258007) (lf 7379481342685233922078) (lf 65424633258007) (lf 65424633258007)) (node (lf 53332287348809) (lf 13288824902) (lf 53332287348809) (lf 53332287348809)) (node (lf 3457297) (lf 101166076067876) (lf 3457297) (lf 3457297)))) (node (node (node (lf 13221666949) (lf 3293521) (lf 1153029268558086192) (lf 13221666949)) (node (lf 846763051944411276) (lf 1008923977362178134) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12953575583) (lf 7527136372163099492404) (lf 12953575583) (lf 12953575583)) (node (lf 1925351) (lf 1098975076504469552) (lf 1925351) (lf 1925351))) (node (node (lf 42332338626571) (lf 3539325) (lf 42332338626571) (lf 42332338626571)) (node (lf 96768164659336) (lf 8265105194513416765456) (lf 96768164659336) (lf 96768164659336)) (node (lf 57729796874309) (lf 738675560435449868) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906726061) (lf 1130537661385048152) (lf 15906726061) (lf 15906726061))) (node (node (lf 44531361882121) (lf 711654507528044572) (lf 44531361882121) (lf 44531361882121)) (node (lf 1450157) (lf 8264852999531353325596) (lf 1450157) (lf 1450157)) (node (lf 1513254010118275088) (lf 891797948303196180) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 17249001657) (lf 96766553096206) (lf 17249001657) (lf 17249001657))) (node (node (lf 87421443301523) (lf 112161729380419) (lf 87421443301523) (lf 87421443301523)) (node (lf 9076653868811560468630) (lf 7527136360068471586846) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101272265) (lf 16510050422) (lf 15101272265) (lf 15101272265)) (node (lf 3522845) (lf 130853024677926) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13355786375) (lf 3440993) (lf 972886377069412422) (lf 13355786375)) (node (lf 303139) (lf 6715317483540607893520) (lf 303139) (lf 303139)) (node (lf 1153027620231119024) (lf 7896125297933001785398) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 7852564549) (lf 891820488761327684) (lf 7852564549) (lf 7852564549))) (node (node (lf 95118293082253) (lf 107213927612432) (lf 95118293082253) (lf 95118293082253)) (node (lf 130304007577741) (lf 7379409281792660979736) (lf 130304007577741) (lf 130304007577741)) (node (lf 110514207752328) (lf 1062934733606715404) (lf 110514207752328) (lf 110514207752328)) (node (lf 16040943791) (lf 6124994647185017716744) (lf 16040943791) (lf 16040943791))) (node (node (lf 96766755176584) (lf 900827138327379996) (lf 96766755176584) (lf 96766755176584)) (node (lf 16308920467) (lf 6715425576528734748700) (lf 16308920467) (lf 16308920467)) (node (lf 16443449493) (lf 747682760361295894) (lf 16443449493) (lf 16443449493)) (node (lf 25502318652) (lf 1071934784022380558) (lf 25502318652) (lf 25502318652))) (node (node (lf 6715326495144419672198) (lf 963865988708352046) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12416639129) (lf 819754099771097140) (lf 12416639129) (lf 12416639129)) (node (lf 1728667) (lf 1130522264732368932) (lf 1728667) (lf 1728667)) (node (lf 3309863) (lf 108863999754296) (lf 3309863) (lf 3309863)))))) (node (node (node (node (node (lf 155653) (lf 3359023) (lf 135252279214136) (lf 155653)) (node (lf 7896026205551422750854) (lf 819754099167117364) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1515701) (lf 1008905284121002036) (lf 1515701) (lf 1515701)) (node (lf 15101305037) (lf 1071946881670430756) (lf 15101305037) (lf 15101305037))) (node (node (lf 13355901063) (lf 3162467) (lf 13355901063) (lf 13355901063)) (node (lf 1368227) (lf 8264843985735028801552) (lf 1368227) (lf 1368227)) (node (lf 680003) (lf 8265042170506912530496) (lf 680003) (lf 680003)) (node (lf 15906676901) (lf 1130522266879852612) (lf 15906676901) (lf 15906676901))) (node (node (lf 112711552835717) (lf 819734301515366416) (lf 112711552835717) (lf 112711552835717)) (node (lf 8707655931444491223180) (lf 810742501127651352) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12175328511995280900106) (lf 1130537656284774412) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 17181819116) (lf 101164197019656) (lf 17181819116) (lf 17181819116))) (node (node (lf 3422740499) (lf 963859940924637212) (lf 3422740499) (lf 3422740499)) (node (lf 64324987412501) (lf 8264952078723155656732) (lf 64324987412501) (lf 64324987412501)) (node (lf 990910679371776148) (lf 882790749182656534) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 25636487262) (lf 96766955749396) (lf 25636487262) (lf 25636487262)))) (node (node (node (lf 1335431) (lf 3391803) (lf 15972810832) (lf 1335431)) (node (lf 10330573028832560971784) (lf 864791188510081078) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 1564851) (lf 6715425586424339398702) (lf 1564851) (lf 1564851)) (node (lf 1843297) (lf 1130522264866586662) (lf 1843297) (lf 1843297))) (node (node (lf 110511187370119) (lf 3342701) (lf 110511187370119) (lf 110511187370119)) (node (lf 1368103) (lf 963864887921655824) (lf 1368103) (lf 1368103)) (node (lf 13758931077) (lf 738675560167014408) (lf 13758931077) (lf 13758931077)) (node (lf 16577847527) (lf 108862053875782) (lf 16577847527) (lf 16577847527))) (node (node (lf 81604190059559036492267526) (lf 94568201084952) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 97318524477583) (lf 7379508360984463310872) (lf 97318524477583) (lf 97318524477583)) (node (lf 130306960629957) (lf 891797947900542990) (lf 130306960629957) (lf 130306960629957)) (node (lf 7852679221) (lf 882780300735184904) (lf 7852679221) (lf 7852679221))) (node (node (lf 10268876947) (lf 900809546275553310) (lf 10268876947) (lf 10268876947)) (node (lf 9002857885867424759956) (lf 783720903766032414) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 135804250415303) (lf 11007123492) (lf 135804250415303) (lf 135804250415303)) (node (lf 3449251) (lf 10066984982) (lf 3449251) (lf 3449251)))) (node (node (node (lf 2483200005) (lf 3227975) (lf 135256305746036) (lf 2483200005)) (node (lf 253979) (lf 918844286085726280) (lf 253979) (lf 253979)) (node (lf 499765) (lf 7896107279136445759534) (lf 499765) (lf 499765)) (node (lf 876647) (lf 1130512369932877872) (lf 876647) (lf 876647))) (node (node (lf 5033271307) (lf 3252619) (lf 5033271307) (lf 5033271307)) (node (lf 12416508069) (lf 7527091316375616405520) (lf 12416508069) (lf 12416508069)) (node (lf 44535120453701) (lf 1130533257969762312) (lf 44535120453701) (lf 44535120453701)) (node (lf 7449960523) (lf 138004547862608) (lf 7449960523) (lf 7449960523))) (node (node (lf 11745222791) (lf 900803493190197272) (lf 11745222791) (lf 11745222791)) (node (lf 106114751783085) (lf 7896125281440327368728) (lf 106114751783085) (lf 106114751783085)) (node (lf 16040845455) (lf 1130485979774369812) (lf 16040845455) (lf 16040845455)) (node (lf 16577880279) (lf 9395896332) (lf 16577880279) (lf 16577880279))) (node (node (lf 17044108140563) (lf 107214598930486) (lf 17044108140563) (lf 17044108140563)) (node (lf 101717107859607) (lf 7084360459103108497438) (lf 101717107859607) (lf 101717107859607)) (node (lf 14564384969) (lf 14496235547) (lf 14564384969) (lf 14564384969)) (node (lf 3227927) (lf 11006705700) (lf 3227927) (lf 3227927)))) (node (node (node (lf 2617319431) (lf 3408215) (lf 882806687403638840) (lf 2617319431)) (node (lf 1302559) (lf 6641512492847125954576) (lf 1302559) (lf 1302559)) (node (lf 1581121) (lf 8265042163909842763828) (lf 1581121) (lf 1581121)) (node (lf 1925283) (lf 1130511270958104632) (lf 1925283) (lf 1925283))) (node (node (lf 9887797105876965343236) (lf 3506559) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 10994736874783047434250) (lf 6715317487938654404632) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 57730333810761) (lf 1130504670935449612) (lf 57730333810761) (lf 57730333810761)) (node (lf 130307497500845) (lf 134150821412968) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 10035389090457605750796) (lf 783712101566103580) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 1581233) (lf 900814493943660572) (lf 1581233) (lf 1581233)) (node (lf 1990867) (lf 85222084116500) (lf 1990867) (lf 1990867)) (node (lf 17248755897) (lf 118756785979406) (lf 17248755897) (lf 17248755897))) (node (node (lf 118208171548823) (lf 123156845822019) (lf 118208171548823) (lf 118208171548823)) (node (lf 35737953542169) (lf 8265042151815214858270) (lf 35737953542169) (lf 35737953542169)) (node (lf 1827037) (lf 747687708499165220) (lf 1827037) (lf 1827037)) (node (lf 3490079) (lf 107763951239216) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 548871) (lf 3244337) (lf 118760409858116) (lf 548871)) (node (lf 48929945346069) (lf 900818892459933748) (lf 48929945346069) (lf 48929945346069)) (node (lf 12953526425) (lf 963870387358842934) (lf 12953526425) (lf 12953526425)) (node (lf 14832738461) (lf 1107975678689460260) (lf 14832738461) (lf 14832738461))) (node (node (lf 13745036271621) (lf 3309923) (lf 13745036271621) (lf 13745036271621)) (node (lf 1315106070263537698) (lf 6715326490739862650896) (lf 1315106070263537698) (lf 1315106070263537698)) (node (lf 1728707) (lf 8265060189303468556360) (lf 1728707) (lf 1728707)) (node (lf 1099008066820014244) (lf 1130533261996294212) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 7527046280383705464964) (lf 900827137522073616) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1433647) (lf 918828892184739864) (lf 1433647) (lf 1433647)) (node (lf 1925323) (lf 1130485979371716622) (lf 1925323) (lf 1925323)) (node (lf 17181819056) (lf 118756383326216) (lf 17181819056) (lf 17181819056))) (node (node (lf 12013723795) (lf 1008913529384468508) (lf 12013723795) (lf 12013723795)) (node (lf 64324987297813) (lf 7896026204447548293148) (lf 64324987297813) (lf 64324987297813)) (node (lf 1098999269854576788) (lf 85222218137622) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 17248821441) (lf 9932767252) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 1597579) (lf 3408193) (lf 14496366680) (lf 1597579)) (node (lf 101715094462601) (lf 900825489529700416) (lf 101715094462601) (lf 101715094462601)) (node (lf 1466539) (lf 7896017207143898185774) (lf 1466539) (lf 1466539)) (node (lf 193520556818512) (lf 1130533259983028262) (lf 193520556818512) (lf 193520556818512))) (node (node (lf 110510650499205) (lf 3260783) (lf 110510650499205) (lf 110510650499205)) (node (lf 10847144912193109418018) (lf 7084333429808762830864) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 12027736550504451858498) (lf 1130500272620437512) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 16577781927) (lf 1071965573368102982) (lf 16577781927) (lf 16577781927))) (node (node (lf 9731956875) (lf 810737553325326360) (lf 9731956875) (lf 9731956875)) (node (lf 131403384938639) (lf 7084369463003828371480) (lf 131403384938639) (lf 131403384938639)) (node (lf 1062970472097464516) (lf 972862741193359374) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16443662517) (lf 972852292208951304) (lf 16443662517) (lf 16443662517))) (node (node (lf 86321931657349) (lf 963859941058854942) (lf 86321931657349) (lf 86321931657349)) (node (lf 1499191) (lf 900814494077878302) (lf 1499191) (lf 1499191)) (node (lf 9076798002144061571270) (lf 11812429872) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3211529) (lf 1153018271696814102) (lf 3211529) (lf 3211529)))) (node (node (node (lf 10000343173) (lf 3457353) (lf 1153022670682914852) (lf 10000343173)) (node (lf 1269907) (lf 963880284506996808) (lf 1269907) (lf 1269907)) (node (lf 12953559197) (lf 8265105211006091182126) (lf 12953559197) (lf 12953559197)) (node (lf 942147) (lf 1130522265537675312) (lf 942147) (lf 942147))) (node (node (lf 11476770955) (lf 3187075) (lf 11476770955) (lf 11476770955)) (node (lf 12416508041) (lf 7527136352371890192400) (lf 12416508041) (lf 12416508041)) (node (lf 48933703852103) (lf 1130538755527983112) (lf 48933703852103) (lf 48933703852103)) (node (lf 16040943787) (lf 138005219033168) (lf 16040943787) (lf 16040943787))) (node (node (lf 9346855575561) (lf 963859940656201752) (lf 9346855575561) (lf 9346855575561)) (node (lf 11879702673) (lf 6420178592157042720796) (lf 11879702673) (lf 11879702673)) (node (lf 130856783528078) (lf 1130493676355878932) (lf 130856783528078) (lf 130856783528078)) (node (lf 16577650871) (lf 135249326424076) (lf 16577650871) (lf 16577650871))) (node (node (lf 47832447000599) (lf 107215270019136) (lf 47832447000599) (lf 47832447000599)) (node (lf 135802505322663) (lf 8264952079822667284510) (lf 135802505322663) (lf 135802505322663)) (node (lf 14564384969) (lf 2056296) (lf 14564384969) (lf 14564384969)) (node (lf 3408153) (lf 96768163708966) (lf 3408153) (lf 3408153)))) (node (node (node (lf 4764852231) (lf 3359067) (lf 101162049732664) (lf 4764852231)) (node (lf 105014031999119) (lf 7526956208386795044880) (lf 105014031999119) (lf 105014031999119)) (node (lf 175926223011888) (lf 7379562420672666271798) (lf 175926223011888) (lf 175926223011888)) (node (lf 7315726437) (lf 138001057972280) (lf 7315726437) (lf 7315726437))) (node (node (lf 112709673787531) (lf 684626312694005776) (lf 112709673787531) (lf 112709673787531)) (node (lf 11745452171) (lf 7895909108658213191704) (lf 11745452171) (lf 11745452171)) (node (lf 99135164195684672269221896) (lf 1130512367516958732) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7449927727) (lf 1130537662727225452) (lf 7449927727) (lf 7449927727))) (node (node (lf 97316511015053) (lf 819740898585133084) (lf 97316511015053) (lf 97316511015053)) (node (lf 3691421747) (lf 6641611578635998052380) (lf 3691421747) (lf 3691421747)) (node (lf 16309182611) (lf 1130537656821645332) (lf 16309182611) (lf 16309182611)) (node (lf 135256306548920) (lf 134149948997646) (lf 135256306548920) (lf 135256306548920))) (node (node (lf 100615985488019) (lf 878300895061114926) (lf 100615985488019) (lf 100615985488019)) (node (lf 101717107974297) (lf 810743601981456430) (lf 101717107974297) (lf 101717107974297)) (node (lf 1810587) (lf 828752501791981604) (lf 1810587) (lf 1810587)) (node (lf 3227941) (lf 11812012080) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424565) (lf 13288210502) (lf 77978150488493595035746308)) (node (lf 31337759285257) (lf 918833290969448500) (lf 31337759285257) (lf 31337759285257)) (node (lf 417835) (lf 963875884916981824) (lf 417835) (lf 417835)) (node (lf 6510338079) (lf 1130504672680280102) (lf 6510338079) (lf 6510338079))) (node (node (lf 9740205138888510980100) (lf 3228009) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11611185285) (lf 7895918111459421437968) (lf 11611185285) (lf 11611185285)) (node (lf 11953940559313576148996) (lf 1130480481410842632) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7047274567) (lf 1130537660042870852) (lf 7047274567) (lf 7047274567))) (node (node (lf 1171471) (lf 1008885487810928656) (lf 1171471) (lf 1171471)) (node (lf 26941189316623) (lf 6715398552731947221016) (lf 26941189316623) (lf 26941189316623)) (node (lf 44535388921869) (lf 1130493675953225742) (lf 44535388921869) (lf 44535388921869)) (node (lf 7986896979) (lf 17180983304) (lf 7986896979) (lf 7986896979))) (node (node (lf 15944596496403) (lf 783715955963707422) (lf 15944596496403) (lf 15944596496403)) (node (lf 99517816152213) (lf 7896071240443822080028) (lf 99517816152213) (lf 99517816152213)) (node (lf 65426915254343) (lf 85222218334230) (lf 65426915254343) (lf 65426915254343)) (node (lf 3219847) (lf 135249863294996) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1089541) (lf 3522881) (lf 135254426697816) (lf 1089541)) (node (lf 119309428007049) (lf 918839882200670272) (lf 119309428007049) (lf 119309428007049)) (node (lf 2056363) (lf 7527091332868290822190) (lf 2056363) (lf 2056363)) (node (lf 123709958095064) (lf 1130537658029604902) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 10268844169) (lf 3178869) (lf 10268844169) (lf 10268844169)) (node (lf 11745419399) (lf 6715425569931664982032) (lf 11745419399) (lf 11745419399)) (node (lf 15503794375) (lf 1130511267736879112) (lf 15503794375) (lf 15503794375)) (node (lf 197919140266084) (lf 1130538759688732742) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 96217938927759) (lf 819744752580083736) (lf 96217938927759) (lf 96217938927759)) (node (lf 8781505959783715651726) (lf 8264961083723387158552) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 8707854107422429315212) (lf 1130533258372415502) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16443547829) (lf 81373255860236) (lf 16443547829) (lf 16443547829))) (node (node (lf 10268876933) (lf 1008913529518686238) (lf 10268876933) (lf 10268876933)) (node (lf 65424767508519) (lf 6641611579735509680158) (lf 65424767508519) (lf 65424767508519)) (node (lf 9076798002144061472918) (lf 13154607172) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3244301) (lf 140747555536918) (lf 3244301) (lf 3244301)))) (node (node (node (lf 11074117765) (lf 3391821) (lf 1071947978161913894) (lf 11074117765)) (node (lf 1279055281468424212) (lf 1008918473160097859) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 864795044384964764) (lf 7896026217641687826484) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 1925349) (lf 1130533260654116912) (lf 1925349) (lf 1925349))) (node (node (lf 7453250302387237781643) (lf 3416479) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12416589961) (lf 8265042144118633463824) (lf 12416589961) (lf 12416589961)) (node (lf 48933166964745) (lf 698140415009931276) (lf 48933166964745) (lf 48933166964745)) (node (lf 7315693645) (lf 1130533263338471512) (lf 7315693645) (lf 7315693645))) (node (node (lf 44531361898505) (lf 1008913529116033048) (lf 44531361898505) (lf 44531361898505)) (node (lf 11879702673) (lf 7379409283991684235292) (lf 11879702673) (lf 11879702673)) (node (lf 44535388905489) (lf 1130504671472320532) (lf 44535388905489) (lf 44535388905489)) (node (lf 16577896665) (lf 82472901722126) (lf 16577896665) (lf 16577896665))) (node (node (lf 47832447049751) (lf 109964250415176) (lf 47832447049751) (lf 47832447049751)) (node (lf 9076653869361651925142) (lf 7896026205547059920926) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1777865) (lf 16846274670) (lf 1777865) (lf 1777865)) (node (lf 3440925) (lf 11140726822) (lf 3440925) (lf 3440925)))) (node (node (node (lf 9597689991) (lf 3318163) (lf 972885277557784644) (lf 9597689991)) (node (lf 999903581552459918) (lf 774704907478597648) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 9445602264933595545776) (lf 7527172402059630149686) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 7852630117) (lf 1130534360702631992) (lf 7852630117) (lf 7852630117))) (node (node (lf 86321394720901) (lf 711647910458277904) (lf 86321394720901) (lf 86321394720901)) (node (lf 130303739125925) (lf 6641539518842936737816) (lf 130303739125925) (lf 130303739125925)) (node (lf 119310502125705) (lf 1130522263121756172) (lf 119310502125705) (lf 119310502125705)) (node (lf 1958119) (lf 76974940848136) (lf 1958119) (lf 1958119))) (node (node (lf 792713258540826760) (lf 900805692213190684) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 16308936883) (lf 7527055294175667142684) (lf 16308936883) (lf 16308936883)) (node (lf 14832836805) (lf 16845553686) (lf 14832836805) (lf 14832836805)) (node (lf 2056427) (lf 1153012773601722382) (lf 2056427) (lf 2056427))) (node (node (lf 118208171532423) (lf 900815587817930787) (lf 118208171532423) (lf 118208171532423)) (node (lf 12953526455) (lf 918829993038544942) (lf 12953526455) (lf 12953526455)) (node (lf 1826971) (lf 891802896575283236) (lf 1826971) (lf 1826971)) (node (lf 3211559) (lf 135251742343216) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1335429) (lf 3178809) (lf 17181491270) (lf 1335429)) (node (lf 10330428896601853558792) (lf 1008905283517022260) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1548467) (lf 1008916279237279816) (lf 1548467) (lf 1548467)) (node (lf 1843423) (lf 1130512369261789222) (lf 1843423) (lf 1843423))) (node (node (lf 84122371432583) (lf 3178861) (lf 84122371432583) (lf 84122371432583)) (node (lf 15369281669) (lf 819749699845537808) (lf 15369281669) (lf 15369281669)) (node (lf 15369576645) (lf 1130484879457419272) (lf 15369576645) (lf 15369576645)) (node (lf 7449927719) (lf 108862053679174) (lf 7449927719) (lf 7449927719))) (node (node (lf 25839664226311) (lf 702645109250031640) (lf 25839664226311) (lf 25839664226311)) (node (lf 61026049810447) (lf 7895990173451506008088) (lf 61026049810447) (lf 61026049810447)) (node (lf 59928820162573) (lf 1130500273023090702) (lf 59928820162573) (lf 59928820162573)) (node (lf 16577880275) (lf 828737105206640648) (lf 16577880275) (lf 16577880275))) (node (node (lf 29139004465157) (lf 864780749256523806) (lf 29139004465157) (lf 29139004465157)) (node (lf 134702859460757) (lf 8265042150715703230492) (lf 134702859460757) (lf 134702859460757)) (node (lf 65426780905495) (lf 1130534358420930582) (lf 65426780905495) (lf 65426780905495)) (node (lf 3293443) (lf 828743700665794580) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4630585349) (lf 3293509) (lf 16509747304) (lf 4630585349)) (node (lf 7969822186296669536392) (lf 963877535526600768) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 4362575925) (lf 7527136368864564609070) (lf 4362575925) (lf 4362575925)) (node (lf 843877) (lf 1130504673351368752) (lf 843877) (lf 843877))) (node (node (lf 7379382255801213173892) (lf 3309941) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 100617059360903) (lf 7896017190651223769104) (lf 100617059360903) (lf 100617059360903)) (node (lf 15503909063) (lf 137997836746760) (lf 15503909063) (lf 15503909063)) (node (lf 197919140249672) (lf 6979977243) (lf 197919140249672) (lf 197919140249672))) (node (node (lf 10671480971) (lf 864780748853870616) (lf 10671480971) (lf 10671480971)) (node (lf 35737416622097) (lf 8265006119719660945432) (lf 35737416622097) (lf 35737416622097)) (node (lf 16040681615) (lf 1130537656418992142) (lf 16040681615) (lf 16040681615)) (node (lf 7986798679) (lf 96766418878476) (lf 7986798679) (lf 7986798679))) (node (node (lf 12147990677) (lf 98967589650467) (lf 12147990677) (lf 12147990677)) (node (lf 65424633159703) (lf 7527055295275178770462) (lf 65424633159703) (lf 65424633159703)) (node (lf 53332287348761) (lf 16845946950) (lf 53332287348761) (lf 53332287348761)) (node (lf 3522833) (lf 107763145932836) (lf 3522833) (lf 3522833)))) (node (node (node (lf 13221798021) (lf 3342673) (lf 1071953475720052784) (lf 13221798021)) (node (lf 990878240020267148) (lf 5756068777307456864272) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12819292335) (lf 7896071253637961613364) (lf 12819292335) (lf 12819292335)) (node (lf 1990887) (lf 1130537658700693552) (lf 1990887) (lf 1990887))) (node (node (lf 42333143932939) (lf 3359103) (lf 42333143932939) (lf 42333143932939)) (node (lf 101166211170440) (lf 5829873772398985314328) (lf 101166211170440) (lf 101166211170440)) (node (lf 44535120437257) (lf 1130493675819008012) (lf 44535120437257) (lf 44535120437257)) (node (lf 130307900154029) (lf 1130538760896692312) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 44533509398541) (lf 878288799225069596) (lf 44533509398541) (lf 44533509398541)) (node (lf 106114751766673) (lf 783720903631814684) (lf 106114751766673) (lf 106114751766673)) (node (lf 1513262256791060496) (lf 1130512368053829652) (lf 1513262256791060496) (lf 1513262256791060496)) (node (lf 16577667257) (lf 101164599672846) (lf 16577667257) (lf 16577667257))) (node (node (lf 100615582834835) (lf 112163273670732) (lf 100615582834835) (lf 100615582834835)) (node (lf 1515577) (lf 7896071241543333707806) (lf 1515577) (lf 1515577)) (node (lf 15101272217) (lf 16846340214) (lf 15101272217) (lf 15101272217)) (node (lf 3359007) (lf 134151559610406) (lf 3359007) (lf 3359007)))) (node (node (node (lf 10134610055) (lf 3473761) (lf 108858631127110) (lf 10134610055)) (node (lf 319523) (lf 7084252365015470014480) (lf 319523) (lf 319523)) (node (lf 1153027620096901296) (lf 8265060179407863906358) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 7852564517) (lf 1130512371275055172) (lf 7852564517) (lf 7852564517))) (node (node (lf 112710479126669) (lf 783715955024183312) (lf 112710479126669) (lf 112710479126669)) (node (lf 103915460010125) (lf 7526983234382605828120) (lf 103915460010125) (lf 103915460010125)) (node (lf 972888033719779464) (lf 1130533258238197772) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 17248936173) (lf 7305586267904576503816) (lf 17248936173) (lf 17248936173))) (node (node (lf 1204243) (lf 918820090991108124) (lf 1204243) (lf 1204243)) (node (lf 8929043885775664726162) (lf 7084360458003596869660) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16443482309) (lf 1130494776001740822) (lf 16443482309) (lf 16443482309)) (node (lf 25502253116) (lf 1153052356020912142) (lf 25502253116) (lf 25502253116))) (node (node (lf 7895918115861830975622) (lf 1008901980485435427) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12953526453) (lf 864790096044884020) (lf 12953526453) (lf 12953526453)) (node (lf 2056395) (lf 90170356203556) (lf 2056395) (lf 2056395)) (node (lf 3326247) (lf 12348686392) (lf 3326247) (lf 3326247)))))) (node (node (node (node (node (lf 548869) (lf 3457327) (lf 17181376568) (lf 548869)) (node (lf 1253401) (lf 878301994975412276) (lf 1253401) (lf 1253401)) (node (lf 12416622745) (lf 864791195556511798) (lf 12416622745) (lf 12416622745)) (node (lf 15101304989) (lf 1130534359360454692) (lf 15101304989) (lf 15101304989))) (node (node (lf 13356032135) (lf 3195235) (lf 13356032135) (lf 13356032135)) (node (lf 1400995) (lf 774706006990241808) (lf 1400995) (lf 1400995)) (node (lf 1614019) (lf 7896125303430559924288) (lf 1614019) (lf 1614019)) (node (lf 16443547845) (lf 107762542248004) (lf 16443547845) (lf 16443547845))) (node (node (lf 112711552966797) (lf 864780748316999696) (lf 112711552966797) (lf 112711552966797)) (node (lf 8707709976289488486540) (lf 819749700382408728) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1679563) (lf 1107970729880502284) (lf 1679563) (lf 1679563)) (node (lf 140753462198448) (lf 107761266884616) (lf 140753462198448) (lf 140753462198448))) (node (node (lf 10134659219) (lf 963856087936163868) (lf 10134659219) (lf 10134659219)) (node (lf 31339638464533) (lf 7084369465202851627036) (lf 31339638464533) (lf 31339638464533)) (node (lf 1098999269854691476) (lf 1130511268676403222) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 210014640652382) (lf 101165002326036) (lf 210014640652382) (lf 210014640652382)))) (node (node (node (lf 1597575) (lf 3522875) (lf 16375513168) (lf 1597575)) (node (lf 84122774184073) (lf 900819991971561526) (lf 84122774184073) (lf 84122774184073)) (node (lf 1564843) (lf 7084360467899201519662) (lf 1564843) (lf 1564843)) (node (lf 1585320401457315920) (lf 91269867831334) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 13490004103) (lf 3162479) (lf 13490004103) (lf 13490004103)) (node (lf 30239724199943) (lf 1008900884195442704) (lf 30239724199943) (lf 30239724199943)) (node (lf 125907840311429) (lf 1130493675550572552) (lf 125907840311429) (lf 125907840311429)) (node (lf 16040911047) (lf 138001997692998) (lf 16040911047) (lf 16040911047))) (node (node (lf 9961448974183116652550) (lf 107213927677976) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 131403519221927) (lf 7527082313574408159256) (lf 131403519221927) (lf 131403519221927)) (node (lf 121509793800333) (lf 1130512367651176462) (lf 121509793800333) (lf 121509793800333)) (node (lf 7852564533) (lf 891787498379329544) (lf 7852564533) (lf 7852564533))) (node (node (lf 99516339626131) (lf 900806791725080606) (lf 99516339626131) (lf 99516339626131)) (node (lf 9002839869819446395028) (lf 810742501530304542) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 119311441649815) (lf 16845668388) (lf 119311441649815) (lf 119311441649815)) (node (lf 3514795) (lf 118757322850326) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4630683653) (lf 3260743) (lf 17181868148) (lf 4630683653)) (node (lf 221203) (lf 918844288233209928) (lf 221203) (lf 221203)) (node (lf 499741) (lf 8265042160611307880494) (lf 499741) (lf 499741)) (node (lf 942183) (lf 96767425773616) (lf 942183) (lf 942183))) (node (node (lf 2885804043) (lf 3277175) (lf 2885804043) (lf 2885804043)) (node (lf 11208532105) (lf 7896026197850478526480) (lf 11208532105) (lf 11208532105)) (node (lf 48933166964805) (lf 1071941932593037320) (lf 48933166964805) (lf 48933166964805)) (node (lf 7449960491) (lf 130852286480464) (lf 7449960491) (lf 7449960491))) (node (node (lf 11745353871) (lf 900827138058944536) (lf 11745353871) (lf 11745353871)) (node (lf 97318524526737) (lf 8265060162915189489688) (lf 97318524526737) (lf 97318524526737)) (node (lf 130856783528134) (lf 9932333076) (lf 130856783528134) (lf 130856783528134)) (node (lf 16577880247) (lf 118756651761676) (lf 16577880247) (lf 16577880247))) (node (node (lf 17044108140551) (lf 105564659515427) (lf 17044108140551) (lf 17044108140551)) (node (lf 135802102669479) (lf 7379508364282998194206) (lf 135802102669479) (lf 135802102669479)) (node (lf 1777879) (lf 16846094424) (lf 1777879) (lf 1777879)) (node (lf 3277079) (lf 134151425392676) (lf 3277079) (lf 3277079)))) (node (node (node (lf 4764803079) (lf 3424599) (lf 882806689014251576) (lf 4764803079)) (node (lf 1288046537603203086) (lf 6715299469142098378768) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 1441187618913452080) (lf 7896125296833490157620) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 1990819) (lf 891813891691561016) (lf 1990819) (lf 1990819))) (node (node (lf 9887797112474035109892) (lf 3539327) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 11745468587) (lf 7084252369413516525592) (lf 11745468587) (lf 11745468587)) (node (lf 48933703852041) (lf 882790748511567884) (lf 48933703852041) (lf 48933703852041)) (node (lf 1067481769849749676) (lf 138005084799080) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 10035389090457605750792) (lf 810737553593761820) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 1450129) (lf 918828892453175324) (lf 1450129) (lf 1450129)) (node (lf 1728659) (lf 137998642249748) (lf 1728659) (lf 1728659)) (node (lf 140753999134936) (lf 9530310670) (lf 140753999134936) (lf 140753999134936))) (node (node (lf 100615582834823) (lf 123158389948512) (lf 100615582834823) (lf 100615582834823)) (node (lf 1405154423445291032) (lf 7896125284738862252062) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 1810643) (lf 1130494776941264932) (lf 1810643) (lf 1810643)) (node (lf 3522847) (lf 108863462883376) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 548875) (lf 3195187) (lf 13154189380) (lf 548875)) (node (lf 31337759301641) (lf 900818886352986164) (lf 31337759301641) (lf 31337759301641)) (node (lf 1515673) (lf 1008906383632629814) (lf 1515673) (lf 1515673)) (node (lf 1826911) (lf 1130538757407031332) (lf 1826911) (lf 1826911))) (node (node (lf 40133852274697) (lf 3342691) (lf 40133852274697) (lf 40133852274697)) (node (lf 1315106069256880132) (lf 7084261372214724771856) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 1613893) (lf 8265105225299742343240) (lf 1613893) (lf 1613893)) (node (lf 1892455) (lf 1071964473856475204) (lf 1892455) (lf 1892455))) (node (node (lf 7527046286980976582794) (lf 918841536031588368) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 26941189349415) (lf 963864888458526744) (lf 26941189349415) (lf 26941189349415)) (node (lf 1663115) (lf 10403037198) (lf 1663115) (lf 1663115)) (node (lf 17181802672) (lf 9127657480) (lf 17181802672) (lf 17181802672))) (node (node (lf 14161207443) (lf 94568940027934) (lf 14161207443) (lf 14161207443)) (node (lf 93089501971846011145191444) (lf 8264961085922410414108) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1761367) (lf 137998776270870) (lf 1761367) (lf 1761367)) (node (lf 3162371) (lf 118757188632596) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1335443) (lf 3440961) (lf 129756868477016) (lf 1335443)) (node (lf 119307280507017) (lf 900825483422752832) (lf 119307280507017) (lf 119307280507017)) (node (lf 1466523) (lf 8264952088618760306734) (lf 1466523) (lf 1466523)) (node (lf 193520556769360) (lf 1071947981182058534) (lf 193520556769360) (lf 193520556769360))) (node (node (lf 10268778629) (lf 3285391) (lf 10268778629) (lf 10268778629)) (node (lf 10847144907794593103878) (lf 7379481334988652527632) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12027736542807803314182) (lf 828747552714588168) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15503777959) (lf 1130534361642156102) (lf 15503777959) (lf 15503777959))) (node (node (lf 87420906365063) (lf 810731500307120152) (lf 87420906365063) (lf 87420906365063)) (node (lf 7010555477762724118670) (lf 7379517368183718068248) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 990904631520952460) (lf 1130522263255973902) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2007269) (lf 74773770665992) (lf 2007269) (lf 2007269))) (node (node (lf 99516339658901) (lf 963857187447791646) (lf 99516339658901) (lf 99516339658901)) (node (lf 31339772796951) (lf 918828892587393054) (lf 31339772796951) (lf 31339772796951)) (node (lf 8191327264458147414166) (lf 16845766704) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3293449) (lf 1153029266813255702) (lf 3293449) (lf 3293449)))) (node (node (node (lf 11074084997) (lf 3162443) (lf 792724799251415078) (lf 11074084997)) (node (lf 1269899) (lf 1008916280780783688) (lf 1269899) (lf 1269899)) (node (lf 12685058221) (lf 7084369478396991160372) (lf 12685058221) (lf 12685058221)) (node (lf 548899) (lf 96767425970224) (lf 548899) (lf 548899))) (node (node (lf 13624254603) (lf 3219847) (lf 13624254603) (lf 13624254603)) (node (lf 12416589989) (lf 7896071233846752313360) (lf 12416589989) (lf 12416589989)) (node (lf 57729796874311) (lf 698136016963354636) (lf 57729796874311) (lf 57729796874311)) (node (lf 9224444023324234301610) (lf 17180524571) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 26939175854093) (lf 963853888912908312) (lf 26939175854093) (lf 26939175854093)) (node (lf 1450159) (lf 6641539521041959993372) (lf 1450159) (lf 1450159)) (node (lf 130856783495310) (lf 747682760227078164) (lf 130856783495310) (lf 130856783495310)) (node (lf 135805995245751) (lf 17181016076) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 30238650327059) (lf 109962706092067) (lf 30238650327059) (lf 30238650327059)) (node (lf 135801968320663) (lf 7084369466302363254814) (lf 135801968320663) (lf 135801968320663)) (node (lf 119311441666201) (lf 15838961772) (lf 119311441666201) (lf 119311441666201)) (node (lf 3424537) (lf 101166210285606) (lf 3424537) (lf 3424537)))) (node (node (node (lf 2617434119) (lf 3391835) (lf 140749837238328) (lf 2617434119)) (node (lf 855771350710796430) (lf 7895891089861657165840) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 175926222979120) (lf 7527136373262611120182) (lf 175926222979120) (lf 175926222979120)) (node (lf 7852597349) (lf 1130522266074546232) (lf 7852597349) (lf 7852597349))) (node (node (lf 95118293049483) (lf 878285499884830736) (lf 95118293049483) (lf 95118293049483)) (node (lf 15772016811) (lf 8264843990133075312664) (lf 15772016811) (lf 15772016811)) (node (lf 99135754527527676485861384) (lf 85221547048972) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1648378493627318318) (lf 1130537662861443182) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 97316511015049) (lf 864780749122306076) (lf 97316511015049) (lf 97316511015049)) (node (lf 92487031301390908245950482) (lf 6715398554930970476572) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 14564352197) (lf 1130538756333289492) (lf 14564352197) (lf 14564352197)) (node (lf 140753998905528) (lf 135249460641806) (lf 140753998905528) (lf 140753998905528))) (node (node (lf 118208171532435) (lf 819750800632234030) (lf 118208171532435) (lf 118208171532435)) (node (lf 12416639157) (lf 819750801236213806) (lf 12416639157) (lf 12416639157)) (node (lf 1827027) (lf 1130504672546062372) (lf 1827027) (lf 1827027)) (node (lf 3309861) (lf 129754184122416) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1106053) (lf 3359031) (lf 118760544075846) (lf 1106053)) (node (lf 48929945329673) (lf 963869282075574307) (lf 48929945329673) (lf 48929945329673)) (node (lf 417819) (lf 1008911881190768704) (lf 417819) (lf 417819)) (node (lf 778327) (lf 882796796832153638) (lf 778327) (lf 778327))) (node (node (lf 9740205143286557491204) (lf 3260777) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 15369347237) (lf 8264852992934283558928) (lf 15369347237) (lf 15369347237)) (node (lf 13758963909) (lf 698136016694919176) (lf 13758963909) (lf 13758963909)) (node (lf 7047274535) (lf 1107993270875504708) (lf 7047274535) (lf 7047274535))) (node (node (lf 17043571204107) (lf 1008885487811190800) (lf 17043571204107) (lf 17043571204107)) (node (lf 61026184060967) (lf 7084333434206809341976) (lf 61026184060967) (lf 61026184060967)) (node (lf 59928551710733) (lf 747682759824424974) (lf 59928551710733) (lf 59928551710733)) (node (lf 7986896947) (lf 7305658325498614562824) (lf 7986896947) (lf 7986896947))) (node (node (lf 29139004465171) (lf 810737553727979550) (lf 29139004465171) (lf 29139004465171)) (node (lf 101716973625493) (lf 8265006121918684200988) (lf 101716973625493) (lf 101716973625493)) (node (lf 48934106488855) (lf 137998776467478) (lf 48934106488855) (lf 48934106488855)) (node (lf 3227907) (lf 17181081620) (lf 3227907) (lf 3227907)))) (node (node (node (lf 872488965) (lf 3547567) (lf 17181638744) (lf 872488965)) (node (lf 828746454143238280) (lf 963875879145439267) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 2056347) (lf 7896026214343152943150) (lf 2056347) (lf 2056347)) (node (lf 140752589668572) (lf 1107976778201088038) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 110511187435657) (lf 3195253) (lf 110511187435657) (lf 110511187435657)) (node (lf 15503581351) (lf 7084360451406527102992) (lf 15503581351) (lf 15503581351)) (node (lf 13490512007) (lf 891797947497889800) (lf 13490512007) (lf 13490512007)) (node (lf 1621353597059760200) (lf 140754334302278) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 10671497359) (lf 819738699561877528) (lf 10671497359) (lf 10671497359)) (node (lf 8781505959783715618958) (lf 7379562404179991855128) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1062970472097415308) (lf 1071941932995690510) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 2023543) (lf 82472767504396) (lf 2023543) (lf 2023543))) (node (node (lf 12147957909) (lf 95669054717987) (lf 12147957909) (lf 12147957909)) (node (lf 65424767508503) (lf 6715398556030482104350) (lf 65424767508503) (lf 65424767508503)) (node (lf 9076798001593970114710) (lf 16845930564) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3162383) (lf 91270471270436) (lf 3162383) (lf 3162383)))) (node (node (node (lf 13221601413) (lf 3178833) (lf 1153052357631524902) (lf 13221601413)) (node (lf 1279055281468424204) (lf 1008923970718318627) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 12953575607) (lf 8264961099116549947444) (lf 12953575607) (lf 12953575607)) (node (lf 1876163) (lf 1071953478740197424) (lf 1876163) (lf 1876163))) (node (node (lf 1155085) (lf 3441021) (lf 1155085) (lf 1155085)) (node (lf 828759099600830600) (lf 7896125277042280857616) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 57729259986953) (lf 10403020812) (lf 57729259986953) (lf 57729259986953)) (node (lf 1639370194860933196) (lf 1071975468972752984) (lf 1639370194860933196) (lf 1639370194860933196))) (node (node (lf 44533509398543) (lf 711654505380560924) (lf 44533509398543) (lf 44533509398543)) (node (lf 12953460909) (lf 7526983236581629083676) (lf 12953460909) (lf 12953460909)) (node (lf 53331750395921) (lf 882790749048438804) (lf 53331750395921) (lf 53331750395921)) (node (lf 16577896633) (lf 90169483231246) (lf 16577896633) (lf 16577896633))) (node (node (lf 84022336846697872777953286) (lf 112161729380387) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 9076626847213796245654) (lf 8264961087021922041886) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14564270233) (lf 16375832692) (lf 14564270233) (lf 14564270233)) (node (lf 3473693) (lf 118758396592166) (lf 3473693) (lf 3473693)))) (node (node (node (lf 10134560903) (lf 3375457) (lf 107759119499332) (lf 10134560903)) (node (lf 8191210140077751713934) (lf 6420169578360718196752) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1153027620231151800) (lf 7896107283534492270646) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7315693637) (lf 1130537659237564472) (lf 7315693637) (lf 7315693637))) (node (node (lf 95117487743109) (lf 94568939913232) (lf 95117487743109) (lf 95117487743109)) (node (lf 97318390243469) (lf 6715326495137909162008) (lf 97318390243469) (lf 97318390243469)) (node (lf 119310502109321) (lf 85221547245580) (lf 119310502109321) (lf 119310502109321)) (node (lf 16040911023) (lf 78074452492296) (lf 16040911023) (lf 16040911023))) (node (node (lf 96766755192972) (lf 900809546141335580) (lf 96766755192972) (lf 96766755192972)) (node (lf 12282388627) (lf 7895990175650529263644) (lf 12282388627) (lf 12282388627)) (node (lf 16443449541) (lf 738675561106538518) (lf 16443449541) (lf 16443449541)) (node (lf 25502318700) (lf 792711605111881742) (lf 25502318700) (lf 25502318700))) (node (node (lf 118209782210711) (lf 900815593925050414) (lf 118209782210711) (lf 118209782210711)) (node (lf 12416639129) (lf 963865989312331822) (lf 12416639129) (lf 12416639129)) (node (lf 1728715) (lf 1130512369127571492) (lf 1728715) (lf 1728715)) (node (lf 3227943) (lf 17181311024) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1597573) (lf 3211577) (lf 14496235600) (lf 1597573)) (node (lf 10330573011789929414664) (lf 1008905279020490804) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1548459) (lf 963882481986748492) (lf 1548459) (lf 1548459)) (node (lf 1827031) (lf 91269867634726) (lf 1827031) (lf 1827031))) (node (node (lf 9731907719) (lf 3195245) (lf 9731907719) (lf 9731907719)) (node (lf 99517413499013) (lf 864785696119324688) (lf 99517413499013) (lf 99517413499013)) (node (lf 13490495621) (lf 1130485978969063432) (lf 13490495621) (lf 13490495621)) (node (lf 7986798663) (lf 138001997496390) (lf 7986798663) (lf 7986798663))) (node (node (lf 25840603766799) (lf 734173610880778264) (lf 25840603766799) (lf 25840603766799)) (node (lf 61026049777679) (lf 8264925054926368129048) (lf 61026049777679) (lf 61026049777679)) (node (lf 59928551661581) (lf 1130504671069667342) (lf 59928551661581) (lf 59928551661581)) (node (lf 16577880243) (lf 7305793433487435923464) (lf 16577880243) (lf 16577880243))) (node (node (lf 10182836929063844724740) (lf 864777994370547742) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 134702322458773) (lf 7896125283639350624284) (lf 134702322458773) (lf 134702322458773)) (node (lf 103367511432038939215151174) (lf 1130537656955863062) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3318163) (lf 96767089967126) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1409392645) (lf 3342661) (lf 2097256) (lf 1409392645)) (node (lf 972878684850667656) (lf 1008911880586788928) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 4362575901) (lf 7896071250339426730030) (lf 4362575901) (lf 4362575901)) (node (lf 876645) (lf 882802294390292528) (lf 876645) (lf 876645))) (node (node (lf 1138699) (lf 3342709) (lf 1138699) (lf 1138699)) (node (lf 127005875364007) (lf 8264952072126085890064) (lf 127005875364007) (lf 127005875364007)) (node (lf 14430036103) (lf 1130522262853320712) (lf 14430036103) (lf 14430036103)) (node (lf 7449976939) (lf 10402725968) (lf 7449976939) (lf 7449976939))) (node (node (lf 11745222795) (lf 864774695835664408) (lf 11745222795) (lf 11745222795)) (node (lf 167130062790702) (lf 7527172385566955733016) (lf 167130062790702) (lf 167130062790702)) (node (lf 16040845511) (lf 1107970730014720014) (lf 16040845511) (lf 16040845511)) (node (lf 7986798647) (lf 101164465455116) (lf 7986798647) (lf 7986798647))) (node (node (lf 12147925125) (lf 98967590559796) (lf 12147925125) (lf 12147925125)) (node (lf 11437233557518980268054) (lf 7895990176750040891422) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 48934106505241) (lf 655387) (lf 48934106505241) (lf 48934106505241)) (node (lf 3277077) (lf 108862657576996) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1105927) (lf 3277139) (lf 140749300367408) (lf 1105927)) (node (lf 990895282651873428) (lf 5829855753602429288464) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12819292319) (lf 8265006135112823734324) (lf 12819292319) (lf 12819292319)) (node (lf 1892547) (lf 1107982275759226928) (lf 1892547) (lf 1892547))) (node (node (lf 42332338626565) (lf 3383707) (lf 42332338626565) (lf 42332338626565)) (node (lf 101166882275464) (lf 774704908015468568) (lf 101166882275464) (lf 101166882275464)) (node (lf 57730333745221) (lf 747682759690207244) (lf 57730333745221) (lf 57730333745221)) (node (lf 15906676941) (lf 129752774836328) (lf 15906676941) (lf 15906676941))) (node (node (lf 44533509398537) (lf 94568940011548) (lf 44533509398537) (lf 44533509398537)) (node (lf 12953460909) (lf 810742501396086812) (lf 12953460909) (lf 12953460909)) (node (lf 1728595) (lf 85222083919892) (lf 1728595) (lf 1728595)) (node (lf 17248985305) (lf 107761669537806) (lf 17248985305) (lf 17248985305))) (node (node (lf 118207768879251) (lf 117659288232022) (lf 118207768879251) (lf 118207768879251)) (node (lf 35737953558581) (lf 8265006123018195828766) (lf 35737953558581) (lf 35737953558581)) (node (lf 14564270233) (lf 2097179) (lf 14564270233) (lf 14564270233)) (node (lf 3408159) (lf 135251071254566) (lf 3408159) (lf 3408159)))) (node (node (node (lf 11208351879) (lf 3490145) (lf 972886378143219782) (lf 11208351879)) (node (lf 352291) (lf 7379400270195359711248) (lf 352291) (lf 352291)) (node (lf 565315) (lf 8265105215404137693238) (lf 565315) (lf 565315)) (node (lf 6778560549) (lf 107762542051396) (lf 6778560549) (lf 6778560549))) (node (node (lf 112711552868493) (lf 810737552788455440) (lf 112711552868493) (lf 112711552868493)) (node (lf 130303739076749) (lf 7895918115857467949080) (lf 130303739076749) (lf 130303739076749)) (node (lf 118760746303624) (lf 1071941932861472780) (lf 118760746303624) (lf 118760746303624)) (node (lf 16040960177) (lf 1153003977105915912) (lf 16040960177) (lf 16040960177))) (node (node (lf 1543675923) (lf 918823944650850332) (lf 1543675923) (lf 1543675923)) (node (lf 1482805) (lf 7379508363183486566428) (lf 1482805) (lf 1482805)) (node (lf 14832672917) (lf 792718756635082774) (lf 14832672917) (lf 14832672917)) (node (lf 208914994790460) (lf 82473304375316) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 7896026205551489900690) (lf 1008901984982138926) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 106115288703129) (lf 900818893063913524) (lf 106115288703129) (lf 106115288703129)) (node (lf 1663131) (lf 137999715991588) (lf 1663131) (lf 1663131)) (node (lf 3162411) (lf 118759604551736) (lf 3162411) (lf 3162411)))))))
set_option maxRecDepth 524288 in
private def p42381 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x10941ec51e9809605ac8d7514d84f645328efc27d23bd479e10081ff003604dc05e51e584fa0ed415891750d75478e3fb87b9918a1ee28f0c01b002e07ea8efc69700de0ac28eec27d02fe082c1d982b103b21fe43e3c8af0f8d0eae14c81bf074f0eac20e83a6a3b709143098783213209a28ecc61f096616b28ebc1e50c4216c231bc1b10c16161a30ec61d0c6d3e3e2208bfc8407080c7c382171ffd080e10a821b1f1d07fe101802303fd475630a912c9f4f141c2a44f7f9efe3e3c7ff820b1f4d3dfe8ea8f8704263dfa8eac219041a3e828e9c1870381176e2ed91d18f1218e28e7c54f0a8e034c0a451cd8d2a1ae28e5c68b054515ce2b98600a393032c08451c7827a00ca160c45f08c20b028e2c68b037a0a8a8e1c45d07a147060c381fca37f20a444d51bd8d2e46ee03991b98d721e463c88890851f09ec020828e8fe31ae413d80410fe146de3c5870ea36b06f41d251b3819605228d8c61f0c0146be065810ca18f092c8638600a35b06a48ce51ab850a46a635682c08f2b11643ca51a78bca17a42a351a5881611ea139c62304e518ee1ab84788c7318ec2f28638904f106441b8826a3470f0c8d0c8e31033232c40c519f8c161604846519d8c1642328cdc30306160ba408550ff88c243fa130c24904c146662058472a32f032c08551958aca1c8245bc893119e22da8c9c28705d200ca8b8c06722e146461da82b0a31f1164239518d8f561e463c88841095d462e0128668a3131a8c257c481095d461e2fa8548a30b120403984b0917722bc45d518386e210e28c0c2850d5219a28bfd0ab0f5545f604a87eb8fd645ee46787aca2f32254406c8c5101945de35b82af22eb42ac448485b90ea216a8b9c8cd101145c624084af012a45be42088cd0f5545b627484cf197145ae173832ea2d339dc1c38d6ca2cf01d42a451658cd21dcc38e8600a2c710fc235449388fe124a8b0c4810959457e3f4915d919a21028adc5ed0bfe14ba8acc27b051d455e03b80bca2ab29bc53381d514bd454e23f867109b6124a8a8c7b50fd9453e283852e8c6b187431a514d870e19cc0228290a29719c426f86b8903b0f9c3f988cd1039452617380d10291451e8a3815d029e3d8a8a3cf3302ae3d12089c1e50c4209da087c10f0032044a857c45f215d44b6896862aa28b182424b852ea28709140e48268a2831104308913f8c5a44b6236911d90fe22044195101849609ca3cac2e7068a0cd223ec7a50fc109d62f685e504e911ee23e841b08f51e4e3d680150f2a1e4a86dc62d1f7f1e143e7c8dd10ed0c961a290da8117232c3e7400b80c601940338061011605648808f611f463f9c7e983251f7e1a3c005511b8ce60a3a005d01900160004161912c9f7f017c80c82850016000416082c3079e3efc80d86730d26446a880c15b00c63e940ad806700c244747b19101204944760ac815b01160194030805f001600047f48f631faa0c9487e9021078a0b0c3488ffd1f8219cc88e86b92016224c3ca87eb05220e1c1c48f8d0b02409a89ec5710afa180289dc6910d7544660068001223144e61bc8438a26f182429951358e661db2899c37107a544c6220846ca25f447c40f486b919a22423cdc79b10d6170a410c8af104144b67df8673223544ae243828300ba00ca894c5630c01449e3048600917b449435c48a7919a229a3cfc79f117934de69c8d370c01449688f8892a2471a2c02e84a8a24321d441e511f919e1faa88ec6910ce2002c000911b8d721fc644d828f0f471e8c3f840d5849e035288cc6710d7243ac24a5109915e21aa3d4c7e70c5a1ea444147dda2121f7288bc6e90669445643b862ca2270a141605111831a07ea887c18703f544360a38334a217114c12f510991be21da883c1bb035200ca882c1a5036a00ca12fc60b04bd440e3048584a203150c80a50ff8c46092c0a38274a1eb092487a50fd850a1abc16050fb889a11e23dac8c50f6943e62ef90868f7f22bc3df48a1918a228287bc8cf1071218e46f886290d31f4c43c486791a621e23d2c7a510cd206e4348881103543d6306844d04c143ce41e88750fdd1f6630687d8a1e3205446587d4a1df00340008671092643b635c90eb9072233c44950e98dae424632890911139439e1a590d8a1cb0b9c19850e38f4e2362870c0d70da2434286fc1bf094a163286ec8dd11a1436e2258472a1b3102423950d787fe425219cc3db085a0ce286ac10304c1434e1438289087143461738306a19f42ec23550cd905a1f4e46a87d28fff1e443ff82e4a1970a4c864c44f0601431e0c782729027235440950c58916123430050c3832643063918586a17f0dc485ec2e7089e10e212ac24304a942ee469882ca173114485bc1af211942d61b683c2a1670fdc11f50b1836e0902857c24b03c609ca856c7e9215723343f950a9867a11b241ac7a9106922163c888850ca1429e1fb90a58146079c11f48079166201a402c8df1009428e0c38032a143092c13a509f8ac6161a469c8d511a54276415909b91be1f7284cc8e50fcb22043f248dd91be237284bc0d7060d0ff61fe9095889211ca849c44f060542464668884a11f237446f882a8fb30924083845304c11e9e3d387d884bf09240d8825ea11b092412f508b848610fc12a5089848a1854134508781760902842c6cf08661802841c50d0a8d) (q (ReplayFast.packedGroup 6 0x49c2949d17524e14a469388671008e4a3e449928da1ee498a929c06b24a549f634b82aea4e319c435b52498d4e130291ec8910d6948ee28d9152a4731dc438c876e8ffb1ff48c452018d0612a28fdc18721a947be2f785f70a9147ae22e83d2a3cf143c01948b78d261c4435a88b70e5147960748032a3c71e3423d51c5824e478c157484ba3121a8c18a87fd90961ff4157517780da1a5426791fb095d446e3c5847aa1bf19b435a47bf8f7e005286ac1fd040242d622f86232141421635784c08a9f13cc2a748df80fa479a46ac69723c9233e26b91ea919b0a0c8e248cb8d2e45da463c6970d75231634b92709167019491d48af80e64802447c77521092236269924891170184929488980ca48f2440c48723dd21fe039923890eb09ec88d48738c12437a133c24504cd09ae122826a90e3183486a428d84f60a32148c27b0521095e121825684a7090c129449188fe1242437c3df216909a61228268855709f415544b1890212c2157c27d055d0ab613e82ac906f137c93e47e7906e1f9a3edc8370fb51ef641b87bc909f22044274829910221fa3ccc8290f311e8641487a08f6320a43d8456190ea1582401c87510051e7643a879c909321d4424484d916621323ddc8b30f7520564658814904b2354412441991aa106242ac8d510a9214646f8850902f237c40b4811915e2042436c8af118d1416462850490b3231442c4801919e2002172c8cf05c91ece46787b2901f2334407478f919a1e3a328c88f0ca12186446865090bf222c3284853911219422f1c8730bc5214643685e2909f21c42f1482590de178a2b0c8610ac1204642f85608a0b2144282480f909e1412401c8530a091066412841886df20441b74801901e0dba172c80105c91e6640182e4802b1e6400a47978f2e00523c7c78f00291e763ce80148f431e8400a522f849248ba90fc06d243d4836039920c87b312241ec521d89aa4872160c2850581472e14191caa32b1dcc8ca528b8cf20a3a8c4c0732311044e1258112864b11641924191849a0642390c7730e410bc614382f084b7092412d425d84920972131c24904c50a8e14182a28d9f1dd436744c1891213021bec28906f909c6125827084ef092c13b426f849609ba944c4470ef512a624384a8a4871aac92150fd810e43f2891c48722454a1e34b9272a50b10b421383d2a3f7212443a88990d7512b634a848123f612b2941c1db006549ce26f927286171a5c035889b01350ac634b827d24de0ac2182c305083e0c2a2b8c5e90a99153e02884890d0e12a42be85710a9d4a0637c87088c7f1bbc31f86b4a4ff1be4386527d808e125293dc13902ed42fe27a84890b4a0f62435c5e50bd215223f9c6950fe621ac8e645278d06149a420c45d217d1ff641487fc8fe709f424087f310820ac425883ad0b1e080293cc50b0a6549de2838532a4371c442ce83bd243545de13e831722ed16d634a85b4a4eb1a543c85273808e452c8758494a43707643a187c9a4361f22938c09b24df45d435c526d8c3e16c2935c62324d3141c2a352678cde1ad224ac47f0ce21252932c28505b9495603286b9248e49622bfc48124a915ce2bf8572a4c711fc24a526184fa0ac2914c27d0d2e48a28c6c6952319497e0a68094a353020c14283cf2351497634a84aea4b718fc35b52598072085c04b5257827e00ca92ac597096147de13e91f6a4a71a5c9055251819e1802927c671249b1a4435b524b82b20252924c66f239946fe3d891bf0d6d491e8df87b0a48b15043005243891202142d584c0a4831a64443c6bf0dde194445488cf110d477603791dca47f18242c350db918e22bc45648c98c26436a008c6990d7e1d0c46188c9119e20a444387c90ca200440ec523d842a0e2c91d489f919e227a2a7c5070c01152e2a585f10a9d19ee33d8728a4770ed440e809a8f6f23343db48ab918a22aa8b9d173068122fe3fe8729105222fa411c8df10461062905c27d241548062cb84810d46480491cc3b3241948de1189235809a02f2903c073240e48322c6c74d07ad16262c485e70b191a7e039869ea46701cc04d9207a40e1ff2918c74d0b65480690084b0a45f182c12e522d8bee17c42d65173a2e61fca3e0c8cd0f8148ae1db8742a4530ecc1584527890e015c293469f8d3e480404d5209a412025a913c5070a99026e13e809aa44b1afc36b427384e646ca911c65f244319840195201a4022122293c5290951148e29385230c01487e34d84ae9073233c41c91f4a43b019c34f43cd87920f3421c521b9052232241ec8cf110e19423cfc79f107948663a188c1916a233446040038006049a8c8c27d00ca026e350919081330264000809aa42f1a8c8b852158fa61f7a909c2ef087148462a18178a2f745ec41c520f807a47d2906c27d0d460ac2905c315055d48263d892079052212c8c4469f89021a7c2ca84b0a40b226435c489b91361ff28efc3b3071620748ef52038d2e0ecc8ef917523f916d62da87fca40321d43fd51ff85f614a408651fd8cda1ae28fdc6b923f3457444851f7862e0aba8fac47f0cf612522dac829109612ba2d9c5b30bde16d28f9c5c923e3158c2d851ef8e321a1c334400580c607640028096a3db0ef48ef489b9052226c35a4f51807600dc7a851eba39a019c44c80970f5f21d43d743d98d5601ec26043d787ae) (ReplayFast.packedGroup 6 0x47642d794638e6e070c8ed5461a0ee3cbc265907ca8bf0acc199545d826612fc2a5545b8ca6196c3738708a8b312fc0195411816a0d9ca085457835e0e9aa2ac0b506ce05ea19bc68905450cce19b84270665514e0d8922ea85b1144a16545182721be41aa8334a89f0acc1eb544d83621612a25c2b328934a141985447906a178aa22c8e30f05510e8478782a88303f412e543f81ae096aa1ec409287150ee2b58190a74f1e2c9d3543986ca446a873c45921cd50de22c834b08e550d622483ff08ed50ce921908507a550c630d8784a85f143c06a542d835e096a9e9c19327a550ae22b8472a8530f14041910e83131c7c0c45117822a445aa13c459284b100423b53a588164e92a11c78b27795086226919ca83f0acc198541d86ca11eaa0dc0fd21e9506622c835308f1505e3039408a82b141c29654138df204e42a65411881e0b829fec50f27f9503e3ce8860a81b1b8436d8668a8171c8c94454098f121872a03c5dd23a1478e20691e2a77f1e2c9df540587e211caa01c29306e60e829ffc0f727fd500614983a0a7ff03ac01953fd825a03529fdc35905260b5a9fcc0b504814fde1b883a4a7eb17c429953f3a1761dea9f8c84f11b14fbe39b81c307ad4fb615c83d0a7d742ec3be481b90360f0a8d0c3c323421e0a9f4c1b70b0d4f9e34384a8a7cb23743c253e38df20cc29f0c56703214f7e22393dd8da21df29edc1af07494f6614983a2a7af158c2d753d5897a19a29e9c72307494f4607d825aa79f0d7c9e6c78b2797103423d53c9836e0e929e3c07f00654f1605182e0a787181c3c653c18dc603fc18353bf880211ea3c6c78d0c394ef622b83f508ed4eee3c1909904d54ee60cd8254a76f10b418153b58ac6160a9d9c1bd21194ec68918582a75f213c47253ad86a2116419a53ab8e821e0a9d4c36d10454e9e20493a586c611ea3e6c7cd04394e8e07d82608f9b1f4c3e653a180b648027d5c1c30e6e0f5278bc2b3065d3bf63dd87e29df73eac77e807300e23bea77ecfab1e2e01bc77e4fab80c601940338faaa2df019426a86a3012e45bc258539f8cfe0a3a9cec22723814d4e9a98389225d4e6e030815301214d0610a93410fd602629ccc04926a643cc8fa50a380fa428a9cbc187225506260c4837ca72b01fc97c5393807605648be936ca723025c0058098a71f1a5c97f538d807a233a9c5c7af11324e2634b86b8a70f00ec9c2c7ad2707447c43a538180721384931537f89d21aea9bec67f25f54dee31090a0a6f301540ba53778e360df29bac82107cd4dce432859ea6e300e410a88cea6df00dc9b5536d8ce60a3a9b5d2c501294da6416846aa6cf1a5426b803b26cb19cc9ae42f185e210e2366c6cd05e14d8e01e8096a58b1ebc962524d8ce649323f8c6730d221fc292fc03700c2497a9b0c5a709e242129afc0370d22056c9aed1bf01294d6e18f927c919b233408453598412025a8dcc69123714d5e33e828ea48b14ec92251f78d3a47da9a9c38926a54d5633f8492a6a719f414853518d3600dc0ad9170a69f1424367534d86e20f52897d12f07cd4d2e34e806502aa0c7c04a917f055d4d2626786b6a68f08bc8ab5345a1da124a9a1c07502d608bc05e5341808e0e1c148533f80de0ecc930533d80e61a5c33884c923714cee89286baa6630124264933105214ce69878892a66f0dc422e83d4a2f30d048bc86baa66b113c868533388b20ff2998d11f11264732997c563236149b62b1926ca65b182493b532b809219fc9318387107e1e8c14846bd89a61af2994c4df264f19fc8ac90f324c54c960e2878ea6472b4c53581cb15214c8621383068f3715fc2cb879b108d4c7e34b931da29a4c6e33988bca633187c91353178ce64c568a69313a23e224c35a53118c3e16b2987d11f05214c363119100a6170f7411d530987664b0a983c1af08a24c16306908ca607012433993018d6e224c88f9158a5ff19cc35c52fd8d2e49c297dc04924c54a4e34b9292a5e70f1497990fc8a6f019492c45318a6217a429b52b58dc61c22422c695099e12bc422915d10b2224495a52f9865a4bde3549112a5eb00cc0f68148a5e70acc0a381fea52b4a5491d52d988be0f528b0d2d922c115fe038857e819b1b2c06652f188ae11d2977c62b104a21e2976c37107414bae4708784a5d30bbc33452e78bde17dc2a652e591261aca42bc8570ab54b8e2fa85ff0a914b8618c86ee8f731a443dc40cd819a0bc23dcc85710b2229c44a87b8a54f48ec28d92a6a5bf116c23c52dd8e66160a96dc51922a54a9e953855aa5b3442442352d78fa6422a96ac41f04c148a60379228a5274a4c92952c7a58e494a969c89125a345748c452cf89861aea966d18922ba224493846bda312457435e52cba1ee4b2644986baa58f42ac35e52c591321aea961c67105614b060d58190a57f19bc35c523b808648ea95ec8912156498295ac55b0d6e144495a525b88be09da3dcd25b0ddd049e3dc8126a577226c15752b9889a423295bc45b04dd4ad633584a8a567117c13752b186e60642957c37703214ab6306825c8f731ee43cb52ab8c124aa62c285f70a5d4a9e42c883aa54b1f9c2f152a387f60f5a950c4a90d0e161a35ec8910d771af431e86baa53f1a0c93b529d8a16035294dcdf51bee180219cc45d06714a662c0876ca52f188c1385295a1d6))) (q (ReplayFast.packedGroup 6 0x33fe9c987f100c23b5c2a18d2c99ab212c6d683c71942334467f8da5109636b465083c719a23354a4c8cff091209341278283225600cc02c8d071d1e355c89d80371126226487b87af272252c410394c11a05341e24480371aee224c44c90f70f5e341c91d93912962081ca608d8c9aef493c9538ec699ab52649628cd49a0f09341278283225600cc02c8d5f2476355a681c24d049e35dc6c6912b2476361266ac0372722497c04a820700c6530466a4cff806e4db49c987f10fde018403187af2722081ca608d9b19ab150c6854cd1a93233cc9b38cd119b600ec96294c9012a081c0318cd499a34d9c244824d049e0a0c342912b0066339c01a805919a233fca6494b1040e3356a608cd499ff1eb43d790f7113247d492792711a0633fc34986970d92341c66f871923014d9e126824f19d64d9c34a80672256339c01e8cc2a6cf336c675933b80ce4d9a8bcc09500ce36ea6f6c5ff0bea151a657c54302e90f1e126824f078e37b46498cb3225632bc6524ded9b5a37b467386bb02b200dc4498899223e1ebc9b69391012a37c410d80651cc60b1470b4ded9b5a0934124824f225637b466d867300761aec4498899223e1ebc14894c906fe081c108821719aa3344754c05b23a537b66578159049e093489592c5006e09341259391012a081c10d821100ca37b46bb8ea91bc9332e89294bc995f4cec9b643c7878e36b2654c06709610f1e1e38c9ba596125601e8494878f326c6498caf273e1a3c34886930d2e331c6658ca9078e444c9ca830d192e053c8bc539f808619c4a4f4c9b8ce2326c35c8893113243dc3d794cb1926010c9314c9ba5921a5c34a824d049e43dc88f88370d7622643d794cb192632dc6548c9b273e0a146528059091200caa65c03d0436532604c939102be33baa63c6c923015316141828505b1530e243848909f95306126824b0b4e07f2a5fc6710ce638fc02e8de8a97b1a4c35c54bb89b64a52a5cc067296f086c04b5223849a093c91154b58cb61b9a425c84b1b5952ce0ae851b1545212e4258dcea963018c1048090a95f100c1d054ab80a201342c24cfb8182053c072484b884210cc183884b19f652ac65050ada15a4a2aa55d4ab00a236d42f685ff00a214d428f94ad81562a8c0ae8dc0a95700d46498051009e339c66d8cf710ea1fbc89092db19dd33ee67d8cd6a953019c33684d70d2a4d7267dc15901121c244258035084210cc18385ff0bda14cca5594ad0a3a33ec75f8e9d00ba3f0413d936d0fd21fbc3d7854302ea34a403094a9273552b62ff85ed0a660564044842108660c1ca5654ab8bfe17b429981590112212c2108433060e52aca56c17b154552ae03381590a3a33ec75f805d26ce3f02a54c03504922a8c53a88f90a3a33ec06e805b0f1e06546af517b892645ec04a54a1a23e202aa4cc15f02b233ba76fc3c523c13aa61e281fa9d171854a364e538632053c1a04e2b89d239fa69bc0671987025492392709097212c38449dd93ba0c6418a8e2e93bb17fc2fa85ed0bf6345c18b8d369097108421983070bfe17b44258e5319c614cc4ee851d1c8d212e2108433060e17fc12684290bda093c76f8cc31c560cbc7458283225600cc29a84891d52337c6678ce719d601ac42584c919ed3aa6a4c949c9d1710a42108433060e3b7c715832f198617fc12685ed049e3aa4745949d0066121c29a949993ba147c761ce17062a3482754ccdf199e0c54a4e4e8b884210cc1838cc31c563b7c32c85ff0bea17b4299854913ba52a467d4e2b9986108421983071dbe17fc2f68533049a093c12589dd19f6121c01986670cb2198433284a90df2526405c81489c0345fc04a49dd849a093c4ec89dd006533ee67d851d0a32339a67dccef0a3e39fa661c42108660c1c76f824d049e38aca508033050619647618e8b29523aa43518cfb05063804124895f00821964a5589d90952038426188f722e202e466154ab8bfe17b429954a98bfe17b4a5285330951529627982da9d871084219830719f617fc2f6848f0a6a3b0c4ec54a1884210cc1838cfb0bfe17b424385351d162774761c51b1d853b7e2ff824d0bda093c1428033090e122429a94a119f63a2c7548043294a38041638cc31dbe056427194a78d2a45c2a52c4871d16010c12489dd12c2038476f88fb09123aa42438e8b099221d44ea87ef01721ebc6618067012952862f685ff090e14d424494a10cf22774a528ce719d6012467b869509924c02a52c4870082147c7438489090e39ec33c869529474c4c43a54a18912121ca5089dd0a3e147473f54a199ce33ac66d8677058e324c67b803d09c61a54a4fd28f0d6d5276126824f137626e4019549b836e100c11e549985b60a0c019829d0cd1525e207823d00b20b82a4ac6d90dbe19a2a49c6830d02160aa48d0cf0ef9523e310874d03ee16c2a46c3bf08d6522e40c882ea9130a1c142832ea90f182c06980cb0c02108c130548583de07d401954838c26090c4125481873e0cdaa3fc2ed066951f6243848b0a5951ee22f862103ee4402a3cc45f03c609baa3bc62103ca09c2a3ac62103ca4402a39c45f03e609ba3dec62f02ca1ef444144b9897213e2a38c10304c551be2fb85f10b6151b6135946b8fba18aaa2fc34f28bd51a62e4944ca8cf237484d943104d61ba408a8550a8cb158c30f84b30b8a) (q (ReplayFast.packedGroup 6 0x338e01a803d007638fc6f48ccf8a520bfc0884125824a00dc66b4125909609ec02f812519c601fc6758cf7199e485c7134ceb9d4a33ac74e803709d24daa67bc69509ae212c8b84cef8ce2124a671c12525c5333e2688ebe824b09ec0448087024a0b6a119ce271c5e493c70b4125811209ec04382df0102021402f884b19c6333c0928d3109d234a2092c089046613a465984eb1b1a33bc70f8eb9006e030418a8579024a357c3d594b0846733dc6ca8e271aee3afc01b80c109ce049476887ab046652c46b24ccf81020214043805f199e33dc6ca8d311c4e35dc7a84ccf810217fc2fa854d004a373c3648685004e1a9c3348081010a021c02f8e111a2e342c6678697006e02543d587af215622648f686b71a7e19bc38c8d3a9c23021c70887ab2156494c6d44e11a4be335a671c27b0102021c04280251b9e384468d8e4f19c635fc7238697006e13a49a5925f1cae1eb43d587af0d921a9c87b90ab113248ec8f68e3f1cbe220495f8e5aa30f219c3be517d9c3e0c54694479f91761ca233dc79f0cf545be0f5823aa2a305ac0b7827aa24301d49714f51806e497c06081250f553b9621984210492093c085810f00aa0c0a76bc24d049e0a1404380329d8745f48ac4ead8bfe09242f6824f021e042402b852c9d07083c04c4e6b8baa13fa663c06501291e3e126824f198d073e18f869d2389049613e87b721560abc15581250c92073c3c74e5389d21a5c9b24e2b8c3609aa661ccb3198639fa6fec4470ef937e684e846a9b2316fc0e58d909b374db4a5083409a8713449a84cff862e45cc8fb47bf8cde46ea0cfc7bf033d339e108859722dd212e13d8dad19ae053c0ac8d0f00ea3282147c84b051e132426f8ea0909739ec74384d31d050a3e75284c71da109ee6738ebf04f6212c1428cdf19ce39fc3388cef0bfe17b42978dad08660934210824f059a0b1c1808fc1051e447c4498cff0066122474e8d3789921a549384cff9f8239ac2108249085e01340558d5f074252b41c38b5f01c22a6a673c5ff0bda09ec425828519be14bc6d68433049a1084124842f049e335c0ae82cd058e0c0467384890066013405580b3015e0e845508cff09b6355c53a8a6103362a6a67fd4b31d0d339e6738e871bfa3a9428d80430cfe456426290f30925339e2ff85f50bda17ec6738cff24764a5441f86950f464db494d4cff9cf637c434a8cfba6364db2673c4cf09b639ea66dc0330912152266ac4890a8d33461fd81eb1949212e13d8433084210a4127824b19fe0c044258cdb19a20cc40a4814b19ce5272668c84b19aa334266dc84b19aa36b46688da9062e374a668c5431b75212e210843319fe0c046e0827b1b5a212c66d8cd113ba34dc0208d7726da1fb43f787b5224233ec91d8ec299f70574341805119be23dc05c84a90a2233ec37e8d429aef34c418a8e269a6f379418a8d1299a310a4219832f084233fc18089b91b8236b466d815d085210cc1978cd5084233fc180827b049a093c668803319cf02ac54c4cdf849a093c24380510065336e66a8dc104f636b4126824f19d6337c66784891a6e00cc0288ce719b64a4c67b4d379b8210a4219832f1b5a337c6678157062a05dc47e4cdb99ce136c67b4cd58bfe17d4255854919aa12ac210843319fe0c046e0827b1b5a336c6f68d371aee133c2628e869aef05746bb80b301562a826bbc24d049e35dc0194d37849a093c02880331a6e35de4e8824f049602e437c81489a6f108421784cf099a37f476885770af23b946b283a9071a26fa66dccdf19b633dc2678d2da5a64e3a683c6650dcd33566e0848719aa339c66f84c50d464b3467b4cd59a0e10cc2ff85ed090e14bc6e0827b08524f8c243824f049605246da851b098a3352683c5ff0956461a67fcdc1049e093489585ff0bda14bc141827b009e00cc6688dad19ae093c1268283009e00cc8958db502ba146c262890f19ab02e45234cd1891236ea663c283009e00ca65dc4330852093c12581490a860cc23d9c7b301c932de09c8174994b1d341ea4233849a092402c83970466070213dc27b1b951a6e34d9170992f45440724c9387de0e921e3c059290109ee4258cc70d920f1c6d68433049a10841278cb30d0644ac180827b1926329465d804126da133c3f68cb70f6a150c64b8cfb0a221b9a13dc4210866093c12683c7196644ac1808cc7098636b412584eb09d2135ca4c8eb919de3d447e08e9d04f64db42a192490fd21fbc0ba8d290b4e1ebc47c8a87018201846c693252735331e1e3824d049e331c8958cb39966138c7154cb39976136c6594cc7878e36b4127824b19a2324c6638ca519764db40ae87ed101a394c1a08c97061a05ec0a44cd1849a093c27584e309d2135ca4c8e7f1d7233bc7a88ec71f823a74243936d0fda1fbc40687af06820c5c70f828526c200cc6c6805b2962357a1e3cdad19420f1c425949919a200dc66a8cff294e17fc2fa85ed0bf64a6c9c987f100ca01840318ead1c3634946c492f9078a0b82681ce7b267637c267fc037293217fc12685ed049e44ac29784fb19fe529c73d4cff806e33fc74e86951a6d33fe1418037049a0924127923b0a364a5441f8a4717321a543d8803305324e4402c8c610336356a66acca1109636b41e38cd1049a17b42fd824f0912335467f8df9050644ac01980590b09) (ReplayFast.packedGroup 6 0xb048804d0b807619cc4674d0380ca49f267bc67121da483a66dd0f726f9330e3048507265d32ee03b8187044e0802196c24d049e0cb2659c38d0521277603991b8909719cc8e6483fa6260a423c7c2cf074917d624b8500855f49bc157442f87660ac2214c07d040904960928ca10f1e10a403a91508853373c217878f0852027c261827b0a4e37046da84db09b23b42214c78f197617fc12685f5049e027c05c8cdb1b5a343c2148285291227dc18a8da88f1f373c65d878f107e09ea3c7c0a7085e10cc2fa84290bf61e3c13d884b00f601e403a8077065e16bc4ee8cc31c9e390c6bf8e4b1966165c5694cc3885e1e3c13d884b085201e42198075065e277403d85f50bf601dc2d7824b1aee32cc66180a32645330e6bd83151a1532ce65984cf09ca3a824eec07b0bea17ec03b85af04962abc5588a8901463644531478f997620fc6e747198cfe1c62217c9dd198601ec27a848919763b5c127824d00661e3c13d8dcf0a4e488c26085a7217e10bc21483db1b9632ec6758db51b82092c05a84db134a289c4a181c91ae533ae05e823505b1338e02a82e0998704946509121198617fc2fa86f90a8d330e12585ff0bea093c2a49151029132ee00b804b04f512be03984ae8e33012438c4cb3a2fa391a4eec1251941222e024867f22b120fe124824f02121ff6371810a8f83009c8c54719892643cc8ac44af8d461ff2119c7e90f820762092c0891b9e049411984c30a4e32cc11981251b9e130c2938e8709ba3afa196c28300aa00ca119cdcb024a373c124824f095e08cc01a803d007633dc6894233895e0cb409287190466338c244883e8467049419684af0e321224119883f9dae015c73f4233865a12bc38c888b049a093c119912b1f823b1c7238e1f0ce632ea119ce17107e019471f8d2102a6025471f89dd0465222e02f808711151c66257832d0e32330c02f888b8102391c4458e1e99871c64257832d1986338e70f80651c8e150c445cd2902a638044454cc38e3219c424784af065a391c41f89dd198601841198ccf82a60252119c7ab0f5e42ac44c927d0465330e68b8ec719770194465483f811232ec763814b0d22387c0328cc28e3312bc1968489024a3b5c02987191abe20fc7638691252120fe2a18e4702a634a238cc32d0ce212bc38c928d0f591c66338928f012a1c642a1924f1d8d1c660308d28895f0cb409284af199e015c029805519c633ac38c8543107e19c494786ba907f092c6f88d570ce63a3c34886b71126226488f87af229a0264a588e63040e3b7c6c2471980ae33ac02a80530912373c41f8df11aae34843398061012a1eb43d7911f11320a4435b838d0d261a447498e970e323a3a41fc05719d601542448dcf107e346c3d687af223e226443a924f24e21a4c8fa8d029a3702540308d0e907f092c41f90f70f62224c04a809924e2018403182070d26342c69f83cf23c1340e7028e0d1c121c6636487190d024602675cdcf0492052c0af81551c7e346c2a18e570d2249c444990f7223e36346b2810e99c7333c00b832d19c6052c0af81551976346a671c125199e014c00b84af065a338c04a809900ca018c1038d4f1af6530410b8e2299c70494667805500ae0074257832d0f5e22646718ceb00ca394a675c7af11321eb487b84891b9e385c11986c90d4e47d49388e330d261a0471b87190cd1338e6f892fd1bc9333e257832d091204946e7824d049e3b5c66785110a52338c6818d25012a1eb43d590f7215636348a98df11c2e0a0c4458033010233aa692c24d049e017c032803305063792681c32d09123b5c044828b05b5338e6e78249049e052c0af81091aca43cc6c64ccf865a122476b81250112373c124824f02220bfc16d44af865a122409280891b9e09241278001006a00f401d803919c63b5c0af84af0a52044417f8de519fe333c963854319d512be6f88d570d0a0bfc151839705bd0cb609280891b9e37b4257832d006a00f401d80391a0614a46da4d038492093c08882ff1be2352c29388438af213fa196cdcf0492093c19688431a4a052c08581091a060bfc41f8d3b1f81349642194a71d39340e2888cef19ed210e196815f10861eb48bc484382be373c2ff82490bea17b42fd824f21ee447c4218db522a6144408882ff10ea529c94d484382be02246e785ff049217d42f685fb049e14a4293811109fe15dc17f88752536382403386950cde02549239348865b373c00b805700aa210c681851101f20cb487b8cef1cf633dc6f8815f2675210e02a801701ee0cb488f88751b490cb6196884324ba36ea196c24f0496019c03280611c36349419681489a07015402980570492092c087814b1a061eb404a809900ce019403182071cf6356c6fa8e1b1b1219c49a08edf1ccd340e68190f70ce2529c6ad8df5268247d441b8e671d621d8c75044af9b9e09241278e4300ce12bc67180950f5a1ebc87b911f113235946c68111297e47326c6c5110a52391c8a98e3e9acb373c17f88751bd1338e124824f19c512be0338dcf0492093c0a584af006a00f408585291c7d12be0a58dcf0492093c257810b021214442948e4705fe38fc8a98de9107e34ee3d18874895f1a5402a8de910ea457c2574d31a24a21d2689c11105fe3f0267bc5291cfd333e124824f1d1e333c7024ceb8492093c6908ccf1a25)))) (q (q (ReplayFast.packedGroup 6 0x5446a4f844108da20ac84d8e2b176553c62289307285a42dc2f2877b0e4643cca2b842529e1543e30d9428a92308c4a4f844108da20b43e9949111a62dac69f877d1842543606b950b8da24cb2a84c6e90e1153f646888db250738cc9ce48a583c24a0a118d10b088254245bc80c308da0cec14994fd05c20dac0c9823104aa1db43ed88db25990dae149844f0ef20e8446c8d730f4e1b8ca7340c3889e20b41b587d311a634fc69492890efa030c33a88a4aa13110419e9131105a234c966877d2a0f1b449944779889e0d6c1498778a967041ca595505a9be0952a81c2a10e620e9aa64d49f088244c45b5882d0fa6234c727949104aa1dec3be841f1842064c39186d1269e0e9c14d94c8aa031c8c78b54ff83b64f828e3c143238d356e14986d10e46356a3bcc3a1074e35cc39186d10ef153f61ad829329f64f148d554fb86b653e614982d8a9ef17242b18636a9eb035c89b48a58d861e6445286d686d720b441582431c9e0dac41154f3882a0c6c1e054f1a14201548d75257828a495aa77c44729d753ac12a54cf8282533aa76c29f03660e9aa38c1b928e14d9e08f9366a9d7438c94454ad8e4652b2a74cb8f1a5231f2a73cb791a52312a184c3090e060c02a72ce4f0fbd538e41a9130a9c3069c0dc8032a9bf433423654dd8c124eeaa6dd09d08d94e8e1a793a2a9b3125c29851b588a246d2a6bd09d04d55356a429100a5d310b420f843325d1534e5a481d516015346216841f0745533e09d8032a99b2cd463f81cb17ad532e1ba87208cf719ec02354c993c6279c33454c1981e0f8c58854bf8bbe1db2a5ec50d0d9d52e61b98032a96f182424b93490b0552ce3068262a9631c8c1d454ad836e4ee2756c2b502820cca2ffc5f70a8d17b62f685ff1d5a14caa53c0570a015276846949d04c152860d783a8a5d3434c9748438a93f0cf45fc549d80a60432a4cd0cd08dd52463e98d2916d5522614982daa28f451c79e8fe902a23d6a8a4d1492366432aa43c15b1e79520606590caa8d30dd421c544d890e122427c5429823e09aa9f4c49d0e6a1a3296cd2d907514f6e45087ec99ab122c66a53d99bf2450a9e9d09d08cd4f1e01482008e3b1c7433453c1822a070c13753bb892e14b29dcc4970bae16229dbc0d724ed4ece0de8262a7570cf489853558c124d5272dc60b1cb54e8e15980bb05bd4e7e175934ea73b20d4235539183261c8c2c4536b8bae51329b3c61904d54d9623586d127d54d86469877ca6bf114c0838306a6b7117c21c5355892e5052749c4511d254d460ea934b8c3209a29a4c5f70a594d060db8588a6630a6c170532986b6357a993c7370ed94c961b882b307a54c8e24b8588a63719a496382bf07a54be614d8668a5b310b418452cd8e461dea963c7470e9619a2959c3491e2e109470852a78de21bd4334529f86e24b62949c40706b64a4a94ac45121194a4e05d928f85260b82946c61f0a9949f6227834905420b9c18146f38de61bdc33448cd89d24d7a02ec05d1199345e2648d1699ef13ac67b49dd899e27720e7c06b039d488e34b91fca41f0924a43520b888252428ffc065296d477e26a94b8a397012499451b9899e46e28e2c67f266146ee34a9348a317136c949517d89be4b0a649c7331925387e3058e1e9c37141c70d435d88b60d728bcc66f297932ce33e8cb2a2bf158ca345151807252c2890c61b277543ce22893daa17b110c9dc5085806e4e427a8c36127813c5e22793d88a6f13ac29b4edf80ca4d6a76bc049264d3b4602b91fe9d8f01ac9054561890a1582408c48510210dbe140836e90030a04400479984fe1e623ffc27f0ffd0b9613f82e48a0b120c28248038906200a407c483101d3afe10591de9d73186c3c14d858bb23612758c04926a93a96270920e808f011c8fa4ea1845250a274ec07727393a5e22993a29d27182c9d94e8f810a4d82438c24910e13a1e226825e9c4f188c7134d1b8d0a346a73fc087210939ee02e91ca9ccf426c46e8e5e9cc7116ca3a4e5f8c361e0c1348737038616c272dd08d04c2032c8834e578376098a649c371037a324a729c61b11a2236c84d88dd106a09aca1883192261393e22387d311a609549e992889c97111c12a4e478566470a721c617275538fe3a3874b292938de44994bc9c67186c84d88dd1c5f09a41db87829c4f11840a382769c47184c3154e1f837a1ccc2c34e1ba53e14ba70bc2e708a60c0408080ef00660ad416c4e119c2219a43b983752179384615b86f721c91c6e0d78403074e0e8438d83730cd21bdc6b24e0d90ee18aa704c0fd28a534861b08d209c0b07248444cf58c2218aa679ccf519e61802700c1f7256537d61b8844f28010ee646e87850f0217841dc88229be3109c20d8359060537b6228825e833f030401f819e9bd318640e582689bcb04dc0b9435d86ba11e26cac6231b2304dc8504d8d8c561f3c3c14d8988ba3c5a6c2c5e50bde35fe39993e89af744743164d7783c6117c1e84d73885a107414983029acb0cc419a80cb278d356e2278d5a9abf113c20282931ab74edc9ec4d57884e106c1ad86e3060d353e03f91aa9a4b34942a64d4b8c1a098269fc44704ad34ee2238d2981c2095a692d1b30102151a690c0fb08a60a4c20290cb05c210b404f80ab0742069c8c94d1b80aa0bfc1514d178ce2473401e928e9a27) (q (ReplayFast.packedGroup 6 0x5034a5e86689ae73844ac1865f2afa28fc5218d72ab070d0c70852cd8c364b34a184d7385ce113c14983030da204946b955818ba216caabfc4c91e4d55f6200957ca993111ca64557d864a3842abdc37107a138462028e10aac3035cab05579a13655023fec7fd060155de880807d214155d622781b90202096aab9c8d12ae32374721556f8bde4402ab6cfcd1eb60c7c7f85553a38e09baa40c4b32293187c2a34f55885a0c02708c65f06b6113c7aa94f9057211cc6208a3f1486052ca408bdf2292047c6878e10a903113c32f8473147e290c1258e109eab0a4c170844f08e631cc14994f9188228fc521814b00f255b459e948117be452408f81c91eaa554c0fd5481a61a55bc149844f2aa6557c3109481214155be1499551889e01340259550a90352148c99480aadb53e403c94fb21fa113c2398c731882052c05780bb190a55b45ef9149023e3d847b78f671eba0edc2698f55045e3d92ab6ca3f148654b22ffc61f0bfd55ae08f8f58aad32384721556780320522ab2c6191c86075496647cd888e1f3412a5563872a10e28f3c623238e09dc2a681e123cd08c622386d10dc61dfc1188c88aa5b188c880952d214155863d38d3eaabf01dc100555d80960c02aadc2e7065e439408a86e92133426471553ed81de00ca1fec45b07f938461b88f17089e0a8439693ec9ae735cc36d8e10aab30b8416c94fb80f246aa97bc07925ed426684c9430a7db544c33492c727bb0aec1e952b383e64fb293ec34905ce44326b9c6e124f9197e32f834905ce35cc124844f0186110414994e906061b8436d840529f60a1415b93dd11a2236c41a846b2ab228ac959555985ce0d24227829306061b6c37083e31c66255458084611c214f76149844f27ba0c0a886c4612219555e0808300aa7f1d340fb83d4a92307241e14a03838644023bcc8a71139197e6b9844f01861104149835b080a53ec170828500f2197c46d8835275611ac58f8a0307c630e41b882bb1e2e0e8439681b9034e50348c983028cbf0a141ad94910ef2444c0dc81a70cbe00cc8c9953eaaa3432c21683a0a9230faca4853b38c164ecaaa0c61b228553c628e877ca9d7183493b54e7a3de16ba6b9d4f1067635cca7494e690830dc415088410ee65502a74c29307d60acc16c54e786e20cf42278b7905260fac22083a329d60e826b9d4e91ae552c61f1846a9ae753c419e833b01862c7c61c83e308820a4c5bc844f08d620b43e988d329ce52c43718d72aa9f101480354b184aa4a240c994b0a9e31014a7880c32aa220b446987d308820d6c3bc8fe303260954aa75555809a0e82aa9c373030e0e82aa8c46f08da10fcaa7caef07c62e3aaa6c4410ef517862f08782aa971cdc89055499a523082886c6f92219551e39b8eb8aa8b10941b99543a38e428238dc6e90e3553cea798780aa830dc4420845d0eea4c6aa9ec5d12a7954fe07790caaa7b079411d553b8c3e39faa9cc6e90e0954de39981b7074d54d63528750a567503439692b2aa671cdca98c6e90f0d54be149835b060954b60ed91c6aa571cc414d83a6aa53176412055278dc60c12a92c2ef297917fe2ff85aea9bf537c69454578e6e0f02879c299074d42de21f8d288187101c061471b822a489a13ac6e30c124eda089c07500fa08e2061c71b0186052c089824908a206bc13a837108ba0e8414c942d260e42dc08685eb05da10e213ac1130e36030c0a5834f04ea0d3c37c844113ce278c6078bb329fa1dec39190f328ae109421683730532495c19a5523a73a239aa90c4b30a9509d613a80af2a3f0a64170551d8e5a43ca13ac45108c24c1ca1690b7235e09d2089c71b0186044c1b8845d0566391c1e98d7703861cdc5d9861b2a373ae4966d09904d13eae75c8fab04d1044e38d80c308824b3460781131766546c3e887d31c664da2a8dcb6b0882303c5d994fd25121c8c30d8d3f029e38ac3f288e52a35044e38d80c3181e1184a8e87d111ba390c0898c22aa3b030c38d8b6b088234a461094018c461be4a0052cd888211b4415882d11ba234c60792cd1c86308ca8e861b2a2a2ecaa8ec44108da20ac46e8c0f2a37390c61187830e6e17443b65519836e0dcca7f5517905a11b2a00c147244d296e14494b88227051c089471b889e030ca8b81af0e360dc4a0049b5857e439238dc1af06920b9c22784410526432c3bc945706060e8408088d111b61a0436d8289084a237441a871b08d628ac7198e43136a51d452d55178692113ca74837105260acc72383a1044e0b5a88bd431222e38aaa74c34905ce113c220829321960c0c06b86d10dc61b6c37081250efa234446c88db0f4e20d469f94e908d626344c48e331c2211845ad551583ca389aa88d0e31a7d532646987d31a7e1df406b86d126694fd62f293f4846323643d38d28818708c40618bf9293e1104236882d11a60dc4a6492cd21e55326a4f844108da20ac84d950f1766527c220846d105623741b8845f1aee078c1ea87370d5a1e0c3c086170dd2308c3a794c8818708c41b8844f01860dae0d79400818708c41b884412a222de4061846d06760dac78b94eb83261c8ca755511aa2208c2a89c77505d610e2150c44f05421cc41d15511867a53c6220846d105a234ca48c3712a021dea118c23117f208c4a4f844108da20b4469814b292253c4a88811f1765) (ReplayFast.packedGroup 6 0x1784a79568f88821df2b42c7452d095a362b48600ad171d142b485acad131d143a4940cad0f182c99756858e925252b41c30f077d56468e39591006545963559164ad0315540b452df889a4b7a9afc6e326bd52461b683e1292159fe32986851df959f61fc8e468673045419c465f88ba0acc30d8e470cbe0f4ab3dc74d0b8e1daaa4cc3e5293242f2a45c36d08d6522c1e056798dd2595ab3bc3f71aed59d61fc83d2ace758043ef56719f7657f6afe8254acdf0a5c182566d852e0b62b35c40f05bd3e160cd81c11f0959a6015802502910f0e1f083c2accf0c7c0b256658da20c12b31c443033643c485e566180a60702b2fc6f92cad5976870882c9cbf426c46e85630c3e397ab2dc37907a559661a182b308ba556a2b8c5e50ae1595e1a182b308ba43922b6c56d0e4159563c38741039a468aa46c36d2919594eb218784a91b0f7ca4656518052006c085564fa136237488b564d8baa17d2a02c45728091e1e30b8786ab07102cac1542b87f2112c1ab942aa9bf10fca6f562b84aa4a240c9962aac9718249db8d3ea8af515c3b65643888e590ab24c3e52b2a42f2b23c295015e0b82b22d0e31a75590e47088e72c8358049ce563f852a041418250d988b64362b1ec35708b6112c8cc563b839a586ab1cc37707a9583eb07882aac6f0ef475c5635881e3f8ab19c04b04790cde16c833705bd0ce60e187370dd20ce2b18c5d9047511d622b83f108e958be3688704ac5b0acc19c5627ac4e3622b15c723213d58a6b008fe2a34b1e2c8d25627885a391ab12c6f928bd588e1b2962187e2446aaded5bd0fa9587e0f1944eac03111cb0046cd86ee391a194c3290d990cde0278336ac3b1e2ca0ec40b2839586e3a091a31c85586620f910cac2f065c0ce87a0ac2b1c8c3b4561386f258463959194ac1f426c715560da13623747d5842d222d582e17390e111c21f7c88b47cd83361f32b04d09b11ba09a42cc8782ac0f125c3688530ac0b440c2fb9144a3e707ac30f91f2ac071b8c99656018fa6234c12a95ff87164a22afec38d251157ee3978770a1c3111c3e988d321c157e602681c0a1c334fc870877cabef1cdc3c155f58fa60952878c7d5102a0e3a1c8d0f1072157ce3978668abe300ac00e810aabdf4b1c3ac95ed891a121c2c155eb80aa014c1d055e98be24282af3d01f1e1a05547b2554982aa3c0aa60d54910551e3e3c783a8a86f188c8624fad83923eb202cc3a500b20e8aa07c021002e04328abce330fa135ce30d82688187503c87f80c28a6b182429a85f70b1508c62ef85008187030c1f780c304622ecca07845d056635ca061c4050185435e8f09156818708c45d98231181e030c86b8231182e53045888441213b11ac84e9540a1af503c2249436818708c406195e7281e0d2c86b55e7a81e08c422c80c38186305aaf2c6f9244d578e39b94beabc312cca73c61f29cd4fb60a393ecabbf07340e48beaabbb1ba408a8332a207125c88155dbaa461e12aecc2ed285d575e14382850661571e92b95c6abab143499742b7856e0ccaae9c5df09fd1e1e3a08786aba30dc4398872d2635484e3ba9212ab9f57148e455cd8ac61714ae5c609092e160aae4c1f303da00caae3c33328fe0af401943bb8c363ae41dd8268a8d31dcca3455c580a601541d351298c1244a2ae1ccdb1125503e202940e8d9b034436654718c1a1144a3855afab5e152aae0c56b0c015306a608c16aa87188c8629542ab7f1f84adec08b04414f562a6854b0a1a4f52a9fc45f2a7d56ee05e82dca36b1ccc8da55ad8e66182cad655b991a21df2adbc1150dd24c627d5c61b213623747d555b587421a241d255b388be0f4aaa2c6232a8956c622881b9074e015412d55af810a0802ad5d42f00654fce22093f2a81f3a4ca0752b388be4aca9adc37126b5527ea4f95ab18814fce9f9846ca5f306f48da83a706ea4be2ad6c1bd213d3bf616c82e100f2444a0b0cefd02c156ae19e8c16aa93237475c540fa81e08c45b550f3836643caa07d40f0462527c21f846d105a1f4c4698d3f2a9254343be540f846250e460b42a785520a9ca0755a980fa07eaa79c8dd102e53cc41155a783560e9284fc5c7213d56963108276ab4742ec94455a18c1214b2acfc7310e5a4a9aacec623244d425622d9094ab37188c85747938f4e2392178c793012d034e2fe80d30a1a0bc2accc7d12136543aacbc241046e17441025595a19a11aaac9c2e706860c0aac8c1e1252d562e84e950eaabb01d403c832eaaaf1f04889551b889e0a7caab4e17889e0a7caae447788b611da6b9c61b06e20f4cabd865f8e6e070ca8d4231880a35cc11884590cbe1174639846117be28fc5218427084a113c14983431e2e0e84180872301ae562c59e95410fbe1f4c69f8b97034e385aac3c5f101de03529f6c6f9066508c6202835b27da113c6b9842505260e8421390cb00a60c0c78b872329f2197cac38a3f148608c45cb81a701de00cc03f9590a7db113c6b9842505260e8421390cb00a60c0c78b872329f2197cac38a3f1486118c15c8231172e069c9f6558b8526113c0d7958b172e1f6c22388db0efe1b44ac7559181064a5aac7c35b060556368e39296a9f30d6ca7c558b832606bc7258b96ab1312d42a554f9880a53e2ac3c4012b055616371870aab070d5c88d557d8ad21d1439694ca9c23))) (q (ReplayFast.packedGroup 6 0x5f61d687331d26573c08a90b1226a40bc39b874b0e8e1d3417a817d083e52f4016829b27d25c647fe8f0b204e3d147e080370d9f086c9a9417d86e20e8c14d802d0eea1434367842702f9080e202873300161e2c74995cf2cd20454a4382030a0e18242978e1b228a14cc24386d91fae16e416f90311a863a2cb6e4d439a863cf27ebd6690e66045485891350e6e5a1471f82f51a9e3f5a101c7331d26573ca4381152e2216e485891350e6e0bd43a6820285eb448452f85bd15290bc6224918e84070b7c03f972482fb0dc4abd8149049e034421c400b880a188c399800b19aa034e22780d307460e9c14481bf2a89034e2278143027a0a0c14f91c714b6569a005c733080a3a4cae78143027a051c311824b19aa002c2838609228a49dc2a38703244210ac21180d32dbd002e3118cd50e66101474995cf0f16050c09e8147001605f419d92650756296c8e3856703564b041d383a52b925214891843b0b1216e4b96417d8c463354125948702fa171c384971d296a370c26082df05c2420c16082f482fb1c2489a94b52de20b7a005c62319aa1ccc2028e932b9e130c2ea84ff0a0212cc25a90b1093e50cc3819265205e471cb80817d0356002c53085bd1549036e53685bd15ad002eb9d85571e163d147ea8203001600dc06d827d124a0bc2b9dcb0d0b7a307aa19c7091a0e5c0416f40d38c4644040a1814704960dc4a3d80d32866151a9d9c45127655ce62b392c0ae6f023c111507589c641d29adc24b26b5243e487855312195cd6a70908cae6710fc12b5731850e0c0ab97d2430ed95cb6b9697192e395cb63178883106a21dc46e846d180e390c60a56dfa1fa0b7a817c37f203e3c3481684e9205e0a6416191c92dbd45d681190211faa4094785866d0d2213ac35991751a0540c624486af1cfe55f433447b9a03e3c34818902d02be13a43dc855aae2f29842e08aa0ae2b5c54b8b572b8e461ddab8bd7170aa63a2c5485729838616cab93c5bb14dd5c9616f87092e4752d488957218da20492b8fd0251e163d148059021204600dc28f84e30d2249c48758ceeae23184c315887721365c42b8ecaa30aa62a82b8dcb63067a2d72b8cc5590aae3062b8bce8b15255c562ac85571d162f82b89c6af29295c467158a86ae1f052406886ceae1b184c6bd4fd7a03e3fac78690311fae40cc816806509d219bc465570b8526101417057098882184cb81d44308d940be8168f0d205e3f0c35d866d2e055c1e433877aae0b043c7a3570380764ce2b80c541091201fc0a391c71a2607b487e56ff8c265b6e220912c9b1b184c6c65487adb6521ab7ec45114b60e941d1828329c15bee306852cadf30d9c0bc56f7a35216b2932c28324c95bd620181b721f15bce5ed8d3b16a55bc68d48d12addf0cf44dd42d785060b5ab76d123074d5bae0708b4aadd32bc42e08baca97352e416d56e78da21c22b72c10f1fda3cf47f48f0309d2056c55054b9a9720b7ab6bc4a9003a19a2af5c8f7067a26e2aa4d5eb022103e607c8032a5830dcc96052218c12330c8a79245098212942b392209a0f196468354b58ca652d28cdc3050606466c21695ea873f448c1cf54b9872e5b5a83dd46b02a6055c7854ff1987a2dc46948aac9a873fa47f88f031a863f9a1cfc585073e160a6e7c501092e12743734dcb8aae320216bc28505ad36a6088817a994341ec84084d71e5923366e78dd31b82372c6d48ca1119a335a17ac2830d0a1b9c22782f5053e52e277ac153029e3bd20a6d5492dca3d140a68f0aadcb05440aa8ef4aa933d8c799815b1ded51ae7ad95491fd1455630a946b04d11ef65ed8a8f16a603843de4fa183fe3e847fe8f051e7e056c8aa56e380de10bab70c1b30346471ab6fcf47205a407c8188fd7205e3c34466c66d00ca2332b6ed6c917555b6eb6d8f4502b23c2ab6dc15d02be3bd2a43cfe9290e3c0ab6cc1e50b9e16baabdc07d00fe55eab6bd12307321622b6ac45104925b4e86994b9a97210e2b68c319062a3f6ab67c8290c595b3630a862cad97110423547bd8aae1ef26a5c0fd1a955b265d2833d150d5b1e30a96c58c5a1f7413556c38ab2155c62156c18aae321a276c5c1011e156427656bf867a2c0ab5ec6110b3d4f1e01093c6a22f237484d82e7068e117488b56bb8c163a5ab5cc13728ed57ce39595f2ad6f141c07f9136ad6b117c6ca56b38bb244141205665888e1f4c4698d3f0efa035cb3256b18c46116c6c850dda1ba1df2b57c1e7057a0f5ab56c1b104c5534e15d82dea99b534ca6656ab89923b5a8afc60b22bd1fae04b87eb22b15aa63058260805b59a40168668aacf01d4ab380bca50b0fe415992851b115a9e34282a2ad3f39ec15186850a5910a6b4f8428abbf19cca5155a9ad3e56a2a69d5df29a554ae202952aad4b182c2c256a3820206b412d56a1845a4402b4fc0290046052238ed0c50e3a1802016c7c1005a0522b4ec54309f11c7e38f837cad370514199423f881e08fab4cc243048a2d6ab3ec60d035a59f2366c1dd0d99280e3118a02ad2f1ccc9e4569583d201d411f54d58c425352b49c04b046d52ce22994b2ac17112c22c83452c15395e30584530202395ab48c62123e1583622e960ca6ef1d340fe5051863e41420c6c18d26ed59f6081825c8f030ddcb3e46a18d3a1a843c054f3985e0f7c61c45e191ba) (q (ReplayFast.packedGroup 6 0x108621981250da2108418347f380e61fca6b2d5d71ac9341e30d946699c701f497a463f8d2218fa649c07324350f2e057949687531144a708a5b0751094e4d685bd123d02fe21f80be8017101400540cd826e05e2005c00b019a0d8494740cd819a1c0493282df26620b8414c8253272a0f2c29ec45119250f2e9ca853d001604b409987010dfa05ec08883cb090e56821e5c3710de2567c96392a70ada00ca129d3610199080e2d387b8819b002c1b3800b02f204b4099813902f64b7424482530406114407a80fd2dfa296c398919f0e12140406694b51a0e463c37384c100661dd42b5819105be5c941e596d48407002c0bc812d02f64b74129870919c6044436c86df0a52140410182dea5bb002c0bd854b025a04cc8d3825309fe1c2429394590a0e151c2f792dca8b3469c6839459252a538432b86630dcd51666718110a31f341ca7095489e47122414297129b533c8c26d8f30872b16041d042538016463c099812d0e12499416f82e10532094c24486af14b600cc3af87590ada5bf4a4a8da884a7002c8c7870905c20a64932812d026604dc08a875f02f6035c8d385b90baa3a4c29386130222141c2a385ef0b160e6c1ca81ab04a600caa19c79321154fa620d83d4a6c31c048c742538c5621e43e983a5032651b4129895ca443390c5e75187a30e18aa8c7c179001540e622093609e23177c2e884c08f83101ca9b40bfab2a095a005c00b0f8202fc2dc903906761c04381854b0ae21e2c9f4875f0eca1d648c78507244e49dca0a928d0c1e035cae284f11cfe3a4c8ba83a705ee0e7c084802903fa0f5c31588790fa63c44a7188829e2334fc788518f9d26002c81c870125ce02fc381875f0eca15c42ea918f0af248829f4c5d9017d4886994810f029a5c74b8f51758af2568281cd0390dd202fc858c5b91f49425e2bb83a4a0f7047c7455039817e002c3e0878b1c221c243b285b90da24a3c54386150c5621e4469968f153d3efe3e98d3f01ae113c183842d1c9d3d967278d3f085a425a788cb87172a55945a94f01863238aa6e7ce7f0a9502fe05f835b080a4a3c05f4d138be617f42a648958c3e16ba05fc0bf080a42c23dcc08509810e7e010801702110bd63578668839f301cab28c14837f18543e887d3213621e413581570c59036e7d588d0817f101400580bf0dfa1bc43808e110e663a4c89a889501b60344abe861f0e9a06fc283860928fa21cc29684a30bda3e9c93b8d1322c906fe9988fbf2971036e280849d24ca1ee205fc405226a3a4c399800b0a9615c497388950d56161c0df80bf01b6141c94684c101a20084084814c81b7161c0d581bf0b061224749839f021e12a4a68814d0cb250bca2c80d0817f1ccc00592e70ae2161c0d581bf0b06152c24484050f823a4c44a91350e6e130c25984b7092e043c0a682f501b6373c3849265006602fca1794d10586073c8128fd5063e45d20e7cf650d7622643d790391e02073c78850398132497c10d8f3e9ecb3d2428e90389b9f373c68386cb2b553c363918f0babee1db244acf0d203e40b427495e71e1a3d9480f902d0d76225444c88590f5e156c92f85112e093bde02b84a895a74a3426040d181a229ac2de8ad29c2351ac83d8ef702be3d8a175c66905d638423e0c62300164fa478594330dea1bc438087330b8e1d943ac94691f4e21ac8f794cb231e488499887c0a8d3171c3119249010a09c2a19c00b0a963c2c3b285c70e66002c311922727d250cc2a685f70bd2463aa19d221010a4a5a8c7d6ed0b153c2e9f4862300161ccc2029135231e3e9c43591ef1e15463e311918e9e170e7c78553e98c46002c39985d50a0213fc24e84b3096e4884960854d0dfa1c0420283a705061ee63dc82dea58317dc2f48586a44306dc0d590d5252d463e9218270a0633e8430996cf11c940be2208fd78c2644fa3dcc4ff29861c24940959f0de246043dc90fc9f7f1c2494086f50de2555a7d2c6131f7e388a7d0c6130f053dfe28785489e1742846a7c42508360e8a6a1c1af0481344e0158108919b00a400d810c8a771ccc2c5400b80161c04b85853a8f7b0a0cb98453b80161c0437a85430df21bf408a84051d2614ec3de878b1d26043ca4397111cd616e4b7291352a965b723dec143027a3a4c29d810f290e151416b82df05c20a649ca8d1311f657223dcc7470ed914ee29e86092b4212948e4927682fb1654256400b801610140be8703251d05f63999329001503462e09726805b17cc2fe8546801700b41a784050e66002c0168145027e3a4cae78115290e09ec06885070c1214bc70d8533090e129436c8a5b02fa14ec2ec85c70af215bc0ff83a7258244aa29dc511061a42c489a87370a760bd4b428cc30856575a29dc7b91fd5080e142903082fb1174aeb95ef232a4c6a068c405001600b43998e932b9e521c08a97110b7242c494091351a0e1cdc17a861f0ac6335417082990536495c37392c10b56420a016c7330f16002c2028e932b9e080c381932d06763a4c39981150f7a42c489a902f02fa1cdcad48d4f05ba0a6c06882f52afa1d242ff802d0a760204b8740d1ab9e353c46695a908c6350c27f84b301a20e6cb9d8f7f0aae3e8481090271f4a3f5475f8f8c9a875c64891971e81a313fc25a80810ea2052406894688f7b16e42e385d52e2a3a2c5d891410f79) (ReplayFast.packedGroup 6 0x16dc027842308621a2c25485770af20e9415194b3077a39e471c8da10b3b35bc75f8ef2877b108c21883a52af610ac1e888bf1c2a360c7348d551cee0ef42ce817f192631540cd8b8c917f55ec45f8d7d1c3a354471a83b70b3a0e2c62a48bf876a35b46cf8d451b1619bc1c58711117e48326b6d2290ff221b46b6859d2bcf3acc75f8d5c9adb0ed48ee8c550e861c946b64d3daaf6567c69e8ea31cd238746c58eb50b32477494c8d5ca47b0b1c16982ad11be130c16885f30bf201ec91e85b1249210d421583310be617e42d8843107a2371c6d78db11bba35d46d58dd5076a166418b8c36ab57371c2728dc2a47b0ab46e688df05a60b1c6e18db11bba35d46d584db0d2648a46db90ab0aee22449338dd89a3b42ac338923c855b237c26182d3058e10ac21880771a3a490c1e982ad0b4e57649248d12855b56ac46f84c31a3a490c2448dcd05a60b4416387750ee60a0c3b686890cd21a3c35382ad2b8b137c6db42ad9c4a39347378edd1db23a141da83170ce2226c15655ab85a23474ad386a711be130c027868b09520b4c92195c49a3b0b1c16988df1b9a3474adf95a70be617e4ad595cf8e9216b2ad5c4c3009e56fc9a385792b553476261804f085610c468e83d3197649cc9a395ab2b7f56fc26784db1cf956fe74f84c91d0156ae261804f086a108c218868b095215dc1d28f510545347668e9272ab3f567c26484d31d09567e75184df1cf949ce69e8ea309ca3a7a69ec4d31b8d347e3ac8eb69a3b1d646f14d0d8cde3b2a46fc8df1a3a34347534d1d91be56ac16392d11c51343646f95ab21560b4c73882c71c520b447288d0d1b2e1dcc68e8d33062a01ac76382ab01361a3c1d695e71dd1347616382d105a6237c72884892b5642ac7388e290eea17f421b85f30bd60a0c2a18ee30d3a0c5c1568d1d076a45947744d1d8d0a1c22686c06f10fe0ecc8fb8ea70556567c77148dfab56457485582d305a20b1c21584311a3a1aec44990f711be0f44939869724a634f4686806f267e47dc68f8e751cde15fc2a18e689a1b1dcc2f985f91b063434adf8da12b9e362c2d780730ea247dc3528d9cab9f1dd42fe84370be617ac14184890d564594ad386850d12361c6cc8d9f0922363aadfcd93076a1a7cae74d3da4a61a5c69e8d831a1a56fc6d083b5241a573e1568d8b062e150c6ce55bfa17e46246c54d3d8d2e4cfc8f68e79217e462473448df858e1aec44990f711be1a3c34b8d3d2af5237e16382d105a656ac68e90ab0ee6237c939925324c20eb4adf95cf2bdf1aacaf3c5ab0ea1573e8ae90ab23ee49841d687732b9e1d4435291891d5d573e2c784b11b7956fead590ab23ee0b4cadf8d1f1cea150c9688e68ab7f56ac85591f722ba026c6a08ef10a86462475a5273858e36aa69ec43108560b1c1698d3d07a612243ba87730bd617e414195a70cd238643448e35008e354465d85a70b0534f624487750bfa10dc2f985eb05061aac8b295a70d0a1a2470c8e211c5a124471a48df858e0b4416995ab1a3a1aec44990f721561dd42fe8773086e17cc2f582830002237c93984890d5642fc2d5924322ca569c3a88689075a34f470c91f51c6934f692982ad062e56fc69191f51a7956feb4e8dd4a4e70b1c69a48df858e237c69acdbd00e636aa68cce6900e6385246fc2c705a6237c6d58db1076a377246fc489086210ac16382d307a60b44ad58d1d21561dd421a87730506237c19792731a32494c18b8d390d4e569c3348d230d0a43bc69a85191a55346624487750ee60a0c68c83191c621a9cad386691c321a148778e2d0a323882939c2ad1866346405c8e2102ae2aaa46fc2c72b5642ac46f82ad1b55237e1638dab058e0b4416995ab1a3a0c5c218842b07a657642fc88df09e647642a18cbb1db23a449398d6a91bf0b1c169830d086210ac1e995d90912013c3ba877305061db43448669091212f446f80b52a5a10a268ed0ab085610c47098e3d0d2e48a46c095bf07a639841da809b241a01ac7228d1d2b9e576627a85a7045e237aae7c04f2232390434584f30a8612a4ae2d135256a0a8aadfc6bb112643dc8ae87750bfa10dc2f985eb0506462472284890d564594ad386850d1239047248e5509223972ad5c8910d763732ad3c7750ee60a0c243868b0cd1124633a85190921567e18a85431a6556568fe92bf1dd955ee34a86971c39555e7538e890996330274ac6710cde3a52aa2c06b062a0abaa13c78b284d54de226825aaa4b1aa416d54ff871619ea157c697055d538e71194d5a23a11aa31dc44b0c75530e05a96f8a973185489f54978392450c1f095bea24f141c893481d903a4832a43c0fd0a61492e01b924aa30b00ec04a46a38d4646127cec38d1f39510e30b9443226151b62fb85e90b0551ae3048582a8d3116ca6a54678392455296cc44f05264b62433c62710ce4a22a2cc019002e02c4b5952159c96485413453c9a17a48546f453a386da58ea237d60f08dd4dae30984410c5a21dc43c888311ba234c41a87830ef611ac39b872307ba1db29b0c37107da4f22998c3df08d14bd6221825495a72b4c2a552dd91861d0a90dc34929d1477e305936aa33f0fdc9d1518f8076477a366c3f70d9943ce20190f288ef113423b4cb3834a53fa37dc04519650d76225835c8adb04fcaec437b86f615b2219c6fb2a49))))) (q (q (q (ReplayFast.packedGroup 6 0x35bc33686a513ba35aa35ec21b042a358a2cece251c5a086c33688ce885f01741da84d700ce10bc2ce85771c691676ad3868f0f224afa217c07305be16743aa842e8c8300dc01c8cd28b3b01741da84d72b4e1a3c6d8859d0aee1efc779459d89ae48ca1dac05d00e60b7c6558641076910be21184310af216721dac0730d7a32fa02ec68b090e01cc16f8db10eea17f421b85f30bd60a0c02e8cab1972459466683b5085e190465f876d2b4e1a3c039835b0e0639ec1e38cc506fe327486f821926ea225a320c42308621eb2217c5f30d160a0c24385eb0eea17f421b91650ed215dc3b7405dab4e01cc16f805d085e3874755806505f252d42948e9f19da13a40ad936e885f01746d8807305be1a2c24387750bfa10dc2f985eb0506459421786410e061dba320ce2d20823b5403284eb11a910be2f9868b0506121c2f587750bfa10dc8b28423086215e42bb878f1cf60be4716842f208101766d8807305be108c218864100ba1eb62bc85770b3b1e3c1ad8e7a80bb569c35385f30d160a0c24385eb0eea17f421b91650cda1a3c02e859d1b55017633695a70d1e38e47788edd00ca13ac10d91fd055e226418f87af1a8214dc84280991ade017468446418cda36c403982df2b4e1a3c70e859d1d6a1a9475786411122226485587af1dbe349c68f8ea309d6086c29b908501323574676805d82960bdc065805c8c83569c34790de8b3b226c8c8442f9ad2222477642ad806e056c04a400580e61dcc215843107a2237c0028cb11c2a39c46c180650d2e0ab473c842f0b3a399493888990c821ebc73483bd0d5608443a885a51cdd190634b806511222264855915d0f5e483425881cd077916760398cb11ce210bc03287750bfa10dc2f985eb0506121c34591651cd249d40398cb11ce210bc34b86411cee167417c91fd1ce5190634b92be8b3b17cc14184870bd61dd42fe84370d16459473483c71aaa00e467387551cdd10be27184d71cca39a435595a6855b01cc0028cb11c2a01946c18e71084610c48f687fb21561ebc44882ad085e13ac2718e6f1cca15e484b8e7a885f45e473b83c71aaa00e49ac42ad91be00147388e151b0647b485588910d2e0be486f8e728123147c249400591be0014156842f1c52365c0329191041e1fec3d780911d1200f404b84cb89ba3b02048ce2923221fec3d7820f012239ec1bf88b2812338a403282f719f200dc048815b1d8110be46f8005055a0d6c21786bb09d2138c7108e811cf60dfc459820f1a8910be4488897113242ac41087af232235f403183b7041e0f9c1de837f1cf638621d9cea31d0a3b6435395a6855b01cc6608cab193e47b485588910ff221b41da869700e61ad432086710cde1d0c65a8cc90b3215dc65f400591be10c421583d100e61dcc00282ad198232ac64f8ccd0d2e48a435590ab2b4e1d444488cb50b4a452c65f42ad89121dd42fe8773086e17cc2f58283055a38a46be8e3900c6083c35591652b4e1d443448e190b4a38d41de8e2507661eb2156c065055a1a3c3558ee91b4248a410787fb21561ebc44883bd1d3234f42758edd0af215dc2ce43bd89c64d8a156c06509121dd43b982832b4e19a43358689055a0ef421787510b4a132a217c42f1b41132e34b8065085e1ae46c38d9f1b260ecc44943bd855a1dcc6cb8ee91d123b9c1078751007a025c2d287ad1da60ece87b8ea4855b1dcc1568ee91d121d4427085a51da50ab63b984eb09c63a6474285a50ea10016218842b07a201cc3b98d192b4e001426583bd2aae0ab43a8957b0b1e0ecc26b84e31cf90ece0398d6d1971001677d83b3000a33046559309196900161d980051c790ece3b98d971b42362c6c3957b0ea2163c25891f91a6d00161d9820f000a21fc9148ea6800b1dcc3fc87fb0f8e1ebc00280970b1e00f43a88e989c7b38a46be8e1d1c32083c338938c9a3301cc77d88df0d1e34647148cab1afa387471c84d70d4a38c471e87ab0f5e457444c857f257e38943aa8e349c7b083c26b9085012e338401c82f71aa20f1c71a866f1c7746e47104d198d1e01cc77d88df1a321a947748ccd1b423ad426b9229041e1fec85587af112234f68428097257e342401c8ef305ee0f1c6b74d1980e63bec46f86b11a7a0ecc64f8d971b16135c93a8d189a8b086c10a8d930af235126b6c0731982327c26491dd196a15e464e4d3d8d1e498485588911a7a01cc7538eaf227632e42758d1f1d4534f63479261215622443fd87af0ff2208432980731a320d6c69e8d6d1982133c65e4d6d80e6083c26b83e72aae0dfc73d4d3d80e61aec660820f07ce025c1bf80350545346664f8d971b3a135c89d48df80e60b7a265cccd1d6a132c74c43bd995638742658e18855b0ab465f8ea309963a12156c2ad196a135473e42ad898e138465c4073858e0b4416988df1b9a0ab41de80731a321aacad38d1dab8a3a1426d8eba9a3301cc93948bf9cde134c7344073a17e22fcad385770af201cc7348e1d2bce362a039d0bf117e15dc2678d0d0d4a55ec3ac86b5112242ac0398e3d1c2a39d468c91f680e738ec039887f1b0247dc6ce48bfaaf622fc2648d871c32399491490ab11221d54649ce950d6922feabd8c92877b0ab46e688df09860b4c163923d2af634f41de88bf192739a470e8d8b1cfa347491448bf899236da1dec5f30bf2) (q (ReplayFast.packedGroup 6 0xec10780968f371134a0c4791889a396a021c67700851a26344902d203e133c80b478f8f1e3e8c2cc901a8f1f165c2ca8fa88d4719e48ac469f8bb21622344c6892042134c80a468989ca133480c467b8ce646ea323c447219e37f22adc3ef2269132e34b815f0d4512562fe85f322cd124624890f7112647f2217c3171a050ed68fa90eb2295011e33880470cf643dc32392e4812301b492e4043808602421d9c2130f350a76033925c8457019c01c8215012d03968b68cbd09ae3a7a007c8b5117222143da800f01c901ce45187110f3d017644d9252800b01cc002805d0f1e1abcad3822b053a132c660429d89c6136c65e422b996a1254744405d8f1e10bc1da805d07660014161828305ea1a143448297053a156c115463d80c6083c1de455b9b9a052c01e85fd0bd6156c0ac81530a5a33c48d78d2a8ab7397435d8839112508ae141800505ea0a743448087085e0ed402e83b3058a01cc1158ec11cda363c9628e8284573b04765822b1ac21aec875804689274b1404c442f9b6e0ed6217800505061a7a02ec3b3085e001416282c30506017434482f51cd23a9c722815f092639f41da86ba89270a0c002805d0d120bd4217855b1d563a9c1d987750926144428d86e705fe33b2249c671007a4b2c249455b800a10bc141805d0d120bd416180730eea17f43b985eb0da2156c29684fb1cfa146452391810e11156e1d98005058610bc141805d0d120bd4722815f1d4e0b1473495a70d1e47f41dac8990f5e026410d85771d4501761d98005058a0b0c03982830c7a0ed43c786af05ea569c335829d00ba156c35b8893113243dc3d786bd1cca39046c3815f1d05156e7288e891b2e057c01e851900c645ea02ec2f50cd6021c11587910b5201747388e652522355202ec7ad02be01742ad87bf0a321ebc9028e8880bb217442d87b1113202648fe805c8f5b39047308e5d0f5a354a3dfc55b0132146410a8d588f5b1c44a7f422b8912061c019822b0f231404b97422b8be610ac2d3822b238204f4850478f885e36f235ec03d25b50ed6217800505060ed434fc68b05ea36f21dac6bd0c7a0ecc34f86851d1a565444990f707691a7e35e863d076610bc002877505060bd47598e7d257e00f4a5d889319da43dc8a985110d3e3aaa17ac7750ee6122417a46bd885e00143ba877305063a9c77084890d5e1e3a31ec3b3085e001416282c30eea1dcc141868f2b4e18f435e8ea71dc212243c7c6850cd11af600282c3058a10bc1d9868f2b4e0a0c31e86bd0eea1dcc34986910f1e057c3c886850cd2122475786fd1d6d1e4673990411dda1aec449889921ee1ebc7528e831daa16a46cc478f885e001416187750bfa10dc2f985eb050639147308e5509121a148b2463d8c7a1af67328e891c8239f4349815f1d321aec44c87af1d06361c2d585b48c7b18f401e8519092620ec87b885911261aec728815f0ab510be039842f194516a62d485b4885f10bc6e645b58ee61ab41e78750800b36ac00283b380e6328a1ccccbd09ca32fa002cdcd0732001426b80650b6900161cc90ab11221fd487b8dcd000a1e3c24786bd1d760ecc274913a8f1f0ed474286bd89d6231a002c399215622443fd87af1b9a1a5c00282cf0ec61af435a80650cda19bc6868e5d1d663bb4274924b09e2149c68246bd800a1d8c1cc90ab1122373434b8c928d3f0bfc373439980ca373400282cf073213a426b859d9c92494c8fb8ec91d3e150c69543999b9a16741cc88c68b3b00f42ce439980ca00141678dcd073236bc44891f724a63a44691854325a239f22cec67124c643ac9c44399800a0b3c6d780651b9a1a5c00291f70b3a3b240af869f07320e5c7778d6b0cde00e4351c6b7248e331a34fc06523ee494c69c868b090e1a5c93087750bfa10dc2f985eb05061af477891651d5e4b1492580991a02346c77592231122457435181cd1b3a01f434f46bd80ca47dc9298d392b4e1cdc8f686b11b3a020434f8d01258a492a34fc0651a36032c775912b2446061c44c8d6b0f5e00e404a459d9b9a1aec6e6806524ea569c35286a724a6349c75a8e9f23da057c6c592c500fa0194925809519da00e406593971ab90be63538ea6800b00146e6405d842a359a002cdb1000a01cc16f805d05f232ac65a86970ce21674000806b19321ad434b889321ee01cc65e80732976454c64a851100aa0bdc320c16d235d1676039933d19721a5c3b9859d112242ac04d9261199a0eb4af7459d8ce21a5c35a42f985f210be26b86bb09ae019c93a42f980ba36c40028283085e386403282f911aa12562748e8085f339f43b98e9905f216ac35592430cd61d4426183ad056110be2718c9a876b138c24a42f98eea17f421b85f30bd63a6473e848922c901766d8807305be01741da842f0d3e0014320818709ae0be42ce80370d7a19bc76d92c523fd1af601b84d72712233c44c820704361ebc3f9925f00fa34ba34fc5810c81167603982df0b3a569c336866f1a0a3bb417b8529296916766d8807305be01741da842f0c820be426b91bc85f3019cad38e2505f200dc67082f7078e38d4337888d1122457490e8e390d4a38ec71842f99c4a086c2ce88cf05f219bc1e38e348c83135c03386411c4a354496292588c831af426b80670956569c03984ff2412135c01c86411ac63584293869f1ad2) (ReplayFast.packedGroup 6 0x1104aa6877d08d61c8c36883df265224c2503c883106a21e44698d61088255343be846b0e461b441f29329140d183e14784890916183a4f3ce23223a458a307c62b0c1e151a4d4d2d710f1235e21e88d6934335ec23548fb9a3e25044d08de91479235e1f2846a91ab3a2c8ea83191f4918c631086308caf235c32b466381120b8232bc01f11aa195c4d4828f0912122c6e08547022a187c4448e8a8caf0a3c24491a70cae363c47d4657851e198c32b8489090e152c47d8e970dce13ec0b7870891f71224147854b022a279c47d8e8a9b7704546dd4e3b88960d5c86c43e988ae0fa271ccf7920a2418271ac459068a439270ecfdf20860c7c7b74e158896439a6e0c28f0912152a6ddd6d12ad918ee22d863a9b4303ec1804d9d8c2634f21f4c3e92699365e1b2840b05c1360e3c5876e9aa3593c88a440988120d2c88d4d4582720cca68fc28f148f1e2c510c3650e1927563c5870a92c310d451048cf899e13a478f428f919e007e147801e921f174c8e8479b8f161e6a467c993121e235446786e912c2275452390b119c127564b086130dd212242a989a928623e9447285b90fca09ac13481150386539c4ea888892c31ba44b0490f919e1ba44b0890e9a1b1e2c31d4ce7889a293e22d8a4d86ca4662487c90f0aae15645234a43a7a637a24e6c4491b0526ee6a890bc919f233c4c9c6e91191257633880492689233e2458487119e14b4b7d89930b961ba424488d510d6257408a90988c6304d431849938dd2264c2ac85cb12c225ea4c9c5cb11e525867d288fb8b725132467c9cd1a1a1b8c4b08d8f119e23943f2899311f6543c37c89ba94574374a1849cd8da21b8c68689610dfa1bfc96f8a2b139a1df2515c8d111ba233a4e6c44113992886002830293cf172c4ae498d800a10d421183450605255622690e6928f182caf64473889a11ca48ccdf91bd1237e1fc944e911322244a348d799ce1224243900b1a3e4052444c5bd1499205621f94b88fbb1104a5c462989ae3c822bdc5bd0af637a229dc1bd0a75162e3148869217915ee3ee862889fb1d542e681fd07ad123622f81e3269900c639985d92681009e07d8176803f007c44480270bb200c21c9c3710e663c5a018d61d1486007c510888906ce10144aa8031004e0e4c1f185cb145614f44c64393811225542dc961d148611042468225011620bc2354031a51e279a013c489090e338427e8a4e803f279c1bf848d0062007c6a283930b160704b5d857b004d162e24484871f163e24b558f908af7122424384530c1642342bd8ce109f2293a1c9cd452c3a290c4aa83e506fe11042468d97004e1c8c1c9881511ae5532013c48d0912121c0138f8b1f123e442c58588804f24644aa8489004e121c46f85d5246e293c0478f091e0e13247874d979b16279c1bf961d14861234018801f12aa0f94b5d898d0382598c7c3836d07f228aa6c9d5c32399363e24584870c1a03f42974d8b8bb22752319c0fd2765123624685cb1319162e26485d5149d123630581932572290c6a28955090e12346c5858b0baa14ec3b1875f149e28841f286328a77121c246860b0a750ff61b183fc9b17121c24696a49b070fa49784d7d8c1a51026a2c5d91a8935b631096d89ad302dc1204d67a19a09526b0c4412961356622d94249aa321a43174d19a0663ffc1c48fc293ab27546708487091a172c68c897a9a8b33844ea8a4e9a8323747854d3d8aae18b269cc1c3211113f605c84fc8c0b181431a4d3788b64dea178c3ff05e1349e22c916a9a3306c4b524cc58d2a1ad264cc5e52119243634890de91bf00c400f8487091a160c30581c08c6712242438cc48c631184850428f851e172ca0486070bb625ea147c489090e237c3198631051e36ec2628c988c6712246de84c91b9918c6486848b091a338431886330c0133862448688921b237c244901d19c2131c64c903691bf243424484871b6e404c8048db5099a237c80645cb8b96121c686900a8b97172c6868d191a3f13248104d1989124054686c5cb19cf12242438ce72012133c8074ce7898a136c80c4ce18912121c80984c520393336271957e916b22d47254cc7889e4d82662d06b20d213248374cab84fe0a0420c4c9f86924cd264dc449284d32666e08dc311be40aa2e5c5cb289a17542e54c9388920dc41f48e4e94230d64149830493ab122424380bb09f92436243900a91bf18cc31890c491ab12242458623026e152244dc44908f1222648c80c31441217622388218fa6234ca788d3e8b97122444d8a4f104224342e585571112291c470885d234e233e37487f98c261e122e5c89b149e172c309862c8b97172c24388790fa6234c3fc4889888e121c3e988d31a7e37f406b94f10da214c452348218b96121c24688210fbe233c4448582919f12244358115026e38ac4d448c78a36146441c48b5a1c637f2451c489091a1e0c39b93109137172c8e848898b0a21fe391819329dd172e2e985b90b96293c31588790fa6234c7258d3f251237f40c980d713aa1b442ec8723128e42f496c8a108b97185c52685cb0c26293a42ec48b090e51f429788598da220ee06b8839aa2237f2410c8d30fa6121c3fcd2892722392a3f5c04b294d1efe33c87ea8f6348ec26d90ec8c8b3b1c32286d68f5b01840aa84e90129083e031820e8f3f019c01d8ec2841f))) (q (ReplayFast.packedGroup 6 0x373401a8de3000a191403284ab092a1d6c7074645801236aa255c691000a019493090ab112245e424a87611c15125633982b08923328c1ccc00307310abe18f806b055d0e6616a8dae806b378c00180351ca21d947608ed309ce0b5466040359bc6000c01a876505aa017201ac0351c9108d63808e511c9208d401ac4e5006908d63808e51000a37ac3398e130d2e17cc21587610eb61ae472e8e611126224488f90ab0df647b46a98d81030e08a411a807707f21fcc0fd8e450a86428211ac893223e39440028deb195a039e01d887481cb0014339866f1c1501761cc84e909d63aea004c0031bc600243808dae8013378c00182c9005a396472886911c92002414282f5059a32b402e8e410d061c2202ec0051bd619cc02493450a3239543408e5d19ee00d63b28e4c80130b247288e4909d20b3465640039bc608d401a805100061b4429392010a221bf402e82cd0bfa17cc2f585f9001233e467884e5124d002600280e500123f042488dfe801301040738ec11c52057418b8cff068200243d9880a81cf0f746d5936d0fda20343da87e92156010418b91f7067e002432380e681cb00147718e071c6219cc9b686972625017611a80030a4e378c37e80051b4e37546e687f119b1000e11a8035092a0174166800280bb01442f9842b2d42364405e40039bc608d401a80e500ba0cec17c86450956344c00186e90ce62eb4a1888e50fca38acaa28daa8c8b017411a833b05f217f42f985470a921ba408a90991759125624a803480bb378c01a876500ba1a222cec5eb0bf24a8202ec0e506760b3402e83b500073b0477086791c5234cc18a806b02ae0d044058809223e1edc001915880bb0b3402e8e2109ca1d94712405d81ca19cc255805d1a5613943b28d2e80bb1a5c02e44ab86760ed2072c0051f8237fc072849189ca24aa072c5f90bfa00142f985eb1bfe039494d8e030cda0cec1668de72a8a34541dac5430e1103960028fc1099e380c33691bb11220b349688de6806b08d46f18005076a12440728fc11bfe380c6538df702be019ca5480351089039625580e50d76224c448911f22ba21d4000803b24ba32e2255cec11dc23304753815f0cf213443cf44918dfa00b21dac2351bc6001424883b51f8232f4339803b10ea447c44986b50d2624e21dac491076a0cec17c8ca3067613a40af8aa124221c22248c491076a00146ff8ec11dc2330433c815f007645643f487ed215622844068341061a167428892251dc6150c3538d330c8a12aa2cec01f00ae0cec17c842309521964329859d1a6602040658e5b022116761868315095738a4043867689230ed419d82f90bfa17ac29984911d823b846608cf90a3a057c5518caf0e1112461da833b05f21244255859d192912ae19d84e902be12aa2cec33b02ba12ac27484e5120512ae3848caf15411246255833b000a3f0465e8cf102b24db46cd87e9061a42ac2488e21010e1abc33b449180ca16721dac33b05f200143ba87730d061b9c79182da85f3001421a84230602149c4b042359b9a0be46f180050eea1d747e08e8100921bf47648691046a12444ae85110dce1a0476583b5126108d60028fc11d02012419d843508460c0443a87ed223e2034449924f2b7e34742718cbd009601ec11a82cd017a38840a58317068124e63ad8ecc92631d9475d449580f61252493c76519e5240e3b28cbe8ebb0be46db875d11f700146d3475d9bc6136c33886fd1baa493c47988928cef0fe488942f99bc6001417c86770ec21a3233bce890922007c74480051be63a3433c8e810bd617f429684350676108c18187750ee630644e8851d0e1219a4a928ce9230247a470c95451a4512463b28d1c85f317ac2fe852d1bc6001447d8677124e1a343ae82f909223f0402494a289230be400284db12061244705492b8eca37ea17cc01f000a10d419d842306061dd43b98ec10a3230644ec84c50e120be4334475d803e17ac2fe852d000a10d419d842306061dd43b9868f0cd21d74760851913b11d7614286930d2e1d7471085191489249e3b08de28ebb136c68e875d1d99240e33b8049260123ee7628ee109b61d8400f8ee1000a1dd43b9868d1dda23ec34786970cd20a1471648fb800a380c02483b50eca3b52479d0f725f523be8fc888c9147053c6cd483f8ce620fa444c00505b1195e0268077044e02f2307c8932711062e0c590c7083642322e5c43f04ae1f4c0df95168a770f9448c448bab164eaa244c42d083e0e8207cc01f01da03e2243c01f01ea4792196c0e903810a3e00f8685298d09ee00f832d04f5007e6c5801f0b96122c2dc8ce1051e51344bd428f891616e44a38723051e553446888dd0c26122c2dc8ce10912121c45184f911110a3e24585b90b96347c4a089730b7a28f4ad6894714161c8c222877b11a2426c147448b8b96347c29d89730c16183a147c28f0912122c32b85468c1f347c29d860f10ee426c2e58973049223cc47d94370be623ba479c61f11df0a3c66a46578c3e188c47d453b8b96195c49388ef11e611047118883106a11ac1f2853b1205249e49589272dfe5bbc2208e231b1a220c39b88351ac211ac4e283dd07ca0acc22e9133138124aeb7f833d1c4621e444188d3106a24c449584412a9a1df423587230da20f9499489ec92630a3cb2b88791106234c41a8a071272) (q (ReplayFast.packedGroup 6 0x11c0028775086a17f43b984230be617ac2d480e7230219ac37e83030a9208d493b8c1913a6273c0be8cdd19da33f46788d090cf61a543698893107a1ce4256417d800a05f47e08e9f1d8a4db434a912523f905f600284230862146c28e86771ce6380c1d18eed07122ffa073c079008e0a14073817d0d76224c47d911f046a1fc4672914d19a6336c2bc8ce8846b012c9a1417d800a3abc7038e750ce64734449911f26da45346808d6b00961672073cdd50d7636f4448915d243e3442036c2cb000601b402f8de31b9a00d4023875f046a05f42d480e682fb00142188423074208dc6ba8b25194608246a440e7800a039c7348df71d663ad46ae864522f1039e0728005239a224c448911f22ba0a746538cb1229a3272036cde30006373401a85790ebe011c0028dbd1b4e36dc1cc91c480bf378c0018dcd006a011c02ecdbd099e370a016c6f91bc6000c6e68035005a011e21584310d5e39fc10185a507aa43f437c875f086239fc2d2842b0d5e080c1ea90fd010e0a1417a805d0d06001421a842b069e0b8419a8139246e08d46a48dc31bb236dc26d804680bb001421a842b0d1a3c441a782e1066a014409c80bc806b0abc01a82850006017c17a86870eda000c1578035050a017c17a8687000a10c421183a30d0639fc02e860f050a0bd4343839911f5017e00f828d055e017401a82851b9a000c00287750bfa1dcc2f985eb0bf2039c94d869502fa0a4419686ad0cd222043358235239a016c448915d0afe32a42588d79194e017c03691a9079e061c1138d15299e443a196c5f90bfa00142f985eb253605f46f7876d0b02353410c91610b850a4601a828d01ce17e42fe80050be617ac94d817d00060abc02e842308620a4439b85ad18c60e543b64291803e00d414680e70bf217f400285f30bd64a6c0be8dcd00ba0a143ba87731c1e1ab4334866b095905f6002858f0b2a165c70785b51af1039e00f80031b9a00d4157805d050a00143ba8773084617cc21885f90ce60cb434385810cd20e8434786ad0d7216b4449911f01ce318c14882bb008a31443a08d6e81cf007c6e68673000600d402e87730eea0a14157832d0d0e19a42c086ad051a039c0be8e69070e3572073c0e71cf10cb600f8003006a0abc14287750ee60cb434186690d5a1db2196c0031b9a19cc01a828d00ba0cb47398eab1dda1a548e683891126224488f915d0eda0a442bf80011b3212c42c785b4865b0014218842300060e8c6e68673006a0a34157805d092211c411a8695239a016c44988911132447c8ae87af251615fc6d8801f050a0e248c78d051b3e33240418187044e00cc19680bc89230014218842300060e8c02e8bff06b62582146c2af00ba373400180051bf639bc339875d1d464734449911f229a358c2c0849105191d760028dfb00060abc02e8035050a108c21882f51cfe1a0c34383a309221db4307c74d21fa564c5ff42af80ba37341578e85259200146fd911f11150abe02e8dcd055e23ec6db8dbd0ce6364a157c2af11f5167600f84370856032c0b590a304e50abe01a805d1b9a000c6f182af050a0bd42ce86bb1126226487b87af0596021c73f86af069e0d6c889937d196a086c1078b0b03d6361a2cec66b1cca012438187011ce639b473a85190d224d12157c05d1b9a000c6f182af1cca16747328005086a17f421185eb0dfa39b473983030a5a146460c459d9cea0be63489302855f017401a8285055e1abc6ec801f0eea57ca157d3991b6d01766e68d1d1bc6000c6e68035055e1c8c002843108460e8c2ce8dfb0922017416582f90eda1e2439b8d8d1809167626984e51d3e139415787231cfe1674764876d0e9a1be487e459d80ba1ba414282f50d060b2c38442af850a0abc73788bf1cee137c17a86871cc90abe14282af09a6139426f859d0c1e3b2c33b82f51d3d19de34386811d19167627284d3050a167400f87750ee6567c7598eaf0d0e4602307c2af09a60014348860f2b3e3acc6fb85811aba437c322d1252299183e15784e5050a167617a8ecb0d0e3472157cedb1a3a007c0028dfb0ce60a143ba87730d0e16043348d630d1e4c5201ac003000a0b742f585fd1bc6183c381835b06ce0abc0018dcd2b5600d432285330eba167433b475d80a219da322c4230bd6012c84691c8806b00d432242af9bc6373430795ab0e0200146d38dab1baa344433982ae8cef371c6d58d49250e36da322cd751b5636c49018dd08c1f000c44444ab906a12561ef846a806b01341138034892339bc1c48eda87330e646d844719d660e24734446987c642721ccc3891bb108d600282351bde382c1c58d4c846b45a41c4838d1aa9039e0028e0f070e35ba01ac07706ce02f2004c0652309000e6f18dcd00061d8407240038922378c00480351b9a36ac00280032712224c88f875b01ce383a001cdcd001200d46d5860f000619146e680091b561a5c13e911f095620f2001c01f1bc6000c0048235006a125439b839907ba00142f985eb0bf223ac16d874108e2292c51787610eca103c22084690b5a16c44a2882d010a42743e988d3134e58ac84f8d13027a441c4bc46458e761252255cde30006002411a80351b9a12446d58697000a1ae444890ab1a061bac0738e06892b12446e680351bc6000c0048235000a12547038e310ce6019415844958922) (ReplayFast.packedGroup 6 0x160479d8f471e9202f47a08697098644648be4cd5850a00740128283005617ac2118da71b563734846949d0ce61a5c1138511017a130c15890ef1a6a13cc6db4ccf87f205340a5801d050e0094144828300563d2c6eb90031bb23f1c08487e90f3e33547f98ccf087209647c98387137d333e1428fdd08be1174b348ccf1ed93356015801d07f200940a5814d1e9604246ec82851fba0a0c7e390031bae0a1c14483ad069e335422f8d7724ca40ec21c80bd0d2e0964261931d1f2533561428fdd05063f1cb348f6d00d640ec3398697257a1ad2669c997023e27aa667d5eb062a27ca4efc9bf1246066c4af47e98492333a0a6c3f9029a052c4ee89b90fd2117c4c79669023e3d723f4c285029a3f3c1418fbb05120eb41e983d113be1fa488f90ab112648347fd924309864e3c80049df808221d4800414d87ba05344eec34f298905361ee814b050a00740128289050605344c7947b08be35dc4ef83d3124627744e48cd3017a365a4eec7372bd6510a0a6c9b907ba052c1428025005e0a24132811f2cd205344ee89c919aa0f449bb83d293bb248c6878d11003a00bc22b90d3089a11244af81c1137e066c7a9414d850626e408f814b04ca59a47ab8d0f1a2233741ee80d719c21d344ef93670fbe1f4c0a689c908ae434c226844912be26fc1c38e4a829b0a0c7ab82851eb2052caf58f5b0dfe3d8c0a68f6b1ece02ec1ec867313ba3d82670c9b9050a0a241e984570916272266ec3dd050a0a2466e8d77131e33841e9845708ba272424589b899c30f741428cdd05063384671c0bb05b933861ee8285051233746bb898f0e9a277c30c87370296338467189b92cd255aa671c28507ba0a246bb898f050e117472381c304d21f944729531069e0cc2670c3dd05120eb41428cdd1aee0094330874d098233844c783dd0512197a670c98f02960a0c4dc9669023e3da47b08f57215a483266ec3dd02960a1400e8025050656ec4918cd387ba0a1414494c5069e0d944dc89c90bb6278c66a8cd307a5335622f848b131d334e39b874d13be16f46c64ccf88ae113486943c386da0f0a664c07d010a21aa660c0c315a932fe30f84b31f4d32f6ade8e4a997337e413440318062448c3e04cb586e20fb41d24cb181c202fa657c33d29b650a2656c43f11c2239447387d30fca20d412b8e2b029e11b2654c5bb0c5f15643174ca78aae52e2651c1cb0b7a455264ec137252d3256374854a94b7539c2a581c30dd24b32522c623147b4284abb83ce941715ac0f785b0804700a4011879e940f16f467a49ed88824fac23649d989662252147c2e7065e43441478300939f0b9c077813f285d2716203823a938310fc6b3916292f71f4c469962a92e7064c3e98e4a92c3161c754858292bb1b448494947a13642224a0c43d2c9124e63e988d31c96430c3bd40a5816202940194931a3de4762495c74d03d65602335cda71b4a19ac338805d1f790ef6338806527160ef2493c0cb00a6007a481d0a111f7106c13048eb80ea05ac91b48c58cb60fbc1b8865d0ca60bea45fc2e721ca106c18148a580d647da445c061199d2226929917f27350ebe36486a701cd05568148f6f02aa3c4a0c2c185075e20043e181d8908b238447287d30fca2112440c8d111b2426c3d3884584d6067e725819f1a7d21063c4870c9017126c081852e803f007c8514791803e1e423f8c01f28d11ede00f94588f6b007cb6b47b3803e5cd23cfc01f2df90ea600f83a885d7007c175475d803e296a069c01f01a51bce00f96e08d27007cb59468f803e5b4a346c01f29c11a1e00f95f28cf7007cae44677803e5642334c01f1149191600f96848c83007cb44460f803e56322f9c01f2b8d16d600f95d08b53007c8f345a5803e4be22cec01f27a9165e00f92a68b2b007caa944b1803e54b2256c01f24ad124e00f91c68923007ca674471803e4ba2218c01f10810f3e00f8e5a8733007c6b24395803e38fa1abc01f298d0cb600f8d208617007ca0642fb803e4c6a17ac01f0de50abe00f92c6853b007ca424291803e4412146c01f292909ce00f9106846f007c9ff4235803e338a0bec01f2325039e00f86688067007c01940e58d2e0194339803b01ca4984073809707c24ce49c440e78ce646fa072c6970ce649ba038c2fb0c8101b69c38008801f003c394405d80a201ec27984c1198612a2023c3ef226500d60af8492805b1a4c9334003806a378c3ac806d008e000c6e6802d006a378c00282d91b561d7c218842b07a636c46ec805d1b8602042748ca302de576491b8d751d7e3522036c0031b9a00b401a8de30ebe03943ac8dab1b6234441858ddc808f00b401a8dcd0006378c02380051b56369c6d88d110ce601ac462806c808f000c0168005008e0b72036c7591bb9017e3099186808f000c016800505b201d40018dcd005a00d4002842308620cec0b792370742011c6d58da71b62352434b914d070e447c62c8893257e4fca023c0050862108c1d08da71b6235241c3835717fd00b6001800500da0b84036805f005a378c0018dcd006a011c073817d000a36f46d38dd51b8635d43398071237105f621585f300f200b46f180031b9a00d402385fd086e15240be816b04e505f600f8005086a01b42118de30eea1bf418187732302017c0018dcd006a011c2f59277183205f466c40e7803e)))) (q (q (ReplayFast.packedGroup 6 0x16f446e8977130a289e3c1856313bf1cdc8ec498f9056426c46e8cf89247274449194071311248e49187372e11248e491896b05061f042ec898f0e46103c3b649d1867619f24c7c96712c70f7c4afc441219e1dea491c28507f60b744c282891aee256430c84411246070c4af4923850a0a241e891c30836258c4918e530da25a3a4afc269213620ac155846c92470a141eb873728860cec3de895e91e70cec084c1090cfb103ca624109850a0074012802f050600ac2fc88f3298a042420281c1131e248c3ad82db017a130c4ef8f931f223e047ca8f350cfa332c9ab498f805e00740e089d091e717e400e802f11e607044c789d193be3e5a4c7c5f911e600bc00e81c1050a0a0c491898f298a0b6c1ee83f9017219943308659004a199c2c487b50c12427c26086891492250c50693a3144d263e3b294c492471d84a6245f98bf223ce20294c48bf30a1400e8025005e0a0c679890f0bf22744a6289231fee3f347f98fb90eb619f47fa82db1fda02f426191791126224447990ab1fca47b4a528f9f0fe63f9a491d4c507f20f74af582871246270c4f1846b1056426c702910d131d27464e8890f13c5274667989bf13a2248a682d68f11b620d42358d0387ba53124e8c28505060f9416d80b913a234062e094e28bf3531400e828300561d843ab87631a0617e4682810d1a0134162618283092e3414831905b2096417c33f8cdb1c6d341693f95ea9a070a1414182db0cb2007405c8d0301fa05ac2548fe1207e3fdc809902b23163dc2681c2831a0348bc2c08cff9f9640fc81b91cb202533f6ad1846a99f338acaee943099ef0c7c18c904e99c30a14143846119c133ce21e89be92ff25fc4a490bd142924d6142801d004a0a0c16d80bd2776175424b946c84a7094c49a4a059392248c1f189c2926b281451183e5126933c646e882306261e12676c78b274933a630a942899cb1ba471c8319062e3dd2385c6e90e15338609a832e99ab136c9a24cd388165312667c2870512112c3de9721087117e6142801d004a0a0c20785f893f7102c3b847fd88960074143828300560d7c3fe87bc83fb0a14012802f051207f4ad9820093ef070cb0d49dd8fa6234cb00967093630f7c3aa49ad850a0a248f549a5881e4fe216bc40f05ad20761ee82aa85af02d416b4755acca4da2302c8d30fa61114b0095fd20990e461c88e4a8bf302f416d41f7850a0a2422f81f70e9a0f6a2c6c3f90ed913f685d88d685bb07ac2c642b18b5a16bc39b81c323410aae19d94c484a7094c1f083df1279094e49683e31411053614482830e660e8a04dc14b050a00740128289050600ac1d6814d07f2026c39182ab04a60b741e884fd0f3e0e9c08482271e723cec05e84c30cfa3d2435d82b11126000498744fd84a626fa1cec11521a90e1e142828706764f8a16ec25301361c8c1fc82831a9e26fa129c09b0e460fe40a6814b003a0a0c01582dd070e0424086860d04a6171424b93b484a7052c141814d07f2026c1c382ab05ba1c8c00e802b0212043430680bb050a009401782890a0e17541298265092e160c0fe94150bde470c69286fd0ee1094e00e802b02120434306824905063464302839d04b2125c2c185f921a6117c129439d80560074991810c870f3ce41c48f3e85bb052c01283f9050a0a24155801d017a35dc04d8387268e089c0f589dd05061c8c68c814b0cb20074b3482dd09fa047c4d289ad0b760e744d844fd8cb200744fb89fb0b7627fc1cec5890c0a12a21c3c3f9050a0a24155814b003a009405e8d7701360a0c8e1966905ba263c08f89b885bb3d741c48f5685570fe4932409b87f20a1414182dd01360eb40a683f9199e0e740a5841b003a009405e82ab070e08ec2c08cd4870f026c0a5801d004a02f410383ad029a0fe41ce845f08ba106c33082890506089c0f583a1098213f43358f3f1e6a3d0c79c8387103919ae00e802b02124c1408644fd829659a414282831f9e3edc7ac8cd31f050aae142801d0eaa4d1c1eb409b87f2333c1ce845f050a00940179265017613f40a5839d08ba0fe41d6845f24ca130cb34828501363f647ac86bb112219ac8ae84f301223f4a04dc14b073a11741fc83ad08be49942619669013613cc155920720310aae34b86bb112242ac906926100d63d8204dc3ad029a0fe41ce845f08ba052c2ed92650176130cb34801d0056026c34b86bb112242ac930806b1e663d7c086851121dd026e14183ad200240b47e28f67201e01ac66d87f501360aac81e811f0e9a094e12989b08cd7130c670806b0cd613e2670c28505063edc7ec8fd119b3336c964466b8cc20a0c34b92612156224435b92ff0cd53356142801d004a00ac05e825f044e042479b8f3b1e8e3d04037917d1e91334e1c38cd2873b333c1fc814d02960a1400e8287051200ac1d683d307a233540848cd919ae10e479f82831e7200743aa8f4724ca3d2466e8f35073a089c8e94cdd870e453410c912e99ab0a141fc828907a20f4c0a6814b003a0a1c01583ad04921d343aa94c524ca0cec66a84390c16337412e810d19c21fa46724ce1850a0a0c261849719d233847e78fb71f064cac7e84ce9a0023f14807932b1f213396142828907a61cdc1ec8689145a510c5244ce18d2e130c24b8ce122324b0a670cff91f7a4c747c44cdd850a00740128259044e) (q (ReplayFast.packedGroup 6 0x10040a6402b86760a1c141844b0602035c3de86d11072259c22287fd0efa234484d844b279e1e2c487891b08ea0d744c4896b1c0a2562012c28913ba0074143828300560cec01287bd060a424c21d845301ae07dc4b78d3f0fb6236c944872305ae042c304867d12690b5e19d8283060a035c3de845312de34fc3ed88db050e424c07f92890e46243c51f896f0cca198432c8285003a00bc333828305ba19f42e381c105b6162405c87b483ef0c2406b833b11e607dc05f824301ae0a141418d3f0fa21f6c46d928907060e24411830f1f6d07de48788f3050607da012c0250da20b5a0fbc9ff136207dc4f742d78676110468240258da20a244ee82d701ae274441c893112de28cc07d8024870f0cec368812521a60a146d58de3062e1bf46794025803a009419d890713e6286405e82850bb628fc2ab8fd5062e232216bc6d113ba0a1c141833b0602114c227896f141237f446c87a7217a24f43718a3312fe0b5c483428993ba0cec1c384af0e32173c142801d050e0a0c19d8289117e1ef4182841b08a6035c197919712de34fc3e881470a0e15142a18d0713390a264838285050e0a0c19d86d10dc628cc4bf83012be20a24468909b11ba33e4886899c85130a24141877d0eee111439194a1141125fe21d84530efa59144b7493181ae041c41c896e8e3327741428e35126228744c644af870e2774142828705060cec25785cf1c6a24c42258d27131a0c0437e897e8b9f0a0c1438a0d19c225bc4ce82850506599447087df19f112be1c389dd003a0a1c017828300560cec2e78251095e24f4b3288790a521f6c46d8dfd25121b4439183052126042c0e08609121e427c51f8a07147114a614382831a7e42f406b90c9141112be1868285003a0a1c1418e351262112c693898d00060c048cb84c30a2214a42a182850506288c2578de70e323862511cdf70e3239f22e7c9dd050a173c37c8e348b9f0e1c4ee8285003a0a1c012833b12de114c3de8a19017a49fc37e83330662595c08a846114462674ab2912114721cdc30f85ce94330a1414182da870f277419d8d0314320cec1c3841b0f7a1b443234a1d8dfa378a50cc33b11e6114c50ac7bd0da2482a4d8c43f136128362298da0931f263c23549dd8676265e8d28996935b38ac18c943092ff0a147f082831f9605ac8158f15207e00ec339897f099507ee20781fa932f04244e4497f89d240aa020c041192e45622e7c025005e12cca4085f70b6e47642e781fa929b36ecab689499ed60c5c7ac494392de282400e802f1f0a24f240ac43f0c2a2054236815129ad24c622c8345199d24b621f9504923f002c06148e9888634a240ec4b31261181621f846d105a1f4c12b453591e625ba1e9c4472a0a0e349f9430984a6282216eca39050a53e4a628a0907ba0fe42078a23127a073416e42ab8e4e1c9432841f791e6094c00e802f03ee081c1f2819b03820fe47c341f783ee094c479843f05060aac18489dd105a14d2184c5c70ac610fc00e802f07ba0fec2358cfd0382247c4158723213e179473342ab84a623cc0fb96430c2610fc1218285050e0a241418fa10f0a1cdc29a882b105a426c3e988d32c02422c69f95fd2a9a064c1c280d70556208c1fd83d307ae26b430290490836070c184831b21122e9229ac43f103907de12988f3087e00740178d0908be07dc0e082ab0a6a1cdcb218fa091031f4c43c8a068a6b0a1414483d307ba458a16ec19b0b7a32f2155c82d10661f4c4698829217a34fc4a680d70c2233d431685b90b7653c44a196051291094e48788f3143a094c155887710f2220c84d88dd0fa6234c41a908b2a9a064c39188811432184416e892d1bd2265c22f828505121e0c8b1873707ba0f4a16ec61111d209e41038d09132e09ac844806903a2067a155c25305ba0aac39194ef0a6a553216ec285003a00bc0c981c121160fec68487d105ba265c84d88dd1432422467a88ff8b323ae2155c253087e090c15582570fa21f6c84d88db110237f450c861119ea281c31685bb125a283468493b9132e285484485130b262142155c253087e0aac3e887db2136236c4408a19140e344c496488183ee158c2e3909f0e9a265c2f28d390b610aae129843f211614d41558dfc8a6b23a4142827911a2426c29a820707f6342416e899714321854135908900d20744440453591a2426c46d892d140e28640fb89971492082c84442ab855624b45038a192c5607dc30489971a2225fa155c3fb11fd094e21f84650a6a0f7412982ab27e611b44f695050e4620b441981930fa6234c4148d3f11ff343c6898a188a6b10fc67e846b0c8e02fc391882d10661b4406b87d31052422c0c988ff142a182429a849712f6283450c8d158b7633d247fc43f050632c44df88ff06c21d52689c61119ea16ec3168a0d29e24ee450a4d0fac5617942f586091a1e28544cb8d118a3a5b32687c24b0cc219640f285c9047a162402e93d6903b11ac40e846c9a130a14144967699e70a1c1448dd31baa10e2665c36102ed292621f939c930b0fac9924973a7e644c4391882d12e60e9a4bbc3a310fe0e82491c4b3000523ce491891b121e2624524896b11e616e42e085bd12ee26142b1874d23b123ce22082870506388cb7f805f11060cec47986d1106a424c46b89669493184c22083e31ac2538c41585b90b82) (ReplayFast.packedGroup 6 0x10681e8f95206a00e478980171fea0104022c2cf1f91010610b8d0a807340d401c8fc90082005c7fa903d1f2a0b2c16a8fdf263e4012020d03d09ca40a201cc01705a23fd200bc017203640f481484cf207a05b42bb90450cde005c80d86950d6e224401c80411f92005c022901a82db00e400b901b00823f2481e903509a61aec4488045858e4b447ef4017807201047e480171ede376c6ee80450a82153c169876c808b37746ed84f32246182433f4039802e3dbc81e8f951bb637747898039008a05b480d816f09d640d42ba867e82df3c4c7ef8065207a40a40af80950f5642ac2178a1882db3c4c0228fdf207a3e5401c84d713fe40a2022d03d008a1ebc44c937f2051011681e80411f923e5481484e902be026410a82c52009010600b8f6f207a3e54022816d1a623c4c81e804102de406a020cf13207a0d042a18040868313a4814416f89ae212a0b6d03d10ea447c449816d02de18fc80d416fa08240f42a1816e82db08b47ef86731bb6377434190292376406c357805c802f40f40b68fc90ce6005c1a08f1309e6406c814809123f246ea1a0c017098605b47e4903d1f2a01149c2888a80834934821401782da3f241168fdf207a3e540228341061a0c64821801720821a8c88f88930a4e3c4c0a980408a4f3e54022903d1bb6377416692f7200a0eb431f901b2a76149c2a78fa9208a082c9a9463f8ce63312293d005207a3e547478cdd2069010681e816d1f923e5402286a30fde1ebc1168fdf1116454499d84eb1f52406c7479034802f05b47e4822d1fbe40f47ca804506820c6482186a9061a19cc19d86830a4e3d340a780c126da01043f785110f5e12a400b805122263c4c1709151078a3ea21a0c8a31e9a149c82086a30fda20341a08157205105be486904282db40f47ca816d00723c4c163816e82db05b478982c702da3c4c81e816f9fbe0c5492987f70ff642ac4558849112205bc81e868b1bb6377402e86a70c7e410a0b6d03d1f2a05b410a9005058a3f7c92987fb0f5e1eb4814416d82da130c292c035205105b69cd87ab22ba22247ef8ddb1bba448c0b6816fa0360244814416d998639fa0adc8a1117101b61168ff500da3d3402b816d02b63c4c0b784c309ca40d416a8577268e23ac4e8900482df01d41168ff502da015c34b86730d6e224c448911f21564b4480d84f3017a0b54802914d267e1a720adc06d1e9a08b47fa816d01963b44820803b09d234c4911406d82de3c4c274815b00d905be34b8673045a3fd403a816f0a4a406c267867909ee40d405d82d5200a22bc98e8fa91f2a061c3f9467980a208b47fa80bd05aa401433c90350aee4d1c91b89d1a08a3ea475f8f948cf31a5c457931d0d391496028822d1fea05bc03a86970ce6376c6ee854309e6410c05e867905aa410480292010a4a19fc81a84e5263a5b8c34ecf95044e3ea233fc56f248908b64fc901b0cfe3c4c81e87f51ede150c8218317045a052c0b58d9b1e9908b634e90110cfe3c4c4fc901b0fea3dbc2a19043205240f402884f300f60cec14582a519d608b427290348feb40f4814831524a6055c8b9469da0521fd47b789f92036286434e89d109b640f250cc54320851fd6814918b207919fe81e87f5202219fc01d84e31417132c81447f580ca27e480d903d0d2e1fd48fb9253208627ae2a18f6e8feb00ec3fa90ab223e27ac9b686a3098628267a68527208127fe0af921693f340f4696903d13df133c81449eb8ce6224435b49dda5a646ea4e8d303207908b603d833b05160a94279903d017a19cc46582d9045a01bc7d4469b8d220a140af84e90d364d7435b901b00c622647d487af124e02647ca8207042e4bcc2d39034914b0b4416382ff1fea3f7c8f488a51edd26c634884db24e2224c87b867119aa3ac4000803d1f923c4c16882c71fea232c7ef499d924e3e524cac21704223e544938fa8931b1d1c1bc83d49313159489348fb8692434217ec27104de179447d42f385fa0bcc1e6497f8036005c100496b82fe0edc10581d88cf3147433c928b27b648924b3c24d046e10824acc5bd1f49220644090bc9293184cb2949358cf6389a498c43f2259246e0ab913091fb1d348f948bfa8ca00c2106c43f105620b484d87d32112083412a4659887a19622f9c45d0be516d61f785b490171834405453b887a14ea3fec4491ab11fa626d8ccc8f7b019492547b587c24e8a015c36100551ece1b28cd28f1b188450540238036008a048c4cf012110d621384348e331b749cf4667888e58aa153c27d054d1996125954285f7117417d465987be522a2f9d5d70be516d622e85b48b3b187c2ce45db88a21eca175c59705d5173e21e948c88630fbc21845458bb235fa238c4072d2d10d621a8470895f330c971824f049a12fc07c8033094a456a1c3c3790e410c262b185c513b10b7608a82d78c3e5792144c1b1296507de173935e829b5354315402b81fe549a012c9dd051200ac012410b867633947be831520ad00ae225833b0f7a1b441438283060200ac07d8107029a042c3f485eb03ee27ac47e89f9088a1df446c88290f1a36744ff41f78216115c1c3410b86761b44142810b13d627bc222877d11a2426c46e878b1fc24b7c4ca96371ae5042e142833b070e116cb34810b0dfa36ec4a4414d86764efa085cfe1062a3dc2015c02b0896))) (q (ReplayFast.packedGroup 6 0x19c481484fb02be48ec2a1809501323d3482180630d363ea4802892700cd012664c9100808301844f54035801240440008f13007a40f43388a0a800340a4000904100923fd40208fdf045a3f240278283207a1a5c0049011297600d48c58f4d20363dbc0b580cb1a360bfc03d91e9239214ac2ed4001a07a01047ef869700923fd400490110ce21adcaa2889311223dbc87b92d1203640a496d800111962862024c009202240f4338806b208240a428c806d19aa01241688fc880db40f434b821680d701ac37f904280d7002480882d11f920be481e4017a07a1aec036901b00d6002480880171e2600f481e86711126226487b87af19de14440418f4d20524b6c3d690411ede150c821869100a63fd4265869b1fbd014e0049011207a01c402992911f29020e81e80092022224c87b923b205101b60049011002e3c4c68b903c80d7005c789903d00124044036806b1a2e406a036d2c5207901ae81490050012404400b8f13007a40f433887ad0c7a3dbc7d4854320861a4435c87b111263d3487b806b206a4e048ff8f951fbe0a14493406b802e3c4c81e80092022169c1018e7f0cc23f7c49383bd00cf08547ca404580ca019a021c16d2079010681e82c71f924b240048cdb2021005e0049011002e3f7c1638fc919b240f201cc6bb207900de1bb943a802f005c80d9029006b40f400490110ce2277200bc0171f920b447fa87f51ede005c7e4803520820b447fa903d0d2e002480886710a86410c465924f000222449a290ab0a2222947a694bb205100d600b8fc9009e0a0c81e86970012404433886b71126224487b90ab00863d3416882d31fea401492992291ede3ea40b58927268e3e5441b9034802f40f401a8893002d00d681e8009202201249c1401780124bf48084009a07a00dc7e480091e26010481484f7206a130c01a901b0d2a005c01c889122ba15fc0488fa91ede01b47ef8285124e33ec7a64039806e3f243398041098600d48e6901a806f005c0228041098600d480d869500123c4c27b9035006e3ea4477857e806f00247898037058e3f7a01bc0091e26010400b8187044e1604822866f00ee130c01a87f3203500d60048f1309e6010481e4009a07a00247ef8035008202244218016801301ac02084c3011200dc7e48009205201b40aa4037806e010426182cf1fea1ef47a68283002e00dc1cb8d1b208219b402084c3059e3fd4aa28f6f0af240d44ca8524806f1a5c02084c3002e401401b80e51fea3f24141806b00723d3417b83c7208a19bc95f96e311223ea48ae8927098602240aa91890132406c10d84f1206901ae34b80410986020c00b40458b02411201cc06509860ab48144037807200dc01ac087006900e619d808905bd00de8028039006e01fc7b7815302de011481a40398676198a01bc06b1fea00d480d8695050a010426182c5200a00e47a6803702b245c201cd01b0d2a010426180391f5201141d990348073005c4938f6f02a600e40b7d01b0d2a0104261801704360264041c7af0b02226495f904480d700d480d8045206a05bc10d8d0b05863f2201ac2850082130c00b84f1206a40a403590430d2200d47fa82c31f9200ec97f88990f5e1eb47b782c9200a086c10790851f52249c7a64035808240a403584f1206a1abc261833b006a0a1400b805b043608448028fa9030e3a841e280330582444c248947e80d7010481484f1206a1abc261801701063fd401a821b042201ac8024083802e1604822804109e240d4161832705923f2487e900500760eb4367406b9f523a841e2853f05824e548504041802e15e402083dd2532005a020c0170b024114337900500823f241418579059e0b4c16290351fea3c4c7ef84eb00ca4e244658891112e226482190ab22121ebc92987bd1ede3d342a18927132a1e3c2e14041a00a005c0358fdf0af20b34789803b05923fd402080171bb6377481a80831f52018c10893930f7e2822041c28500b6061c750822901060f1410080330c42143c2b9406ba00a010400b8581208a19bc1168ff505aa3c4c01d8d31271101162bc80168083005c0228fdf045a3fd416a8040808b005c16680419e2613ac01cc5792069005e00b8039207a19bc0224017807201140209005207a3e5400b8fc9229a447c449806b203608244f792be802f01ac80d8041200a005c7fa903d1f2a4dc41688f1280d7082402090050072005c7fa903d1f2a376c6ee84f104563f241618fdf0aee15d42b790450cde3afc7d482030d4e491470e8f6f00d64aea115c2090082401481e93171f29085e1658fde841301048028039002e3fd481e8f950d2a1a5c348901b1fbe410c27882c31d1e39fc16583271f923ea42c78f1321fa4534031820902fe0eb41194041802e3fd481e816d00823f2481e82170ce63e541159045117a1bea115c5770071085e00b8ff5042e0b547894217868240f2022c5772089010600b82cf1fe900e600b8ff500824014022903d002e3fd4020900502da40d401c8f1309d63e54339821724aa3f7a10bc0171fea01040b7c2c9200905b634b806785923f7a020c041203640f481a80391e2613ac00b8ff51f2a019c7e480e5263a33747ef8691075a410c19390fc80cf40f481a80391e2613ac00b8ff51f2a0b0c7ef92c50a6d01067ca903500723c4c81e84eb00ce0104802918d0455) (q (ReplayFast.packedGroup 6 0xd0624b83410e4652dca3686d110764512250c4b3112a17fca7385690ad65a7411484a1041115be1d488650b41153e391877d0da252da2a0c7d31a7514fe24284810e82168a29bc245090a120c2f187e704d114d605c964c8a571b44a6e4529867a537a293c0b704711496ae589808a37193432488e10fbe20b475c8269245611aa28cc7df1c5513de259898689af142c09f44cb81724a3a258c4b314b512be242848103961682256c62127ad124e1ad8491852e0b82243c37107de56d40b6934c8867080c13b443185ce10741bb830311f60154019433188ba0acc198898f085a0f7432f442fa13623744d643d39b3a0f3e43488e8877b0d6c1499558876755f4399818926510eae017860b049212cc1d543af805e187c30582490b8e158c2d691d9075712fc001932f0a1a143c01243a989061214412439788ba512a1cac4970bae18240d891df2552159c07880a50a010d0630494ef2512064c46c956125510cae16192d501a90c9e1a18d88831709e4880401f8c46141c3068209031610ac2119101003e42320c5c24903161802185c33d227d0bfe6608c6485f700cc0e080ef2d510be62298260808b1d046c64025804a0112020c025008100e6012803885ef009452242f5804a259a177c02512690bae01284ae85ab009449340a5804a0292169c025075d0b3e01288c48593009451e42c3804a121a07cc02501f1007e012801e855f00943c842ad804a1fc2154c0250f6d0a8e01283a8853b00941754291804a1c72146c0250de50a1e0128692850b00943464283804a1a1a13cc0250cf509ce012867684a700943344237804a190211ac0250c1d08ce01285b4845b00942d4422b804a1692114c0250b2d089e0128594842f00942584215804a1992107c0250959082601284928407009424841fd804a10c20fdc025079d06360128394831300941854187804a0bea0b7c02505e905b601282ae82ab009466f4153804a0a7209fc0250521049e012828c8213009413940e7804a08da072c0250469026e01280e68067009401940998da2542204bc1b70bae0256a6e85f72205024612d825d083601862f29100807710f47eb4025812a009401d8287050628344cb4025804a025401d8109298a114c1ee8a14804b025403080250f6600ec48380910fb228cc2ab8fe881231ecc4e44061804a025448787b3147e024401d8287050617e422980610605025601d91a50a6a025421f803b05060094236882d2cca00ec0844095812224f44b7803b050e0a0c4e485290fb6236c0128dfd12ba250a048c03b0cf9021e301861c80770d9c01d408381fa18343118137120501c607e94ea80db05fc01f800880d71ba49f240678aae3f5a032c615195d00ee1b2803a80c70db420c403b80760d6c4e4403b86b6019c1418fcb050a3f8419d806311e60f4c129803b07ba25ca031c0630136019c03580648077401c16a8f15207e00ec34b883e80cb26fc0328a052a9d01ae1a780630136019c1418fcb050a3f8419d806b200e0b544dc89c31e2a40fc154803b2bbd01ae1c493f280cf0d6c48789e300c6019c309870300d6155c2ac8a3326aa28b2035c7030e020cec14282832042408c8128fd51f8218b434b86730d6a21f4449834f0f76447c4f9928b2ccd019e19d84411fae018c19d82790aae156489893f313da20ac46e86750c261e147d086990d7e4894388889d113e22144498483090a1acc6e4885080cb11440d7866b2859018e1ad88f680c31b444f64053a13623746b993ef1d7101163438040805f158c2e3861f097a573a00ec6f9069e0074017875b0e19010e15a969a805f0d3c94086f9069e00bca62801d0e8a171c2b1857129261672017c34f0df21c340a2813f069e531400e87490e8a171c3a98041005e1434a3692810d06039a020c60b04e6427a017c34f250200743a9878b028a04fc09c834f298a1d343a487450df2171c30f86d10616191409294810a8e000c2d5804101ce010c22a802f06560b6401a82a280870eacb9c84ac8083531434186850b120b841489234805f0bbc909802f07561a3a017c71f0312006c9008588803b0d3c87f86f90ac6171c30f91f10b5a476425f801d0eea195421986db0db2143417786d1024a1804305802f0ede1db489a878b066e11542a682b30656063421c402f880a103c1fc91e1221e480415185890ec233fa00ed0ff0c3e171c8f885630b5a12fc00e84bd0d0e01043b69195081e0fe4888401d869e1be4017801d298a17cc0fd40418ac6187c2e385ad097a12fc8f8834f21fe1a1c073876d081e0fe488785890d064a0201ec70d0d921c3a01cc141027600cc33d8780806b0d3c00bc2df009e0b62004c0690182049a000d03d0012404400084db2051000681e92c5007240140048001002e13ec81480351fea4044789803d207a19c43d6863d1ede3ea402180651fbe0a1402082c320863f2434889b10a361adc7a68893124e447c8a68f948087005c004800109f614047898039200a404481e863d1f52169c01e90290f5a3dbc04b82ad040e08547a681fd133900e60048001205200d47fa90111e2600f481e8043008a00e4449889921ee1ebc67786bd2476025428890411e9a014c0aa4039801200d47fa8043202249c481e403580023c4c0049011007a00e444c87af11163dbc44990f7006a3f7c1428017207a) (ReplayFast.packedGroup 6 0x235c4cf4289ad1613e424c8228844324940eb82212d7623b2110c5b90c26121424182211296155c6ce88771b7e2142110c2210c26121424182890c5a21dc4288ddf0f164dac49f42898ab225142838cbf1016007e09e801e8443184c242848312420914428882510ee23843ef8d9d286238acadb894a83af075c15782210cf60ab427685a7051224822d3c4ed0c4251ec49b85a70c7e24fa2d3c613090a120424192ef1b1a0b246e28db9076e169c6b844ed8c2613b2278c9090aae28d2276c48509064bbc2e88dc4871b114c9e842ad8cf6184c23f84850902120c144860325de18ac209887911a61dec276941b1b6637146dc84f11d26448c6d18579055a351c1c6899889db104c315887911a61dec391887d109a11fc2408693055a23d427689a70c16158c2d5469388fe36cc2bc8dc48c0719ec3098d8d0e6e1a4c4e586032d762422301c62b10fa21342b1847f090213b43018a2e8d271214241861325de104c315887911a61dec44188351b1a193432486430cd2358490c87288cf7184c7498a1b051226bc4f0845304be168c4a78669147519b688589e088ef240446b88ec84430abc0eb890f14b2088433684771366186c74389530cf61984514467b848a121424192a5228511de1ee878b08ed19b64878a590442290433689b30c4219ec50f947b14520f8c2d089528cf7243c1f283df12a642bc514466d8882243c52c8221095e20ac236861b048a1934324864b075214dc47087df0f061e1471583b725c2436c3a144af8c360914242848310a1088648782211366186c33684af148119c639b83ae895f09142428483095d19b6487866d1d0e254a336d421121e08844d9861b032606f450f9497145219b42bc83f11ffd19b623f83f11ff118f666185070ee6000ca6e81270b8a125c25c4221921e1884336863d03261884487844108d620bc04581b112a608840e185c707564f5a156c62108fe120469b845b2a6e032c88082ad00ae40342d390088c7b1884487863d0cdb18fc520463d8c16427c391895e8c0717148ec45ab8b8a161a2d1c78b06be4b7a013c361004d16860f285d1035e27122cfc6210c7d16062b581ef034e4ac22b7ccc305d6093c1268db50266168a157c90f1316184c2428483055e15bc2c0866d12b5160613285aa8adf0abc4b8890f1316184c0eb898708fe1214240848325de18ac122887d1f4a256c42686e91cc62474276897909ee49ac74d855713010abe487898b0c2619c44ad81d7130e12142418d8d25de0b241ee82af123a19a41f189690ae625b2157c62103ca42bc6b883b712d90a2630a867083af075c144895b055e167cacd896c8513075c1448971121e262c30882af048a15bc2c0840d0386075439b896d08ae0f5420e94228513075c487898b0c2219c448781d713160a2441988291c450a260eb895b121e262c15786030b3e1cdc4b681e307f6117c9a68969087a0a24478846d067a237c4b2428992b625b40f1814b0c79075e15782890cf606c474386930c22075c33888f52b36167c48241d78c22081c23f848303ae28d42ab862710f2272c42a8453287e14820ebc6110026003424286490c86192c24084410ce218ac164887710f2220c43188d3106a5af42d0877d27560edc0eb87c30f8a227c45586d70aae1bbc4644693921e442c4f2459f8c2e1214240859e8d2310342ef8d828cf70abc8859453121e279430886710cf51a360ee81e705851a1e659812f04a609ba17ec12f05f919ee07a80e901f626441298c9c8c83098420d812f04de240c0f0864104a504be097812900650a26157867b0c2219c41448679132119fe22d82168cfb0feca5f467b921e0a244f24679acfa06c412f9453083a03c465982530066106c2ec811304dd19de230820304dd0abe157891d121e254c3018741126e243c4a986110a7a24bc2228661127e44b42f8c05f1f4a0cec04c432b8ce6117c305826f214207b42f882c3065611f2339c12f28e519c624284830cdb09149774661889a508a301c611090a120430196bc855f19840e582af12b607344b6845f14050b26220814c855f0b24308866103960734157866d08fe1214241844125de05346d98dc5041615e46a3466d8386267c512866b88be4c3232ac655224d19a621e83e5029919961ea83d706ee0ae401942af889a46740e5844d039a0abca11899a855f070c95b82af010211fc24090090af2405a331c44d149919861648481090a18442d087a510f618aa32ac56704110b2648782c9131511f6084922e8593185c48782c908fa26ca322c6170e82073429f83e106da206a320c5f1065516a609785a88593188c4878e93143e1ed44f28a2908a6117c164463f889a116c164463d92b623c44b6861d8c4604dc92d460f8f161ff22cfc7410b3e180e3d294448bf31214241861710a1160624284810b0115be30b856e8bb7142404d45b5848609142d5c8f112e25ac44ad456f890a12042b745a9825204246be45a58a0e4cbc2b1824f049a16940f484bf27ad169609f8033094a16122d1c4a50065165630d85948b3b23fc29b45978e9a0eba2cac44109061214122884f11b21dec41287df106619343218de911ae146c46087288b030ea49b9457f87de4fda257d4472d950146028807b017911f6257847d1bd115de0d082728aeb12142418617275e390a2b9c3712a7d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10fc1218485090621443e8882b11a24a243be86d113ca104c4d991630752095c12a8a0101ae0e2c64f8a1e8827243c1478a41001a0fa42418485048621443e890b7122e5ad4b5c8a290aea29621f4c90f0c36185c4d98a592d7254540f285d1122e0fa450043f3845208b21f4c90f051e2904006824b0a522954256892319850ea6006890f051e290421f8243090a120c428884f0bc620ac47287e708da3c043c2428f851e243c1d493a712a50ea6147890f2d6226cc30d83a9082629621d4c00d121e0a3cb5889b30c3612bc29b87d10386072485e8a29143e1d341f4428f921e245c48785b514b2120c242800d0486169442887d10a4a254c1d48865051e26cc487845b0c46440485781c30a7e28a2147c483090a243c00682430b4a21443e880c3143e110c12b80d713ca112c2da8a590a4a254c2f187e72a1e14dc71593511402070c08a8a2908b20d143ca828f07e626322dac90f0906121400682430b4a21443e8852512a6178c3f3884f11ca158c73185c91366543c29b8e2b1402070c08a89e50f2a187ca9985b08a4b003448780c30a491696487861b1366116c68689e4895f243c25796b11365167e28391448ad7172427e4525a17a287a27ec6090b4913de2598507229111fe0d08234882f15ac01941bd8c2e576a006c90f001a06f44c5860b211a114c4f2425988a603ec13141d784b206ec15782d503f6020425641bd921e00344c5841704b206f450f81b112a606ec0d481d71366082417b82af08be11fc52c41d7921e00344c581b112a613dc0eb8a2889ef072430d853683af0034487861b0a6e070c4c581d70b72167452c83ab2461120637c85f288ff191451442778c42054c13b4417921e00344c5860b05f22792209c1cb0a6d0ac627e968e84430824973411388b610341548216801b044c15881d70b7211fc0068979000616ec4c3861f0ac6184c11088f12d72256c733856f10ee26041e1c5530c59088608981d7001a25e42dd8987003a259430985630562156411083a9082609144ad8e63061625c2110c6130562044c0eb85b911c21f7c3c18ce90e6e475c4ad400d88fe12040068221078613cc6d943c38226075c2dc84171302155c767878b26d625c2110c113048a256c15888f1012704dca61400d8902044c27b89870c220ac424284830442003400589690bf215d4222882511a225b43bd88e107f61c8caf18fa0801b0f0c240822109860ac4103800d000e14940498f148a4b192432187af11321acc81f43c3822613dc4c384810442105c4c08611078634f2110c2b1022611fc27980b711e2404c089878b044225c2240c11303ae13dc4c38611056216e424084ff09f202dc24b88f11302155c74d83c30c5913de08982b103ae16e4259859f12b60794250441783ae16e42fa43c3875221e2158c113123a0f0c089861303ae16f44c385630b8225e42dc84850906187c25991d90e9a25b451388e1104a105c2da83e305610f0e089891d0c26075c2de89870ac617044bc85b90c06256c310948f12da13dc8ec93d70e6e070c3c188e311ca206441483c31b3a25a439985248c07044c0eb85bd130e17044bc86130b72187c25993d7038614da2d5c4bf01e116a6a37928c8b3f184c12285370752070c47095470b6503c607881030065146e25f889489db0ebc1d59463112911de88e8d6083b31854220862d08da055c1354013802600342428483048a214429b882b03b20edc235411383ae044c27684770a36167c88589da8b3f184c276859d08ee146c2dc910b1d0e272c2cf85a78aae4daa2cfd10b04be514c47c8991083a106c07a80e90d0d146e2de894b0b7a182c2dc851b127e4dac2ab88ed1d2e249228dc44d0f164ef46ef8575126d11de27685bb0b7a11fc2cf84770b52169c49f8945092e1e2c809447789da16f42dd859f0a363a4c23b87d908fe36cc24b89d288ef184c242848310a208844158477072a242a2cfc61309da16742dd85bd08fe167c4d3892101fa3a1c24b88f5133e36cc110459d890a120c12293af0b3916a687a92ad036224fa2d3c0f1020616e41298e8704be06c4517841b2ade440a28dcd4b083603f428d89450b5257a48a2451b9afa03f4306851a8b3f514c490451bacfa068432044ed8c26121424184ed135e0914428882510ee23843ef862d286238ac37481150ae2146c529855712263a5c4f0451b8fb22782276c51b1476113422d84ed10e2188c00f90a089db146c51d96b11226184c242848314a6367443b885109da3a1c4a7451b8a36244cb5d89e08a370884276866d129d13b623f8db30b82292c24b8dbf0aae294a215c4b5024d08862208613090a1924321864b09062144412882b10ee234447093ab1b3a1df43c286ef0ef24892089c2210c261214241825f221653dc20d843b0e4651d43bd88d110a209144c840cb819608e4089804b00650ab62428483048a209428d422183ae16e411085c10c26121424182ad048a2094470842a855b0ab42cf8e930ac6184c4cc89a70c3e12cc1d7874d13360f8424cc36d05610ab630982ad10562374215c6710f050ab674982ad019e283c46b8a2e819f18842b1860b049210ac84f908d0b0a097420d8423093e44f488080cf02a510ae3108563035206ec157920f02a600cc25d84ac855f18842b1860b049209c4850890302a610ac92842ad9332) (q (ReplayFast.packedGroup 6 0x1e2c2ce45c5800e01b454a8aa524fa2ac4541859d122214442e288dd0f161e143c18acf0dd21bb437592b506764fcc4f687110cea43a22fac16f0669178e2dc83408b3b2a0c2238aa50b3a2b3c2f18fd70c5a0e1419d887911062ac43e988d3106a4384725928922c6113c1c58abc8bc716745678a830bc62b5c42e88e1105a21e43c191630c561cdc1ee85b90edd0e16541844704863f5c464862d06760c4c43b887910461f4c46996650526392c94483851579178e55286e31506171446e95390f091676552806d0c762a52257c723247d01b6003859d00da2ac430d8245122212bc56791311ca61104415882d2136237471587830f0a1a6418e86eb0776106438b968f2a9a19d441e92dc895f2a942ce844b06be501425743bb848a426c46e83bb104512be3c593cb095d17163e888d10b4b34fca868dfc8b3b1694567806d156210bc415859d157a235c537843d08d60f74468861b048a1764aa6872307061db439b87832242238418884188b4b167455e806d156210bc468833b088a1df436891b68b3b2a940368ab1085e2344415833b0b3a2a0c2d28acf088211acb47954d0b6b0f746ad45a580da2ac421788770676186c20093c315b618ac2dc878b1b061c3c91c870d0d4a06222cec06d156210bc46887d11a7e37f406b86d12a5d01b60368aa48b2b1cdc256c7230ed9121622c878b21f50d0e1b883eb0cbd01b60368485157a11141a184ad159e59645638469221629ba2bac5d90b12448c29fc40f297d12162418acf08820cec1a1824903fa2b1c234835714dd0d0e5418485159e10fc19d861b154a0b9c1a18abd2c861e14374853f21c2580420d91632c9e20aa29fc7df105a38ac235811507be0cd422e8ac6890b2a0cb058aa480db12140368911061a2af45678525800e186c21e846d105623743c287830d324fcc4f687250e4e221a036c79b00d913c60d49102895f29bc1328ac703fe3eb2256c353088a1164173964f11a21df436886f913a90306003844308da20b43e993f313da34fc72586bf0182585c155406d890a2af45418443061a186c48884ad159e24b489893f3105a0e2c3e9846f017e01b465c44ad86a61e2c7fb4485800e0c3430d891119362b3c4f693f3226219d441588dd0f061e14388924080db001c036908a89070d149994343889e0b9c1a1829321962164ac94373817e455cb99435788a60a4cac982e72a36432c0d78403074e0e84212837306ea1a04aad835707310ab620d8faa851f1f4443b88d11a7e53c4316422185265042009c5c50681003e2dc85a8801b1cccae64007890a120c147800d2906238430987830e6e090c42788d928160a3c00684850906090c30992ef000e16e43c58766800f0a3c309800d090a120ca41887904864bbc2dc88e10026001c49f8a070b821492003c28f0c2600342428483290621e43168243109e236425687db105a193c32680070c92190c325843f08d6422cb99846d02ba4a24a78838b001d004e1478613001a1214241948310f218b425687db105a081c11084f1087e5ccc236801302ba12bc47a4013851e1214241800d290623847d082430c264bbc21f859d00261f2415644af895e1214241828f001a520c416843f08d6266c1ef899928220a4c4c844f1851e184c00684850906520c12192ef0b721f7c470899f286216747158d731d721ba451d811503861cdc2d444af851e184c00684850906520c12192ef109e236441687df11c210fc7d0846b0e6e0f7425781c303d642244d785bb134e4a2439194be895f1214241828f001a520c30984ad0fb6422c0c9882d087e11ac1ee824325de16e411d422184425ad4110845f03c60a3c309800d090a120ca4188790c5a12bc48484f10ab228bc4e585378a0e1b8ca6e44af851e184c00684850906520c43c862d0486213c46c84ad0fb620b4470843f1f4211ac845973308da1cdc1ee815d269a24041e5c38b2a990886257828f0c2600342428483290621e4316824325de16e425687db105a238429b843f1f425ccc23687850e6e0cec0ae86e9120a15d448981e523ae1e341e582208a6f0a3c309800d090a120ca4188790c5a090c97785b911c2289448485750ab2149651d8a27145d12be1478613001a12142419483095a1f6c4708623193a04dc3c286e90a9a143c12980a91bca035c07b9733139512b6006828f0486121424186130bc5104e2ec84070e661dc21f4c7490e8a026a1dbc6d124ed0ea617682788727188c09b9226851f00341db890f051e29041d48953087e090c4a089e5143e113c061891706c20e4c415882d0bf21f4c469966514b2095c3be829f01ae1b4409b8307084e0ba413b4393921e0ea44a9800d051e29044a08a1f087e35842358a2907ba0e4a1dbc90f0752254c1478a410b2a26ca1d4c90f082629541f4800d051e290421f8243090a120c428884f105623943c286e9075226cc1db8a010c46489c09b90a9122d0ede48783a913660fa42418485001a090c428882b0fa20a3c520843f04ae11ac23680d706760edc50f80c3122e04d40bb43b787ba243c1d489b3051e29041f4800d0486120c242884f11ca1e0c39b83df2c3e28a21d4c90f051e29041f4800d0486120c242884f11ca1e0c39b85e30fce2144415843f22c60ea46b98e2b08da28041db811506764a14514441387d2243c006828f1482) (ReplayFast.packedGroup 6 0x204c22987d91cae32449f9877d0e461b4408e8555191e17540b28193048e109c22f8c7f06da0e3c145958e848f114c17b41658b12161c24e85650ace0a7411482092b1104761ad8fe8811b198c324806d011a2cec3548441067a4eac9f989ed10661c8c36888291fae5bfc6ce85590b722d14a5b8b40811b1a5c324806d011a04742ab824702c907de1a481f6848f500493e8c1e82cb01b42ab8165067a2fdc3ec8c4882cb15640a387d90a0e306c29589ec828f001c2ab8c4914a24eac30993f313da20ac33a88dd0f0a1e0c37686eb244a1c44848411d823a118422081471c4e49f437c81c31fae0cec9f6947f054a0ad41598c0d12fe0f8c4af85cf0e46300c15182c50f3d0476220806d02ca04745fb416580da1f64817833d1892367443c888311a620d4aa6968f11ae1c8c36893291859047619e8fd6811b198c324808d24fa3052046c663187e1a5c046806c823314ac3be40df8c5a232443c887d0dd2234c3dd92270efa045436893b702c902360038613146e305422987d9190e36742ab887710f221f446488dd1026234c3dd86eb0dda1e0c3598c5d088a1df43bd86d50e4a0aac305885f107a1e8c43688930e860f841b686b5011a035c06f8263032645641c7408d800e05940b48119023a0c740468823048e1e8235ac313005a3af441146b3982a1f646438d9d0aae2324374887d0f7621e446986b70d660d6c35a46b78dd20cec18c82930d6a058c06b952f21961b443bb8723080a534235ac089123e1c32359c16901ae4eca351c5c12e6d1a5e331806d0c921a5c59d8aed0d461aa687f8b1c8d47110419e852927565bfc7eb8b45105a16e42ac88d30a9e2d0234bc66300da192434b86a321fe1aa43599499088e184c9f996ff226254144f694df1056086433a88dd2bb601ce91280731f411ace19d833d128230b4149966511c220b443c8fa122c6388c39b83dd0b7244d2354c4470c261aa469f8d3b01ae580c64346a98fa61f6c43c88db1b3a18ac64385b90b82153c64146a3972a1a8c220833d27565bfc7eb882d0b7217042ab88d31736153c5cf46a3a1fe2dda34bcb6921fe111c60a8bf7067a14a4309912d0b72170434b46638c92198c22d8d0d18451a7669d8c1e8cc71924036869d08b61a8c3318aec8d471e2c3548b2907a62d1435985590d462d02359c8c90dd22c3c1af95848d531a1c58746a38baa0d0234ed63d08b6198c3c5806d0c1e1a8c2ab85590d3a2da2351c6130c5a21e43e98b69217a300a34ec613088e307c60d869b0bc618aa34dc87710f2237446987850efa1ba4b1746878f161a1a34ac78b25bd0cde19b86ad05661d42349c1690632058a343c35f11351926036961d0c922d245f58c8b018631ac1f284410c3611a424595db11ae31fc62686e91056426c715811528bd19b61f193d88c931a1cb0e861300da192433686930df22c3c1a486950aae4ad45a24695961e18b443b8883106a5964b658e3316651a4e036961d0c9219b434386130d260d24173806d0d2a155c34d811502ae38444f691310da220ac84d88dd2c9e33e420d82c706051a6e71591210fbe426c3f288d310562394aa6968f11ae50c4388867502b748940ad87288d2b110423482e70c5a21dc43c88832c9e234c41a845d2a9a5a3c46b87230da2357c62a4693888211a434985570ab21a5431585b90d2f307c60d8507068253745b486d11d260ac4601469590ee220c84d8835123638aa349c7dd2d8e232419d81150dd20ccc1598c0c8d0f01b4b0e86490cda184c59d8c1505ce0d2434388771b3a18b43158c870ab216e43ec8c8306822e522a7c54f0ef51a1e84d964f2a821174638466d97ba2bfc5d8866d16b21f645f38d9d0aae220c46488350dd23584b2b8bd48cdb0d2422089411796486c1498bd507c61d5232fc5591905192603686490d0e19b432f468796762c74032c44100c919b633687d90c8630fc62484411b3a329c43c88830676234c41a954d0efa235c39186d11abe30b2321cce90916426c3218c868cdb19b461f8b770d03172c40a867b829e0574b63466d99d2047c24587df1d162e543e988d30b82111c12b8d291bfa320c06b9607190d19265ee8bbf08820cf44f68fd70da2155c2ac864917cd197e036864b8c962ec2327c341190519365ca806516ed192e5fb848b1829192628394dd17c5191646e8eb90e6e426c6b981c307ae0af47d5837701e1190e43b8d9c8c83438443c463b86e2393a301c6e30e1d17e63c5840b0e0e1da4368972a8b8b22a497045a388c2078c1fd898d057e0f54218c18908610186aba90b9285a06bc2f380ef04a60184212819104e511ceaac876c87e3115c1f88472870b1f7c3f0841910325a0a036c06d0c260e122cec44f05260dc44bb406d80da0e164878ada8307017c04c8fa480db2a940368acf030644c44f6882b0da223743c286e906df0d6c38441838306114c19d836f0da21c24374878511c2239c46988352a9a1c8c9948abd11ae097c537436f8882060c229968f00be482c46885b907ba23743c187370eda097c3998a6f05622af2036c06d152a168c0c1caa51506111c121806d152a49f455885c515ae1674567838510ba238441688790f0a1e0c236846b0c561ba439b833b06260f742dc87090eda1b4439188391bfa53bc28a88d110a2208c38a818307620e042b0836e8b3b))) (q (ReplayFast.packedGroup 6 0x77c0194731a39e07a42ff472988a6182c2e382f903ae423223fc1e5081e11fca9e436b88a60daa11ad475084a079465982348d8f18543d48ce882c333a408f81608d5b0acc1fb965a89af0f8c1f28c54812b5364a6e8095073e135a322c2bb053917760e48c7a89e3040401944ab887e10f45c140158f8e005219bc56709e1080e1f79336823310f425540c181820cec17b806d0232080c8f1833b0c8a17743c4840f066e48e43b8873102de1c32352c45d283d0cde20792390ee20cdc3b7467b8d5a1d422e5ccad1d710ad615a80a32cd50d5e20796468407030417b833b0232103c2ee87890ede48e442086a503121ca208cc2f7018204640dfc33b2799053e30a81bf1a7e05740a796c48233030403681190406172c60a8b6917620d5c611464b8882190eb00846a8b97030408c82030b9601b4321867b1746030c37c965718d631fc1ef80bf1962192c323467b86761be4309867b037e0cecb2b86c70aae057495a8d3f173d1b1e0df84412d8e18b40a78877110634fc41a8b8d1c6611aa33dc6f916b21d5495a8be68c87030408c82030b960cec0368c8b172a1be43aa92b5190d172e03685cb187e322c5ee81bf0f02190a2e5c33d16ee31345df83578cf6172a19fc15d0c59080e08c80c104060cfc19d86f9182a11045d88331181a53f41ab433f84060464060833b05ee01b419f86c717d6030c63581f70882114c37c965718fe0f7ca7e898f12be5a3c15287230da21964ac981b10e6e15d2363c0c100da0cfc101811906761be4309844103ee595c363862d0aae4a045f38c7b0da253f4b4746c790f2234c1abd68f0da24a0219fc20303ee046406082f700da322c5ee8c870c2a155c316887705ce0cecb27845d18e22374a188eb90d32426c715830d067e0d5c4048c5d114e111497086c70775080e060806d0c8a030417b806d04060cf462687d918921e362ab869d8bb24daa101c11900da322c61f8bdd19d2426c43b8c8b17ba185403687d92d8218b208cc0c105ee01b4101811924fa2da461187552802307a33bc6750011193643c88832c02292208cc1190c8b2fdc19e8c1482330cec08c833d16ee31343aa8c49189a1b8c309840f256a1ba44a48785185a3efc470411999162e5430987550232321a101d0ff0c89012623082e708a61eb402486770406094cac390a08093076c0d080488c8b0bdc060806d0c8a0cf48858bf68c8b1e3417b463588ba0fec029898d0c8a3c8c9fa46078886095a060c0c1280e0bda0a3c6070bba18d206fc40f1ffd0306060846501bd030617b806d028e0c3406f869d14ae19345f580c318d6186c38f9131192220ac84d88dd1c561e0c3c2811502361ba434c854b01822e8c1ca8e7f069e33e234ec0df0882051c186864d0c2627b49f9846d1056237433a8fa10f0a1c4434c86bf0dde22a445686a910da09fc4d583bb0e85193687f814682a319dc2f781a1255d051e03680df028e31340a8848b17d505460a380df05ee01b40618c6b0c4642bc63f83df02a22e8ca6f8647017e192ea868c9082a3442c611414781be0bdc036869d0c961104236882b2136184c89f8559028e1f643c8826b0c9a05442e547918f222d6234ec06d0f2e1a748988833105219e46ce8c1e8f2f44c441688d32a9a5a3c3ce87970f561e823cec4410fb21e723d6c4532d451a7622089ed08da1b445b4882d0fa6592c34e47ab88821e96236882d0fa634fc3d1c0d72a1627b23d0c4410f3b051c7eb4797906620a441588dd0cea2ddc4c186131b3a1e0c3c287618e221bb4375800980124892204c75f048109ce10b849b016214020c8c0ef0bce09cc129819081bf0bdc06f84090ec10bc61a282f08f2b200c35946498c921aca3b0c0df05ee1d8460a806d191650045ee81f706921b8c5ca879518ba1e5cb0096348f2f185443c862d0ab2141ca6e8c828f2b0d246d68407193e07f47f180d718e2455c69f47618ec20bda3c6d10b1829037e3c680de8f231ddc5f1478f8fa63d923c6d43d05ed1dde2ec834081bf30540368c3f1916037c5ee8ce90fbe1f4c3bb87818dc61f64b258b9481bf1ddc06f806c8cbf0d6cb36448786b60b7a06fcc151916184c31180de851b113c125837103c6117ca3c9513051a121a06fc7d9172a111c37185070c12537432f80de82331f645ca84470dc6141c1ad87090dd223243c2855911c2320c46981188ef3489435f80088eef0bdca1e8761990e322c0368c150eaa442c5ca47559a761f4c43c8d9c8e531e24387471f8c3611044f693f308da1b54369882b11ba1e0ca1886990e221c7637788ab0d691c5e33a87158e5222ec34b46fb8ee644e2379c7110d9f1d0c43686968d931b5c004c8a10d69001e00380088557001c15546bd800e21120cfc007033d1ae60039616854f001c15346b7800e1e5a00ac0070029004600380108d6b001c42946b3800e2182354c0071079194600386508d2f001c42f4663800e2212324c0070f39180e17482788a571c8ca83438fab3234ea18ec35f0c050bde487808c858b1cb439882288547023cb40420f8dd2349208ed2e70ace083a046c649011a047493e8c22823b02345a48663191601b40618c6b07ca1104626833d08ce20b43e9811d217a2e8a08ec08d0cc601b4626811d0c91059637194d8823b308c5a48c8b018631ac1f2860b08820cf4233882d11a6) (q (ReplayFast.packedGroup 6 0x2f2429c8450bfa118c20d861f0e02153428785712a42527435148458e02152c25e84bf0c3e15342869521108a55f4005809b017a0134a9548458bfa187c380854d0a1e152c2b8884507561152422c5fd26f6527408d427b85ce09ea210c125108a1082425c61f109343f44248894907b187c2e3883c8f1f234c3c7479f85264a3caa882d900f21e7c07788368f1f4f7c3c74849a1fa5bda3a4c7752ba91ac63a486b08217042c71c4847814e0422218c3891f3909ee15e843104f610e2422c6d11dc910c61bc82bf0861210e052813f048121068d684f0907f158ca5580bd0e9f01dc03d93d68ad7187c2b544f59d722bca1c3c569070d07c627a96de806f07c401b43878e9e0e1a16dc29705b520f62b1870d107a1a9cae7483d8e1e00f411b82830ecd20ee36e94dc906f0a4ca6890ca8d0b43f48d585b28bfb14843c5835f106e11ea180c3070d0a0c022dbc5fd2902000a2d7c5b70eb216ba41bc40b0a41197e207865e903713ac26f8f20902b171c72f481388821fb2404c5e726911fde227829306b60fac8cd40cf8b8e033a2d3c229097a49a2067c0cf0b4e1fdc3a483b28b4f169c3ad874d077a033a2d3c0cf0ac647642d347fb880a44d22d3d57d0c3e002c2d391f10cae54aa3fbc7330ecd1ef65618553158917fe25985fe8e6b1cd43de47bf8ac616b404291f08b4f00bc14e4521819e00bc1d944fd905a42a227bc5c72d220f0e2e387490f7d086e25281050a61033e30f83c30ac6033c30486e3051249dca0a80031bc2148a067c02f003a171c2b183c3019e046c10d86a323ae1d1414e840f2bf512ee391954c8513173414443c38c3e033c2b185c7005e1fec08d85070c121b8c14495a10006129425184fd0fea070414e872b247d046e2e3811b0c2612ec5478acd28ca397c5658877078512ee30985630c3e12ec43b88791cce1f4cb7944bb8c5a36743d9946517b50f2e2ab86c68237171c27b82070a42046c30987f70b4e12ec72f87d11056234484583cb22c512ee54984bb1521169e55d8ab90b4e2a2a3fbca8114e629fc2d3c5530b4d046e00e858f0fee10fc08d83d30d022ef45f0833d0ab23f5a08dc11b0eaa2f223fbc01d0b1e20243fb4521803a171c30f84b30a425a2c27c849d0451202600e85c71012122cb61936a90132d5c5a68b550aa60cf401d47f782362d3a27bc5c70c3e13dc30987f728ca289c539964315151fde30985c710121fdc3a691f10386205421e88131282297c84496731971204e52e881314e520565328a8b102717048aa44f7803a171c309936b0aae156427b9465144e2d5cb218bc88ff7092c4068003198620342b185c7291e00bc00e861f019e1a8c0f291d727ae1d6c3a290fd0ff51a8e2b185c7291e1a8c4048ab7159629a45668a7d0b82154c4dd48098c261fdc404843f102625045338a6d07be154c4d0481394ca2ad42e083e329c5202653c8a5d07ca10f468047f794d629fc4a08ab88d47158c2e3948f10121ecc30987f70c5a21dc43c887b11ba1f4c04587830e6e5a440e186a31a76392c59c819b18b51a8e5be8b8715ce0f84351480d8b8e12cc250c4a11017127c27c480989ee15649b544f7888213dc2ab96c317322cfc630833d293113de309862d1fae21e419e87d316322dcc85e8c288513187c259828909ed1fee32f829c8fef32043aa8b90894312cc30f84a102a604f47bf4757a136237438dce2b0e3650c22e1c1f50fed130e09f85868437158c2e391d90e9a276425984c3005e163c6b681ef03ea40dc87f901d22263f848c488471092442444c85c30eae086410d8f972bf23c523abd0070eae40fc44690468fef08243db47f5849a57023dbc7b701e600ca3f9c453006613c40d682628fe30a4c77e47ef88a64232398c4050ed915ce8f785b68a4312cc39841f983f207c401944ad85260d6c84940cf819e14843ec85730e52395c37285c7095a13b454885c114bd12b622086131c4636340a688790e6e12b23f6c8772506220a3f3cd6107be29922b9c5210e5213b454744bb8aa64daa24cc3ef0ae5033e229825f019d0bee259892a819f56b472b860b0b9a148422980cf235a423417d84bb075e184cad685630e9a187c2768a8f151a2a2c1ef8498819f173406744ad87ba234c256954c8f931b443918d5e8dcb457c9f394f68dbb1b9436e809a8f6f1edc01947c78a1604223e2c35b29111f0e00295628c5351843f4862920e110ce23084328b6315a42d847bf8ac60a0c1f487bd894651aa3dbc17d25391ece2ac8dca8f6317a406a47afa3de22542db85b90f531cdc6c6410182020a5418247a1896613fa0ecc8d111b2236c84d8829106a0762185c43d0615125621e849483d3158c1d5889483bf07a40ef411b8916046c2ab8c2a89e303bc278479d8c3e2254a3185ac8a431484276c5c70ac613b22d3c62d1cbe21da08dc615119218b4b63887710f2220c08d88d3106a004646e8eb921364224aa6968f2d961c4433a8e3300211486290910b0e521f642b18e930b8e184c3ce85a71792110446b83e51056053446e85c11f42277c5f0479d8b4e2bf2290c7290fb22f6c6ce887911a621542ab82490ac6182c74985c705f22f1406b84450ef61c8c2c1848f0a42140c30f83ab005e4cbcb45829d093a000a3cbc5cd144d019e220833d00cd1e462d38bbc8f03158c304854483bf) (ReplayFast.packedGroup 6 0xd844108b55075e182c41e80fb046e1d4c379482192820ecc5e3481d8b8e154c6c68e230e6e21dc43c83af1cbe21745aa47e1888223523d9c55315f6003c42e84ed15d11ebe00a80110aae154c15787af0f661f762fe8aa08f67154c09b8e010f66154c6048d61105620b446e885d1f4219c45b247b3826e380430983612d7616cc22086e91f4a1e14aed88e107c608643e9908b17111ebe2ab85530f5e04dc3098b0b06c25aec2d98ae90dd2217497547b18172002a3d7c5fd14c11d7e259861f026e54842a487af0dd2143c0a98fa5015a16e427f46f3a7620c122f8c5fd154516a687e84fe8ae710fc0a6449d888217c4b7f437d87c6458a157c015055e0df459c8bdb190217046c68fa51d16455439b86e9022a070c2d4437d855e004400a855317b2003c42e84ed1721003e30a88e10fbe21e475c94311ae638ac31587370dd2070c08a800e855f004400a87b306fa2ce45668c810b8204dc309862b1f4a21e437487d311a615c433382af17250df600880150aa61ecc565813706fa0abc5c8437d8aa61ecc5658613026e217460888e106c21e1437485b2802b173400a42cb848a55040e4836d07c21f7c3f092cd08322064165418583364852091c447104221e203ac61f0ae500562b1861f09664764b4584f9093a0fa41149082802301d42c78123030a0054008837d0c2a18b443b88791106426c46988352286235c46490310d3256b44f48c2b2d1e5534324c6d30daa1bca290c72307ba3c5a1bec6130c5a21e44418ba511a620d429080fb2d1e235c3688a1117690046579861311925b1c316887710f2220c84d88d3106a09a40348010802b005432486150c5a21dc43c888321361f4c469883504d2235c3518b6d06fa55341f783712a022d72324cb4d0c2640bc4a0862d174a0cec5da81c790f2220c41a8700802b2bcc30a8b1b12522b84818862d2d8e21dc43c888321361f4c41a826921165ccc8b1817f00d225ac01f80dd0029061609180750b1e184c61e89f1162e2ee446490310c5a1a6443b887921361f4c469914304d2071c0e2864916e256b461384450efa1dec36981848c934a243888d3f1bfa038c06e86d30daa1922091c1230c2618b443c88d311921ba42208fd72d1e0cecb734701889e458c358c3dd0f1d1a8e21f908b041611aa0c2c6d50e4a1b3a091c613030a048a2d4c5c70b51048e818873711921ba403a86130c5a21dc46e88790fa6048c3cb8bd90b821a8c1d7831e8d4701d45d5852106c21c34196844f16a6407c3b2878e8d1317f454f4657806e0b0a091c0750cae163c0918613119218b4374887911a62bc429083610d0b5b9cb47465780ea184c57c81858c3e232431696c70dd221dc08a92e70b8e399a091c6150c5a21dc84d8269110620d443c88d32d8e048c12287dd08821decb658311104e1c4c1c181848bef110443c888311a620d4b47877b11ae3584368872326522f0a18fcb53217a2f12136c1ef03ea0b0a03ad47b0bee17f418f80752e1a09b22fbc31f026e184c464902f0c5a1ba419d887711ba1e5c2d9c5c7005e158c94685710a1a0a0c2c192c127421c2218fc31f0b6617f45f845b3826e184c464862d0dd221e45f887d311a616ccb5d8b708b6715c4333431f863e17f42d9431f826e380464e8f6303ea01f4464831f1fa916cea3d8075153d154685e8bfc8943171c3fd4477889e1e3a21cc33b0f1d0df66b08b6e8653039c66542af8c16188415780f512050c6e3108581063603d4074812f02a609c218dc6210b0206e417e8153025e02f2184c0e7060d0b2e18d83be837311440dc825a80eb01d4165833b11921ba438642cb859617f45848c130c263674818887710fa1cdc46e87bb0f2e304415180e1075e2d8a165c5fd205e5afc19e8bf517de11dc6ce426d94c2358454e40bda142109c3d8890280fb43f488986f50a9501d603e8075017a0c2425984a12afa56a4136952102370a6c11440bd80ea187c05e82cb0016435cab38328817b01d403e80bd0286046c0179112817b0b2c03a807d0c3e02f4194d1ef0b5d02f6005861f03ea046c05e8657009e0b348d492f7074e15443af922c859701f403a90fd097e046e20282ca80eb01f42fe85f70236173427f84a109f239ec13695a900ea16cc34282d884db173430f8549103a1a8caac411b8bee187c08d826d2b52158c2d742c1888a3e3a136c11b028601f42fb82c1272a09b42d982ca858301f42fb861f0bfa151c35187092e460b2a136c11b028601f49ca826d0eca0b2a136c11b0bfa0ca42fb86f103de09b40a1813d0496000c30f968b06fa10e44298454823717dc160807d0c3e47bc2d781c321ae38442e3811b0d121cdc8ed8a9085834a5c0fa861f214217dc03e85490a961a8c37a82c1059512862e684a08b671d6c3b285b28d471d6c3b2922c8bef01f425f84b321fa0b2c259875b02370ebc08d42cb85b20b7c02780bc80fb211438087030c3e01f4abe800b05a20b2c03a86a32106151c35891cf013617dc287952b0b5e01340a946a3880a55f425984bd017a0134a958489297a026a03ec8450e02187c03e885f0a8e17dc28785af2b52054c42a86a290bf01f4259811b8d46046a03ec8450e02187c1d590830a8e17dc28785af00fa214a42ac5cd1015214e0178024908b211420d84250e02152c25f952110a6002c20282d12aaa)))) (q (q (ReplayFast.packedGroup 6 0x5aec60a40cf819e328cb5d8baa819f30541b080cf01f6114c2e08c830c16084672b826303520844084817d27f9084609980a102e9026643b887911ba234c3c280990ef9033e1b08183088a0cb462e406b802201ac06786f706ba49f45b140cf99da033c1088c15140e21dc43c88dd0fa615447218c0707de0dc41aa96191c9d084693e80cf819e30545038877213637a45d540cf86aa033c503887710f2148488b8210819f184c5ee828f2136445caa08c7080d7004403580cf2d622e542de8d8d0e825ad45c340cf819e0d721bdcca31c862d421aecb9519462d4a067c613019e16f4315887711ba390c6518b5128562d2a067c78b06d22d645bb85cd0b721c3401e86e90dea4b3414181c90ee20fd45c6406b802201acb5a80cf140e16f443b887911ba1f4c72190bd06ba301c7d28361088e026402f435d8f161ff41ae8bfa819f184c008806b2d6a5ac461f828f182a23741b087830f0a188c09b87370dd215342b8854b25ce143487e80cf0aa6320cac485d50e120624141946d0b0e0deca65849f03810c7e39c873d0e2901ae309806b140e21dc43c909b11ba1f4c6f48e43217a08445e18ba9179e113c3438401084a393a108c7d304222eac42a831e84230da43c5942b139a13b2035c21100d62f746389579051d01ae1b4878b051e01ac3864211908a18b431585530b72217c5ee8c3f19060a3c4638c152136237421783611ae638aca188fe5042204543748f0309e713cc2a5485f8f160fd442e88e12bee1dba422c87710f21f4c85e8845182a317442ac36107de11da422c3690f1650ac1bc8bb08d6717f45d745618d661584a41420d887e1854106862b029a21148aa4853a17a316a351c883106a458c1f18c0a8a431484351480b96ae42f45e4458b8b162d9a3e1c55f10a11e7621e8a9a8d2b0d4c34a479794ea42f454d476b805e0a0a3afc2c702e91bde3c5870a856f0d3c37b82b686970d2c1f8474388ba460a2d9c5b3150d1c2e1aa927e8ce30b9c506430186aa1174124845305ce03ec86883010df606240b789b484f7001413d46578da21c2a15ec45d0c16426c46e964f19f2107c17682bd0212195c131420d887e19c4106846b0fa2084c4a34011803a0042351c8790bee1f4c5a994c9063d148630a82e710ee21e4441909b0fa6234c41a91430e86422446b86a316f6593c21284410ef61484b65474385ce2e1cb2786c788364382338d08b087e083410c846a822305dc0bc850f022117c609c962489db42f45d3428f888e0a3a258c17702f20446025811088eb02e40bd41e98aa6155c5504011896211d42fe8b0d03d2187c25880110be21704276863f002a2f822f8c6711b19162e85e8c0083d3004425884750c261e2c2fe85f116ce00542e38c190ab2170443390310b161c8c39b81e9180117363098e8b1f4a18ac08a86e910ee33942a5837921f912ce1fa8d82896312c42ab855308ea17f400a8aa08963004423a85fd09622a6430f8d9d10ee184c58184b3089a173431f8ba48b9b426c8a1942317dd12ce3aa8b5c896311d400884b109661b1c2fe86131b3a21dc43c88dd0fa61e5c2e6844d149e5ba22e6cd3b16ca170456f45b3add63d3a259c5fd0c2618b443b88dd0f2e5c5a258c0110f16171c81b447599da004220bcaf30b822eea1bcc45707ea11d420e8faa855f111c157430987aa0f5c216837706f20aec15c81890611033e067831799ee3ddc18b8f72862b027c0bc42af888a2d3a0f4c4010ed5033e82e9055062a3dea008c0cf055e00440f48417096212cc2e084ed17c112ce2c78e231f4a363443c88830d32234c41a954d2d1e358433a87110e86230c44f9224896307a400880cf09da2bf220bc1e9055e004406785cd082e184c51388e7106a235c2b18e1f09da2f2220bc01103d2173425982af16362bf403284ff09621e74536880b014204b420b41e9819e2034001811b8492182c0f487c30e9207d42878852819f0abc0088441019e046c3af83e3002a16cc3a6861310aa170410c8213173248545f048559c4621e43e9885516ea23545ab485587ca0954105915509422f22422c20b135116ce5e98c750b6630d23afc46b105620cc41480151c4616e42e08e5f17c116ce2e088d482370abc00880cf28f6203408d83e318ea170424e411b901a0abc00880cf088211ac419882902362e642e08e2282370abc008844108d620ac46e880d019e250430989e70f0616e42e087370ff63182067c2af0022110458d8aeb019e2bf446a800f1ca616e43e9877b04aa1c8c0c985891cbe5194891882b08da2c3419d9664819f004457580cf0c260abc220875f026e380459885630b8e212c42283dd07be2c9cabe836705b2046c2d9484588d6576c41686e90ae21bca067c011019e2c3241dc507107507a62e381e88aef06b42bb42f3800a0bca008c511002121062298840907b1b841b747c384925a1a1cdc39b0f851ab622e86ac9043113ca01436b88060daa40ec40f21f10ad61a782b486af0d6c1ab431d8f160c723eec77313111ece2fe80c080a313cc028432785ce0c9a3d7c45d13090b3e22e82ce8ea7052c2fe46f3888e25ea2bdc43f19f90ece30c857a802300442ab8553055e00543d787dd0f66207401785c70aa61bcc00784ed1cbe1f4c220882b11ae11ac10c908b16ca0ecc5bf46f3805e171c2b18553175a) (q (ReplayFast.packedGroup 6 0xd743c583791702390c2228b8b0ef60fd439187a90ed10de685e8e4318a650ac2c5435d90a62e4a195c129005a00446438011005a2e7c19590bd0c1e319a195c78b0fb6236c060836927be1c3a094c129005a281c195887710f2426c46e87d306ba328c5ed84490b66390c5e9435d9bd2202a195cca316ad04a60088613005a2e7c6438011005a2f9c2a8878b06d20cac63381290892100444d8c7b084a5394702432ba17a066c3e8921506f2177215cc3e5087a119a0fdc2830baa1d9a094c369139903d6339832b025207ec23e8109083a03d4161827927c106e622980fb06c204040dc825b1d2e069c2f2812f09d90166227824b08be0fbc1b893f700b20e8ca8982a1073605b428f42858dd20e5a100d351180d040607d84532aea0be412d86730bd6069c0be935a80d703ec1ac83eb0526432c24482e9050a027c15c93fa805b00b4008806b0202052c2ab8d9d01820ecc81888830e8220d41ae837b06fa2ea49d58bef080a367443c88d30aae23243748011029603048a0954d06761c8c75680230402389a1bec06b0a7a0d721bdcd9d10f2234c202835b2a9a1c8c3cf435d805a04046ce88790fa642dc008814b0182155c81887410e6e0ecc035835d16c22d2c1b8845f07de1ebc9599675253e2d7415281ed1b3a220c41a8877100a42a419e8411073a0c821aec02d0202052c6ce88790fa642dc441883510ee237400880c10aae40c43a0835d06f64eac87f8b6e86bb00b40808d9d10f2234c035814b08821df436887f6820300b404c8100830710b420f83a482030404035802d002201b40c1837d08a2184c290882b213623743c286e9181a450c1ae8bb08a433584606437d8a4230341be8b68830701ac01680110a7a184c0c1882d106620a4316885d16d1060e220861308da0cec5b4828f11ba060c7d084ef8b7213ba28fc603253d0406035802d0c26004408085bd1c4621e444188d3106a1104898954d0efa053419d85b489af234c220954d0efa16d40a6410180da040426b851f0a4320ac41988291c4616e446e84ef1f41147e1b0832d2d960f8c61b8b8d05ce12b442c90ca89af0d8430984d7105620b446e88d30f0a1ba434244ef8e6e1fea26bc30d06c25b2c1ee82932ab212742dc87fa820304041b8844f0c2623843c286e905260fac41e83a329f20f5639686448203234c1b8844f05260fac25d83a280d700b40358d9d110620d446b855711921ba4008814b018240c43a087370b7a184c080844105922fec81790a907ba0cec1cb8bec820300b4220802d00d63674441883511ae21e43e990b70aae232437480110296030481887410e6e16f41d98613029a44b485483dd06760ea408085f724fa3092080c4532cae2ed402f845f0da20f5408080ef04f219921d4cb7b2cae2db21aed6b5026e4a5c8d695ae80d700b4008806b013316f424e406b80da02642a9806b06ba318c60182118c1603ec229836104210d7630983e5087a576c37482b10da20d9c38440998c2640c431688c90d3221e444188d3106a235c50b84411ac21df4324877a80d712ac309849d00d6250404c836116d101ae255806b0aa6184c5c18c63051e217446e882d1f4211ac39b821929de1c8c2e684d681330f94aed86e92dce0ac2035c4ab0c2640c431688c910f2220c34c87d311a620d446b8b83142e422c12b8dfd2512065428b86d30daa1c442b0402d86ba3a4c008806b0a42030428f809917fa00b46518bab1b3a21dc46e8e43180e00e61fc834f056600d401c8d890752589a016cbf10b7a3e943758d8d0e7a1ce439b8d9d10ee2374721887911a6301c43e884d0f76155c4e3844500be1dec36a87230b9a198c6088891011e00b4277451f813201ac2908a9e86bb02640358521153e1d545b1409980d61484309835d01321ccc202835b0f3d026600880c10bf2367443b88dd1c8618ec6278d9d088a0d6c04c44ef89de147c349463b802203042fc8d9d10ee2374721824708a6030465185bd179e182c17c908d10820fe41ad82b905be3a743d483d68bf317e47498ab68bf3328c54787b51582091e22f824686bb004403585210182184c1ae85bd0c5621e443b88dd1c8617e431d87970eaa2e1a3cbc44f0496117c1f783710542544c0b691330fee3c5c15d872d031118ee31d835b0b7a111404c862a8c771d545be45f98fa629f456090bd156e17a622785b387de18ea1aec0c119460d743aa8a8e8a83116c343452180d6148467380110182328c30985bd0c5621dc46e8e430a8219845d44541802203042de835f0c2618ac43c88d310ee23746c687850e6e1ba42fc452180d6154430985bd0c5621dc46e8e430b6617a42a085210aa216cc3cb47fd86a658823cbc6130b7a18ac43b88dd1c862d843c583f50f2e183c5af47978c26363439b862b10f2234c22296150ef5150630985bd0c56150443c45e98c5621e43e98a9d0f2e324c53a45cd8baa16321eac307060a10b4174829504f20f522d9c35f0896148422d91988aa300440604521802203046518521021e1e2c2d945218022030422586130b7a18ac43b88dd1c86328c1af940506f61d5454643f1986e450c5df436386c60fc2276c271197605c2242c6f50e19033e1aa848480d701ac0088ced0c26033c27685bd0c5621dc46e85211c865ad460345218b7a3a5c2f285e91f4a1ba409b854c89db) (ReplayFast.packedGroup 6 0x2c54533833d27563f5cb7f882d0ab2155c2dc88d3165e153c598407389121d4c03980990f662fba039c44100e6184450385bd10f244b4469833d2d1e55342958a9c80e7033c3d98a9d0a220cf49d593f300e627b2244c7530912202c531892910360f7442087331079210622088771106237441a8e4308da1eccb5f483d8c26298c3128d9d1c4618b458d85b90ab21db458c8737077a0a24b5f94430119206e3098441241611ac4af95db0cea20ac35f88dd1f421c4439f871c901711041f18d6112be20ac39188dd29c61d863988fa089131d4c3b0880b07ba122441b93f32dfe1c8c2dc881a906f0cf453044898f66390c3a088e111ce510c469883506760cf4244481b94c24eac41588dd264e3e82405c44108d6257c41588330e4623744148fa11c461cc639b85b90e611d8606783e31ac21444905895f00e720ac46e80728c5f182437945ab8b8218ba2a4c60d0c42141c10492770b561522039c6750c2601cc3c247538c4a1d4c55a8c2516420cf49d580cf106620a4503808d051231442e096fe8ea718943b083e3162629949d5882b11ba390c582875301191d86220846b1056237472187b317da1894220846b10562374721808d002214443d9920b12be19d44de86130f0a1d847d047f7966a1d045a447e781fa05da1e3c241078e1dc23e4c5c922dd1b76b5b87dd0db91f160ee96388f8717641fd823c8f531b44a7a45dba136237406b93f50e35062e22f818a8a6314c489b84a30bb502b626c80ac80ff01fc2a544d989b2206c1bd44d989b213942738f248f3f3cbc65084d31e4d02b66d48f2c814302b405080328f33534c04d479784521c22054c36101511cee47087df13591cb61aa86f91a891ac61b3870e834b0ddc0d293e08d4753048b1468d8a021a1673d82e08adb15b475c46738272199605c81788adb238c40c9490893707543a091a30f0d0bbe05a90b283e704d470086231c4e141c2a681f303da3e9c07c92490ada453c24d82ee8a5f129429746498a6214cc252850b0065191609981748153076c054864484a70d9c05a966a83c304cc01941db9b2a327421381db03c2094c07393fc8c8b327409b81db03c205c607381708c771764a2981b10d1a08ea301c0b5081e54a22fcc5d91ad10276a1680231a8656c4074809d0065068e0d181b300650ba617493fc84ff09fc14088228bef111c56f45eb888a111c57145e98dd228aa28ad4f10a2a4fc22eecc9d026e33242b8924910d516a605c85a90f8911d61b384748b6b0fe41cb458b822a05e2194c1ef06510c5609983148ac32b943a08aec8aa31174a2845218c3609143e18e668a3f5974b65437386e6216425644ed8dc21c3a270c44712711226220877d0ef611ac36887231abe1f9a1e8c2290e190dce50883730da20f7432343738526432c41b887f09110b0e3e887d3085e545a130c451252a069c16182608557243c1554307ad6a2c1a155c2ab2b062c42155cb47167a0c1c1e88b3516220d24155927d16010aae220895129fa5a3caa686d10da60aac59580c3266a29c406b80fb06e62bba155c441061a0f7c24a898f10560a9484d83bb0cb238ac063873f0f320aaa1e8c30700720c1c580965916210c1e59e8b47163e0c1c1e88b1f166a2c442708b2b018629c41b0813729f21014947809f00f906e618d81b889c311041ef836d092a258c415882d0e4e1c9446e88170bc2234c72187372d1e2d2436983af0b8e2bbcb4889c1017e070c0ce819701ba0a9c1df44d780b2544c150872d02da4f7404d43d1967a2c44b5a8a710a52091c5774307967a2c7c580830716220f4459580c314e20d84729847dad1e1f24aa643d1966a2c0424a9565105620545a4430796022cf458f8b111ca65a3caa686d10e460c1c9948b2a8747045464a4307967a2c042458a7116220d84729968f0da20c1c5778129074610bc415430786c2114c07d8e570c16098c1828307035210b4213817d026605d403b82c707b60f443ad870e8767548c3c143a5abb61ac447043a3887e3fbc7f4846d0a3a20b43e99732873b0f7c572439b826e05da1becfeb1fda137c7f2437ba0ee42042708f2e86f304b4019432ba1fe2bf2031c44500c50b2e0bf819e8253590ca1884410c9611b43ef8f00808b16f402240cf819e04a4749802d059616f45038d8d1f4a21e444187390e7a234c41a88d714265534b4786750ef10b2e008802d0c2603045288c67029611041f288d705620534aed882b10661afc2e088dd1052257c7d0862d0e4e1c9434c866310ad033e0948e93005a00440678a0710ee23747218ca3059631bc6738bd28597328c165866118250b2ea15824717b5033e0608c8718ce0da42268445019e1e2ca028c4925be31ec1658be6825304a4016801108820cac5cf86110b7a281c02f96ff10f20534368833b11a60f943bd8b810e46357c5b3432b88820cac2208a0710f21f4c85e88d30b7a18446c6912d1f4a1ce439e833b06f20dec26b86a286f7234c7d283790bd23e9402f877b0d7e275c38b43799426017c3bd86bf0e2d0cae528861312820cac63d83e31ac2257caed8647105619d435f88dd1f420d7639d873f0e290cae4a08c670e6608345f38059183d04a61958a0710f2234c43b88dd025200b41ae860f1726390c9448c6f0e460164609435d8656281c43c88d30fa621dc46e85bd005a))) (q (ReplayFast.packedGroup 6 0x11c57381b9161103960068b90808f0a7c067401f804e0184307801f1d262b9a00fc60f019e011ca388581018216f40678fa50dd251c400f959c808f033c125863d0c462e542de80451b1a3e945c387370dd2117c1f78047253e5674934813d01ca39fc059964c8b0355f42c082d38c420b4a2a0c60906821bcc641406180c2009c2a08011019e5ac459d84471b2a5ad42138b2d1c862384469877d16121b7636884ac8d0f390c5964541853e01820b4c08f0ab205a2030c02700c2033c2a08a6908b61a1c53045418eaa2c342a08b388d933e946c686eb0dda1ce4309862b10f21f4c69d86768d2f1a5c35a88110a0a4bba33bc6130c5621e44698fa50486111c02f877b195619da02cc73300b118161a080d080c3040403045a983b61c22030c5110486030422385a919ea3e946c6805f10f21bac376873900c116a62dc85bd0b7616842a4c6e30c46092c0ed834104361524913453f8c46092c1a088730a910f0e66181db0b6d0406125863c80c3234c655877b0cea1b22013c0610126040403083c30a7e033c5718137004e2c1229fc3c30202018429f8083026e188c9138ae317061ba44ac453f8c42020c09b8cbf244e2b8c5bf86e90b823e921e1c10100c20f0c00880cf164e2ca409b86230c26090c29f43d590f2170431543c3853e01821c6c6d100bd0bf62dc82fd163a0d042dd8b1885fb16e42de85c106823112150d7390356063c91f429f849604dc311959d03b71bd428387dd0452049c25195a0834f02ac0bd417381fe1b8c508410187860184080844f1b2a076c21281b3053e52ba097c43f0c0a27b428e913e82030f0c03087190542040418d838d01f655d40d382fd025e557c0b942a18dba00440678aed054236342dc85bb15d21ccc02c85a885431cdc2b0845f06e201641f7913305420f5236ec24b026e188c9138fa70d4e1b721d2c43f0c26113c1b087530dd20e943fc475386c24ad238cc3c300c23654213836106e51abe2ea854e8cfb16e42dd854f15d10f0e03080931d2601841e1867d019e2b7a33ec1372b3a1ba456f8fa50b8216f45b2828916d116861a08b0a878704dc3118243078600440678b0f161a184429fc28f11ba1fe47d086e90a9a140c1ecc8510b2212721e1c441026e188cace8fa70dd21bc41628fa50ff210142dc88e10eda1dc4469800b0a9e0f0c1ec44918c263e94aed87f9043250ca1d8c8791a2901ce3a0903080c301cc1d8806117da1ecc554807302b612445b687d91856155c81887412b363092248caa900e6103c19d87b30c221d54615848d184a117c0f1898d092218b481888c910f21cdc374966507ae1c6414b82c70f3112463aa8c2b0ab212742f18c28891b390c3a088e120621f4c0ae973282b7056c8174061891a0a342038061089e1ecc2d08a77155614fc721833b09211686246828d00c21ecc203848906764a4c2d08b6f16e61d042ac90308b43113c3c788e110f2390c68a8c3289231e3c470448d953212440608441080e16845f7848d0e6e3e848188d8d11c215642ab85b911a62fcc2a78bf48b43390c3a088e12062234c2ac85572a9a2fcca568bf48923101c2d085d108ca1224b8d875517ea4dac2ac828917e5122630993f313da44c481787230cea20ac2ac88dd0f0a3e8435f87370d321c4437794bf115227d435443b180e60ec43d9875309121ecc33e840f067612742dd8ab90176574cb3584910d5e43f414e87618e8e584a33ec4410c224fcc89694430e4616ec39b8741157219f455a415b8aae056a3a9c753076110e643c843922591d4e039873185261f022ffce4311ba0a3a29fc441080e1ecc308912d27e6510c2dd87230e6e1d0402c94bf1585056e220861108da4fcc4f6815b1055122619e8611275645049f989ed1056155c0adc8dd0cea510c3c2873902b50ec62448a9b091201cc6f68073080e110429f8a750c26090c2ff8aa3051e23743c28fa106261cdc411848d153a390c1d880c1241602fc2e8851d26d517fe24e81b70c46101c125952b0bfe56743ee82288bff16e4311824b048202ec05785498006195229fd3f30e461104236882b11ba3e8439896fe8913122429f84651f1e42a441988291056237419e80730cf2566c6ce8c530c261e14b7f902f1c861ba42dc8559018231840f285fe8a7f11947c790a9105a1f4c41588dd067a01cc29f94df2e661e8c600453fa7e640bc7d087230ab21cdc29f8b7e891301cc22090a9105623747d087370bb21fea169c2090a92489c7d386df05a501ce03984890c4a1d4c5898a63093202343b088791106234c41a954d22621c8c02c96be8ec336747118b1b0b7216ec58c8e9306822b823a9c75314ca1d8443c888311a620d4aa691310e46016441b47618c4a126404683ef1c4616e4399876d00b21cdc41b94428ea7110419e93ab105620b441988dd11a620a43a98d9d2dfe3f5c59385b90ab2153c5924753a7e61c8c3128499011a18443b0862a8913122403980cf0a2211043a989e90ef2281c2de887900be36347d288d30e7a1ce435f86772a991de63d98bec8ea7033c28886250932023450385bd10f2234cb47954d0e4619d402c8d8d1f4a26dc39e87390ef1122603980cf088212243a9861315361ecc37185bd225a3e9419d95088ea7189424c80990119122631293ab106620a4503947b011901ce244844100e6) (q (ReplayFast.packedGroup 6 0x39fc1b380b900161c32247d5651659122604e801f0132328c5038879019e3a4c22bc40916a510e633e8aea882f2be49a88b2c874b5594598416581fe0592129c0cf161d0886283861f24d2349425e8173824e49da04ed61d008e007c0b9825301820e9420b843909120274110861508ae2da204ec489080e110472988d52a9a16e4391809c89131854016848908ae2bb2244c32d161d10e621c8221176110e60168afe882f05cc12980c10612088460f43a5990e0e94060822118290e960168b3a8613033c5a2425382e6011c00f8253074a105c21c95ad00220c241e5861514ea115e147842f025d105e20b8439887217f220bc01106125b748988833105236745434253802217441d28253079656b434484170873088400844178c26187c00787d311a62d8c22382571bfa0a3c28b852084a70044129822117550e961d288bf00210e9600886b3061317441844379888e185474591550c5621a403442cb8ae60f7416542538bfa2eaa0b9c04702e6094c1d280c10a0e1ccc30486330fc216e443982a1082e36142a285fb03b6151c913808106f1105e20b8409105a1cec898441788822bb472984018b821abc5cd43a58c2a10045ca840911c21f7c43c862b074a361438d44098fa6234c2d244018c6603021ffc0d70b3d0f0e283861f2afa158c2e38609005e1cd4093809b0452223a129c61f2afa094c1e1802f0bfa0ffa1f9c61f078610dc2b54173803e0fcc0b980c087e755f439985c710e60a841f9861f0786094c01783ff824e17b21f9c44f0f661b8c7a880ff06c205f49fa874f02f505ce0b98bb087e324c45a543d5819e2bfa1d2c5b9167617043274309874a00c2129c733001a158c2e386090b06000c247856e83d7033c59d4047803e02a45da83d5008e309c0f5942b2aca3092023c01f01522ed430a89e9008e081c0f5825307e22db421f830918560a3c84d88dd211209ac03487d310f23ae41f3c5990c550c26054825307aa0d841f88b6d03d6007c5da861513d2011c10392b50dd24b34a1881d303a21af2129c1eb003e02a45da83d50c2a27a4023820715521a045b681d92a9a5a3c33a87d91856155c369862d10ee220c84d883526a25b2c1f39031103e1cf439c86a883d7007c0548bb507aa18540238c2d0f6617441f88b6d03d630ac72f828e83d70d8407f840f016a094c6ab92b502ea4e543a681eb19a2107418443f187aa011c07d80b506c205ea1eac0a917d90e9605b87a08153011ca1e80a8811b1124046847085fb0dc423840a9808e1cc405442cb8882113c21c862a8153011c05485d90ff606cc2ec8bf10ff61cdc14680c126d6476c8908d8d2886070c2dd949b0176055c557428d8bb206dc2038781210e00c2054c01f008e101c05482198bb2084e3fd81b384a602d48d4949a81532ee454496dd091101a603482cb04a9011e0238b13003e2ed40548ca3185902a602380a91626033c00f8bb50c2a06cca0d8b6d0c12004c37983d5185106ce02385fd17d902a600f8047176a309c58980cf041a2db46518c2d015203f424e85b90b8230a424b95cd29b21cbc25c872b0db2026a054c0470ef102362128a4c808f011c00f808d15e61e2c22480a9163a55949de8b1481531e2c2008449002202a4a0d836915c2226c2128e4f001d02a62fe8b02811b007c02380cf0152023410981b30b7a0bf45bb41b38c2a18aca3388770366426c6f48c368427023405480cf2836328c17b408d81521854067878b080256b414685c1011a401c10c821324290a3601380ce8153033c224861301521e2c22495ad177e01140dcd3bd176d06ce43b840108ae0dc47d540a9969a18240548a070c562efc14484168153184c43b8879213616cc37983f1008a2eda023c01f008e2c5c57986151d262b8405481b300222c6c58e828f21362374844859909e906ce579868114c60e9458140a988822bcc30a89290c563a2c8ea887710f22374469968f2a9a19d427a8fa50e221a6435f86a90b89011e00f80cf1d2602a4023820d19462ddc24e85c10119011e30a80cf16e218246518c3f008e034e37983d481533a4c0678bb9169a02a42de841700262efa054ce232dfe21e4441833b106a1c045d24027804e3e92046c00d16e5011e61f800d1875009eadb8e8a803f011c0498027003e011c046943d184d02360698aad011a30f46f6875516e102360699307155a2dc42238bf1051a1ecc61887411c8640c4470855911a61abc61d4047811a5ac4046801f004e011c58b408d803e02343078b13019e04046168045184a50ac5f6408d803e009c6138b17019e2c5c1258625020202340228c3108be0dc41f78bf1089e135a00fc1b3003e02a40d996b10371007e0d996b10366007c0138047164506ce00f83ff03660fcc0138e3b156d0ffe1f985fd0366007c01393cf18ba442c5be87550d92316c2dc854887e706cca1e81b9803e009c5fe41b3804e007c0d9840b004e007ca1c81b2802f0b6400b96a683672adc59180cf17fa1ecc2de86c90fb22df2030c7dd1075007e00f8093003e034c013801f00c206cc2278407036e546439984712a0653b4212837507e506ce0138a9f0c46092c3aa8c130a0e176439981db0a7e1532030c06101a7116ca1a83ff0cfe06cc87980af081101866f6840716c6188c39980d32142109420d8470803f009c030801f2d62) (ReplayFast.packedGroup 6 0x7a139c0950c2206d4316887911a61f4c43b82430c12144404685d9058234fc06c8dfd0ef6138433a855f067102560da8093049609cc2ac809516c909ce0468b5f0d3a2d8c22285d9081a1e2c13982cf859e2d92139c5d908b609ca167c6110b761dc41678626812b188c28387dd03b6151c2158094855b500400f41b5812629d4a1e8093011a2a6c15681e308be17641fd81a5036a089a1b9c62d10f2590444142ef9a2a2aba0dac1b5094a58cc95542ad8bb20d0417782ad15850bbe0d98373056b345456542ad840a345214dc409105902562eb809484c3023460983d317f908662f790a0842706d4252869e8197103c1434091803606b4065809082a342bc0f183fb02a217940d6969304b9054685781e302a106de7218b868367390c847849481cb078c17740a98ae2098204ed0ff003d023604680e504320032046c37f01ca02a400f808d17565b74543815b013902a60548ded001902a61bf80e50152003404e8611055a16e42dd81b3088232bc0db8213051906ce1bf80e5013a0ab42dd81b305360e8400642ad83660a6c1bf80e501520034203809d0c2218ac3f0887910ee0dc45b182a1855a16ca14dc371001a112423841b386fe039404e86110b1e02a4006808d039e110465781b70bb21fec39b8d8d0b7606cc146c81d15410236046800c840b102443c406991a2236484d87a704d2426c122826b04fe01a2072c00d0f820a6c2ec8733080e06dc87f828d056a207411d8031054248fc102856501c90e86b7a8c1086e755c443b4253869e54ac15b843502de094c1998425058e0e82119c1af08a209241b8845d046632d21aec8770fda58345b042018402305219cc8510d821b5c407889c800f35cc0038e2a85db075465c42cf8e465c1a129c34f0be904ae7218c6e801b00341bf800b033e0d1ca748e93033e00341bf800b09960b9c2278f5100220bb41a3818704a604ac167956506e62bb2167c187033e00341bf800b05ce113c7a880110996094c176812b0262184c5998ae5051e582416542538022184c57e83d515ee17fc56e419f801a0dfc005921b1d26067a101c6dd2d1d067e006837f00160d2424185fd0f66061c22784cb0406094c1678ae5033e299a167c187001a0dfc00584cb0f66113c241834904065594129ca5f15ee2b74246815a8407105c57390e10fbd067e340812a830f033c006837f001603e617386e30959003600681870a7a094c07c85b90996033c578824507de0dc41bf800b08ba184c7d584890fa2234431685f70efa156c39b91db1d7244840e9859303a22384472884f1956144c0cf8aea830f0dfc0058c9b001a033c00884cb01f216e407685bb15e204c409584b9001a033c1bf800b26d655942ab8a670f621c2a07cc37f0016326c00680110996184c067862b10ee237457891551d72070c39b82030256204c58340a19f4a3634745833922a9003600680a109960dfc0058e93078616e407c8b0b0b762c3a0bdcaff0b762bea07cc733092e0d042968aed15ba0b3cab28ae481cb05bc1b883ef059e061c0938435269d02861bf800b0996326c0508613001a1444578862b10f2234c43b909b06fe002c6c68d730e6e070c101812b08825a3caa687ed0cea2ccc064c2450c5621dc84d88791f4a36347158d7319561afc34c87390b361ad497780c90a09028600684cb004e2bc2006ce9301ca0e942e085bd0b720dfc0058441001a083439982a1078603040508b9a801b132c2de85c101f216e41bf800b06ba1ccc150800d01822f8c050c0d506aa0282006c00d02f62f421aec61307c635844af920b2bb620ac33a86bf11ba0d743c140f99356255c00989a281cb3a4c17683a50b7a170426584570b720dfc00580e50c121ccc07c845d06e20fbc1678fab0fa2234429684971722199c64140f9970e03e40098c6c81cb0bb41d285bd0b82132c22b85b91c0a1f7c2a080e51729115e5ec800d17b90e961d282450c2a115c220862b28ce328c43c88d319565a3caa686751b1a3e9434c87110d7e1b3a22bc3a50c2a18ac43b909b28ce0bb41bf800b1b1a35cc0e187370406301a1d2ce9305da184c31588790a22132c22b86130c56220c41a887911a6132c1bf800b1b1a5a3caa68d611f4a1cdc34c86bf0e2219dc3d78b5085db0dfc64d800a82f71d343d741798b8e44d2098c0cf00220e94184412b891e2cea07ccca318e103b60088b0e81ab0bb4095850b01da0352050c0a102f205ec09880f88a9318f4060452d8c1251aca36852d0aca049a2a2d5f510f1094e00882528a7f134483f4233a42608ca290c0ab2a3d145e7218b0689eb013c9bc44d79c86299a265c37f21fe002eb0e800a8973559459744899f5621da099c6090a0e04cc09680f90a5e00ca005c00b0912027402384b90e661f84265837107de14f478b85bb0b72110472982c316162b7c1a0973326d653c458644cb813a011c244800b09721f842dd85b908823a4cab28b2f15ca394c16183412d1e5ccc9b5851d074912e6023800b09120274308801f0e6612e42dc85bb15f62bc47498add06822bf409785290676297c20284ca8973110402f86d126522bc2005c0470912007c57c893b013a184400585b92aca2cb42ad853d0e6e2b9c3c191db2242111c3c98068801718442c7862b22aa3a2c83d887703aa04545348b2d07de3e9402986e90a96))))) (q (q (q (ReplayFast.packedGroup 6 0x53406380c10ba206d40ea862d0aae07a417d8a9c83ab02dc06380c1003621e446984bb29ed06d630a83df092a32e441588330386426c414826b0c5a0454af081e8818f08fc05b808d0882055c0748615018e18b431581e904c220ac236833b0461031e0468441047e185405b815701d20534122801b10ee21e4441909b11a620d4135846b08da06c42ec954d2d1e1c8c1c1838b07121b4c2c488271cf6031c18887ff1f323e6c44885bb0d75053604684410c2a2a6c2ab83cb0c5a5b1c02381150df2517c3f68bfa81d302342208615154630044eb806517ea1be400e80c10a4a085419d8331181502de0748441003608fc30a814d0bbe02dc0d885f904720f741d0414d803608fc14281d50c2a053460d85530c5a220c41a81b5092a30320a6c01b047e07542208615042a06c42ec81b5029a16ec60441d5811a300c0ea823517fd075604685bb22aa07540da8bfa850b0234220823f0c2a055c00d8c01183e08540da8c0a847f184c0ab8019175e08fc5438557011a2e9c21e862d110620d424a90a917522e941fd803b2062232419d8284847f006c00c823f01d22ec211fc019011a2e9c0da81b31751077e05a823e81d3055c00d81b10b92457c917805701d21b940ef8526842706c4301414da2aa05340e1930a839f098441541b587f618ea0abc1b5003609242a481cf10ee06d40ab8a9f003632a41ca8c10839f055c00c8bab036a2a7c309801b21362374a14826b1ae650c45f8811503861ba43ab82d70a9618d40e741d98d8a1bbc40188b082af055c15b801b0362183422083330c2a32bc1ca86150bb20764aa6862d0e4615642c3821303ba2fca199c0190c2618b42ac83951759055e441883510f2234c43b82b7003211048548157011a1104441883510ee23745d38ba5092a3e843fc846b22622ea4176c7370dd20f7419d8396856f06d400c8a87056e185400d82490c560e5455085bb0a910ade046879d10ee220c3f68835153a11ac23683dd067610bcb068a9882af11043bd968f0da2426c30a826b011a11042368157067611ac674801b0c1a505473d8fc107124a040234231881e02ec3428230851b0fec3b641dd8df204720dace09003706d408a801b03ba0a3415b8e2b2d8e1f7c42e8c12856f006c1e7428d803206d400d81dd051a045414dc4090a310a363bb83a483bb2d8c00dc2b7053618540da811504d6426c415916307ba1f7c3e9908b032621dc340801b011a2a6c24a8a9d0f920774146429b8032006c15b829b021e2ebc54380e10aae3d1214dc01b056e10fc00c82ed150e2e9414d90a885db0adc14d801900362a1c0468ba7092a2ea41768559233e2eb2176c2b70c26081431641dd9a2a030200dc2b7036a006c30a811504d61f7c745909b1056192c04680b50b72504473d823109b22ffa00dc01b00322ebc00c808d0bb202d4a08936b1cf6154c1188bac803706d4283808d0c1204cc00d969f282106960ee81a4850b1cdc14242b7836a045404682b705da1854135909b0fca20ac4728a7516be10f424a846d16c20cec139971a856f06d41768615022a09ac3f288e5213620ac3ef88d3048a023409c8b5f16ba10f4235943108da0c4c20c83830ef509cea1886e9066106d600c808d298609cc15b833317562a7c6098bfd0c2a155c0da4333856e09cc00c94c30c262eac1f983b101810ade5b182738032023419983390d0209cc5d783d3174d09ce19983390d020064a61850704e60cecb6491471c221be415b839f01762b4a139c681087e3f5c2368559105a2eb43e9827286730ccca61835d0c2a0ce41ea8aa30c5a154c1ff908b03260a3219cc35d0666530c0468a9b07fe5ccc1f980d700da167c19c8aa087ff18543e887d32136237443c800f21123e84315859900d90d7600c94c3150d0ccea618019082e0ffc0878b4b011a2d7c5b3843d0aae0f2c6538d9d11925b1c5ae833b1dea1ba419982cd06b9105e176861507fe530c0468b5f087a32bc5ae86f905ae03040d9945f16c10ffea618a7487cf0fcc06043d590ee21e4441909b0fa620d4844908b22c6070c0c983dd2c610f3e00c8baa8787320c1d8c40904d323843ef88791d720f9c13443a597b20fcc20483b117b90c66b6394b9063223221d0c1c319710dce729877c8673193468a42ed80322d2a003c27f000d079e1fd81e704790b3e21f8cb90b321a8a139c3ff2e65098684d88dd11fe35ca11ac0b7046239eca08421587be0bb2049c0b506ce05d200cc0190126044e06080cb8b92158c0f2851b28ee04f409f8239015e08d2058c36d07be27da04ac5d90362182c31b85850e5e3bda00cc0950162024ca29940f04be107465984230836182c10a80190096032a058c679012b023404a8113059e155c2ac8b6718023064311827304c2116c33f9577003202c406542738bae06cc1398c0a859f024c55181e9287a175c046809315362a7c0d98a9d04e7078c1fd9479034a04f40a18842822750f408980950c22024c046827308860b3c13083d303663f5c605833d00722fd2167c44306e62a7a139cc010eaa2a6a0dac3cf0c59044e0498a75036a02345af85d9081a1e2c2228113059d06d60468b5f16c610f40d98fd716c200e4b8d4095836a02541398559055a50f422187771822500420484fd17e509ce04a82730c2218b443c840d279a1e2c1a990072c02) (q (ReplayFast.packedGroup 6 0xe96885801a8747008400d43a1819e2ce457c8a6907962c5a1cfc7d900350e265b884431fe10e0e00d8af084b700442fe801a842f006c58441ad8f66006a0d0c34118c5067ea0d80768323067c53240bd85761d2c1eb4021832206842bb80bd004213c20c8c7ad042e1094229825b0322423205ec623035a06842bb820901790866207825f0bb206c433c94530836090484391e9043205921c0c34f24fd0cde00e80c083cb593424b85d5066e13e403d80f1228a1f1cb024091a8ee11fc0f2809086c31f4c303435d849618243a4802f0ac6171c27b828312c10cbe0ed8a20831b06343b743178c165ab2184c34921c90c1e87892f48603171c395876685af04e416b42fb883a4fa2179c6f90e5a04e46e74165812a514a04cc1650132059417982fb030e01146518bc5178650ac5d342fb80ee0ab4179c44502ca16f403b86110c5621e4469877d0da201c422281650b7a1844315887911a61df436882f305ea1e2c35842f58b7a18443158883106a220465188d716a50bce14f807682cb33b40b242e183ee2c120f0c077050e00343ec8b0482cb0a1c0b28077056e0c020b2c28700ee05940f087d916110786143816505c22c220b2c1e105e605940d9807703ee0a1c0068b0703ee0d5415983f905b2005c73d948682cb163c0b2843d00ee0a1c17a82fb1ca6235435785bb16150bee1438b0285eb1f6403b4165850e2bc4143807702ca05ec24e42f385c20bd417942e186c20b8217ac61100ee0a1c326862b1a2a16e42d0402b826a0d5423082e701fe00ac3af832e85e70a1c56f42e1850e01dc22292b50dd20b847d285bb02ca2cda170cfa50ff22384469894900ee0a1c33e428592922b82100c355026a1f9a0f0c36703c20a1c58481b3060d07860f0807683d7020c03b41e181fe0e6a03bcced00ed048e130960d07ba538a03bc201050e033c0918077162e2c243058287019e2ce40088e570422096459b81a90aa6078418b88c880ef0a1c0678123001a01dc00881eb16362c9c5a2843d11aa2c342dd8211167d07ae0918077050e003400880cf03d60b845948285161e154c1088b4085c301dc09181eb050e033c00682e1160a110418c855304222c92170c287019e01dc09181eb001a10f418c88d50aa616e4130882b08d611b41ee833b05c22c2c05c868c85c3048c07580fb0c16096408482c1813e19120f5c287019e01dc02389290a4a0cec581860b050e03ec12c8e57035203ac10881e102ea042458c807b0aa6264c2a5412380ee0a1c30a80cf05822ce40f58b1715ce2c241b0828f04c210bc31581231fd10b06143800d00ee033c17982e116060b04180839f06310bce0068011019e2c74576821309560c22170c287001a01dc06782e116362c9c57581cf8882073a170c287001a01dc30a80cf05f60b84571843f051e098446a42e1850e033c03b82fb2aca1854222831911aa16e4130882b11a211ac1ee828f06c20a1c0678ae507021dec18a847501720b8439182df05ea0bcc2c642fb8c2a011c1c48ae105f633d2180c00d160901de676828706ba033c1c18af3001a2bd457c801115fe01dc0d98af706022bc21c1c287019e0d7457e801100ee2bc407d84530422182c72b826302f62bec0d48fa50aa6078418b435d80ee0d9c1c14077850e033c03b8af906ba2bcc14380cf00222bfc57882e7050e003457a81b30aa22bda1aec287019e2b7457e801115fe003457a843d0c22071e097864d038e18b203bc367050e0034067807706ba49f4582435da4fa04d423082870022033c5878b090e5a1be4311826f054a504c0e185030b9e0d741d0945f16610e8612186112c860a3c1ec878286bb00e45724077850e033c03b835c873f00440678b0f0c222b7c586812f038f21740e3936880ef11141438011019e04dc64e96b5019a05dc03b80d700fa0e544a686e90022033c3fc88e10fa6095c5768ae703662b921cacb1d162e06cc58a4389910620d443c8445162e190c5704201850e004409c872d0df2152c1008e7e87070a1c0088137193a365406696b5083632ec84686650bb90e06575855315d10d76005801f15e90ba617386150c5a21e436382e8869b5594637434787f609aa18bc6e906c2373c18b426ba1362374029826b286239fc1d141cf91aa073c0944339825e0cce28a80bf038f10fc12181c719e21f4446895ff2115071e1c0838329dd068e2ec801b10f219340e38bc910ba4daa014c02903450c2618c82c31ca653c4b9942fb84c20a3a174c6131aa10ade37196b68347100c0d18820850f006c0758361016a103c18a828683c303ac0f042858c2a091421e96c7297218b418888791106106446988352a9a0e0c235423f868e49ea0f5c01103d508e63048648846b1174a24414d8c460532118c43d2661084e008830884030d3433941e98b7213620eac3470ce106d60238c2e830f081c0c3400b86fe002a016c511005903ae07582e8819f081c06741578692168a0a6c24b0ca903a6316862b0ab2154c2dd83e71501031ea2a82d5298502de08a954a803750f400d40a18c2a1514315401b816e055c00d8019011a304c5d58bfd0c2a031c54f8557079618b45f8887710f2426c46984450ef61c8c0d885d90c6e4b04a7b85ef182a08041fd845d1f56341c13080a1079252fc73f40c78426006a05bc0b7047e18540ab844101d2) (ReplayFast.packedGroup 6 0x4eac316855917b105863aa8079025d057652f8a8b12822a3a033c081001601a40328a7316a6019c56e8b4f05620ec436887b3018217b431e414987e22eaa097caf911022f1204bc0cf15fa0f4c57a408180d2019400d87b30102025c371831d0a2204bc03c840926aa21e46548bd8825f2d4c9aa833d16aa15648a0409780361ecc04b835f081a50ac3c5841301a21d545e98bc91c861d0447090310fa6580469f815d20b103465ab8b5100e7155c039409780ce1d5403c8bda80cf2d5c03383c881030194034801b14e6020404b831d151d025e00d86e30f6618440688a8b012e0b2c2dd8a9081a3193468a935515210206032806900361ecc2ec8a73088e090c3088a93051e23743c18e430e6e2a34a158a8f025e0cec0d187fb0c5618b45458591066501e61218611067a4eaca21893102b620b439c873d0b222524a4186eb03a501a6032824900d201e404080d10a9201940348079001602040a480d103ca0584022878b089a083c9de8bc2841f0194034807901020344005814903ca0584503878b0c2605a6222869a82c31e2c3098af515f6111434d8ca88293163c032806900f2020406886132dba07940a485bd140e5bfc43e8bd90f76141c2ac81691fd2407c81580d70e0645d4956414995f205ecb6d40d1819e0e0a040c7b301a21f6457e85571b3a40c44418741106a2bdc9d5942b15f101e6309806900ca006c3d984530c1606c418b85d900f20cf49d593f310561c8c46e858725821e142f7820e80f3176400d8453062e035c0d88e87073e2f6c2ab8d9d119240c443e87410f762f3c34981a50112105a034c24900ca0e9452f80cf0a9201941d28a5f00162a2c30980450b7a2a343348661151d019603c806500d205240b080c104b61ecc31e80811bc21bf42f6416187b20484651840915c1052603480650c2a33a41e587e511ca1e1437481610182084c040c63d0a0e4c648a4824f010205220b0c07900ca01a467487e511ca18543c286eb023e448434c87df11a60f2c00582450e7241ec65185910bd620940e9843880d3019403c8069008e29dc5318161039f42f406088150fa101a603c80650c2a01a4060825b0c12073c2e386f311c21e143c186e90e6e0f3a0e7c25b0016185453c8a5d0c7a51946f08a7f0f161704042c66914f901a6651812114ba02142048a6c80cb01e430a801b0f6601a403280472aca111409080a70fa6234c6ce8ca90c5616e40e7854f08122dca0e7c04716ea30d4340942b07110196034801b0f6601e430a824519d20f2c08f87df21361f9443b88e51952559489087850e7a1ce4375806520f61644412850303a6073c37194dd171250ac5c841cf848a0f2c67487df00361ecc08f91210e7a1ce43f288e50c2a1e14375907b0b2220940e980650e6e426c43b8ca9039d074e46987d3088e34fc9448dfd19560f9a0e7cb990d222e4a034c01b0f6601e430a8069008e29dcab28121155658042ec83fb28562ab4074c2cf1ffd01a603c801b0f6601a4371935501d21024090c61504d103a600d87b32aca17f430a8a7b14fe03a41a3887680d301e400d87b32aca081c0348445039e04840428a7f14f616eca1588d5079101a600d87b32aca081c30a81d3088e01a49448723010a2aec6638ac4810b111c30a8245051e09fc04241d394f2113c17e412180f2006c09081cf8f6655945408ac5039e50ac5664121888a006c3d995650c2a0484315826111a20a3c3bd8a7b0e460feca5f874b0e8e0a7405d84928243006c3d982070c2a091443b869b04c209fc3c588d5079202162238615048a0a3c84d88dd04c235cc71587850f0633d402f837903a6048437686eb0e7221e436a83d50ca101e6124808500f20be41ff8ca316050be604280790f6605843ec8047019e2c6c0538d9c82c3328c53140d18fb2033a03cc0470c16185400d839f03621ecc229826301de176403c9565014e36743168c35034a13c40f380a52d85029e2228615048a21dc43c88dd04c209fc46987850f06017c3bd873d0e72025635f87270e3901e600d84530bb2182c0d8826301de1ecc30a956515560fec0d284f103ce029403c8aaf00a616ec706408584920ffc042809519d2047c84d88771952448439b80a703ca328c674909b10ee32a400d8b0a814f0f2c00d80cf02622cfc2ea806509662c2204ac0851946006c5304085810a3a1ca15809507961f640984095810a50ac74387d9019e5594533408588a6182c3ec8085074246b417c84f10916163c22088d501a212dc0538e6a810b033c2298615062e035c0428ce90796047c3f1909b2242559440388771952025419e8caf08de0584208843d11660c8204ac453062e03bc2ec81b118de100c64040858bb2114c18b81b1056a021404a856709e21104ab283190f7a08f605181e6810b114c18b80ef0bb206c43058e5308821dec46a872304c2161c415856708d613c405283dd047a0214ae9441783ce13c215ad56508a60c5c07785d903622b041fd81a509e2079c0528079056a014c43b4403834a13c405281e687ff03041f9c63d04b50f9e06c86750f290886283861f0b6e5a3411043d9819e011c58d83d315c10f5e21e90a885fb0bf453d43d58fa6110c97a8cab0d710f3e30f863d26321efc127814880131ce439e86eb0ef61df4393800887932d4c53e83cb17250ec630885bd0cd1))) (q (ReplayFast.packedGroup 6 0x1522007c009019e002c311801f049616f4304812a80130024005824b001e0194b5887b307e6006458e400f8176002c3118009049601cc007804707b2076c3c5870d06be2c0a007c00f00e7002c31180090496042c099813f01760024005801f07b205741e98c3d0366193461a8ca900e6310a0aec0bb00120f645b8878d16e9053630481db010a489a085c00b013202ec004801f155a29dc53181b3155601cc32682ee80cb0024005806502961ecc099406581760024005810b00c902ee005862304960534067860d03b61f7405d414d80160e8c0f586230012007c125863f07e60e541238b02801f002cb588009001e298a099c0191605042e00f828700ee0e4c58b86e90509019600481ad14c501063918040801301940a58009019e002c00f824b0c46182431e81db0182489c2de810a8257076c913810b888a0e3404241038c46092c93584bf010502ee9139269010a049c25a8003029a040c252914e810b50549aa84a50265020e934860d0a0e16dc3fa84bd0c0203c42b4817280cb0024067800b04960194b5880830c7a01b2041c00b00120194309801f140e1e2c0b440658012033c005829f00ca002406786130016007c1258549110216f404240658012033c005824b010615240058009019e007c04187d9140e220c41a88d7153d002605d810b0016002422d801f0496188c3c5806507a60cbc6868b0c80cb02ec03280090016092c085814b07e61e2c311812b065e2baa095c55720622b7ca15856082170024032800b0496188cb5880bb14ba042c0ed8a468217184c12d8a6d00da0a3c53088dd2856135a05dc01b001638ec00440798dc644da004c6130016007c311810b017610f419e83d7105620b446e88d30f0a1ba400485072dfe27b42dc86d1244e153cad091370006015c0a640098016007c08580bb07ae20cc4148d9d00120194109807915d502ee032810b0012184c005801f04962b9c1e98b3902c2102443c8ca90c56178c59b40098216052c03286130016007c00d87b300120cf41eb830b27e627b4a21882b0ab2155c39287270da21cf446e80790f0a1bac912889d0cc625f49aa897480130194085801b0016188c125813f0016007c0a5801b0f66184c0ae83d3146200246548c8100e604ac63788e111c61d041b6960110320f04152840f0176121a004c44510ee21e446e88d30f0a00243c1415d8016052c00d87b31726155c818874101022e1a0a1c1e32545042e032800b003e042c0a1829f02b9058631e8b3a82bb002c00f80650216050c1258a5d14d2193471185b90c7a18120a1c4450c2601dc5368a5d038e29a2085c00b0c46092c00d810b027f1b8c0ed935504365674099c0030299042e143801b0f66184c005801f088a042c0d981331c4618b42dd813f04862524b2186e90f0616440a183391589050e22f81a506ae08b209fca7b14fe01cea3c81e3034a050c09e813f00e504ce326808114f5042e143801b0f66184c0058a7d159a0a3c46e8e4315820206a3c81a506ae0822039c0a50f8501960058ce700160194283860d0c46092c0ed81e52b3a000c0a681030a5d019600583a300ca052c309801f04b60304039824716120cf4185944327e615642ab87370e46173459f40738296096c060861300e606cc1858557166101ce0a5825b01822ce40398b2c80cb0194673800a80cb002c12581eb074629a41ff800b074607ac00f81b314ce091c53040478016003e71d801a8017003c0328287001601dc099800f00ca0a1c005810b055e011c309807700ce02645ac90bd08121f6c43c88db0c561abc040410b801e0194143800b00ee042c099c09900ce2f2a085c065008e111403b807102661b442de805e810317045f14047801e019403b8067050e026457f400f80ca003c0ae804700ee042c033808082bb0a1c04c8b1d0253019c03b410b80ee019c0238ca316ee067c07e8c3f0b3e10f41f28d011889003e03282870016003c0858ca30c2a01dc0338081081221e431585b90b820682040cca3041a111c30a90bd03361f443ed92150142236c0e485b90b82153c63b80811905042e2238287001601dc033809908122ca447087df105a50c4715871b02521ba408a8b3b0a960da43c581612a76042a007c065050e002c0078ca300ee05740338b83088a01dc65181a3172a394c20088d4834701dc65183690f1605845cd85c11f4a195c02f41618f160da49aa870d0da217a20aecca300ee09240cf807102661f6431e86d11f1e0dcc62e4133888a01dc124819f01fa01c431e859f0da2017c15885c11905003e1438077013204cc222800f0293019c5764133850e002c0f08ae2801f01dc143819f00e21b443be88d31ca6003c59d408187ea09aa033c63d049a10dc09982ea80cb0194033804701022bcc0a48b4d11021ecc5d2414980ce0194023808115e6033c2228a8903ca2eec2d588791106234c41a877b11ae1c8c5dc844d0f16052406085c713f505263c58af30f6a06e2040c06700ca2a240238081169a0f4c5de8205003601940338a89008e02045a683d3177a1b8c3d98ca926aa2eea040c06500ce17645448e87073e1e445dc4067ac3a019a034c61314be2a2c06790bd11021f4c0368879002618ac2e08a9080cf0204005806900ca019c309815d012e05843d980c12dba05242dc85630c12004c270882d10f2) (q (ReplayFast.packedGroup 6 0xd82013c01f0c26009c016c4430c5621e43e9860701ae01dc30483b700bd001e84d8006804f007c013802d2d620fd43098005088a18ac43c88d30ef61c8c04c878b2cf62d62016c009003e009c1a8861307ea58347064027804e04a400f4027804e00140168b94804f009c00f80770c1200240f9800505e9009e00f8287000a0122011c02700ed007e01180410c26016c315887710f223743e990bd00ca00ec28b80c10c5e007a032c6130c5621e43e990bd10ee2374b0089e7042e1a1c3d9405b8c26008c0208005088a18ac43c88d30ef61c8c03280c1003e158c30485c7213e51ac02d81c1049a18f2032c0230c2618ac43b88dd008200147218ae5194601945a840418082002c67a88792c02176406f404180161844004801b05ce00140208459068a112c315887711ba593c72190d916a101060058611000a1114315887710f2237446981b70ef6538c6c687230bb20f74993403b801200ec3d940238082008a023c325001101063fe80088047184c02080230c561934309862b10f21f4c85e88d3088a0024534821700be1d5494487b30e4e032487f812e804700b40208047000a184c2228ae700be18ac43c88d30ef61c9c39280730182008ca3d8b528083010400d40838276055a020c041001101ce002800921fe0bd2024c02d15cd011e002802d14f90106b3c8fa480770d14225864119e900c61f2839c805b10f430980310011007e067800b0f6603b2002c005019e01cc032801f000a061c067800903ee2e9c0048005019e328c01640398a0e46c200fc005019e00240238005019e0024016801f07620012016c0c10033092400c40238c2618ac43b88dd2136081c01682451c5635cca188eb904fe045c0e286990d7e1a5a00fc049000a033c124801f0296008c2de85488047002400280cf28020014067801f029609242a48005003e002406781f7088a017c309862b10f2234c3bd81e50da218340c38ca317b21564a0a901f205639ec2bc876508623f0200fc445000a033c004801f0b7216f42e0802301aa0d5410081e519062f6401c86d10efa234484d82bd1c0a31b201cc56301fa1834a43853327ea128c2848e6707d223443df80410ef5008e0f28aca803f0014067844500be1b440388009000a007c3da8ca3158200e454740118716087a002c009000a003400882e1000a003400880230296002412d8b270182155c4649031160a1ba43a0965716410046011814b0492002404180110182006637c80188023008c002803b0022002404181f7012a15640d9811c812b184c316888302322c1a041c011087a00ec002802302960024186825b018206cc4998b310aae3674464903110f21cf439c88d30ef602543be40118046052c04180c10076004405382490c79020e01d8011014e008c2ac8005001204ac0988695010504c601d8011014e008c2ac80052aca04760f28b2e814f008c2ab8005001204c41954011888a184c002802302960024316887911a61dec39180a70182004408e879b0c1a092457c95cd213e188400181a9037644a4219850b02a50476008800905ba5b1a053c87711ba00ec0028009061a390c3438695014e2bda041c1e515f500ee01180050106047401d8557161a15640f28b0a8077002401d903111920cec39b86e90b6904ae00281e5166d0476004834b0106001458440a5a1fe2bd2032d0ff001101263cd8008800b008c052839f00ca002400d804900160474002810b0aae15645e4929317c1042e308800905ce40c4316874110f22f0c4698202800b0474004801b00920b9c22980051792155c08540058492001208ec0650016002400d80490366020c3c68bd2821759e4464406580361f640324005835e0fb497680050e850196004801b0092002c0328e1501772f6c91087cf1b3902961cf8023048a002c3088009061a5594052810b119240c4b63862d01761a6439c811710ee426c6b981d10b36214436286ef1152200417284411045042e0528065001604844699565003600242ab855918ea1be4aa685d70c1606c472b811d218102ee005861100120c34053862c814b019400d80090692002cab282e7061a38546378d9d10ee029cb278c4f084a101c8da40838012114c12489cf0df20d24173845d0df60c2415f827b03120c0a011c02300ee01ce00480478c1a03f409c914f05ae0d5437c82f309e605d2011c2490046011c036863d0021011e011800900e6008c023844d001255945338353280901ce87f8a5e808f007c0118a61004629a40c881b314ce011c1238a5e808f06440d98a672cb20022018d4e31b1a44b41768fa480470924004801b00160b9c0248e15008e008c54581fd151a1d046c683490b72546c03940238012006c0058e15008e0b9c22985fd2aca0e7c18b8e5700ca2ad41a484070e6600c42388023297e10941ba9535073101ce0ee8e1e808f002400d80490016011c0d98065151a002400d800b008e10f41cf806508a60c5c07785d903620b9c2fe830d048a048465588d30a4a1df43bd833b0da21c8c181869f0c6e15d489185670aca19ec052966a80cb006c229831701de17640d8860b00120b9c22e81a50fe6079c1a4955c808f002400d804900160ad4547401f80121be4124800b00da004400cc61f26320514041400f8e462582005c01b050e1eca004c00f0012033c005824b053e) (ReplayFast.packedGroup 6 0x1ec2604049800a303c3a08c22808f17644d280c703bd00e630b80e88033002c06085d10122011c306850700160304144861f0ba2092400c8221000600e43fa85690452386c07884bf23de103cb4a4047801603042b1801502c901163a4876a808302b40f4804106f6137483c404189d241d201ac01b000a527a013c005190a2b5419e8c46801f43f403f9112801b001408f89fd0e3e312a005c00d21fe002c007942d260e2334a078027080e003411981af08a2565c8f48252804f101c1ba951c8017003ca16957501de002a007c147000a003c00690ff179a009cab28c56804f00140a88bcd2cb23012007c00d12aa00340078027221600d487f803b800a2eca01ac005088a186410a8c0e805b103c3b84027804e0032015d6570566197c0b7402787f60d3c36682b3006a1202011c00501850086ab9877a803f001460b401b800a2a9a009c005181d0036006802104310036a0b8005001a442c5d9400d8bb2474400280132aca30e40068bf88027176400991d1091600148858aa68027505cb0e800f800a442c60b400d88a60c5c2ec81b1034a08f4278400b880e0a4c1b5835b278a1d72004c46104de440409d81410bde17942614005801243fc007800d001618440468009089e0d2400290e111c221e467a84ef0f05001600d800f011a003400482f1000a0a1c1a4801300160dfc5a98a73021603442ac853716a9006e007808d001a002417880050692004c005844f2aca048446990e108fa2e1a009c00f011a53a4004400f8026003c37b8008801f004c004801b0c62004c0048077003600ac04c800f1805006e004801300ee003c143801b01320b5c5e58b29041a317200dc00f000a0024009807701320b5c5c14013803600ec17b802d004e033c011801f001e004c5ff82050b5500ee01380cf003e003c6518046804f007c00d800f1609008e01686130036003c0c880cf0c12008c17b801301a62ae2011c00f005a006c0c880cf0012328ca008068803f007c00d800f0f66009c01d80230b7216ec0c88b250eaa0d04593401f8036003c0168041003e2c140678049001e2ff200fc02d0036007a020c02d088e090c00d800f0f660114020805b0b7a281c2488d8d00be21dc43c86bf0e7a1ce413f88d30e2e4a2202dc681001e029400440418f6600b402280410036003c5918205140d01163d9802d088e006c007800903222adc02284912cf22ad2024c681008f0ab45d3402d801e00145af8027800a003c00d8ae300120c343d985bd008a3e9437483a88037002400d8e15004e002400d8349005a010493e84470016184400d800f0012011c340815b0092238447287d310520cfc12b40499c861fe4b3c8bc2808f006c0078009178a0ba42ac877718b101063aa800f0012316c340927d179100b6013800b0c22003c0168877051e33d468a8abb0b720d0455c402d801e009c55b844700161844004801b06920b9c46e8e430f061fe455a87370dd211741fd8123046a0cd4b5780831515009e007800514f2002400d8349004e155c37c92b51701009e002800f0016006c004830d119240c437487410751008e3d985bd0075007e0078191156e083404e8a8a801f003c00f802300ee002416b80770b720d0417980088047003c00f80270b8216f403b80050046019c5cd4027801e007c002828700ee008c57485bb0291008e29a8076803f003c004801f0046009c19b85b90b7a16ec2d085bd0b1e16e40048341081249f4090817a804f008c00f800f00120cdc2228005001216f433e88d104c2500456e4023803e003c2dc80cf04b60304011802707a62c340678009069200b459c844b28564384ab48b30805b0024340927d012d009e00f800f0b72096c0608023019e184c0048a6d051e2984130927d00d1008e12d80c1019e001452e8aeb0aae367456f887711ba390c9b58ae528562b9a00fc01b003e1034023401f8046007c004801b0bfa0d2401389490dd24ad2013c01b0012003c00585bb0c221ddc1e1927d17b1007e00d80091c2a008c01383d3001e002c2dd800900360d2400f81b30d022524374927d00122f4c5f083fb034a0aa42f9401f803600240118027069249f41e9800b003e2f6c1fd8121029e58a2013c01b0012385400d80090692003c01184430486002c30885b9061a009c4a4936b2c861e0c37486990b221c243688dfd1072234428a8851018a0762013c00f0016008c00d80090c222b34147826124fa2a3a011c00f001616ec00d80090046385400d800b000a002429b8b9103662e240d286e306921be410d85f28047003c00585bb0046111400d80090692002c002927d25021b443be88d111b209844148d9d16ad008e00d8005001229fc0118e1514f9008e002800b001206cc8cf8a7a803f007c1e9834d0175007e5609565151d003e00f8613005a007c004800f06a2111402f8fa50da21ba44ea400f803e0a1c01380230092184c02083e100ca0024230804500b604d4ad28005088a01dc315887911a618242b185c7001e1dea032c00505922d4a02dc00505922e52020c00500822b9a024c613000a2e1c020c0310591008e013801f02960104024800528ce328c0118b8c8093052c0208615050e00140048ae50c563e94745844510ee1fb4374811507762b9c17193ac808318541228009061a110c050862b033a065c43b8879000e)))) (q (q (ReplayFast.packedGroup 6 0x33c02783e10062116c06e880d1a1a020a06ec0e1217a1f5c3dd8555011e058c9e087cc819f00c422d8d0d00250316067803108b618841af86e32c7e0312067c0cf00620d948db40cf80620374a00845b0c42033c87e80e726321bfc205801681cf00c42a18a46819f033c2b492690dfe1bf423c847b083a1d142d687630e41033e36f85a7024d014606e803108b6343408b4031809e037406590ff28f600c406180f102ae03b403a844707c6119c41687d3216e0d74085403181960374018835d036100c602790ff0062014406480a1067a3fdc1ad808680a3032c85e87d3105a1f5c3dd803128f6092c4a0863d03e6071c19d8050806351ec1258031217a1f5c3e987bb105a2504067863d00a2071a067c031217a1f4440b8243088a51ec87f8621013205249d4836d07c2158c2e38313061e0c442f088491eb23f6c1df87370a865ca2028c04f01c25264151880d023100c6027814b019651ec87f862101920284018833d0ac6033c1ad8fe3101a171c3ad80c70b5a023c1be80511e05031688081ef0b8501d60da833d01d901ce08e833d014901960708086809f046c1b38171009e046cb58807501ba032c0328073053e06c2039c941053e0312032c29f0215013e08d96b100ea110409b8e0101ba0d9c0658511036205c407380c302ae0f8ca5880bf0c8e20b408b80d70da201cc075817500ca013c13b40e7819614440d8811b026e0d9c0b88c9d02ee07bc0fa80e7020d05c609b8c9d04da05da08dc17102ca032c05380dd01fa20340018941023602ea0b8d63d003503761028171040a032c06e818102d20b5c0d8418181ba081409b8e012d62052c03a818107ba0f8c0ae836708c21be4a3f852104ed0606102829f040a04dc1b38177040a0d9c06e96b1029601d418d813701ae040423094510df251fc216841f080a5522080c0bf01410376102831b2d62052c03a81371c02032c107820d0202067c22096b1038220ac41688dd10461f4c46986a1019e392c69f8dfd251206040cc86750e26004c13e83b90dd6198c153889d01ba4892106c2052d62052c03a80cb026e380422084150026067c0e083e31056178439b84a08203032c0cf82052d62052c03a80cb063604dc700820f041a11040e0882d11a60404aa6877d0cea033c38981c1105a20ac402828106fe084c37686eb0e29084e3e98d3f01ae0c34191833b02ea004c068809f07c6217403e840520a5083e12180ce841b1104b588823105607040cf42058c1e008c0b284410196029c24c81871ac220b4469877d0da20f8c4af87232652006a101c4a71011080614e835b05b507de0ad90b702a107ce0a4812103e603b41f08075101a0464047801f03ee070c3e68729019107de2e3802f0c4206e438741f3804601d20f5c4ed07a101d60b2801f03e61bc409b862106b207ac25f81f500ea47bc2d784ed07d107ae09b81ea83e704dca2e801f03d71884194827083d334ec08e417181d604dc1ac8d95193a109c0f781f502a6385c0b841e787d637d20f2c1e3099e3cc20f1c1df03c213942668f2a83c313a4273853e83bf1e7c65084eb09aa41f20eec1dd0c521fa446741dd8c52077426e84c51e55077679284d120e5076e08b819f028e1ed400941d9822e007c4a0819e836f0fbc1b8882b054220b2083c90f010e041ca0e801f1282021a083c78b1282007a043c0cf0f12021c0674055889a015412f80a680ab081c07e818719ce048c026856d0e6e0ebc060404d814e061c3da80fc8097188c22f90a1220207b41048121004603b412380c903360134025805500ae0b547c48ef91f02023c76b404d848e188c22f90a1220207b41048295004603b409080c903360d6c02f830500fe06dc08e86db01c23cd402683f902da58443cc41058296580c0798105020e03043a685c703f249b2083d42b0242008c0769603020e032485e87d1213604140798de90252117c13c930c83a750ac0b288fd0276002c0e9959b0192111c0948e2b0fbe1f4c6948d3f04ea04720e9c11528f204a408f8327013100ae01587470d5907461b382de838f05446b0811c838b1a0c38741c1803e358400941b9846e16c40c441b7883a3d52002c0050fed06c600282aa835f001417f41ad800a53320d3c0052d31068e00294f283430014580419f800a2c420c8c0051229061e0028ac882f700145594173800a2fe20b7c005178105a60028b1e82cb00145684161800a2b620aec0051871056e0028b8e82af001462b4151800a31f20a7c00518f105260028c72828f00146114145800a323a0a0c00517d504fe0028ba2827700146454135800a2f92099c00516b504c60028be8825f00145eb412b800a2f32094c00517bd048e0028a968243001459e411d800a322208cc0051909045e0028c048217001463440fd800a2afa078c005165503be0028c6a81db001462f40e9800a2d2206fc005166903560028aee81a700145a140d1800a3082067c00516d503260028b96818f00145ce40c5800a2e82061c005170902ee0028a84815b00142ae40a7800a29c2052c005189502860028b78813b00146264099800a310204bc005191902560028ad481230014632408d800a311a041c005183901fe370966e80f70d640d340778ee61dd404d4073800a59945c24069800a2b4456483df157d019620d932080bf0d6c371963e80b7) (q (ReplayFast.packedGroup 6 0x350209ac1cd028a088a07ec135203240b407e900e826b059409a81632011059680b81132019009e271802682c7137c01341618aaa009a0a9c4dd004d053e26d8026828b16fc013413589a6009a091c4d1004d046626780268227132401340fd898e009a07cc4c5004d03c6274802681d3139401340858c120212073c443060d012e85b804a81c702e40e8407b81ee01ea06fc40f19c5017603b805c80ff0d6c03f40d386b61e5a067c0770521032e097800d01bd020e09581a1128204ca028c051010501a603481b4818f008c004408f811e009a062c0ab013e00ca020c0410a02009a05dd0011ff63d748bb8ffc81633c3c03cc2c7074d00fe12586230b5100a60588023022e00a4b1e812a805302c40118251005206d401f81168053186c1328023005250a428387df0fa634fc06b8079022d02c601180b10256008c00680ec8163008c08b80b124fa01d2058c02301da44c4053d4df105a102408540a5803e025e1f18012812b03a407881b301bd020e06f83df01e1015627f80c5004d013607680cf0275006e27d81dd004d00260048e9300aa059407e80090032029c1f2843d0036048c29d846b01822054415401b8036002400c8083009a1ca406040838036091c00440558012198402a4027804e587408c85d3004e587408c86392c3a020a048d6512cc1023616883c68107009c3c4811880db0fac2ce4027921e023404881af004e01b40d980b0804f023401382470105023604881af012a009c00c80d311ae20ac46e909b026a543c6b98e2b28623ae4aa0808d0386045437487372c5a01b2013c0a5012206bc013894101a5009e052809700da009c47e8144804f02440d780a5012e01b41fd84650c2e590c3c187850e6e1ba405d872327e60cec1cb8026817702440d796430f061cdc2ec8097051a01b204bc0910bb2025c0608091036606ba04bc091035e0f7c04a8563138232c44b18193095e025a048c0470122013c0488441028a185c06383b30e8202ea063c09101a60f8c05dd6b500d902460698441026a11a403680bb028a14ec48c809107ba020c196859d014902ee09a861b088202ec23595db105a1ba4469968f01061b441ac870881771104069813508d201b43a6846507ba05e406540b1809e0512006c00d004602c437c844108d2055c1a78330816300340a5853b066d003613280b1087a003419e861b0cda01a40ae400d81620f9421e814b0572290c41580c12136237430f8e2b0e360032058c023091606d2052c90f018d01b6487814e80d301a40b483fb02de01b405285d9008e05ec00c80a1216e590c3ed88db1d7202762ca928880db01a40b48173008e06942ec83fb214a0d5c37187b7236608e2034c16f128214ec05085970139015602a8008807f582c061402982560e3c085402188860e42004c03f0036039c71d80bb007e006c05880e702ca10fc0c3800907ba01a41ab835b05264f14014817d095a1b443be811311a1002605d803f0162039c0b28187087e090c0a980fd06da1764004817b01c6238447188e711a6106440c88352a9a08c4391830f081e515a004c43f08c20024391802101f100262ec951500da00220a9c0bb007e006c05880e7030e059407188e111a655342958dfc8227237407140e7803600fcb1e80bb014e02c42238187007e06440b283e301ce25042bd95db0766191c38886bf0e7e1c5a058c03f2b3602c40b2801b007e02ec053894100b203f2058d42b003501b6058806c81f351d406040e39c86044a01fc03f01c60d7c00d40e3807e4f340a9403f82ca048c30d803f02c2054c05d80f902f6006c1a4842101c6101c0fe844f08ee061c0ba88e10fbe38ba071c165003605ec21f861b048605c405f916319722704071882b02fe001a07cc03f02a602ec091801b02ca10fc72982c31bfa4a24b99908b0da21c8c1ad80d703260c1440e91230d3d00fe0a980bb0246058c0bd943d007e03e400d41758692147a01fc16502f6111c12180fd003605c405f9163138220ac01f8197000d05c6b2c806882c75874091844702ca394c161877d2a1a34fa0a9c1230176029c223961d02ca250423480fd030e0fbc0db913106760d0c0bd803508ee1cea093c441003d046e08d80ed087e030a08dc43d08860322073c61701cd043602780c0820f043c79e806580ca0342081c0b90199039e027806c81bb041c08b40cf8f6a0522025c02311d203b2018c0310276182c06484470bca0594304811d1a521f4400f909b11ba059401180ed009604a49a893c90292074c090404b9c860524857804a8063182c0b280c9088e17942f386090b8e047469487d11cce00c409440c583be078c0f081e51e51026e1a7928080af052c00c405187c60f940ab404f901a0144001804e80a3182c028404f818a01442b180cf04ba026c12586210c02143c0278057018a171c2c2404f818a0144027814b021a054c131841d083650ec11340cf818a1fbc028409b80a21834283880d0c42092c00181030fea180437886f50ad2049c04d820305a5032e069809107ca0462062c0510b8e18840dd81a90412182c0eb890280a351ec018845b00a23434043405180a2111412180cf06da032c06281b1009e42f43e880dd0062208c17185c7005e0f840cd8307051618844068097011e1f3406881c308960d7c0dc830281bb014406580c50362) (ReplayFast.packedGroup 6 0x58740a58121018e122c0b48085003a0252042c121091605a40a582652cb2027203ac20700720f94005812a80db023c0a2822480b303ec72b807f0951012e2e3804c806b040404c402b8496188c0a6400bac46002c015804b21fe016401a80f5010e00cc0ec4059801601640d8804b005651ec03a800901ea021ca4c806d13d901d60158023022e012c0058059036200ac0a5947b0182049c22f83e5057220c441787bb0116034405b873727e61c8c2e68161011e03cc9e0816680b35004015804b053e00d4220846d105a20ac46e947b0182185c3c286230dd2489c81c86d10109012e00f802b80160164015800901ea021c02581b100ea1b4402f808181da066c45a4075805600241b3807501ee0c1409b84f480eb00ac004807501d609e203ac02b0c3a0022025c7610c121b8c07f821b24f214c41fc8279017900ae22f802b0dc6188c85a9101027a086c13c402b8056016400581b10296117c3118247010e028403a91011c960f940e187d50fa6022c416821d057205640af804a80570164005845f0242041408e8623048e42d404380a1027a0384880818b03da052c02581610baa127c3f580412bf23cd2005c0810bb20394a3d800b010e00240158065018500ae2ec80e528f6002c043800900561eac00f40c3805634fc3e9882d2262007a05bc6172e0502ce41588dd1c860432050c0a1010d024e1b383b4804f009c0498153029e3c72013d0651e36009c83640939e3203c4833407387de1d340bc406b80e601ac80780f9203101ae0a78119201100de063806b028d00ce043805f016600dc21f803b028e05cc1618e531c9634fc944877d0326035c39186d1018e0d9c1f5857f074e060c20d80330126067c0e580c28127024c05b87c4806f031c04380b300be03243e8882b11a2392c69f91632512064c06b83dd0e4600dc0c183a700674ff41b380c50532191401940c98076187c0638367213623747159431022a1ba498c81110a9901b621f824308da4fcc415867504fe03440a386d3063e510a02fc05f00d902ceb5a80c680bf017cb5a80870012566c0d889410051017e31190b5027a117c880805f04f101b6059806d0192034c004836701fe05dc08a829b010d034e03680c90dc6034c19d833d00d20b9c37c86a481a7021c21f846d105620b43e985db1a7d0326043843f0106011c00480210f4902ce059806d2cbe01a2036c06d010d02ce04380b3026214a4004804700da020a059c087091600241b3843f0166011c0d882c31ca6392c3be820b0da2030ea8492cc816702cc24580088167021c21f846b0c8e02fc02381b1128202cc0db810a816714741fc8ffc8143066c0144087ac3a03240598441008e0354043815b07c611ac050882b009e2374721813e814302cc02380d5010e04ccb0e80c902b611042344087810e02cc075961d019211041b381070266039c03d83150836109c22e80330142030c729877b0efa1c8c368838706060a5c06940e781660d9c043961d020e0c54075807b006604cc06484410226030e059808701ce030c0d581e682270ddc1b381f902260f7465241138c3611ac1d9882b0e6e426c7d583db1c560b342c54107ad6a02ce043961d0192002401180c30226041c099804f24fa117c09f80a1067a510c39b80b307ba0f9406a835728f21f1410440b3ac3a00240118113020e04cc027813f02360324043927d014242a4417808b067a510c39b845f0c46047c0a180d52142440409e81c304f203cc24f85d50166010208fc0092c3a03240438113020e04cc93e80a1067a19ac1e2835b1fc5044eb0e80090046030c064815b02ca125409f882b009e426c099950f003a0282083c61b2c3a0024011811b010e03246579659014103ce0a2808f0445039eb0e80c9027e011c29d80d4815f0ff4004409d8012024601d800d033d01460288039024101d601480c280e7405480581132041012e7c680911e8900fe0838008807301440a483e101d900ae0df8021881e052c063802b00ea00e401f85d9006a00840c980570192012c0a4836d013204a408f81a7023608ec0e182672ce60e12025c0990296015c0648129214e0fdc0d287c904820304057936700661f7c3e9804b013a047201cc021032600fc0a58057005600d42ec833d014205bc01c90a707ee06943e4823b048203040e180af269600cc3ef87d3216e01cc04ec6e301e64cb201cc14b018e068c207881d20023ffc0748ffc804300ac0a580c700ea015c2ec803f067600e419e80a1013a05740d1836d0042039c391828b081e11ca04ec03f0056052c0638039067a01a201cc0570252032404c95991c9500ae01c809d007e052c063805702360cec0158117010e00ecb218272813b00e4015801e8073052c00e80c1007200fc0a49565025100e60a5801d018200fc06380570236176404e81b302ca185c097840f02c600e40c9960104761f7c0e1934a813b052c063812b0186055c2e5840f29fa0272005c00b018100fea03833b279a43fc0a58035067605c401f814b21fe00d4885833d0192090c0118075023601cc02587d111ba013c060817502924ea4189878682eb052c0e94171a1fe052c01a802300ea442c08d840f0676026405085d9007e01cc0258cb10fb6068c46d947b251203041c5861702c500fe371803e82cb030c0d9815a82c70954a7787d10e46))) (q (q (ReplayFast.packedGroup 6 0x7c4a089c1017e11ac08b8195033200ec4158405000e10bc7f14003810e0084006800906ce0adc0d8801901ae20e4368809b0e121bd40018051017e005200cc021001a002415b81b100f6021c1b3807f047e05dc23a84a900d643f404994f90da20144323801480170034004800b0a2200840008367003206b40ff86b1090a1b4436f81251f663ed4056885b11324b3c0788119029e3bfc7d8805d1f5d006600680670011002e00580130032002c01081b1000200ec00ec12708d1006600f800b804206c4000800d00120d9c075800b029204a40e4861b0e161c3401e84850dd2000c02880ed06da061424d8087027603ec1608024802b0004094861b02920724076804d0ada061439b83af010d002e2208021001a00241b3870b0d621c3424286d10dd2000c5158001001a0024002d6bb0105000e20287f0800300640008003001a02ba000c01500060dfc399801d0eb200040029027204219bc45b4005801600542e3801d0eb20004002876500061ccc2ea90ff004600a487e806b203215e409180b08053005400e87652002000c00594f90149008e00a801d0eca000c39985d50b8e0034004800b21fe0d9c0788119004653e416f809f00521304924829f28b500a6006800906ce005400e876505b21754035829f2245008e87e806b1e1215e403c401d801a00241b3803d0e1e000c399800b21fe10143b4967f077a0a7c3734019801a002400a8367019a08bc64e4015802a101400140158006002c87f801521fa0154a7d87fa802b00340048003002a002c1b382d905be0a4c05a8019003e025c0cf4019809e0034004800306ce0b641498147001a0024001801500160d9c16c8293024e0b7c05a808901c6004c30b87411c860ecc4718121011604d200ac3672129000e027800d00120d9c0818003001a0024b0e800b06ce005400c802100a200741cd4021801a011c004401da0023ff4078814f02323c147fc8ffb015605ac3538623244e12a200cc40f07ba005400680090016587487f8367026e365464e86f5062a177403e8177083647ec4a680d7211a00d200ac003001a00240058015081e04dc64e86230f7225fc0358fa7095100560068009001658740238137193a01443dc80ba80070034004800b21fe0d9c32980031dfa1a2c09b8c9d0cca0052001c00d00120d9c081840f0ca60034004836700061d940e28c9d002b1ee40354003801a0024005865304960d9c00180150d161a0c09b8d95193a188c2ee831521aa05dc20d8df123f64f1c0c78523211a12c200ac0fd00b60102008c0dd033d0036b0e8023088a004400680870486250404280210bb2103c23694df27e627b4415882d0e461c9c40b827f0fa610243b68e4b1a7e034439b819d01b2017c01581f6801b008c222801102960064305808507ca235c416882f11a6022c00683f90b2e030430b83b30e6e005425d85cc802b01b4079819303860bec846400d8022008c0a58019010a235c41588dd001a182c01480cb1c86030400e861f0b8e158c00a802f075e1d14425883f040200ea014c0110046052c222804f0182013c0a58019010a0f940de86170dd20ecc15880490da20dba011c0110046052c014808700320214006812b001600e2014c4410052021401080a708d900ae3e98e4b0486065c031865910de1b0c03786d711421ada008c023005604a401f8085005a186c0a580ed088a00c42dc87650baa171c025808f04d603043e588d1039603cc008877a8063052c076802b025200fc0428045010e186c222803100ae03040268de907f21f7c3f288d311ca3c343bd40578c3e00541d5883f00a901169e481ce807f00ac094814b01da111401085d900ae021c01f80992a1e0e3c3ef8409023900fe00e834f250203047f586d104c256e2015c03f00ae021c00581490296013c0608e4311c21f4c4698dfd0da200ac0f4403f80160214027804c807302740ab402d805a00fc0058085004600e402280610296013c06096cb10562374721800b0025018601f800b005a008c0228441010a052c02780c10c4600e4125835b00c207340ab81bd0dd21c1c36882b080c35b2c417808b105623741ad80f309da07ac032865d00c2390c0a84065ad9620bc04580f30baa20cc3d3870d0de21bd414181fb00ca42dc04340658c16033c28785392582211c02a4045805a02140a5803f009e03040058149007203b41b696550dd202cc00f403f808a007c022803f0292052c01680c7010a0d6c276809503d600f41f48300808b00b40a580c7010a00fc01c800d019604ac1b6804506b658ec7fb80c1067a00740b74045805a024201fc14b005a031c04283f9007e0034022835b003d011601680850296031c1fc803f001a1d840f5801e807f04a403a9006805b1764016873300ae021c08d80a1016e01140a585d9005a1ccc02b80a1081e1dbcafd802102da06343ba86db0d96043c22a803f00ca335c7a4808d1e8e0f3406f80e91e8901162ec840f24721dbcafd82290da200b4391814b0efe23643d38e4b0326090440e823b0146490c07e81550afa01141c084290a9502de05085d9081e48e43b795fb0016013c31182290ea2196c35592690dce02ce1ad870c8143103c2ec92392bf608a4382408d881e0d6c046409d81da11040a58085016652c204ac3ad009902160cf8085034206c4371802a810b) (ReplayFast.packedGroup 4 0x1c0058129286223843e985970242021c85e807301d9002e0068009008e002c00386b10f16000c1b387090df2165c3c58003000200cc041400b801a0024358878b0006001c3a683f906ce1c24374943111c2234caa687230b8e1db2003c00d00121ac4023878b06ce1c2437480070006000437c800b0282185c00680090d62011c3c583670e121ba400081a10882000caed807500760cb4019400ba862239447387e5106a002c019805f0021002e006800900e206c46f488d7006e03ba003c0010252048409d81cb2599000e006800906ce000c00380fb0016075439682c7196d002e00680090016000c003801500420cb402880eb0032004c006800908a603ac3b2800f004d00661b380b9003601043b281f0802b1f6410880588027114c00680090082003e8d680c4800f000c124800d001600240008367000e004c2028451002a118c00787090dea1bc4162822a801f003400483670a421bf4a5a967f00ee003c37380e305be1434365809f15a604b43474015801a00241b381390df2010c05440138042001c0d88001002a00ec00e8012800f000c0068009004218cc006800900ce076a001c0210006067c0038001001a002400c814902525594033813a8033141c04380970c8e1ea405f4007810e111c00081a7001a00241b381b1014a)) (q (ReplayFast.packedGroup 3 0x37f431980868003000c00882bb001a00240058047000e1b4400094f900d2004c00240118006001c00887610311004e729968e802300340048047033e0044005844126ca001a008c0110016001c368820b116a021c1f280030a7a045a008c00b000e1b440078d7320721f7a007c0010075000e00584650005002eb0e8003000e1b440068009008e002c043800f2c3a0204090400f86e20fe400386d10002003c20d843b089204a406d877c801f002c04380070da222d40c987330afd002e006800906c60fe400383670ec2182c00f80eb0dc21b6c12c8799013e0422003c00d0012011c00083670d621c243c586e90006) (ReplayFast.packedGroup 1 0x8005000500062e98000800b1e2400040038c7200060068009000617c4006800900060fe400386d106ce004415d8001296a005c007805311a2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42381 : (runProg 6 (evenMask 217) (s42381,get4 s42381 0) p42381).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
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
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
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
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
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
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2504 := (m.upC 48 0 [32, 16] (by decide))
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
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3935 := (m.poolC true [35] [16, 32] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4121 := (m.poolC true [13, 14] [16] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4433 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4673 := (m.poolC true [42, 47] [16] 0 0 (by decide))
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
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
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
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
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
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6233 := (m.poolC false [10, 15] [12] 0 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [12] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [12] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 51] [12] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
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
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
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
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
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
  have Z6569 := (m.poolC false [34, 39] [12] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 51] [12] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [12] 0 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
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
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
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
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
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
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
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
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h16 h22 h31 h46 h56 h62 h63 h64 h80 h84 h103 h104 h106 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u116 := (R u124 (R u120 (R u84 Z2672 84) 120) 124)
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u127 := (R u63 Z3211 63)
  have good : Claims4 f s42381 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3519,(R (R (R Z7438 u16 16) u80 80) u116 116),(R u1 Z3 1)⟩,⟨Z562,Z4403,Z562,Z562⟩,⟨(R u124 Z1452 124),(R Z5434 u22 22),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u109 Z2328 109),Z6382,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨(R u65 Z127 65),Z3763,(R (R Z7797 u104 104) u116 116),(R u65 Z127 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4759,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5708,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2553 113),(R Z6540 u104 104),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z290,Z3999,Z290,Z290⟩,⟨Z1142,Z4932,Z1142,Z1142⟩,⟨(R (R Z1870 u104 104) u116 116),Z6088,(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R u120 Z2875 120),(R (R Z6780 u16 16) u80 80),(R u120 Z2875 120),(R u120 Z2875 120)⟩⟩,⟨⟨(R u1 Z414 1),Z4155,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1310,Z5118,Z1310,Z1310⟩,⟨(R u106 Z2182 106),Z6248,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R (R Z7188 u16 16) u80 80),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3585,(R (R (R (R Z7462 u16 16) u80 80) u104 104) u116 116),(R u65 Z24 65)⟩,⟨(R Z588 u16 16),Z4452,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u93 Z1487 93),(R Z5476 u22 22),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2421 109),(R Z6420 u104 104),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z174,Z3813,Z174,Z174⟩,⟨Z927,(R Z4803 u22 22),Z927,Z927⟩,⟨Z1754,(R (R Z5970 u16 16) u80 80),Z1754,Z1754⟩,⟨(R u49 Z2590 49),Z6574,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z314,Z4055,Z314,Z314⟩,⟨(R Z1169 u31 31),Z4979,(R Z1169 u31 31),(R Z1169 u31 31)⟩,⟨(R Z1946 u46 46),Z6130,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z2942,(R Z6840 u104 104),Z2942,Z2942⟩⟩,⟨⟨Z486,Z4212,Z486,Z486⟩,⟨Z1354,Z5160,Z1354,Z1354⟩,⟨Z2211,Z6288,Z2211,Z2211⟩,⟨Z3327,(R (R Z7296 u16 16) u80 80),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3642,(R (R Z7481 u16 16) u80 80),(R u1 Z41 1)⟩,⟨(R Z617 u80 80),Z4535,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u62 (R u29 Z1504 29) 62),Z5537,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u49 Z2492 49),Z6456,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3850,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z988,Z4838,Z988,Z988⟩,⟨Z1815,(R Z6008 u116 116),Z1815,Z1815⟩,⟨(R u49 Z2687 49),(R (R Z6608 u104 104) u116 116),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z343,Z4080,Z343,Z343⟩,⟨(R (R (R Z1224 u20 20) u22 22) u56 56),Z5015,(R (R (R Z1224 u20 20) u22 22) u56 56),(R (R (R Z1224 u20 20) u22 22) u56 56)⟩,⟨(R u103 Z2021 103),Z6164,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u63 Z3018 63),(R (R Z6936 u16 16) u80 80),(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨Z506,(R Z4320 u22 22),Z506,Z506⟩,⟨(R Z1382 u31 31),Z5230,(R Z1382 u31 31),(R Z1382 u31 31)⟩,⟨Z2260,(R (R (R Z6318 u16 16) u80 80) u104 104),Z2260,Z2260⟩,⟨Z3422,(R (R (R Z7403 u16 16) u80 80) u104 104),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3704,(R Z7684 u64 64),(R u1 Z89 1)⟩,⟨(R Z721 u80 80),(R Z4736 u22 22),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1593 93),Z5608,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2514 113),Z6488,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z262,Z3882,Z262,Z262⟩,⟨(R (R u84 Z1041 84) u116 116),Z4907,(R (R u84 Z1041 84) u116 116),(R (R u84 Z1041 84) u116 116)⟩,⟨Z1833,Z6052,Z1833,Z1833⟩,⟨(R u120 Z2773 120),(R Z6656 u116 116),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R Z374 u16 16),(R Z4132 u22 22),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R u120 Z1243 120),(R Z5090 u22 22),(R u120 Z1243 120),(R u120 Z1243 120)⟩,⟨(R Z2107 u42 42),(R Z6204 u104 104),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u124 Z3091 124),(R (R Z7073 u16 16) u80 80),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨Z543,(R Z4347 u22 22),Z543,Z543⟩,⟨Z1416,Z5268,Z1416,Z1416⟩,⟨(R u45 Z2305 45),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3463,(R (R (R Z7422 u16 16) u64 64) u80 80),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3545,(R (R Z7444 u16 16) u80 80),(R u1 Z8 1)⟩,⟨Z567,Z4426,Z567,Z567⟩,⟨(R u84 Z1456 84),(R Z5444 u22 22),(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u109 (R u106 Z2360 106) 109),Z6390,(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩⟩,⟨⟨Z141,Z3769,Z141,Z141⟩,⟨(R u113 (R u65 Z876 65) 113),Z4770,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5720,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2557 113),(R Z6548 u116 116),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z294,Z4007,Z294,Z294⟩,⟨Z1146,(R Z4955 u22 22),Z1146,Z1146⟩,⟨(R u109 Z1905 109),Z6096,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u120 (R (R Z2889 u104 104) u116 116) 120),(R (R Z6784 u16 16) u80 80),(R u120 (R (R Z2889 u104 104) u116 116) 120),(R u120 (R (R Z2889 u104 104) u116 116) 120)⟩⟩,⟨⟨(R u65 Z440 65),Z4170,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1322,Z5128,Z1322,Z1322⟩,⟨(R u106 Z2186 106),Z6258,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u124 (R u120 Z3307 120) 124),(R (R Z7192 u16 16) u80 80),(R u124 (R u120 Z3307 120) 124),(R u124 (R u120 Z3307 120) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3613,(R (R (R Z7466 u16 16) u80 80) u104 104),(R u65 Z28 65)⟩,⟨Z594,Z4495,Z594,Z594⟩,⟨(R u93 Z1491 93),Z5511,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R (R Z2457 u16 16) u46 46),(R Z6428 u116 116),(R (R Z2457 u16 16) u46 46),(R (R Z2457 u16 16) u46 46)⟩⟩,⟨⟨Z178,Z3820,Z178,Z178⟩,⟨Z954,Z4813,Z954,Z954⟩,⟨Z1761,Z5978,Z1761,Z1761⟩,⟨(R u113 Z2614 113),Z6582,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z328,Z4065,Z328,Z328⟩,⟨Z1190,Z4985,Z1190,Z1190⟩,⟨Z1969,(R Z6138 u104 104),Z1969,Z1969⟩,⟨(R (R Z2970 u42 42) u60 60),Z6849,(R (R Z2970 u42 42) u60 60),(R (R Z2970 u42 42) u60 60)⟩⟩,⟨⟨(R u106 Z492 106),Z4216,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1358,(R Z5210 u22 22),Z1358,Z1358⟩,⟨Z2225,(R (R Z6298 u16 16) u80 80),Z2225,Z2225⟩,⟨Z3339,(R (R Z7305 u16 16) u80 80),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3649,Z7490,(R u1 Z45 1)⟩,⟨(R u109 (R u93 Z654 93) 109),Z4566,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1527 93),Z5553,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2497 49),(R Z6464 u104 104),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R u1 Z207 1),Z3857,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u84 Z1020 84),Z4844,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1821,Z6020,Z1821,Z1821⟩,⟨(R u113 Z2708 113),(R Z6616 u104 104),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z347,Z4086,Z347,Z347⟩,⟨(R u120 Z1231 120),Z5042,(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨(R (R u103 Z2025 103) u104 104),(R (R Z6176 u16 16) u80 80),(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨(R u124 Z3033 124),(R (R (R Z6940 u16 16) u80 80) u116 116),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z518,(R Z4326 u22 22),Z518,Z518⟩,⟨Z1401,Z5238,Z1401,Z1401⟩,⟨(R u106 Z2272 106),(R (R (R Z6325 u16 16) u80 80) u116 116),(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨Z3430,(R (R Z7409 u16 16) u80 80),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3722,(R Z7696 u64 64),(R u1 Z99 1)⟩,⟨(R (R Z747 u16 16) u31 31),Z4740,(R (R Z747 u16 16) u31 31),(R (R Z747 u16 16) u31 31)⟩,⟨(R (R Z1628 u31 31) u64 64),Z5620,(R (R Z1628 u31 31) u64 64),(R (R Z1628 u31 31) u64 64)⟩,⟨(R u113 Z2521 113),Z6500,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z275,Z3923,Z275,Z275⟩,⟨(R u93 Z1076 93),Z4911,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1837,Z6064,Z1837,Z1837⟩,⟨Z2787,(R Z6668 u116 116),Z2787,Z2787⟩⟩,⟨⟨(R Z379 u16 16),Z4139,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u120 Z1247 120),(R Z5096 u22 22),(R u120 Z1247 120),(R u120 Z1247 120)⟩,⟨(R u109 Z2121 109),Z6216,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u124 (R Z3100 u116 116) 124),(R (R Z7077 u16 16) u80 80),(R u124 (R Z3100 u116 116) 124),(R u124 (R Z3100 u116 116) 124)⟩⟩,⟨⟨Z547,Z4369,Z547,Z547⟩,⟨Z1440,Z5280,Z1440,Z1440⟩,⟨(R u109 Z2315 109),Z6354,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3488,(R (R (R Z7426 u16 16) u80 80) u104 104),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3560,(R (R Z7451 u16 16) u80 80),(R u1 Z15 1)⟩,⟨Z574,Z4432,Z574,Z574⟩,⟨(R u29 Z1470 29),(R Z5454 u22 22),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2383 45),Z6402,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R Z162 u20 20),Z3793,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R Z907 u20 20),Z4774,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R Z1733 u42 42),Z5802,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u49 Z2576 49),Z6556,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z298,Z4025,Z298,Z298⟩,⟨Z1151,(R Z4961 u22 22),Z1151,Z1151⟩,⟨Z1924,(R (R Z6112 u16 16) u80 80),Z1924,Z1924⟩,⟨(R u49 Z2895 49),(R (R Z6789 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z455,(R Z4195 u22 22),Z455,Z455⟩,⟨Z1330,Z5138,Z1330,Z1330⟩,⟨Z2192,Z6266,Z2192,Z2192⟩,⟨Z3318,(R (R (R Z7196 u16 16) u80 80) u116 116),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3617,(R (R Z7470 u16 16) u80 80),(R u65 Z32 65)⟩,⟨Z606,Z4517,Z606,Z606⟩,⟨(R u93 Z1495 93),Z5521,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2467,Z6436,Z2467,Z2467⟩⟩,⟨⟨Z182,Z3824,Z182,Z182⟩,⟨(R Z960 u20 20),Z4820,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1789,Z5988,Z1789,Z1789⟩,⟨(R Z2626 u116 116),Z6590,(R Z2626 u116 116),(R Z2626 u116 116)⟩⟩,⟨⟨Z332,Z4072,Z332,Z332⟩,⟨Z1196,Z4993,Z1196,Z1196⟩,⟨(R Z1973 u104 104),(R Z6146 u116 116),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u124 Z2987 124),(R Z6863 u116 116),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R u106 Z498 106),Z4234,(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1364,(R Z5216 u22 22),Z1364,Z1364⟩,⟨Z2238,(R (R Z6308 u16 16) u80 80),Z2238,Z2238⟩,⟨Z3359,(R Z7369 u64 64),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3665,(R Z7577 u64 64),(R u65 Z65 65)⟩,⟨Z671,Z4597,Z671,Z671⟩,⟨(R u93 Z1532 93),Z5588,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2505 49),(R Z6472 u116 116),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3873,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u84 Z1027 84),Z4854,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1825,Z6034,Z1825,Z1825⟩,⟨Z2734,(R Z6630 u116 116),Z2734,Z2734⟩⟩,⟨⟨Z357,Z4101,Z357,Z357⟩,⟨Z1235,Z5061,Z1235,Z1235⟩,⟨(R u103 Z2029 103),Z6184,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R Z3051 u127 127),(R Z6951 u104 104),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨Z525,(R Z4330 u22 22),Z525,Z525⟩,⟨Z1407,Z5248,Z1407,Z1407⟩,⟨(R u124 Z2278 124),(R (R Z6332 u16 16) u80 80),(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3451,(R (R Z7413 u16 16) u80 80),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3739,(R Z7733 u104 104),(R u1 Z103 1)⟩,⟨(R Z772 u80 80),Z4746,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1650,Z5657,Z1650,Z1650⟩,⟨(R u49 Z2525 49),(R Z6512 u116 116),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z282,Z3979,Z282,Z282⟩,⟨Z1091,(R Z4922 u22 22),Z1091,Z1091⟩,⟨Z1846,(R Z6072 u104 104),Z1846,Z1846⟩,⟨(R u120 (R u103 Z2816 103) 120),Z6696,(R u120 (R u103 Z2816 103) 120),(R u120 (R u103 Z2816 103) 120)⟩⟩,⟨⟨(R Z400 u80 80),Z4147,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R u93 Z1281 93),Z5104,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u106 Z2170 106),(R (R Z6233 u16 16) u80 80),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u124 (R Z3104 u116 116) 124),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u124 (R Z3104 u116 116) 124),(R u124 (R Z3104 u116 116) 124)⟩⟩,⟨⟨Z554,Z4377,Z554,Z554⟩,⟨(R u84 Z1444 84),(R Z5420 u22 22),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u109 Z2319 109),Z6362,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3496,(R (R Z7430 u16 16) u80 80),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3575,(R (R (R Z7455 u16 16) u80 80) u116 116),(R u65 Z20 65)⟩,⟨Z581,Z4446,Z581,Z581⟩,⟨(R (R (R u29 Z1483 29) u31 31) u61 61),(R Z5464 u22 22),(R (R (R u29 Z1483 29) u31 31) u61 61),(R (R (R u29 Z1483 29) u31 31) u61 61)⟩,⟨(R u45 Z2395 45),Z6412,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R Z166 u20 20),Z3799,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u84 Z923 84),(R Z4799 u22 22),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1750,Z5960,Z1750,Z1750⟩,⟨(R u49 Z2586 49),Z6564,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z303,Z4032,Z303,Z303⟩,⟨Z1158,Z4969,Z1158,Z1158⟩,⟨Z1936,Z6120,Z1936,Z1936⟩,⟨(R u113 Z2921 113),Z6829,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z470,Z4203,Z470,Z470⟩,⟨Z1348,Z5148,Z1348,Z1348⟩,⟨Z2199,Z6276,Z2199,Z2199⟩,⟨Z3323,Z7208,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3633,(R (R (R Z7474 u16 16) u80 80) u116 116),(R u1 Z37 1)⟩,⟨(R Z613 u80 80),Z4530,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1499 93),Z5527,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R (R Z2486 u80 80) u104 104),Z6444,(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩⟩,⟨⟨(R u84 Z186 84),Z3845,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u84 Z970 84),Z4828,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1799,Z5996,Z1799,Z1799⟩,⟨(R (R Z2652 u20 20) u60 60),(R Z6602 u104 104),(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨(R u103 Z336 103),Z4076,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1200,Z5003,Z1200,Z1200⟩,⟨(R u103 Z2015 103),Z6156,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u63 Z3011 63),(R (R Z6932 u16 16) u80 80),(R u63 Z3011 63),(R u63 Z3011 63)⟩⟩,⟨⟨Z502,(R Z4314 u22 22),Z502,Z502⟩,⟨Z1375,Z5224,Z1375,Z1375⟩,⟨Z2242,(R (R Z6313 u16 16) u80 80),Z2242,Z2242⟩,⟨Z3385,(R (R Z7399 u16 16) u80 80),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3691,(R Z7642 u64 64),(R u65 Z69 65)⟩,⟨Z714,Z4675,Z714,Z714⟩,⟨(R u93 Z1581 93),Z5598,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2510 113),Z6480,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z249,Z3878,Z249,Z249⟩,⟨(R (R u84 Z1037 84) u116 116),Z4871,(R (R u84 Z1037 84) u116 116),(R (R u84 Z1037 84) u116 116)⟩,⟨Z1829,(R (R Z6044 u16 16) u80 80),Z1829,Z1829⟩,⟨(R u120 Z2763 120),Z6640,(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z365,Z4122,Z365,Z365⟩,⟨(R u84 Z1239 84),Z5067,(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨Z2048,Z6196,Z2048,Z2048⟩,⟨(R u124 Z3084 124),(R (R Z7069 u16 16) u80 80),(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨Z536,(R Z4334 u22 22),Z536,Z536⟩,⟨Z1411,Z5258,Z1411,Z1411⟩,⟨(R u124 (R u106 Z2284 106) 124),(R (R Z6340 u16 16) u80 80),(R u124 (R u106 Z2284 106) 124),(R u124 (R u106 Z2284 106) 124)⟩,⟨Z3456,(R (R (R Z7417 u16 16) u80 80) u116 116),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3759,(R Z7748 u116 116),(R u65 Z117 65)⟩,⟨Z830,Z4755,Z830,Z830⟩,⟨(R Z1656 u80 80),Z5667,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u49 Z2529 49),Z6528,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z286,(R Z3991 u22 22),Z286,Z286⟩,⟨Z1134,Z4926,Z1134,Z1134⟩,⟨(R (R Z1865 u104 104) u116 116),(R Z6080 u116 116),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R u120 (R u103 Z2823 103) 120),(R (R Z6749 u16 16) u80 80),(R u120 (R u103 Z2823 103) 120),(R u120 (R u103 Z2823 103) 120)⟩⟩,⟨⟨(R (R Z404 u80 80) u104 104),Z4151,(R (R Z404 u80 80) u104 104),(R (R Z404 u80 80) u104 104)⟩,⟨(R u93 Z1293 93),Z5110,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u106 Z2177 106),Z6240,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),(R Z7117 u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩,⟨⟨Z558,Z4386,Z558,Z558⟩,⟨(R u124 (R u84 Z1448 84) 124),(R Z5426 u22 22),(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,⟨(R u109 Z2323 109),Z6374,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3503,(R (R Z7434 u16 16) u80 80),Z3503,Z3503⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3525,(R (R Z7441 u16 16) u80 80),(R u1 Z4 1)⟩,⟨Z563,Z4404,Z563,Z563⟩,⟨(R u84 Z1453 84),(R Z5437 u22 22),(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u109 (R u106 Z2356 106) 109),Z6384,(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩⟩,⟨⟨(R u65 Z128 65),Z3764,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4762,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5711,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2554 113),Z6542,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z291,Z4000,Z291,Z291⟩,⟨Z1143,(R Z4952 u22 22),Z1143,Z1143⟩,⟨Z1871,Z6090,Z1871,Z1871⟩,⟨(R u120 Z2881 120),(R (R Z6781 u16 16) u80 80),(R u120 Z2881 120),(R u120 Z2881 120)⟩⟩,⟨⟨(R u1 Z415 1),Z4165,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1311,Z5121,Z1311,Z1311⟩,⟨(R u106 Z2183 106),Z6252,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R (R Z7189 u16 16) u80 80),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3589,(R (R (R Z7463 u16 16) u80 80) u104 104),(R u65 Z25 65)⟩,⟨(R Z590 u16 16),Z4470,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u93 Z1488 93),(R Z5494 u22 22),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6422,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨(R u84 Z175 84),Z3814,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z934,(R Z4804 u22 22),Z934,Z934⟩,⟨(R u106 Z1755 106),(R (R Z5972 u16 16) u80 80),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u49 Z2591 49),Z6576,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z317,(R Z4062 u22 22),Z317,Z317⟩,⟨(R Z1170 u31 31),Z4980,(R Z1170 u31 31),(R Z1170 u31 31)⟩,⟨Z1957,Z6132,Z1957,Z1957⟩,⟨Z2946,Z6841,Z2946,Z2946⟩⟩,⟨⟨Z488,Z4213,Z488,Z488⟩,⟨Z1355,Z5178,Z1355,Z1355⟩,⟨Z2215,(R (R Z6293 u16 16) u80 80),Z2215,Z2215⟩,⟨Z3328,(R (R Z7298 u16 16) u80 80),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3644,(R (R Z7484 u16 16) u80 80),(R u1 Z42 1)⟩,⟨(R u45 (R u29 Z628 29) 45),Z4536,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1506 29),Z5542,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2493 49),Z6458,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3852,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u84 Z1016 84),Z4839,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1818,Z6010,Z1818,Z1818⟩,⟨(R u49 Z2688 49),(R Z6610 u104 104),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u103 Z344 103),Z4082,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u84 Z1228 84),Z5016,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R u103 Z2022 103),(R Z6166 u64 64),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R Z3023 u60 60),(R (R Z6937 u16 16) u80 80),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z512,(R Z4322 u22 22),Z512,Z512⟩,⟨(R Z1383 u31 31),Z5235,(R Z1383 u31 31),(R Z1383 u31 31)⟩,⟨(R (R Z2266 u42 42) u60 60),(R (R (R Z6320 u16 16) u80 80) u104 104),(R (R Z2266 u42 42) u60 60),(R (R Z2266 u42 42) u60 60)⟩,⟨Z3424,(R (R Z7404 u16 16) u80 80),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3716,(R Z7687 u64 64),(R u1 Z90 1)⟩,⟨Z722,Z4737,Z722,Z722⟩,⟨(R Z1604 u127 127),Z5611,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u113 Z2516 113),Z6494,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z265,Z3883,Z265,Z265⟩,⟨Z1042,Z4908,Z1042,Z1042⟩,⟨Z1834,Z6054,Z1834,Z1834⟩,⟨(R u120 Z2776 120),(R Z6660 u116 116),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R Z375 u16 16),Z4134,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u84 Z1244 84),(R Z5091 u22 22),(R u84 Z1244 84),(R u84 Z1244 84)⟩,⟨(R u109 (R u106 Z2110 106) 109),Z6208,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨(R u124 Z3094 124),(R (R (R Z7074 u16 16) u80 80) u104 104),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨Z544,(R Z4350 u22 22),Z544,Z544⟩,⟨Z1419,Z5271,Z1419,Z1419⟩,⟨(R (R (R u45 Z2312 45) u46 46) u61 61),(R (R (R Z6348 u16 16) u64 64) u80 80),(R (R (R u45 Z2312 45) u46 46) u61 61),(R (R (R u45 Z2312 45) u46 46) u61 61)⟩,⟨Z3464,(R (R Z7423 u16 16) u80 80),Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3546,(R (R (R Z7445 u16 16) u80 80) u104 104),(R u1 Z10 1)⟩,⟨Z568,Z4428,Z568,Z568⟩,⟨(R u124 (R u84 Z1457 84) 124),(R Z5445 u22 22),(R u124 (R u84 Z1457 84) 124),(R u124 (R u84 Z1457 84) 124)⟩,⟨(R u109 (R u106 Z2362 106) 109),Z6392,(R u109 (R u106 Z2362 106) 109),(R u109 (R u106 Z2362 106) 109)⟩⟩,⟨⟨Z148,Z3771,Z148,Z148⟩,⟨Z883,Z4771,Z883,Z883⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5738,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2558 113),Z6550,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z295,Z4011,Z295,Z295⟩,⟨Z1147,(R Z4956 u22 22),Z1147,Z1147⟩,⟨(R u109 Z1906 109),Z6106,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u120 (R Z2890 u104 104) 120),(R (R (R Z6785 u16 16) u80 80) u104 104),(R u120 (R Z2890 u104 104) 120),(R u120 (R Z2890 u104 104) 120)⟩⟩,⟨⟨(R u65 Z441 65),Z4171,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1323,Z5129,Z1323,Z1323⟩,⟨(R u106 Z2187 106),Z6260,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u124 (R u120 Z3308 120) 124),(R (R Z7193 u16 16) u80 80),(R u124 (R u120 Z3308 120) 124),(R u124 (R u120 Z3308 120) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3614,(R (R (R (R Z7467 u16 16) u64 64) u80 80) u104 104),(R u65 Z29 65)⟩,⟨Z595,Z4496,Z595,Z595⟩,⟨(R u93 Z1492 93),Z5512,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R (R (R Z2458 u16 16) u46 46) u64 64),Z6430,(R (R (R Z2458 u16 16) u46 46) u64 64),(R (R (R Z2458 u16 16) u46 46) u64 64)⟩⟩,⟨⟨(R u84 Z179 84),Z3821,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R Z957 u20 20),Z4814,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1765,Z5980,Z1765,Z1765⟩,⟨(R u113 Z2615 113),Z6584,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z329,Z4068,Z329,Z329⟩,⟨Z1191,Z4986,Z1191,Z1191⟩,⟨Z1970,(R Z6140 u104 104),Z1970,Z1970⟩,⟨(R u124 (R u106 Z2975 106) 124),(R Z6850 u116 116),(R u124 (R u106 Z2975 106) 124),(R u124 (R u106 Z2975 106) 124)⟩⟩,⟨⟨(R u106 Z495 106),Z4229,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1359,(R Z5211 u22 22),Z1359,Z1359⟩,⟨Z2235,(R (R Z6300 u16 16) u80 80),Z2235,Z2235⟩,⟨Z3351,Z7323,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3651,(R Z7511 u64 64),(R u65 Z62 65)⟩,⟨(R u109 (R u93 Z660 93) 109),Z4567,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1528 93),Z5554,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2500 49),Z6466,(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3861,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u84 Z1021 84),Z4849,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1822,Z6022,Z1822,Z1822⟩,⟨(R u113 Z2714 113),(R Z6620 u104 104),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z353,Z4087,Z353,Z353⟩,⟨(R u84 Z1232 84),(R Z5058 u22 22),(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨(R (R u103 Z2026 103) u104 104),Z6178,(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨(R u124 Z3034 124),(R (R Z6943 u16 16) u80 80),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z519,(R Z4327 u22 22),Z519,Z519⟩,⟨Z1403,Z5241,Z1403,Z1403⟩,⟨(R u124 Z2274 124),(R (R (R Z6326 u16 16) u80 80) u116 116),(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z3432,(R (R (R Z7410 u16 16) u64 64) u80 80),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3729,(R Z7704 u64 64),(R u1 Z100 1)⟩,⟨(R (R Z748 u16 16) u31 31),Z4741,(R (R Z748 u16 16) u31 31),(R (R Z748 u16 16) u31 31)⟩,⟨(R (R (R Z1629 u16 16) u31 31) u64 64),Z5638,(R (R (R Z1629 u16 16) u31 31) u64 64),(R (R (R Z1629 u16 16) u31 31) u64 64)⟩,⟨Z2522,(R Z6502 u104 104),Z2522,Z2522⟩⟩,⟨⟨Z276,Z3935,Z276,Z276⟩,⟨(R u93 Z1077 93),Z4912,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1838,Z6066,Z1838,Z1838⟩,⟨(R u63 Z2802 63),Z6676,(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨Z380,Z4142,Z380,Z380⟩,⟨Z1254,(R Z5097 u22 22),Z1254,Z1254⟩,⟨(R u109 Z2122 109),Z6220,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u124 Z3101 124),(R (R Z7078 u16 16) u80 80),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨Z548,Z4370,Z548,Z548⟩,⟨(R u84 Z1441 84),Z5298,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u109 Z2316 109),Z6356,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3489,(R (R Z7427 u16 16) u80 80),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3564,(R (R (R Z7452 u16 16) u64 64) u80 80),(R u1 Z16 1)⟩,⟨Z575,Z4433,Z575,Z575⟩,⟨(R u29 Z1471 29),(R Z5455 u22 22),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u63 (R u45 Z2385 45) 63),Z6404,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩⟩,⟨⟨Z163,Z3794,Z163,Z163⟩,⟨(R u84 Z920 84),Z4775,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1735,Z5954,Z1735,Z1735⟩,⟨(R u49 Z2577 49),Z6558,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z299,Z4027,Z299,Z299⟩,⟨Z1152,Z4966,Z1152,Z1152⟩,⟨Z1927,Z6114,Z1927,Z1927⟩,⟨(R u49 Z2902 49),(R (R Z6791 u16 16) u80 80),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z459,(R Z4196 u22 22),Z459,Z459⟩,⟨Z1333,Z5139,Z1333,Z1333⟩,⟨Z2193,Z6268,Z2193,Z2193⟩,⟨Z3319,(R (R Z7199 u16 16) u80 80),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3618,(R (R Z7471 u16 16) u80 80),(R u65 Z34 65)⟩,⟨Z607,Z4518,Z607,Z607⟩,⟨(R u93 Z1496 93),Z5522,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2473,Z6438,Z2473,Z2473⟩⟩,⟨⟨(R u84 Z183 84),Z3830,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u84 Z967 84),Z4821,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u103 Z1796 103),Z5990,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R (R Z2649 u56 56) u60 60),Z6592,(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨(R u103 Z333 103),Z4073,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1197,Z4996,Z1197,Z1197⟩,⟨(R Z1974 u104 104),(R Z6148 u116 116),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u124 (R u106 Z2988 106) 124),(R (R Z6886 u16 16) u80 80),(R u124 (R u106 Z2988 106) 124),(R u124 (R u106 Z2988 106) 124)⟩⟩,⟨⟨Z499,Z4235,Z499,Z499⟩,⟨Z1368,(R Z5217 u22 22),Z1368,Z1368⟩,⟨Z2239,(R (R Z6309 u16 16) u80 80),Z2239,Z2239⟩,⟨Z3373,(R (R Z7376 u64 64) u104 104),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3668,(R Z7580 u104 104),(R u65 Z66 65)⟩,⟨(R (R Z693 u16 16) u46 46),Z4599,(R (R Z693 u16 16) u46 46),(R (R Z693 u16 16) u46 46)⟩,⟨(R u93 Z1534 93),Z5589,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2506 113),Z6474,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3874,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u84 Z1029 84),Z4862,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1826,Z6036,Z1826,Z1826⟩,⟨(R u62 Z2742 62),(R Z6632 u116 116),(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨Z359,Z4103,Z359,Z359⟩,⟨(R u120 Z1236 120),Z5062,(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨Z2041,Z6188,Z2041,Z2041⟩,⟨(R u124 Z3079 124),(R (R Z7038 u16 16) u80 80),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z530,(R Z4331 u22 22),Z530,Z530⟩,⟨Z1408,Z5249,Z1408,Z1408⟩,⟨(R u124 (R u106 Z2280 106) 124),(R (R Z6334 u16 16) u80 80),(R u124 (R u106 Z2280 106) 124),(R u124 (R u106 Z2280 106) 124)⟩,⟨Z3452,(R (R Z7414 u16 16) u80 80),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3741,(R Z7735 u116 116),(R u1 Z104 1)⟩,⟨(R Z773 u80 80),Z4751,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R Z1653 u80 80),Z5658,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u49 Z2526 49),Z6516,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z283,Z3980,Z283,Z283⟩,⟨Z1127,Z4923,Z1127,Z1127⟩,⟨Z1848,Z6074,Z1848,Z1848⟩,⟨(R u120 Z2817 120),Z6704,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z4148,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨(R u93 Z1286 93),Z5105,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u106 Z2171 106),(R (R Z6234 u16 16) u80 80),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7099 u104 104),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z555,Z4378,Z555,Z555⟩,⟨Z1445,(R Z5421 u22 22),Z1445,Z1445⟩,⟨(R u109 Z2320 109),Z6364,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3498,(R (R Z7431 u16 16) u80 80),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3578,(R (R Z7459 u16 16) u80 80),(R u65 Z21 65)⟩,⟨Z585,Z4447,Z585,Z585⟩,⟨(R u93 Z1484 93),(R Z5467 u22 22),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u63 (R u45 Z2398 45) 63),Z6414,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩⟩,⟨⟨(R Z167 u20 20),Z3800,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R u84 Z924 84),(R Z4800 u22 22),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1751,Z5962,Z1751,Z1751⟩,⟨(R u49 Z2587 49),(R Z6569 u104 104),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z305,Z4050,Z305,Z305⟩,⟨Z1161,Z4970,Z1161,Z1161⟩,⟨Z1937,Z6122,Z1937,Z1937⟩,⟨(R u113 Z2928 113),(R Z6831 u104 104),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z471,Z4207,Z471,Z471⟩,⟨Z1350,Z5151,Z1350,Z1350⟩,⟨Z2205,Z6278,Z2205,Z2205⟩,⟨Z3324,(R Z7209 u116 116),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3635,(R (R (R Z7476 u16 16) u80 80) u116 116),(R u1 Z38 1)⟩,⟨(R Z614 u80 80),Z4531,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1500,Z5532,Z1500,Z1500⟩,⟨(R (R Z2487 u80 80) u104 104),(R Z6448 u64 64),(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩⟩,⟨⟨(R u84 Z187 84),Z3847,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u84 Z971 84),Z4829,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1800,(R Z5998 u104 104),Z1800,Z1800⟩,⟨(R (R (R Z2653 u20 20) u56 56) u60 60),(R Z6604 u104 104),(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R (R Z2653 u20 20) u56 56) u60 60)⟩⟩,⟨⟨Z340,Z4077,Z340,Z340⟩,⟨Z1201,Z5006,Z1201,Z1201⟩,⟨(R u103 Z2016 103),Z6158,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u63 Z3012 63),(R (R Z6933 u16 16) u80 80),(R u63 Z3012 63),(R u63 Z3012 63)⟩⟩,⟨⟨(R u106 Z503 106),(R Z4316 u22 22),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1376,Z5225,Z1376,Z1376⟩,⟨Z2247,(R (R Z6314 u16 16) u80 80),Z2247,Z2247⟩,⟨Z3395,(R (R Z7400 u16 16) u80 80),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3694,(R Z7651 u64 64),(R u65 Z70 65)⟩,⟨(R Z718 u80 80),Z4676,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1582 93),Z5599,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2511 113),Z6482,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z251,Z3879,Z251,Z251⟩,⟨(R (R u84 Z1038 84) u116 116),Z4889,(R (R u84 Z1038 84) u116 116),(R (R u84 Z1038 84) u116 116)⟩,⟨Z1830,Z6046,Z1830,Z1830⟩,⟨(R u120 Z2764 120),Z6644,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z366,Z4123,Z366,Z366⟩,⟨(R u120 (R u84 Z1240 84) 120),Z5068,(R u120 (R u84 Z1240 84) 120),(R u120 (R u84 Z1240 84) 120)⟩,⟨(R (R Z2053 u39 39) u56 56),Z6198,(R (R Z2053 u39 39) u56 56),(R (R Z2053 u39 39) u56 56)⟩,⟨(R u124 Z3085 124),(R (R Z7070 u16 16) u80 80),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨Z539,(R Z4335 u22 22),Z539,Z539⟩,⟨Z1412,Z5259,Z1412,Z1412⟩,⟨(R u124 Z2285 124),(R (R Z6342 u16 16) u80 80),(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨Z3458,(R (R Z7419 u16 16) u80 80),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3760,(R Z7769 u104 104),(R u65 Z118 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4756,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1657 u80 80),Z5674,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u49 Z2530 49),Z6534,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z287,(R Z3992 u22 22),Z287,Z287⟩,⟨Z1137,Z4927,Z1137,Z1137⟩,⟨(R (R Z1867 u104 104) u116 116),Z6082,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R u103 Z2829 103),Z6766,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R (R Z405 u80 80) u104 104),Z4152,(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,⟨(R u93 Z1299 93),Z5115,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u106 Z2178 106),Z6242,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64),(R Z7148 u104 104),(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨Z559,Z4398,Z559,Z559⟩,⟨(R u124 Z1449 124),(R Z5431 u22 22),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u109 Z2324 109),Z6376,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3505,(R (R Z7435 u16 16) u80 80),Z3505,Z3505⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3536,(R (R Z7442 u16 16) u80 80),(R u1 Z5 1)⟩,⟨Z564,Z4422,Z564,Z564⟩,⟨(R u124 (R u84 Z1454 84) 124),(R Z5438 u22 22),(R u124 (R u84 Z1454 84) 124),(R u124 (R u84 Z1454 84) 124)⟩,⟨(R u109 Z2357 109),Z6386,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R u65 Z129 65),Z3765,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4763,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5712,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2555 113),Z6544,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z292,Z4003,Z292,Z292⟩,⟨Z1144,(R Z4953 u22 22),Z1144,Z1144⟩,⟨(R Z1894 u39 39),Z6092,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u120 (R (R Z2887 u104 104) u116 116) 120),(R (R Z6782 u16 16) u80 80),(R u120 (R (R Z2887 u104 104) u116 116) 120),(R u120 (R (R Z2887 u104 104) u116 116) 120)⟩⟩,⟨⟨(R u1 Z420 1),Z4166,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1317,Z5122,Z1317,Z1317⟩,⟨(R u106 Z2184 106),Z6254,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R (R Z7190 u16 16) u80 80),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3591,(R (R (R Z7464 u16 16) u80 80) u104 104),(R u65 Z26 65)⟩,⟨(R Z591 u16 16),Z4471,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u93 Z1489 93),Z5509,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2435,Z6424,Z2435,Z2435⟩⟩,⟨⟨Z176,Z3817,Z176,Z176⟩,⟨Z936,(R Z4807 u22 22),Z936,Z936⟩,⟨(R u106 Z1756 106),Z5974,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u113 Z2612 113),(R Z6578 u116 116),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z321,(R Z4063 u22 22),Z321,Z321⟩,⟨Z1180,Z4981,Z1180,Z1180⟩,⟨Z1967,Z6134,Z1967,Z1967⟩,⟨(R u62 Z2953 62),(R Z6842 u116 116),(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨(R u106 Z489 106),Z4214,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1356,(R Z5208 u22 22),Z1356,Z1356⟩,⟨Z2223,(R (R Z6294 u16 16) u80 80),Z2223,Z2223⟩,⟨Z3333,(R (R (R Z7299 u16 16) u80 80) u104 104),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3645,(R (R Z7486 u16 16) u80 80),(R u1 Z43 1)⟩,⟨(R u45 (R u29 Z634 29) 45),Z4554,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u62 (R u29 Z1507 29) 62),Z5545,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u49 Z2495 49),Z6460,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3854,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u84 Z1017 84),Z4840,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1819,Z6012,Z1819,Z1819⟩,⟨(R u49 Z2693 49),(R Z6612 u104 104),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R u103 Z345 103),Z4083,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1229,Z5023,Z1229,Z1229⟩,⟨(R u103 Z2023 103),Z6172,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u124 Z3028 124),(R (R (R Z6938 u16 16) u80 80) u104 104),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z513,(R Z4324 u22 22),Z513,Z513⟩,⟨Z1394,Z5236,Z1394,Z1394⟩,⟨(R u106 Z2270 106),(R (R Z6321 u16 16) u80 80),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3425,(R (R (R Z7405 u16 16) u80 80) u116 116),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3718,(R Z7689 u104 104),(R u1 Z91 1)⟩,⟨Z724,Z4738,Z724,Z724⟩,⟨Z1606,Z5612,Z1606,Z1606⟩,⟨(R u113 Z2517 113),Z6496,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z270 u22 22),Z3885,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R Z1065 u22 22),Z4909,(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨Z1835,Z6060,Z1835,Z1835⟩,⟨Z2779,(R Z6662 u116 116),Z2779,Z2779⟩⟩,⟨⟨(R Z377 u16 16),Z4135,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u120 (R u84 Z1245 84) 120),(R Z5092 u22 22),(R u120 (R u84 Z1245 84) 120),(R u120 (R u84 Z1245 84) 120)⟩,⟨(R u109 (R u106 Z2115 106) 109),(R Z6210 u116 116),(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨(R u124 Z3097 124),(R (R Z7075 u16 16) u80 80),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨Z545,(R Z4351 u22 22),Z545,Z545⟩,⟨Z1425,Z5272,Z1425,Z1425⟩,⟨(R u109 Z2313 109),Z6350,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3465,(R (R Z7424 u16 16) u80 80),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3547,(R (R Z7446 u16 16) u80 80),(R u1 Z11 1)⟩,⟨Z569,Z4430,Z569,Z569⟩,⟨(R u124 Z1458 124),(R Z5448 u22 22),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u109 Z2364 109),Z6394,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z152,Z3773,Z152,Z152⟩,⟨(R (R Z905 u20 20) u22 22),Z4772,(R (R Z905 u20 20) u22 22),(R (R Z905 u20 20) u22 22)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5756,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2574 u116 116),Z6552,(R Z2574 u116 116),(R Z2574 u116 116)⟩⟩,⟨⟨Z296,Z4012,Z296,Z296⟩,⟨Z1148,(R Z4957 u22 22),Z1148,Z1148⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6108,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u120 (R (R Z2891 u104 104) u116 116) 120),(R (R Z6786 u16 16) u80 80),(R u120 (R (R Z2891 u104 104) u116 116) 120),(R u120 (R (R Z2891 u104 104) u116 116) 120)⟩⟩,⟨⟨(R u65 Z446 65),Z4172,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1327,Z5132,Z1327,Z1327⟩,⟨(R u106 Z2188 106),(R Z6262 u104 104),(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R u120 Z3310 120),(R (R (R Z7194 u16 16) u80 80) u104 104),(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3615,(R (R (R Z7468 u16 16) u80 80) u116 116),(R u65 Z30 65)⟩,⟨Z599,Z4514,Z599,Z599⟩,⟨(R u93 Z1493 93),Z5515,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),Z6432,(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩⟩,⟨⟨Z180,Z3822,Z180,Z180⟩,⟨(R Z958 u20 20),Z4815,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R Z1786 u39 39),Z5984,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2616 113),Z6586,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u103 Z330 103),Z4070,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1193,Z4991,Z1193,Z1193⟩,⟨(R Z1971 u104 104),Z6142,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u124 Z2976 124),(R Z6856 u104 104),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z496,Z4230,Z496,Z496⟩,⟨Z1360,(R Z5212 u22 22),Z1360,Z1360⟩,⟨Z2236,(R (R Z6302 u16 16) u80 80),Z2236,Z2236⟩,⟨Z3352,(R Z7342 u64 64),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3656,(R Z7521 u64 64),(R u65 Z63 65)⟩,⟨(R u109 (R u93 Z663 93) 109),Z4568,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1529 93),Z5572,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2502 49),Z6468,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3866,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u84 Z1023 84),Z4850,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1823,Z6024,Z1823,Z1823⟩,⟨(R u113 Z2720 113),(R Z6624 u104 104),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z354,Z4098,Z354,Z354⟩,⟨(R u84 Z1233 84),Z5059,(R u84 Z1233 84),(R u84 Z1233 84)⟩,⟨(R (R u103 Z2027 103) u104 104),Z6180,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨(R u124 Z3035 124),(R (R Z6944 u16 16) u80 80),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z522,(R Z4328 u22 22),Z522,Z522⟩,⟨Z1404,Z5242,Z1404,Z1404⟩,⟨(R u124 Z2276 124),(R (R (R Z6328 u16 16) u80 80) u116 116),(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z3433,(R (R Z7411 u16 16) u80 80),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3733,(R (R Z7706 u104 104) u116 116),(R u1 Z101 1)⟩,⟨Z767,Z4742,Z767,Z767⟩,⟨(R (R (R Z1630 u16 16) u31 31) u64 64),Z5653,(R (R (R Z1630 u16 16) u31 31) u64 64),(R (R (R Z1630 u16 16) u31 31) u64 64)⟩,⟨(R u49 Z2523 49),(R Z6504 u104 104),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z277,Z3975,Z277,Z277⟩,⟨(R u93 Z1082 93),Z4915,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1840,Z6068,Z1840,Z1840⟩,⟨(R u63 Z2805 63),Z6680,(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨Z382,Z4143,Z382,Z382⟩,⟨(R u29 Z1255 29),Z5102,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2128 109),Z6224,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u124 (R Z3102 u116 116) 124),(R (R Z7079 u16 16) u80 80),(R u124 (R Z3102 u116 116) 124),(R u124 (R Z3102 u116 116) 124)⟩⟩,⟨⟨Z550,Z4372,Z550,Z550⟩,⟨Z1442,(R Z5418 u22 22),Z1442,Z1442⟩,⟨(R u109 Z2317 109),Z6358,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3491,(R (R (R Z7428 u16 16) u80 80) u116 116),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3566,(R (R (R Z7453 u16 16) u80 80) u104 104),(R u1 Z18 1)⟩,⟨Z579,Z4434,Z579,Z579⟩,⟨(R u29 Z1477 29),(R Z5458 u22 22),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2386 45),Z6408,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R Z164 u20 20),Z3795,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z921 84),Z4778,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R Z1736 u42 42),Z5956,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u49 Z2578 49),Z6560,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z300,Z4029,Z300,Z300⟩,⟨Z1154,Z4967,Z1154,Z1154⟩,⟨Z1928,Z6116,Z1928,Z1928⟩,⟨(R u49 Z2907 49),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z460,Z4198,Z460,Z460⟩,⟨Z1341,Z5142,Z1341,Z1341⟩,⟨Z2197,(R Z6270 u116 116),Z2197,Z2197⟩,⟨Z3320,(R (R Z7200 u16 16) u80 80),Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z35,Z3619,(R (R Z7472 u16 16) u80 80),Z35⟩,⟨Z611,Z4519,Z611,Z611⟩,⟨(R u93 Z1497 93),Z5523,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R (R Z2483 u80 80) u104 104),Z6440,(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩⟩,⟨⟨(R u84 Z184 84),Z3842,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u84 Z968 84),Z4826,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R u103 Z1797 103),Z5992,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R (R (R Z2650 u20 20) u56 56) u60 60),Z6596,(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R (R Z2650 u20 20) u56 56) u60 60)⟩⟩,⟨⟨Z334,Z4074,Z334,Z334⟩,⟨Z1198,Z4997,Z1198,Z1198⟩,⟨Z1975,Z6152,Z1975,Z1975⟩,⟨(R u106 Z2992 106),(R (R Z6902 u16 16) u80 80),(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩,⟨⟨(R u106 Z500 106),Z4236,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1369,Z5222,Z1369,Z1369⟩,⟨Z2240,(R (R Z6310 u16 16) u80 80),Z2240,Z2240⟩,⟨Z3375,(R (R Z7387 u64 64) u116 116),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3672,(R Z7608 u104 104),(R u65 Z67 65)⟩,⟨(R (R Z694 u16 16) u46 46),Z4603,(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,⟨(R Z1552 u126 126),Z5592,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u113 Z2507 113),Z6476,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z244,Z3875,Z244,Z244⟩,⟨(R u84 Z1032 84),Z4863,(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1827,Z6038,Z1827,Z1827⟩,⟨(R u62 Z2751 62),Z6636,(R u62 Z2751 62),(R u62 Z2751 62)⟩⟩,⟨⟨Z360,Z4104,Z360,Z360⟩,⟨(R u120 Z1237 120),Z5063,(R u120 Z1237 120),(R u120 Z1237 120)⟩,⟨Z2043,Z6192,Z2043,Z2043⟩,⟨(R u124 Z3081 124),(R (R Z7053 u16 16) u80 80),(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩,⟨⟨Z531,(R Z4332 u22 22),Z531,Z531⟩,⟨Z1409,Z5252,Z1409,Z1409⟩,⟨(R u124 (R u106 Z2282 106) 124),(R (R Z6336 u16 16) u80 80),(R u124 (R u106 Z2282 106) 124),(R u124 (R u106 Z2282 106) 124)⟩,⟨Z3454,(R (R (R Z7415 u16 16) u80 80) u104 104),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3756,(R Z7741 u104 104),(R u65 Z115 65)⟩,⟨(R Z774 u80 80),(R Z4753 u22 22),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1654,Z5663,Z1654,Z1654⟩,⟨(R u49 Z2527 49),Z6520,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z284,Z3983,Z284,Z284⟩,⟨Z1128,Z4924,Z1128,Z1128⟩,⟨Z1853,Z6076,Z1853,Z1853⟩,⟨(R u120 (R u103 Z2819 103) 120),(R (R Z6716 u16 16) u80 80),(R u120 (R u103 Z2819 103) 120),(R u120 (R u103 Z2819 103) 120)⟩⟩,⟨⟨(R Z402 u104 104),Z4149,(R Z402 u104 104),(R Z402 u104 104)⟩,⟨(R u93 Z1287 93),Z5106,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u106 Z2173 106),(R (R Z6236 u16 16) u80 80),(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7106 u64 64),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z556,Z4381,Z556,Z556⟩,⟨(R u124 Z1446 124),(R Z5422 u22 22),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u109 Z2321 109),Z6366,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3500,(R (R Z7432 u16 16) u80 80),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3581,(R (R (R Z7460 u16 16) u64 64) u80 80),(R u65 Z22 65)⟩,⟨(R Z586 u16 16),Z4450,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u93 Z1485 93),(R Z5468 u22 22),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6416,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨Z172,Z3810,Z172,Z172⟩,⟨(R u84 Z925 84),(R Z4801 u22 22),(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R u106 Z1752 106),Z5964,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u49 Z2588 49),(R Z6570 u104 104),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z306,Z4051,Z306,Z306⟩,⟨Z1164,Z4973,Z1164,Z1164⟩,⟨Z1940,Z6124,Z1940,Z1940⟩,⟨(R u113 Z2933 113),(R Z6833 u116 116),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z476,Z4210,Z476,Z476⟩,⟨Z1352,Z5152,Z1352,Z1352⟩,⟨Z2209,Z6280,Z2209,Z2209⟩,⟨Z3325,(R Z7240 u104 104),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3639,(R (R (R Z7477 u16 16) u80 80) u116 116),(R u1 Z39 1)⟩,⟨Z615,Z4532,Z615,Z615⟩,⟨(R u29 Z1501 29),Z5533,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2490 49),Z6452,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z189,Z3848,Z189,Z189⟩,⟨Z979,Z4832,Z979,Z979⟩,⟨(R u103 Z1808 103),(R Z6000 u104 104),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R (R (R Z2654 u20 20) u56 56) u60 60),(R (R Z6605 u104 104) u116 116),(R (R (R Z2654 u20 20) u56 56) u60 60),(R (R (R Z2654 u20 20) u56 56) u60 60)⟩⟩,⟨⟨(R u103 Z341 103),Z4078,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1209,Z5007,Z1209,Z1209⟩,⟨(R u103 Z2019 103),Z6160,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u63 Z3016 63),(R (R Z6934 u16 16) u80 80),(R u63 Z3016 63),(R u63 Z3016 63)⟩⟩,⟨⟨(R u106 Z504 106),(R Z4317 u22 22),(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1380,Z5226,Z1380,Z1380⟩,⟨Z2249,(R (R Z6316 u16 16) u80 80),Z2249,Z2249⟩,⟨Z3399,(R (R Z7401 u16 16) u80 80),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3696,(R Z7663 u104 104),(R u65 Z71 65)⟩,⟨(R Z719 u80 80),Z4733,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1590 93),Z5602,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2512 113),Z6484,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z256,Z3880,Z256,Z256⟩,⟨(R (R u84 Z1039 84) u116 116),Z4904,(R (R u84 Z1039 84) u116 116),(R (R u84 Z1039 84) u116 116)⟩,⟨Z1831,Z6048,Z1831,Z1831⟩,⟨Z2770,Z6648,Z2770,Z2770⟩⟩,⟨⟨Z369,Z4124,Z369,Z369⟩,⟨Z1241,(R Z5088 u22 22),Z1241,Z1241⟩,⟨(R (R Z2054 u39 39) u56 56),Z6200,(R (R Z2054 u39 39) u56 56),(R (R Z2054 u39 39) u56 56)⟩,⟨(R u124 Z3088 124),(R (R Z7071 u16 16) u80 80),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨Z541,(R Z4336 u22 22),Z541,Z541⟩,⟨Z1413,Z5262,Z1413,Z1413⟩,⟨(R u124 Z2287 124),(R (R Z6344 u16 16) u80 80),(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨Z3460,(R (R Z7420 u16 16) u80 80),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3761,(R (R Z7770 u104 104) u116 116),(R u65 Z125 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4757,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1658 u80 80),Z5675,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u49 Z2531 49),Z6536,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z288,Z3994,Z288,Z288⟩,⟨Z1138,Z4928,Z1138,Z1138⟩,⟨(R Z1868 u116 116),Z6084,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u120 Z2868 120),Z6770,(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨Z406,Z4153,Z406,Z406⟩,⟨Z1304,Z5116,Z1304,Z1304⟩,⟨(R u106 Z2179 106),Z6244,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),(R Z7169 u64 64),(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨Z560,Z4401,Z560,Z560⟩,⟨(R u84 Z1450 84),(R Z5432 u22 22),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u109 Z2325 109),(R Z6378 u116 116),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3506,(R (R (R Z7436 u16 16) u80 80) u104 104),Z3506,Z3506⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3540,(R (R (R Z7443 u16 16) u64 64) u80 80),(R u1 Z7 1)⟩,⟨Z565,Z4424,Z565,Z565⟩,⟨(R u124 Z1455 124),(R Z5443 u22 22),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u109 Z2359 109),Z6388,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨(R u65 Z130 65),Z3767,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4769 u22 22),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5719,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2556 113),(R Z6546 u116 116),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z293,Z4006,Z293,Z293⟩,⟨Z1145,(R Z4954 u22 22),Z1145,Z1145⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6094,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u120 (R Z2888 u116 116) 120),(R (R Z6783 u16 16) u80 80),(R u120 (R Z2888 u116 116) 120),(R u120 (R Z2888 u116 116) 120)⟩⟩,⟨⟨(R u65 Z434 65),Z4167,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1321,Z5127,Z1321,Z1321⟩,⟨(R u106 Z2185 106),Z6256,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u63 (R (R Z3237 u31 31) u61 61) 63),(R (R Z7191 u16 16) u80 80),(R u63 (R (R Z3237 u31 31) u61 61) 63),(R u63 (R (R Z3237 u31 31) u61 61) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3596,(R (R (R Z7465 u16 16) u80 80) u104 104),(R u65 Z27 65)⟩,⟨Z593,Z4474,Z593,Z593⟩,⟨(R u93 Z1490 93),Z5510,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R Z2456 u46 46) u64 64),(R Z6426 u116 116),(R (R Z2456 u46 46) u64 64),(R (R Z2456 u46 46) u64 64)⟩⟩,⟨⟨(R u84 Z177 84),Z3818,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z953,(R Z4808 u22 22),Z953,Z953⟩,⟨Z1757,Z5976,Z1757,Z1757⟩,⟨(R u113 Z2613 113),(R Z6580 u116 116),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z323 u39 39),(R Z4064 u22 22),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1181,Z4982,Z1181,Z1181⟩,⟨Z1968,Z6136,Z1968,Z1968⟩,⟨(R u62 Z2964 62),(R Z6848 u104 104),(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨Z491,Z4215,Z491,Z491⟩,⟨Z1357,(R Z5209 u22 22),Z1357,Z1357⟩,⟨Z2224,(R (R Z6296 u16 16) u80 80),Z2224,Z2224⟩,⟨Z3337,(R (R Z7300 u16 16) u80 80),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3647,(R (R (R Z7487 u16 16) u64 64) u80 80),(R u1 Z44 1)⟩,⟨(R u45 (R u29 Z637 29) 45),Z4556,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u62 (R u29 Z1510 29) 62),Z5546,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u49 Z2496 49),(R Z6462 u104 104),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3855,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u84 Z1018 84),Z4843,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1820,Z6014,Z1820,Z1820⟩,⟨(R u49 Z2694 49),(R Z6614 u104 104),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u103 Z346 103),Z4084,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1230,Z5024,Z1230,Z1230⟩,⟨(R (R u103 Z2024 103) u104 104),(R (R Z6173 u16 16) u80 80),(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨(R u124 Z3029 124),(R (R Z6939 u16 16) u80 80),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z517,(R Z4325 u22 22),Z517,Z517⟩,⟨Z1395,Z5237,Z1395,Z1395⟩,⟨(R u124 (R u106 Z2271 106) 124),(R (R Z6324 u16 16) u80 80),(R u124 (R u106 Z2271 106) 124),(R u124 (R u106 Z2271 106) 124)⟩,⟨Z3427,(R (R Z7408 u16 16) u80 80),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3719,(R Z7691 u116 116),(R u1 Z92 1)⟩,⟨(R (R Z745 u16 16) u31 31),Z4739,(R (R Z745 u16 16) u31 31),(R (R Z745 u16 16) u31 31)⟩,⟨(R (R Z1627 u16 16) u31 31),Z5619,(R (R Z1627 u16 16) u31 31),(R (R Z1627 u16 16) u31 31)⟩,⟨(R u113 Z2519 113),Z6498,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R Z272 u22 22),Z3886,(R Z272 u22 22),(R Z272 u22 22)⟩,⟨(R u93 Z1070 93),Z4910,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1836,Z6062,Z1836,Z1836⟩,⟨(R Z2785 u126 126),(R Z6664 u116 116),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R Z378 u16 16),Z4138,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u120 (R u84 Z1246 84) 120),(R Z5093 u22 22),(R u120 (R u84 Z1246 84) 120),(R u120 (R u84 Z1246 84) 120)⟩,⟨(R u109 (R u106 Z2116 106) 109),(R Z6212 u116 116),(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨(R u124 (R Z3099 u116 116) 124),(R (R (R Z7076 u16 16) u80 80) u116 116),(R u124 (R Z3099 u116 116) 124),(R u124 (R Z3099 u116 116) 124)⟩⟩,⟨⟨Z546,(R Z4352 u22 22),Z546,Z546⟩,⟨(R (R Z1437 u20 20) u60 60),Z5279,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R u109 Z2314 109),Z6352,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3467,(R (R Z7425 u16 16) u80 80),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3555,(R (R (R Z7447 u16 16) u80 80) u116 116),(R u1 Z14 1)⟩,⟨Z573,Z4431,Z573,Z573⟩,⟨(R u124 (R u84 Z1459 84) 124),(R Z5449 u22 22),(R u124 (R u84 Z1459 84) 124),(R u124 (R u84 Z1459 84) 124)⟩,⟨Z2382,Z6396,Z2382,Z2382⟩⟩,⟨⟨Z159,Z3774,Z159,Z159⟩,⟨(R (R Z906 u20 20) u22 22),Z4773,(R (R Z906 u20 20) u22 22),(R (R Z906 u20 20) u22 22)⟩,⟨Z1712,Z5774,Z1712,Z1712⟩,⟨Z2575,Z6554,Z2575,Z2575⟩⟩,⟨⟨Z297,Z4016,Z297,Z297⟩,⟨Z1149,(R Z4960 u22 22),Z1149,Z1149⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z6110 u16 16) u80 80),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u120 (R (R Z2892 u104 104) u116 116) 120),(R (R (R Z6787 u16 16) u80 80) u116 116),(R u120 (R (R Z2892 u104 104) u116 116) 120),(R u120 (R (R Z2892 u104 104) u116 116) 120)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4194 u22 22),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1328,Z5133,Z1328,Z1328⟩,⟨Z2189,(R Z6264 u104 104),Z2189,Z2189⟩,⟨Z3317,(R (R Z7195 u16 16) u80 80),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3616,(R (R Z7469 u16 16) u80 80),(R u65 Z31 65)⟩,⟨Z600,Z4515,Z600,Z600⟩,⟨(R u93 Z1494 93),Z5516,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R (R (R Z2461 u16 16) u46 46) u64 64),Z6434,(R (R (R Z2461 u16 16) u46 46) u64 64),(R (R (R Z2461 u16 16) u46 46) u64 64)⟩⟩,⟨⟨(R u84 Z181 84),Z3823,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R Z959 u20 20),Z4816,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R Z1788 u39 39),Z5986,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2617 113),Z6588,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z331,Z4071,Z331,Z331⟩,⟨Z1195,Z4992,Z1195,Z1195⟩,⟨(R Z1972 u104 104),Z6144,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u124 (R u106 Z2986 106) 124),(R (R Z6857 u104 104) u116 116),(R u124 (R u106 Z2986 106) 124),(R u124 (R u106 Z2986 106) 124)⟩⟩,⟨⟨Z497,Z4231,Z497,Z497⟩,⟨Z1363,(R Z5213 u22 22),Z1363,Z1363⟩,⟨Z2237,(R (R Z6304 u16 16) u80 80),Z2237,Z2237⟩,⟨Z3357,(R Z7361 u64 64),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3661,(R Z7570 u104 104),(R u65 Z64 65)⟩,⟨(R u109 (R u93 Z664 93) 109),Z4572,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1531 93),Z5587,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2504 49),(R Z6470 u116 116),(R u49 Z2504 49),(R u49 Z2504 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3868,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u84 Z1026 84),Z4853,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1824,Z6030,Z1824,Z1824⟩,⟨Z2731,(R (R Z6625 u64 64) u104 104),Z2731,Z2731⟩⟩,⟨⟨Z356,Z4099,Z356,Z356⟩,⟨(R u120 (R u84 Z1234 84) 120),Z5060,(R u120 (R u84 Z1234 84) 120),(R u120 (R u84 Z1234 84) 120)⟩,⟨(R (R u103 Z2028 103) u104 104),Z6182,(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨Z3041,(R (R (R Z6945 u16 16) u64 64) u80 80),Z3041,Z3041⟩⟩,⟨⟨Z524,(R Z4329 u22 22),Z524,Z524⟩,⟨Z1406,Z5247,Z1406,Z1406⟩,⟨Z2277,(R (R Z6330 u16 16) u80 80),Z2277,Z2277⟩,⟨Z3434,(R (R Z7412 u16 16) u80 80),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3735,(R (R Z7722 u64 64) u116 116),(R u1 Z102 1)⟩,⟨(R Z771 u80 80),Z4745,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R (R (R Z1631 u16 16) u31 31) u64 64),Z5654,(R (R (R Z1631 u16 16) u31 31) u64 64),(R (R (R Z1631 u16 16) u31 31) u64 64)⟩,⟨(R u49 Z2524 49),Z6508,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z281,Z3976,Z281,Z281⟩,⟨(R u93 Z1083 93),Z4916,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1844,(R Z6070 u104 104),Z1844,Z1844⟩,⟨(R (R Z2810 u39 39) u56 56),Z6692,(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩,⟨⟨Z385,Z4146,Z385,Z385⟩,⟨Z1278,Z5103,Z1278,Z1278⟩,⟨(R u106 Z2164 106),Z6228,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u124 (R Z3103 u116 116) 124),(R (R Z7080 u16 16) u80 80),(R u124 (R Z3103 u116 116) 124),(R u124 (R Z3103 u116 116) 124)⟩⟩,⟨⟨Z551,Z4374,Z551,Z551⟩,⟨(R u124 Z1443 124),(R Z5419 u22 22),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u109 Z2318 109),Z6360,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3495,(R (R Z7429 u16 16) u80 80),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3572,(R (R Z7454 u16 16) u80 80),(R u65 Z19 65)⟩,⟨Z580,Z4445,Z580,Z580⟩,⟨(R u29 Z1478 29),(R Z5459 u22 22),(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R u63 (R u45 Z2394 45) 63),Z6410,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩⟩,⟨⟨(R Z165 u20 20),Z3797,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u84 Z922 84),Z4779,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u106 Z1749 106),Z5958,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u49 Z2579 49),Z6562,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z302,Z4031,Z302,Z302⟩,⟨Z1155,Z4968,Z1155,Z1155⟩,⟨Z1934,Z6118,Z1934,Z1934⟩,⟨(R u49 Z2908 49),Z6809,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z465,Z4202,Z465,Z465⟩,⟨Z1347,Z5143,Z1347,Z1347⟩,⟨Z2198,(R Z6272 u116 116),Z2198,Z2198⟩,⟨Z3321,(R (R (R Z7201 u16 16) u64 64) u80 80),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3620,(R (R (R Z7473 u16 16) u64 64) u80 80),(R u1 Z36 1)⟩,⟨(R Z612 u80 80),Z4529,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1498 93),Z5526,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R (R Z2485 u80 80) u104 104),Z6442,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩⟩,⟨⟨Z185,Z3843,Z185,Z185⟩,⟨(R u84 Z969 84),Z4827,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R u103 Z1798 103),Z5994,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R (R Z2651 u20 20) u56 56),(R Z6600 u64 64),(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨(R u103 Z335 103),Z4075,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1199,Z5002,Z1199,Z1199⟩,⟨(R Z1976 u104 104),Z6154,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2999,(R (R Z6917 u16 16) u80 80),Z2999,Z2999⟩⟩,⟨⟨(R u106 Z501 106),(R Z4313 u22 22),(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1370,Z5223,Z1370,Z1370⟩,⟨Z2241,(R (R Z6312 u16 16) u80 80),Z2241,Z2241⟩,⟨Z3382,(R (R Z7398 u16 16) u80 80),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3689,(R Z7629 u64 64),(R u65 Z68 65)⟩,⟨(R (R Z695 u16 16) u46 46),Z4673,(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,⟨(R u93 Z1580 93),Z5593,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2509 113),Z6478,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z247,Z3876,Z247,Z247⟩,⟨(R u84 Z1036 84),Z4870,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1828,(R (R Z6042 u16 16) u80 80),Z1828,Z1828⟩,⟨(R (R Z2757 u22 22) u56 56),Z6638,(R (R Z2757 u22 22) u56 56),(R (R Z2757 u22 22) u56 56)⟩⟩,⟨⟨Z363,Z4121,Z363,Z363⟩,⟨(R u84 Z1238 84),Z5064,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z2045,Z6194,Z2045,Z2045⟩,⟨(R u124 Z3082 124),(R (R Z7068 u16 16) u80 80),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨Z533,(R Z4333 u22 22),Z533,Z533⟩,⟨Z1410,Z5253,Z1410,Z1410⟩,⟨(R u106 Z2283 106),(R (R Z6338 u16 16) u80 80),(R u106 Z2283 106),(R u106 Z2283 106)⟩,⟨Z3455,(R (R Z7416 u16 16) u80 80),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3758,(R (R Z7742 u104 104) u116 116),(R u65 Z116 65)⟩,⟨Z776,Z4754,Z776,Z776⟩,⟨(R Z1655 u80 80),Z5666,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2528 49),Z6524,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z285,(R Z3990 u22 22),Z285,Z285⟩,⟨Z1133,Z4925,Z1133,Z1133⟩,⟨Z1859,(R Z6078 u116 116),Z1859,Z1859⟩,⟨(R u120 Z2820 120),(R (R Z6733 u16 16) u80 80),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R (R Z403 u80 80) u104 104),Z4150,(R (R Z403 u80 80) u104 104),(R (R Z403 u80 80) u104 104)⟩,⟨(R u93 Z1292 93),Z5109,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u106 Z2176 106),Z6238,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64),(R Z7110 u104 104),(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨Z557,Z4382,Z557,Z557⟩,⟨(R u84 Z1447 84),(R Z5425 u22 22),(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u109 Z2322 109),Z6368,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3501,(R (R (R Z7433 u16 16) u64 64) u80 80),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3582,(R (R (R Z7461 u16 16) u80 80) u104 104),(R u65 Z23 65)⟩,⟨(R Z587 u16 16),Z4451,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u93 Z1486 93),(R Z5475 u22 22),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z6418 u104 104),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨(R u84 Z173 84),Z3811,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨Z926,(R Z4802 u22 22),Z926,Z926⟩,⟨(R u106 Z1753 106),Z5968,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u49 Z2589 49),(R Z6572 u104 104),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z308,Z4054,Z308,Z308⟩,⟨Z1167,Z4974,Z1167,Z1167⟩,⟨Z1943,Z6128,Z1943,Z1943⟩,⟨(R u113 Z2934 113),Z6839,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z483 u42 42),Z4211,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1353,Z5159,Z1353,Z1353⟩,⟨Z2210,Z6284,Z2210,Z2210⟩,⟨Z3326,(R (R Z7295 u16 16) u80 80),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3641,(R (R (R (R Z7478 u16 16) u64 64) u80 80) u116 116),(R u1 Z40 1)⟩,⟨(R Z616 u80 80),Z4534,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u29 Z1503 29),Z5536,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2491 49),Z6454,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z194,Z3849,Z194,Z194⟩,⟨Z980,Z4833,Z980,Z980⟩,⟨(R u103 Z1809 103),Z6004,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2682 49),(R (R Z6606 u104 104) u116 116),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u103 Z342 103),Z4079,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R (R (R Z1223 u20 20) u22 22) u56 56),Z5012,(R (R (R Z1223 u20 20) u22 22) u56 56),(R (R (R Z1223 u20 20) u22 22) u56 56)⟩,⟨(R u103 Z2020 103),Z6162,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R u63 Z3017 63),(R (R Z6935 u16 16) u80 80),(R u63 Z3017 63),(R u63 Z3017 63)⟩⟩,⟨⟨(R u106 Z505 106),(R Z4318 u22 22),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R Z1381 u31 31),Z5229,(R Z1381 u31 31),(R Z1381 u31 31)⟩,⟨Z2251,(R (R (R Z6317 u16 16) u80 80) u104 104),Z2251,Z2251⟩,⟨Z3417,(R (R Z7402 u16 16) u80 80),Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z88,Z3703,(R (R Z7677 u64 64) u116 116),Z88⟩,⟨(R Z720 u80 80),Z4734,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1591 93),Z5603,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2513 113),Z6486,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z260,Z3881,Z260,Z260⟩,⟨(R (R u84 Z1040 84) u116 116),(R Z4906 u22 22),(R (R u84 Z1040 84) u116 116),(R (R u84 Z1040 84) u116 116)⟩,⟨Z1832,Z6050,Z1832,Z1832⟩,⟨(R u120 Z2772 120),(R Z6654 u116 116),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z372,(R Z4130 u22 22),Z372,Z372⟩,⟨(R u120 Z1242 120),(R Z5089 u22 22),(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨Z2083,(R Z6202 u104 104),Z2083,Z2083⟩,⟨(R u124 Z3090 124),(R (R Z7072 u16 16) u80 80),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨Z542,(R Z4346 u22 22),Z542,Z542⟩,⟨Z1414,Z5263,Z1414,Z1414⟩,⟨(R u124 Z2288 124),(R (R (R Z6345 u16 16) u64 64) u80 80),(R u124 Z2288 124),(R u124 Z2288 124)⟩,⟨Z3462,(R (R Z7421 u16 16) u80 80),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3762,(R Z7776 u116 116),(R u65 Z126 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4758,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5693,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2532 49),(R Z6538 u104 104),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z289,Z3998,Z289,Z289⟩,⟨Z1140,Z4931,Z1140,Z1140⟩,⟨(R (R Z1869 u104 104) u116 116),Z6086,(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨(R u120 Z2870 120),(R Z6778 u64 64),(R u120 Z2870 120),(R u120 Z2870 120)⟩⟩,⟨⟨(R u1 Z408 1),Z4154,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1307,Z5117,Z1307,Z1307⟩,⟨(R u106 Z2180 106),Z6246,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u62 (R (R Z3183 u46 46) u61 61) 62),(R (R Z7173 u16 16) u80 80),(R u62 (R (R Z3183 u46 46) u61 61) 62),(R u62 (R (R Z3183 u46 46) u61 61) 62)⟩⟩,⟨⟨Z561,Z4402,Z561,Z561⟩,⟨Z1451,(R Z5433 u22 22),Z1451,Z1451⟩,⟨(R u109 Z2326 109),(R Z6380 u116 116),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3517,(R (R Z7437 u16 16) u80 80),Z3517,Z3517⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42381 ok42381)
