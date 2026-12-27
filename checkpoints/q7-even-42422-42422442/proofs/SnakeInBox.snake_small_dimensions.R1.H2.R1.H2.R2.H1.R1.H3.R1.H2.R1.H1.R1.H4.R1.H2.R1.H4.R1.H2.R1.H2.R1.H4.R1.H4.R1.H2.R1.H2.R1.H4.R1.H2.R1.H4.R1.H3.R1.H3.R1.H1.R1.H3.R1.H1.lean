import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1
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
private def s41247 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211577) (lf 9076842996352382992396) (lf 57349)) (node (lf 30239724199943) (lf 900825483422752832) (lf 129749620555856) (lf 30239724199943)) (node (lf 516151) (lf 7896125290236420390952) (lf 516151) (lf 516151)) (node (lf 1990819) (lf 1130531059885998102) (lf 1990819) (lf 1990819))) (node (node (lf 747680011046158471) (lf 3309933) (lf 81369766608916) (lf 747680011046158471)) (node (lf 15771984011) (lf 1135030259721961507) (lf 15771984011) (lf 15771984011)) (node (lf 48933166948361) (lf 7379562416274619760686) (lf 48933166948361) (lf 48933166948361)) (node (lf 16980484331) (lf 140749837656120) (lf 16980484331) (lf 16980484331))) (node (node (lf 25840603766799) (lf 1008913528579162128) (lf 1153022670682914852) (lf 25840603766799)) (node (lf 16308936883) (lf 8265006115321614434320) (lf 16308936883) (lf 16308936883)) (node (lf 14295916691) (lf 7822338327135587500096) (lf 14295916691) (lf 14295916691)) (node (lf 974935) (lf 1130537662727225452) (lf 974935) (lf 974935))) (node (node (lf 14429642887) (lf 864785697394393132) (lf 1098979471933358136) (lf 14429642887)) (node (lf 4362543159) (lf 954868679756480542) (lf 4362543159) (lf 4362543159)) (node (lf 2056415) (lf 1130484879725854732) (lf 2056415) (lf 2056415)) (node (lf 3547567) (lf 1098953083654373384) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1204359) (lf 3293509) (lf 9076536752677232869390) (lf 1204359)) (node (lf 8486322021408760414342) (lf 1135012667535679552) (lf 1108019656671527000) (lf 8486322021408760414342)) (node (lf 17248559289) (lf 8264925065921484406828) (lf 17248559289) (lf 17248559289)) (node (lf 15638241445) (lf 137999715860516) (lf 15638241445) (lf 15638241445))) (node (node (lf 92918464454789) (lf 3473789) (lf 9076536757075279380502) (lf 92918464454789)) (node (lf 130303739076749) (lf 6346436645261274316816) (lf 130303739076749) (lf 130303739076749)) (node (lf 12175328511995280900106) (lf 9298113871936450363438) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 1957999) (lf 140750642962500) (lf 1957999) (lf 1957999))) (node (node (lf 1187857) (lf 100060054863902) (lf 140748494864420) (lf 1187857)) (node (lf 93091568025198314593337364) (lf 9298167898639304491024) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 134704470204565) (lf 9298113886230101524552) (lf 134704470204565) (lf 134704470204565)) (node (lf 7986913337) (lf 630578719991365640) (lf 7986913337) (lf 7986913337))) (node (node (lf 1269907) (lf 810743601377476654) (lf 9076870042139403075640) (lf 1269907)) (node (lf 12953526441) (lf 1008923970718318622) (lf 12953526441) (lf 12953526441)) (node (lf 8389369933) (lf 1130531059214909452) (lf 8389369933) (lf 8389369933)) (node (lf 3277077) (lf 6789077436038792790028) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4630618117) (lf 3391829) (lf 1107963581578133518) (lf 4630618117)) (node (lf 31338833158153) (lf 1135017065582231619) (lf 31338833158153) (lf 31338833158153)) (node (lf 97926681115943859833552900) (lf 9297978762848117375020) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7986798663) (lf 137999849930790) (lf 7986798663) (lf 7986798663))) (node (node (lf 11476770955) (lf 774708755769425936) (lf 82469278236694) (lf 11476770955)) (node (lf 61026049810447) (lf 7527046280379342618640) (lf 61026049810447) (lf 61026049810447)) (node (lf 100344827885064449117683724) (lf 7896107282434980642868) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 17181802728) (lf 17181139014) (lf 17181802728) (lf 17181802728))) (node (node (lf 1543675923) (lf 123151745310750) (lf 9002839861568947552294) (lf 1543675923)) (node (lf 9002857884217955877012) (lf 900814488306286622) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 135804116164759) (lf 698136016694919176) (lf 135804116164759) (lf 135804116164759)) (node (lf 1711436585662906428) (lf 738665111585325064) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 15033958544) (lf 1135014320159031342) (lf 1098986069003206724) (lf 15033958544)) (node (lf 1466539) (lf 7379481348182792060968) (lf 1466539) (lf 1466539)) (node (lf 778271) (lf 137998239318030) (lf 778271) (lf 778271)) (node (lf 3490079) (lf 7231952416195958210572) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1006706695) (lf 3408225) (lf 6789140490831622602772) (lf 1006706695)) (node (lf 128105521160329) (lf 963886874261880899) (lf 128105521160329) (lf 128105521160329)) (node (lf 12027736550504384708614) (lf 8265096202707324796972) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15638241449) (lf 1130511270958104632) (lf 15638241449) (lf 15638241449))) (node (node (lf 95117487743115) (lf 900799095143686160) (lf 747687703466000420) (lf 95117487743115)) (node (lf 3154452497) (lf 7527082309176361648144) (lf 3154452497) (lf 3154452497)) (node (lf 14899822734) (lf 7527172402059630149686) (lf 14899822734) (lf 14899822734)) (node (lf 139104664576213) (lf 130852286480472) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 14295408787) (lf 900812295390167080) (lf 1107976775717814310) (lf 14295408787)) (node (lf 135802102669479) (lf 864790088797028382) (lf 135802102669479) (lf 135802102669479)) (node (lf 6510288969) (lf 137997836812296) (lf 6510288969) (lf 6510288969)) (node (lf 17249050817) (lf 8560117987306438590472) (lf 17249050817) (lf 17249050817))) (node (node (lf 95119098552453) (lf 1008913530995081268) (lf 129749620490310) (lf 95119098552453)) (node (lf 8389107757) (lf 7822239234749645635624) (lf 8389107757) (lf 8389107757)) (node (lf 876647) (lf 85222083985428) (lf 876647) (lf 876647)) (node (lf 3457325) (lf 76971720097804) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 548871) (lf 3506491) (lf 6051207674188580175886) (lf 548871)) (node (lf 88859811120685952352403462) (lf 918841539252813888) (lf 17180590160) (lf 88859811120685952352403462)) (node (lf 12953575607) (lf 8265096200508301541416) (lf 12953575607) (lf 12953575607)) (node (lf 7852597349) (lf 1130538756467507222) (lf 7852597349) (lf 7852597349))) (node (node (lf 9740061023700435124228) (lf 3342703) (lf 1044916484390453268) (lf 9740061023700435124228)) (node (lf 3020251149) (lf 756683904920043536) (lf 3020251149) (lf 3020251149)) (node (lf 57729796874249) (lf 8265006131814288850990) (lf 57729796874249) (lf 57729796874249)) (node (lf 130307900154029) (lf 107762542051396) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 9961376916589078724614) (lf 1135014318145765392) (lf 90165322760228) (lf 9961376916589078724614)) (node (lf 8929043885775664726162) (lf 7896107262643771342864) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1744981) (lf 7896161332227578953792) (lf 1744981) (lf 1744981)) (node (lf 7986798679) (lf 1099009161364930670) (lf 7986798679) (lf 7986798679))) (node (node (lf 963870385950048390) (lf 918828892922937388) (lf 1062950674377605176) (lf 963870385950048390)) (node (lf 3825639465) (lf 918844280247222302) (lf 3825639465) (lf 3825639465)) (node (lf 1728667) (lf 747682759690207244) (lf 1728667) (lf 1728667)) (node (lf 3227913) (lf 140746615881736) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1335435) (lf 3227975) (lf 828740402130911246) (lf 1335435)) (node (lf 31338833174565) (lf 918844288233209928) (lf 9076897090125446414440) (lf 31338833174565)) (node (lf 614467) (lf 7379508371979579588652) (lf 614467) (lf 614467)) (node (lf 16443547845) (lf 1130533259848810532) (lf 16443547845) (lf 16443547845))) (node (node (lf 110512261111941) (lf 3383707) (lf 9076545764274534137878) (lf 110512261111941)) (node (lf 1062944631225090188) (lf 7084306408210998558736) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1925323) (lf 7527091336166825705524) (lf 1925323) (lf 1925323)) (node (lf 16040943791) (lf 10402594886) (lf 16040943791) (lf 16040943791))) (node (node (lf 44531361898505) (lf 109955995164702) (lf 1107975676206186532) (lf 44531361898505)) (node (lf 134702322573477) (lf 819747494782369822) (lf 134702322573477) (lf 134702322573477)) (node (lf 1098995421161226388) (lf 7896161338824648720460) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 7852597337) (lf 9002641686692668473352) (lf 7852597337) (lf 7852597337))) (node (node (lf 156136825651220) (lf 864786790262095907) (lf 107757508804676) (lf 156136825651220)) (node (lf 516147) (lf 6641602578033813061672) (lf 516147) (lf 516147)) (node (lf 15101305037) (lf 1098963530625744908) (lf 15101305037) (lf 15101305037)) (node (lf 3227927) (lf 9076473701182937939980) (lf 3227927) (lf 3227927)))) (node (node (node (lf 9463472261) (lf 3408215) (lf 1107963581578215438) (lf 9463472261)) (node (lf 7046897705) (lf 963882481382768716) (lf 7046897705) (lf 7046897705)) (node (lf 117111478853765) (lf 7896071249239915102252) (lf 117111478853765) (lf 117111478853765)) (node (lf 16577798375) (lf 137999850078246) (lf 16577798375) (lf 16577798375))) (node (node (lf 7453250302387237781643) (lf 783705504496336912) (lf 1044917583902081046) (lf 7453250302387237781643)) (node (lf 105015105872015) (lf 9297933711458680799248) (lf 105015105872015) (lf 105015105872015)) (node (lf 112713566560397) (lf 7896125296833490157620) (lf 112713566560397) (lf 112713566560397)) (node (lf 16443662515) (lf 127553751547984) (lf 16443662515) (lf 16443662515))) (node (node (lf 12013707411) (lf 138551552344094) (lf 882796791798988838) (lf 12013707411)) (node (lf 65424767508531) (lf 1008900880973791262) (lf 65424767508531) (lf 65424767508531)) (node (lf 135254360342678) (lf 1130493675550572552) (lf 135254360342678) (lf 135254360342678)) (node (lf 141304224719069) (lf 1153011673687425032) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 352291) (lf 900818886352863267) (lf 1062957271447437380) (lf 352291)) (node (lf 2056363) (lf 8264925063722461151272) (lf 2056363) (lf 2056363)) (node (lf 1843297) (lf 1130531059349127182) (lf 1843297) (lf 1843297)) (node (lf 3227941) (lf 8707691942095406694412) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1543626759) (lf 3539297) (lf 8560027921910960783380) (lf 1543626759)) (node (lf 8560118005452542083208) (lf 1008922871206674499) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 57729259987013) (lf 9298167914032467279916) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449976939) (lf 138001057972280) (lf 7449976939) (lf 7449976939))) (node (node (lf 112709673787525) (lf 918841536031588368) (lf 8781397866791225835556) (lf 112709673787525)) (node (lf 4362444817) (lf 9297969740255699828752) (lf 4362444817) (lf 4362444817)) (node (lf 130856783528078) (lf 7896125297933001785398) (lf 130856783528078) (lf 130856783528078)) (node (lf 139104664461493) (lf 17181925464) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 14295670933) (lf 954855490918711336) (lf 1153049059096592422) (lf 14295670933)) (node (lf 135801968320663) (lf 963869282075574302) (lf 135801968320663) (lf 135801968320663)) (node (lf 761931) (lf 1130533257969762312) (lf 761931) (lf 761931)) (node (lf 3187075) (lf 882780298453483528) (lf 3187075) (lf 3187075))) (node (node (lf 125905424130181) (lf 900827140072210486) (lf 17180524614) (lf 125905424130181)) (node (lf 16980123837) (lf 7379562412976084877352) (lf 16980123837) (lf 16980123837)) (node (lf 1925349) (lf 1130533258775068692) (lf 1925349) (lf 1925349)) (node (lf 3244337) (lf 76971720179724) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 548883) (lf 3408193) (lf 6125057700878335901710) (lf 548883)) (node (lf 100616656707719) (lf 963875884313002048) (lf 1071986461069115472) (lf 100616656707719)) (node (lf 1581121) (lf 9298167911833444024360) (lf 1581121) (lf 1581121)) (node (lf 7315693637) (lf 828752501791981604) (lf 7315693637) (lf 7315693637))) (node (node (lf 9740205152083120300038) (lf 3449251) (lf 1153055654958497812) (lf 9740205152083120300038)) (node (lf 7315234853) (lf 819734300642754576) (lf 7315234853) (lf 7315234853)) (node (lf 128106595131529) (lf 7896107279136445759534) (lf 128106595131529) (lf 128106595131529)) (node (lf 16980484301) (lf 1044942876092203076) (lf 16980484301) (lf 16980484301))) (node (node (lf 96216999387275) (lf 94568939094046) (lf 1098968476817080356) (lf 96216999387275)) (node (lf 64325255864371) (lf 7896125277042280857616) (lf 64325255864371) (lf 64325255864371)) (node (lf 64327135043605) (lf 9298122889031309770816) (lf 64327135043605) (lf 64327135043605)) (node (lf 135805928259798) (lf 140753461534830) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 1237129) (lf 963864889196724268) (lf 1044936275599753272) (lf 1237129)) (node (lf 101717107974313) (lf 1135017065582231582) (lf 101717107974313) (lf 101717107974313)) (node (lf 1810525) (lf 882790748511567884) (lf 1810525) (lf 1810525)) (node (lf 3178765) (lf 6051171644292049518604) (lf 3178765) (lf 3178765)))) (node (node (node (lf 7158066364012550996100) (lf 3375433) (lf 9002839848374808018958) (lf 7158066364012550996100)) (node (lf 2751782921) (lf 963880282359513160) (lf 2751782921) (lf 2751782921)) (node (lf 1728707) (lf 8264952087519248678956) (lf 1728707) (lf 1728707)) (node (lf 1892455) (lf 1130538757407031332) (lf 1892455) (lf 1892455))) (node (node (lf 13490266249) (lf 3539327) (lf 8560117995003019984918) (lf 13490266249)) (node (lf 1433647) (lf 7895963147455695224848) (lf 1433647) (lf 1433647)) (node (lf 44535388921869) (lf 7379562419573154644020) (lf 44535388921869) (lf 44535388921869)) (node (lf 16040960233) (lf 129752774836294) (lf 16040960233) (lf 16040960233))) (node (node (lf 5435957261) (lf 112163272884254) (lf 9076861023945032040484) (lf 5435957261)) (node (lf 134702591025317) (lf 954855485616750622) (lf 134702591025317) (lf 134702591025317)) (node (lf 65426915254343) (lf 9298122895628379537484) (lf 65426915254343) (lf 65426915254343)) (node (lf 1693418338862825528) (lf 639585919246123016) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 1288081172555022350) (lf 918841538044854318) (lf 1071964470836248644) (lf 1288081172555022350)) (node (lf 1548467) (lf 7527046293573482151976) (lf 1548467) (lf 1548467)) (node (lf 16980353229) (lf 140747891376140) (lf 16980353229) (lf 16980353229)) (node (lf 3440925) (lf 738667310071709708) (lf 3440925) (lf 3440925)))) (node (node (node (lf 10000375941) (lf 3359067) (lf 9076842997451894620174) (lf 10000375941)) (node (lf 92919941079177) (lf 1008918477656555596) (lf 92919941079177) (lf 92919941079177)) (node (lf 8412670172896167502018) (lf 7822320301741961707564) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16577781927) (lf 1130533259983028262) (lf 16577781927) (lf 16577781927))) (node (node (lf 5167489035) (lf 819734300642795536) (lf 9003056025554968707094) (lf 5167489035)) (node (lf 1071961176664260774) (lf 7379481334988652527632) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 990904631520952460) (lf 9298122882434240004148) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 9224480056519836713138) (lf 138004682096720) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1220629) (lf 878296496611885096) (lf 1044926379994955814) (lf 1220629)) (node (lf 65424633258007) (lf 864786790262095902) (lf 65424633258007) (lf 65424633258007)) (node (lf 48934106603593) (lf 1130504670667014152) (lf 48934106603593) (lf 48934106603593)) (node (lf 9445872513899808129212) (lf 747672310840082440) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1400995) (lf 918841538447507508) (lf 140750642413636) (lf 1400995)) (node (lf 4362575925) (lf 7379508369780556333096) (lf 4362575925) (lf 4362575925)) (node (lf 1585320401457315920) (lf 747682760227078164) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3162407) (lf 882782497476739084) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4764917767) (lf 3342691) (lf 8560036929110215540756) (lf 4764917767)) (node (lf 3154485291) (lf 1135023667417153620) (lf 3154485291) (lf 3154485291)) (node (lf 44535120453641) (lf 7822230230848925761582) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040943819) (lf 1130531062167699512) (lf 16040943819) (lf 16040943819))) (node (node (lf 918813498284261508) (lf 954870333050617872) (lf 7231952429390097743908) (lf 918813498284261508)) (node (lf 1369119578441187344) (lf 7822239221555506102288) (lf 1369119578441187344) (lf 1369119578441187344)) (node (lf 53331750363153) (lf 8265105215404137693238) (lf 53331750363153) (lf 53331750363153)) (node (lf 1135041812513980596) (lf 1130534363923857512) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 47830836371475) (lf 1008898681950724136) (lf 882806687403638840) (lf 47830836371475)) (node (lf 9076626847213796245654) (lf 900819985864507422) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1558297154291384394) (lf 1130537656016338952) (lf 1558297154291384394) (lf 1558297154291384394)) (node (lf 3260675) (lf 1153029265873731592) (lf 3260675) (lf 3260675))) (node (node (lf 6641602578041397330052) (lf 963877534855512118) (lf 134148203937862) (lf 6641602578041397330052)) (node (lf 1135012671898681516) (lf 8265006128515753967656) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 1925351) (lf 747682760361295894) (lf 1925351) (lf 1925351)) (node (lf 3309875) (lf 1107962482066587660) (lf 3309875) (lf 3309875))))) (node (node (node (node (lf 1204357) (lf 3547567) (lf 738668409583337486) (lf 1204357)) (node (lf 127005875298439) (lf 1008911876090257472) (lf 1099005860212703320) (lf 127005875298439)) (node (lf 141300197744825) (lf 7379481350381815316524) (lf 141300197744825) (lf 141300197744825)) (node (lf 6778560549) (lf 90170355925028) (lf 6778560549) (lf 6778560549))) (node (node (lf 110510650499207) (lf 3375485) (lf 738672806958759958) (lf 110510650499207)) (node (lf 95119232770189) (lf 954842291477135376) (lf 95119232770189) (lf 95119232770189)) (node (lf 127556839309448) (lf 7896125293534955274286) (lf 127556839309448) (lf 127556839309448)) (node (lf 139104127590573) (lf 1098986071620747332) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 11745239183) (lf 107214061027358) (lf 1062939679261327396) (lf 11745239183)) (node (lf 64325255864341) (lf 8265096187314162008080) (lf 64325255864341) (lf 64325255864341)) (node (lf 134704470319301) (lf 8265060189303468556360) (lf 134704470319301) (lf 134704470319301)) (node (lf 135805122822326) (lf 5239505895649074839560) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 1515669) (lf 1008900880973979692) (lf 1107986671322464312) (lf 1515669)) (node (lf 12416639145) (lf 1135019264605519902) (lf 12416639145) (lf 12416639145)) (node (lf 794717) (lf 85221547048972) (lf 794717) (lf 794717)) (node (lf 3162383) (lf 6051198665889813790732) (lf 3162383) (lf 3162383)))) (node (node (node (lf 2483101701) (lf 3178833) (lf 882783597659455502) (lf 2483101701)) (node (lf 57727112241161) (lf 1008916278633300040) (lf 57727112241161) (lf 57727112241161)) (node (lf 97926681115943860034904130) (lf 7527091331768779194412) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7047274535) (lf 1130504672680280102) (lf 7047274535) (lf 7047274535))) (node (node (lf 5033271307) (lf 79169333739536) (lf 882787995705966614) (lf 5033271307)) (node (lf 3154436111) (lf 6641602564839673528336) (lf 3154436111) (lf 3154436111)) (node (lf 44535388872717) (lf 8265006135112823734324) (lf 44535388872717) (lf 44535388872717)) (node (lf 140753462198504) (lf 134150821412934) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 9731956873) (lf 117658683621406) (lf 828753596270444582) (lf 9731956873)) (node (lf 6936804533563976614036) (lf 783720896249823262) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 65426780905495) (lf 9298167936022699835476) (lf 65426780905495) (lf 65426780905495)) (node (lf 2056435) (lf 675614716802023432) (lf 2056435) (lf 2056435))) (node (node (lf 1581201) (lf 1008901980485607470) (lf 107758045757508) (lf 1581201)) (node (lf 1564851) (lf 9297933724652820332584) (lf 1564851) (lf 1564851)) (node (lf 794719) (lf 828747553117241358) (lf 794719) (lf 794719)) (node (lf 3359007) (lf 9002749775282748817420) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13221666949) (lf 3490139) (lf 1153056754067488782) (lf 13221666949)) (node (lf 128104447402121) (lf 1135019264605519939) (lf 128104447402121) (lf 128104447402121)) (node (lf 8412670172895966150788) (lf 7896125292435443646508) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 13282128667113555558440) (lf 1130538757541249062) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 3020005381) (lf 864780748316999696) (lf 1153056754604359702) (lf 3020005381)) (node (lf 3154485289) (lf 8264925050528321617936) (lf 3154485289) (lf 3154485289)) (node (lf 1062970472097415308) (lf 7822284278442500816950) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 8389566549) (lf 127553751547992) (lf 8389566549) (lf 8389566549))) (node (node (lf 5704425477) (lf 864783491727163427) (lf 1062940778772955174) (lf 5704425477)) (node (lf 93696104703966975552176150) (lf 963865983540641822) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 5973401673) (lf 137997836664840) (lf 5973401673) (lf 5973401673)) (node (lf 210014640521278) (lf 1153012773199069192) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 88253503491431971867082756) (lf 963869282075697204) (lf 9076861041537218084932) (lf 88253503491431971867082756)) (node (lf 4094074925) (lf 9297969753449839362088) (lf 4094074925) (lf 4094074925)) (node (lf 140752589668572) (lf 1130511268542185492) (lf 140752589668572) (lf 140752589668572)) (node (lf 3309863) (lf 9002893890470824935436) (lf 3309863) (lf 3309863)))) (node (node (node (lf 11208302727) (lf 3309929) (lf 8560117993903508357140) (lf 11208302727)) (node (lf 11611234443) (lf 1135024762163740707) (lf 11611234443) (lf 11611234443)) (node (lf 48933703852101) (lf 7379517380278345973806) (lf 48933703852101) (lf 48933703852101)) (node (lf 68726792478797) (lf 1130534360702631992) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 918828891648401540) (lf 963877532305375248) (lf 8560118002699601379364) (lf 918828891648401540)) (node (lf 3691421747) (lf 7379562399781945344016) (lf 3691421747) (lf 3691421747)) (node (lf 1728595) (lf 7822320312737077985344) (lf 1728595) (lf 1728595)) (node (lf 1135041811574325428) (lf 140754334580840) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 10256777044238822162438) (lf 783720904101576748) (lf 9076680890955053170744) (lf 10256777044238822162438)) (node (lf 35737953558581) (lf 1008906378532012062) (lf 35737953558581) (lf 35737953558581)) (node (lf 2056413) (lf 140754333794312) (lf 2056413) (lf 2056413)) (node (lf 3350935) (lf 140746615734280) (lf 3350935) (lf 3350935))) (node (node (lf 8412526040113556504708) (lf 1008913531129298998) (lf 1108013059601662022) (lf 8412526040113556504708)) (node (lf 4362592287) (lf 7896107275837910876200) (lf 4362592287) (lf 4362592287)) (node (lf 1990891) (lf 85222218055702) (lf 1990891) (lf 1990891)) (node (lf 3359031) (lf 1098955282677694476) (lf 3359031) (lf 3359031)))))) (node (node (node (node (node (lf 90117) (lf 3277113) (lf 9076861010750892507148) (lf 90117)) (node (lf 88858040197222780681601030) (lf 900827140743299136) (lf 130849266401360) (lf 88858040197222780681601030)) (node (lf 4228243487) (lf 8265060171711282511912) (lf 4228243487) (lf 4228243487)) (node (lf 8929278100447367282850) (lf 1071941933532561430) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 1122313) (lf 3162479) (lf 1044916484390305812) (lf 1122313)) (node (lf 8633859947400709554314) (lf 1135030262339436640) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57729259970569) (lf 7527136368864564609070) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906726093) (lf 140754334187576) (lf 15906726093) (lf 15906726093))) (node (node (lf 25840603750411) (lf 1134986279256350736) (lf 882795691616272420) (lf 25840603750411)) (node (lf 12282388627) (lf 9298023783451228373008) (lf 12282388627) (lf 12282388627)) (node (lf 16309215443) (lf 7896125303430559924288) (lf 16309215443) (lf 16309215443)) (node (lf 974903) (lf 1108015261108060268) (lf 974903) (lf 974903))) (node (node (lf 14429905047) (lf 900814494413422636) (lf 1107986671322316856) (lf 14429905047)) (node (lf 3825655849) (lf 963875879145439262) (lf 3825655849) (lf 3825655849)) (node (lf 1826971) (lf 698140415009931276) (lf 1826971) (lf 1826971)) (node (lf 3383707) (lf 1107960283043332104) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1335431) (lf 3342661) (lf 6789149494732342476814) (lf 1335431)) (node (lf 8486322024707295297670) (lf 918844280247222307) (lf 140753863868504) (lf 8486322024707295297670)) (node (lf 1153027620231151800) (lf 9297942734051098345516) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16443613413) (lf 1044925283906158628) (lf 16443613413) (lf 16443613413))) (node (node (lf 110510650499205) (lf 3506557) (lf 6789149499130388987926) (lf 110510650499205)) (node (lf 130304812884109) (lf 6420223621556246741008) (lf 130304812884109) (lf 130304812884109)) (node (lf 1679563) (lf 8265105211006091182126) (lf 1679563) (lf 1679563)) (node (lf 7449960495) (lf 140754334285892) (lf 7449960495) (lf 7449960495))) (node (node (lf 1140973581) (lf 105564055535646) (lf 1044925280483475492) (lf 1140973581)) (node (lf 93091568025198314593222676) (lf 774711497837576222) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1098999269653364932) (lf 8265105225299742343240) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 7986815065) (lf 630578720528236552) (lf 7986815065) (lf 7986815065))) (node (node (lf 1269899) (lf 819750793317302307) (lf 9076897063737167347768) (lf 1269899)) (node (lf 864792845495992488) (lf 1135024762163740702) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 761933) (lf 1062934733606715404) (lf 761933) (lf 761933)) (node (lf 3293461) (lf 675616914617319436) (lf 3293461) (lf 3293461)))) (node (node (node (lf 2483200005) (lf 3424597) (lf 140747018387470) (lf 2483200005)) (node (lf 57728185999397) (lf 1135017070347386952) (lf 57728185999397) (lf 57728185999397)) (node (lf 117111747322053) (lf 7379562415175108132908) (lf 117111747322053) (lf 117111747322053)) (node (lf 7986798631) (lf 91269867634726) (lf 7986798631) (lf 7986798631))) (node (node (lf 13624254603) (lf 774698305241579536) (lf 1044917583901933590) (lf 13624254603)) (node (lf 91277957943849737030778894) (lf 7822194185559232315408) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 100344827939107644646129676) (lf 8265042163909842763828) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7986913395) (lf 17181925446) (lf 7986913395) (lf 7986913395))) (node (node (lf 3422724115) (lf 123158389325854) (lf 9076626837863919976486) (lf 3422724115)) (node (lf 9002857885867424645268) (lf 918828887084204062) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 135254830145746) (lf 1130484879457419272) (lf 135254830145746) (lf 135254830145746)) (node (lf 1711436585126035516) (lf 8560027915313891016712) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 1335331) (lf 819754099167117364) (lf 1107993268392165444) (lf 1335331)) (node (lf 1466523) (lf 7527055300772736909352) (lf 1466523) (lf 1466523)) (node (lf 15101321431) (lf 85221681266702) (lf 15101321431) (lf 15101321431)) (node (lf 3522847) (lf 828739302619283468) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1543577607) (lf 3440993) (lf 738671707447132180) (lf 1543577607)) (node (lf 828755251310133384) (lf 963886881576763476) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1646665) (lf 9298113870836938735660) (lf 1646665) (lf 1646665)) (node (lf 128108474212521) (lf 101165472202808) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 112709673787531) (lf 900827137522073616) (lf 747687704002871332) (lf 112709673787531)) (node (lf 4362461201) (lf 7822230214356251344912) (lf 4362461201) (lf 4362461201)) (node (lf 15973564558) (lf 8265042165009354391606) (lf 15973564558) (lf 15973564558)) (node (lf 139104664576181) (lf 138004682096728) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 117110136283283) (lf 900827139132686376) (lf 8781695105466144456742) (lf 117110136283283)) (node (lf 135802102669463) (lf 900818886352863262) (lf 135802102669463) (lf 135802102669463)) (node (lf 12691792317210438565960) (lf 1044920334828765192) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 17248821441) (lf 8707691939896383438856) (lf 17248821441) (lf 17248821441))) (node (node (lf 125905692598437) (lf 1135006073083625524) (lf 130849266335814) (lf 125905692598437)) (node (lf 1024061) (lf 7896026211044618059816) (lf 1024061) (lf 1024061)) (node (lf 843811) (lf 1044920335634071572) (lf 843811) (lf 843811)) (node (lf 3457327) (lf 1044912086343794700) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 155659) (lf 3522875) (lf 675618014128947214) (lf 155659)) (node (lf 100617059377319) (lf 954868685058244672) (lf 1062977062656868432) (lf 100617059377319)) (node (lf 12953575599) (lf 9298113868637915480104) (lf 12953575599) (lf 12953575599)) (node (lf 7047258181) (lf 140754333909014) (lf 7047258181) (lf 7047258181))) (node (node (lf 9740205138888510980100) (lf 3482023) (lf 1098959680724205588) (lf 9740205138888510980100)) (node (lf 7315234859) (lf 774698303697960976) (lf 7315234859) (lf 7315234859)) (node (lf 57730333745161) (lf 9298023799943902789678) (lf 57730333745161) (lf 57730333745161)) (node (lf 16980484325) (lf 138001863278660) (lf 16980484325) (lf 16980484325))) (node (node (lf 9961448974183116652550) (lf 92369915805726) (lf 90165859631140) (lf 9961448974183116652550)) (node (lf 1482805) (lf 8265042144118633463824) (lf 1482805) (lf 1482805)) (node (lf 64327403610181) (lf 8265096213702441074752) (lf 64327403610181) (lf 64327403610181)) (node (lf 7986667575) (lf 1130537662861443182) (lf 7986667575) (lf 7986667575))) (node (node (lf 1237141) (lf 918841537910636588) (lf 1071957873766563896) (lf 1237141)) (node (lf 4362543145) (lf 954873077803057182) (lf 4362543145) (lf 4362543145)) (node (lf 2056395) (lf 1130494775330652172) (lf 2056395) (lf 2056395)) (node (lf 3260681) (lf 9076861008551869251592) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1597579) (lf 3260743) (lf 828740402667782158) (lf 1597579)) (node (lf 22542605918217) (lf 954873083104755784) (lf 9076870070726705397868) (lf 22542605918217)) (node (lf 680003) (lf 7527082324569524437036) (lf 680003) (lf 680003)) (node (lf 16443547813) (lf 1071946881670430756) (lf 16443547813) (lf 16443547813))) (node (node (lf 11342585993) (lf 3408255) (lf 828744799506333718) (lf 11342585993)) (node (lf 1062952877763674252) (lf 7379454313390888255504) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1663115) (lf 7822239241346715402292) (lf 1663115) (lf 1663115)) (node (lf 1958119) (lf 16845045830) (lf 1958119) (lf 1958119))) (node (node (lf 5435957263) (lf 109964249595934) (lf 9003056033251550101540) (lf 5435957263)) (node (lf 134702322573461) (lf 864783491727163422) (lf 134702322573461) (lf 134702322573461)) (node (lf 9003002017000365523092) (lf 8265096220299510841420) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7852597305) (lf 9076428662987640897544) (lf 7852597305) (lf 7852597305))) (node (node (lf 156136825651212) (lf 864786796906020910) (lf 107758045675588) (lf 156136825651212)) (node (lf 417835) (lf 6715389554328785485864) (lf 417835) (lf 417835)) (node (lf 16980386013) (lf 1130537656284774412) (lf 16980386013) (lf 16980386013)) (node (lf 3277079) (lf 6125057699778824273932) (lf 3277079) (lf 3277079)))) (node (node (node (lf 10000343173) (lf 3424599) (lf 140747018469390) (lf 10000343173)) (node (lf 7046766601) (lf 963882476215304259) (lf 7046766601) (lf 7046766601)) (node (lf 125907571875973) (lf 8265006130714777223212) (lf 125907571875973) (lf 125907571875973)) (node (lf 15638257831) (lf 1044926383417786406) (lf 15638257831) (lf 15638257831))) (node (node (lf 1155085) (lf 878297594512916496) (lf 1062931982679998486) (lf 1155085)) (node (lf 131404458746023) (lf 6641611572038928285712) (lf 131404458746023) (lf 131404458746023)) (node (lf 121509793800333) (lf 8265060178308352278580) (lf 121509793800333) (lf 121509793800333)) (node (lf 16577880275) (lf 138004279394384) (lf 16577880275) (lf 16577880275))) (node (node (lf 14161191059) (lf 774711497837576227) (lf 882796792335859750) (lf 14161191059)) (node (lf 31339772698647) (lf 1135001672419213342) (lf 31339772698647) (lf 31339772698647)) (node (lf 135254830145686) (lf 747682759421771784) (lf 135254830145686) (lf 135254830145686)) (node (lf 9445872513900345131228) (lf 6789149491433807593480) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 417827) (lf 900818892459933748) (lf 1071964470836396100) (lf 417827)) (node (lf 2056347) (lf 9297942731852075089960) (lf 2056347) (lf 2056347)) (node (lf 12986944728738600517712) (lf 1062934733740933134) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3260709) (lf 9002839847275296391180) (lf 3260709) (lf 3260709)))) (node (node (node (lf 2617368583) (lf 3162467) (lf 9002749779680795328532) (lf 2617368583)) (node (lf 1044936279962468488) (lf 1008922877850550356) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 40136939708425) (lf 6715425586424339398702) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449960523) (lf 101165472350264) (lf 7449960523) (lf 7449960523))) (node (node (lf 112711552868493) (lf 954842291477176336) (lf 9002758795676143108132) (lf 112711552868493)) (node (lf 4362412049) (lf 7084369458605781860368) (lf 4362412049) (lf 4362412049)) (node (lf 53331750395977) (lf 8265060179407863906358) (lf 53331750395977) (lf 53331750395977)) (node (lf 139104664330421) (lf 1062977065811017832) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 954862087049461892) (lf 954870334661230632) (lf 9076861025044543668262) (lf 954862087049461892)) (node (lf 7010591510958326464662) (lf 1008905279020367902) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 778323) (lf 1071941932593037320) (lf 778323) (lf 778323)) (node (lf 3195139) (lf 882780299124572168) (lf 3195139) (lf 3195139))) (node (node (lf 99517413499013) (lf 954863187500105782) (lf 127550328864838) (lf 99517413499013)) (node (lf 12685058221) (lf 7527136365566029725736) (lf 12685058221) (lf 12685058221)) (node (lf 1990885) (lf 1130534358286712852) (lf 1990885) (lf 1990885)) (node (lf 3309873) (lf 1044912086343876620) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440961) (lf 6789140487533087719438) (lf 77978150488493595035746308)) (node (lf 127005875314855) (lf 963875879145463872) (lf 1108015258624950352) (lf 127005875314855)) (node (lf 4362592313) (lf 6641611587432091074604) (lf 4362592313) (lf 4362592313)) (node (lf 7315693605) (lf 1130504672546062372) (lf 7315693605) (lf 7315693605))) (node (node (lf 9740205152083120300036) (lf 3539321) (lf 6125057705276382412822) (lf 9740205152083120300036)) (node (lf 7315234829) (lf 864770297587548176) (lf 7315234829) (lf 7315234829)) (node (lf 15570903236) (lf 8265042160611307880494) (lf 15570903236) (lf 15570903236)) (node (lf 16980484269) (lf 1130531062973005892) (lf 16980484269) (lf 16980484269))) (node (node (lf 9731956875) (lf 94562496643102) (lf 1107975676206039076) (lf 9731956875)) (node (lf 64324987412501) (lf 8265060158517142978576) (lf 64324987412501) (lf 64324987412501)) (node (lf 102762974726248130400632900) (lf 9298167925027583557696) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 135805928259766) (lf 140754334629998) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 1515671) (lf 963864884029186092) (lf 1062950674377670712) (lf 1515671)) (node (lf 12416639157) (lf 954875276826345502) (lf 12416639157) (lf 12416639157)) (node (lf 6510321749) (lf 1130511268005314572) (lf 6510321749) (lf 6510321749)) (node (lf 3195149) (lf 639588118269378572) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1089541) (lf 3162443) (lf 9076626824669780443150) (lf 1089541)) (node (lf 7046766631) (lf 963880277192015939) (lf 7046766631) (lf 7046766631)) (node (lf 1613893) (lf 9297969755648862617644) (lf 1613893) (lf 1613893)) (node (lf 7449944167) (lf 140748495478820) (lf 7449944167) (lf 7449944167))) (node (node (lf 7379454313395251101828) (lf 98966985793588) (lf 9002839852772854530070) (lf 7379454313395251101828)) (node (lf 3154468903) (lf 8264898028930557345808) (lf 3154468903) (lf 3154468903)) (node (lf 42336231399437) (lf 7527136372163099492404) (lf 42336231399437) (lf 42336231399437)) (node (lf 17248936173) (lf 138004547862598) (lf 17248936173) (lf 17248936173))) (node (node (lf 5435957257) (lf 116559171977246) (lf 1153055656032239652) (lf 5435957257)) (node (lf 134702591025301) (lf 963862685005709342) (lf 134702591025301) (lf 134702591025301)) (node (lf 48934106488855) (lf 9298167931624653324364) (lf 48934106488855) (lf 48934106488855)) (node (lf 1693418338057388088) (lf 639585919782993928) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 1288081174635470870) (lf 963877534318641198) (lf 1098986069003124804) (lf 1288081174635470870)) (node (lf 1548459) (lf 7822194198753371848744) (lf 1548459) (lf 1548459)) (node (lf 1135030266232471756) (lf 698139315632504846) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 3473693) (lf 738667310608580620) (lf 3473693) (lf 3473693)))) (node (node (node (lf 11074117765) (lf 3391835) (lf 1153049057485979662) (lf 11074117765)) (node (lf 128104447402149) (lf 1008918473160097859) (lf 128104447402149) (lf 128104447402149)) (node (lf 7822338331541218279556) (lf 8265042159511796252716) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1108016365787996326) (lf 1071947981182058534) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 3020038157) (lf 819744752043212816) (lf 9076843001849941131286) (lf 3020038157)) (node (lf 1071952929991475342) (lf 7527055287578597376016) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1062962225558880396) (lf 9298167918430513791028) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2007157) (lf 138005084799056) (lf 2007157) (lf 2007157))) (node (node (lf 3556941843) (lf 783718705078321192) (lf 1107976775717666854) (lf 3556941843)) (node (lf 65424633159703) (lf 900815587817930782) (lf 65424633159703) (lf 65424633159703)) (node (lf 5973401685) (lf 882790748243132424) (lf 5973401685) (lf 5973401685)) (node (lf 9335178535360133824700) (lf 8560036922513145774088) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1466531) (lf 954862087988478004) (lf 8707908145663846449220) (lf 1466531)) (node (lf 4362575917) (lf 7527082322370501181480) (lf 4362575917) (lf 4362575917)) (node (lf 1585320401323098192) (lf 828747553519894548) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3211559) (lf 882782498147827724) (lf 3211559) (lf 3211559)))) (node (node (node (lf 4765048839) (lf 3178857) (lf 9002758786880050085908) (lf 4765048839)) (node (lf 7181033515) (lf 1008923975214694486) (lf 7181033515) (lf 7181033515)) (node (lf 57730333745223) (lf 7896017207143898185774) (lf 57730333745223) (lf 57730333745223)) (node (lf 16040943787) (lf 1062950677531951160) (lf 16040943787) (lf 16040943787))) (node (node (lf 7527046280383705464964) (lf 963849490866135056) (lf 828752496087728164) (lf 7527046280383705464964)) (node (lf 1369129474180055056) (lf 7896026197850478526480) (lf 1369129474180055056) (lf 1369129474180055056)) (node (lf 1513262256791060552) (lf 9298122883533751631926) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 1135041812513849524) (lf 1130537662458789992) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 47832447049751) (lf 1008913530189774888) (lf 882806687940509752) (lf 47832447049751)) (node (lf 9076653869361651826838) (lf 918834384642424862) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1827037) (lf 1107970729612066824) (lf 1827037) (lf 1827037)) (node (lf 3293443) (lf 74772159971336) (lf 3293443) (lf 3293443))) (node (node (lf 8412526040113757855906) (lf 1008906378532012067) (lf 135247849783366) (lf 8412526040113757855906)) (node (lf 1564735) (lf 9298023796645367906344) (lf 1564735) (lf 1564735)) (node (lf 1990887) (lf 1130494776001740822) (lf 1990887) (lf 1990887)) (node (lf 3375413) (lf 140746884251660) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1335429) (lf 3178821) (lf 738668410120208398) (lf 1335429)) (node (lf 6715398561535624495238) (lf 1008913531800387648) (lf 1108013059601662040) (lf 6715398561535624495238)) (node (lf 17248559295) (lf 7527055302971760164908) (lf 17248559295) (lf 17248559295)) (node (lf 15906709733) (lf 137999715713060) (lf 15906709733) (lf 15906709733))) (node (node (lf 11342520455) (lf 3391869) (lf 738672807629848598) (lf 11342520455)) (node (lf 130303739125925) (lf 963849490866094096) (lf 130303739125925) (lf 130303739125925)) (node (lf 15570903176) (lf 8265060175009817395246) (lf 15570903176) (lf 15570903176)) (node (lf 130307497500845) (lf 1130537660042870852) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 11745222795) (lf 98966985670686) (lf 1071946878650286116) (lf 11745222795)) (node (lf 64324987297813) (lf 9298113855443775946768) (lf 64324987297813) (lf 64324987297813)) (node (lf 117112149942421) (lf 9298077857433082495048) (lf 117112149942421) (lf 117112149942421)) (node (lf 1112522164304265398) (lf 6124949611188743929864) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 12416360585) (lf 1008913530458210348) (lf 9003056044246666379320) (lf 12416360585)) (node (lf 106115288703145) (lf 963886874261880862) (lf 106115288703145) (lf 106115288703145)) (node (lf 6241820749) (lf 137998105182220) (lf 6241820749) (lf 6241820749)) (node (lf 3211535) (lf 6789068428839538032652) (lf 3211535) (lf 3211535)))) (node (node (node (lf 4630585349) (lf 3211601) (lf 78070694854670) (lf 4630585349)) (node (lf 3825541157) (lf 1008916274136809539) (lf 3825541157) (lf 3825541157)) (node (lf 97926090784102505085681668) (lf 7822239236948668891180) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7986864231) (lf 882796796832153638) (lf 7986864231) (lf 7986864231))) (node (node (lf 2885804043) (lf 107212047630352) (lf 882787996242837526) (lf 2885804043)) (node (lf 7449468967) (lf 6715389541134645952528) (lf 7449468967) (lf 7449468967)) (node (lf 59928820162573) (lf 9298023803242437673012) (lf 59928820162573) (lf 59928820162573)) (node (lf 15973843176) (lf 138005084799046) (lf 15973843176) (lf 15973843176))) (node (node (lf 9731940489) (lf 117653516083230) (lf 828753596807315494) (lf 9731940489)) (node (lf 9002857885867424759972) (lf 810742494416699422) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 103367511432038939215151174) (lf 9298167937122211463254) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2056427) (lf 6125057697579801018376) (lf 2056427) (lf 2056427))) (node (node (lf 1843345) (lf 1008913530592428078) (lf 1044942872669454404) (lf 1843345)) (node (lf 1564843) (lf 6641611585233067819048) (lf 1564843) (lf 1564843)) (node (lf 6510338079) (lf 1130504671069667342) (lf 6510338079) (lf 6510338079)) (node (lf 3408159) (lf 9076536751577721241612) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13221798021) (lf 3539291) (lf 6051207677487115059220) (lf 13221798021)) (node (lf 101716168319113) (lf 1135019269370642508) (lf 101716168319113) (lf 101716168319113)) (node (lf 12027664485213765386246) (lf 8265060173910305767468) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 15638257865) (lf 140748629696550) (lf 15638257865) (lf 15638257865))) (node (node (lf 5167489029) (lf 864770297789153296) (lf 6789149506826970382372) (lf 5167489029)) (node (lf 4362461229) (lf 9297942718657935556624) (lf 4362461229) (lf 4362461229)) (node (lf 16040681615) (lf 7896071254737473241142) (lf 16040681615) (lf 16040681615)) (node (lf 8389566517) (lf 138004279394392) (lf 8389566517) (lf 8389566517))) (node (node (lf 5704687637) (lf 864783498371137576) (lf 1044926379995103270) (lf 5704687637)) (node (lf 93696104730989123407757334) (lf 1008901980485435422) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 53332287332425) (lf 85221278613512) (lf 53332287332425) (lf 53332287332425)) (node (lf 210014103650366) (lf 7231952413996934955016) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 88255274378863047984037892) (lf 1008905279020367907) (lf 1153055658179723332) (lf 88255274378863047984037892)) (node (lf 499765) (lf 7084369471799921393704) (lf 499765) (lf 499765)) (node (lf 843877) (lf 85222083837972) (lf 843877) (lf 843877)) (node (lf 3326247) (lf 9076680866765797359628) (lf 3326247) (lf 3326247)))) (node (node (node (lf 10134610055) (lf 3342697) (lf 9002839851673342902292) (lf 10134610055)) (node (lf 15772000427) (lf 1135024764781297750) (lf 15772000427) (lf 15772000427)) (node (lf 57729796874309) (lf 7822239238048180518958) (lf 57729796874309) (lf 57729796874309)) (node (lf 68726792429613) (lf 1130537659237564472) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 1171471) (lf 1008885487810928656) (lf 8707691955289546227748) (lf 1171471)) (node (lf 92487031301390908245950482) (lf 7527136352371890192400) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 5839167571) (lf 7896107289032050409536) (lf 5839167571) (lf 5839167571)) (node (lf 2023543) (lf 1071986464089030764) (lf 2023543) (lf 2023543))) (node (node (lf 12282159251) (lf 810742501865848876) (lf 101160439038008) (lf 12282159251)) (node (lf 31339772813353) (lf 1135007169977434142) (lf 31339772813353) (lf 31339772813353)) (node (lf 1810587) (lf 698136016963354636) (lf 1810587) (lf 1810587)) (node (lf 3416479) (lf 74772696924168) (lf 3416479) (lf 3416479))) (node (node (lf 1368103) (lf 1135007172595253302) (lf 1108015258624950342) (lf 1368103)) (node (lf 532543) (lf 8265042157312772997160) (lf 532543) (lf 532543)) (node (lf 1925315) (lf 137998776188950) (lf 1925315) (lf 1925315)) (node (lf 3408183) (lf 1107962482066653196) (lf 3408183) (lf 3408183)))))) (node (node (node (node (node (lf 155653) (lf 3359035) (lf 6051198666989325418510) (lf 155653)) (node (lf 88859811084653856798556166) (lf 918839888039215168) (lf 134148203937872) (lf 88859811084653856798556166)) (node (lf 516143) (lf 9298077839840896450600) (lf 516143) (lf 516143)) (node (lf 1876069) (lf 1130534358420930582) (lf 1876069) (lf 1876069))) (node (node (lf 22541129293831) (lf 3285391) (lf 81369766690836) (lf 22541129293831)) (node (lf 1417261) (lf 1135030259721961539) (lf 1417261) (lf 1417261)) (node (lf 57730333810761) (lf 7822284274044454305838) (lf 57730333810761) (lf 57730333810761)) (node (lf 15906726061) (lf 107762541969476) (lf 15906726061) (lf 15906726061))) (node (node (lf 25840603750407) (lf 1134996725959720976) (lf 882795692287361060) (lf 25840603750407)) (node (lf 16308953267) (lf 7527172381168909221904) (lf 16308953267) (lf 16308953267)) (node (lf 14430134419) (lf 8265060184905422045248) (lf 14430134419) (lf 14430134419)) (node (lf 7986667575) (lf 1130538762238869612) (lf 7986667575) (lf 7986667575))) (node (node (lf 118209782145171) (lf 900814488306475052) (lf 101160975990840) (lf 118209782145171)) (node (lf 35737953542185) (lf 1008911876090232862) (lf 35737953542185) (lf 35737953542185)) (node (lf 1728715) (lf 738675560435449868) (lf 1728715) (lf 1728715)) (node (lf 3178761) (lf 140746615816200) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1597575) (lf 3162439) (lf 1153012773601722382) (lf 1597575)) (node (lf 1384489) (lf 918844286085726280) (lf 140753998102616) (lf 1384489)) (node (lf 565315) (lf 6715425585324827770924) (lf 565315) (lf 565315)) (node (lf 15906676933) (lf 1130531060825522212) (lf 15906676933) (lf 15906676933))) (node (node (lf 11342520453) (lf 3539325) (lf 747680007421476886) (lf 11342520453)) (node (lf 846771849111306380) (lf 6641584550441164013584) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 15772262603) (lf 9298122879135705120814) (lf 15772262603) (lf 15772262603)) (node (lf 1648378493627318318) (lf 10402529350) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 44531361898509) (lf 105557613084702) (lf 1062939679261392932) (lf 44531361898509)) (node (lf 101716973740197) (lf 783718697226534942) (lf 101716973740197) (lf 101716973740197)) (node (lf 990909030104334484) (lf 9298122893429356281928) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 7986815033) (lf 8559919828922833928200) (lf 7986815033) (lf 7986815033))) (node (node (lf 156134677839884) (lf 819750800632234030) (lf 1153055657374416952) (lf 156134677839884)) (node (lf 516157) (lf 1135030259721961502) (lf 516157) (lf 516157)) (node (lf 1024093) (lf 1130533258238197772) (lf 1024093) (lf 1024093)) (node (lf 3162391) (lf 675616915288408076) (lf 3162391) (lf 3162391)))) (node (node (node (lf 4630683653) (lf 3539285) (lf 78071231807502) (lf 4630683653)) (node (lf 57727112224777) (lf 954875276826345539) (lf 57727112224777) (lf 57727112224777)) (node (lf 125907840344261) (lf 7527136367765052981292) (lf 125907840344261) (lf 125907840344261)) (node (lf 6912794663) (lf 137999850012710) (lf 6912794663) (lf 6912794663))) (node (node (lf 11476787339) (lf 878296495001272336) (lf 82469278318614) (lf 11476787339)) (node (lf 96218744414351) (lf 7895981161854204739600) (lf 96218744414351) (lf 96218744414351)) (node (lf 100344827939109294114897932) (lf 9298059832039456702516) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16577896691) (lf 10402594896) (lf 16577896691) (lf 16577896691))) (node (node (lf 3422740499) (lf 138549404860446) (lf 1153022670817132582) (lf 3422740499)) (node (lf 1499191) (lf 954857684640038942) (lf 1499191) (lf 1499191)) (node (lf 122060220809366) (lf 698140414741495816) (lf 122060220809366) (lf 122060220809366)) (node (lf 14020088509751603462204) (lf 8707601867903835865096) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 303139) (lf 864790088797028387) (lf 140750642348100) (lf 303139)) (node (lf 2056371) (lf 7822203205952626606120) (lf 2056371) (lf 2056371)) (node (lf 1843423) (lf 85221681332238) (lf 1843423) (lf 1843423)) (node (lf 3178789) (lf 828739303156154380) (lf 3178789) (lf 3178789)))) (node (node (node (lf 2617319431) (lf 3490145) (lf 738671708118220820) (lf 2617319431)) (node (lf 1044936279962468516) (lf 1008922871206674467) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 44535120453701) (lf 8265105209906579554348) (lf 44535120453701) (lf 44535120453701)) (node (lf 15638012073) (lf 138001057890360) (lf 15638012073) (lf 15638012073))) (node (node (lf 112711552835723) (lf 918813493921341456) (lf 8560036937906308562980) (lf 112711552835723)) (node (lf 4362444841) (lf 7896017190651223769104) (lf 4362444841) (lf 4362444841)) (node (lf 130856783528078) (lf 9298059833138968330294) (lf 130856783528078) (lf 130856783528078)) (node (lf 134706483601589) (lf 138005084799064) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 12147925125) (lf 918826693899681832) (lf 9003056034351061729318) (lf 12147925125)) (node (lf 135801968418983) (lf 918833285130780702) (lf 135801968418983) (lf 135801968418983)) (node (lf 778333) (lf 1130531058946473992) (lf 778333) (lf 778333)) (node (lf 141304157438144) (lf 9076626821371245559816) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 99517145063557) (lf 1135014320561684532) (lf 134148203872326) (lf 99517145063557)) (node (lf 12953559221) (lf 8264961092519480180776) (lf 12953559221) (lf 12953559221)) (node (lf 106994141370981130044981282) (lf 1130531059751780372) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3178801) (lf 1062926485121712140) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 286731) (lf 3350935) (lf 675618015336906766) (lf 286731)) (node (lf 96218610196615) (lf 954868679756505152) (lf 1099005860212703312) (lf 96218610196615)) (node (lf 12819292335) (lf 8265105207707556298792) (lf 12819292335) (lf 12819292335)) (node (lf 7047258149) (lf 747687708499165220) (lf 7047258149) (lf 7047258149))) (node (node (lf 79791760605864921497911300) (lf 3252619) (lf 9003056024455457079316) (lf 79791760605864921497911300)) (node (lf 59926403964941) (lf 783705503086919696) (lf 59926403964941) (lf 59926403964941)) (node (lf 99135754527527676485877828) (lf 7527172397661583638574) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15906676941) (lf 107762542116932) (lf 15906676941) (lf 15906676941))) (node (node (lf 9961448981879765196810) (lf 92363473354782) (lf 1044925280483328036) (lf 9961448981879765196810)) (node (lf 31339638579237) (lf 9298059812248247402512) (lf 31339638579237) (lf 31339638579237)) (node (lf 48933972254741) (lf 9298113881832055013440) (lf 48933972254741) (lf 48933972254741)) (node (lf 135805995245751) (lf 1108016360619688046) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 10134659209) (lf 954857689941966892) (lf 1098979471933440056) (lf 10134659209)) (node (lf 11511056563710617616424) (lf 963880277192015902) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 1663131) (lf 828747552983023628) (lf 1663131) (lf 1663131)) (node (lf 3293449) (lf 1153055654153191432) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1335443) (lf 3293511) (lf 8560117990604973473806) (lf 1335443)) (node (lf 57727112241189) (lf 954873077803057219) (lf 9076897092324469669996) (lf 57727112241189)) (node (lf 1614019) (lf 7822230229749414133804) (lf 1614019) (lf 1614019)) (node (lf 15369543845) (lf 1130534359360454692) (lf 15369543845) (lf 15369543845))) (node (node (lf 13490069641) (lf 3441023) (lf 828744800177422358) (lf 13490069641)) (node (lf 8707709974640019669132) (lf 7527028265980833103888) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 15772246155) (lf 7896026217641687826484) (lf 15772246155) (lf 15772246155)) (node (lf 16040911023) (lf 127553751547974) (lf 16040911023) (lf 16040911023))) (node (node (lf 1140957193) (lf 112161125400606) (lf 9076843009546522525732) (lf 1140957193)) (node (lf 103916265447589) (lf 900812289282998302) (lf 103916265447589) (lf 103916265447589)) (node (lf 1098999269653250196) (lf 9298113888429124780108) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 7852466233) (lf 6789041405042750504968) (lf 7852466233) (lf 7852466233))) (node (node (lf 1279072875734794252) (lf 900827139535339566) (lf 1044942872669372484) (lf 1279072875734794252)) (node (lf 1414164371881738282) (lf 7084324435803647606824) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 14832804045) (lf 1107970729880502284) (lf 14832804045) (lf 14832804045)) (node (lf 3375389) (lf 6789140486433576091660) (lf 3375389) (lf 3375389)))) (node (node (node (lf 11074084997) (lf 3490135) (lf 1044913185855569934) (lf 11074084997)) (node (lf 57728185999369) (lf 963882483530252364) (lf 57728185999369) (lf 57728185999369)) (node (lf 125908377247941) (lf 9298023798844391161900) (lf 125908377247941) (lf 125908377247941)) (node (lf 16577847527) (lf 1130531060959739942) (lf 16577847527) (lf 16577847527))) (node (node (lf 1140957195) (lf 810737552788455440) (lf 1098960780235833366) (lf 1140957195)) (node (lf 131403384938639) (lf 6715398548333900709904) (lf 131403384938639) (lf 131403384938639)) (node (lf 130305886822541) (lf 8265096207105371308084) (lf 130305886822541) (lf 130305886822541)) (node (lf 16577880243) (lf 129752774836304) (lf 16577880243) (lf 16577880243))) (node (node (lf 14161436819) (lf 774711505823563816) (lf 91264834388006) (lf 14161436819)) (node (lf 65424767508519) (lf 810743593928343582) (lf 65424767508519) (lf 65424767508519)) (node (lf 1108007568553951382) (lf 1130494775062216712) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 9445872513900345131196) (lf 7231871349203642138632) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1351843) (lf 900818886352986164) (lf 1098986069003272260) (lf 1351843)) (node (lf 9224227824150015983770) (lf 6715425583125804515368) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1585320401457348696) (lf 140754333843470) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3309861) (lf 9076626823570268815372) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4764852231) (lf 3228003) (lf 1153011674492731412) (lf 4764852231)) (node (lf 1044936279962452104) (lf 1135023665269669972) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 48933703852103) (lf 7084360467899201519662) (lf 48933703852103) (lf 48933703852103)) (node (lf 7449960491) (lf 138001058037816) (lf 7449960491) (lf 7449960491))) (node (node (lf 112711552835717) (lf 954852740864573456) (lf 9076545771971115532324) (lf 112711552835717)) (node (lf 11215908652483279650832) (lf 7379517363785671557136) (lf 11215908652483279650832) (lf 11215908652483279650832)) (node (lf 44535388905489) (lf 8265096208204882935862) (lf 44535388905489) (lf 44535388905489)) (node (lf 134705544077493) (lf 1130533264412213352) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 1237015) (lf 963877533915988008) (lf 1153055656166457382) (lf 1237015)) (node (lf 9076653869361651925158) (lf 1135006070465789982) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 778315) (lf 1130534357481406472) (lf 778315) (lf 778315)) (node (lf 3219847) (lf 882780299661443080) (lf 3219847) (lf 3219847))) (node (node (lf 125906229502117) (lf 963870386754863158) (lf 129749620555846) (lf 125906229502117)) (node (lf 16980091061) (lf 7822284270745919422504) (lf 16980091061) (lf 16980091061)) (node (lf 1876163) (lf 1130537656821645332) (lf 1876163) (lf 1876163)) (node (lf 3195187) (lf 1062926485121794060) (lf 3195187) (lf 3195187))))) (node (node (node (node (lf 1106053) (lf 3506497) (lf 7231862345302922264590) (lf 1106053)) (node (lf 100617059360903) (lf 1008911876090232867) (lf 1108019656671526992) (lf 100617059360903)) (node (lf 1441187619047702584) (lf 6715398563727063498796) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7852564549) (lf 882795697320525860) (lf 7852564549) (lf 7852564549))) (node (node (lf 9731907719) (lf 3187075) (lf 6789140491931134230550) (lf 9731907719)) (node (lf 59926403915789) (lf 900799095143383056) (lf 59926403915789) (lf 59926403915789)) (node (lf 13490487432) (lf 9298059828740921819182) (lf 13490487432) (lf 13490487432)) (node (lf 15906480301) (lf 1062957274601717828) (lf 15906480301) (lf 15906480301))) (node (node (lf 96216999387271) (lf 95668450738206) (lf 90165859713060) (lf 96216999387271)) (node (lf 31339638464533) (lf 9298077826646756917264) (lf 31339638464533) (lf 31339638464533)) (node (lf 102762974726248130400632852) (lf 7822338331533634011208) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 135805928128694) (lf 140754334679156) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 12416376969) (lf 1008900880973791267) (lf 1071957873766629432) (lf 12416376969)) (node (lf 106115288719529) (lf 963882476215304222) (lf 106115288719529) (lf 106115288719529)) (node (lf 6510321741) (lf 85221546967052) (lf 6510321741) (lf 6510321741)) (node (lf 3244301) (lf 639588118806249484) (lf 3244301) (lf 3244301)))) (node (node (node (lf 872488965) (lf 3293515) (lf 1153022669206519822) (lf 872488965)) (node (lf 31338833174537) (lf 963880284506996808) (lf 31338833174537) (lf 31338833174537)) (node (lf 46734412161093) (lf 7084369473998944649260) (lf 46734412161093) (lf 46734412161093)) (node (lf 7986815079) (lf 140754334023716) (lf 7986815079) (lf 7986815079))) (node (node (lf 1138699) (lf 105564055560256) (lf 9076626829067826954262) (lf 1138699)) (node (lf 3154468879) (lf 9297915697060171284496) (lf 3154468879) (lf 3154468879)) (node (lf 59928551710733) (lf 7822284277342989189172) (lf 59928551710733) (lf 59928551710733)) (node (lf 17248936169) (lf 130852286480454) (lf 17248936169) (lf 17248936169))) (node (node (lf 79724190736521) (lf 116553870237726) (lf 7231952430489609371686) (lf 79724190736521)) (node (lf 134702859460773) (lf 1008898681950502942) (lf 134702859460773) (lf 134702859460773)) (node (lf 65426915254295) (lf 8265105231896812109908) (lf 65426915254295) (lf 65426915254295)) (node (lf 1693417238545760312) (lf 9076437670186895654920) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 1288081174635470862) (lf 1008901980485435427) (lf 1107993268392083524) (lf 1288081174635470862)) (node (lf 1548443) (lf 7895981175048344272936) (lf 1548443) (lf 1548443)) (node (lf 1826911) (lf 698140415144149006) (lf 1826911) (lf 1826911)) (node (lf 3490077) (lf 8560027917512914272268) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13221601413) (lf 3440987) (lf 9076861011850404134926) (lf 13221601413)) (node (lf 101716168335497) (lf 1008918479804039244) (lf 101716168335497) (lf 101716168335497)) (node (lf 8412634141899923931268) (lf 9298059827641410191404) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1908841) (lf 1098969578946330662) (lf 1908841) (lf 1908841))) (node (node (lf 5167521805) (lf 819734301515366416) (lf 9076861016248450646038) (lf 5167521805)) (node (lf 1071961176664260750) (lf 7822203192758487072784) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1062970472097464460) (lf 7379562420672666271798) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 8389566579) (lf 138005219033168) (lf 8389566579) (lf 8389566579))) (node (node (lf 5704425491) (lf 810740302842593320) (lf 91265371340838) (lf 5704425491)) (node (lf 93696104730989123407855654) (lf 918829986595848222) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 53332287348809) (lf 1130511267736879112) (lf 53332287348809) (lf 53332287348809)) (node (lf 210014640652382) (lf 8707610875103090622472) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 1351717) (lf 954870335466537012) (lf 9003056050843736145988) (lf 1351717)) (node (lf 532541) (lf 7822230227550390878248) (lf 532541) (lf 532541)) (node (lf 17248821471) (lf 1130504671472320532) (lf 17248821471) (lf 17248821471)) (node (lf 3227943) (lf 882782498684698636) (lf 3227943) (lf 3227943)))) (node (node (node (lf 9597689991) (lf 3211625) (lf 828743700665794580) (lf 9597689991)) (node (lf 90068884478223274941366282) (lf 1008923970718318659) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 48933166964745) (lf 8264952088618760306734) (lf 48933166964745) (lf 48933166964745)) (node (lf 9224444023324234301610) (lf 1130533261190987832) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 918828891648401546) (lf 963859940119330832) (lf 828752496758816804) (lf 918828891648401546)) (node (lf 1369129474045837328) (lf 8264961079325340647440) (lf 1369129474045837328) (lf 1369129474045837328)) (node (lf 1513254010118275088) (lf 9298167919530025418806) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 1103514964915290292) (lf 1108013062084804712) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 10256632915856606773254) (lf 1134999476013858856) (lf 8707746009480191049784) (lf 10256632915856606773254)) (node (lf 9076653868811560468630) (lf 954863182198259742) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1810643) (lf 1130538755527983112) (lf 1810643) (lf 1810643)) (node (lf 3318163) (lf 74772696842248) (lf 3318163) (lf 3318163))) (node (node (lf 8412490009117514285188) (lf 1008906383028650038) (lf 17180590150) (lf 8412490009117514285188)) (node (lf 4362592311) (lf 7527172394363048755240) (lf 4362592311) (lf 4362592311)) (node (lf 1892547) (lf 828747553654112278) (lf 1892547) (lf 1892547)) (node (lf 3424565) (lf 1044912086343942156) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1597573) (lf 3195205) (lf 8560027918612425900046) (lf 1597573)) (node (lf 8486322024707362447522) (lf 1135012667535654947) (lf 1099008059235991640) (lf 8486322024707362447522)) (node (lf 12953559225) (lf 7822203208151649861676) (lf 12953559225) (lf 12953559225)) (node (lf 16443580645) (lf 90170356006948) (lf 16443580645) (lf 16443580645))) (node (node (lf 13490004103) (lf 3416479) (lf 738672808166719510) (lf 13490004103)) (node (lf 103915460010125) (lf 1008885487810887696) (lf 103915460010125) (lf 103915460010125)) (node (lf 127556839309448) (lf 7896161322331974303790) (lf 127556839309448) (lf 127556839309448)) (node (lf 139104127393965) (lf 1107993270875504708) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 11745222791) (lf 98960543219742) (lf 1098968476817162276) (lf 11745222791)) (node (lf 93089501971846011145191444) (lf 8265105194513416765456) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 134705007206597) (lf 7896161336625625464904) (lf 134705007206597) (lf 134705007206597)) (node (lf 7986913385) (lf 6789032397843495747592) (lf 7986913385) (lf 7986913385))) (node (node (lf 1515657) (lf 1135001675037114412) (lf 9076843020541638803512) (lf 1515657)) (node (lf 12953526453) (lf 1008922871206674462) (lf 12953526453) (lf 12953526453)) (node (lf 8389369941) (lf 85221547114508) (lf 8389369941) (lf 8389369941)) (node (lf 3244303) (lf 666609716033650700) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1409392645) (lf 3244369) (lf 78071231725582) (lf 1409392645)) (node (lf 2751766537) (lf 1008916280780783688) (lf 2751766537) (lf 2751766537)) (node (lf 97926681079912863791333380) (lf 7896026213243641315372) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7449927751) (lf 1130511269750145062) (lf 7449927751) (lf 7449927751))) (node (node (lf 5033287691) (lf 756694357259911184) (lf 9076680872263355498518) (lf 5033287691)) (node (lf 7449468943) (lf 7084324422609508073488) (lf 7449468943) (lf 7449468943)) (node (lf 59928551661581) (lf 7527172400960118521908) (lf 59928551661581) (lf 59928551661581)) (node (lf 17181819116) (lf 135250333057094) (lf 17181819116) (lf 17181819116))) (node (node (lf 79724123619464) (lf 117660831105054) (lf 8560118003799113007142) (lf 79724123619464)) (node (lf 9002857885867424759956) (lf 819749693805658142) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 103367511432038939215151126) (lf 698134917183275016) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2072701) (lf 6789140484234552836104) (lf 2072701) (lf 2072701))) (node (node (lf 1843393) (lf 1135002774548742190) (lf 1062957271447371844) (lf 1843393)) (node (lf 1564827) (lf 6715398561528040243240) (lf 1564827) (lf 1564827)) (node (lf 778327) (lf 1130511268139532302) (lf 778327) (lf 778327)) (node (lf 3440927) (lf 1153011673955860492) (lf 3440927) (lf 3440927)))) (node (node (node (lf 7231862348606289805445) (lf 3318163) (lf 675621313871790100) (lf 7231862348606289805445)) (node (lf 128105521160357) (lf 963886874261880867) (lf 128105521160357) (lf 128105521160357)) (node (lf 12027736542807803314182) (lf 9298077842039919706156) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15638257833) (lf 140754334040102) (lf 15638257833) (lf 15638257833))) (node (node (lf 5167751181) (lf 900799095143424016) (lf 7231871364596804927524) (lf 5167751181)) (node (lf 3154485265) (lf 7084360451406527102992) (lf 3154485265) (lf 3154485265)) (node (lf 16040845455) (lf 8265006136212335362102) (lf 16040845455) (lf 16040845455)) (node (lf 7852433461) (lf 129752774836312) (lf 7852433461) (lf 7852433461))) (node (node (lf 10182981059645083369476) (lf 878307491728326696) (lf 1062940778773020710) (lf 10182981059645083369476)) (node (lf 105015777091751) (lf 1135002771930857502) (lf 105015777091751) (lf 105015777091751)) (node (lf 6510288981) (lf 137997836746760) (lf 6510288981) (lf 6510288981)) (node (lf 1720439936224313406) (lf 828737103596027912) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 88255274414891845003001860) (lf 1008905283517022260) (lf 5906235462) (lf 88255274414891845003001860)) (node (lf 8389107765) (lf 7379517376979811090472) (lf 8389107765) (lf 8389107765)) (node (lf 942181) (lf 85222083919892) (lf 942181) (lf 942181)) (node (lf 3244331) (lf 1153029266142167052) (lf 3244331) (lf 3244331)))) (node (node (node (lf 11208351879) (lf 3195245) (lf 9076626827968315326484) (lf 11208351879)) (node (lf 11745452171) (lf 1135024762163740739) (lf 11745452171) (lf 11745452171)) (node (lf 44535120437257) (lf 7896026214343152943150) (lf 44535120437257) (lf 44535120437257)) (node (lf 68726792233005) (lf 1107986673805738040) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 17043571204107) (lf 1008895936393117712) (lf 9002839860469435924516) (lf 17043571204107)) (node (lf 12282405043) (lf 7822284257551779889168) (lf 12282405043) (lf 12282405043)) (node (lf 14430150867) (lf 8265042170506912530496) (lf 14430150867) (lf 14430150867)) (node (lf 974963) (lf 1130534364192292972) (lf 974963) (lf 974963))) (node (node (lf 14429642899) (lf 819749701120606252) (lf 101160975908920) (lf 14429642899)) (node (lf 3825655861) (lf 900825483422728222) (lf 3825655861) (lf 3825655861)) (node (lf 1827027) (lf 1130481581190922252) (lf 1827027) (lf 1827027)) (node (lf 3449251) (lf 1044909887320621064) (lf 3449251) (lf 3449251))) (node (node (lf 30239724216359) (lf 900825483422728227) (lf 140753998102598) (lf 30239724216359)) (node (lf 4228309039) (lf 9298059825442386935848) (lf 4228309039) (lf 4228309039)) (node (lf 1925283) (lf 137998776336406) (lf 1925283) (lf 1925283)) (node (lf 3424567) (lf 140746884317196) (lf 3424567) (lf 3424567)))))) (node (node (node (node (node (lf 90119) (lf 3391803) (lf 6789068429939049660430) (lf 90119)) (node (lf 88859811120682653817520134) (lf 918839882200670272) (lf 135247849783376) (lf 88859811120682653817520134)) (node (lf 516127) (lf 7896161319033439420456) (lf 516127) (lf 516127)) (node (lf 7315726437) (lf 1107970730551590934) (lf 7315726437) (lf 7315726437))) (node (node (lf 40134926016521) (lf 3309935) (lf 1098959680724140052) (lf 40134926016521)) (node (lf 3020251173) (lf 1135030264486920288) (lf 3020251173) (lf 3020251173)) (node (lf 48933703852041) (lf 7896071250339426730030) (lf 48933703852041) (lf 48933703852041)) (node (lf 139104127639757) (lf 138001863196740) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 81604190059559036492267526) (lf 1134986279256612880) (lf 882795692824231972) (lf 81604190059559036492267526)) (node (lf 16308920467) (lf 7822320286348798918672) (lf 16308920467) (lf 16308920467)) (node (lf 16309182611) (lf 9298077853035035983936) (lf 16309182611) (lf 16309182611)) (node (lf 7986896983) (lf 140754334613612) (lf 7986896983) (lf 7986896983))) (node (node (lf 118209782145159) (lf 900827139401121836) (lf 1044936275599687736) (lf 118209782145159)) (node (lf 4362543157) (lf 1135012667535654942) (lf 4362543157) (lf 4362543157)) (node (lf 2056403) (lf 1130493675819008012) (lf 2056403) (lf 2056403)) (node (lf 3211529) (lf 1044909887320686600) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1204363) (lf 3211591) (lf 7231952417295469838350) (lf 1204363)) (node (lf 2751782949) (lf 918844280247222339) (lf 9076861061328427384936) (lf 2751782949)) (node (lf 581699) (lf 7084360466799689891884) (lf 581699) (lf 581699)) (node (lf 15906676901) (lf 1062939682415673380) (lf 15906676901) (lf 15906676901))) (node (node (lf 13490004101) (lf 3359103) (lf 8560036930209727168534) (lf 13490004101)) (node (lf 1062952877763674276) (lf 6715371526736136437776) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 13758980235) (lf 9298167915131978907694) (lf 13758980235) (lf 13758980235)) (node (lf 1958123) (lf 16844980294) (lf 1958123) (lf 1958123))) (node (node (lf 1140973577) (lf 109962102112286) (lf 1098968476817227812) (lf 1140973577)) (node (lf 99517816152213) (lf 810740295393411102) (lf 99517816152213) (lf 99517816152213)) (node (lf 1098999269653364884) (lf 9298167929425630068808) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 7986683961) (lf 8707493781512778776584) (lf 7986683961) (lf 7986683961))) (node (node (lf 156136825323532) (lf 878301994572759086) (lf 1153056756886061112) (lf 156136825323532)) (node (lf 499763) (lf 6420241649148895789096) (lf 499763) (lf 499763)) (node (lf 15101305045) (lf 1071941932861472780) (lf 15101305045) (lf 15101305045)) (node (lf 3211543) (lf 675616915825278988) (lf 3211543) (lf 3211543)))) (node (node (node (lf 4630814725) (lf 3359063) (lf 1044913185855504398) (lf 4630814725)) (node (lf 3825541129) (lf 954875284275494988) (lf 3825541129) (lf 3825541129)) (node (lf 112713432342661) (lf 7822284272944942678060) (lf 112713432342661) (lf 112713432342661)) (node (lf 16040927463) (lf 91269867700262) (lf 16040927463) (lf 16040927463))) (node (node (lf 13624270987) (lf 783715955024183312) (lf 1107967979624726550) (lf 13624270987)) (node (lf 131403384971407) (lf 8264916043329066860560) (lf 131403384971407) (lf 131403384971407)) (node (lf 130305886871749) (lf 7822338320538517733428) (lf 130305886871749) (lf 130305886871749)) (node (lf 16443662547) (lf 16845045840) (lf 16443662547) (lf 16443662547))) (node (node (lf 10134659219) (lf 138546787147806) (lf 882796791127900198) (lf 10134659219)) (node (lf 31339772796951) (lf 963864884028997662) (lf 31339772796951) (lf 31339772796951)) (node (lf 1108007568553951382) (lf 738675560167014408) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 141304224719085) (lf 9002749773083725561864) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 319523) (lf 864790095440904244) (lf 1044942872669519940) (lf 319523)) (node (lf 1400987) (lf 7895990182247599030312) (lf 1400987) (lf 1400987)) (node (lf 1827031) (lf 1044920335231418382) (lf 1827031) (lf 1827031)) (node (lf 3195173) (lf 8560117989505461846028) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4764803079) (lf 3514795) (lf 738671708655091732) (lf 4764803079)) (node (lf 1044928033423917192) (lf 1008922875703066708) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 48933166964805) (lf 9298122878036193493036) (lf 48933166964805) (lf 48933166964805)) (node (lf 1049465172316979368) (lf 101165472284728) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 95117487743109) (lf 918823943845543952) (lf 8707610890496253411364) (lf 95117487743109)) (node (lf 3020234769) (lf 8264952072126085890064) (lf 3020234769) (lf 3020234769)) (node (lf 15973728398) (lf 7822338321638029361206) (lf 15973728398) (lf 15973728398)) (node (lf 139104664461525) (lf 138005219033176) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 14295408773) (lf 918841537642201128) (lf 9076843010646034153510) (lf 14295408773)) (node (lf 135802505322663) (lf 954862082686615582) (lf 135802505322663) (lf 135802505322663)) (node (lf 761939) (lf 1062934733338279944) (lf 761939) (lf 761939)) (node (lf 3162371) (lf 1153022668803866632) (lf 3162371) (lf 3162371))) (node (node (lf 125906229469349) (lf 864791194952532022) (lf 135247849717830) (lf 125906229469349)) (node (lf 12953559213) (lf 9297978760649094119464) (lf 12953559213) (lf 12953559213)) (node (lf 1892581) (lf 1062934734143586324) (lf 1892581) (lf 1892581)) (node (lf 3211569) (lf 1107962482066505740) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 548875) (lf 3375425) (lf 9076473702282449567758) (lf 548875)) (node (lf 127005338443943) (lf 963875879145439267) (lf 1108013059601662032) (lf 127005338443943)) (node (lf 105565935550638) (lf 9298122875837170237480) (lf 105565935550638) (lf 105565935550638)) (node (lf 7852630117) (lf 1130494776941264932) (lf 7852630117) (lf 7852630117))) (node (node (lf 9740205152082650513412) (lf 3424633) (lf 9076861015148939018260) (lf 9740205152082650513412)) (node (lf 3020201997) (lf 810727101253795856) (lf 3020201997) (lf 3020201997)) (node (lf 99135164195684672269221896) (lf 7822320302841473335342) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15906676909) (lf 138001863344196) (lf 15906676909) (lf 15906676909))) (node (node (lf 9961448981879765196806) (lf 107213658325022) (lf 1062939679261245476) (lf 9961448981879765196806)) (node (lf 31339638579221) (lf 7822338300747308433424) (lf 31339638579221) (lf 31339638579221)) (node (lf 64327403610133) (lf 8265105220901695832128) (lf 64327403610133) (lf 64327403610133)) (node (lf 135805189939383) (lf 1130538762373087342) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 12416376981) (lf 954857684640227372) (lf 1107986671322398776) (lf 12416376981)) (node (lf 106115288719541) (lf 1008916274136809502) (lf 106115288719541) (lf 106115288719541)) (node (lf 9224371956932425629850) (lf 1130504670935449612) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3326217) (lf 1153056753664835592) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1597587) (lf 3342663) (lf 8781478919489890746382) (lf 1597587)) (node (lf 3825541159) (lf 954873085252239432) (lf 1153056760375722092) (lf 3825541159)) (node (lf 1663171) (lf 7896017206044386557996) (lf 1663171) (lf 1663171)) (node (lf 9003074085041038983332) (lf 1130537657895387172) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 110512261177481) (lf 3506559) (lf 828744800714293270) (lf 110512261177481)) (node (lf 1062952877763625100) (lf 7822176171160722800656) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1679437) (lf 8264961099116549947444) (lf 1679437) (lf 1679437)) (node (lf 1958063) (lf 138004279394374) (lf 1958063) (lf 1958063))) (node (node (lf 44531361882121) (lf 112155286855710) (lf 1153049058962374692) (lf 44531361882121)) (node (lf 101716973625493) (lf 918826688060915742) (lf 101716973625493) (lf 101716973625493)) (node (lf 1761367) (lf 8265105227498765598796) (lf 1761367) (lf 1761367)) (node (lf 7047159865) (lf 639585918575034376) (lf 7047159865) (lf 7047159865))) (node (node (lf 1288063580368977934) (lf 918829992434565166) (lf 1062957271447289924) (lf 1288063580368977934)) (node (lf 1564861) (lf 7379472340983537303592) (lf 1564861) (lf 1564861)) (node (lf 16980353237) (lf 1130538755796418572) (lf 16980353237) (lf 16980353237)) (node (lf 3391773) (lf 738667309400621068) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13221568645) (lf 3277145) (lf 1107963581578280974) (lf 13221568645)) (node (lf 101716168335525) (lf 1008918473160097827) (lf 101716168335525) (lf 101716168335525)) (node (lf 117111747289221) (lf 7527172396562072010796) (lf 117111747289221) (lf 117111747289221)) (node (lf 16040911015) (lf 1062940781927301158) (lf 16040911015) (lf 16040911015))) (node (node (lf 3020005387) (lf 810727102260609040) (lf 1107967979624792086) (lf 3020005387)) (node (lf 855780147877691534) (lf 7084333429808762830864) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1062970472097464516) (lf 8265105214304626065460) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16309182643) (lf 138004547862608) (lf 16309182643) (lf 16309182643))) (node (node (lf 7748434236364146507923) (lf 774711499381112872) (lf 91265371258918) (lf 7748434236364146507923)) (node (lf 65424767508503) (lf 819750793317302302) (lf 65424767508503) (lf 65424767508503)) (node (lf 53332287348821) (lf 828747552714588168) (lf 53332287348821) (lf 53332287348821)) (node (lf 9445872513900345000124) (lf 747672310303211528) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1368227) (lf 918833285130903604) (lf 1107993268392230980) (lf 1368227)) (node (lf 1548349) (lf 7084360464600666636328) (lf 1548349) (lf 1548349)) (node (lf 1585320401457348688) (lf 1130493676355878932) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3326245) (lf 1153022669072302092) (lf 3326245) (lf 3326245)))) (node (node (node (lf 2617434119) (lf 3260771) (lf 747678907909849108) (lf 2617434119)) (node (lf 1400875) (lf 1135023662652096579) (lf 1400875) (lf 1400875)) (node (lf 57729796874311) (lf 7379508373079091216430) (lf 57729796874311) (lf 57729796874311)) (node (lf 16040960235) (lf 1044936279022436408) (lf 16040960235) (lf 16040960235))) (node (node (lf 774698310208405636) (lf 954842291477438480) (lf 1153012775078117412) (lf 774698310208405636)) (node (lf 1369129474180087848) (lf 7527091316375616405520) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 53331750395921) (lf 9298113876334496874550) (lf 53331750395921) (lf 53331750395921)) (node (lf 1135041812513980628) (lf 1071984265065775208) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 30238650327059) (lf 1008898686447255592) (lf 882806686732550200) (lf 30238650327059)) (node (lf 9076653869361651925142) (lf 864791188308672542) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 680011) (lf 1098963530357309448) (lf 680011) (lf 680011)) (node (lf 3227907) (lf 8560172030501967134728) (lf 3227907) (lf 3227907))) (node (node (lf 125905692565637) (lf 963870381587324982) (lf 130849266401350) (lf 125905692565637)) (node (lf 16980091053) (lf 7896071247040891846696) (lf 16980091053) (lf 16980091053)) (node (lf 1876131) (lf 140754333892628) (lf 1876131) (lf 1876131)) (node (lf 3277107) (lf 1098955282677628940) (lf 3277107) (lf 3277107))))) (node (node (node (node (lf 1138821) (lf 3522881) (lf 738668408912248846) (lf 1138821)) (node (lf 127005875364007) (lf 1008911880586788928) (lf 140753998102608) (lf 127005875364007)) (node (lf 12953575609) (lf 7084333445201925619756) (lf 12953575609) (lf 12953575609)) (node (lf 7852564517) (lf 1130511269615927332) (lf 7852564517) (lf 7852564517))) (node (node (lf 92918464454791) (lf 3219847) (lf 7231862349700968775702) (lf 92918464454791)) (node (lf 90673421238057828838834188) (lf 918813493921300496) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 127556839309448) (lf 7822338317239982850094) (lf 127556839309448) (lf 127556839309448)) (node (lf 139104127590605) (lf 1130533261996294212) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 9731956871) (lf 95662008287262) (lf 1044925280483409956) (lf 9731956871)) (node (lf 64325255864357) (lf 7896161305839299887120) (lf 64325255864357) (lf 64325255864357)) (node (lf 102762974726248130400518164) (lf 7896125307828606435400) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1112522164304265398) (lf 140754334695542) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1220745) (lf 1008900885470511148) (lf 1098979471933505592) (lf 1220745)) (node (lf 12953526455) (lf 1008918473160097822) (lf 12953526455) (lf 12953526455)) (node (lf 8389402717) (lf 137998105100300) (lf 8389402717) (lf 8389402717)) (node (lf 3293453) (lf 9076437672385918910476) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1409359877) (lf 3457357) (lf 882783596988366862) (lf 1409359877)) (node (lf 57728185999399) (lf 1008916274136809507) (lf 57728185999399) (lf 57728185999399)) (node (lf 42336097181701) (lf 7379517379178834346028) (lf 42336097181701) (lf 42336097181701)) (node (lf 7047274567) (lf 828753601303609382) (lf 7047274567) (lf 7047274567))) (node (node (lf 1006739467) (lf 89619861585936) (lf 882787995034877974) (lf 1006739467)) (node (lf 7449468971) (lf 6420241635954756255760) (lf 7449468971) (lf 7449468971)) (node (lf 59928820162629) (lf 7896071253637961613364) (lf 59928820162629) (lf 59928820162629)) (node (lf 17248919785) (lf 138004682096710) (lf 17248919785) (lf 17248919785))) (node (node (lf 9731956877) (lf 116561319460894) (lf 828753595599355942) (lf 9731956877)) (node (lf 134702322458773) (lf 1134999473395925022) (lf 134702322458773) (lf 134702322458773)) (node (lf 65426781003799) (lf 9298122900026426048596) (lf 65426781003799) (lf 65426781003799)) (node (lf 2072827) (lf 1152999579059339272) (lf 2072827) (lf 2072827))) (node (node (lf 10551960982613777367054) (lf 1008901984982138926) (lf 140750642266180) (lf 10551960982613777367054)) (node (lf 2056381) (lf 8264916056523206393896) (lf 2056381) (lf 2056381)) (node (lf 6510338135) (lf 747682759824424974) (lf 6510338135) (lf 6510338135)) (node (lf 3522845) (lf 8707601870102859120652) (lf 3522845) (lf 3522845)))) (node (node (node (lf 11074183301) (lf 3473755) (lf 1153052356020912142) (lf 11074183301)) (node (lf 128105521160359) (lf 1135019267223158860) (lf 128105521160359) (lf 128105521160359)) (node (lf 8412670170696942895236) (lf 7822338316140471222316) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7047028777) (lf 1130537658029604902) (lf 7047028777) (lf 7047028777))) (node (node (lf 42334217707533) (lf 864770297587589136) (lf 1153055655092715542) (lf 42334217707533)) (node (lf 1071961176664227982) (lf 7895990169053459496976) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8707854107422429315212) (lf 7527136373262611120182) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 68727329415253) (lf 17181925456) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 3556941829) (lf 819747502097350696) (lf 1044926379995037734) (lf 3556941829)) (node (lf 93696104730989123407855638) (lf 954858784151683102) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6510288983) (lf 85221278531592) (lf 6510288983) (lf 6510288983)) (node (lf 210014640652350) (lf 9002758780282980319240) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 29140078370853) (lf 963869287243235380) (lf 9076843027138708570180) (lf 29140078370853)) (node (lf 8389140541) (lf 8264952085320225423400) (lf 8389140541) (lf 8389140541)) (node (lf 17248821469) (lf 882790749048438804) (lf 17248821469) (lf 17248821469)) (node (lf 3260711) (lf 8560172032700990390284) (lf 3260711) (lf 3260711)))) (node (node (node (lf 10134560903) (lf 3228009) (lf 828743701202665492) (lf 10134560903)) (node (lf 11745468587) (lf 1008923977362178134) (lf 11745468587) (lf 11745468587)) (node (lf 57729259986953) (lf 7084369475098456277038) (lf 57729259986953) (lf 57729259986953)) (node (lf 1941613) (lf 1071957876786708536) (lf 1941613) (lf 1941613))) (node (node (lf 918828891447050372) (lf 963849490866397200) (lf 828752497295687716) (lf 918828891447050372)) (node (lf 1466419) (lf 9297978747454954586128) (lf 1466419) (lf 1466419)) (node (lf 1513262256791027728) (lf 7527172407557188288576) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 9298262528114529304756) (lf 1130538761970434152) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 10256777031044682629126) (lf 1135014319756378152) (lf 9002893914660080746552) (lf 10256777031044682629126)) (node (lf 1515577) (lf 963870381587218462) (lf 1515577) (lf 1515577)) (node (lf 1810635) (lf 140747891343368) (lf 1810635) (lf 1810635)) (node (lf 3326211) (lf 1044909887320539144) (lf 3326211) (lf 3326211))) (node (node (lf 8412526037914533249156) (lf 1008906378532118582) (lf 1099005860212703302) (lf 8412526037914533249156)) (node (lf 4362592303) (lf 7822320299542938452008) (lf 4362592303) (lf 4362592303)) (node (lf 1892515) (lf 1130504671606538262) (lf 1892515) (lf 1892515)) (node (lf 3506485) (lf 1062926485121859596) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 1138823) (lf 3227973) (lf 8781388847497343172622) (lf 1138823)) (node (lf 8486285992611741450374) (lf 1135012670153392192) (lf 1108015258624950360) (lf 8486285992611741450374)) (node (lf 17248559293) (lf 7895990184446622285868) (lf 17248559293) (lf 17248559293)) (node (lf 15638241477) (lf 137999715794980) (lf 15638241477) (lf 15638241477))) (node (node (lf 9731907717) (lf 3441021) (lf 8560027923010472411158) (lf 9731907717)) (node (lf 130304812884133) (lf 1134986279256309776) (lf 130304812884133) (lf 130304812884133)) (node (lf 1663051) (lf 8265096203806836424750) (lf 1663051) (lf 1663051)) (node (lf 9298226494919463764140) (lf 1130538759554515012) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 783705509597364358) (lf 100066497314846) (lf 1107975676206120996) (lf 783705509597364358)) (node (lf 93091568025198314593337380) (lf 9298122862643030704144) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 121510330671253) (lf 8265096218100487585864) (lf 121510330671253) (lf 121510330671253)) (node (lf 7986913369) (lf 630578719320277000) (lf 7986913369) (lf 7986913369))) (node (node (lf 101165137297544) (lf 810743593928343587) (lf 9076861034940148318264) (lf 101165137297544)) (node (lf 12416622761) (lf 1135023662652096542) (lf 12416622761) (lf 12416622761)) (node (lf 761941) (lf 1044920335097200652) (lf 761941) (lf 761941)) (node (lf 3178773) (lf 6051207673089068548108) (lf 3178773) (lf 3178773)))) (node (node (node (lf 2483134469) (lf 3375445) (lf 1044913185855422478) (lf 2483134469)) (node (lf 7046766629) (lf 1135017068199903304) (lf 7046766629) (lf 7046766629)) (node (lf 97926681115941660810297348) (lf 8264961094718503436332) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7449927719) (lf 91269867552806) (lf 7449927719) (lf 7449927719))) (node (node (lf 9597722763) (lf 774698303698001936) (lf 82468741365782) (lf 9597722763)) (node (lf 61026049810471) (lf 7379472327789397770256) (lf 61026049810471) (lf 61026049810471)) (node (lf 100344237589254090412032012) (lf 7822320306140008218676) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 17181819112) (lf 138005219033158) (lf 17181819112) (lf 17181819112))) (node (node (lf 1204243) (lf 123156241842206) (lf 8707691956389057855526) (lf 1204243)) (node (lf 9002839869819446395028) (lf 864785690750451742) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 103367511432038389123694614) (lf 1130480481410842632) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1711436585663037532) (lf 738665111048454152) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 15101075601) (lf 1135002771931029550) (lf 1071964470836330564) (lf 15101075601)) (node (lf 2056383) (lf 7084333443002902364200) (lf 2056383) (lf 2056383)) (node (lf 6376054815) (lf 85221681184782) (lf 6376054815) (lf 6376054815)) (node (lf 3473695) (lf 747674509326467084) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1105927) (lf 3375457) (lf 6125057704176870785044) (lf 1105927)) (node (lf 128104447385737) (lf 963886879429279828) (lf 128104447385737) (lf 128104447385737)) (node (lf 98531217821732469624815622) (lf 7896161321232462676012) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638241481) (lf 882806692436803640) (lf 15638241481) (lf 15638241481))) (node (node (lf 81000834017446539126980612) (lf 900809545336029200) (lf 747687702794911780) (lf 81000834017446539126980612)) (node (lf 4362461225) (lf 7379508356586416799760) (lf 4362461225) (lf 4362461225)) (node (lf 15973728458) (lf 9298023804341949300790) (lf 15973728458) (lf 15973728458)) (node (lf 68727329169461) (lf 138004547862616) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 12147925139) (lf 900812289282998307) (lf 1098969576328855590) (lf 12147925139)) (node (lf 101717107859607) (lf 819754091852234782) (lf 101717107859607) (lf 101717107859607)) (node (lf 5973385289) (lf 85221278679048) (lf 5973385289) (lf 5973385289)) (node (lf 17249050849) (lf 828737104132898824) (lf 17249050849) (lf 17249050849))) (node (node (lf 99517413531813) (lf 1008905279020490804) (lf 127550328799302) (lf 99517413531813)) (node (lf 499757) (lf 7527091329569755938856) (lf 499757) (lf 499757)) (node (lf 827459) (lf 137998642053140) (lf 827459) (lf 827459)) (node (lf 3391789) (lf 76971183226892) (lf 3391789) (lf 3391789)))) (node (node (node (lf 11208417415) (lf 3244397) (lf 882786896194338836) (lf 11208417415)) (node (lf 15772016811) (lf 1135024766928781398) (lf 15772016811) (lf 15772016811)) (node (lf 57730333745221) (lf 8264961095818015064110) (lf 57730333745221) (lf 57730333745221)) (node (lf 13429720636300764741676) (lf 1130538758749208632) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 17043571204103) (lf 1008885487811190800) (lf 9076626836764408348708) (lf 17043571204103)) (node (lf 12148170899) (lf 7896071233846752313360) (lf 12148170899) (lf 12148170899)) (node (lf 16309199059) (lf 9298059838636526469184) (lf 16309199059) (lf 16309199059)) (node (lf 974951) (lf 1099008061853302892) (lf 974951) (lf 974951))) (node (node (lf 12282159239) (lf 864785690750451747) (lf 1044936275599605816) (lf 12282159239)) (node (lf 35737953558569) (lf 918839882200645662) (lf 35737953558569) (lf 35737953558569)) (node (lf 1827019) (lf 698139315498287116) (lf 1827019) (lf 1827019)) (node (lf 3514795) (lf 1062924286098538504) (lf 3514795) (lf 3514795))) (node (node (lf 25841275035655) (lf 900825489529700416) (lf 127550328864848) (lf 25841275035655)) (node (lf 4228309023) (lf 7822338313941447966760) (lf 4228309023) (lf 4228309023)) (node (lf 1990851) (lf 1044920335768289302) (lf 1990851) (lf 1990851)) (node (lf 3506487) (lf 9003056020057410568204) (lf 3506487) (lf 3506487)))))))
set_option maxRecDepth 524288 in
private def p41247 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x242990d10900ce44549d090f5275a43840e7864b04ae08841b09320a75b4ea488453a180ce109c393872d0122447c88e878f0f1a1924362880d10ba20bc3ec93ab21c24eb41b493a121354eb6213871724e614bc88d863d08bd4eae21381c70c8a081c22f83450a5e1c5a990d11f26424e8a9d4c06701224e9e3c793a5901a20bc98d53a3884e1904298845ea74314cc22d539fa70e023a9cec89527371e140475399901a20ba9cbc85d0fb14e562bf84cea7270a5440d5391a4424b8c439538f806e062c832538d857608129c5c5f90ddd4e2621286150a1610fa9c3c78f270b20344179220a707109c22d53818242049c80c9329059a0b149a384cd09920a9c26f83e70b8a07022a5c4271056116a2a4c5490afa152a9bfc4fd0a8d4df636286290c054dee0cb9064a6f3143421f5377a6e205e2925c42d24954dd601d808ea6e701449944177884e117c0bb9371868620aa9b7c6410a72117a9b6c87926d7023c1b9c85d0f190dc61b883b906e54da6024813526714d9e30e8666a6cb01a405b8012a6c71bbc18086f28f3b22343ce5361838e08d4102930f011d4d7e31c806f040d4d760e381410696081c9adc17926b31f5c1a1c8850f550cfe1a183b1067d4d5e2dc840726ab1d649a9d23f03654d462e385429143228465d83e1184d22861eb83d107a630ca0f8c1cd00a607c237cc4a309c11bce37c85eb0de51f86450888b0fc14d3e36d86dd1a194d3627384df018e047a9a5c62d03f14d261b4836304c9146e28d858ea68f02fc07753458d8a18a4378534381ae3fb29a0c40d06d54cfe99f9343268247fa9a1d33f230d4d06396920c90f7203443d4295912a209491041db838a00fc14a81daa67f4cfc902872b23094cfe397872923194cf63629272a67702fc08f5339817e03ca38cc7370ec91c5638a85f30e314cde0e782238ca2088a99ac40b253d4cce21685a70b521162998c8b110170eb440c880a86af0d5c997c8ad0ffb22443fe532d854e0abc13c80f0a6571c4c38883690a894ca605f80f0a64f068c078532583a209e40185323a4424c8697b8090a5f3019c97c531f869a081a98ec0230c054c6e3229221884e11728d1d1a30e561ca48cc51a3a3461cbc9105319884e01cc22f531785fa0f3298ac7210e3e4642989c1cf0c9e180a988c207261f205c3c2530d8b8a1382985c07525b54c2609881331e554c1e9838ae90db22b8a983c6db0dba2c6a982c08d0f8f1f1c981c8970f0d21de43b87e9911a1fa2980c659040a4bfe40b8872a5fb22543f252fba5c620e297cc42708ba023497bc825112a1e12453c8a7115220fa97ac48925e711bc6ac52f184ee0b3a977ce7b062a37b2976c6d91bd94bae289889f10872244421489b80261f1444a87668e7f169439f877b91361dec974c8610b991cfe2d2873e911f0f5420a477d8efa223a973c5970e7d4b96212843ca5c7225441252e1869a2f7296fc1c503b54b76212860b08f610f296dc277018a047a07cc6eb0e9d03d607a801701f14b662d6844309a14a2637386e10c0515a61f0867d0e851316432886710291306260856909891ef629e92890f794b5e2e6850f03511d462d88750a5ab0734026862b0662096c0fb52d380b2114a3b6c0130eda1daa968c5cf259f1d6c966d23d10bd4b2e30f84508f47073c1af825704411dd630681da8a3b1dd43d145198a3214742c752c98b920702963c0c5058a047a962c30507994b0e2d684d4a5834b048ad872722cd4b06397872522c14afe17e836ca41f483c8c291870e46463a907d2bf23fe1c9c90752bf8e5e1c949034801a5662002816d02d209a1c94815502d8e4e1c8c8164803910a200a95ec42d039a016c01852bb86520cd41e652b98b5a163a441c89511054ade1f281c0a56b18b402d84549043217441052b3912e1f1a3e7c6c50e2d05260a483cc8ef31de43e740c983460322958c4fd0311213e442884ea55f16a4956c4a309a14aae0f08030a54316942cc8c688f734a843dc52a98d420b523c1c7b90f064a9e42f85cea54b194411052a3839e088a950c8a910bd059e0b0816700614a7e13b82d4a53b16b4292529ba516173a94cc5a909a14a5e40f8795911a1e523d0c8850f4121fe446887ea52b1b1437752938b560fb4948c7370ea14a3e44b881c908f22a4423528d8f5e21823efc89d0fbd4a2e9228860909b219c42652898efa212a943c82110ba1f32942c3e724d94a0e3fa88910f614a0640e889710e949fe1fd8405190149f636d83dd0e8149ee13b82d0a4f3179c38952778efe228a93ac0cb0cee49b2939c64d0e2549c691e8898a4cf0f6c933526f83a2074c1e6526d84ee0aaa935c4a70b1d49a639b83ef0d3a1d4a933c5a50db61d02932d24f0829498e40887af913a1eba930c1df07d60a9292fc3d707a6315292ec42f0862163a92dc55309f6145292cc4fb0a79495e0a886d30a4d495617e925384ee0fac1e652518b4a06a2927d245102149362d28740a49718a422b486b8f8a205e44a87d08f031e0440b47698ed221ac2f247e391161f8a924c1470061491e27e8526a48b227444d5243901e490645487b8a47f22bc3e0c8670f8148f645488a6a477032c155523987d60a9a91bc5e510e622544355235914e22a4407477f8efe1ed2919c59907aa06a2918c5bb07f206ca2e9c4a5099d17462e985650ba1) (q (ReplayFast.packedGroup 6 0x71c9c6484b8a7615c4425889110a9447e061858ea233182c3198658a21304b4046445d88ba442288bc63727213cfe36286292781209632893b888bb3cfc033800508ee18dc213882508b944163288710a1c30d8438a487b8f1e21ec32c509b90f61e3a412c00508ee18dc125882d104a217444a88790f0a023c04893a72232181c32c47d18fa22254832c78501114066037935c9c3f16b4293487d8016042a402c5b925a11eae204836e89cf225c43e44e389c615fc2734005a212109c00291172032445423a8467100a3cfc88290e104c2387c03986450c9206540cd911f21364194298814106a605e43d58885105611829e1c10b0f3322543cc539d8526184425e843ca6f74bf4178535b86a614e49ad93aca0334424002911521ea406487084751e7e4dec9ce5399838e4e629bdc22f0c8a01cc299935d26f54ed635288898fb6203444453a5816a042a80cd115100b001488b847508ce3cfc7d891048f1722a440283ac88b71eac442878a800b001422d819d20314e3e0a0850d008a057280cd01900094e061f58340a64317142ec501988b6064c80c90e108b6017c84d8f3f2212191421391150a66117c41288950f0a066483280370462023a80cc45b00be01fc03e90191e7e4424093909b1e7e445429993b5006e4c8222dd10908b601e403b805f21c2191487a909b084e4f0a990d32101154d962ed9220a6431e3c406882f2705116e79f910900be116c03f90e1031643d411a9065223b00dc9e7445b9e7e43d4884805f2136116c88a8533223a4c84870511d884e4472990d3211e7d116e84d90f500be442479f91150a66091c213845aa23b08d4322911d0eed4c8603e938e88b7024422d878e8eef0d2c9d6464380de190c9ae452d81562bb2294c5290aea14b2042c0730109088603993a50125001688b80051e7e0674110476b8c921f3a083c64500e6071c21380b705724d943bb87730ed6203442e8897105e1f643cd845f041205cc0834457885a115a88ed39708bd08868848221270244742489320a7a7042c3ce8828a23b447487a5381a7024e72110c22127394f2e2c2857f0a85088687a9109084e01c411090e10c8a4f0e1a591150a66117c416885d0fb208bc9d653bfa68210341e082ce844344249c08071084e073c3258fb1044244141a293bf22294ef6301827f0d520b529c0c07121ea109c112825921c2071c322834b2702081a40ec81d112e01cc9de53bf8a661e949bd539d8322426a9ccc20505e64bf697e87d0a23b4e7488a911f0e5a19249b3911ca7031f6c406882f08be14cc88a4fb18c96096470fc49127891e96022850d028210fc0bc881b0f4722543d24005a22e00143d14e1d8696081a31dc5850a85177e2168055279500168848005044a019c1238231024e43d48709019039e192c11083610c76447a042d3a3272e024a002d109010a1814041812d1f62001487a93d321c2073c32582571c39001609080852212049c80c812d1f62445430280830e4e447c324800521c2073c2ef8e1d843e199c24a80552701177e325911500ce181470f8e1d0cca4e64882803b0c2a177c047512189461392049c1c7012510f6334867e810b10f404293bea23705040bc40858c96073c21e822504420214123812721ea40641b0911f221218ee32581cf044a087c166911b0c760ac489093d5223220b433493c2887b10f4884539d8e4e44529c7c127203110f6033843d223e4f5c870936f21364e3c9ce536f884e0d4c9b793ad272f4e5c416539d887a447c033939d27a94f5e21e911f00ce0484093812d20323ec49ea8825112a1e149eb8033007644149c0933aa7af019c04753d58c8248829e5c4cd08a94e9e0968fb1007600dc8829065099a4f2a21ed1210879152e26584c90b1d10f6884843d21c2019488a93a700ca152c87a8199011e00dc832454b80ca152a9e8c5c70b1d001600293d08a97023c002c0050a964e3c84d454b80ca0d2c29981790f5622142a553d3a7a200dc9da53a5a74a1f6a9e8c065279f4c6c9ced39d104910f688481cf223219242138067087a087c110834506d2426c9e7808f000a445429981790f562214415845f0c7a049c88d82cd20314f3e158878f101a22240939019059a446c334863d0d494f3631e9220a797014409081272652406221ec067084e048470f8e1d024e04b480c8fb1017e445433086652732441401d808f0f0e225c40e843d087e12bc2869065275701440785399817e073c216805508aa115c01884cb099214049d5445ba732116a9d5c58f0b8e4cec1058714a70b4e143ed5321a20a184489091188f1b019c9d1436586ca0d9c1e647178bb64be22efd11d0d8a177c2ed878f0f1a203442e882f0fb2117c9d5852f0a661c5c87047a3a22e1e8c99053c9839e08829e3c78701154f1630f8666a7871a9442e88868f47442412387a321e94f0629083330de91e8e11287a3277f08c487053bd904e4c6a9ddc067274e022a3d1c067084e073c32587a30442426c1a28361223e4dbc29c88251056225444287850f56022c0028178a63f071c03280938c864c7a048c0910002024a9dcc36104414ede36287470ddd448635b91208e2f1c5c1b4909aa76b066483253b38f5e1eea9d8c27f07994c0e981881ca75f1b143885321a642445a9d6c1c70c8a081a9d0c64b0f454c460e3834b2622) (ReplayFast.packedGroup 6 0x30c078506398f205cc648488b8a1a4ffa321c005112e04240248005032e0674445861f08ae190c22a505b84b201e4059485b8c924eba321c5ad000a222ca088191281e138c9ad85271f625064a0a885b08da4f0483190df0c86444a42dd0672252216c8854f91839e193c9e480310606053a454c8a921f208cc86d4e1d8f3a1dba084c1090322001444b8e1d1f224054804901b0972405c2998d17032e40142868d1d0b5a3e7e292858509a138760cb8e1d000a042444b819109c622149ad8525255a3e7c88591071f664274833842700da010409280b70972050451194209f3f06740cb8f9f00d2416c2998d17280241b484bc12b161141b6299938310560d0c0cb80ab03722fe467d837f22361ad4836505ba2063ebc9ae90629f3f3e7c84b905b26bb12e42868d149c3b00140c88109112e501c03484e302563874885910722463ecc020937d0c6e4e4a70ec897280e509c2998b09015602540dd8e1d0c9e4d72a03cf9f213e426484b863700da01049c9937ca78314cc29a911297bb20f440f452d869608dc2968bdc82130424027901b11ba504c80e4fb58c8a08bc80c48dd833a1cbc8094109809e504c0278197021222149ad85c50df2115422986290a4d04260cb94070322001427194271c3a01e4327942300da109c09588dd16122c2c084853322463ecc8338637016e050401e93dd24410426036909f0212445270ec19d032e3ed409280b71c3a02aca14909321ca438c86d8249278150a6036931b10521e7415c810a9f6b3e7c7da8fab1f323eb47d99359846e0d2c29993589c3b2c245858e1d212614cc8714e1d80da4c6c41787db021214cc87b8e1d22450426414879d00da3e7c84e80b70a624d5c0845427833a5096886910b0e5e43caa11c0ab26b950863b7883d09e9507e05b876ca83b43dc891823721c5506e290924aa8335044a02846d282f08bc8715407a80e013ca09c61f08aa504c22b54158c8e4eba42dd0e30282216aa09c5ad09c6128c35884d4a82343cc23690f6a81f42742369098a81b129c064540b9c32386c2c7540987820dd2a03c88b00091dce0e388d5040e1dcc3ec5365a6ca4b92a02d0df045e43caa01d28127ed4bfe97f93f6a80343c425c8faca7ff4fdc305804510ea4ff6947843ea7f712bc27a53f980d60ae431c8204a7ef182c32c53f5a6364fce9cb93aca7cf0a2418787eca6fb12e496e5379a7e2406c98a90e2a6df01b498a52d7a5ae4c6a9b0c62508a94d6e2be858509c14cae206836ca62b4c6c32282b925ad222e445910b08de448a988c06d26034c6c32282b9045e4b5e41787db040922a6124822f21c92276327821e912f225c8858465220d225e23c846d220522162b98884912b171437c48918f42004a446c6692769222e242846d221922162bb84e090e3166496b41078246041a437c651265505de038817690db01949b04867846a4c42432c6392601217630393e690b701cc9ad4859885a4df242bc07326dd1dde039877690a71c7498a4775838a1dd207cc73701f107660e281d883bb07140ee4439884a10e221dc4250875110621284408413071c1044203838e080a22fc42708bd08160e3820488c3109c230481988fe4de23e1c8190f851ede40c87b6900f219c403480d90ce21923c7c80d0f1d1fbe42e87ee8ee721743b9482d90ba20b23cbc85d0f2d20de44588368feb22443fa47f1913a1fc23f6c89d0fd9202645488088ff322a43fc4771910a1dc213ac88d04e920f6446883c8fbb225c3ee4793912e1e4a250c89509411d9e44a87668bcb21c42f2485190de179241ac86d0bc915c642d85709067215c2b8480990a215c2403c8590ae11fc64298570894320cc25047ef906a12821d6c80907591fb640383ac85f71fc417d47dd8fda0bea3b8c7ef05f509d63ee827480271dc4009476f8ede004a3b3c76700251dce3b98012a79b01b49e653ad80e64eb23c6c4750f194d2e0e6934a83b7184c0ed531b80e64c6a3a8c7370ea14b4e21692d2a59710b496552c780fa4b1a0a7c1a1029d1b4639c86d085070744141421f839e087a10ec1cf043907e60e681f883ef07340fb41f3839a07ca0fac1cd03e9086e0e7821a88a710b42294459885a116233ac73b0ce91d3e39b874e8e9b1cdc3a6474b8e6e1d2a184c1d306111d4e39b8752a49b0f8c9264455885a1152228c42d08a14a9603f92a4a74301fc9d052b5885a4ad2934c5b124d14fc6036807320214fbe1e083bb06d94fb601885f5043d0abe27e854285530aa41d982aea7d715dc272535f8d5e1aea0bac10302e94d6603781c722364d649af5379808a4de2980c2332601177e31285dea4ab103492a47b58f6a0eb44338808a7d301e412a88248fb720343ed53e78492196270ec2371c394f962ba8542a7c7128c26a53e18c9a1c42980c1c705764c029efd2ff0cb14e1631b9384800b00140ce845ca54b073c1b492a4a7234e4432c53dd8eda209a9edc5850a994f660e783610ca208729ebc4a309bd20960e78824908322744205379884a182c9bc53c18a662fe2968c42725a1147e013816a8a37147c28d443f884a10fa103c1c7040d38760e386391c394ee61f683cca76f18dc9c3422380fe073c1b48222a74f188c9db51158c6e488287ac6c50e25001600291150e5e43d29c6c11b00614d760e786af043d4b46299845e90ab))) (q (ReplayFast.packedGroup 6 0x487c03a852d0166118c3d0916b00de47ec299864508be209c417928f0fb62f748cf819b211e4cec1588205044e4fe4898922725aa1244916910723b11e868fd80750a5a4014915810720060124059846321aa487c7828f0300e214cc31e845f104e4a3c3d0922709224fc48ec91310c32011c97284af26511e8632a86ba8a5b487c810822521aa1cbc913922f04b245ac037834b0a5a1f6441686b5245618fc90991fb0ee714cc236845e8a5b4eb48fd4107a1aa487c0839055280650743b987a104b6094412f919f22d60dc4913852d090a484a3d0c773283a08940659131055200fc1478abf280a4764810804f032e0ddc898908f02820c5455c81d9067e1f2c31487a108ae14240ae52878c324b7c943843ea83b01d406580b3009e01348ec913105520a3ca028baf04764082a02c4792425500e8fd921f21aa02c43b985330a922ac4a0193f9244d500e065849123b2484c26984b916214fe6124823f233e44c496a93d38e5248b23b9c1312425041e3b990d5243e065c8478141007a065c8479021013a02c40538463024602dc0348f051e064f4c898872f244e4fc48fd810722d54fc6325862127bb4f2410f81f724aa07d29d2c62d03ed1dce3b993a4a6bb0eec1554773833a00f486a8141024602dc034921f233e4f4c898804d0ee602cc03c91fb22d608bc9ae4773a33e4354112825104be45ac1b89227069618e43b953d3807a032c0ea81c504760a3c18a82a91186226e44d81d8a78318b40fa53bf828202dc01e842727ba4b429c7c045084a0504448938e903b143440e843ea74b065c847535d8c8a06740c88197233e4354872908ea5ff064486a5129a43e0674850c72f233d41a631c92fea04306748cf44d98c7208e410244d389a615dc26c501f8c8a01cc15d92d6a03b0114a0e501b8d2a1aea80bd2ad094615cc26f50158c6e11bc910882925c620f4439935ca0270b34804c64f25454016166889c8f4b4284299912882eb500c9be4109a0d2405c83481750212118c058901b0f4a407c31e8191201201c429992d110560d0c03c8197033a4014809911b068a0d3c9e4865120411e9680d80b1084e01e4231864f27920d140cb8191200a4024038853322360d0c41592d10bb618dc3d2901d09224052968c07125a14de642f85cca0d305d4834825900f2192c46e821e9f2301b49c188f910524d6c3ce93a51f214d962048422a6b3010425c9296a62317343f88860a52f13d441d8839251e4b8c9b25069800a04ac834509f80da4f3415e93d2a0d34a5c8919427021201b40ba84e30c9e01e423180b1032e06449e49069213e0d14299940127054a5e084849309c6509c0ba864f00da04242318637244220a43ce804f085a01e405881970322087c158810b016a4d6c7c8511185fa0ce287bc651043d43ce455875aa1e309fc301410f8afa1614272410d821e001c08650df829e00c286ed2e3277d42662c1858d09c1419e15e86a48a43148422c50638ce603041415061a78242620bac175203605d40c890092022042480b864527e2118c299845f105e1f6c9fc8bdd845e1dda104c4f517ba4df20bbc611016e010414980df252e4b920bad1110212118c00280ad033a06440cb90670922437c831817520be438c86e812b0a1a14cca1441758212118c0c890df033a001483184272222065c8338491015a191498d820926de209c414882b105e20f41a187db02ea14cc8308177285541861179060a1bf04240ce8463280a43cc86f5067815a118c454942526b24de4299812b1561082698890f082eb01ac0e3819d0322065c87b909d20ce0d2c0a08045041205d43b6542b800a13dc2ab855d28532c5c442935b0a4905de322842700d6071c0a080450eda03f40bb5423896e4b72a10cbdd09e95076286843aa833128c2675417910a4c82a0ac62508b14fe60ce9012a22720243d6511181620422879c06b21e64c5488550f3a6de43cc396872722224fe488954138b4e14929fcd41109c5444e035931522254bfe97f93f8a8231b149f0540f90e6501e971931aa77f21cc9fb53af82c6053a9bec04126f94e4e30a843ea6e3081c9cb845ea6bb13d432c84af27254c0615c82049c3b38740855097809e424e30f845491bb1abc27146438c92199a084c643021201240c888dd2126402480d90170a6601c40cb813b033a401482d901320220d2c322911b26e2117a849c8dd0c8604240248191000a04ec0ce905b2126418c9809097282e43da980d09726f1441e0229388a1270014879909921be0d2c09582b915da4efc568506380da4254980909291bb418c80e88dd2035418e83180790c8604240248191000a04ec0ce80b3044a5094036935d212e448c31b812b244220a4971883d10e613d49fb8659095e441c9c9c60508a9425e2999096a6bb42749ae9094a25314e489450a1a13a14c48505063833a418a9acd09300d6426484f82332629418e32181090322065c09d906320124014809901d2022406c9ac9016a1cb14cc80c506389c6418c84a90f320c243dc86d86450a660504584817702021abc6485063a72601a49d790df21ca417c87185330c6e05049c18b0910560d0c88d834502ee04043579062a75f01a41a593af283a08dc8869069263614cca00c82b0686446a9d7c34b27ea4434397910aa72742749aec72f213d440e1a593f4a0db) (q (ReplayFast.packedGroup 6 0x404a9cdd4530132023c7c5539381323e2c91391fb08ee18dc03380392725447601c812d260a4c8a40ec60d0cb10bce40e80991f160bcc898803900164154802916b00ca514c9cd911d23f54e4ea29939ea23b447440ec099103a3e2a179c0991f160bcc40ed42523f50bce8fd80991f160bcc847803700164154802916b00ca514c9e7430d8a224e4a179c81d244e002c18680991f164154802916b00ca514c02b82f328aa051c88e878527fa023a9b8c52f068a4dc288ec00b20aa40149fd481da23a423ca21881ca23b002c82a900522d602647c5806528a6447295dc017018a4aec0fb53fd807600d48ec9003017e4af2186d05500f647ec04c8f8b061a489c23b9455001640148b593fd01323e2c23b945300ca0cbc88e908ea7fb02647c5905523f60c349138477002a002c802916b00ca514c0fb86050c5a18ac8ec8497245a00ec5e8808f0f0e1b749fe545580164154802916b21aa514c881919e861b002c82a900522d647ec322807b21aa02647c580650c8e1884186919f0cce118c909813310cd0c3682a807b21aa002c802916b23f602647c5806528a6484c099830ca8a741540058225200a514c8b5500580fa4012a29c09904623e2aa28c78f0121513e18a81d8a72318b49c8544d80ae0bcaa25c25303ed51261e686c90611511e316805b27b9511603f835f2791510e02b862b066e07daa20c05508a54c8e30693f8a45f18b402d8458a0ab41540059323244e1ad4917430d81323e2c238830d011a1e1497193830a66487a991c0991f16049c12580991f1601848fd84770c6e4c8aa1fc811082950f631b84770072183443d543985060f32339c673050550b60c5836ea84f17e42f486f4a83b1834319902127f14fc60968090a723016c22b487b90f60232005c00b0d7548ae43c8373012141963059390801702647c5800b0266484a005d1fb284e48ac8fd941d0016407c8b5400ba0ca476491591fb0c7a02647c5800b283a3c14781807d27e244c401c92f8a7e3016c42a53c380b2506a832d22b23f618f404c8f8b283a00ec97c4833906e20ca42ac25327e11f7e25780f68bbb18fc42a40bb826e4d1a005d22b20aa002c97180bb23f5104e41e87888017002c8cf830d01323e2c0938061283a4192186c0991f1600cc01c80372262423c179c25d0c42043619781f6801702647c58127283a48ac0058003243e04343c28091090e484a086c0991f16049c15e8061278502eea1393cc801b0c5ca1c400ba456507415e80991f16049ca168061287a1e1c3c287890fd21e64086810b001a002c05d92b305e20bcc1e984130b821d6445588af0fbe1fb43e08297061a06cc0ee83470bba1f72a16c0991f16049c91582bd00c2507401a80b7285a50f604c80891f1550ee30c92e4a873185c0ee543788d64882a1ac63d006a04bc97c543382d20cf2a18c4a50ce950ae17e836ea85302349878204a83b02647c5941d2856489ca1994312006014ca14543388c6089404c8f8b046208f48b591310c9618843335431a856489c01980991f1608c4123823d025a45ac8cf91312742016c86a91d900c6022c3c4883d242602647c5812d097213d2a17c82d244150b69e18784a85702641258f8aa81f503c910541d81323e2ca0e9429847a44c2a13c0991f1650962389212a83b02647c59425233e5074118916aa84b02641238f8aa83b48ac909822501323e2c7828f030266092c913862127e207dc02f807d065e47ec82a908f08e200dc9e6940fa5ee022aa02c46f0cb1500e97292810cb14feea03916aa7f300fc14792dea7a7011418a81dca7a314bc23052ff80de0d2c10351298c5607da883c2fd081a0dba850c5730a8d427e1f5926c913705a4923410782fa053a04cc89b2262041c90f91fb213e489c23990a101320894128912922d5428609d810681334bfc44d9131009a42840fb83eb0131428684f889b226218ac8504099a5fe49b4155921f23f6427c91384730132226c898804d020e4f4c8b593d1220d4f4e1dd83c100f2086c10f839306de17d40bd9324a7a308cc15c8bc0a13f47ec90f909f08da484a84fc107220e226c898825f0c4202648fd8107024204ec80180b7213e48ac3238666a5ff02648fd889b226201340838121243e04e409d90552426400c036846d25fe489c12f936f8c4207d297fc63724424d6441491d9107a4fec95a50a1a44e20769e9921e813347ec8508107015e0264231889b226201347828f0309264fc4310916b03ee20748cf822f22534dbc883481da1424764231889b2262487c96a832f245a423c30a80451039441e09c9054a14312448949226a0434acc43a86589137041c09c889b25fd253e27e93d09137041c09d905500d207140ea810720060aa401f828f016e065c8478141015606748cf823b062a253c44d4f918b5a4f8a3e5c0730c8a21523d0c50d087d14b6a078658820f06448fd90d50a5a415408390030092487c2a487cb0f4245ac03c905b0166489c12a90a08f4301a43228f91105e1f6c3d04f918ee6484a3e5d0d50a66415403484631f22489c31b845f105e1f6c3e5916b04664c023e5d2131f22118c86a853320aa04ac35d86ab01621f2a7c8c46321aa14cc82a8069242604ac9c1882f09c61f6c32387a122d609643e5c07909c6087c0cb82b11f211e865ee90208a5b041c801804921aa) (ReplayFast.packedGroup 6 0x68c0e692bd00623644a8f846512ce28a43578665023e02bc24b55278bda00c2a92c3f90829548e0d081a31312262c018551faa3e12ec25b8d90aa3f366425e8e88aa3b5474113823d1a95547670682311a8d50be1da83c7055654640d081a31c9e50bc01881cd1c4e089ca8e8e951d6219146d181cd1c4e0a3c4a6803f0bde547c4c4845501aa118c46092f9015e359aa8fc58d0af61352a8ec3b5078e0aac0e68e271b460a3c2c6857b0866135ca8d8988a85f0ed41e382ab2a32368c2c6857b085a135c74a942f2a3a389aa17ce4f1d6219142168e95008217b40fa8225285e3bac12f8d67025a11ac97c542f844a393c75880730c8a10b474a84690c1650bc3228879280a3b32a8cc58d034215ec0d181cf006210b42f684d72a32368c74a8eb10082547c71381f5044a09441298d671dd604b424195218c6e4be2a8fc42d1d2a5476147898b2a3712e476655198af6163421684d72a365462810c23f20421dd2a8dc57b0b1a10b426b82911316546c6c884b71b31546e216951aaa3317b421695190526262ca8dc4bd09763a22a8ccd911b2a361430881f5044a09441298d3d1b3e00ec24180670c6e4db432c551785223612a8ac21104d503e62d783ed01f107ce19881f2aa2703740d5551184160e64135550f82d20e7c0cf41e98cca099c0e6803103d2180a341c6830d1a180aa86c6250c46148aa85c59724ca1d0aa84c1d1039e0b3a2e9c6910b6213f422194e70a46174c94455078b7216643f8550589fa1492a81c337299d540613e82d4a9ff10b421784cea9fb1a2c3408602a9f71b8c3748602a9f316e48cf92cd0b9953de2f985e70de953d634884d6a9e7082c9a0826b07821ad416854f18b3253628cfc401233d53be2cc94d929db4a342e654eb8b325364a74d28d0b9d539e32d8492a9cb16142bf8546a9c706d4a70c7b90b99537e91e9241080e52bc0da86a101f613a29edc5c727b613a2a6ec4fd29b7171c9a885450df605b49ab54d987be034c0d554d7a3763df423591dea9ab082c16954d3822e138aa68d3630671533e31581f8a99b083413142d78732084413142d385ae0eec16954cb8232532635782d4a98f1a4426754c58416530e9f782d0a9831e042b8453d8e0214f2a5fc6db0dba3482a5ec6a103f6102c16854bb8ca20872a5cc59724f952de282814ea96b0fa494854b38aea151aa58c07d043552be20385c10eb552b60af8165006152ae1ec81d707120c8aa54c4ab0191529e31381f4a8bf0544a2f54a586661bc2998c70305f24cc43ac52a981f64aa2a51c62703e5528617c837d063d527e0f9862b0c4e1d4a8cfc5b9233d15a62d08568a93b0834018549b8d5e0464272453d89f6154c29e54998956044c0645497842a4d02911c6f32445525634794938d0a180aa36c5bd28d952461fd8758a91f2294913548d87ba1b7c3a0548b83be0bfc19c48a789f6154c3808515114e1d62898c5bf080e1c048989226a8df0fbca37548781ce521aa44c1df0671521e0708030a90b0bf419e54838afe1352a40c62508ad51fe37d816d06e151f62e091d8a8f7161426a547983f60d52a37c5ab28dd51de3148454a8eb193c10e54738a02053a422c7b7108951c63c08892a8df1d7ca2c546d8e021d62a35c2ab28d30a94a33c62703ed51961f185a50cee1d0aa31c1df0675518627e8544a65f1c0c17c81fd0eb24cbc1aa545f8da60cf2a2ec1fd06a9516e03e8030a8b31a4c94852e7a3b21b64455924525cd515e34a80eb05555156202840716a5514e2ab85d0a84b101c3ac941ba47e06d29fec0cb0cee0aaa9fdc8ab248a49f29e7c56b0a254ee61a092f787820a9a924c3bb054d48b62ce86d90e81489e36c924ca43f49c43a05213900e22ba2a8c4350aa2473a8fdc70b0eb14766200919f8e061d6286ad0d5097d45ae1ec859b01ba06b60ad81aca26349c43ac50d5906e1eca426c84d115d06de20381b70eb2423e0b686fb06dd3ede10582ce9e4f037433e8f271f6e09047e450558c4207ca801c06508ea191404792f708bd3e2e30c93f89e0b1884264c04d03e90bce11d93f8829701440b5409980f64922005d0d50296415400580991f163c1478184dd09b60bcc0198039007600dc89891d9211e188428d845685e70bcc8fd80991f16484c23884c928a64f3a179d05521aa47ec04c8f8b242611c4264814b05e6514c3c38785251e4acc971931b244245ac2ed825304ae44c48cf93f90072003496f81dd200648b41428315017e423c028941b23b21f7e3ef92e4a1ab13240a582f328a6415404c8f8b08c6489c21691fb243e4ee43c3878525664b8c98d9221270645ac2ed8533039e01f4129825721aa44c48cf93f9007207748018315017e0154924908ea79f04cc04653b9a426118ca2980991f164e6e0998090a72701ec0a392bca70f1bd437782fd2771489e04c8f8b23b200ec0a582f308c61324a299055242647ec099808d25f21e1c2ed8645251e4acc972916b095e12e41298257200644c48cf80bf25be4f4c142908f00a203da265d3f9025a4c12264c09909923e2a0a5c0991f16052c264c06723f5052e8fd80991f16489c019803b23b200dc8478035200606649c9913105e6415400580991e0a3c0c135807d017e10b40e680310296058491784cb099213742c7522781323e2c91384770c6e4e1c9cd539f80fa)))) (q (q (ReplayFast.packedGroup 6 0x63e00381a10346063c2f88d3d1aa61f2695e8d47047e50743b5cd6b0d6635da2f8c0070e5e1ca439185f10346068495e824b0ed636c43e48e328ed7068c0d092bd04961acc3b58d8501224fc443d4d858c6616342c1857b0b120dcc43c86590c1a3614002943528151dae1258da70f9238aa2f8c57b0b12397c74c8ea10be23a720c7c00708661cbc39487230ed6092c0c7476b8af616246a78d6f1aee35cc2f8c623274e1b143a394a50a49063e003872f0be2063c947887527ee001c39785f1031e4a3c43a91190e461ca4219857b0b1218dc31c876b0a46160c2c48ebd1c7e1b14437476b800e3774359876a8be300ec39187290c161e1c947843f0a1250bc31b85f09bbb3c3478893a71e112066033845e8ed74fc46d8418f849600ec40c818f1b1a4df4733418fa7e235fc0c7808f00c6360a2fcc66f262517c675e8ec1274e3ae22f2c0670482023a0f4c235011d07662f8869e815f208c3c793f081471de42f24007815e0ed41e382ab0b1a15ec0038da303b2135c74a85f91ace01340f4876b01463b3409884b915811dae7588ecd097211946274617957e035462745f9800e0ed41e382ab015e076474a8da30066006c00e812d0ed6389c02b85f91dd63ac4241824b2a4117e674a876b1c4e37742fc86169bbb18842c683c7077a089411882471c9e39cc325821f2a76180c33a90052779185e30b8787251e379c74a8edd2a3640723b5c23d1f161f341b993f10bf311f476641d99b4600cc02d804f00b207a47138d671bce08f40ec85f90c2f185c76e408980c6022230bd3f1090e3b322fccda3047a1e1c3c292b325c64b7c991944f0bb6185c7758e731dfe3b74758806708ea1e345d7845f1e060e64297876a83b3013c6b3812d00b6389c11e80330896112405487870f0a4acc97192df03b2185c1858eff1d623b743c686f50d8a3c0a054c4630121001e05783b5078e0aac2c6857b052a001c2fc82931d02013c26b8ddd014602a46f08e892a3e04c45604de1852612f45608bb105c21abc60d4ddd8b1215ec027804b0a4a163426b804d0bf20a4ca9584bd189e315ca978de108f23772a97c3b50786056c615819d067154ae02782931d12547c098952a9d030ed41e382ab015e0a540038e810bf154a605b812301bd3a066af8293076a0f1c155858d0af613546ad84bb02622b047409529086635ec24e55299aa6112462b81bb0aba316a740cc4f08da355a6bdc6b51aed17e62c6857b1a7a013c026804b09ae07a4a8f8d7f1b2215ec2c48d9d0a4a143462b4007800e36540038295015e00cca948d7b024e07cc6cf86470bf23a042388d989d0300cc0938067011a1e1c94792b32a5e36143098e80aa5f00cc0d081a3257a54ca2fccd9f015e006c00e83b5078e0aac1de8225046208f41238d891b0a54f410f86210bf24ef2a94c03310f607cc6cf8d9908e254a41128231200a3622a94c067011a4be43c385db0c8a4acc6c4900504a63a060f492df1b0921ee0998d9883e7019c303824b08ee18dc43d400783e63a040f9858d0af6135400380af076a0f1c1558ea50526020ca978c4f2a52125aa97c4891d5954a602d8e191d5a08f43e4d3230f9a0dcc9f841f38b1a15ec26a8007025a0a4c04180af076a0f1c15581f30f9211c49fcc49b189d39562dd840729c51f2603380830342068c764824b287a11dc0028c4f257a125a0f9c067025a12eca8f8ec900b6092ca1e8004800f04b4057803303e6184c11e93f90f9a0dcc72a823d0c264fe43e683730f921e5409682930066022400380df1d0312ec7524e5580ce0222708ce111d4a121c7544e1188e211d476241f3852a0a4c05783b5078e0aac2c681a10af6068c0f99541257a079412e84d72a3e30ac1da83bd0d6a108c62283871d0107ce70882952a820a4c14a80af076a0f1c155858d034215ec2c481a3257a015c31084d72a5e54a40f9852b2a8608c471d8dd11caa12f42888c56aa87547c5d85529852638dc72f82312a5154be14982472a8538461498295076a0f1c155858d034215ec0d18e11048e54bcaa092bd09ae550e5d886b5097a3a82aa0c6b51c6554be70880af04a6091c096952f0f1220f40028e19097611c427a4e11aa82094c12b8e10aa830a54323812d052602bc1da83c70556087caa186a92a8105de25e8176aa87401404183b5078e0aac2c6857b09aa04f400284bb158155068028647003a06840d192bd0c424c4ca9d8db91cbe12f40bb953f88c6199aa9dc3c30b122094a9d553d878616246c28d9f1b1a188432588252a792206440882125c954f6301953b83e61b42a9cc1311ab554de95987e6aa6b04cc0968d98aa673644308951f25c954c62dd94e2aa5f04b4019858d0b0615ec2c4808900ce502aa96c063223554ae04f8ac0aa5312f45d8552385e24bf4102551989123a229dad3b50409545e033808d285f426c9fb40af815e0a562c6858309bd07a60f495171b4507a614782931c4d02be84c942f076a0f1c15595190b1a15ec26a80af044a07a46c48227046636149b78d9e83d306840d182932a46547c25d92bd1c86089c00240af8342068c05782932a46547c25d842d257a390c7528031000a191403985ef03b611543e28463052902be0d081a32a52361414895232a3e10b401886010bde17dc2fe894d08aa1abc0f480af023d54a66ca8d990342) (q (ReplayFast.packedGroup 6 0x16342c1807b09d11a1635b8d77087608946b3852d0d0a192c72d46859aee08946b38063002a4dbc30d81f7004a07341e185890d0a0cc46db4685878616246bb82251ace018c00a936f0c36009421d81cd0d0a180c3689443033d36de36894929acf014c6b34d77887635dc11e8df890fb21f40bc4d678c4e0a840fa443b8322065c6b38da3033a08946dc843b092236dc03c8df500f204a60d1806302524c9a6dbc5830b1215146e9822f0b1215ec29281a1034637447238e3f1b9638ea21dc225033a368c6dc8583077a0f0c2c48f0920b602cc1b580750a8a374c1178e471c7e14cc6db861b044a0f1c1da83bd07860b3c11d8e0d03ee07d419e82a10da636745798ad7069e0af421d4dd3845e37c26dccdd31b72416c03c8df58276018a6dcce371e1236e26e9ce6b1ba637d40d085830af616240d184910a4a397c2a28e631b9714342998a6314be02740184db99bea01bc0e38e6b1ba6160c2c480b300ea36e42a28e630a6619146e585df1cce363423693be9b9739ac6e9857b0b12149472f850d08ce34726b3cd671b47005402480629acf368c0ce8e6f044a359c1178e4a9b4706741128d67049208cc71b4d67839e01e480e8063027604be24980b282531a540774007800e3b32006c3c7076a068c07880f500a60a9a003c00d000e368c09783c7076a0a9c09d8e94801b3b746e58d6700c204a40978e27007208f4770808d1c9e1e1c3c28e7325664b8c0068eff1d624be49e693830c823bec29794111e05393e758812f1c4e00e411e8edd1b9604a4030808d0f0a4b8c98a92f92706393c320852f21c23c0a9e3c2a71d294ea630c8047260b4c1496f4edd825e001c6d183c7076a0a9c09b8e958b1a15ec0d180f501de0154267412f800e368c2c681a10af6068c029812f1c9e3b749d492bd1d2a133c9938eb10242426409a8d6700764eea9d4c58d0b06138403a8d67025e393c7588edd026608c49d4532381f6138276eceb108da3b72097c58d0b0604bc03e84e09f6b0934048412f8b1a160c27080071b46068c029857b0b1a068495e84cf026e4c9a003c0cb1f6a372c99193c7000e359c118812ea78f393c03e8062a647001c7708d66825f001c6b38065006a04bc991808c800f3ed46e580cb000d4dee1978526a6471e14971931b1d613b862438edc9d6b17040da400780ea001a701c607047219626bdcd7b0529371675a8e031ca6371477050038b4a0f8c3a14e5b8462396a703c1730e16381a708d243082935ee6bd86b30b0615ec2ec81c100c6025409e4d7b9b3a018c358807500fa14b46d9849b1c2235ec5554db38462092c7254d7b80c635be04a8d3c9ad70e742114d45aa6e0bc269ec11702792166048909b10b91fa623894348a5b3674031805f002a0f1c1da8d3d1f6a350403e852d0fd20aac6b382931af6352c1e383bd1ad60b4415d9323044a1f223f4cd770a591f2615d937b0bb914b60318fb51a82355c03e8d4b0c8a01ec6a28d3d1b3a008c6b182330f920aec6b58d5b08de215c0ba8d731aa619343f4866f10b235bc304852c8fd3355c6b18d5b08de34f42c683c7076a15ec1558d6709aa0a4c25d93f88f93350403e8d631b6609ac6a08db300fa352c119805f1aae191410287d50fd2400c6b387d325661f246a38627002a4f1c142839f03f14f1e6a0807d1a9608cc02f8d570c8a548a6d9c07d1a9608cc02f8d570c8a08143ea87e92006359c00a8db305e14ef61b5822f06962ef2448c89102b94c8e9b7951d174d400e14982f09f6b03ec84c4db3850a0a3ca538d469b3b36746d995351a79371629990029b6b00dc0cc8d7e9b67367409695389b3b018c03b807900ea36d46ce8dc50a6606740cb9323024636e46db8fb51b654c8e6c68d891f6a35fa6e2cd95024636fa6dacd83024636d26cecd9d02463712987c63727ed4c0e1478004a23b371c15c8e4aa02716342c19012a03b06840d1842d009e00c2809c6b109c93e2e58280dd157d3c4655680dd15413c3635782d080c716342c184e100c6068c2c685830272047c35784de9e1316342c1813909c13bae357811e9d430e7c1314717811a1e1c947871725c910ee3588f0910b63c32031c00700c610ec2c685831d3b1ac426f443b8b1a06842bd81a31b3e358c7648ead006a54d4238842700ce3a8474e828f1c46073495e84d1092e3a445118a29019e00c402b8de3278e4a3c3b6815508753a766cf8d631d923ab4a9a8ea100ce11c401a858d034215ec0d18e9d1c46073495e84d1092e3a446278a290062015c0f58de3197a056c045930308753a760338471006a3a72750c06708e200d40d081a309723a4495e8e231d3b08f438b84ca9d031bec719c5c1284938ae0c1819e9bf31adc7194d778d6e35da6f3c08d261e17723e8c0650fa217722f8c2471cdd0d7e01a803b1b21063e31e92f8815f02bc2419518815f356c23d8d5280c7018c0578d5b090a357a057c48b09123b12031c5f10496063ca9a8d9d006a02bca90824b0caa16342c1857b0b12502c88e941d00ca01840318eb51c7e36fc6fc900520260d7c1364de19d0a21ec70a40af806a54d412581a103464af40578dddaa423a12057c035015e3a9431b9516815f02bc9be487b80ce50f22f8c5f11aa634f443d8d5a9b0b01cc432487ba6fa12e409894208f9308fc99145f19a7a001c0d081a30f91) (ReplayFast.packedGroup 6 0x1dca43dc24510f5390e02392868f4301143d04e3f80d64c0217dc1cb05f51dc60e587708fbb072c3ee4275839209d23f7c4290fdd128621484a09bc30f7c6f04dd18b8237426e2c4011b8938ee2e291209c6f17146d44d7787c635da713c5a927c5388e023943a9c331674a46430d808a0c3270ac621289538368d1871d0e4a1c8c8cb48658c4e2192290c6290a4137fe02d93c09bf3097c7824df58922425a6f8c05b2695379e2039241247a17046e881b31bc71bec0b685469bc3168ca894ddd8b46105493195129bb7170444c9241247a375e0da8dd3857a52ba6e8c4070eb1372e1f185a50f5e49140d4945f2499371e10593409b8b16f48fd4dc38b3e53626dfc5c1248248f40d9834f0eb1222e2d1888a9b6f16e42e64db585fe360a6d9c3390d6e36126d6c5b70b3217326d4c5a90bb11ef63de81b29b4f0eec6d1c3af054d224605b803d1121367e25185b10d3a13526cac5cd259a1d626c6c54f24b136262068fb69b0b0f041d881df054d360e16882d5017e516a6bfc3eb25ee0cea6bdc3d7245935de2d281aa9abf1a541554d5b8a6240326abc0d519ed354e0d58d4b8f6e22943a14d478d3a1d426a0c7830369222e06a81aa90cb014c15081f88fbf188c2fc435b826e4dca1acc35b07520d62290c0590a4114b62d684a3129d1366968939725fd0a5603c8651288d04a60d081a309b1022e9ef820480bf01ec0c4400780be001c14a901280bf04a402f8d5b052a35046af852d0116001c6b184851aae126c03686370bbe488486e8d528ed711fc44542cd8c1611fc432429580be04a414a8d571abe01f46a5808b000e356c236901f0ed50a5602f81291abe14b404587df26760ac46ad82951a96355c236835e852b1f7c16682948fbf017c09481370a591e6e1d08262887710ec7548ea508f23a1221dc43b1d1a11b4744443b88ce119476241299e12001c6d18129013a022c3cd80631b3a0ef403c83c700ea0b3c6a387df223a10ec04d8aaa887710ec23784851d51351e04d8aa28fbf1e6c03180070d621f7a433c19d04c91e6e6d1879a90af06442a3479b8f36001a1afc07306bd20a6023861925bd1f7e2c6858300ea13a23cdc1a301de1e1e34a80f080bf001c2c685831d3a017a166c1a3059a01f408f4717804a4c72342c0af26d61f321afc64525ad02be30c93d280bf020c003835f00be118c2ef80af00be0d7c00384630bbe3a4423e8ec889b30734029803080bf017c1af8d771d2200ec045800703463ab403386851c460a8402980f709b212bc38b468580ce35dc748868500a2378c26c861900ce00ec045808d0f0e4a3c3d08ed88d0b35dc74886190076022c0d184d9011a4ea43c38285251e1f7a26cc1331d911176a28882280c318e432c405f86be020c0458007052a017c019803b007200dc030813308ba13346f08dd70c4e0a840fc9503065e3a643958e5e88bb068c07b82a11a8e3852030c083000e068c26c80f70542117202fc0830116001c0d1882900be1a1409080f101de018414282a110461e6c22e468580be1a147524061895e1e4c26c405f9052022c09988670f0e023402f806700c2215c09b8dbe90cf04cc04580070b1a160c2bd858903464a3c9598d7710ce4b7425780f7050a0a843ba8685281535de04180071a8f126c2ef486781163772414c0070116005402a80531a8e20a425780e910ce4a3c3c98e8509b23854099887a9a8f014c00a8083011616342c1857b0b120a14073886725661dd4a05868502661172433c8570f0e209c0468133222a3a9242bc1a300ce01940308e3f1b7e0b3408f482980a6014402a808b01ea04844148787012120a60458de125664a3c04580070c1610fc28486851bb6386418681dd1d720c2c31180910dea0dcc36288791d7a18d49fb479b8ef21dd23c4d22b22311a16045952089b31334744435f8116018c84c807d0f121a141af8d891c7e394ca1a8e4286bf022c031909900fa1e24342882900f6017c6ce863909b20d7c01a80371b2a360c3cd8da71afe361443386091b1a3cfc6d444d980c6017c6ce808b011a1e1440b84d90576018c045807d00f63712414c06300be36746cf8e4b1dde00d46f3479b9b3e360c6c48dad08ee215a3c4c0070d66018c84c807b00fa017c6ce8ec10f1200d46cf8d831b1211dc31b88671b6a36323c4cd9d00c6426403e80070d663b043cd87892776392a3cdc63708ee367404592f88f27182c97246858d0a11dc3c4c4711d911a1675684891d49178e94d87428877390c15c8dc28117001c11286850876178c6b380631b6601f404545e3849608f4711408b887616342c1808b09d110ee342843b044a14b46b18d67047e351a045c66f0d0a08941e185891b66193c2f89445049608f47568dc71bfe388c2138067024e189c6b380631b3e009400a8035016e4c4c0fb81f5065e0cc41428de30da205049ec82b102161e6c3ce87930eda20a43c495290bc650dc04584af1d22118c95a45f1849617c2342c6b1044a35dc6b3843b0a5a35ec34282471ced1a1621d82251aee359c2968d7b1ba21a146e58db69ba3091c7314dcb8c92186ca9f4db78c7a10ec1128d771ace14b46bd8db7006a018c02f8d9d281d36de1238d8c9af71a146db82250c3635dc6b38063002a07dc2c185891af60e3c6dcc5450e291a163428db7844a35dc6b386b100c6))) (q (ReplayFast.packedGroup 6 0x50b4ae78db32a0650b2aaacd51049235929f5c57327d5540e1f595af05fa540c1b786fb2aaa57345ad5555ab5e0bf4a81836f05c25552ae9c6b509c5555637d95551c662cd2a81c2fd07d605b40c1950305c22d6c6518dcb0b7e101cae2c7bb036556bea3a94bb043652c403f95c52b5d57469ed8ca2ab7b1bbc19d4db387d6108cade81df04c636cc13255cf83be0fac1f195491c960ce43698151249a49dc92855498b4a0f8c1e08d8524c219dcaa44db383be0fac0cb8db2ab97197430155bda85a56f417e836d0df6572c5ad82fd07d657366e588ab1ba1572eade942d05fa0dac1f5818305c2540ea2f9502ab934b6c99d82aaab8f0fac19f833d03d64fe2aded42d2b8a31fc5ad870328fa56f471955c585c22f94aaa95c3966a57063818e32ab7f171c26f55bd9156048caddc7af1aed56e61e082a4ab6f171c9e055afa7b656baadac6490e25523e1f192510f6e523aad9c0750166005c08f55b18a5a0622ad7cc7f19462d6cad6c5bf080e37140b99352ab571014a3655a982a2067aad2c7591b9622aa9fec3e327f9566e02482a4a85b5634689839d2859566637d875ca85b50b46088a8715065634689959b08125694acc8215042e569c39c873b1cee180aad3c12124aa546c0d180071b3a00c433b80ed00195696ac68d132b36102417e8ba506da569cad28ca6ab4f1bec13b82cf01f638caad2d59b05fa5634689840906da1bec5d295a3820238caad0c07b25b5567e13b82cf24f603ec350958b1d69566eac68d13285a2e94acd840b04ee33d43818e33299303eca64559da752192c168559b982256661708ca6ab2f01e487b559585aa0b3c327959180f24f22a16c1df07d6564417e83392b1a344c2048ba52afe329c0808e330df650b2ac9c197067156465d2958d1a2633d43818e3301f60404653958f88161abc94f500980f24022ac6c4112a41562e91f94aeab13143c3a04e778d1e39daac0d4752b01561e2d084bb0e8556169ad8544ab0752ec10d807f0a915606a5884e2aaff103413b83eb03be0e4410582a724f61ac4132557382a255caabec5ad248d051e17f8147067155ee1eb8740aaf32d249438c20aaef09dc1f686930ea60cc415355759116536462d55578d42555aab9c0cb034955c69d99286857f0afc3ab556f82d20cfaab6c6fb0d421d72ab5c1df055155a634a82a8aacf09fca0253c1a7821512a81d50317911d263a4925d29f555960f28338aac7079419f556182ca0ce2aafc6910ea1557634a82a6aab70f5444555598caa1cc2aabc0fb224155565e481011669554e0c4819eaaa33c0c4585539aa7230fa6dac3b9078236d2847cdd1211e06caaa7c1d327f154de1fd9536a55352bc9548eb49aa716946a9554d8efe35daaa5c4bd22e155260658d52aa8f49143d785a51aee1d0c06595458cee427aaa1c573290555061dc8338a7fb49143d783eb0b4a372c6bb874307824ff2a9fc6d3249954f639d827b079954ee2e39120aa7351f45a452878b824a1aa9bc899114a54d66df8f02aa6701d4059552f86020ce2a95cead1841548e0ef8264aa072cd4a818c0caa4304840e0551f8b4a1d0a15fc3ab057e0d52a8ec40303694e3608e938caa37068417f9252aa33392ca8bc3392a271b4c0a8950b8b4a0f8ca7a81a8aa0b07ac0b2833eaa0704042018eeea9eb49dc926545187165142a52c88b19d5524e4458c9aa91b07ac994546388865412156c3eb0d1e07b4156545f9b961eeaa2dc6ef0679490e92181aea8a30e045f250698b5a41a279fc6651e7d513e22184d2a8970cfc6ff8528a88f490c0da543d8a224ffaa1dc3eb07820c9c152543787022de2a1ac3c107660f1c878542f87820ecc19d542583ce02c4136542182be00c2a0ec3010da1503e19d833d00ae07d2a02c4a90ce94fe617f80309d8316b42218ec10a454f7e62582dd19114f4e9e987ac9a970f842d28d4b1d594f4e92081b4a79b0b9c5f853c18b0a137a9dfcd2b0ad231829d4c2d126960b5274ac57b0b1a3a5426a537380aa1272878d26f21e20f329b5c3f907ea2de29acc2e305d2308296bc3f725ad209603e8824a69701f49e4531d85d60ba45db5315873e4c0664482e117e14be622c849ca5cf06641a052dda5b64cec93052d787ea31fa95dc30107994a6e2168492a50f04040da5259911634aa752cea5068147ee1e6926f04f6180a8d1c42f09bd3ede1f58fb6a23b222c60150e183da0aa286ec05508b1425e17582e317911b2e3658602a0d3110c2674283818a0a0a809c1eb0551403622185289f6f0a9c192c32507993cfe10580b104d53c2613d94309e0b032c9564f038f02105277fd24d02a21b4c2944efb8cca1aea777c5bf03693b861fc81b49dbb077c6c283389d2319947484ed982e616fc0d94ecd87d6077c6c283409d93110c75c4ec18b0a133a75cc1690a513ac60f3826c9d5b1694a6c4ea587820ab274ec6a70d56180a748c0b11d1b077c1364e858b8e139273bc3eb03da39ce13b82a69cdf1aa435686029cd7068c95d44cb847a132a733c46526b1136632284d8852b094414a47d184621f42701c6391c05398e1eb950a83d301940f445e588ea179272fc5b925cd396e31b940482eb11ec0ba4e5388f641a26c6c5b71b190b5e04d82d6811300dc0444177824605da727c5b129e9392e1f594629c8f010ca27477380e2) (q (ReplayFast.packedGroup 6 0x542401581a304fa540495d86b51cde079c6b1833ea5771ce495d556580a2014c19f552f87ca130416481212b8e5594b07952eaacb0f0413e80ef00a25592a97c0f507ca102c21195f304da098c35b865d0cc21ad40e782d528624d1c00e80512a5e180aaf9c40b07ca0734194862b03ca4d1c07782d50056068caf98e6eac1f102c024934701de1abca80560da9ea1c0c67a560bab9a31a2ae3c3e50982102c16481212c0a0054028804900a60ce41e095c6ac1353d460855c78982102c164960301f61abc16893a90c961944ae3960705ce570eae18be4ac0f570461f5603ac060b52b02d34701de007c13e95012c070b3c32793c88ce7031433956018daa1da2affc6650d7d57f63d794d8a6b31b1493c86ee89831304164839d26b157ee426853aabf314142c755f7839a074c19d55f594a22954018508f8b82101c84755f38e720f32847d241247a423a9efc3390c560cf22b7c56f0a250eb61d69286a6b34d649ef55a78946576a1d6c7c10759563614687ecaaf30cec313940ea8bf0f8491652598b624962260c4c12a41496634887528f5748f46e844c189820b7426087ab28be0fb43b0874f0b2215dc2b9874d0d16557c164840524b21eecabc52598592316c4cb899b0f5e1d440a8833d06023a7426f44c1a8be0fb43b0955f01f20b2461080d324b21eb43d99241106e1eaca2f83ed0ec2557c64d874d0cee03e464f82c916b6170420381b52b4e04ac21184c1077210cc21a833d1926065c332849caac70594ab1545fab1a517aaf8c6771f210afe1fe923d0ff20afc3c555ef8c964a8aaf6d3e3099e579602a9346a8bf0b24a2f93deaa5705440b4948f18c1517e1f2952b080a0b74164945f05fa5792a95c3e50f560b24653952b0f5a1edc91e88a5244e327c0b4833d05fa31fca3e8b5a8f571eaca9055eba67600549a355e9a49e4932aefc5ad099d1eaeaef95e905ba1eaa92cc3df1b8649623d5d5e90dd6327c6e187ad247a49045ad85c1080e06cc0b68dd10df61c0c63f82fd0f5557a616483e50ec230845a4840308461024af255e38efe22ba3cfc79f02b9577e1f295df080a57a417e95e2a9eb53d475655e9abbe0b2420282dd2bc9579eae08ba4abcb55e491f9538abc70b74a2fc2c918d2517cabc55df8da60b24aef55e183160ce23a2c7b70e89577e65394f52a5550e62c580c7095250e2aeec0d31691576e31484ceabaf15cc29255d18b0e15e429255cf8f5a10149209286ab4f569c16e82e1176d569e5e482e7184156963498e72ab37498c20a557183be0e7c6bf55478e0a1ef627d85bf0f79546699d80152651524e32d86baa85b01d403c82cea60305fca4b42c98592548284bc3c106520a9a1aed09726010b261f582c906ba0e6c0ef92498ec21a4c92484229f6f1cdc1f58fb7054e15ec198875286bb0e74164835d07d64f6620587610845353e1f581eb2b351a661f586e90d321d321aec35d16b60b8459a435d86ba353a9aac5c1080e0bf41b695d521b31bec0b693549a9f0b241f5876108461024a49435d859204841ff835d17924a1c2e087c1115e0fac3b086932abe108ca5a83bb0ae615dc38182a705561d740f586a1265213a21aec35d05911d4606a81a686bb0d141f581210ec21a4c3a8929108461d342b9857707761b8c15382ab03d64ca41c184e924e61c0c819812b231d0b266a7835d21b20b2416584e2a6a70f8c44550d986ba56346a783f308162e142068cdd21b24d4a98ac247049608c489e51fd845e3d3288ec6a1295d436607d86af05a50d766a7958d223a4c54a16835d073e33749ec821b00fe15243b28d0f0e0647f486c8533244950b66a783b9285a0facaa381df2a31551eac6911d2601540e3808e32a9770544a52c3e324a14c56ac6911d262a4474ac69503260144766a784171a9e1024a5283bb07720fac090911d03be498415383390d2a4eac00f92a3032e192c136511d9a9e1024a52942d07d651d4a5d94b1043601fc204949307e60eec88e549398fe0b845f2511da9260b8459a95712239524e5ad94930b821eb492081b302e65742a52cd4f07720facaa38d4f08120fcc1dd942d07d6569463f8b79250e1eec3d783e31aee569ca5255c58d2a1af2ad7d4950edf5014301427584ea1dbaa49c3e31aee569ca49511d87c635dc88e95a78196357aad2cd4f07e60ee4a1683eb2b4e353c20d95a507064512ad2cd4f07e60ee4a1683eb03fa2d6c2e095a51b960d4cae255a797922cd4a2f9286aa8f077cac982629a9f353ca9053539d6a1f04457947c9b67101c2e09353295d353e1ce942d2b9e353a6b1c19704d933c63808cf09a9f575c6d995af042e08540e7942d1cee1abc99a80fb1a9e551c4a14d4fab4e1ce439d86028be317c46b182491a9d56beaeb8db3039e09dca1686af266a4ea407d807d023617d4328864b2b5e571caa3c4071d6a551c3dd55c7966a2de41c187031eca092c8ce55af832e0644ae385490da656bc2038eb50f76491492655af96f22e84ad7924cabb316242c18544abaf36cc357927aab3f101cacf554787c6551aaeac2fd06d536ceac695d519120b84ac695d51b660e7c5f855d5873a36caaa6c0cb2a99354e1f18d52ab9b53d46bb4745914a1d123c3c787054956be44c923d1b8936ce6d99520aa930644131550383be098c0ef942d07d6065caa483389b67) (ReplayFast.packedGroup 6 0x547c065969aad9b1b74b5156cb8416046416756c785f25abab5cc62b0de15a76b5c969d19a55ae636d96b88d0b00ec34247c7811e1f1c96f56a1ad425b1c301405fad92017ab0cd61917ca2f5c1bc8bf0acdf59bc66956c9804e008408f46cba4ba1b2c2c756c78e2e00ac08f56c586120f32b61c39708455b061cf81e5014a098a366c6cd061106b61ed81acad7f075c5f841ad8b3e06b2339c17b0ce50d5e0b98356ad7b064c9bf56bb87b651e228fc51f27554a1e2029286ac771034b1d56b98db23332b5bc3d106415ad62e38de6ad670f5c3a156b18a06163aa4ec75d098252741aa56af84e20f643f656ad8b4249f286cc40d0416101c2e08dc721b20db26a3c3ef1a8d5aae3509682ad530fbc1e656a78c521bd2b52c1e304c9572e33095caad470f6cb5153878c524e1ab51d6152c515a860148023023d5a7e1f39654ad3b1b7469c569b8cee0aa2b4cc3fd2d2f0be43da5695a4ea2042b49c6cf0a0a0c22b48c3792c4949a61f7869d2c2649a2b47c6932c261d32b1cc40b07ce58e2b46ccaf07aa5894b45c7032c0d5a26b448cb9070232bab44c38706fa3372b43c30506d95a16105840d2b3d5a0e1059681881a49ea800c3fb200159fe28386d0a097412c0938f84acfb1ce418383ccacf7009c00c80f0acf3490491e92a8acef0f44b2f56758eba0aec1aa56738246130215fc2f9057d59c63d79628acdf0de467a566dac5249dc70c566787c6599ab35c1e1014a09b2b34d27726a5599e45588b12c363c0ab32c1cd039e0992b0ac15b2c29598e0f080ed0551598602480f0a4a30c0c1b7431391321eb41ed92510626493215fc703057d597e1fd965d870e1052b2dc80f247a51b2a3cc70328f1596633286c0a99f0994a67826aa8f310041be82f90b8237447199331115a03ec13787fd28f20b3ab2bd33d0a4d59561d08422aca710241ca8422aca316c434893e2abdb16c434884a32bd9593e36294f70e25532626094c90766592ab26c40d04160e54b2687c1115e3744a5786fb0d42530ab26c395080e170426081b301f605b4b24d6491b11592e1d09616ac930f046e356478d5e5352b0dc3e32c3557c606595f08ce70c0c6e342c7858e19caa67c04d299d0d5e200870b06ae3712b1ec6272c79591610a82ceac870c0c1e6564180a658fe31081f6ac7b01340fb563ba48248f484783c1255158e613b927511561eec9545637a4ce49c4a3656358c420aa2b19c67709a558c63db88a524cd58be0c1962d8b8e4dfab15c64b269558a61ed859f02b606a2b13c8112c4b0fd420a527587c616943d7924524e94aa620392a89db30ffc76c56238db653d293acd7724ea1d0ab10c5a52c3f4feca3e561d8f5e06a29d2c05b27490c763d887f50639586e3d7924524a20c649265619ac3232bc1c28cdcac330dec1bf8cb8ac2f102c2115615a5060c823a2c5a507c61d146bb561385560a9c894c05322515846014801b01e15836454960d2c1f08fc11e8f60ac1b08ec454560b886210b4291560980a6014419c4cf18e0633c2b03c7ab101d36d67378db4836f06dca90560587da0074a7d833d00ae0ceaaf9c01d0fc1579e42d833cabbb00ac00e80eeaac30794ab04dbf880236fc3d655c78b82101c0d955c387da1bac2d787529d6b101c6df4d6b832e5612260c4071d6906de260840b036e1d841f68d6a89af16b426b85850a5556163f0804d067155d63d69539a47a51f2890c6af224154be95d8602aa57188430e833ea9e7171cac241b7aa420e740db549d83f6506e35093bf81f60b4a9d8c4fd2543110c94e511d8cfa352a800d5510eb53f1e13e94a89f7707440e782d09ac74e346b14fada95e101c2e0941a8fc30ce49ef81f4852f1f8414b4f978cba1aea795c20f05a536beaf1875a85931cec9d841e7a47a44741ff9241247a3ad410680fb0f1609bc16a41b7824207040f384c1081606dc17382c91822082c9aa8ba485930f94260840b0592108a6b1c2d32a02085401842c985fa130420583e529ea1b4c19e818b032e05a4a7992a0836f0bf41648c6907ca372c3dd88ab0982102ca958b49067a17040db86d30246582a106c4010b8237441a881b283cf130479580d30d5e3cac1738daf07ca13046b182c91f2e083407d95c32b8e3eec6a58ead0cee0a443db88a503ce102c16887210e3a3eb41298fc69f770f9426082e701f6570c1648d4b1d5a19dc3db88a51f76079e1e0942f058a0cf40f281e7032e05a4135866508ae134c36c93be9f7736741f284c108164aec168820f0e263f346a582911f76094c3959000841b0f94205950905aa0b4ca8083c1067a05440b2815f02d20834543949d18210836950820d0062523c53552a18db230227cbc2e70982102cb0495dd01f6049c16a82d31e520944a174f2b859254bc63486d918c20f8c9508d631e561eb444c95752be21d0a795d23d2a7136be1f284c10816108c6b18d9d0da654bcb068f2b0d664cf4005829105263eec6d78ff1065204ac1e682c71f2d3cae369952f2bba03ec0918f2aabbb53d4ae3d5e719e93cae1f284c108161b4ca9782e72c1258346b1950905aa0b4c1e0827f041e3cac19c819702d24d649848ff09e571b4c17396092c1a18ac12894f5150e33d430195e70d8a049c795552f8592582c09196072bb9358e09082c907ca130420584232a5e55949a380ef2c0a))))) (q (q (q (ReplayFast.packedGroup 6 0x5bcc2ae8b0f1e4e2c6abe5c0052f965bc4be7c291051e3fb27b0d52b1ec15f3627884ef0aba3452be5c23b047a3d72ba6c4f109de5dd4a478d14adef5d34b7b8aaaaf93141ca2d57c5843e17ccbe24451a56a11449698629067d5f1ebe3824704923e1abe3cf5f04964642be2c07d043e52c42f382fd0dde503abe1d7610d755f065d39346af5f5ebcbdfcf7b025a3fa2bdec4eb29f22bbabddc65d25454e2e311938b0d3d5ede35d97b505fa5edabdccba726715edeb89918524023dec7f48247052604b45505713adde5ebcb8997ad0b76538c27583ff15dd5ed6bd98667281e17cc37757b38c3a188419d57af826604c479157ad95da2c1c582859b29f15eae118824b22b5397e5578aa71cbe2ad2bd2c6b7099e5e8e30f8456af3742bc8cc835322755056bb394149d4b016c7525415af365e94bd184970d76406ca0a57a3a5925e94bcd86b70cb6197c2cc83eb2e4203ec210841b2f46128c26a84df2b7e032c2c085830b6a5eac9a5927b2b925c7c0a897af2f621304bd687baaf63155c2ae8b9aaf5f173443097ad8f5e069abd5c3eb24aa5cdcae457a99e3a04c47ae509787d6425abd3c07d2b915e9624d979b268e5c8435b865f27c65e8e22c8494af430bfc0c4579fa346553abcec94d05d2256abcdc49b0b92006c00e97210d6e196c32f97772ace180cbcc83010eca0f9424a805900b6108419c579980360074bcbc3ed29f61d4ab90c5732e415e565d58bb52b5a2c8a98ad4f9154d36562dc8d949ec307d4bca4f53a62a3d4c11982491e953d4e98a8f53045e3d82a0ec5b1099d438e2ba941c9e83438c7a882271e81438e11e823121c55e563f09363067d5c4eb898a9915222a5c54f867d1cbd5e4e1ea9524af23088c2a14269839a073c134578daf1a2a2abc7c6b70cba1984ab39740aedb0734bb6578d9bc22a5a0d8c5bb0f0606c2bc5d78b118e0b6c460578b85d20b8c4bc5789ac1203dabc3c56119f534962b08d24af0b242cb6f895aae332dfcb8bcde1167d5b8e5a38ba30cfa2e52074c0e900614ebe17f93ae8bfb17bc2fe869e8993189c264410785fe041a0ecc5e703b15386b8c83f329c25d740b6839306d55386b7197170b7653840d85783adc25b9abc0c2a9054e4cb41e09608aeff2b3476c8ad6aef34ad4bbc577d95160b94b84577b9bfe5de629283370a455dde00b8015023d5dd658684ef1a352fa65f4977505d60b84640577595f20b7c5684be995562f041718be8a3f70fac8fd577392a60b6c4a6554baa964622515c5610aba28aabb8c5570aba3472a10c05128415dbeb7a80dd05b63f547918fe908fa2d4abb6c1cf04c55dae3d78de0aed32d0c5aa82db16fd5d9e332849aaecb47748ff84771ef54ee61f593b88c7718ec26f5763ae365c043e857618c4a11422a8cb7d16fe2dbc5c08b830e0a154286ec62521b95d7e1bb8414ae035c041c5838116515d76b8d975badc25c5abacc16500b95c66a989718aeaf066c0ca90de8f731ee40d9473f95122abc39f8ab4aeab16eca7081b2aea7034cba8544787f2511aba8c0dd152d0cb60269532864b0cb4192574f986a53bc575574d89e213ac556574bae965d3411682451ea15d367a0823921c55d2e8918f870456456aba4c0b1092d5d1e31486ee9d4b0fac02a80591d492efeb888bbea5cf0fac0f6861d054e35fc1e092e6ae8b1adc330845709a55d0e2ab855d1a115d063018fbb2d415cfe0af816527195cf69178df909295cee17f815f029d5ce624a819f02ca1162b9bc07b00fa575239fc5bb0db21cfab9ac2e916455cce569973185b62b02b97c5970b2a2e62b96c5972af55cae76c8aeaae530b74643572789e2346a9fcd26f27f20f32a91c39f2a455c9640685ceae4715742b08b06ae0f155c2ae8b16addb5bb42dd85ceada315745878ac30ad22c6a8cac12702563dea5dfcb3f2e0e2d42551caa3177e5b448ca4ba7ac1255949b186230c3a1aea551cba7154556f60e681d32b795c862bb84deae3f01ec03a819eae3b15745cf46578cae1cd2b8dd71b2a613a860ef8ea0ae375b7c20183ff18ed2caeb8d8b2b05c60bac592571b951a2a4c16f8a8896572d441708b2aab7b18042f795bcae335b8cb8bcb2b16a20b6459f57159af60f5c9325713951613bc5a15711ae222ce41718a8aae230b6c1748a8cae1f16ec1fc8d40ae1b0ba4b85c55d15315c26b848b2aaddb5b94b7e85692dd95c2659f82e715255c1e16e8a92ae0b38440da5703880654c2b80cb2b07062dbab7fc5bb03615bf65a0855f16895bee54982dd167d5bd61c08b3ca32b5bd45d647d1a27646548b98fc51ebe010409687d0adf315842ae8cf8adef13bc5fa4bbf959e2efc1738c16a8bb0ff4a2e56f585b20b7455456f38aba2b0ab78cbaf0abe2ecab77c5970b2a164c69656ed8ac22e42b75c5bb0b6e2e342af8b9aadd3155c66d56e78aae2e0ab72c55d17255b8eb6f96e1adc22c9416d8b22adc30b7c1728b38adbf16ec1fc94e2adbb08c43e456db867a1b14a2dd3df28b55b4e40685d095475b4c55b82e515452e9e17482e305d62e9ab6cc3d307ae2b22b6bc66525955b562ab856117f15b4e16d82df15415b4617082d915794aa691e924104ee103495456cf804200540b552c3894603ac961569b8bfe17b437a532f86f64cbaa51cdff294607c60f884d2aa3f0f8c3d792451aee) (q (ReplayFast.packedGroup 6 0x5f543658548a5630a6495d495d9cd62572881c1cd2f7107661f582a7291a0aaa062c0c52aaa051c35386ab0d5e1ad435995c3058e136c2e4876507ca106c591849b03b23a54aef844d25b92c8e37686e52d410316aaa8147058e137435386ab0d5e1ad435980fb25920f943b0841b2b7a1664af592b11d2a4f8c26992bb0aea15e4b509103018a3ac43168629273e49cc19f8f5302a22c8c2a196d4a56357ac16380fb093658349588d9d1d624b7695d96a0a56340147a996f72b39440e24b842d088a180a80dc8c105b2231a735c3fb10090ca6a7c8b2883631c0c59441478362051c97383eb0b921d9473582771cee102c168832909461a5480d95df054e192c22192dc865306c4aaa85c9028e4b9c3b28e6b023a102c0b482771cee0facbe886b706520a9419c932905fa0bfc02a9721033e4ac429243298cee001c0b481eb0936115429495d10652494a735c1470b9206c497387652aaa440c35b868f0d2a106ca8c81691d1a5ddc1f5819f2e3e126cad0811f08aa0a9429495d11cd5440e0a381b12aaa440a963c5992e125c0ca7c8b70a2070facae481692e3d3ce62c0858b09bd07660b4833f256a14a2062c2fd2e6e047c0d180c50799051eaaa81b10b92051c79c81c107ca1d8420d81690236047435d8677000e067c0ec84a30b5a4b1c17f9102a58f0ce426f857d0b025dec1e692c704d50b266ff84d083b319dc00381d905920bf417f93a9031209b42e381e52f3d0b2616493df0d3d3ce62e481b1028e55540e083e5083605a4b6486bb0cee001c0cf971f023e03140638f3922060f342c084dea2070f1417e95b09e7305a435d849b2eee4d84bec414783621adc0a384a30b5a4f8caef844f268d3bee27881331ebe3ce47a891031ee91f8627882dd1781051e2e481b10d6e570c3b2841b07ca55543f0811d2ace3bec07a8063280a05a408e950f2be64b1c129820b2576051c0c4978f0b8e468aaf9c2d104c60f0495a833d0dca5e3c21897210a4950160b4952b2f7a199c32586492e420b4495f83c106725de4958819e9df7196c32f8efb2752503c37281692be65d029d4c3c105fa4ea23f0c1b12aaa5ddc0b4952b0fc2199422a81692fb11f86aaa81b10b9205a4a9586b72b865ddc3b283e50fc20f0418094052d42196c22a97d9ae425c7c292857d26995f5e1f18c4caf7b006417f81630fc14bde07881eb25ee5822aaac5c92aa95e96a7c8b3cae7f53e454853af8a024ebaaaac42103815056bde94f915d94f06a7c8aba9bbb0f7c6ee52e78d26570a72fc8e909d6238a3a8d555048e092c73841b18362505496487510d2a406c1f5841b25ce397c13b927b054e192c96ec1df0ccd397e80d84a32eee5c84bd24ba7886217fc2fa87130a851d469649415084206c41f587612b7a106cb7780fb0ea2047408d82771cee5f445d39261054a1adc03181eb25761bbc72f97d50b8e468cb9f954f28b51d4696487612dde505407d92dd2faa171c3a8807b27815f56bd896eb2e0e5f34bd6c78309814b7696495190ec206c4210841b282a0ab23a8c5c726990ab6b7783eb0ea2018c96d95c925ba4aec15686b70dde397a3a8c45101f601ec03e97370ea1397ebe396f7267d1d463a88f7b23724614862915523ba11ac12391028ea3397c3a884eb2f592e9e5d380f0afa716e42e757d187d6046c13b909f054e014c078550587d607aca82909706715f2e389854caf8b0f540d55735ae6a471c23591eaaf835f34b8357b983a20a9abbec4691ee95cd623b848323555c26a7c8c78abdb5c24af682eb2ef957b6b9a8a88a697189c34f473fa722134a0d8d4150b921cfc0d895ed0eca0f94af6839f2f824d8c9a557458cee001a9b1c39f03ca5584ab197590c524d8a9a5d7450d76520480b41078a0a041a0d8d34b03615dd656084eb157d5c4e1718c1aadfb0354a7896ed8ac2313a0d8c73f073e17243b283e52f72505407d81b12c1b5bbcb6887511e3a39545454f1d9bc21ebc3db8861114a17442b484eb2ee91d4672a8a9683635bbc1cf8f1d2f9a3c94a7896fd0b7606c42e7816d10c2067c92281510ea25c4a792d6ef2dd93c76b77839f08a2397c2e888610f5e4914a78971301aa4d4c7e98c55086a318a72fc4f109de39545c44b238b72173442f886124821ebc26081a907be2c8a39fc5c9282a397caf68765073a0f94251841b0b325f04be586770d6e1cfc7928f1d2c1a5bc46a5856117f95836be2960d1ea53c96adf97068e7f1724a0a8e5f2bda1d941ce83e52f825f2c33b86b701f65f1c39f97d10ba2217c43092410f5e53c42608b229e3b04c4be881331e4a092478e57d189e22ff46a58baeaf97128cb9084d4addb1ebc3db8861114a5bb2be2c2e71ea65bf496397b78b765ed62e7967910bd5b46b6896f30aba228c587974d8efe3782b89cc5d244e315aacec0fb2c1a5c4c7a9911dade2567416e8bcb223a2f0ab89c5d110be218492087af1ea613045928b2305ba5e329aad3551511583603e97c4ab3b15745574e5f9cbe4d2e3b092c89ec30a440024f278306575272fd4150b921d941ce83e501f65ee420d8f270d7619dc0ec938b2af20f0417e830126964ea438997771ec2529cb068e5f2f9a483a7b0d7c72e265efc72f4f278b921d94a0a839d08360f94bdc80fb0d6e5ed41e082fd2f6e5674bbb936f1ec20544be596f72e9a) (ReplayFast.packedGroup 6 0x94c01892bf07e61144a08474787260bf40a8815f031600c41b783f30edd14862e4876507da03ec17e83932f66503c42d87472e7a125429083388e8f0e4c17e86670c960dc4a70816d2e865674a7187b8850703ec2cc85c90eca0fb438c86810e8e0a0cafb9579067a558c1e6815102be0fcc018876fa8225d0cbd884c1276648ca329c6910b624f8c09b84e2818b03140c995b7018a0e7c1bb91fd00fe17243b293472a3a138c07d81370ca61adc2a882a906622aba2a8c5990aa1194e07d85c90eca1aec349849b29191546bae97432f62101c2609241101e223a195d74318f20b942ae8c1c818b01fc8fe93472a3a194c35b80c50cba5db4bb396d709c603ec08b8113026e4a8cab596c10656171c8d18031020f057c083432b8e2a0cac228c5612ee10cae2cc971b0fa21544bb79768818b194c35b934700fe16648fe951d0656574c07d813729620aa49179763092a16642e4876508a25be4ace97b12e1e44d416f847901890cae32986b723fa01fc2e487652a3a103c1f6832b0b8e468c22895bf0cb6197c3f0858d0ede50e2228c451155f5c8496e44518b8e187433386490c750cae32986b7268e01fc2cc91fd0b921d94a8e83ed08a2196c32f84e3022e0cac96e940f0ae6468c3b7432b87da2abc17f832b2aa52abeb9e95e12e71114622884e301f604dca5897632df25674bd894e32e1d194e8fe807f0b921d949a3951d081e0fb438c86bb0cee1a043a38693000e194c135956309c6045c0898283254617d49fc46538b921d941f686bb0e8e57dc34586930d021664a078301155e171cac191a309c6180c07d86530df638ccbad4aaf8d761a4c24d84e301f652c4557975caa3b0464271534780fe17248fe876507da05a4ae186eb25ce16bc29486912c16149c9a3857d09fa1404087949b01f6045c08992bd067e0d041cf83932a9e1124a46c5992eba5e0c2dc948d2e1e538cbca82db18f1538e16f82e5183613ac60c548dadd20ffc0da87c1115e467aa08c5b90b9a538c42f893d123248f4ad553c1a47a467a8fec1b900fd44d68fe913504623d6a8fec24723f94d8e2c084e0a6ab18a422c4329865216ec9aa85cca6b30404b81535590be48f4a575315a4ee15a291dc743114620346db520f8782372a88ecdcb1aee0f0491d4f25aefe2a3278ec1012a3931e65e395ad17792c8e093812302563c82557cf532b391f86ae9849a8e2f21842e7421d8b8e1512062cc792b5a324203fd5f30fc2031496487610842106c59186a10d661abc35586a72b62221403f84a30df2133c2e3821d02d24f0c9c88d7e843b128c35984cf09aa0154a7f86a70d56067c77d87172b4e115a03fd35b110a3a341f58599291a5de403f802b085e009497b84e1043e171c9aa407fa91a07b42cc83eb22063a3430183011e3a087c10e807f003e0dbc38692f7155e5c8cbd897cd26b13c767468f5307d6440ca4696f703da483c30186c5267d3c6609981311e311f863f085c9018a555427186b32b861a9c3558169033e1d9420d87170b8e13f40c188852cae150a38bc88526b6149c29286ed0dca504421687172626180c95f802d03111f8659186ab0d5e1accaf99555018a17240e083e50ec2106cade859909363c743f08e958b8e1be23f0c6b31d2a1aac3579555018a3c94aee906325761c447ca8e9d1d62087c7a992bf2b3a4c54bca87e128093e5600f801501dd3c9644293e29e3b16647ca911d033e054478e96d12f9a3c94b7e81a6a23b17242d980f50302060c9e092a31ea609ac88e4f9581ea16649aa93632c1a3c762e485b301ea16649e08f9505fa16e478e536381ea1664ade819f2dde05b403f821f25465b549b18eb105fa05ec37785ff006212ac27085b52f823c7607a97af0b9a5dd44308f1d1b962c527cac15101ea5f1c7ca970705fa0c9c1369314adab03d42cc87b91f2a174443087af2daa5e323dcd7b12dd6101c3dc85ceae0f03d47ca85d110c2372c3d78ac9162a03740d356ef833e0cf403f82fd2f412abebe38f95155d4d567a9826b2b3a3e549aa56d5880e5d52b06d7072faa5f3409181271e4157ce35a8b22abd716ec3d687af248221840da812b0b9d2abe5578ab5151244c4558476f83a61dba9acc40710094d569aa93149f2b4d64799812d1f29437626690dca7834f8cbd796ef282a4f0490082931fd11dbe1e083010edd0a0614086749df70fac8818d7f067a07b477d5195a32a50140998f32ab632c8cad7c6b5093525a64b0855b12d15676ace8bf70a9e2fe2acec55b0aaa301a752cea508a5559e301827b2b5d52361f59780a80b465482253a9ae6a3db4bbe8f869ea35eac7c382331ea14d6609181271e454d1e2c285770a4d4b761f68752a58f5c9445752b18b72524284bc3b9075e0cea77dc3011d39051e1f681469647031427142ad87da1a9c35584a30b624964a0e95a72f32115a0a3c7490ea503160a386b30d5e1aac35380c507d60ab459195551afe07b4b50830128650ab60a386b30d6a1abc35586a7018a4b243b084211d1a40142cc83eb09ba136c07d841b2b9201ecb9b82ad09364ac46bf82a9212e4d64065833902a2152477d96eb2f62069ca6f87ac9df73d4c96393151df65d92958c3eb03da4e44b5084cf09a615ec95842ad87d6572403d85c92eee166488180fb03b216cca8c932d09360f1c1e482ad03da))) (q (ReplayFast.packedGroup 6 0x37f40428dfa9be709440c8822125c637cca108e4100e248821afc7250e4639b2110c87304b6094412f82251dc639c47268eaf0442097c128822504b621cc7718e4d1d5e0d7c12f8ef71d5e094472682250e720aec77893f5068a49caa08c73b0e720734216862d0c054fe63958f009dc73b8c9fc942128223994730860b1cb639a2a10c6370c723902a08c85d27ee3a5ca07c6b31d454fe639d8739039a10b431686030c9a4fb69dc93e58e5e1c8c73f53b99cda3b9e3928ee69dc73b8c732872f1d553b8e9dc8e790e5e3b8a9dcd01f1c721cbc72453b38c16182474d486b8c8a089c71f886b10514e7603c82550165022e03582330572022a7d9c2911f654db603c804d04a202ca9a3c6291df54cc623284b70c22488400092e4811718e40454e5387f6165c72953198aba164c6db432b8b760caa438c811102a1ebc922880d10e2493297ec3812c494ae625192b88f8f0a4411e87c6a2530cc489452dd8076093431b936d27ed136611484d8a59f15cca3051b78696270a3cbc0590bb7013c0cf403f807e0a3ca9491b70f2e176c3e682f2a36f38fca9487950fa943ee87d91e9236e11e48fa5067862a0c5c8484889857a08bc31f82051112419a94bc07305761774923d2fd05dd43ee87d91d108ca482287dc46d21f5442601a8231221147f60328231011944fe3229318910312f40208881273944d623c846d236d43ee8e2846723d1439e1488828a1c7153c6d650dfaaa25242831d27129213f1e2d385229ec716142bb85229eab15f42ec4f459f8e3d147b182291ea93f1e7e38241046a439a7e3d0fb045644fa7a8c5ad0a45172e94685ca9e7f0fa43a64efb8b4e491a758cdad1d4b21843d792451aee400c06596329ca70f5c6db8d9510c221a492287811bb755ec39084149b6b0bf41c994329b5f0c046da4d8387d21d84aaf4c798322125261ac5d1098a597a343c68728612e9e34b86e70ea52abe203946c94570f44b2e495d8b6e155c2e6491987b606a2487c4051b29229e1cc8f3e8bcb00e42f247e18466394a3e8c3d5155d19ce1cc86728f730e7cab1476f82363f1a3a4c3072cfd1d1e1e380070cee0ed415547199f76360a329c5c129bd178e2de88a68aa3100499844dd88ca4a5a195c5970bc50ca62008c7685070f541414325834259f2163c40512310ab61fb8dda84d316e496785cc834f0f843a0414787be06aa062c07f0b92031435086b30d6a1abc35586a7034e0e741cf83930eca1c64a3a83ed2b8609a488182c7022e044c26e840f09363edc15683c70b321d240a38ea50aea0c945d386531ea22572192c3c1064a508414c93b8864b1ee40c9819921bd0b1e2e4839d0eca0fb488195c30e320e4c1cf813d033203ac20785991f6e0f1c14c93b90e9253ec2e3929b12ba194cba54269818a1acc2e481a7073a1d9435786a70d561ad413480fb09ba0e74ae1859909360e4c1cf83772eba15445158ba72f2e15d40c9821c84d3031435985c9034e0e743b295c30d5e1a9c35586b500fe04f40c9826909360ab2134c5c9073a1d948318393081e44d4ae183ed073e51d438c83770d42166407b80290056068cbcb8325257615d42b992730a8e16e413483292f2a5ec4ba184070eb60f4caa84269ae965e0c19582df2e85069e06286b5034e09a474690051ea60fac359910300fe126c08981170d4217240dc87652b860ab42cc895d295a31e2134c07f018a1ad40d3849b09ba044c08b80fb058e1d1c134826b04da4e7c0f282fd0fa206e401885ff08621a9c35586af0d6a1acc2e487650e3221bc1f695c3055a150c9a385990ca6504403183f307991d1e03f81a7026e031435a81a7200a3d4c163807f09361374089811701f61a9c35586af0d66172403181b90eca1c64ae185990e8e0bf43e8876f14565e123b7c3ed0e925814a93940e8e8f17243b295c307da1c6424d840f0ede4aec937927327ca051a0d3c0c500fe172409e81b9034e1ad413681e50d5e3a348318eb104d609a435386ab0d661d9438c874704221f443f080f7257a128ca0e47e187da00ac0d197970c0653ec1b290e28e8f1accae186ab0d5e4a8c3f082ad0e8d069e03f80c5027a032c0dc86a70d561abc35a86b30b921d941f692dd1ea616e461a91030b32069c6d785cc834f1a8442f923d034e52bc48741a790c21ebc1f691030d4e1aaca7d8efb02a2069a6d7d1fd253615844b14c7987da440c35386ab18f130d603f80c5027a1abc35a86b30d561a9c2e481b90eca4b747a995c30d4216640658c3509365be4b7885b907a60fec6d781aaa68f0fb4bc480f7077244d296ec1cf043e00948fec8852f2d44d61f6801d00360154bcc805329f615ec317952e9b3f03ac6cf495d92c6259c275895c98f353ec77d4c358b72173442f923d295e5d6a557c3df2fad223e6e28b6e8ca7194c51a854f145d1f460af817b033d1ee60f597588edf5674bae4747803e005407b46538aaa156c5314521839e4fb2228d4f918690a0eacd81aa818b17248fe876500fe194c0628283030656da141c07f0b9247f43b28653018a0bf41c984e3022e04dc03183ed0e320a0c34982a905561aec0f583bb10aa0dac9f7818b2bcd0a0e03f85c923fa1d949a38653018a0bf41c984e3022e04dc0318113023203ec2cc83ed05061aec290976d2ece5584b9092dd10b61d1c0cf833902f6) (q (ReplayFast.packedGroup 6 0x23403a858100ee01e401a858b066e0d7c22ec64709d10d7e1df83c9059e372472682b9033a380472683bf078a4ef47384337811a009439d8739039a504430186211d26093e2338eda811b118c01a804d01660f241db808d044308841278eab08ca3b1a127c47908ce3a9a110ce871d1611b4747408d9bfe515c95a40859d9600de23c8eda806b023401b803504a602146ac8eaf09123a9a046c037011a3a9a047d4391cf61ca4736408d806e00d412782531cca3abc0468e87282219443928ebe811b00d4047862b006e088475982531d5e023409982250e761cdc19b84af09721a7c1508d96866f182c01d845d25c9088601a8253006e023c31580850e76162c39c85790cee088426784971d0e12dc51493130d7508860468035006e04cc1298eaf049e399411294110c622162049c03b2845023e0478037006a093c110408f806e00d41298eae811b00dc0428d58806f021401b80931aaa357401a8253010a00dc6b2860b011e18dc1128e5b02ea21d44398d3f251e4b8c998808d0c4e35a2046c6370e761cdc88a9331000235a43c982a10119024e01a873b0b161ce42c0842d0c5a4c4c26f408f806a094c04280370faa359201bc03504a600dc6fb803504a600dc1278e71011e50443288ef70e4e3b6a047c03504a600dc0338e930076024c112808e8127019c3c292e301264f5477b409380ce01842979382811b12bc34f4037806a00dca088651011a1cbc773408d806a00dca088651049e0d7c73f403788ee18dc0338035049e089404980371cc239ec19b81e503be4fdc01d887510f24a3c1b98793011a12bc090812d024e363c99c8dba806f00dc23b806725b90cde39c87372d7100de0498e9b08ee18dc0338225244220bc416878f10f2023c9f8885d006e364c74b8dd9066e2192304c7390ca20da438d4093806a093c049872b1cc1024e11284770c6e019c83240618e72441201ac0611c8202140308d4d012600d41128e451c06395c30484771cb604cc91547d5a5e63572030c08500c200d43ea8d710e5235823eace030125018601a80610faa11dc03293848fab018440b8873006a18e404982250e721cdc3ea8f0b0c123aea787cebb0e3a3afa785cea709121962241c71d1da9018601a80610912024623b8ea680c3024c39c87370faa089403280350122018443c83730906024443994071d0d01869d9822500c1380e39c87370fa9024603280350c72024c11285dd1c063b44099809106620cbc7858deb0c1200dc41ec659213647f2048c0650bba18e41038345107a3c3c75b80910f0a4b8c89f852f0e2920f603285dd0e721cdc38e883c9c0700d4a08822500ca024c39c87370c9a4b449db91092726445c701871d272e4e6443296b91b554e6639c87372d723c029cbc62d0e761cdc19881df1e0236ac266869ea22f00d40498065222e4b429c9d39b1da94b46a08864d0e721cdc75f871d0faa3aea41ed6b91e151f5619896b8806b4b44049825d010a35947268065044a1ce4765813326c61f547788eaf27ea4eec1a2803b006a00dc9398e931b42379477b80bf06a64e4c70047d58e6e18fc15d85dd27321f54208883d09ee17243b28ef8a6c7162c9b153719d2611f476552d1812609740428e599aca3abc6fbc4711d95024e042809304d5206639c87110e2614bc1a28d748127197404941e98e023c5a049c1cd0c42024ca198df7010a1cec39c94110c062064743803b03d221b623e8ea683d3089439c92d11c823afc98f87d906e607a240cc819007611ac9b8886d078a0efc1b6866513d31c0c4f4486d9cb219144368f1705761ad478753718e724b4638881830e2535d69f9913e9033089439c8e3d0c8a35d474f87110e2614bc1a292d1275a4e5c40c4d759c7a1914112931f0fb220b4033870108be11c47454093a86250cc0428d651ab2024ca0893711aa9024e6a6864500e608941e483bf078a1924323836d1aea0b446b68093069a0aec3ec93b9105a4f429b8c4331ab23534a3a8d7525a2191403982250e721c449b88712a8eb35646a68225069a4fd46ac84651ab950e6397872b1dc950cea198e61282250c432e8e70a867021413580851aa239942358e39044a50cc80f8e78a8671ad47415431810a19541355375897a4b92241c48326e937de042826b0cba37da9f2c3c9077e0b447208eb7069a0aec9dcc70118f93826751846b1af137de0e683c5077e0dac042826b0c42439439d87392822180c13585810b0e15341e283bf06d6199470493b91bee35d475f846b1d3d37de4f8834d06a637da9dccd4d1c8211ac71e49f18e0227c2704c5810b0e15341e283bf06d627a451a870b1cfe39641a58e08a5a34b446b08eab08d63a3a968d2d11aaa11d474352d188ce12046ac50e58e7256d2042c25104b6064404283c5077e0dac6dcc5810b0e36e2702ce6d08e63992110d0e51cc90216110808504b63812872c72b1d75381670293e51d553b8e74187251e2d381623993b89be737cc23484731d1d37ce755847f1d0d08860c8825f04a2393412d8e711c0208947578645032e3b6c8728de4810b097c128825b010a089411088171ce239346f981911c0137ce3bb8eae810b0884971881704b6094411283bf078a06441b58df30c72021497f8e6d25a23992042c7390b02161c6fb80851c1237ec2a280730e3617743268e04810b) (ReplayFast.packedGroup 6 0xcbc02b808d006a3ce403686b10d6a043425b80031b9a40141648e5d1af208bc0ce8e82821b4d8c8028e51046208bc6b4819d1ce901b6197803500da12dc25c810d1dda359c6d0410d9e720cbc03684b9061901b679c8035021a01b46b38da1041204bc6be406d821a3ce41978057011a00d42748eed1b42000c6e490051c9a08c46b2813509260cb2001c61100da04ac27a84dd107620e400184e7251e4b8c3cc93310216178416c867e89d33ce4086830d8b161604270812f80ae00d4802830d00a613a4125812f1a9913a61198056825f01d409a812e861b08cc6c542098b161604991410d821a0cbc36b8f39011a00d409882090e723bb46e486111106401440d8e4d25c644fc297870127c23bda086cf390d66189c79c8057006a18ac72e82311cba015c1198d6500ae023401a8233045e39c496a810d1de613a46f2830d1ded1b5e03681251ccd18ae2c5858110c90cbe79c9363006a401471e8057046208bc6aa819d1cc1015e1af808d006a0cbc3158dd928861b5c74986372766015c6c9865910e64b8c385835b1b791c2e036911480af032c36b8035065e18ac6ec8057011a1c2c1428293294e3a5a385c3c9076e3a8c2498f39175e1acc155462b865e18ac74b940f1e7118ae0a8832f06be023401a873b0e721cdc0e686770dae3a4c31b86070cb221cc42c896317fa2fd433e8baf0d7618ac3ea93131d3e1c2c71e462b811a00d42bc87370b0e18ac0f6852b0f0a3a6a432d00509c11c2e9718817275a1c2c89f485989261b5e1978ea308bb1ad479c432f86be023401a873b0e72073422e88590c42257c42c8621065e05440468035039a1b5cae887390e6e1bba36bc1510e761ce42bc85870a563b4c5de851112d61b5a42cc45d065e01140a8835f011a00d42bc858710b218ac29588650c6e21b4a1e8ed290db508c940930e90cb3b2c77984b70a222ffa42cc45d0c220cbc022808d0e721cdc43286370cb24ffc43a85090a224a3ca11885890cb1174308832f008a0d7c04680350e72073476584b717ea259c9728497103e013443f81f5050a10f474e8ef088bb0cbc04687390e6e1174767862710ca3b2c31b93ff0a12144442cc6ef1da5117622e832f02a25744046803510b219542498bf70a1a14447724859865e0544ae8835f011a00d442c8b290a222fdc4b5849310da00d439d8739039a359c31386d71b41216601a84b917fe14447808f390d623bca197c0350af2161c42c94430a460cba594c0351e02359c6d5495f896e2fd44b386d78cb6180a197c03510b2510c1af808d0e6e0cbc7698b290dae366c6a1849712bd350e01a94431da61cdc4328ecf097a301436c8bfe8daf00d4a218ed30c2a0d7c046873b07921ce41df8737039a359c76786d70c422ef46a189770c06192c3238e4505a23b4415d8bca9a871cec39c865b0c061b644b54bbd8e6e257e5fb86d917f91b5e21387371d96125c31b8bf712be2ff45fa86590dae19e491b4b29865e21640cd803528863b4c734872d1d8d220e020937490cb1adc76b432f806a2164a218865096e0cbc43686b11e7121b6310808d006a1cec39c81cd1e0221b4301864b0c8e394480f8efc90db25ac2858ede865f12e425b803528860cbc4368d8f1b561cac6d0486d806a510c6b38e7527f23bb2197c0352886023439b810d065e189c78084930f09219642c835f006a2ffc01a835f0e6e30142ce8967011a2fd439d87390b020efc1e28587039a124c310944d0c06192c324836d0a862f7c36c8c010802178a42cc35f006a377c43295d110b22ffc01a8737180a380c9764865806a12dc25c8de91ace360242cc35f1bbe216439c87370dde377c04680350e761ce41db8737078a07346f6833d0f0a07dc00e804d00a6180c6a184971b021fa43238dea90b300d41db85790e6e0f142c386270c564f7c6f48ded0a5612dc5ff8c050dbe2f4a401c1971bc91f5e44186a48fab4b8c39d873912c6180c328931b1c791176315845c861b0c3474947938e7219441b08712861b0c3440d92e30f26194498d8e4c8f271ce438887130a5e0d8489f8e4c8f0b2ff45fb86df17a11c6e73886fb0b020efc1e285871c0215341b78539069e2f8a086c057021913a677c871d1e2908d611a931e88bb00d439c87372886574437742c984623972127c2bb17810236231808d049e4ad4164845d08e211ac745445d9aba11946aa42c9811a118c12792b51ab221b4743424f88c6093c9c8835e849f0b24127803500ae05a4b1f42c9849e00d42bc858705925904293824f08c600d431086670c8e1924325808d0b020efc1e2858706620db42a1845d1d7e4f94732445d88ba35742368d6088bb11c423a8ec686bf00d41648d670b1615e426742c9806a162c2bc82c907920edc6af424f849e023472c424f811a024697a80911ab9023601a804d011a58fc9d2824f1be63aba127c035011a4e94026963f049e0cde6f98e92849f11a4127408d811a01d42c080250e76162c39c81cd066e0d7c757862108ba180a1afc08d00ee37ec03c8e4100ea370404a80350b1616041df83c506be0ddc11b834b06d62a9c5948101177a1abc2744337811a025418583bf00ea01dc03c803507920f1419b847306be0ddc1b58e49046e37f43bb834b0fae2a9c40182cf071a0b8c5de435f88c615e42c38df31c0a4e4496a937a866f)))) (q (q (ReplayFast.packedGroup 6 0x2cc09c86c308f211fc23395d323bd1b0e21690fb08c617d42f686c3235211cc33391ba8d8710b423684852ba646b2043c4dd010e1b0a3cac7691ed211b47b5476988f2119c7b946c388c617d42f6842d0d863dac7b984690f291b0e23185f50bda1b0c232847b0cce3dda361c4630bea17b42168f6908de199c7b7408789ba118c2fa85ed085a20f404388610906174423e84710912199c8d644838902120a043c4dd07c610b43d792450f8e35dc80180cb0cee134c4b3808711d206e44988a090b761da443886c2907b13741f1842d12e6021c48081b91286286c3b488110f5e49146bb90030cee1f1c06584d314a91f1e26e84630bea17b4216883b103e46a423b87958cce535a3b4c2472a491c5e3e394a48daf0bf41f594888c574c546f0462187263c9a274c1c903961fb226ec62b09ba1b5c2748a6b2cda15b63c2888289d318ac3c286210dae15b441e801d005603c438b876909d2291c47880d50bae3fca3b4c5d724111c5e2b6883d0e2e13a47638ec50b8a497238bc01d0056188407886d7107a291c47880d51b323fcc6cd85d524b91b5e26e862b0dae1da226ec56d107a16943ca871710da17442e784e90b76137449b486d8f2a1c5c2168ea48f2b15b43ca8861103f1ebc9228d77097a400a3cac83d0b4a5f4a38bc83d0b4a28bc2b6842d10c21e54361c81f148d16d606a90d48adb20f443683e30b4a10bc2168a230b6a35dc3d987af0f6e20dc43088a50b9e400c2b685bb0cee12fc51795df245a24da2dac0cb107a10b48e2886d144618ac2d2842f149a1b0c92688a3101a173c2da84930d6a137a361c83d10da10b47448e8b0e7a17d42ff86d90d8616cc92e85c70e22298c38091c28d8720f44368a230b4a2ef48d197210b6a1b0c38b4bbd907a10b48e2862b16531ad42494a4d885a471426986b3202d28be2e785bb126121b621691c51d163a244364a238c561da6216876912d7169439e85ed0bfe10b44808883036e59b493e86f114d6228c294877f2975258e4308db6907b20f4315486594d6137452a483d885a125441e80ad10c9257e1fd841491770e2c14148658bfe1cf42f686d70dde18842168865117623a436c87d523b63a6c74c886c91771b5c43283e3245a228c3bf81311aed219600e802b0c4203c421688f1148e03543ea8fdd1b221754432483d885a20f424a873d0bda00bc012801d0bfe00ac45d8a6b09ba57d43ea80ad1202220c07880d5036e1b6c3788fd8917759b40568883920206dc4f04865885a3f746c9886490db1754432c5d724b920f621685b9107a21843d79245103e20ec6bb924d2006032c33b84d30db2291a41ec7e10b4a173421684950aba20f426e88598aae293427780ad11f120f62ab8a6290770f8c3d792452b0e35da40fc7af248a3bfca5247e1885e17fc21893512b7e08740c192728f0b10b43b4c0ad09291c2e45d84ef126118ae3b48a3d0b4a1e1431583e3085a21843d79245294a49340a886d30a521c2a3c2c78507c610b43d792451aee400c06595870cee134c51447858ed228f421784310f7621843c28a2f21c628d42e3821d09c205b407d96ff12551e1621684310fc21e1429147e1910a03ec260892a8fab12e425b8d528f8f49dc80147958f5e4914a52851124991da60dd87688daf10b421885a70dae1e16a8985248ed31da451486218b5218823b4c8e307c6222c3db88a5249a1b4c36b870ba45a28ba36bc42d08623f1a361c42d08621ebc92294a5249a0544369852a8c57173c2dd892a8c4310bc21694ff09a219dc2f0c0cb1aa513a6285850d2a151376217842d086216b429195df09a21b4c33b80cb0e89120e216848708ea46a2220c511088110fe024937286bf184c3e3433182764c0c7f4432f9c7e178433f430d80ce00e498242c9aeda256a126c4fd2bae518211cc6eb1b6908d629294770a4d0826306823f1cb505de023843e82eb0a4411d92de821b14cc70540939d061cbc77c408d9dbe1cbc73a406d87c6499480140039e72000c316842d0e72073474e404180ca5b7201ac2390c7204cc41e40038082020c086835f0006023401a8e8700da3abc24b80931d66359c6cb84b904962fd2049c0031d0e01b4757860b021a01040418497084a0d7c04680350b16160439b84b70126346c5118bf51036093411c8e651c82380c4328ebb1d6e19a4319960080db01040018e8700760434046806d1d66184425b92e5103e21fc0bb8285087a05d475b417780063a1c086806d1d6612dc020803b011a1844972881b102e188421280350e761ce40e6905526de007430186490c960b2475f8e411d7608d41988e648083000c0208f3902eb1ad4761406d80061adc76140418006356408680031d0e3abc0208eb3009a0d7c046803500da365c0ba8e410fc20c346e041759e7200d4315406d8c1622040bb81751d6e40146e0404180063a1c086835f011a00d46b3806d1b2e0a1402084b926fa207c947879510ea54a46e08175200a3adc88c8249041239920bace41284208cc0ba430d826a4ca2164c6310c8e19243258eb71d7e390433486c3038e1da2104d3e925aa3c3a097c231025a0194a14410d80063a9a036c73b0e6e4d2a02bced30e523b1a001c00300da3b2c02b810d1da6092c12482331aba39a472293e90905043612582491aba4b54734406d9e72000c35a8ed68007) (q (ReplayFast.packedGroup 6 0x16e4350859509d624aca2a94af115e1f0440681b5036603ec0b694f312ba28d2465c7850b7200fc3508025085e00ac4d888e90b2a1abc46584050eb622bc406811f09c2171c4ae88f893631a842dc84ef007e1abc4d884050eb622bc3e092870e15286e72f84ef09e228a24c5c3e5131527061488fbc8a5744bc11990ee807f14ac01f86a10b322014203881e8443182c023823f280500fe217842d0a5600fc26795df0441252607d8fac8443164411086a114e21abc4e084050aba09a201fc5990d621acc29586a1085a00fc4a4840704d244d494d8a42807f172401f488d826e018a2eac88d0ba927e6065813c93e31c0c4f849e580060a9a4f0c3df052606aa4ddc00307920edc15345cb8b9658a24cdc221138125ce2628414926f55241b549018b2e165452d4883a266089c8b6481f844225223e3d541084514562cf86dd24b513761f786930e9907de1f79458815f00bc012801d005607dc50d83d50a2a220c48080af2bea1f1c44540af910607dc50d83d5015e1374217842d1c9e032c0d287c78f5e2044b2f452b8b621f1a28ac0870f0a28f210fd629108a14520fbc9e5085a07dc0cd8087092a28f20fbc99b13ca24dc4dd881f13c213742fa802503ee27e495183a1145e25cc29581fd20e507de4f084dd0bea17b4012801d072a25cc0fb821f0a5628bc839822720d528be2f685ff0de21bd4511c5af14131d8434994b49337279449b83a1133514ae21684310da61b6c36e8a870a5629aa4cdc99b13760b644b949e593ca2a1c1f4881f14121d84349874d296a16bcb4d4a09933624dc4dd827113ca2a1c1f4881f13c20f6c3b08d83084629541f984091bc25a5c4fc49e58e7a02ba49bc0af126e102c1f489e52caa25ca4f2c3e9126e207c4f084dd0bda0074015822503ee360cb0b8a552b4a266c07b81d701ba06647cc481f8616207a4eac76101f1274692795248e6b51c439a494387f6250a4c5c38f26c922261f2888892d71bec9ed452b8b5e14aa4a1c3d12cb6597a49bc761015d24c617c837d06ad2426381838303fa450a2b6d0eb04623d1a26ec0870ada1374543456d82a22424535815b010e15b451e4909885a10c42d7852491e336147254897a4c606a2446c6d90db62752444c2fd071e0cf2438c40906d521b651480dd130d21ae2028268907b0fec6ca481f8372220a400c4ef0b9d1f1e217842d298d0cc621785c509c20cc4012802b03763baa3cac22114850e369388d7a83b7170c2a2408783b6021c2b08087071a156453b438d88620e3410e46c38442242231fc40b25e110ee205927a815f08845434087887610b43ca8225015e1f1c12c863f229643ec3e386b50d6e1b0c04391c88faf16ac3bbc5c30bb118fe05784650c7e4804216881f0f8d18fe057843b0f2a10b43e3825908ca4554130863f04be1f5c11290e70f8a205c3bb86698322431231fd17308ca4612043c6690c7a021a1c6c191087505d67fd85391f4d02be21691ab08761e54057914f04b220f48f540af887602bc0ce917c815f21ac3ca843b06ee442c0fd842d235608941328175015e0ba48fa88290d6a06443e291ef2182205c31f92fe815f06440cb90c121020d2c057831510020e320bac42d2356186402391f50d6a1adc8f791ed05760a446a2817490d71e5421d825f23d618e412d917d044a17d42ff8191032e430484090190a5e1c9438891f290cb08bc8aa479588c617b42fa879510ca199c8f548658f2a10b48d5883d88f6477240fc6b721f51f5e216889700091e5621687950f8d1f261478ff68f8f1f1c8dc846923fd1f1e2378465238d1e5623185f50bda199a361d20308ca472a33fd6d311451856b9a8475091612048d6444188ce11cc7b7443b888210ea2eaca710dba2792241c0d5131510ee216843b1eda3dd42328f7a887710b421d847108fa46aa21dc42d237211ac8ee43318b8a468a110c4dd007e076e217842d086243ec2eb85d5044210ec2c7408780e60aec9da403f885a021c01f81db09ba120c23c8441090a46b412c914704c245bc87d86b50d6e46c48d78669066240dc09c856112d5120e220842d21f646a423f91df04c2097c12c917b000a453402386190906478c15d863f0d6e478433481750fae1f12241c42d235211fc8ef86b521f5076e26e8441085a43ec112846d08ce11cc8dd825f04b200148a4807303b61ad48df41db885a076c35b91bc83b717743e992b309ce0074216802b0c260a4433481db0cfe1f247e984af024203c2220c483085a1e52198c06b111100fe36184dd066211ec23287d508fa021c112842d08623dd48f5826104be09648be8897229e1104278803f11d2064410e8eb111f100fe09d81391fc200fc81e44418d861374198847d08ca3dd43ea808710ca59b4055888286631b0c04384dd23ba11ac2348f7b23fe097c12c800522aa110409c833110d64112220c6c3010e25ac112842d0ba221843d79245103e52946bb924d200600f406586150cee134c22088230ef2076c00286db13a2077c149898a8d8710b48dc842d2356021c26e846f08e2089421690fb1eda471c12c914b00e6191435a86b72396472415d888d0bb9021e26e8463004a00742168087016604e487d86c30f8e46e48d5846f2ba6471a3e3c7c708ca11ecae991ea8f8f477423495d323fd1b0e21684dd010e0074012846321f6) (ReplayFast.packedGroup 6 0x192c72e822b00e635e40ca8e0b06a6446a030c061048b3b0c3f08ee884831ce40f4c6490e210186120852f048a397403081e8848b043477c8241048a3c4c323852f0e721c440f4424f85a2093a122d01f1d8509060868ef91d86024c12282411e2618f412b882f0fb60d8c3e58e5c86c716042c3836284af44fc22f8e5d00e24e847054241803a09140868ef91d86024c0018e350e761ce42c087370b0e191c120896117fa4d9c3018f150c0a187c7518257104e44fc72e8363a7421e4c2a64257808e4a3c95981770dbe0772120c003048238d2122c10d1df23b0c04980031c6a2fe4120c25704c239746bc913f007220bc3c791fd02663b5a086cee9021a1c8c78b410d8126000c71a810d045a091472e93e91af104367618ee908e6024c3c98e5d04821c541a28363021a35d2120cec31dd211cc31b852f227e000c71a882d10f22072049c2411d06024c8728f170e4e3ba2049c0931dd10906761801d0482073c26c8e83000638d439d83c90e720edc1e283691df2192c301861d0c3e186cbd98f151c123c1c1538317052230a21b4c2410e7216041df83c50b0e0da4437836e86d309041b48ee284830d1474180031c6a13646bc82411cba3b0c9d687d906e617947744609979a0e045e744d989b2397439c85810b0e182443785428c133ba47618801103e3a0c30487271e2d207e7618ee91d06000c71a83b70b020f142c38e0b0a8a14cc0cb8def06720c546604801803a073c39d873908e6119c77c8ea30c96187c30144d99dd2000c71a8e830322382c76184d90fc311b476b47958bce1c423c2c3bf078a1bec1b692e08e17000c71a870b04763a0a385c0031c6a08f40cd8d788d870fe41ea85992bd606aa2ffc4fd0a4517ee00e82ab054e02fc95545ed803a103413b82fd24aa546c0d187472c1200c4b9b96448bab0f041d9833881d3007407180e8885f007431385f8874f007409480628663341466589431a5d02be05783311fd212dc7ea4331897612f48dc40afa4023fdc25c91c8810f0e9c20a401d8fc2007201fc3d1186900be1c99106803b00fc00e80871255007600e802f1c6500763808331015e007401f8a350ac2175401796de81ef0ddcb1d403f807e138c07d80f72a0603dc01f842f2b7e00741fd8331015e17b42ea85f58aae365207bc03f09c610bcadf80f7003a25b417582df11f204644d945ed8e0224f2017c0fb005d17766db885f247a13162dc84c48a430f5497e44c58e02524200ec4c50f0a00740438a02898b007419881c088631bec6c6438f8b3236dc26280f2858f14e478b412fadbe0af413440f387aa257a015c409071d00962ae94f8803b00942fa801d01e64a8c0dc802b0bba175419880af007e17ec2f685ff0842207c361899b2d420b1c08095311c661c9c81782bb204503ce00e81b9005617742fd85f50bda17fc1cb96a1103e1b0c4cd81011c66574c816401d8bba03cc01f85f50bda009400e842f08164cd493d80fb025e207c2608e330f761c0426f8f390b06171c9ee951f14fd04be0798277081606e42ee85d5066202bc361812f09e203dc3ca402f807e138a015c1b901e617741f3803f086200ac99a961701f60e5c0c9881f1c6608744f8402b8bba175419880af0bf617d42f6802f004a00742ff802b2d42207c361840713360404a988e3305c21c8c393870b20a640d412b85208e1717744cd80f3050a104401f85fb0bea17b42ff881f2d42040482b9043252e40922eec0f300561a4c6c1876109ba28bc1f381b9073a4bdc9ae84228bab0cc42cc80ae899716e4400438f871e50aa216c42104d90eb645482f3847608fc113913c83eb101c1d6412faf6e207a079c1b9007e10b407995dd202d03de21686652e9103ce19880af03ea03cc0dc8a1a81e707d42fa85ed10b2199c216870b01ee46f48f0885903ea17d42ff80f304c20e547bf871308d627a400540f3885a1c2c07b91bd025e0014023861923c221640fa82f304b23dfc2358067099603cc4808fec85e71c2c07b9189085a46f409780050c32089401f921123c24564039886d0bba1f4c95982f30baa3fb2436c263025f00fc38580f72422478431e842d237a21640fa82531bf245647bf82bb08d600ec4d6812f01e60b4c09b8fec81ef21640fa86b7010e007401580f710da3fca079ca29130e007401580f32686238a385c67703ea00fc35e8761010e269a2ead36909c5120e2dc94ee83eb06e442c85d50ec2007438585ed0cca07d4002801d005603dc7f9828f090623122eac01d005603dc19880af0e16118c4d888590cca37e400285d50bf617b434f88cb110117562fa85ed0bfe10b40ca8397073a066c38986f10a5215242ea89f12429220601f842d23123f0c8c591710c262202465c5fb0bda1a7c21689e50476232a4f2d201237a3fb42ae823b051e390a4d8c42d0929240609b801d005603dc09e4859807e17ec2f686bf0d761d8434f470b8e160fa42168495007e17ec2fa85ed0bfe138c3c296a10ec2102c0ce84228e1710b424a8331015e00fc21789012b7e138c07d87850e16216472a49a79452261c33e8a4292ef000c7b04967879227924a8d2710ad123a686d82311e79232e4b389770cfa254201fc03f066202ba163c4050802269a01fc5990d5e00fc2dc86a1258e52bc163875a807f00fc46588e9010e28a2474c8cb0d5e))) (q (ReplayFast.packedGroup 6 0xd687b836f0435000601a805700021ce42c0858710de4fb201ac057031e024402b80010006063c39b8061076e0f149f6808f006a4f0c19c9344806b000c032872f1ac23884724860d007200d47634065800639b47098d511c72398431c8065059a090473c86b30119065631c9018831f000402b8191077e0f141b58db927d905de39c85790e6e161c37886f30c521492049c6f3268a149202bc09300ad043673083171d35028e00e976d2b95022ebb982c8810b000c0428e131c5e0c646e74085a5de0c5c18d8dd480cf192c12c959080af000400183b7078a019c02b966504ca01e4042808b067200740018e2507920edc1e28587032202ac0528e01029e00c40518da1054a0a3c55c81311d95028e05a8edb1bca000c71281c5017e3724034938f1d2600ec2ef8eed05223b2c0958ab88117065c033408580ce000c712808b1ce1015e03380031c4a39c411d8057010a022c5e84085810a019a02bc06700063894738808500ae022e18a8802810b000c1db83c52b25015e0018e251ce208ec02b80851d25019e0018e251ce208ec1db83c51aca09b4033833b1de60c5c5e8937100af000c712803b17520a44147805680cf000c7128d6504da39c411d8eaf1cb2019c4b080a301163a4c3428de5021a3bdc0c5871a821b00740018e2500721cec39c86510c06188c1af8eec8147000c7128e7104760f241df8e4d0f0a3bdc40c864d049e3bc2045c0030e720edc39b83c5278618a419c86f080af36842ef8eec808f000c11f82331c1d00de2d28282806708fc1138e4c8003067401b803b01260184001804700ae00040028e251c52352470d81330496019c0f9803320290006001808b012208fc5d78267014621d443992b325c61dd40008039222a3562051c23f01463a9c31b881c814708fc104881d0dfe1e4c75f408b9d963bb46b28eaf0266184c11e84710619015e3598f38808f000c02385df0d66015c0028e251a92386c6c38e2d04961fa202bc28f1b42366c69f8d97026621ea023c003008e015c099808b1c523bb443d8eb28117015c099804500aa000c1488e251c36092c033901480af000c6a482911ad1011e4bb8ece808b000c022810d1c510116148828f1b4900ee00183c9076e0a942ef8966806f024c001803b1c4a3b2c7498619006e0a140228d6508fa04cc11e830d1d5d01161e483b700060a941428e250c32011c02b8e4d044e4b7c3e6882103363b6c6f284790f4100de049803b1d263b2c01b80930076011403080a30006389411e8d65044e39340cd8de500f2073c74983c9077e15e42c38edb0a4a1434628828f05b2368464786b301160b52051c09300763a4c0018e250c32011c022873b0e7215e439b85871db6028c34f84af1c46208c3bc81dd06161bc477985230a160c2c39c87370dee348436d8ef28147024c76d80031c4a186402385790e6e161c311950d1de64e244118779297e077201dc04500c2000c39d87370076001474580470c3208fc3598ed10c66028c6f99119044221d4257928f25661a7c0bb81dd0c461424a5f8ed28147000c002823f1d16011c1428775256621d46f991188077067401d408b803a01241e28587017e5d5a01dc061008a022c23d803b01461acc6b640a38006352411f80470c161cec39b86332232088443a84af251e4acc0bb882903ba0a1434f86230dba35c201dc061008a022c23d80030b1616042bc8587007604cc12580a30d6638b40c7940a81470184099887b049611ec35987891d6d022e0018e17033a3554099887b1d0d015e00e8049078a161c0e7819b00f24e740ca814f290d011604980030792162c1db85790e6e0a9c26780451d16385c7498e97038a184c148823f066e31546278985175e19e425d8d9300ae099c6aa879300723a7c3ba86350dfa028a02bc25526d238f40458dbc808b15e42c584cf0126000c11580450c5e095c1228057003a0914001873b0e7212dc23d8241144a1aec71786030c9a1c74718424580060f241db82a70489095e00e85790b16133c00183c9076e0a9c39d87390c62180c12b8e251d960a4425b898884af073c31c8df31c8a12dc5124045812608ac2bc858b099e000c1e483b7054e095c02286350c7237cc16384b7189e0a4471887931c1d0b1e76a87931c89095e00183c9076e0a9c04982459c4a3b2c14884b7006e313a022c5790b16133c00183c9076e0a9c6f986110006090400284b7189e0a4c6c3804504960b9c6a4813b1609011600187370cb2500c43a8045251e373c21c83330a121bca120c611008e0a44810422b80061cdc7678e291dda011c30c823f08f608ac12093f710ea4a3c959817703ba142418586f2848318d431c800b0f263942115c01d1dda000c39d87390c5e3c0411586310c72180c0e78e508457000c7148619008e4fdc43a928f256605dc36e81dc821b0a4c6c3409388ba01860018e351d86043477c80610e1637bc1228ea30c323ba423387a110364b8c0498e5d00e644fc9d1852f04823c5a049c0931d86043477c80611dd21c2c6f780031c6a0914751861908ce1e8440d92e3045635e428685870af214949d0836327d2382c1638d1c8457000c71a822b0f1a39743c98f16848b0074761810d1df2018411280930c3e190c78b86410e1637bc0018e350e761ce42c085871dd2150c298824504ae28c441586030686) (q (ReplayFast.packedGroup 6 0x73420f950b234a44cc0a8906684830cac12087e983a2008c0e987e1879a1f7c0314241883e0cac12087df039a0a4c4e047cb85261f2a3efc01b005204ec07747cb85223ee2195c2410f960f9420e976d0fc21f7c0de832a8fbf0f9420e976d0fc2006c01487de8fc317bc30086f1039e07344a6835b0ad91f7e14987df037203ba3efc1cf039a0a44474822f1f550cae0e781d112ea25bc0dc85a5117a53643d69241121616ec78e832a8fb33d2411890ee8f9707440e987a5879a06e43ec435f86be278c36e8a6c8e8b073c0e68f4086bf1b6c36c89d28483001c937824106bd15b63d2856c8c2b073c0e686148a57073c0e6852a8c2b44ac11990ea86bf0f941af841d083e1d143e581b9039a23040c881d70c2a234c1bd91008f970d7c20e81cd039e0eb40e88f450d620b440dc901a8e8b06e4466435f86be09141f285ef0c02107c37887cb039a02ac46087c70e8a0a3c89947cb815624121afc1cf039a0d7c122c1b911790906003926f048209121afc41d04c509163cd824506bd1e6e0e781cd0f350d7e0e781d1129a0b74195cf0d12a509061f2832b083a048400d802901de065c0c881bd0c2a0914120897512ae25bc48587df1aee0ffc2dd812b27a50cae195841d2cc90cae1f283cf039a0d7c0988005051e06f4195435f803600a409080ef04c2073c0e981cd016224dc0de8191032e1f7c1af8a830f961d121afc4f1147e0d7c3a247df839e07340028fbf1f863e943ef8f9c865726744cb832b12211f7e18a91b68fb3006c011802901de018a3e6c1d103a60f9c881974507991f2e4ee86db15051f1e48286db11991e9611e82271ead1e860ad89548f0f0f9c00d81d1039a00a43c391028f27073c0e9932a8f1f02acbb6478d86f2547cb1347698f5e491421c4615839e074c438458d8b7a5244a8f88aa8af316ac6d486912905133e3d29061221511de332966486bf272c36d8a3e86b725ec36d899c85df255436d897484970ebc1b5424585ce073c0e882eb05c226044bc840b1e190906069894c83db02940f0826283631bac44d416384164afa094cb231e323cc40968f9280ff1c0c57a405785621044142807f0e8e015c205951b04ee0f941e19609048a108c0b1833d0672077c35a8129285a07342f6933d048217c49ef933d03da06c2120c5f1000e35cc77a8ebd1cfa11dc31b885d10ee0bba0f6c6a10b0616246d9963902da15341208e0703da2f9a120cc0f03db1b8c10d407f80ae102c13b83e524de494c12581ed06b6092c205805704ee0f9495d81632a36108c150833f0c46090409b86b3048a353c03f424185aa090416741eda47207b4029835e86b7092c065840b04ee0f9495d805724de546c21187610ec639dc10d81b7266a091409b80ed2aca076459086d30cee1d12125c05724aa102c929827707ca498415281eb04960b3408d9602864f06dc585424b87ca09dc152840b00ae427c31392bb24de086c99a807d0875058e13b805707ca102c0b1943b0e8e0f320b1c0570816546c13b83e50846014412286b504ee058c91c83e50816015c19383cd025215ec125858d099e50b40f68051093605a422b424b881609dc0b1923907ca015c19383cd06b642620b1c0570cee001c92a840b04ee058c2f3869b06b60b3c12593c903721e12220c61527521da42208f688497058c30d81971d1909262bc824b0492091c7a1424b8af243e41258f3c8af308ecb0741638816015c33b800724a60f94937805106bd015e1f283c50e6e1ce4001833b00ae259c31186ef07ca0f14001833908160f2402b82a52c12108c0b1878c80af06e41f283c500060ce419d873b0792162c39c857908161e3c02b80f505aa0b3c048822b2bb51e3e1f283c500060ce40a8833b00021ce439b819702d21bbcbd98623284a1d440228bb9291e2eca3c6c0030792259c15286b304891e2617e85ed0e72000c4b3822b06751e1600f801501e11de62a995468eeb38440d947238b4e110c94c85850a491c760b48efa8e370bf41c9833c8e33168c06a82828e170f5445588af0f5e1f04b3981aa8dbf0f04b3c468784fe1a1a342c7370a59145e2af84350b36145a341d4f309c619e60b686a11b65130e2cd84350985190630e92948c6b51b4319d23501e518c62cc8db68c3316ec78e442f84ee4a7c167926d085e0a92308c3d5112e03ca306d2412461182e3d79245294a495c3a0429f87da1d3a10fc59f02b6087a14dc29b053e0f3204ec0a7013a00c2279c46f09e64bec88a401d817e014400e46039bfe132426944d7867e37fc26b45f984ee368c93d45e5845619bc370869e8ba705141a387dd0f4e05e22c0c5930b99142e44c88a324821dfc0da84d9a94a22446bb43698b820da222ec7ad113210e66bb9003019619dc7134369880e490491e84c10eb60d8e07d86a11c7502660bd817f01d1007600e809886bf00746d74337803a47ea199c01d2acd0c3600e9796859b0074aa742c9803a358a163c01d1d39095e00e938c84ab0074878424f803a50d2122c01d0e3104a600e8128848300742fc422b803a1f7a110c01d2929086e00e8e6e82cf00740b34209803a53f20f9c01d0ba5077600e868283370074a7d418f803a521a05dc01d2649024600e9312811f0074944408d803a180a018c01d006101961f287c680c3165c91d405780a202ea01cc04f08a5) (ReplayFast.packedGroup 6 0x25544a6885d87d62172437c1d3039a4e020b1c39102c521b61d783eb03761f84bc5485d83a6073442cd517067518d60dd89048b1b1eac3d64287850e0fec30085f70e22073c0e9858d06ee0e1c1b8836d02da0ebc023891b13ae51b491f95c6808f074c0e680468b1b0fec2c6863514f516361fd83d5039a169442c85790c221b4c36d81510b1a275a42cc3fb0c6916361c9833e850f0f540e981cd07f60a1c079880f102248f43d7924528da29ec0368579294a35dc93386770da6054406589d70682389c1f58a4901ba2642143c377039a0e041c589fb13da255c380858d050d208e482922711d9207e4078801a48248f43f447df83323bea3e7c5970f970f5c1c389d124f917f6945895c8af357a420a4241850e0e643ef82410af21f2c14385f70f9e0e7c2fe477982e61de22fec3d5005a008c0c4881d06ee073c0e6819d0376099c32a8801127e247c49c85570e0a17f2400c81b14e620044fa481b87aa2082400c70502e624c4867855713b91f7e3ef82868fd31304a0d94ae8fbf0e640c985f70c021c4c2a442418af20a1c02281cf039a0e640ce81bb04ce285c2cc8a1713ce199412089fe8e6b1eb46f04579850e0e7c1a9804511b21f2c369828706ee17bc0e7801b0c02073401480ef0732067446986f104ce195433288df0af223f42b087350a4115e61fa875f0af21fa447347cb90020d4c143837707320e7c0cc819d103a1f2c40d881d0fbe01140e08823123627744e185bb082a1dd440a8173101a207c2c089d290472074411891f13ea166420a8811102a1ebc406962912ba207c4f5482385f2208c49f96cd0b3224cc20a85af0a4e205427e880d12ba24e2411c2f91262208a2c0c55d0b01208eb66881f14ce20862dd8599082a0a0c40780cb2482200c0da481f8b5e149c27e8a73132216ec2cc84151bba2054524880d201a17342b08a30903706ec46688d3116e0be449896cd11ea3bec47647cb903606ec3e5481d87f20fd448f481b8fbe10544089245103625ec933899c9037105440a880d10221ebc40d8a8313c616644ae8ddd2c5229ec52b957d14d9206e20a88110f5e16944f0806c8f97006c0e680291182234c07789050f8e0fd43e5806c9033165c2e6481382a23bea401c0fb02792006143804512460ddc1cc839f032606644f389c705f224c4b668a11141613f496785268fbf0f441e9897a8f6b16e43ad431ba0ba433418d909c86a70a1c1cf83528ec716ac391c75f26410d4e1a9828706ee01140c987231302271c4f382f92d9a282c3b18a170f4b53c49e087ac8ec7279c4e385f70c02248c4988a110b861c4c9bf4723839e07341438353033a099c0cc819306ee1d8c32a87230f4a148440888130f5e1df439987b509fa0ba44cb85c31df6151c36986fb0e611ed6174898c8e6758a46e1897a8e47048400d802901de1e942908723101e204440992410f5e1df439989911b86297a399c7051db21ccc2a989328f4b0ba44be472387ea148438c880f102649043be872305d22642391c7051db21cc439986d30ab21c8c528900d14711c8e4968723124d1d8e1a982e912fa148420bd3c1101d0d4e1cc828783a65994bb6878f032202c414383531b8e5e2a1a9c1910caa073c3d288d31182237c1fa838107a61d8c47e8561227642bc1a984168ec7234c1c083f5118206440e688b70fbe1d8c0b988f50fd21ed447347e99bba23023dac5c30bee18042d48da90d6e135438994e48f4b0ba44c1897d07ea0e043d289970fbe1c644c48e370d6e389a3d2c56109e24612143d76d0bee07343c78197008a18040e989810f4a279c3da89230fc20ebc19c8713138e170414347e1839e074478647b591b20b744d547a58f1e2364bb68191039e074c1b88dc712461becad189aa882f105c20a4763a12a0a3c7d045fd8e66224c3c092fd2a4a247a20bd4710e650916b0380f2808b105c1ce80450c0210242fb87130bfa102c0e787630f4a0914484894c8f4b073c0e689530e060e0c8a1822721fd091616c82dd04891e6e08f84e28ec75db420b81cd008a0ebc0e995928bfb105c0228409075e074c0e6897d0bfa255c1cd8339032e5db22fec40908160b644d24417808a105c20589151222246c13883d90812247c16c890b07e60be42fe88b7037a24fc3da94f0882f01140dc85c108120fcc2fb8601039a1d8c3898417037a1e6c3d287e1250e0a1c46047e185f21eec3e096af115e467c4cb47a592fa0b74469479b92f60b744664763808a102c4bc89a10812102c4d285f70c020734389870306fa1d8c0eb895307420a1a3b1c41721fd17f6055879a88ef0af415d9024850f1c0c1ec837d0aa20a1c87f441d84e20f642a8432b8db6246a120c56129f10116120832b083a06e423b80010bde180439b86f10b16006c01480ef008a034c2fe8dab25b20d7a23bc5ef0c021cdc37881cd0f8e233471780011e2a075c21084771179107619585ef0c02090439b86f106b63c543b181cd065617bc30082410e6e1bc41ad8e2f039e395c113894d133a00044bd89970b2e16e4332927d2cca22641ca923d23b225f2195c241076e1cdc0e981cd073a011e19c81692b7900ce0e781cd008e00cc712424183a2074c12083e90f490906120832b03a2008c0e9841d0fc1107e0e781cd1105090619587e904820f944ce85ef0c021bc41ad83e512f6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x26ec39d929f04ee0b3c04886250c3608ac33b95090f1208543f086a10f9e362408682ed07a202140a8818b06de1bec1fc85c10eba22ac3d781a485db354c5ec410d850a0ac40868bd92c722f3a086c0030242043409d82ed0fce1fac959837310520f241e7841f000a11ec7da47e1881a0ec41818305031e10ba3e7c40d04ee0b3c10a873707de1f3c0c781a12c851f3e1f78737081a09dc3a392c5085d1e261f587888f270e1c023477982b61842164c40d05910a6e001829a8a170ffc3bc410d821a142a28ac15b0a291e3e20696ca8623198c188429580060a523c3c00310a91dde2d387768c2b0f9cb0b423987da08e22b6c5b1174d093e1dd824e8a971a24784450b8006385a20fc0031a910f3e0018e248793000c70942c99f760b2219bc3fd265d0cce0b2950486570b1c199431787de4922188c39f28490bd61cf9560849f0f2412742f3a13214b215bc4fd043900fe2b0803e856b171c89042b3a8a60a8e9668aae840358ec407404792e61732016c0eb2ad1006e43b8787054621dc0e881cd0036440c1549239079e0fbc065832b005a008c50f402d8656032c143804705c60fdc16f820101d61f841bb802d0196073c0e68d770f5a1edc452924d06220c5c3c582b3056a04dc8084201920a16940e1c3870505011e4de80238b4a35dc3db88a524f9006e15188770386008c1d783f303a2073415280cb0cee1a4c34a801b040226f44d783d70b421d0c4528781082a0ddc1c3804713410806171890511ce0f5c2d08743114a1e0420a8377070e011c466401b803621b46a98377137a0b7c016c78f12e900a639b96a8804719dc0e881cd0d261a541008287004626f44db8d5301960a941f5832b0f9e2452011c69307ee0b7c01189750f1e0ddc2a5402387ee1a4c1ea8677039e0734801806d1132228c1bb877f10ba5294195830f062a1e2c15982b721de1acc874401b850e006c011802d0052295c4d795f507ee0b7c731896506ee1e3a100c201135e0b8c4734201800e17dc2f781cf0c02074c0e68201066e0cac17982e307ee0b7c482806d117a1e341bb893711a50bce4de88c704cf03546a9420180020fec10089bd118e0f5c2d082eb0e86254c45286650f025d7cb32420185c60b7c48288bd07ae168433287432cca22941bb8f02838721dc0e18693019619dc6a98a1e838721dc0e881cd054a21dc33b83ef143e354c15183eb138e400c451877f294a1a5450280d110e217bc0a9803d1356073c30081cd0de21b6c0e1841f0ada1adc0ce82f30c29070e46c88b5039e070c0e6895b05ea1e3c05582670fce0e6435b876d13ce08048b642a390ee142c3c98923039e07440e682a310e60a92151c1cd10f619dc06582a31aa6569450f487b9246073c8818873875e567a438c353143e16841e796690e851e4e43b878783721e1a285c877039e073428587930fbe0fec2a583770f1e25d4485887110e6599c3f4454b87aa073420a88112a3e152c4ba8945015620823f0c01b004600b4014828310da1664afa478d87aa1e323c9c1cf039a1e4c34a85f98d5e17e23c9c1cd03a2584415283af0fc1142e1ea81cd10f61f7c4a2828707f6547c49f88ab102216e4a48850b082a1bec48f83770f2521ee0e781cd10ea207c1d78377045e08ec88183ad0d6e43ba43bc1cf008a2604120894d05be25e448883d510ea207c206837f12f9207e40f952490eb073c0e882d1059e1a844a4486f9ba61302436c5a3050514ae0e7852b044e08fc8b44823839e073440ec8e9044e08f47a547cd8f9a0112409c37905f25ada3efc3ef2b490d4e1a987c787de1a4c88147a1818a06da399c59f02b60e1c30846f787b6222a1a9c353008a5e7417582e7130118d61c0895686eb073c0e986fb0e061c044f38a11030610341ba45ff87aa168c0d4454b850e2a0a195c32b138d142e1f1837f08290d7e2aa8dac86570d7c284828713ba278c28585990a960a1c4ee835f0a12278c285832b07f221da2a5c7210e5a20f2285c8b30386542cb9688992482246c1fc85bb036a48c403481410a150d7e143835f13ba278c4e9855d1ca50d7e016801b02d60a1c1af85ff15050d7e1af85ef0c021bdc31a838707aa152a31ac15b0aba422a2ffd66d14cd0d6e06592ae85df1b4c4094287850e17dc30082ef06b60e4c2ff87130b865af22ffc28705de0d6c1c9881d06ee0f542f786010dde18d453685a5082a20443d7924503520544437898d05d217fa31ac5ef0c021bbc14382ef06b60e4c40e837707aa167c20a88110f5e06a40a8886f0e66267417486348e670a1c177835b06ee0e4c40e97148bff06ec411435b86ee17bc30086f10fbe0d7c1ea835b0a9729b42bc83f912650d6e1ea835b13c658a4b6687af075250fa1adc3d50af259b41fc891a85df17bc300886d0de20a1c1fd887510ee0bbc926950b114605443bf8efb1aee032c1ad966d0a960e2c39987a10f1e23322a5c1d1039a0a941d787e113420ab448d435b870e274a177c28710da21d42f786010de2170c00d81cd00520d7c2d384fd0bfe3bec0a894a50f6e2294801867705de0d6c1549103076a0edc2a581bb01e10bbe17282e905de1e3c3e348778b4a0f540e684150af201b414188110526547c1ad487593c60e1c1fd85c307aa105440788110f5e58a453684fd1bce2512436c86d008d21cea8f87ba90e3) (q (ReplayFast.packedGroup 6 0x3ca2dac4ed0b692176477859d120d21562e08808909b0d4c520946f1309200621584290b42530429d45e1901e59da29fc5bd28da213429f4353837617841a98763128d1fae1fd87ce843f1b7410f47cf8856109c2de87012bf651b22f0c7cf0fd50cee221833b0da63b047b186770bc24b623e7c8010f9e0d4c49d88338b4a20ca400c8550f9e0d4c27e85a505d22004489838b07020e1c4868921123a4d44058950f0cca077c9a448558f9e0d4c1fd82e9126a244cb369715123a0e2c1c082e3121a2484abf891690930e04b8a483387f610ac21485bd10471fc4455946c90030fec1eb861105de15e23f5c35311711f8636987430cee3b023ecc7af26a51f3e0de8353124916d621284292ab6168c2da453f8856109c380853e8f9b10ac21485a3037620243d6946f1bc2230a1a9c76306a512fe41984be8cab10ac21485710f8606ca300d3cb2b7d14ee1eb952486a70d4c29d85c10caa18042d2853a8d9749043e0880f115e549439394908c0310ac21488090fe22264455957b0e3e374229dc353037606f44838a2107f210ac21485c10c0206d478e80fb137e1b2c29d85708d9717142d1912114b118062e083f924821f0440788af0eb21c9c079435386a61b2c53e85c30c02169c27e8425084e3aaca308ea923561f342c746018d96180421386cb14de47741fc859f0376241c1ea85c1024b10ac21485710f861edc0da812503551f360c0817d089212ac01847c7837a284a3c4c34b229d1b2e32a859d0d9606ec47787458b82169421584290ae220243db845d2ab62912398c0ad033d1b2e1a985c10caa1694365471d894e059a365c42b085215c440387810f6e228cabd96b324fa1b4c33b8ec10d961c740dd89cf2ab6233a365ca4b13b215a40b4899307d6148438d89ee8cab17042158429037606f446d85a50ae220243db845d26a6281a2cec42508561b642ce92eb1af514ee3db81232f890d4e2df842b084e1c0429d8849068e0d4a300c1bd14410d1e1a3884d155d17ee1eb83f91bb517de1f293168bdf078c330826c8bdb06dc590456784ee0ec418182a724da014c018452b881a082c168881f07820ddc86c44cbae4e34ca20cd241247a21ba1dbc241072b4a3437b43758b42132a1a9c42908561fc213ac1c9051209d21a3c5670aca1c0429d433b8b5a542c9268151114655347cf432ba12e5752193c59727f6467a186c40d072a5312163c3fb07ae394c2cb84150e4e1cb490f92b084af1a5494242418b2a132a11fc5350a6242aa11dc3271985080e2e293d680d742ac85a8531215d007615c806b0405006e00d801c813b006c04e409980360262113c01b0bd9088600d85fa81d3006c074421b80360caa104c01b061907ce00d86ca83bb006c16341d38036095a0e8c01b0441073e00d821a839b006c80e41678036059a0cdc01b0411063e00d81f2811f006c0ee408d8036066a045c01b031d011600d808e8067006c04640318062006e1ba80330372006c02289c68037074401981cf0116073400d83ad047608942fb85ef0c02074c19c833b02d21bbc33387610ebe02b45058a170aba1d120e8c3af076e1f340e7808b039a006c1d6823b03a21ad41688346808b00cc0e7808b039a006c1d682250bee17bc33380ad0712208a019c78901160114120401b803607340e8823b044e1adc91c823f00660dd4045824193020b9c46c423f8bee17bc00d808b044a089c33380ad047e06ec11d86b700660902143c0ad0189090611d8375142e15743b295c3141508fe3a2808a844f0dd4019801b0726279c2fb86010e261c0c120808b039e089c11f91668483022c0e781cd225a08cc876401b811600cc1ba801b05b226ac491822504820e8a019c23b011601141f3828722061adc0194287847610643e6423da0d21614950423b84761f1c1a982870bee17bc04582250a56199c056808b039e1954113823d1eb1195604581cf039a1f62143c0450116236417288c084771f3c04581cf039a0a1c32a822f047643ba32ac08b039e07348808227228918d6117823b1e750dd61ba808a868f022c1a3837585ca006a1a3c08b13560b6400d428786ee022c11285f70bde006c29582e505b219543338a1f13560f8449183751ba222ac45692450efa48b42b48731141628143698ec9050d090620688748117022c3c48240850f1b6c4e3408b81160a1c4ad87c700890a1e48581cf07aa006c16d8953103e21d420686348117242c3e7895b12ea073c14385a512de07043c4894d01160d1c16d829312a65acc4008898868f0fe42d28789129a18ac4b285bb07ae07340d58d530f5a1ebc33b924110c2550c91881b50b9a05b407d8291027a02b4084946112d1022e4ad83f90b4a1e244a683d7039e074c065813b0356354c14187ad06ee4904918816d0516022c9a0878b068e255a3e7c0450f130a1400d4751a50e490422e442fa47a49042e0842f036519be90f8aae8afb490491e95c7085f51fc6e8441fa9ea2e421e7c6bf0cde1b021e4c14100d21d9a1b9c069016e38721b2c303296d0bb62bf857d25b255cc950429d89fe4ae2115c61d0c361d2a086c29d05320d92048d3a509a502164dd873b081a4a7c13b82cf0e72024430d83b7085e021409d8750810b1034a8483b70e7210bc13b89bb0cee1f3c6c480850196354c59b4085876e103439c842f0196) (ReplayFast.packedGroup 6 0x1a4933950b114605040ab877f02f235dca0f87a6868f1eec4558dd12b8e1bec0b6802a824b16942dc85810b9a2c5c2b0833b1611042e3d6885f113235dcac385ce810721a4008c7810a41003e055813c8013020c2cc8011001e002421584290b72541c1b1931111561eec43085cf084e14fc1a3859d295e16d420384c12b8e37440b686fb0bf6467c4f7817908120e5c11c836f0f52276417b879d07b6202c09282c1021517ee21584290106541c455859d0baf374437d87bb2b8e05b4a5786550981167629f83470b5e109c0418599085610a42dc931106c61edca8388610b3a06c448e8561123224a40a89463037224bc12088b88b3b020c2cc842b0852541c430895d12750d1e1a380830b72166421584292a0e4c4440388a30f7622aca5784c12b8e374435080fb02da1bec9ed85710bf50d1e29f80830b72166421584292a0e21842e7880711460d8c3db9311128e15841f183471aee4934ac3892902a21b4c806892e8ae31c7c926453f810616e42cc842b0852541c98887bb1156175c2ce94af0982571c6e884bf8d4212fa213c427010616e42cc842b0852541c98887bb11562494a5785b50982571c6e886a1142612fe07d816d12d5109e04185b90b3210ac21495072622204445583d507f64ac4393841486c7020c2cc842b085216e42b842ed89fa5ad2041c08310660bb21a7c0cb2ca10bb604182ed14320fec1a7837706c603cc407923d0e4a5244a36859f0df61c0c53a8a692c5e27da1a7c34f06c7020c4a0434f81060bb450c834f12e20e2c1ea83fb0eea03cc0b6880f247a1c94a48946d0b3e1bec53a962d14d10d3e04182ed14320d3c4fb83631372109c47f8941097e167c2d285a314d22a1452982390e6e277c391894314e912fe04182ed14320fec2158429100e15c445787c31bad109e04182ed0f9d0d8e041834f13ee2504105808305da28641ea90d9103e0bf41b1434f81060bb450c83810e0618cca4842ed83720bb21a3c42b08520d3a176c08311fe020c25f8a69107e169454285a314a61cdc1768a750d0a160c29242ed810612fc534883f0b4a2a1429f89f70472277c1ed87010b46294c2138941068e2abc7198559115603ec51d87af05da1be229fc083080214fc0b98940907f020c4a084290856020c41f88090f5a06dc4ef83db0356032c37b8a5329b226642b887c3250e095c4dc483f810620ce2e08940897f020c2cf88330f5a58a425f483381061c944a0483187aa05cc2df87749003128c96c47eb85f20df4b6647cf85c628623e3c71f0e8114962d68524897f12fc4ef474b894656fa3a2d23d0bf91c96215842910a9146e29a91b4831b13f410e81810306171c2a1818d02ce125424d81a30956439428d401b89fa3a5425192a100364b6232ac6a10c0303ec9ed45fd8eb61d6435086fb0c0117ee2ab8a7c8baf155c2ae8a608b6b10ac2149213080e16d22cec55d126912fe0db81b911fd123e37d962e884b14b42518739000241a4047844329cd0d8e1c389de86b3165c2fe927c86a712448f541fd83fa0d62041c08306c606f42128925084e020c1a98a010ab20d1a21cc15111110d8e1b180830f8d10961b1808306a6280450985590856109c21485bd0e02212a1b1c1bd01060d8c503808306a628040dd88db124a13b42e085a308490d8e0418353037a16a42e1842b085200042928a0d0b3e24942e088070ae222bc3e194af06c61302212c425085610a406a84be869f52942d2911285df49143d794a505de4932041c353069e020c513842b085206ec47089290b8210e4516859f05d2202422e884c88730d3c1a98439146620cc4a18a41139a12363af80f888730d3c1a98083144e00042d485c30a490d3e1a78083087238dc4974439869e020c497834f08720d4c49a855f0b3a19544a344398b8a175c1a980010a4a0d3c49d85590fd50da62e1937e869f020c2e2834f06d229142d385d90ebe29642e085a50bf50da6041834f0b8a157c2ce8a590b56123a1a7c5c506a616a43a58e370ebe00041a785250872157c1fc8425084e0f542cf85c106d20494385880f106212346e8872501e510e63a28a6e869f38dc3af83f906d20d3c3d68899087229f2292c4a3129e13f40d181a10a4a0604a30452582ce00c422785248e9706ec3a547cd86d211723a5c74b11de157c3e6474b8a120da422e874a8f9b0d4c32a885c8e9716a41fc81bb11de241c1b4834f101e23dcb3b81b1119d1c8e29682f3022e223232ac4a30b521a443af9651283a1d2c02a924a8b6b195418cc5351ba1020e18c80830b4e1c8a247c75f0bb10d3e2ac87ce86330d4c0dd85b507f616842158429091e17044008655100e1fc42b8837702da22bc45187bb0f6e52bc6e8924d0982556c2ff86fb069e0af446a83191192441c46745fb885610a440388af114620542fd8dd08b6b29042da890681070d4c04187cd145a06ec2da88ee8f9b06ec2cd8353085610a41ea848f0b8220243d688990bfe556c28787cd0e82241a247c8711251020e41f89350b820d4c51684250856109c21485a307aa16d440487f111de1eb441888990f765f146f084c10196263c07d946f14de04f40419587091d20fe2cd8353085610a42ce883f109a24a42e088090e6920fe0dd883f10e316d445c483f8b36109421584290b8220243f8880f107e22ac2898dd10e42))) (q (ReplayFast.packedGroup 6 0x365243fc2410e3a28242d788730d26351c2cc83e9024a594cb4f83bb054e077c403c87f09de201a43fcce919921fac6944807900e5f4a43dd7b10b76173c42f92410c32157464e487384821d8438e480790be218491e87af0dee201a42ccfe90246411242ad5e528311c761208763038108f6a279069047a3e5438e48338aba317a403d19f19591f0ea98826901f61a8427146df82f217461a18012848304942e886df0482319c3e1859929e22e8c20395ea84831b7c0de85d10dbe0494120805719a209dc2058d3b0b722e8c2cc83db2cf2101caf581ab10be183a120c2410f8706f469d4241994a2e8c2e086192482217c12046df8ba2049468882e905c60bac6338ca5181e1b7c679870317461d46b0385208dbf5a145d145d1824a174436f81bd0ea2201c3e188330732082c42a83d705d22d1c2f0881f070e30ba42acc4917063ab4b1d87ac906720cc174888d0f522d1a419cc4919b62e0caba8eac90331c0c66d480785d60b9c62447c3976a0ba45f74751900e22d236fc5d1037a174409286df0f860bac1fd812510322ccc3d487510f9a300240cc81907f61abcb4187cd0f521d44439481990f62044290967716ee55fc5b447c38dbe09dc5c187c30f5a22646bb92672006032caa28cb68f87170491e967923b220623d4c5a50e16374236fc1250b4a174436f82e310b22d643858dd10ea21f3442a47518b4a556c38c87b70e422294abd46df8ea2321a2e8c1250ba21b7c63281b72c46333a36fc125038217443d485b90dbe1f0c27894ef1a9622dcb71887f2f611f0e45b8b468f531ea463282dd19451ea645b87a88ba3070409285d10f8620cc65147c397424a1c0db87bb199e491493345d183820f9c09285d100ae16e444b84ef1135174609285d1116e1f0c5ac45d1916e16e41f183750e4a2e542e884f1112522de2dd8597080e57ac6bb813102465eb243ac87505c21c0c5f1460f8262173a13ac60f04e922d660f82e318910dd69a9928d06e922ce1ed81aa8483090469884a30d2a16642e685811a4a41a469b47d98c5253423a8cb830ea24a1c68187d90f7510f622384d284eb09d421e4833ac722e8236fc597081616e42e7885f10c21ebc922883307ca0e747568dcb0dbe2d1a419c5971d5a20ca44dc27707ce226c34a8257054e03b435788a9a6be385421d489bac722e5244bc5970f9e173a449c87f173515c62028597020215c430c48918f5e4472446c7031879220e27894ea8ba321ec43085d12f6222062b0887f86762e3243dd2452a3e499c0ef8b688ae338cc3dd9531248a15c243bc3e10e4921d638193b890e71c0c6744871ab9e4d4a3c1c5bb0f061862032c1df00c9217639c92c4906b077c91c427590fe20d2004c00904e90f2600483c886e700241b944d980121362009c00900251d9e0048766906b002441a4851801221423b6c0090ed921661fc83f716b121561718c98909b389ca4092ae909710cc289483f8d42400221cc439294920ce93e8c2e8fc31f843a04819881a336a361c6c3024604c4b87480785d25ca23e7d27510c11f0e1708b328f532d1c16e8b588acf07442b3431d9bc2056c17c81d706f60c723cec8110a411d6e1f581df05fa2162392d22d251616020e1c0cb03851ae63d788610b011a7626e86930d321b8c0ee821b0cb61ae2342c5cf10d21e04b3b4125824a2a6a32ac80f10be226420a88190e5a5cb2319c39d0c6508362039241247a08343c5463387ca0bf46e58346824b049456b84190f5a19543198ae5024a2b5c20c880f0d0a59dc57f46858c662b940928ad708321eb43428b1f141216bcb148b168d0b18cc572812515ae106444c92668c67049456b84190f5a18cc32acac505b62bfc2ce8b1f1b0637845884633824a2b5c20c885f0b8218cca3792e7163a160458b4633963e0fac0928ad7083222643d68d77294a400c92680cb02a219dc36982ab2ad60f04558833d05be0e7457f45fb915e03ec3e084c08bc30bf41c890d8885709dc20692552b3e4aec4dd821703a104962e08407024a2bfc2158ae50bf62b141728ab10bc2490491e87e90eb2082c3818af28bf710ac57285fb163e049457f840707de51bc349926d163a032c2cc81c2885717ec58f812515fe0f541f6842b158a0b9455886331622557c34892590ebe570c37186e9163a2c5c0e785990aba14aca7c8af28c67101c6ee8de101ba10a41bb87ad2c762bca215c5fb163e0fb40928aff080e10ac558946f0d2649b458e80cb0b3222ea2fdc12515fe0f542e084070c662b1413b85fb15ca599c3ad86a10caa49d4b0d83af01e659e44074655880e1eec40884c1082a03ec1bc82d5081a2bca319c12515fe0f5420382e50b3a2ac4920923d0fd2082c5799537041a400c145878a8bf70f542e0840707d610ac93a8ab111561eec40887592b8e105437d816d06ee0dfc8838af2824b049458f85fb0ec22b941ed840b28f22bcc1f496c28bf7049458f85b587d214fa092c40b11e60f8cb1c8ac5024a2b942ce924103ce0d8eae38363098116762d287ad1132278480141258b3a0e741f29639158a18ac588840b024a217c430920f2cf116760de8b1c8a7f1d841ce961680af0e7402b442b87d609dcb4281df24c22bcc73980cb0cee354c58f869d162210a457f839b00ad10a62d1840710da36fcbe244278776423a1b1c0090db6) (q (ReplayFast.packedGroup 6 0x2f4c5e194b90b7210143a28898821b17243d087610219031e96487610b6613c42e492c90186031cad987a10b8e0f9c21097770ae217c41248f5328ce5e9a2f8c6b70d6a58fc9eb932c8ae32f045fe8571165916ce2e492c90186031cad987a10b8e10840868231200a01f49a6454b8bd649e2063c965018d04362cc85b90b9e2184922810d29722f2c3c18b36821b2eec3c18b26818f4b243b08001018604a406580c709e2152cae984210b8e17c47a982492b064d6c0c1810d0a99152eb7b8bc117fa54ec20295bb0b721a8487940c7aba64b242108251018e1cbca024251a052049c7ae40c79efa049c823401d85720d2c923801c8187555496483e70836030c063807503224c2c99d8d9d24c20a9412889690a3f24cc10e424d8e1e0dc2063c0c32592106caaa83e70b92031c27e85ef0f425d9c126836583060872126c5c72d925ddc27e80010a4a546422a8d9d029308740c595a1029214a2063c0c3259255541f380c70b8e1a54ae489470d6a4f5a11ad39f04d503c62818712818f5d9c06192c9083655541f395191b3a17bc0638183046a251c13592db2b92084c12640c7a59217241f395550836030ca8c8d9d0ec21e842d985c72eee000407888932b42031c49e424d90ba074211ac6b70cba0c1c15541878baa4982078c5ef0f42087449789330cba251c96d40c381e202c4000818701e2030c052809b11960684296418781e2030c9649555030e02c41f3819109fa106c0528197049a15cc11a424d814a4dfc386870f03a2198c128932c830f03c4061955502ef02c4052809b0322065c49d85cb08aa09320a4c177289101de03b946081e3030c964841b2aaa0f9c07883650d2a17bcb31818702921c34387830700660aac2a580e50d6a067ca8a8166885b171c2924365a592555406180f106ca13f409480e5118503c606180f10447060c15b40f1a59255540788665044503c6aaa92c9000204a4ae980f086cb00540f0842d2f76098a183c3c104f60dbc150c70d0065088e111842c82930dc41b783030422232a078c78504d603c42f992a281e3106c1f3966b085a3a3499380f10532009cb6240c3a592106caaa83e70ec2030c34a9663054203944498149060e026c4b043078b924b2434a96630542039444987610bde067c3d0892d0de605ac386874882931a54b3180e51126052404d8197119624eca5b85cb060e24b20a4d66301ca224c0cf81492d9e077c7468d7f0c821522150c1290552134c058939081874b243b0841b2aaa17244b38365054201240589661264e0004a208279018617dc3798e850a3e1acc35a81e30c5d0a864ad86b7054210b21b2c96725921e143b095550b920d9402480b103225984000893b0186172c28fc5c71d0a24e428181dc86cb4b244b3841b2aaa147c1b2896a8a3f1e1449d819f03da3a8428f496b80024b243b0955507ce17240be87850b8e1e844b59327017624cc49c496baba659aa4b4c3710e1e198a4b3c12912cb0644a7946638b960dac182821a829303b4465893b04c6000c14c814886cb125424d80550cc611620c2c18506c925860cb83651195256e1f38183033e01449d5932d004e077c0b549578d6a09aa110c0bb0441255693e8b9e92a7171c74a84e109565982049c0930a4d24e62d980f1264e447a48bd285122e0a9a118c231048e24e24a6d5192eee51aa344c7390d1226ea4a4c04f26a9251e03e807504d5251613b83e728d24a12111c26b0b8e3a5424c922f09fa5184111935092832fd41ba8bfc829306840a4493f83be50bc930493d9266163a49dd3370a912016202847788ee201249cc22f1e9d189e1558627054924de42e8688926b073c21d49338b0e5a4c1e6458b8b1656fa497c5032d2654f401945cb8cc25a922adc5990ab6172a0d8c5af0361061e0c38185119524b62e381dd27ad24ae0b493b092530fac76e492795da13ac57749258b8e0aba2b5c56b0b01248e2d882088cff489c2ae867e8d871664361492199f258a4658491f8ac22be248ec4ef0995246e1d895b88cf3171cb85887f0cf222ea48bc053265124561c3838e922713bc3c1491195c22b7c54784eb05da4a9a486c2e117d9242e920923d12131304aab94ae920f2c1cb148ade920b0684afc4901875e0a9247fcb63076e2e2247eca8f153259b454f48cb9196039401848f9873e3a4247bc3f9145508c67ae8231227123d62dd8d4091e7157464248ef8cca02c424d48eda69e32ec36c8cb491d30c242f993c891cf157457848e387f6217ca9a886891c32a6470c8a8e91bf15d485048db95322a4c6bd8a9e8d37192424d46898d361a2401948cb919600c246cc5970b262c6a467d45b2db6233a46ac50324e50ca61fd84050651234e282821c919f140c2a348cd889a3d42465c0bb2819232637d883c918f060c01748c5873e077c04d94cc9187224c10e48c187a25a42449c181112522f6349926c8bf71a0c2fd85fc9177152437d8e3301f653ca45cc55d170122d62c985951725226e1c1945c912f2a3c1938a90912705f4018487fa69a0604adb487b8aba3432403c87304821c741f4869309ba21fc43a880724da585c89487de90eb1024b61480784821c7450485af10e6351c2cc8125100e049443982411a8e21fc38a871d141216bc349859907d20e7421183bb07e6076443a887b0256416243dc87510f6) (ReplayFast.packedGroup 6 0x56ac5a747758e02243a32ac3d707f616e472982c70caa204491e92450f8e4ac220bc41725f91d161fa83f916e50d8e933889924820d8a372c7af041d13e627c88088d9b198434f439b8736585a347c6ad1e551a2620693168cf3082ca048d8880cb000c0324663875e49d2329c3fb1bb918be08c96468c030fa4b0b840b04ee13743ef86930c02584c12e86c08c031a4c7db410b87c6165408545e5823223722ebc4eb09de2afa2e5c4eb09de2c322bcc4052d8d147e0ee851e83a31a3c870411d86de0dc41e08303060a084c10881d1023914b609e8081011514964a781dd021a1afa28fc65b0d7d12fe91e92410b8e194cae38dd10b0a378a256c3ff106112661f5948a853b1ce414e447787de22f221dc00d100d058e206816288430484317441b87aa15e21dfc3f90ee90ef631185e4844f0fac113433781f6043c6f3432787de1a4c3a94325801a2b02140c59907aa011a107c8ab0bad068620385c7248248f40da81b301f605b4271935b0d4256642a6418d86de1c3c04641498116498208ec08b0555031e256828081270f6c45040218fa206aa00dcdf109310036964801b00420032032c277064900861f382770d2a0a9c12b80ed0d5e563c0e9843b0d7604740d08786801b4b2400d840b04ee0f9c0068021072e060c42e824d00970744331958e80434b2400d800d0d5e083c99a400d800e00343a3401ba59210841f3804b10ea006c1ce816908460ee419e89250dca43d493986490d7d006e01092c907ce012c43a85c7084213f419b821d26a221fc0c0801b031a193487a8527110a4b6c4a64021884213f4964804b08360e84b4f8567004205a4032402188420efc1de852d07e613f496483e7009621d420d80210b72288c2cc8911012611dc2e780fb10c223d492284be812750544938561064e2c32025c5c725921084049839d020e031403b804b017600c406389532951024e0a492c9084213f40498365066d024e51184fd043a06040c680c7110a024a19bc021259216e42108a230b8e1664000852512220cdc1768897153d0cde42f88990b9e147c49383372ded0526964842109fa0e84111841b0292548c0b486b71251052621084fd2592106c0a48567816219942b3441b8b8e05debc8821c82934b242e38421000214941d081ed0b9611540bb96c92a321d1c20d84fd07ce05220bbd2c90742171c21080010a4a05dcae9856688ef16e42e7847710c2491428f4577a48a15da28fcadb29722b2a25fca8f29722a7a210d2c907ce108428f839d08460fcc01088750b3219e425f973e8ab705b4300451f80424b241f3842110ea147c50484dd2c9e1a241dd855b2d1d1a26211819311bd156e1f388750d260a946a385b90b320e84b4f9659062e0eecb91941503c20aac2e693290f0a218495187af100a241c56a855b1595147e01092c90b720f9c21088750b3219e42e6885f10c248f492286891ba21c0c28f401d845e0072210c745032e064496483e708421b343b085c70f420bf446747a1a59200843b088d90cf21d140c888bb2e7d1d261f187248e8b0314366d2c900421d8447e8407259200843b088d90cf212febaa82691b2a12fca98404b809a012a344c8e1153d193e70692188097012c2ea8d4e8c7f013c22c4615a11208dc8374577a8ca224228fc4191599030e386968680434b2406185770a3e1d14010861503260f9c43a8549104a1d2421d40218c2a102c13b83e7266a18fc32794450d12015c43a96030a92008436695d90799147e2bb92c90c5e030c30a840b04ee0f9c02b88750326147a3a2d2c90aee030c1f3964a8aef1d1496483e70aee1e8403a86952b9115de3a280c325920f9c34a85770d825724ae2887500f6232c49685030439232e2e385eb0c3e49cca599418832b08dc0ca48a98d2a5962432c18104391e8674a87458b8e1d1443f47839f1204b47fe40f181e215223a6c66100651d163a680c325920f9cbbb87450f0656cc03a930b2676572431386b1092611640c882b68f074b243a6977707ce1e0c24d84950d62197c22c95c903020ada3c1d2c901861d343a287830c8e199ca8c85f08f074b24061874d0e8a0f9c43a939f2eee1b049b086930e923d4c22089408e8b0f9c43a939f2eee0e8421183bb26520aac358856703221d123a6c9650aed1d260c987458a92235410e4577818615da2c5c40910b915de825813302563cda152d2910e9a16bca7b40c3a5920f9c061827700ae0a9412b869501da0a9c45486af0185159e1d0826a864b08542b383a707990a9696480c3081609dc1f3862f054a0e5c0c1885d049a1d240e88662854b4b24061862f0e92198c359820f881609dc1f3858b079a083c2bb95be841f0f9c02b8277081624cc2e3858f09b610ec107932900321b342a1420f823a046c2e38057081609dc1f382a50e8a074c4a28893064a083cbe54749a592563c061424d842e09323a2c01903c223a2331c27707ce245a317c0071b3a003633b800c8acf0c1410b85668bef1b745cf409389fa024c9a845f18c3658d22d9c5732729053e1e0814f017509264329184821b19249e540c3a592030c0868075018d04364b280c2818f171c1f3887f0d665722061d2c9018e030c2e4810d0f42092435a85718b8e21fa124c421092e4e94124410da592031c06185c90ec21e8408684ef0ae256bc3a54571980a)))) (q (q (ReplayFast.packedGroup 6 0x342c68286dd22d6056c3d887f5108652ac28b8bf1114e33f2422c0f70e6634aa2f1c405108a0b6c6858b850dba167c0ad85e3124e343a482c90501d1249eb1487ad0b8e242a422c2b1108a060c4938d0b1a0a2e148b587ad247a52bc35095b6924f03dc5cb8d2b125e58a2422c9270396342c4a98844924f34ac4a68d2e922f337407b8cea91b332244ba8c9a919b1a4436f485b85b6326a41fc2e505b62f22258c407096120de10588368963490491e84c12b8e03ec0b694d52ada12c241bc3fb07aa207c5a48ddd172d1b7e07486de902730c44a18c6490072f5c17c8be48f671b740ad9629250652aa16bd41927c637c416b80e88ebb0a243c5444f889e134236fc4d309aa113c25380308d2f05040ac83728cf31b9c466465382aa1b7a25ac387128d12ce34b89228963103433c43b98d262dac5ad83b907a30e4c41a81df12520b5c13c88c4862303dc0e5818d02420c444da8c7f070225ba188c3f9062224bc3ce85ff11960544065818728a2249a188c9db2d12249a0c6c18d0622327c11c8c7486230fbc349892f0bfe232c0a880cb05560c44973818714ca24cc6044311925e232c06d80d10196276c1e88933199e2f5c38080ab100638ca0c6c693024214240c689b512b60bf41c9896f07162f2405588351c9609ee746827b0dc6028a0c6c3ef0d260c440c1892f0bfe232c0a881590196034415583c1077609ec1e88393031a1c6a1e8c3bb0782060c2d189db122e24cc1bb8bd706d602ac2f78213060d0c4628483f907de1a4c2e0892f0bfe232c0a880cb05520aac91783c104f60c441e883930e364f7c371808d03ba1aec42d864b27dd0f46284893d12810c4625a84b1096646f20e5c30b03965a2407b831106165a241e88b7916b60afc407894e8b370c2cb4483d116f22d6c5ce82bf0fe6204a188d2d707a20fbc349886d129e032c40782ab04de08343ce892718fd072e07b81cb0622130e5ad83b985be2cd2188c0ab07320e1c2d182cb0306067c0a886108597250c5d041cb8b460d141e883ef0d260fe42e0838710da253c30883bf0196034406d880f02a60aac920826f09821e2c03481cb0eda1e9c4a1817881ef03dc2cd82cb187e0f545a483810b8220fc04342cb8b3603dc1658311286e194a188c0dd085203743ae83ed1bc21eb492095c7098201a43d888430f6620dc91e83f90b460f4c6ee8dd128da51442e98cf10e4202ac137828b036259e467683b909860bd41888ce28ebb10a465742cb86165a243ae8c3f16920f44b5d80870596207a3aec30b2d12194a13fc2e5166903de2cd83d507f6236407b8c3116920e4c2f0820107162eda07bc3fb01ee37720bfc02f2baa525c37d82170eba1a8416a950104fe2314046871a81ef0ddc206838b01ee2dac59a83ed05fa02ac105867302c654446e382f50c42098c32e817f00621c441d3827d10b923661588121119e26545a4838712dd233e1c386528403080420a459b919e30842cd8c7f07f60e046ee459b98420f4c1fd897518ea0fb411c82fd193e166c06e865307162f2405582f511b22d6c2e08de10f5a1ecc3d89241247a20dc42195c70982524403485d30e420a2c2618c9306230c4433292f891b32364610497587f625cc61048cf919e0b6c61f8381132a249c5a448cf919e0b6c61883ed05fa25d44ca83d50b4624cc4978bb7035602ac17a80cb027a03ec08b81131c6600c4380810718c9233e16d8b49132a233a2e9d23d0f16374437e85d292eb0b6c5a44973870e37724b8cccb2c5234aa0a4c39f0291126608b8030829305240af849892df17041ea85a307f603cc14183bf0c22203c06d814124820dcc0da479d87aa07240e589f30fda1e72213c3c1084d25b61ed81ad0dba5852422cd0f0a2b06b4422851492d70254018496985ca2f5a0a4c2770291020608b80809027056c40948c582be059401848138dba204a0a4c8c50291259e1cc964892cb02b409e418783be0e7c0c3496184f252624adcb5b193e31d41c3962924c65e4a4a9c0dd189525461c084ac929f549420a83f716b5253627d8553043d251e1c58bd6928b07240e5878a928334d4b148cce87bb1b6c1ee866e8adf07ac01844c3886a157c2b784c2927f2544a3640138ee2004a1c6c3fb071a51b249ec59b104524ee45587fb2ce913e62e084f91bcd149e2d3852692735a5429d442b87d610aa043c5c107f21c0c1c08e33292203ec45688b105a61ff43c081fb010e0d52305c3e30c1524ce1c589268bab077c930893f2a261752497c4190f59249e2d183fb10da036c068891781e618444079241247a22f6ad588bc92231b8c0cd4907aec24b2c36040f79bc21eb41fd80f71bb923f60cd9290904713ec41148f590761eea474c2bd0eb918063b0860091c32544a3e48dfad1659da46ccde111ab578ca3648cf8b460fdc1c389432cee21b4308880f01b60344920923d117915461ed85509197168cbe248bdab8e13046e88141020a1c0c36f47518e061d4245dc3ef0ea6570cb0944d982821362450c3770a75106e36d83870835225e0b6836891230fd4140487f95de034c61c468184fa00c2164c6af0591147e1f485af296a1d3c34586810dc2147c022483187225212412cde115851a2613e8688900f0f041d9833c900b1cdc92a82270af655da3c7c2770f1d1f1e6f08abc8f43378460f47879b8a) (q (ReplayFast.packedGroup 6 0x72c5cb404184fe0c444b84029808a010426e86930d8219841f782a50442509c01986c90d8a07dc2bd857503c60ca4207802904f20784065817e83c35a2415481e104ba0b2c67883310016463c25d8fcc83c70e640f181371109078e15482ab03c238549f741cb83962daa020c26b0652011411080ab0d260fbc020817f0332064c06581e284431a4c2d78299064e1b9c145417fad1205fa0f1c2a9055604f40f181e1022e08841458507029d010613596890652011405586930bde0a2c14c8041019605fe0bf886d0506167c6954041808a1a4c05585ef051617cc135968907de0a1409082a90556258409e81e1078203ec08b82212546141c4ab82c521ea0b2c6788f65234201048a142cb8b8e224c2a642c5808a0a6436886fb1c662e142cd8b6a84d702ac0228693073217bc145826b053316bc37083268517086c0ee8f9684d701141f7869301560e642f7828b026e0b1414c826b01321bd436384e30d420b2a179c2110115026604c8b84859752bc6d988ab02da1ebc13f8311043a0cc2135c7530aea15ec9f581dd0d6a0c1442e86d106ce09aa162c0ab0732574c136428b808a02ac1cc85ef0d260fbc15482ab027a07841e083bb01f6045c110817b06de0dac37d82131c660c1c5c282cb16d509fe6859629197102060838081012a022a040c0e1020e224cac18081011507e62d788ba83e302acb1e417f99ba342cb4482c51971028e07585b127c502662088045172e072c1dc40458146026402283ed24b21ba437186910da6570c6308d8318960fec2cf81f903e23192051c04507da026492c86e30dd21b4c34895c31b06028c5c28d0b0b82101c2cf817f1a1e07c608380f7aca20774a6980e88147011404c86912b860fec0f880a3173a167c13f943701ed09fe1c9818305e60b6c5ad40a38a5e011404c86912b860a2c051875119d9028e02283ed01320fec348879d05b60f7c92c86e30dd21d4413f8c7f05ca10540e78be506ee1a1c35d80ab01450a2e02280990d22570c1c9818305e60a2c16d8c9e8517011404c839303060bcc1ef83ed0b3e0a2c41f42f387da496437186e90d22073c126868712450a2e0c1839305fa041c1fd80ab05ea0a2c3d682d7ab5206a2145d241084e10bc260821101f603a4a06803084ff167c1ef880f102249043d784c12b8e5f140d4806901b2033c32941f187f60f7c02283ed0132496436986912b8609fc0f88cf10e2a374400588ab11621ebc3c092fd19da167c4f041f1808a0e4c0f8427f973a2e842cf81f98b7a05fa0f8c04501321a44ae181f11a6a1c04122838b18120b6c2f08c9e83e3167c2e083fb07be01141f6809924b21b4c34882db02fe328c2f08201071630320bfc55309f651b441188ab093e2104425941c81ef0d3c14140998132316c0dc80f7189502660dc809902fe33745c287031a0a16346f0417f81322e14682804507260f7c20385c105fa0d141f68de10f5a490491e81b3098205b407d81f1191210340bf41f1a482130420385c1036601a491e8045061609c43c5818f828a101c2e08aaf0eb205e437e87dd0f4d030e45587bb10dd026607b8b9701321d4448b4099808a03dc11c83931a56167c04c838b1806178442d40998b820fe452783d3082a0a0c3088245077e203c06c80cf0df605b4920923d117a441c64d40458372011404c8c3118961cdc5a496771026203c40892410f5e1304b1480fb05e6318204ccc4b01ee316a022c1b9008a2dac0228cb901325a24b464099808a030c65c818f05b631d42e0869107be16bc0fc84b5077e207c0b6821502c202620c7ccb901ee332a022c1b9008a5a24061827f170a33741ff82f905ae1a442e08703083a32242a8875906ae22b468787fd09fa063c1aa867903f60a2c1d18bf103e20eb40eb864321fd0a2e381869107660a2c00543b38b820ffc3818759115e1f04b5d84c1075e03ec92c868f21e90b5e022827f19ba0be45c282d71a0a3374b4487030b820ffc6f087ad248248f43fc949c85af09fc0228b852d12322466e82f907fe17043818579127509fe2f282db008a31fc46f8b5a813316bc46640458bc6030c2d7827f1912103416b86912ca202640b086df022a085416982cf0d521ab41d9804524b107c66f881f085af09fc5c280c31a0a37843d6923d096109fe06187b105ae09fc1c383d90b8203cc800880f0d42490426080fb09c51ec61c385e311b203dc41b82e5180507e60558399041619cca8882630dbe198400a81f88bc7030c20282db170a178c16c8bf105af1a442d7965105ae02640b0424b8762092a0b0c30302c251ca2f1cd050b8237843d69241247a130447485178df61c04b178d0e89632abc6e8848f1a1d030e0dc80c286431fb43fd889a858b0be44b640c381865a241628cb9195e1c0c1228b6a858b0f640619689058a342c5c28cdd0dba056c17c870306421eac3f942c581860b14b3b88df102259c467642c596f21fac5ce40c3858a32e466683d316d60b6c63a84b1199e25a420680ab0732082ca88852b018619840e744b187f21c042a987bd1c6605b407d896712d10b162f18517058a342c64484b117091de62af8cfc896317043d9962917e212c43d642c5870e1ec41628b9d0b3e1de2162c3d90b8203cc4ad9001101e10343509679103e0b14a9d47b1870e03cc4a188110f5e250228bc8d9108a) (ReplayFast.packedGroup 6 0x10760048b4d0b761664a7887ad0f5e48f4430895d18e6467c6e8858118d61becb178c7085eb06e421d42138b320fe42dd885f10c249043d78212851b111c0184213a46206d491986972f89002610981b90012084c17a8597051a0bde21d82a385462572146c00904260bd42dd839d07ca165c39e8427051a2adc1f182f70aae15841208c191256306c27794e911150bde1f18ab702d216ec2cb85cd10be218492087af248a372c445874105fa306c369957d08390a3617a8427073a0f9439e862b051a155c2b0824109fa016c569892b15a1016e0b4839d29ea1b4cab785291c3e18b402d8dff11de1152146c3e10b76165c2e694ef10c21ebc9228dcb03561d0c17b82fd051a2b341ff87ec884f16ec21387491839109e2dd83e10e4a2b54a7894f529de1eb438f87aa87e3155c12042f583720e741f2859705ea16e454683e10e4a2d5ca7794f50c5615843698b551d922d4a17acb39087625742bb8860842700242cb86550012084c2dd82f50aae158447983b3190205a4083892b190618ac0858c17248210ec47c80ad07e20e4c0c1873087e331dcac183ff036606d40b680fb0a590bd64d48009042616ec2cb85cd10c21ebc92283e30356493491386d3190a0bd41f58db518ee0ffcbaa818f2a610bd664290030cee032c60b862b1f22320a109c5970caa2d420c7c06909b206a2004c009031e084c0dc83f1080e2b6c2dd859929de07ac21d8c22842716ec10981b913aa360c2ab855d08762b5464b829d1839084e0dc89d51b0616642dd85cd10c21ebc42f923d04260bd4557843a85eb2abc17a441d8b763c94a778c1f1db23052109c5990b76173443087af10be4904297800d080e53e46ca84c12b8e1bec034816d005631ec4d183b91829063e5ae818f04262d642db8599073a257442f8861247a211c3d781eb0f0e0fcc1d2823903522d5c0a8853d111205b4371802b220a5752109c1b9151a00342418b38801300240c7821307e3155c2ae8ca529ba3282109c2130766155c2ae8c9d04721d4463e42138362084c47943d383421eb21e8c5bb24823ad491881b5050618440b78356842716642ae81b10ac2323c10980ad0ea231ec1c98183033e0544919861106df1eb439387aa842700341e8418f96ba155c2ae8b5903622d5a004c009031e084c6458ca507f20c82109c59904260fe41f685bb0b9a218443487af0f020f4c0f5836e87a70fe40f585bb0b9a21843d796df07f25d54034885f183e0f5414097c50512174a17ac7a11931084e643821310be25748718595190a08646414213a47a2aba0c7cb5116ba2d641fd81eb0b2a164c5aa821916ad002629782130b76063c64583f90b320f5414085cd2dbe5d5442f886100d21ebc91997c5028200f405b82690012174a0c7c2f50b3216ec2e6886929f221843d7885f247a5b7c1fc975500d209a40c783d524665f144058141007a02dc00443d195aa0ba460e42f583620fb42dd852f135232142c98581080e53e4a98975510be218463b80690f5e0e4c21382f50772305c34983cd831a0aaa1dcc3df028e033c0d4803d0ca50bd60068acf29de305a109c10716a22d741f681b116ae0fec2c985b929f24c646ca8269169e218437d86a105fa0e4c0c187af06e20a04919838b02a22c9438d93df05ea084410986e30062066c06380328767155c64343a383be0544888436f86de48cc290839f03be05448888c7c86df2f1c1c5828086d7060c3878548801319b40044357807a0dca1a7c3ed2abd0cce202832086131b3c1844331a9de30ca194c5572f0d0c8e380881883d7155c0f543218e0216642fa43118f4a311a183c59929f10c162ae94ee859716e4392427984f24f5a162d2450f5e0f8c6bb94a50e86032c0a8867709ad0a7627794ea84eb16e42cc85cd10c2491413483e300c21d042748274852f1584140428b870232a213fc5570ee909ee07586950e7e00b210cc3ed043109e635584a3053a0774047844d2bbd09ae0ef802c84bb03a421e42198dd649620fbc5570bb907ae3808d9483c721841af41e18b3219520ead2450fc102460758695012200b20e8c67d01ba0a5c2b441cb82f649420c4c07d09c505fe00c80150311028e1f883cc81033df4bb284731ee50116b4e91a48083039c8094035806a0daa014c0450d26028c0dc85e5008a00a404c92e70082342c0bf8cdd0396039c66e8081170a142c68741cb808a4b9c685869307de0aa415581eb170a142c6878107017735bc05d417f805205fc0228137035b221427183270d4e1aac046418d8d26041c045811729a6221435386ab041105fe02280290d260e4c199804125ce342c68283ef05520aac0e8922f02fe343c2a980ae82ff0eec1c98183020e18841838219017501060148041008a130c04cc693106a02ac1cf827b11e1010602083110ea233aa020c04500520c2c34983d1013206340e540298bca01143498029035a0ca402081f904de05fc6448cb919ba2fc41ed870305f20c820bfc1e102fd06b604c8041008a1a4c01485af064e1b9c3698299035a32e45f883890a2e12c40ee88ad0d761df4aac41ad808200a425a8311048a123c198404182fe078465c8d0b0082032c28a81ad0dca343a020c04503c232e4685815b0dba00a45f8838907b61a4c15481d506461fdc3bf804083c300a418881cb99360b7c601417f970a))) (q (ReplayFast.packedGroup 6 0x10c2253d19f16ea517c59e40e384fa044425380e301911536ac8852d8ca21522259c5e70bd212ca28bd61d10c1113e23891ea887315d4a3d44278d02580a1cdd0c50a724772104c3ed0d2249642d886e90dc6073c34386bb0cba08221a3c3df0b3206a217ad1cf0a7242ea160cd77028e2b22078c0f10a890a761f2839a80b70fb434892590dd21b8c0e7868705a61aec325808c808316b42518117022603a422780308057010417a802b00820d5c02d81b91b0604942cc85b9053a3c7448987bb2bfa316214ecb47053a2e5202dc1b9048100ae020805b037200aa0bbc51529f23102015c35702ee0d1c00684030b761654489842715920f8c0859241247a06d40d98dd10f6a0b040b686fb041a00aa213c5950b8e244c20185bb0e6a490491e81b31ba205b437d937f06cb18ac6f086b91635009658d802515ed0d1e0068177073a1d844ea84af01ea100c2ca8913068e5bccbaa890f29f205b437d802b80562aea1a3c5bb01ba37847e787ad0f5e3ad443083470b022bc2192d4ed1bc105de0dc8177001a16e41358a8b06ea2d2a135c62b053a2a7a0bbc4af03721d844ea800d01ea05dc43087af2f1a378406a85511ff905de2ca97d309de16e4b8585cc820b4914107405b808206e41ab805b008253740bb81050b7609ac58a83e3069d041620185bb13aa1664135832511ca2c3c2ae85812a625d54a7c8861020a109a135c4030b760d9478e41778986360c2cc800d073a171c135820f0f5e491421c94a51aee400c9268151019619dc36993e309a60cfc2ba8dff272205dc2b344398a2a53c41fbc55d163509ae2dd826b0b990b2e2b08c50850f063c0d9405b8082016c1ab4275813e25aa02dc1b9001a09d454b8b430b7253bcb7289d509fa016c5cc4275801a09d4261970b05ba154213ac287098609d2143cd830b32003454f8b4b29e2130c3d7971d12c509d620285b90b32243c43594f90b9a1bfc37e86a310c21ebc9228275035b0f840d387250da610e45ba40f785962a6204cc2db168d0106020871d06ae03dc0d682870b76026428b83f70832042a1fbc3f70b2a0b7c0978c0f11f2349228bc0990b2a0b6c32a8c668133165428b809925ce15e42ae8a5d1266301a28bc59507ee0b6c3a8812f187a157411c8c5e850f165438e82870caa2e8a143c2db168e026416f8b32835b01041ab80f7170606b468884030b76283c2ca871d07c618ac0858725189249046848219036a06cc0b4832901f605b4056873111f24ebc1c995810a5906b620185bb0b2a0a1c42f886124821ebc0da8de101f606b462442878e3a16042e68d0906520a1c07c40f780821c7407b83571a06166428b86551a61145e16d8c5901320b7c60043cd8ea233ba020c0410b760d5c20185fa874715742b08d1486cb1f0445785fc869f2c543928b0e858f0bb442f4253801a2c0c3158abc84330f8c1b241e1818a1a7205dcabd10ee2bf2020c0f706ae078405d80412e5e19520c6c2db168502ee0208b992e5e0b8c16d8a9f169602ec0c6856109c22e420c6c3f71b2a53e437d962f16f502ee1f5971d1b6e53e41c7886116f60ddc1c587af166e0e8c2ff40418362153408380bb0aee1a4c020818d12c235bc01840bb8a9a0fb408382190d26063402080bb055508662dc81b10a9a22d41f683f70b9a218416d975b0f5e2d0c055839f071e17fc6ca8269018a5bd40a886fb0d421afc0c1837104a644420f0c0f716fe0d5c0f08b8704320b1c2e484e10eca2df42b084eb24110b1e5bf8b811172489c44f88430db20f8c2ca867f0e4a1f549e74219801a5bea0f0cb7f036222e420281b1170216e41f685951b2a1604a7c86fb10c22dbc3d78183072650acb8b83bb0d260f3421d41458f5e49146bb95f1200503de16380f706ae051410c859903c219542cc840307aa04bc4978d250356032c40041e18e3a100c0f085bb14f234dc2ae842f0502319c1c5869501d655ac60742198e3a0fb41a792590dd21b8cb2880c503ba04d42714145858e03dc1ab8a0f080616ec2578599043234441f187251a12145c6ca8269028a1bfc37e86a304e9051613884030b761734baa94f91b2a09a4030885f0dfe1bf4351867b0f1621440a287708433166420182192e861f0a11ac2350d7d15e6201812e8a2b157463142c786ae03dc20185bb1d2a1d2c07d86a12b1606d2135c90b10bd03de1ab80f70e3a2e0c16f82db166609ac5a340f78986145408382c701ee15de16d8550858f10ec146827a81ef03dc28a85b90a7a173443482db0f020b1c5a545518aba2d1228ac0f7170e154419d85148aa30f8c1658b808a9b00345df40f78a9a041c1f692590dc61ba407b800d2e21153634895c3170222e42c9886b0d421d2a29ec5970b262e7a28bc33b06511456000842c86cb16ecbaa95310b9a0d9443044e189fa171c05684950892230c26cc4ab0226138226bd6f9020e0a360568e95092a045c089828c898710941e5842c883b16b430543658f5e063a1abc41d037200246368b4d07f21074090899f0b320f541b2855712ba5b7cbaa886102e21ebc0d5835703510d960048c6d083a2d34090899f18e612c463884fd0ea20d9463544b18b76084c2c0444d8ac24ba221ec069077110be1fc85990b7615742c096df05025d5443080690702109e3d783b8883b00245a68acb083a304c21d85990545) (q (ReplayFast.packedGroup 6 0x33e001855d019d038e348805b01c6045412e8030819f101c2cc85b50b7617346ca975510be1bec0b6923d005e0c8c297919f019d08062cc86c307f20f440e4820c83cf02b41c985fb033d033e2dd85990b9a21843d783df2a625d5403484e9077102ee20683068007166405d8003019e2d2c54581b90caa2cfa067c0cf000602ec2cc865507c616ec10081b903cd08063928ac283cf1c94623416387c61ebc92295890351033e00180bb0b322b240dc8c4d0fa214541fc85bb0b9a011c42f88e306ee58ec6204003819e166400181e71b6d000e1ef8003019e02ec2cc8a9f03722e1c6db883d071e0fec42f88610df60b943d78b37028e058c1448b7b06921e2a012c7af248a0092001c0cf0b3216ec2e68861248a1ebc1ef8003004b27843a140138b761734430885f2eaa54c4274878b00d2004a001c599019e000c0dc8201004a3432100c5bb0b9a21843d7814707be217c920830b07f25b7c1409231051201a491e946d0ba500960dc85bb0b9a21843d7885f247a490450e840729f2571c260946d0879000e2cc80cf01762c6c2dd85cd10d21e0442f884700060804581964d004908061cf8903085e14841658af683cf218492283e10e861ebc4f040cf819e5c7406780bb0b32157454c81b90caa2e02067c3df0176033c1fb81b910f60fe42ae8561079a3484453839304020e2c60540cf81761664315855d019e4b2432a8d0109ae5d0a067c30b0372102c06788eb03ce5934473429d831e571a0bbc4070bf902ee09081770582048405d82c502de06b405880c505390b1609083f1058a0b0609081a702ee5ec4b8e855129e21eb43db923d114a19ec2058307094d05de16081770b7653ba183c20b0c410c06462833882ef166416085bb0b9a218492281a70bc253e429e8176843316ec2e6886107c61c942748218858316e42cc85cd10c21ebc92282c129de489c5a542cb85fa058c2188dc685832e7c7568b4484a72bac57888d1096106b6361857a834f033c0aac3ed0a7e4b22067c0cf000617cc1658241020e069c2b081551619069e0d681690d02000c06782cb0482094c1ce944b0da60b041808599034e0bb444c4253923e094c9d88afa86032a7c3158561152e24ac54a42cb8aae000a160c1ad019e000c34085f3157a0f941ce85570ac25ef41208155157d06b606780030be65c8c0d683f0819f02ec0b480030be6172406782c10b764b241f2839d2f7a512cac286d3078a155c12094f5085a055448e94ea8583033c05d8169000617cc96483e5073a5ef4a2586d30aae15841208155083d033e05d8169000617cc16092c907ca0e7406797bd2b0a0f0c2ab8241084a05542b08599189e315461b935307fe57aa160c0bb00061a042f98b3f07ca0e742ab85612f7a09040aa8b40817717cc00180bb05820fc4162c6e529e10b062ab824102de06b6083815482df157416541558b8e029c04e81d30ede1be407a40d98aba30ea067c39d07ca06b42f940bb8006154417386608007000c34085f30616166405d850902d205542dd85cd10c21ebc16283e5073a561417e830112062b2457b82c1068e0ffc06780d92eaa54c40b783c90f3d0c06185816907ca0e74ac282fd0b3216ec2e68861248a14242bb8599157622fc1ff8218858b16642dd85cd10c249143d7850906162c0c46b859b249a086436983ff058a0e4c575415582d2166454f8a8b152618ac1f2839d152e56141e280f710c236b433f40f7a48a54fc16240bb8006166434085f3056202ec1f2839d01ee16ec2e688610f5e0b04180890315922c6c1a380d902aa0544ac282fd15ee0ffcbaa83732a610c062dd85990f5e0b04065924507c6529480181510cee194c180836509a60d3a180d227158503de0018a9f07c603da05dc0bb0b762a4a001c00302d21a042f9830107ca0e74ac282fd090616ec1e094ef060d19fe2168240860f0c1c62045778cfe069a1e0c5bb0b2e1734430816907ca0e74ac282fd0782102c2bb83ff2a6203ecaca4577a48a1ebc6bb924d0d1215da241c4830b3217cc00181690d020c041f2839d2b0a1a3e17e97a48d131b4c16243018b3257b42dd868929de16ec2e68861248a1ebc284830b12fe08649a9924d07fe3114369974f07260b12001c0030b7653bc34080030b760c0434485f3073a0f946b583010b320bf40bb4689a9de3132180c0030b7616642e68861248a1a042f983010d120e741f28d6b0b320ffca9880fb068a102c1e095948d13102c1ce85bb0b321734430924510be53bc29e82fd211d14f69138c3a860353bc9138c46835b0bf46b540038be61a0400182412bda0f941ce840b0322065cac283c105fa0c04a16852d05a249cc2a440038a7a16dc2e6885f10c248f43d7924500062e7c6e18b4a800716dc29e868907ca0e740c881971b8a000c0d68b3c8d13489c5c0468188224b2233fc6d3289517ce2f9839d259119ee45c970d0aa119e62ae8cd88cdb4f24325849a8cc3157459846539bfe1f6419f45f38be64b22296c52d279117ce2e492b70be5190e3b286bc8bf70bf498088c50beb068c34445f3818a585a2f4c2e915d9000e20682fd005e4c049a082170e3644449ef86c50006178e1d38254817702ec58145dd904a2c3a2cdc7c715f516365d68521175515ee2ae8c468aef035443f41e787c61c0c0f393571c661eb40c7443182da) (ReplayFast.packedGroup 6 0x3422106c52f2e8506862ae800882df068465b4009808e08042dd85990006173443087af248a002465a8c4707b622cc12680cb001e2fb4a5181d713c21d0c89286911a1900260238009000608042dd85990b9a21843d7816e8013011c10085bb0b32173443087af2c52011c10085bb0b32173443087af0012217a100c00304a905be126824e819f490491e80c58632571a023c0c5019e08041ea859907f216ec1c38047104202b40b742018b320fe40018c2d04020d5c2ae812e8403000c616855d07aa16641fc85bb00060a042e6837710be238cb1d8c24819f0fe406780f7041a080416d826b02420a241fc821284d725cc64b4201841a16641fc85bb024212bc16d894314561584100880e8427084c158859907f216ec920923d24621d6429a8a2b0ac2080640a82012e4908361ea859907f216ec14085cd10be21843d781a903560c3c3ae40cf8006033c106825d07aa0fe43a88561195632fc45380ad17aa0e2c410420d87aa16641fc85bb05025d542e682e506ee05b44308bd50f5e02ac16b40cf8aba033a100c3d52482080410640cf85b6033a106c3f90b7648c40da806909ea20e43cc87a310f9031613580c5041a0b045a28b9305b60fec5ab8ddd05ca0de4598862f16e90b0607b820d800615745b340c58b320834062426b80060b0413580f7168a0b1416d8b56858b44842e397b085832454062426b96ce153c74a8b6884bb0b6c1ab425596c203dc5c04253849a311c127d629184d09366f08347043f34040ad8cb2841b03dc2dc8b930b9a21a43db8de11689002691e92410b3204840018b61196a309c4e294af0982571c1a3814707be1a840a0815906e654ec1388cb7041a0022109c80f145503160018599167636dc1fd82db018a09a4172835716be1a84a6a8b26841317242e584cb1629079e3d7886112b907261ca85ce835b0d1c0a383d907f64f9c4af4171a18e481c08ac53323cd03deb1487af10c215742b5821e81c70ba41718c1c818b0fec1ea885f10c221a491e87af0f024ac40d580f306921d7205dc4f109d62a5a02dc8610f5e0b6cb8c4013ab5a337a004c4032eaa05c4a988103121e1c1c00940038b320c2c001802b04fe0022001c00301c607240628083072606b408a85990176016c0f3862b041216e407b886112ba22042e6420985ca2cba0f3c2e5166d072608a80bb07aa016c20b85990caa2dea0d6c1150176166402d86551695045602d80bb000608e40d8811507aa16641048557034f105c5bb4115968e5bd459e85570b6e2242071c6810177016c00180bb03722cfc2cc80e3170e18ac5bf8115170625740aac14510c104562d68b870b3205a427e85b92762182c2268b7c822315842e640e3837216640d88b830aae079a05dc0bb034e0e7c02d859902aa09042db80e30aae53bc2e68a9f152621841f28dcb05fa1664a77973e81c702ec0aa82410b32069c1cf805b16962cfc2ab895d07ca21843478dca8177000c2618111034e02ec00181b100b616e413580e316e653c4af191d8822316640d380bb000606c427e805b16962a2c59e85b923b20dd4455841d168503664fc97c4818b02ec062405b8bca016a064c59707f216ec2ce808d0c190316083816905fa0e4c20693010306231c126944b033e1c34376813b013e04e4127803300620b5433880c8811b49040da8945031d020e1cf82fd041619cc98096c10062044413e8d8880b705542cc805b010625741204083a9ba000a02dc15510be48f402d8aaf0481016e1638002805f2dec6e28ba2800700bc02d80030b6a2cfc1fd85990aa253e40f58b3d04aa2d1a02dc02f00b6020c0b78003056216d412a81ad0af60364b7983f907aa02b41008821101e0dfc2c686af0189020e2ab883280b700bc00185bb0b321734434878110c21ebc42f9241061616d4046810d07f20f54b6f923124665f14bc9808300d2050401e80b703d6016a086c2a3189102362dd85990b9a21a43c088610f5e217c920830b0b6a14bc12a845107f20f54b6f923124665f14bc9808300d2050401e80b700b705e43d3876d0392174a017c02f0b32000c109820904265ec408383fb05d25c2c02d96e51bc237743d6923d0e4e4ac202dc3ed0d2212cc2d8925900b61b8c08a81cf01d21a1c35d84d5021a0232104c20904a609542dc85cd10c21ebc6f083fb03d62e5212ac3ed07261cdc2fd871b0dc60bf49ef9111260210340c1824d0bc5094e1ef863110c21ebc6f0841716e508261f684b324b21b8c0e78687011a16e410482fd0726103410b88c906d908262da83fb05020824b8042138b6a22e40f3c5b50b72173443087af1bc22dfc34881e729f22dba0f3c3ed0e6e0bf41c9840d260217ec38d911127be1b8c1d38255039e085c1b686490d75038e5bf81b9152d031606295fe805f038c017800304ba0f7c10983ed0b6a1b0c2dd87370d9648c4260816d01f6094c02d82890746079c673428987f237841b78ddc84a70ac40d385e104a509763a8802e84270fe41ef85990b760c2c2e696df008e5d5442f886100d248f43d78147051213142e940e3805e0ac42ae80cf8d860fe41ef85990b76173443084e9042500be00180cf0b6a166401796f901c62bf40d38311114e19e2071c5b50b3200bcb7c840703d6342408385bb01c634041e98de0805f101c6ca975529f21bec0b6802f19b1))))) (q (q (q (ReplayFast.packedGroup 6 0x68600d85bb110616640a38009007e000c1f487611b0616bc3a786d30ac2024c0da85cd155a0804431417780120e8401f800307d21d846c185af0e9e52d4370819b0cba533c1de86be81775f3c002401b8176002400181770742199400d4177828e02ec0f181a107b200fc2cc81770db649f444c889f114648f43fa877f29e22a241c481d729560c7c0a883ab07520744a368a97276209020bbc1470176078c0d0803f153e0edc2dc8177173107d626183f0834300fc0018b6d067606820f1c03f0176002400183e90ec216bc3a794b50dc2066c32d81e30742006e058801b04d9078e0a38009007e360cba980f50ec2078c2d783e90006527c7de81d715120edc59740bb828e002401f800301762a5447f85b91b0605de26183f129dd02ee001814703ea02ec2cc8213153e13c40bb40bb8012051c3b08d8301ea5d4c05d8ff2842749f410988a282ef05dc54f4213807e166440685b90b9e173405d8555041b130c12041f596c607d454742018efa08020fac4f102ef16e4a75403f83ea05dc0a38ac3007e2d1445b8c62807f05dc0fa8b45028e2b0c2dd8003185a00246c18c570b2a00fa0fac177041a07d400180f7042507d60048d83028e08342c9817701ea157407b800900062ae40fa935906ad094e09283b718b1084e2dd8749186508360bb800301ee2cea100c3890cad072607d8e8082ef07240a380090006080410681770b7653c4a7787ad0f5e033c107824082ef360c2dd94f129d653bc3d684ef0aae48f40bb8d28841b000c0048147039208045718599041a360c58d927d06b204160828240841b177458787ad0126155c25f812484032a642cc8b6729e21edc45289551b062d9c1db8b928393072410080f7041a1b64a7a420d80062db42dd855d066108060e48003028e0834b368a8f0b760802106c0f715d1080643b8ae883eb1d841f493d9033a1e0a0e4c201028e07d41ec855d039108060a380091b0603d43b0820101a615747fe4201828e00246c180f50ec25d44b858ffc83eb00246c187610006078c2dd83050aba06d20f1c0f500062a3c0698b6509de3fca0e4c59302b604320e1c27103e906d6547809315c106360c682931f6506363e4912482c745cc8cb851120ed051e0dc80088223158465f407d80fa19b2086c5bb0a2e173206cd67926f1024e2dd85950649016e2db85570f25011e33586a50fde221a004d2c900b6002407d8599008e044408c809309821eec3d785bb01b2378408640938b76166400182530f5a1ebc9208861036a173420188f280b7002408c80470222016c1004047a5921664088800901f6011c2dd8093098601040c6812f080e06d4a9887bb041a0514688409381f6000c0a3809302c5051e07d8146808f002408c8111008e08020d6c0f71a19058e2cc8003080e1304a9887bb24821ebc922802102c658a46238d0d062656343a14163996a058c65d41478b621a442cc8407098238cca9887bb0df65d0c2bd87af028e032c9e584d4834f2d845c0966d170d063639b842d01f6059c20383292a61059e08981170082059c22185012539058690591bb097a3faa088c5c90382002408885bb01f60fe40da85992dbe0f542dd86ca8223002408c816102220f54b3b880f01ee105c4a1923d168a2cf45a3848f256104460888009023205841fd8a2b10221ebc6f0818c82c3000c12e8b3a822305842cc800307f6044459d81a71696070cb2841a780062cecb368b450986084c0a28b4703c62d02088c16107f60f54004825d022e04442618041064204bc0d3411189462454bd881ad0b8e1cdc08841ad85b62d5cb368b5c82c30464004412f82f60582088c5b1120a594204cc5bb007f13bc0e440098b92070401f80090b72026446e805b0b320364088810da9ba0432088c5991bc21eb43d79241247a218410784c1295e173415e83b281b3101c0f58d0309c20bb467b885f0221016e2dc8b3f16a216645bf805b0b9e17342758b7d09c25b9a04cc03f0b72002446e80470b32130c086812f0b320ca42e6885f10c248f43d78145028e032cb288aaf1a21011e5a88599080a07ac2618b82807f23740238009007e02b42708099035a165406c835704aa250c60f4255919e0d5a06cc92f01b106b604c84e10b3206b42bc82db0aae31620d6c3571286326204cc4e10006026416d8b3b12862d1a04cc35712862d6201fc8dd008e02640d6803f05b6165449797c50196003c12784eb05be2eba01fc3fb06ae095460c84eb007d09564b98356849f5c3c15e8e6a835b16640d6857905b65bb2126c561197906b62dd83fb06ae0934646409991ba011c0018599031a026416d8b3b168216e4275868481330d5c59c8b530b7213ac04c418d831a2d5204cc5cf10c221a43c0809883432cec5b2862b16d902663d781ac808f002446e8099008e04be05680c988861252023c4c307aa16641fd85ad049e24bc09797c5019659449f1800f0cee011c16d8c67055a1d0a023c92f0b7615540d0804705b60e145d7404787aa14240018cc50192011a127c4c30b760fec1ab8321192209361c38296813323741fd800909860c8404c8b58842702b4221849d0cca5b82106c01306761554ad68cd483430f541df85350489011e619833b185100260018047040200240d08c47041a09343d69241247a1a0cae38dd10a6a3422106c20d1d2a) (q (ReplayFast.packedGroup 6 0x217c91e81a7081605bcb3c802e834f03641ac80d91b5a217c91e8dc510d21e04b3b8cde82df034421d83e70f9e36b2034d2c901a210340ab800901b209dc1f385991b5a21843d792751166032c3a386270b1601a454f83b7173203dc10b893482af0344004859901b236b443087af1166032c23b414d8d260c9c13b96832c25036601580d881a300ac0a6815701a22d741ab800906b210ea068c009029a055c54683570876250c5a88a231b060edc068415780120ccc21d41539b0607020a6c59905ee002207ec4070b76164c2a784fb1b2a54c413493110e1203f4023411dae562a4a088c3eb072617d40a682fd22224c042b7410b8d862ba207bc27707ce4a143a3893681b310ec00440d1929a325a048c119056901861ec831c80b709dc2dd85990b9e0344331886080330064146402b8bca00aa00cc01902a900ae0dc805b0b76018400485c9080e03dc3b280d902220c84015816f012232ec0858cb28223018402d80f701b20d5c20380ad10360e2c190802b00c202b42cc85790caa04742708cd081b3172407b876500b6101c0308009015a0c2c06c80910b3200240f5811129ba125410781ad245e547a088cd11141e043207bc05b080e16ec0308009015a03dc0f0811102a632d42c0832102de217a0a9c35700b60184056859910360e2c2bc811d8aba5d9c5ea40f780b6101c0308009015a166407b80d9022207ac684849529b6126c30f85030cb6086a088c6930b5e0a6419386e704360774a4940d9870e206a02dc1b901b2166402d835702a6044432a8b6c80b703640308599061603dc02d84e1173e19540d3405b8b32016c5a8827f1705016e1ed859907f6106c02d8ba2812322a404840d98372002434983ef00c202b42cc80d906ae054c1fd8d9f03c207ac08e8b690aba13845b3415386ae2d84088c40503d600aa06cc0610b3203dc06c8b511702101427081eb170503660048d9f06161a4c0568599070e0fec14180cb05520364917849481b31a4c15480ad04424e9424a40d18b721664bda40698b72166406c40618bca06e403080d10012068493f859903d600ac08880691962195466240698b3207ac0348cff13fa0432034c5990caa01a468d411196fa19545c840d180c200240d0927f001216640f5802b01a2054c6588357139232f42bc89330aba04441108bd082a7034493f859903d60f6c07b8153082e0e1c0348ce1048a34542478d1682a733eca6e8cf881a349fc2cc81eb00562df45b18b8d07aa105c07b8b7104462e2a034c7510b3207ac1ea85b9070e59dc1418611077e5c1440780d101b6054c034911b128a1742030c5e5037201842e481d10eca00240d0856106ae16642dc840510d617340f586a110c200ac35e92450cee400c65d81e316d901860e88009034215840da867707b616642dc80610b9a217c4308869248248f43d7878111662464b3b815719162e1c6838a1d01a222f20f1c3570b32093c2bc84eb0aaa00ac12641d183a2002434983ef034215841ab85990b7210142e681eb10be00ac20c811d8b3216e42e688610f5e243c37d840503d653e40048b6516c22d7c5b488cb071e0b7c0c180cb06ee2c9c15583bb023907460048693034206d6090856107b6166400485b90b9a217c4308869248248f43d7878111662464b3b80cb007a054c15492b5036a101c26095c709d202dc45e8372836b02bc5bf41a18d2a4b0c13d419b8726089a0bbc03f0931055628288c2829b0e4c2fd41478b5a1b7a082c3e103a1038620694c2819f0fa49ec40c5822e3a5204cc35718e900ae185802a81270534184403f81c2258200dc3ef2d1d0026001801b012616640048147007e026406285bb0216490491e80cf1572499c4519245101a17341078200819f13bca7493528133000c5a58ac9013230ca01fc01b028e002404985990006317461581051685002600d8009007e024c0a380cf0ec2147c2eb8ac109e2313a067c01b028e00fc04980c50b76166400185cf10be0bb41598253185d03160018b3b16860edc5454093807e051c049820d033616ec04981770b3200fc00d8003018a2004065833b186622cc3d687af019e4ba2062c5bb0b3231540aa85cd028a22ac3dd80c48337024c0bb803f00362d2c19d8b4082ef051c01f8463000205dc049867e82ef006c001835f10be48f40498aaf16760d645a5410dac420d8a049cd830011006e01f801b0b76051c0d0809329de155c0cd4093834204340a3801b007e000c0cd8557012606d41ac8b14821b051c00d83df0b3200fc0bb80090006360c11e868d03c605440fa810c83c7403495084ff0de104161ee810524f906860bb8009007e1d8428f419ba9ba09020bbc01b0b7600fc0048003028e05dc10494f129d653bc3d687b709de22940cd81e30342499c126419b807e00040a38177003616ec0018009041253aca7794f10f5a490430c84ef01a60fa43b08d830b5e1d3ca5a80f5191a1b84373819b1b62155cb2582e70a4a3002104cadf0412078c3158359041a2c12104cd83160a024c6f085570f5a0bb40924201818a09020f1c5bb161a53c4a7594ef0f5a08240d0c4c3019e09020bbc01b02ee16ec2cc81a10b3215842038218834315843bd926682ef006c2dd88830b32051c01f81a102ee078a0d0c01b0b76220c2cc8147007e06840f1c56101262c5420381eb0419) (ReplayFast.packedGroup 6 0x6e409e8201005900ee254803f01d601040d081670372045c08c803b07d61d1c0148447088a0b3401880b901be516c01f80eb0082045c0d08447006200a41f5803b02ce0b343a381190372111405c80df027e05ec19e8019005a061c362844300121d948d3413faf925cea06fc39303265cec2ba93e3081e0a6a05cc3410672064c37785072e75010609e819104ea4d6cb9d403b807e05940af827502ee04f2016c0eb005a16b44008041255a00ec0978723049a0f02016c11702320d9408980fb095200b41d48029049e0f8c2d282970806048414284af06be4e4495e8019027e0e1410c85bf09f63bbc0ef87bb0f7e0b543d787f10fc606a40d580b902b2037c3c884a10ece19ac13981ff0585069625881a5097a00a425983f10bfe03f63d687af102203f4497841681fb00a4bc98377096a58ec07e44b5af260ddc01484b5063a0524165837f2c760ef225ac02905ca0b2c04184b4896706e438b84b3097a5294a8587ad0996135c219950b0da63ae226bc4bd2a1652943d687b7114a132c38b86770da635ec1d282db05be0c3cab882c689971b4c21980290402126427e85230ae6379a259c677096512f60dc802906b2169425e83a9037200a4262d48f06b112f60dc802906b2542c36981b900520d64a5287b7114a10cc75c927d065112ce01486af0c85069621984b1034a529438b87ad0cee490491e85b31211069621984a9037200a41ac831d034a12cc16d82e5082e0b2c0559511096b14841de44b3805206e41ac83d510221ebc25941a5886612a401481b906b20f5418e84bd101e204492087af035206942b2859f01963b841d180fb12ca12d225ec02905b60b9420b82cb11ee14841928083077912d62d68433005206e41ac83d528321a343588751077a12d420b892f096512d629582cb0cce0e2c325881e896706a40d285911e0912c6014828d294a1edc45285a503720d941ea84330e821b4c36d86d906da3ae41d544a981d61a5426944918922013c22b4003800612d2253c00310051276001883e8053000c014449980065a7211dc0030475123e00184f280ff000c03f448380065862228c0032d110d76001835c889b000c9b544438006514221ec00313e510ee00189948863000c540442f800623ea212c00315e9107e0018ad8883b000c610441980062d6a20bc003194d0fde00189b487e3000c69943e580062c021f0c00316250f4e001856287a3000c27b43cd800631fa1e5c003195d0f160018cea8787000c67143c1800633721dec00319e90ee60018d1e876f000c58c43b3800634aa1d5c00317390ea60018d0a874b000c64f43a3800634e21cac00318c90e3e0018d228713000c5d043858006343a1bac003171d0dce0018b9686df000c5bc436d80062daa1b2c00317090d8e0018a9c86bf000c50a43598006344a1abc0031a090d3e0018cfc8693000c61843478006332a199c00315cd0cc60018ccc8653000c65c43258006334a190c003158d0c7e0018c3e863b000c634431980062d22189c00318b50c460018c4a861f000c630430980063032183c00317ad0c160018bc885ef000c5db42ef80062cd216bc00317c90b560018bf08597000c60842c780063022162c00318050b060018ab2857f000c5fd42b380062c82151c00319350a660018ca2852f000c644428d80062e92144c0031a4d0a1e0018a368503000c68c427f80062c2a13dc003192509b60018c5284d7101c2e082ef11561eec6e881b30df6225a134c0f10d5656da12ec243046e43aa114d165225608a48cd4135817e04d4b3042558d5e5a0a01bc3fb006d094e35f86bd09521b32128d2d300b22132127c0030376344a126c003170a56b4687423d8e721cec019422781a603545d842218eca1b0210cc0030402343c0018cb9170a000c0148c890806084e00196371a25083e0018ccf16d656b465740bd8b7a16942ce862b248248f4ae384c11ba252bc3848537101202f4023420980064dac20d420183ee06ec100800307f6250c20d8d3a8403000c1fd8ccf13b6334c38085bd28da0e3445588af0f5e1f045b583e30b4a0fec1438e3283ef000c0dd802883eb07d45b386d916d907d636d85f683d707ac3278e0d23361c9c91441eb8da6214c706921b0e5a46720f3c0030ef2342a0f1c6b12b6d07860018cc3171e237c67141d180064c72022c0030de601120dbc00318965afc65c41b58006312c9e68b00835b000c25a8cb907122fc20d3c251025604cc7964189800633f41c38cc282df0624951415782ae302c36d8bd482af1b6436e8bd88217000c3818be481fb000cb3740d9800632e46898d05170a33742d0961e81a317142c7406987f651b202dc3fb21bd015e00185ec805f000c0db402b86fa0afa004ccf100070024015800301a2015c964400d88560f2c0cd40098056034400480d90b3200bc300800d0aae05ba006c00d05462db2017c069005e042c1f1859901b216dc004800d01a2016c1fd86c305d62c9c07e88ab115e1ebc406860f035503f66e287b52d562d7a02dc37501b2002400680d105622d8402d80fd09e232d419d8cb082170dd40068cb30d862d92034c00d00d232ec0858b6c80d3166406c81e701a2002423b80cb0b3203640d583a503d500be2cc80d9001a07dc56e400d801a155c06c400d8056055c03480d10012036400682771b5a))) (q (ReplayFast.packedGroup 6 0x51f202bc75f0fad00762f586668037015c030801d02a600bc06b83ef0d26042c3b08a230c023cfc00d86d30776108c1bb814b05c20c1c25396a3058d052e1e681a90131042e030812100ae00740a9802f01ae1a4c1f7848302ee11dc3ef827701961e14b3d805303f2584c9948427064e0fcc2c882830341035e06b802f0296042c18f834906260dec1a483db063e0be418c896d111624c418787ad05da0e52085c2e701af00bc18382f7094e0b141ec80d70422042c06782ef03860c12085c3e90ec20b5c253830706ee25b417782c711160ffc2d787ad296a1d3c92087f902161a2c3708355250e13040ee81fb277e0c120a9c06100ae360ca90401d80c2048402b815300c2048400e83a10381057e18c82dd0831007603080572a4200740a5812101ea00bc06787611f9e06d416e831f06fa0d220a5c12102bd007603080572a4200bc1f4876108460eec0678121050a288c5048693062e137415585750ae60a94b278785267659ec0a592a30ace48bc017841102ce00740da81d1204a0aec0d3834d1f5a0dba0e8c12702020ae47a68373075610d41ba41b5879a0df404c41a79e6a04cc824401d8322097c42b8009034e0074827872f20a1007600e92c0834f433c39790d282cf08940b381a704be215c004907d22f2450c8cc919d0c721daa0d3c1271ecd059e819800910ae069a02bc0610242059c0da8057064906d61ac828d11be0ef20b3c3bd051a0ffc03087030b821d6445787c102ce4a1c20b4167881600bcb5d832480c301840b38359077a1d44146416780c206e41594061805210940b3806114460edc0da8761005213743498a091b060fa41ce86990dc6108c1dd81dd03b24faa030c0291b060f84212832100c216d420f83fd04e20f7c1b185c11bc21eb4920923d0f161304ae3835111d1018601483211b060f841f48761084a0ccc1ec81d10582075c03083b70b5e1d3c369820d294107461ec80291b060f841f487612c96107c13896991bc1059e014842502ce0f920dac7eb0665059e3a8836282cb07440da415f81aa07fc1894081810205940af81671ee908fe380888c845b17ac3ca4219ac720d242b4834681a316a425180d084230ba4142812103690836ba687f683ff034c06e83e083fb0a140698f8a83e34b2cbe141ef8cba1d320d7c7650932488a0d6c73d0932542a0d4c7eb0749056e0ad859f0765069634d80f083430ca41e087eb0751056e1ea955b03520d1c0ad83b2830f0ca41d4966d06b105ee96985db08a505de1ae83e5083e0b7c160416f87221b5a0b3c16508de3e1a0b2c08102be12142368f7682bf1224243844e81030204bb2848b08ea477a0a7d14f22c214e48524149847e460a09fc5310a66434a09bd141045a08a208cd175231212e47e44117872638aa081c1bb005903f61c5805a81d71c0402d40e78b560a7a06fc0552125036e2d488551c4d02e62d4941880c7018c1d383c7076a001c33b93c68117160c2c481a311261512020c3e72ab9008e0dc83631b06095c14680cb004600bc1b6403f9b0610641b68405051a59b4b1b820d0755000e0e08029070e0e2c00182cb01060c92001c1c1071610341bb800301060bf4177908f001a167417b400386ee000c020878f041615f42ce803e8113147417d4041870e0db201fc387069100ee30f86250d8100b601d83eb061606e40208029005a0d7c1b2824f0b4a0f8c2e0803f078247643818085915622bc71987af248a1f04913829c807f101c17e8dcb11561eec6e894af28da571c26086fb0d42156c1c2402d80760104016803f00520f540428431051a0fc42d18751077a02244078811248248f495487af0982105c0d585ff0206036c45e408985fa0fac01495250716022c1654085808200ec1ea83fb07d600fc042808906de0bf46e588ab102251b420a83890716041c17782751d420bcc2ea408b8156077c75082110601022629093fd10210216020803b010a0f541fd83eb01120bf40458443082a091440784bf0011022e01f82ff04ea0bf47468ea11b0a192c358816e8113372c45587bb1ba252bcae384c10df61a840b680fb057a2abc9ed8298810b00ec1f580410232052449c8443010a066a01dc1b9005200ec1b2824f06520176203835f0426043201dc02900ba0a34044802900ba0a341fc8325007e080401d84fd056e21940b6818302fa022c1de813d118203ec921408980520c941d180fd2c51017601f81b9040200ec2978041005a00a409085a507ae017424c86f32af622943c080b9068a1d940228f8d035a091c2f780df0306022486b40df834a42448ed805908b10226044845b2a5902e62268451082901760dc820107ae169401f82b702da060c449844d08a2039c20a813d101e204407d9241248a06bcabd86db06d901060dc85e5008208641c98377073e017405c80df05be0f3206fc0df05be0a6206fc4ad05be106205cc29706ca0f041c281730e0a07f43ff87c11db1027e2d283dc80bb0c2417782d712a20b52020c1930082171ca7985452b6e1414281817703de0772020c193033206740dc802d0082078c154813729e5010624d8029044200a433b80410196177c2208d53051101062e3803f123634f4a5b803100ba5184bb0403b84ea027c4498505013e02540cb813b296e053c48d83b103e20aaa016c1a1007603ac01f80ad0032) (q (ReplayFast.packedGroup 6 0x552a0a2c029021504360168060807f00fc20b408f8d1a023c11e96b081ef03dc7d782911fc903de1478293221d034e099812d1f85020624d80810019020e08c8fc1096e3f0a03fc49708820032025c435001900be2a985a507c61b6491684fb113e228c421877f0a2606ac219835a801b0034017804b0106034c67b807f16f9034e006802f069e012c0698cb1091a33fc04180f7019635dc3d6815316f903de0258f91005e00341a7804b01a632c42468cff01062be433b8d4b04ce310c34a8cf681a700bc00680d30db6003401780f701a7034c67f40f7805e003407b834f0f9a2df207bc00d005e020c57c8d572b99012e017800d16fa00bc0068cf901062be41a785c1009633ec2e180f719fe1b6400092272cda53d444c8cb11886490491e8de7250e47642c4810d190104462e1875f1b5103de006802f01a71d8c1a7404b8096024e4558aae809700bc0068cf90a16012c0418af90b3e1ebca6c892118861c048988e3319fe04044028c808107003401781bb069d00be0de81b904fe00bc06983df01061eec3d78d7711160a246c18280810706f40498083057e0dd40dc827f250e09ec20594c8812706f41ba81b904760a1c3b080850511020e0de81b904fe0b9c017c02304d90036017800d02220ba45a0402f822203dc0068083005e05b43e682e9189e024c2148145009505b608882e3001a0ba460c4145801a1abc088814524be0bac2958bae822303dc0068083005e2afc54a862b0f9a2c1207bc14501062c3400682e918a900360b6800d028a03dc6628b9105c632543a8811081ef00340c4804b005e1d4429088110f5e1da407b41898312069c000800d05d60b8c0cd8bc0834f06240b6800d05d62f420c4c17702da00341718c6f2d0a2d8a0bbc3910eb505b61fd841b028a2e440a2800d05c6325446f804b2d0a0bac5fe400d801a020c0a28b0d02cf0fec20d400d81062a540068751009500360418adf028a2c342088393152a1d6c0068be8828b1d8c017410da4aa012a041c1bb005f020c13f82e9010609fc017823b082209b4086828907de0fec0c489432cee1c641c7881105021ebc92c9629077215b4370892c821b0fec041841b0475020e04185e504f5020e01682db04d901fe0a281bd028a01fc02587032b5a374438e88af0b8613f43e095c702da151203fc1450106054c44c880f00fe0434b3b8c4328de5ab467f410d82a61eb40868abf15be2be416f8aab02de05442ff410d820238cc37d87010e3a060c1b4407f821a320403f8ad0821b051404181530f5a0004206816702ee556c658810d188505de1a28abf02222b7a0b3c14502a6203c0b3967715f1059e0a281530f5a1bda0a9c5c1080e490491e95c70eb22abc0b686fb06d21c720a2c08304da08ec13f830b00460d3c47b81e105c6203c954827a81075dac45587bb0106054c2e0827f1e3a09eca3e87e90096082c0a24153810600a4315828881075dac40887bb1156054cae3816d0b82101c55787590df61c0c1b4804b037e33ec47b82db05ca3304648808317f1054ebb587bb2b8e05b445585c1080e2abc3ac94af0df61c0c350836900961c740928f1d19220b9c1868bf8828b0b9c15f411180961034000810daa36044207bd55b171102361eb83fb082a203c2e083bf10221ebcb8a85a50836023206cc5751ea9028e06a80d318ad024e0fe861680ff556c3db88a50f5a48f41fc85a305c609ec1748c1928de1704a488c950e321c84abd40658126028a025c065009633540de83c28097012c03f8ce516e21f341e1404b99c2012c5b8407f878617a4a378c368097168c1ea83f9009633940328aed0f52556c38c87b7114a1c843a0406583760f0a025c3c328de30dc0dd85e8808311549a38452807f10641fb8084804706e4015803f04ee03640dc8409021a01841f380232b3e085c02084210b16012a020c21704ee10241f3804101ee0394032402380461d840b3403f837200fc030807f05c2106203fc0d9007e04340dc806105c2051201fc03f021a0c1c0dc806101b20bbc0a982b102024a1c71987bb0ec206a403f4153860e0c1420582772c7259e416587ad24d21bdc162403f807e054c06c8419021a051604c83f70ec205da01fc1a702a604340dc806101b200fc08092871c661eec3b0924503520c940a28499249906a692287af2c52499c38083a3098621ca0d3c15301b206e4030810d0ec201fe0b3807f01320fdc0bbc085082d059e1b6828d06e658c437b407fa50e1eec3d7924500fe0c9437b83f080ff169493e807e82a70e8413b81531b1219cc10581ed03a5054e0dc802a821b06e4085c02f00c1036606b812107ce21d401540d78372018203fc36d10e20d1a015c061005e01fc1b6836f003610041ed9267083622641b2870308020df417c923d0ff200ac3c5875706aa106413794bc80ff0184017807f087a0f2c042801a80ff5704030801b020203ec017807f2a72226203fc73d24ce02643a8820f056a086406c4061885e0d8c03f8061084901fe0e08363085e01fc085852f01ae0ccc08682b302970fa443a410b838201fc1b1812502960ccc04f82b307d20d8c43a810a8297262c085d5ad0849035e0e0898b00ff07041b1807f066610bc3b082b3010b027c086407f80fe10941b187610c660aca03fc363068a10bc030c01b0b4a0f8c03f961f010a) (ReplayFast.packedGroup 6 0x1d404040c9804638dc09080ed087e1adc06d40a180a6048409a812680fb021c03e80cf00a60484064849508924ca203ec0d3026604c4043805300fa3c6c11780a0819f033c01140d183a603440d58202819f014c0678e370936051635a8202819f04ac067814b028a04d40a688dd02b50516067814b026204847e28191032e3e847cd815f02b6051401b86af02e656dc38e415f8a1a143c7e089491f9505368158197200e14342879027129240c20a5c0530242021c0698127a652015424a40cf804604acb8080a105d61d8c1c18cd719be23d426040a18256008cb808763014257045ed40a182560ba41c383810c122eac5f382bf0981021e0b2808080cf53cc38a405380a600ac01180cf029605341368066803b17c400e821a80cf019c090815f2b661abc09382032bda0284043414d819e052c033819d00a6008c0158121029a095442c8fe9049256cc95786af024e089a12ac12102ca56cc35781912b6e086438e41658046057eae99416829b04840278df52a6622520a5c0cf00a600ac011812102965efc0a68f7303f23dac30f86670c8e19247c185310e3a170c31d414d825a085c7ef414b826604c4791812384163c7a067c0cf0101021e5ef808717d5033e02981210246052ca99804f019d048e09581231fd204fe7ef82111fd5033e0ce813f00a600ac09081910292052cad986af019d05260958123007d033e09086bb019e56cc27140cf8242049c26483ad202e56dc1138715029a05240678fe2827f014c01581210102564403c86510166013c0c8852d0e3a04fc06781310e0205948f3412784ee0b4c168832d1201014e093812104aa546407a932900aa014c0af807f2c5617e40118121024e09542e2815f01ea5464994805300aa01fcb1582870bb21ac4b90428780fe1adc2fc42558242049c0af80231c6e080c35a808082bf0124a994127804604840938049016622543c2414b8296057c823820b207d057e0d382112075052e822903d041a4132093c023029604ac0938121232a057c7b581f91ee5057e02a81f68297052c0999045042e40ea0a5cf331e62082c79740cf819e3f540fe8fe0819f08441378fd0807f3f4c7f5826f1fd100ae0de8023824200ac0af80cf0242042ca90814b007e5934a9081210216057c0a580cf0046095417383072c460b2a12ac10b087609541a440cf8242042ca908023063210641b682e705de0e8406796230519057ea9080230562057c94387bb05ba5484011812102160d241ed82b102be10ec3d7888b0626360c12ac0850639052e3b0814a847f08fc12a8287058a1b745f642c5a8de0ba43998bb2850f2f3c174946f1751095611f82eb05ce095436e946f184d095617382eb28de311a11fc15705d623b20fbc5c50df241b4986416582ca08440fc91d682cb486c0fe91ce82b7048414382e305d62f12071c0e3188e0b7464240999f963fe43978ffe807f00fc04c414d86460ba411f41499ff607e47ed414597c20bac66c413d825204f403040cd81b2076a046c047019a02341e28145005a042a0a2c3f5029102360668145011a052620d8346811b011c066808d02920a8a046c25506e60b141c5808c82930b7c0bb82c4828b0fe41b940cd808e0fc400d8145068e07dc03083ef2cee203c4089241247a1ebc0ad85af06e64a1ca5782a30d420532023c0cd101e011c0a483130822054c5a14047808e03360a48ac107aa59dc97e82eb185630e40b28bb10bc22d0a023cc5702922b04189859f101e204491e87af00d25f1462c80cd0b862d0c91e82e31ba252bc27c86ff008d0b0e0a9880e829306ec189406b80d605248be853923310526299814885830ddc9fe88aa857f1eec92093fd101e22820b3c1bd00c1040e0ee8f5e806f00dc0818b80806f0afc54c82e9006e2d12081c1bd075500de1d5946f173e059c5cf810316ea0b04452924d20061b4c33b82c3006e032cab5909f16620b7c5ab42c386ee0dfc4788b3085831e043db80f31aee0ddc1bf80cb0baa2cc20b3c16716cd040e5cf8103153205dc1758b30857f06ec1d542bda3c207e48de42bb86320b6c20c42b5a8da0e12159c6d31df6055a155c0d516fd0a960278040854344c457e4245848a2aa214fcfdf1fd214cc7d2429d9fce14d47d1429b85360a748e081f924090a7610581b523990a6e8f891b303ba4792149d1d503ba486207bc0bb031a082c07b428985ea46aa143cc85121a2bf2075c5bd01d50a06231865884ff118c1e9427b88c60f42139c46308bd0036240800c84df11fc006426d89da0032133c55f0019095e23e800c849b11ec0064241886e003211dc487001908662ac800c842f11d4006421188e60032107c47100190836237800c841711b400641ff88d600320fec469001907e6233800c836b119400641a7890a00320a6c805029904fe09f81b482cb069cb99415582420592013c02702a907ce1278b0283db187c24840e781ce05120c7c3e3031d078611e81f283bb11e400641d785aa0a5c16c831083a3127420e82df05ed070e439871d296a090209fc13f219214e490d41bf8522184c15c82f10fce1f942738817065d06d686191eb0a6a47e20d5c507039d06a621c954309aa151c25282a081a7034cbd440a3801a157c05141a785d25c4a0c4c0a117620ba45f540a185ce0bac62240978142025c018416d8976)))) (q (q (ReplayFast.packedGroup 6 0x32e06585d8819f060c0a38080817f00a40c180f901b202fcadb94f30d6a033a05fc13b07260bf40c180bf1b8e00a41b580f90a0a00c406c8503012a06f404580ef027a02040cb811701fa05bc92586ef066a188c05c810f01ea011408f826701c502fe014813b072603e4282803101b2025404585c7030602cc0cf80bf00fe051e35a95b6817f0e4c12893c3272205ec05f832b1c76448444e413b805203e406c875f012a03e42828031005204ec42680bf112905168958005034e449a09dc09508a6025437981832b6e53cc14d86a101f63eb40fa4139a41a4704137920481f300a40c181da812b03e4014408b837600a2022c18d015e011a014c1830052067406481c1012a02ac0228197027604e40c282750ede52a41dd8034808b07042e3830309b209d2014c223028a060c0a3819f02a2022c012c0290372011401284c5075101160d68045030e0e1c192414787260e5c1cc808b005a00a40d781e70bca07420a2c08b037200a43b241438476082c0ee8f688257055c3af812a827b1ad435b80c703dd04de8bf81ed22dd04be1228a8882571d9401481c0824b08fc983411f816e0044057867d04ce2c6a077c3ed01dd045e1c981bb032e1c6c19f83af26da188207ec39305fa03e40c18117222206ec9b6837100ae5b6a07cc5c303065182077c75f023d02de05b816715f502de54b80f915c2018407e8b150ea22bbc05b838b155a1784569946f2e6102de54b80f915c21d4457785c107aa0fe420888e500c2016c075952501de1bec092880f248248f40a98b0f0b3e18441418159016e231c45e8ad281fb2a5c07c8ae10ea203f4577838b155a17840bb973281fb2a5c1fc841100c25c5429d82c3161d03e60b38afb01f21ccc58740f9952e059c57d812b00c1039e1548010818710e40ed4011802204940b38abd01860f540738ac300c22a2c3a8873315762ae407c8ab70ebe2b24156922c81f32a2c2e085e1118e2a8437d80fc81cf00440928167157a018407381b1025d039e008812501f20182061c061002204940618ac301ce03e6564826b1515030e0b38abd01ce2b24b6c922d248a0fec42497152cda2aec1c58ab915422a2c2f080c3156d039e0b38011024a03e45618abd00c22a2c399875115722aec94980e706d6244207ccabd00c203e4097cab9151604ae1619676802300440b38abc80232a2c03488af0f8222ac3d7801115920e341fd87010b7a250c45f85a50366063c719401192862ae40308011157616f403488ab151608e456184fb0b3e540c3f880fb093e4c32008c069002222c2093caa7154a588455a411f8b5623f208dc11b0412068208dc45106520cc42269714823304dc87e410f821e0af40ee820b235d043e90091c9036a47b2006d171230a00347ae410b821646e47b582172351042e085800d03fe4772085cf7303f23dea023c0471889020e08c816d010503ce96580d381a6474490482571f11034e06991c504763dc2069c1dd001a3e12065c1830ae615d42a240bd83a2075a04bc0d3022a009405e8319083a24bc15694a51aee49340a880cb0da6042c0e8839110620cfc40383af012e003c0e481ca817b0b6c14c80bd08310096085811507f603cc1ea859d004a204420a837705ca046c317963b05dd03ce085811501a6043c3d6880f113252946bb80f3249a054406583770da60614403833f290a0ebc04bd4992996074404b81e51a7a00c2087c3190b8e0bf4920923d098252bc6e880fb0d421beca9d810f09ca12ac42b8393027a423c1d797888237171c315859d05b6106448582a2804b1694012411581a60c7414681150bc20b94165411585b6105a069c02d01a5023615182db0119022601483592006489c2b4867707520d5c0978146807b0f8c3d792450fda52946bb924d244e00f40a1815d0daa0222077d4472f2503b6014806081a7548403040c98372022a046c08d06ad022e0118060810f1464ba3407d824257b40aa808700fa2a8c35780a10f5a4d4c04540a18b86490419b84c0810f048438e807d2bda0554043808b8f9a0622043c40711aa4d4a042c07d05d20bac09095ed07f22a8c02987a90b4a1bec385894b010a51b45d488c70e3901f60aa807d05d20bac3b18bb880fb055403e82e70ec6313203ec1550ec62fca03dc05f0256019e0b8839b0a6a14c485f405f81da017c29a85392079017e6ad900a80a7014c090802300be019c03d97770b8a1c542a5808b0ae209a426d864d0d4e07849998c7880f7019c02f802300a61c542e1807b010e046c013869b092a028487a80f1032605f4449818b00fa08c406992bd08920cfc002823f0c120c548434027814e009c04e40a18e2a170c34d849501e20154449407b8e2a01d403d81a4810f4a94296406780be021c0c8806680bf028408a805f0236008c02980a10242064408f871d0e0203bc0648126823f17144499351092a4f2c26f85030896073a02fc0a10046014c090811f00be15c49a880d9032256ba08fc0a1022b064404340eda082413c299900e8143008c090805301da028404380a703ed03b609085490e3a1c04076811502623ea42998fe6822b045486340efa6123e0c0968ff081db04842a4871d01da04ac380920681db04842a4871d0e02413c90380a102623fea050c0a1019302fc0118053024203240778e370d2a05149af811f019f) (q (ReplayFast.packedGroup 6 0xec01591712372012e1338af107022bf201fc1dd034e474c25d8fd6805702ac00280b1009612bc01c8007005603d456180bb01ba37e401f402b815602c401a8af1000e01fc154802b2cc101fe12d825f03be2b8c01b837902ce2bf201bd18704de4612015c0c1000e036c1538ae307ce0fbc57e878d1635001605884af007202ac0528225000e09b401b825f04c2096400281c500fe0904025802b050a369c15488292cf6598409a80c101b61f1405a82a7059e05ac1f78083205241d40c883c92159020e041904522aa421418a82b918e1020e39686f3053500ae0588007044a029405584af007209b401b825f04c201fc025803501ea02ec0418c3b00560e04623407f895e45c403f80d51fa501fe8de800505220714b3d9661026a036c05a903902d641fc0218e4703221f141e490b8806f02c413684af0072001c07680ef006e02bc137807e806f02c404884af007209b4077800701da00d401b80f1016209b48dc886704b61cbc8b84037815612bc07a82852cc202d4b3d80b104da02941128241009609bc01b904501fe04040789155038e18e410287d325661db4414800503be05ac84281410cd103c6357900881df02c4257803904da47fc0588087810e46ea076c4af026a00cc0b04091800e1aea043c1f923bd01fe0a490388067030c108826f23510036030809101da00342f3952b032603c2006c057007603b4048810700da001c0308033010e192487286410e2603c43338503032606440c087b91d9a03bc018800d021e0a6c085807f01ea047c09881330e5a3c8a043c0610a864f2c05e86b52b7d00ce02b8107000e018432d80f1047a064c0c88181092a03bc2a193cb0b1202f428180870d6a00cc403867481df01842a08641067e48bc03f92bc81db0244030818b0a9219240784091830603bc066406d80da03b40488925056e19240c190f480db13f403640ed83160ada03fc01b034649aa036c21d03220202003c07f0322078c003849300d9034e27e80d6812b00d4078408f82720a4c0d3824d239901b601a807f03220184134400780fe06440cb805701da00a401d867700c2013c312806d004a1adc00382b721ba1164a408695098e02c42a48603011e4e9c328870f067e0eb402980f280ff01fc0698095010103ce0938a88812b018435b8095011a241a069c06109361adc35897210049003600680d304ae040a069cf5b047645ca03fc07f0d6e125406940ed8326078c0ce849b033a02040ce80610d6e1ac404a808d03e2034a074c0e91fde04b47c040e9826604c479440db81ea030491c400f81b603a4105800e81d345c40fc917a81b745f48c281b522e5030e06191b9235608348e340c3818647740fe91fe818706d412691ea8007030c00140b98172000a06cc2a500050336066800281af504c00140d183ee000a067c0d10005032e3b1800281930acc001402f805e000a062c111000502fe2938002817b036400140418082000a02bc057000502b606d800281534c8400140a18f9a000a04cc2030005025e44a8002812b1ddc00140919df6000a046cda90005022e71b80028113389c001406da666000a030c5c3000501762e28002807b169c001403b8376000a016c75f000500a60de8002804b176400140238b56000a00dc5a9000500661338d00801f07748b74009903a091c31a40038006032400440038046035c00780030622008c076836503e6018400c805d06520e4c17e93012c7622640444019801e000c188829704e20d94203802301da07cc1a28019070a0ad4109803d11550066001802300c200a400d801906ad006e014800f00060c4414b8271004603b43b281f3020a009447781b6801f008c0864003801e1044004801b07ae00b41c4894301d601a41b68377000622ac9fe82ba805b003c208802301da0024030802d0006025c100402d8b82104400d83d7004603b43b283fb20021a8435e867700d90096011806107260092007c4110012008c03085e5005a00a447780bc8013008c030802d011600242e3802301da1d9400d8061005a003c048803b0df6025404680990ad2226491e8dd10575026618c8751063d025600d83c106ca0d5c47083108077008c07687650012006c007803a8123008c03080ed0d5e094ca4d403b91de008c03080ab005a03b40488221079e1a7c01d807e8123171c157802300c202ac079400f91de0004011806101560244062842d0236041c1cf80e9001e044c11a80312bde5b02004c02301da1d94030802d00121c5490b808b044a02ac7c7809504764892045c0230116018204ac27b082602a2045c5e50179006674a81130031006e00d802300c203b4045824f004603b41928061040200a427087330745022e00d802301da018408a824e80fb0ea40458afd00fa321435780950f5a4d4c22e8d00812b0ea491e80a1155e3422045c1bb075101f62028afd250e1f0445785c1155e17f4684404d8022378405b4025806a02b40c1819f02a206ec15b8024806b02fc00a818300520254067819d014a065c027804d00924abc06580f90ebe01f417e833f01fa0ebc1f5803527164d7a03ec0cf033a02fc05280f9019601240268095005206f4045818300fa0aa435995b680fb1bcc092807d028a0044147809881f3032c077c183028d032e01485c70195038e08c825d0451033e01485c7019e) (ReplayFast.packedGroup 6 0x361c5838315d5002603c865f00da1994001803b00ae1164917800d002a015402c87970de6060c3368009019203a407940798006126a03bc2271e2101ce549906311b501c627f86c5017d00b61c580ea8047008c016822a807f00fc7f4406580ca01c47bc820b1f0901c611d821723d101969048f89041e47d2025c6b7241101167f48fd5036a3f82021cfdf03f23f4a020c289008214c429990bc8083146c85b403f9fc208347fa40358262007c05b84bb021e00ce35b86b12e4202a200fc01f0185000600080190092006c04b941900ea4cec30d8063019d009600d84d309a21adc2bf80248033042c0a1810b00323db40da8f74806342a429991528057191c04c40198216083c12b91aa800b1e2486040038322001400c82b70a92087446985870b12140c001802b006201fc04e8033229e0d4c2a6959706ce09f4395938723e100ce002801903220adc03f88d3013a00c40158003043a140c2c4858703da1524019854d2b2e0d9c13e93870e5e1cb48fb40338e5e4542018c01900760014027819700ee14bc0cb81910032001415b81ed000600ac018803f006a087428188d30a9200a404e8007016a01048ae90a522b6181c0388637006609cc416887907060a02020c72f22ae429c020863d24e6458a020c14100e200cc3b988271056213c13f8381070625640ac876c807f41bc3979070806b00c401580030322001400c821d0a0615d415b81ed11a615240ce8197005214bc1a2803504961c3c04e8007019a02d402191112d4e00fc020907120be41cc121812a808718b46ff922f01ca06a2020c24b068a4444b53872f008100c601581910076001400c821d0a0616242c38549056e07b4469804f032e14bc14a80790a9a565c1b380b300620d1413e80b5270e00fc397852f00821cb4846404180821cb4895404180821cb4868403f807e43248449123008301c40a08042807f00fc395908a807f18dc019872b219900ce03880328057000c00c8191000a0adc0f6819d032e14bc01f8041227641dc857917d232215340a080710c6e0d1401540418322001400c88d3007e027405a8003043a162415b81ed0a9210cc0ce81970a5e010409b913d20f242c414a854d028201c487c83450087446c0e280430ba101060c880050032234c01f809d0006087428185890b0e152415b819d008244dc2a6959706ce09f49c38729230101060c88005003200fc00388d3013a000c10e85890b0a15d42a482b7033a065c2978637008215341a2804512921ca48c690b320f61dcc0389400808b565c3288061088a078435480c68083428c89c80710e5245044a484af091d00fe00180190322001415b81ed033a00d42a6913b226e084489e40038322006415b81ed033a00fc02580450006082c108918680070114025864500e600fc0e38191000a006415b81ed11a615240ce81970a5e02741398007104e20ac427827f0082000c85840418a5e19140398273105a21e40fd81ed0e5201044a4863f245e038c3028280808301cc25784450082123c99f4003816a07b483c81410a1e1db48cd80431292000c03290f8808b012c3228073007e064400c852f00fe09cc41787db0e5a1cbc5ee82b703da152402290d080ff006401d8005009e065c03b404b803200ec002804f032e012c03bc0d900df54cc04b404b809600fc00c8191000a0adc0f688d3032e0274003806f0e5e430a037c0b5038e0adc0f6852f00de0d2c39790830282446c3d3872d0eda47dc021894900064434032c0e51bfd012e01f81910032152415b8433033a04dc3949181008b18a4020c057252900fe01d8005003206440ce8197007e45f402780610a5e0104059807703da492c8f5872b23e101061a990c1032a420201fc019009e00140c8819d032e14bc0398645056e07b401f90af219208dc0208273000e20b486588790c0e0a02020d0af056e00a401a939124960c6c19f8608807f00640c882b703da191403981970a5e00fc230834b03f620ac41783430fb605e410381410c2900fe00c8191056e07b43228073033a14bc8c8803f04e6001c416919310f2181c1198280807f07b48c8820d2309009ebcd834b069a433a00cc1912b6e06440308019004e1aac04a4019832200ec00280191652033201bc2a9008900ce0a0802ba6ee09ca00fc01f034e00ca00fc087041607748d64019802e007c0594005800a02c401a809b014a06740cb802900c2031403680070002006422b9391039a492c2a5833f10ae141421c80310182039403281ed26be103a00cc007017200160cb80b1014a01040698035033a00a40158005007e012c00680c30032099c6738381006e45c2025c0d300fe4614842804b043d01fe06980190e8a015c03f403f832e02c4052804101a600ac0028035033a00a401d8057007e00640ee81a70e8a020c03fc26700fd020e00380d3001a24a407a80a31fad00fe058802b00ae065c052804101a6001401a8191033a00a401f800d018500fe379803f11da1d14025816300ff34b420d8cc680970e1c145403f811e465c84590cd04be0964893915f062a0d2c654402b800e065c05880a50082034c0ce8029007602dc0158057007e02bc07a89290de64c1c8e684b7243900fe02b80b701a600d40ee803f0de64c1c0259176807f001c006892901ea00fa015c19701a602c401a819d0052))) (q (q (ReplayFast.packedGroup 5 0x472004c001005200240058a9306760a82005c00907ae000406580290b7a169400580690e0222ac0ea8072801b0f5c016400b814200260658007805207cc55a83d5005900164778001800200140ce8064800300140ce8081000600a400086b7000e0674040801900761c7495a92cb01ee0024154803904da011a002c02900020014003c01b27c60264359808a800b001c0028081009e000c01840058002001c00292b501121adc0454005800a002c01d8001006603dc1548009025203540568046801300ec07b80e6800b002c0038005000600ec38e800104be37d40f68191032e002403384cf02620a3cab480108017001c0028001001a003c12f8fb10015003e01f813f0416069c7f1400d801a003c7ef82171e41003e11d8122801b3fa47f0820f1e45002e0038005000600ec38e800104c609940f68191032e0a7c004800b02ea3f82005c20b0539001e0028001003e006412f8007008a010c10581dd1fa1001e000801f000600ec38e8007043200940258036800f007c012803b0069001600a8017000600ec38e8001003e00640128191000a08640228077000e002c1b88041029e12e40138bde800f192c00e4005802a00640cb800f003e001432586670c3a008ca958529000e0a6a002c01500320644000801f004a003c00b800300761c740058371008200340ee81b504da00141c58cd68017005400f800300150056015803b00060054040804f00631154314822d03d500ae01d803d0056020200bc031000600ec38e8017009200ae01593c48093000c01d871d0062005c040803d809e01ba00bc003002e0204027819108aa08b403340178076000c00ad093278a005c00a87970c92192c323817f01c21e6a018c00300761c7400f80190322019c005c649045a199a003c38b11d90006003804900760004068807500aa04d2000c0030002007c00380492496115c2f585e70e2206740f54001800e012401d800b2f4600040038049007604d4068400b800e012401d800b0f0a59846fa80b3032e035c05e84ff0279002e00380030062002c0cb8008806300ec26680008017001c0c880290076000c01e81c3000e00c4257804920b606741b8800b00d500c603a805480171c7402f807b0e020034005805704be04240df8031029d0156031805d04f100e60cc819300ce002603881e8800f001c04080090d6a0262004c08b000f006406f80808007002402c800300da001c02a97a30101001e01c8007011100e602c800900da4b2c01c808080b300240018018801300240018193043a56dc24d86b50179002603080790012023435a874a8013000c004849480af2a2455387511551) (ReplayFast.packedGroup 4 0x499c0ec8b60800300a4005800f01962e1c0048701000e00341558121002603d40008ed51aee1eb43db923d114a56ac008888e80030034009800f00061c540048007024200a4b3d80f5000a2cac00280010d5e0b24b4080a700a20d84952819e802700a4005800f01962e1c0048701001a2dfc00382ab0006366c7f887151aee18ac3d687b7167e48f445295ab0023499c5a8819b16c1003e006800b0052002400780110196341a008c0090e02001c06a85a3002203ec08080090052032c64586af1ba2004c455840d0f5e4a7c0104011aa060022007c5a507c616fc3808407013e44c45578e33115622bc3d784e90f82063c0d9400d8016003c00080290012001c065800d00ba1c0471980fb02024484645400f800200a400480cb001a0cec017807c801b2e1c017833b1701002e06580050012001c1758029010a002c59b85bd07f61c04b1b806907ae016c1608b26801700a4004800702420bac029808505c6002c5e58943081a567c5ec821500c610aa005c7010f510026001802900761c72003c03b000a032c003800f0016002405b85a10052024c3d7804d001a1c0409787cb06ee4ff4552400d801a002a007c00b07ae00b4544400b801200a405b8a9307c616842039131013e2abc337893f15fa2b7445786d3157a05a43e083eb0e36)) (q (ReplayFast.packedGroup 1 0x2c006800f16fe16f438080cb170e000441d88ab28da56ac3aa83f316a21a840148b7f0012001c15581211aee354c31587b70cee2cfc4528277253e) (ReplayFast.packedGroup 0 0x290012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41247 : (runProg 6 (evenMask 217) (s41247,get4 s41247 0) p41247).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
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
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4269 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4429 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4653 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4685 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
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
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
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
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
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
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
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
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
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
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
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
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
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
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h14 h24 h60 h63 h64 h76 h78 h79 h80 h99 h103 h104 h108 h120 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u124 := (R u60 Z3052 60)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s41247 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3582,Z7025,(R u1 Z3 1)⟩,⟨Z953,Z4515,(R (R Z7798 u104 104) u108 108),Z953⟩,⟨(R u63 (R u29 Z1566 29) 63),Z5384,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u113 Z2519 113),Z6272,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R Z139 u99 99),Z3816,(R (R Z7258 u99 99) u108 108),(R Z139 u99 99)⟩,⟨(R u93 Z1088 93),Z4701,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1833,Z5532,Z1833,Z1833⟩,⟨(R u120 Z2762 120),(R Z6530 u64 64),(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨Z308,Z4032,(R Z7521 u64 64),Z308⟩,⟨(R u93 Z1287 93),Z4854,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2116 109),Z5718,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u63 (R u60 Z3005 60) 63),Z6680,(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨(R u76 Z547 76),Z4326,(R Z7702 u99 99),(R u76 Z547 76)⟩,⟨(R u60 Z1420 60),(R Z5261 u79 79),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u109 Z2320 109),Z6036,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3339,(R Z6860 u104 104),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3639,Z7093,(R u65 Z25 65)⟩,⟨Z986,Z4547,(R Z7830 u108 108),Z986⟩,⟨(R u80 Z1651 80),Z5426,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u113 Z2552 113),(R Z6376 u108 108),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z179,Z3877,Z7318,Z179⟩,⟨Z1140,Z4784,Z1140,Z1140⟩,⟨(R Z1894 u39 39),Z5570,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z2787,(R Z6566 u64 64),Z2787,Z2787⟩⟩,⟨⟨Z353,(R Z4207 u79 79),(R (R Z7545 u64 64) u104 104),Z353⟩,⟨Z1330,Z4896,Z1330,Z1330⟩,⟨Z2182,Z5772,Z2182,Z2182⟩,⟨(R u60 Z3056 60),(R Z6723 u104 104),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4370,Z7728,(R u109 (R u93 Z663 93) 109)⟩,⟨(R u76 Z1456 76),(R Z5298 u79 79),(R u76 Z1456 76),(R u76 Z1456 76)⟩,⟨(R u45 Z2337 45),Z6080,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3417,Z6921,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3708,(R Z7143 u99 99),(R u1 Z42 1)⟩,⟨Z1003,Z4583,Z1003,Z1003⟩,⟨Z1737,Z5452,Z1737,Z1737⟩,⟨(R u49 Z2589 49),(R Z6416 u99 99),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3990,(R (R Z7363 u99 99) u108 108),(R u65 Z226 65)⟩,⟨Z1164,Z4804,Z1164,Z1164⟩,⟨Z1947,Z5611,Z1947,Z1947⟩,⟨(R u120 (R (R Z2892 u88 88) u104 104) 120),(R (R Z6598 u64 64) u99 99),(R u120 (R (R Z2892 u88 88) u104 104) 120),(R u120 (R (R Z2892 u88 88) u104 104) 120)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4235 u79 79),Z7585,(R u1 Z408 1)⟩,⟨Z1358,(R Z5212 u79 79),Z1358,Z1358⟩,⟨Z2231,Z5958,Z2231,Z2231⟩,⟨(R (R Z3181 u61 61) u64 64),(R Z6799 u108 108),(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨(R u80 (R (R Z827 u78 78) u79 79) 80),Z4416,(R Z7745 u104 104),(R u80 (R (R Z827 u78 78) u79 79) 80)⟩,⟨(R u93 Z1493 93),Z5330,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u63 (R u45 Z2398 45) 63),(R Z6136 u99 99),(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3465,Z6982,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3759,Z7204,(R u1 Z89 1)⟩,⟨Z1035,Z4651,Z1035,Z1035⟩,⟨(R Z1791 u39 39),Z5489,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u120 Z2667 120),Z6496,(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨Z276,Z4011,(R Z7493 u104 104),Z276⟩,⟨(R u24 Z1207 24),Z4829,(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨(R (R u103 (R Z2025 u99 99) 103) u104 104),Z5663,(R (R u103 (R Z2025 u99 99) 103) u104 104),(R (R u103 (R Z2025 u99 99) 103) u104 104)⟩,⟨Z2978,(R Z6638 u108 108),Z2978,Z2978⟩⟩,⟨⟨(R u76 Z489 76),Z4274,(R Z7616 u108 108),(R u76 Z489 76)⟩,⟨Z1395,(R Z5236 u79 79),Z1395,Z1395⟩,⟨(R u60 Z2259 60),(R Z6004 u108 108),(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R u120 Z3305 120),Z6833,(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩,⟨⟨Z921,Z4452,(R (R Z7771 u99 99) u104 104),Z921⟩,⟨(R u29 Z1509 29),Z5356,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2495 49),(R Z6206 u108 108),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3531,(R (R Z7002 u99 99) u108 108),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3595,Z7054,(R u1 Z11 1)⟩,⟨Z962,Z4520,(R (R (R Z7802 u64 64) u104 104) u108 108),Z962⟩,⟨(R u93 Z1580 93),Z5398,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2524 49),Z6288,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R Z162 u12 12),Z3825,(R Z7272 u108 108),(R Z162 u12 12)⟩,⟨(R u24 Z1098 24),(R Z4768 u79 79),(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨Z1837,Z5537,Z1837,Z1837⟩,⟨Z2770,(R Z6538 u104 104),Z2770,Z2770⟩⟩,⟨⟨(R Z322 u39 39),Z4044,(R (R Z7531 u99 99) u104 104),(R Z322 u39 39)⟩,⟨Z1304,Z4862,Z1304,Z1304⟩,⟨Z2136,Z5732,Z2136,Z2136⟩,⟨(R u63 Z3016 63),Z6690,(R u63 Z3016 63),(R u63 Z3016 63)⟩⟩,⟨⟨(R Z564 u79 79),Z4334,(R Z7707 u104 104),(R Z564 u79 79)⟩,⟨(R u60 Z1428 60),(R Z5268 u79 79),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u109 Z2324 109),Z6050,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3353,(R (R Z6868 u64 64) u108 108),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3645,(R Z7120 u104 104),(R u65 Z29 65)⟩,⟨Z991,Z4556,Z7840,Z991⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5433,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2556 113),Z6384,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z183,Z3881,Z7330,Z183⟩,⟨(R Z1144 u88 88),Z4788,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5589,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u120 Z2817 120),(R (R Z6574 u99 99) u108 108),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z360,(R Z4215 u79 79),(R Z7550 u108 108),Z360⟩,⟨Z1342,(R Z5196 u79 79),Z1342,Z1342⟩,⟨(R Z2186 u108 108),Z5796,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u60 Z3066 60),Z6728,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z4377,(R (R Z7733 u99 99) u104 104),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u29 Z1473 29),Z5314,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2357 109),Z6090,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3425,Z6930,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3718,(R Z7150 u104 104),(R u65 Z62 65)⟩,⟨(R u24 Z1007 24),Z4598,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1753,Z5458,Z1753,Z1753⟩,⟨(R u113 Z2603 113),(R Z6424 u108 108),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z244,Z3995,(R Z7377 u108 108),Z244⟩,⟨Z1191,Z4811,Z1191,Z1191⟩,⟨Z1957,Z5619,Z1957,Z1957⟩,⟨(R u113 Z2928 113),(R Z6606 u104 104),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4248 u79 79),(R Z7589 u104 104),(R u65 Z440 65)⟩,⟨Z1364,(R Z5217 u79 79),Z1364,Z1364⟩,⟨(R (R Z2239 u99 99) u108 108),Z5976,(R (R Z2239 u99 99) u108 108),(R (R Z2239 u99 99) u108 108)⟩,⟨Z3196,(R Z6805 u64 64),Z3196,Z3196⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4429,(R Z7749 u108 108),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1497 93),Z5335,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2435,Z6148,Z2435,Z2435⟩,⟨Z3491,Z6987,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3764,Z7209,(R u1 Z99 1)⟩,⟨Z1039,Z4655,Z1039,Z1039⟩,⟨Z1821,Z5501,Z1821,Z1821⟩,⟨(R u49 Z2682 49),(R Z6504 u104 104),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z286,Z4016,Z7497,Z286⟩,⟨(R u24 Z1215 24),Z4836,(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨(R u103 (R Z2029 u99 99) 103),Z5674,(R u103 (R Z2029 u99 99) 103),(R u103 (R Z2029 u99 99) 103)⟩,⟨Z2990,(R (R Z6652 u64 64) u108 108),Z2990,Z2990⟩⟩,⟨⟨(R u76 Z501 76),Z4286,(R Z7622 u64 64),(R u76 Z501 76)⟩,⟨Z1406,(R Z5241 u79 79),Z1406,Z1406⟩,⟨(R u45 Z2299 45),Z6012,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3318,(R Z6839 u99 99),Z3318,Z3318⟩⟩,⟨⟨Z925,Z4476,(R (R (R Z7775 u64 64) u99 99) u104 104),Z925⟩,⟨(R u93 Z1530 93),Z5363,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2507 113),Z6216,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3547,(R (R Z7009 u104 104) u108 108),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3615,Z7082,(R u1 Z16 1)⟩,⟨Z970,Z4530,(R Z7808 u104 104),Z970⟩,⟨Z1606,Z5410,Z1606,Z1606⟩,⟨(R u49 Z2528 49),Z6358,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z166 u12 12),Z3861,(R Z7291 u64 64),(R Z166 u12 12)⟩,⟨(R u24 Z1108 24),(R Z4772 u79 79),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1860,Z5545,Z1860,Z1860⟩,⟨(R u120 Z2774 120),Z6546,(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨Z329,(R Z4194 u79 79),(R Z7536 u99 99),Z329⟩,⟨Z1311,Z4870,Z1311,Z1311⟩,⟨Z2156,Z5741,Z2156,Z2156⟩,⟨(R (R Z3046 u124 124) u127 127),(R Z6698 u64 64),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z4346,(R Z7712 u108 108),(R u80 (R u76 Z596 76) 80)⟩,⟨Z1441,(R Z5275 u79 79),Z1441,Z1441⟩,⟨Z2329,Z6062,Z2329,Z2329⟩,⟨Z3372,Z6887,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3652,Z7125,(R u65 Z34 65)⟩,⟨(R u24 Z995 24),Z4566,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5438,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2575,Z6396,Z2575,Z2575⟩⟩,⟨⟨(R u76 Z187 76),Z3886,Z7347,(R u76 Z187 76)⟩,⟨Z1148,Z4793,Z1148,Z1148⟩,⟨Z1928,Z5598,Z1928,Z1928⟩,⟨(R u120 Z2867 120),(R Z6582 u99 99),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R u24 Z369 24),(R Z4220 u79 79),Z7559,(R u24 Z369 24)⟩,⟨Z1348,(R Z5201 u79 79),Z1348,Z1348⟩,⟨Z2197,Z5805,Z2197,Z2197⟩,⟨(R (R u60 Z3074 60) u64 64),(R Z6740 u104 104),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨(R (R Z746 u13 13) u16 16),Z4388,(R Z7737 u99 99),(R (R Z746 u13 13) u16 16)⟩,⟨(R u93 Z1485 93),Z5318,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2363 109),(R Z6098 u64 64),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3454,(R Z6951 u104 104),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3733,Z7161,(R u65 Z66 65)⟩,⟨Z1018,Z4602,Z1018,Z1018⟩,⟨Z1759,Z5466,Z1759,Z1759⟩,⟨(R u113 Z2616 113),Z6432,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u14 Z256 14),Z4001,Z7385,(R u14 Z256 14)⟩,⟨(R Z1196 u88 88),Z4816,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R Z1972 u104 104),Z5641,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2942,(R Z6616 u104 104),Z2942,Z2942⟩⟩,⟨⟨Z459,Z4256,(R Z7599 u99 99),Z459⟩,⟨Z1376,(R Z5224 u79 79),Z1376,Z1376⟩,⟨Z2244,Z5988,Z2244,Z2244⟩,⟨Z3208,(R Z6811 u108 108),Z3208,Z3208⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4436,(R (R Z7753 u64 64) u108 108),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1501 29),Z5342,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6182,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3498,(R Z6992 u99 99),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3774,Z7221,(R u1 Z103 1)⟩,⟨(R u29 Z1044 29),Z4668,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1825,Z5514,Z1825,Z1825⟩,⟨(R u113 Z2719 113),Z6512,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z295 u78 78),Z4024,Z7512,(R Z295 u78 78)⟩,⟨(R (R u24 Z1224 24) u56 56),Z4842,(R (R u24 Z1224 24) u56 56),(R (R u24 Z1224 24) u56 56)⟩,⟨Z2048,Z5693,Z2048,Z2048⟩,⟨(R Z2994 u124 124),Z6660,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z525,Z4295,(R Z7689 u104 104),Z525⟩,⟨Z1410,(R Z5248 u79 79),Z1410,Z1410⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u61 61),Z6020,(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R u45 (R Z2312 u13 13) 45) u61 61)⟩,⟨Z3323,(R Z6847 u64 64),Z3323,Z3323⟩⟩,⟨⟨Z930,Z4492,(R (R Z7779 u99 99) u108 108),Z930⟩,⟨(R Z1552 u78 78),Z5368,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u113 Z2511 113),Z6242,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3560,(R Z7014 u104 104),Z3560,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3620,(R Z7087 u104 104),(R u65 Z21 65)⟩,⟨Z982,Z4535,(R Z7820 u108 108),Z982⟩,⟨Z1639,Z5421,Z1639,Z1639⟩,⟨(R u49 Z2532 49),(R Z6366 u99 99),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z174,Z3873,(R Z7311 u99 99),Z174⟩,⟨Z1127,(R Z4777 u79 79),Z1127,Z1127⟩,⟨(R (R Z1868 u99 99) u108 108),Z5553,(R (R Z1868 u99 99) u108 108),(R (R Z1868 u99 99) u108 108)⟩,⟨Z2778,Z6558,Z2778,Z2778⟩⟩,⟨⟨(R u103 Z336 103),(R Z4200 u79 79),(R Z7541 u104 104),(R u103 Z336 103)⟩,⟨Z1323,Z4884,Z1323,Z1323⟩,⟨Z2170,Z5756,Z2170,Z2170⟩,⟨(R (R Z3050 u124 124) u127 127),Z6713,(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨(R u80 (R u76 Z603 76) 80),Z4351,(R Z7716 u108 108),(R u80 (R u76 Z603 76) 80)⟩,⟨(R u76 Z1447 76),(R Z5283 u79 79),(R u76 Z1447 76),(R u76 Z1447 76)⟩,⟨(R u45 (R u14 Z2333 14) 45),(R Z6070 u104 104),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3382,Z6903,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3689,(R Z7129 u104 104),(R u1 Z38 1)⟩,⟨Z999,Z4570,Z999,Z999⟩,⟨Z1733,Z5445,Z1733,Z1733⟩,⟨(R u49 Z2579 49),Z6408,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u1 Z201 1),(R Z3983 u79 79),(R Z7354 u104 104),(R u1 Z201 1)⟩,⟨(R u24 Z1154 24),Z4800,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1937,Z5603,Z1937,Z1937⟩,⟨(R u120 (R Z2887 u104 104) 120),(R Z6590 u99 99),(R u120 (R Z2887 u104 104) 120),(R u120 (R Z2887 u104 104) 120)⟩⟩,⟨⟨(R u80 Z384 80),(R Z4230 u79 79),(R Z7580 u104 104),(R u80 Z384 80)⟩,⟨Z1354,(R Z5208 u79 79),Z1354,Z1354⟩,⟨Z2209,Z5845,Z2209,Z2209⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6772 u108 108),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u80 (R u76 Z820 76) 80),Z4403,(R (R Z7741 u104 104) u108 108),(R u80 (R u76 Z820 76) 80)⟩,⟨(R u93 Z1489 93),Z5325,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u63 (R u45 Z2385 45) 63),Z6126,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3460,Z6956,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3739,(R Z7172 u64 64),(R u65 Z70 65)⟩,⟨Z1025,Z4615,Z1025,Z1025⟩,⟨Z1763,Z5475,Z1763,Z1763⟩,⟨(R Z2651 u56 56),Z6444,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨(R u14 Z264 14),Z4006,(R Z7397 u64 64),(R u14 Z264 14)⟩,⟨(R u24 Z1202 24),Z4821,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R Z1976 u104 104),Z5656,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u60 Z2958 60),(R Z6630 u108 108),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R u14 Z477 14),Z4269,(R Z7607 u104 104),(R u14 Z477 14)⟩,⟨Z1384,(R Z5229 u79 79),Z1384,Z1384⟩,⟨(R u60 Z2250 60),(R Z5996 u99 99),(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z6817 u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z904,Z4447,Z7761,Z904⟩,⟨(R u29 Z1505 29),Z5350,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R (R Z2482 u104 104) u108 108),Z6196,(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,⟨Z3505,Z6998,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3799,Z7242,(R u65 Z117 65)⟩,⟨(R u93 Z1076 93),Z4685,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1829,Z5522,Z1829,Z1829⟩,⟨Z2742,Z6520,Z2742,Z2742⟩⟩,⟨⟨(R Z299 u78 78),Z4028,Z7516,(R Z299 u78 78)⟩,⟨(R u29 Z1255 29),Z4849,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2083,Z5710,Z2083,Z2083⟩,⟨(R Z2998 u124 124),(R Z6672 u64 64),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R Z536 u12 12),Z4314,Z7695,(R Z536 u12 12)⟩,⟨Z1414,(R Z5253 u79 79),Z1414,Z1414⟩,⟨(R u109 Z2316 109),(R Z6028 u64 64),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3328,(R (R Z6855 u64 64) u99 99),Z3328,Z3328⟩⟩,⟨⟨Z934,Z4496,(R Z7785 u99 99),Z934⟩,⟨(R u29 Z1556 29),Z5376,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2515 113),(R Z6258 u99 99),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3572,(R Z7019 u108 108),Z3572,Z3572⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3585,Z7029,(R u1 Z4 1)⟩,⟨Z957,Z4516,(R (R Z7799 u104 104) u108 108),Z957⟩,⟨(R u29 Z1567 29),Z5385,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2521 113),Z6278,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z141,Z3818,(R Z7259 u99 99),Z141⟩,⟨Z1091,Z4702,Z1091,Z1091⟩,⟨Z1834,Z5533,Z1834,Z1834⟩,⟨(R u120 Z2763 120),(R Z6532 u64 64),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z314,Z4041,(R Z7522 u99 99),Z314⟩,⟨(R u93 Z1292 93),Z4857,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2121 109),Z5719,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u63 (R u60 Z3006 60) 63),Z6682,(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨(R u76 Z548 76),Z4330,(R Z7703 u99 99),(R u76 Z548 76)⟩,⟨(R u60 Z1422 60),(R Z5262 u79 79),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u109 Z2321 109),Z6038,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3341,(R Z6861 u104 104),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3641,Z7096,(R u65 Z26 65)⟩,⟨Z988,Z4553,(R (R Z7831 u64 64) u108 108),Z988⟩,⟨(R Z1654 u88 88),Z5429,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2553 113),Z6378,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z180,Z3878,Z7321,Z180⟩,⟨Z1141,Z4785,Z1141,Z1141⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5572,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u63 Z2802 63),(R Z6568 u64 64),(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨(R u24 Z356 24),(R Z4210 u79 79),(R Z7546 u108 108),(R u24 Z356 24)⟩,⟨Z1333,(R Z5193 u79 79),Z1333,Z1333⟩,⟨(R Z2183 u108 108),Z5774,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u60 Z3060 60),(R Z6724 u108 108),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4373,Z7730,(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1461 u124 124),(R Z5301 u79 79),(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u45 (R u14 Z2338 14) 45),Z6082,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z3418,(R Z6923 u99 99),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3710,(R (R Z7144 u64 64) u99 99),(R u1 Z43 1)⟩,⟨Z1004,Z4584,Z1004,Z1004⟩,⟨Z1749,Z5454,Z1749,Z1749⟩,⟨(R u49 Z2590 49),(R Z6418 u104 104),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3991,(R Z7364 u99 99),(R u65 Z227 65)⟩,⟨Z1174,Z4806,Z1174,Z1174⟩,⟨Z1949,Z5612,Z1949,Z1949⟩,⟨(R u49 Z2895 49),(R (R Z6600 u64 64) u99 99),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4236 u79 79),Z7586,(R u1 Z414 1)⟩,⟨Z1359,(R Z5213 u79 79),Z1359,Z1359⟩,⟨(R (R Z2236 u99 99) u108 108),Z5964,(R (R Z2236 u99 99) u108 108),(R (R Z2236 u99 99) u108 108)⟩,⟨(R (R Z3182 u61 61) u64 64),Z6800,(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨Z830,Z4422,(R Z7746 u104 104),Z830⟩,⟨(R u93 Z1494 93),Z5331,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2409 109),(R Z6138 u104 104),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3467,(R Z6984 u104 104),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3760,(R Z7206 u99 99),(R u1 Z90 1)⟩,⟨(R Z1036 u88 88),Z4652,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1818,Z5492,Z1818,Z1818⟩,⟨Z2670,(R Z6498 u99 99),Z2670,Z2670⟩⟩,⟨⟨Z277,Z4012,(R Z7494 u108 108),Z277⟩,⟨(R u24 Z1209 24),Z4831,(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨(R (R u103 (R Z2026 u99 99) 103) u104 104),Z5667,(R (R u103 (R Z2026 u99 99) 103) u104 104),(R (R u103 (R Z2026 u99 99) 103) u104 104)⟩,⟨Z2979,(R Z6640 u108 108),Z2979,Z2979⟩⟩,⟨⟨Z495,Z4276,Z7619,Z495⟩,⟨Z1396,(R Z5237 u79 79),Z1396,Z1396⟩,⟨(R Z2264 u12 12),Z6006,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R u120 Z3310 120),Z6834,(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩,⟨⟨Z922,Z4462,(R (R Z7772 u99 99) u104 104),Z922⟩,⟨(R u29 (R u14 Z1510 14) 29),Z5357,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u49 Z2498 49),Z6210,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3540,(R Z7003 u99 99),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3596,(R Z7059 u99 99),(R u1 Z12 1)⟩,⟨Z967,Z4526,(R Z7803 u104 104),Z967⟩,⟨(R u93 Z1581 93),Z5401,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2525 49),(R Z6292 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R Z163 u12 12),Z3830,(R Z7275 u108 108),(R Z163 u12 12)⟩,⟨(R u24 Z1099 24),(R Z4769 u79 79),(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨Z1838,Z5540,Z1838,Z1838⟩,⟨(R u120 Z2771 120),(R Z6540 u104 104),(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨(R Z323 u39 39),(R Z4190 u79 79),(R (R Z7532 u99 99) u108 108),(R Z323 u39 39)⟩,⟨Z1307,Z4863,Z1307,Z1307⟩,⟨Z2150,Z5733,Z2150,Z2150⟩,⟨(R u63 Z3018 63),Z6692,(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z4336,(R Z7708 u104 104),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u60 Z1431 60),(R Z5270 u79 79),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u109 Z2325 109),Z6052,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3355,Z6876,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3647,(R Z7121 u108 108),(R u65 Z30 65)⟩,⟨Z992,Z4562,Z7844,Z992⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5434,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2557 113),Z6386,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u76 Z184 76),Z3882,(R Z7344 u99 99),(R u76 Z184 76)⟩,⟨(R Z1145 u88 88),Z4789,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5591,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u120 (R u103 Z2819 103) 120),(R (R Z6576 u99 99) u108 108),(R u120 (R u103 Z2819 103) 120),(R u120 (R u103 Z2819 103) 120)⟩⟩,⟨⟨(R u24 Z363 24),(R Z4216 u79 79),Z7554,(R u24 Z363 24)⟩,⟨Z1343,(R Z5197 u79 79),Z1343,Z1343⟩,⟨Z2187,Z5797,Z2187,Z2187⟩,⟨(R u60 Z3067 60),Z6729,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z4378,(R (R Z7734 u99 99) u108 108),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R u29 Z1477 29),Z5315,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2358 109),Z6092,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3427,Z6946,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3719,(R (R Z7151 u64 64) u104 104),(R u65 Z63 65)⟩,⟨(R u24 Z1008 24),Z4599,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1754,Z5459,Z1754,Z1754⟩,⟨(R u113 Z2605 113),Z6426,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z247,Z3996,(R Z7378 u108 108),Z247⟩,⟨Z1192,Z4813,Z1192,Z1192⟩,⟨Z1968,Z5620,Z1968,Z1968⟩,⟨(R u113 Z2933 113),(R Z6608 u104 104),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u65 Z441 65),Z4253,(R Z7590 u108 108),(R u65 Z441 65)⟩,⟨Z1368,(R Z5220 u79 79),Z1368,Z1368⟩,⟨(R (R Z2240 u99 99) u108 108),Z5978,(R (R Z2240 u99 99) u108 108),(R (R Z2240 u99 99) u108 108)⟩,⟨Z3205,Z6807,Z3205,Z3205⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4430,(R Z7750 u108 108),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1498 93),Z5338,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R Z2457 u16 16),Z6150,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3493,Z6989,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3765,Z7212,(R u1 Z100 1)⟩,⟨(R Z1040 u88 88),Z4656,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1822,Z5509,Z1822,Z1822⟩,⟨(R u49 Z2693 49),(R Z6506 u108 108),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z289,Z4021,Z7498,Z289⟩,⟨(R u24 Z1218 24),Z4838,(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨Z2041,Z5675,Z2041,Z2041⟩,⟨Z2991,Z6654,Z2991,Z2991⟩⟩,⟨⟨(R Z510 u78 78),Z4288,Z7625,(R Z510 u78 78)⟩,⟨Z1407,(R Z5242 u79 79),Z1407,Z1407⟩,⟨(R u45 Z2302 45),Z6014,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3319,(R Z6840 u104 104),Z3319,Z3319⟩⟩,⟨⟨Z926,Z4486,(R (R Z7776 u99 99) u108 108),Z926⟩,⟨(R u93 Z1531 93),Z5364,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2508 113),Z6220,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3550,(R Z7010 u104 104),Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3616,Z7084,(R u1 Z18 1)⟩,⟨Z971,Z4531,(R Z7810 u104 104),Z971⟩,⟨(R u24 Z1611 24),Z5418,(R u24 Z1611 24),(R u24 Z1611 24)⟩,⟨(R u49 Z2529 49),Z6360,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z167 u12 12),Z3864,Z7307,(R Z167 u12 12)⟩,⟨(R u24 Z1111 24),(R Z4773 u79 79),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R (R (R Z1865 u99 99) u104 104) u108 108),Z5546,(R (R (R Z1865 u99 99) u104 104) u108 108),(R (R (R Z1865 u99 99) u104 104) u108 108)⟩,⟨(R u120 Z2775 120),Z6548,(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨(R u103 Z330 103),(R Z4195 u79 79),(R Z7537 u99 99),(R u103 Z330 103)⟩,⟨Z1317,Z4871,Z1317,Z1317⟩,⟨Z2157,Z5745,Z2157,Z2157⟩,⟨(R (R Z3047 u124 124) u127 127),(R Z6700 u64 64),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R u80 (R u76 Z597 76) 80),Z4347,(R Z7713 u108 108),(R u80 (R u76 Z597 76) 80)⟩,⟨(R u76 Z1442 76),(R Z5278 u79 79),(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u45 Z2330 45),Z6064,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3373,(R Z6893 u104 104),Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z35,Z3661,Z7126,Z35⟩,⟨(R u24 Z996 24),Z4567,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1712,Z5441,Z1712,Z1712⟩,⟨(R u49 Z2576 49),(R Z6398 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z190,Z3923,Z7350,Z190⟩,⟨(R u24 Z1149 24),Z4794,(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z1931,Z5599,Z1931,Z1931⟩,⟨(R u120 Z2868 120),(R Z6584 u99 99),(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨(R u24 Z372 24),(R Z4226 u79 79),(R Z7565 u64 64),(R u24 Z372 24)⟩,⟨Z1349,(R Z5202 u79 79),Z1349,Z1349⟩,⟨Z2198,Z5809,Z2198,Z2198⟩,⟨(R (R u60 Z3077 60) u64 64),(R Z6741 u108 108),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z4400,(R Z7738 u99 99),(R (R Z747 u13 13) u16 16)⟩,⟨(R u93 Z1486 93),Z5320,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R Z2381 u78 78),Z6102,(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨Z3455,(R Z6952 u108 108),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3735,(R Z7162 u64 64),(R u65 Z67 65)⟩,⟨Z1019,Z4603,Z1019,Z1019⟩,⟨Z1760,Z5468,Z1760,Z1760⟩,⟨(R Z2626 u99 99),Z6434,(R Z2626 u99 99),(R Z2626 u99 99)⟩⟩,⟨⟨(R u14 Z261 14),Z4002,Z7386,(R u14 Z261 14)⟩,⟨(R Z1197 u88 88),Z4817,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R Z1973 u104 104),Z5645,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2946,(R Z6620 u104 104),Z2946,Z2946⟩⟩,⟨⟨(R u14 Z465 14),Z4258,(R Z7603 u99 99),(R u14 Z465 14)⟩,⟨Z1380,(R Z5225 u79 79),Z1380,Z1380⟩,⟨(R u60 Z2245 60),Z5990,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨Z3209,Z6812,Z3209,Z3209⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4442,Z7754,(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1502 29),Z5343,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R (R Z2461 u16 16) u64 64),Z6190,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3500,(R Z6993 u104 104),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3793,Z7224,(R u1 Z104 1)⟩,⟨(R u29 Z1057 29),Z4674,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1826,Z5515,Z1826,Z1826⟩,⟨(R u113 Z2720 113),Z6514,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z296,Z4025,(R Z7513 u99 99),Z296⟩,⟨(R (R u24 Z1226 24) u56 56),Z4843,(R (R u24 Z1226 24) u56 56),(R (R u24 Z1226 24) u56 56)⟩,⟨(R (R Z2051 u39 39) u56 56),Z5696,(R (R Z2051 u39 39) u56 56),(R (R Z2051 u39 39) u56 56)⟩,⟨(R Z2995 u124 124),Z6664,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z531,Z4296,(R Z7690 u108 108),Z531⟩,⟨Z1411,(R Z5249 u79 79),Z1411,Z1411⟩,⟨(R u109 Z2313 109),Z6022,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3325,(R (R Z6848 u99 99) u104 104),Z3325,Z3325⟩⟩,⟨⟨Z931,Z4493,(R (R Z7780 u99 99) u108 108),Z931⟩,⟨Z1553,Z5371,Z1553,Z1553⟩,⟨(R u113 Z2512 113),Z6244,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3563,(R (R Z7015 u64 64) u104 104),Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3632,(R Z7088 u108 108),(R u65 Z22 65)⟩,⟨Z983,Z4536,(R Z7821 u108 108),Z983⟩,⟨(R u80 Z1642 80),Z5422,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u113 Z2549 113),(R Z6368 u99 99),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u76 Z175 76),Z3874,(R Z7312 u104 104),(R u76 Z175 76)⟩,⟨Z1128,(R Z4778 u79 79),Z1128,Z1128⟩,⟨(R (R (R Z1869 u99 99) u104 104) u108 108),Z5554,(R (R (R Z1869 u99 99) u104 104) u108 108),(R (R (R Z1869 u99 99) u104 104) u108 108)⟩,⟨Z2779,Z6560,Z2779,Z2779⟩⟩,⟨⟨(R u103 Z342 103),(R Z4202 u79 79),(R Z7542 u104 104),(R u103 Z342 103)⟩,⟨Z1327,Z4887,Z1327,Z1327⟩,⟨Z2171,Z5759,Z2171,Z2171⟩,⟨(R Z3051 u127 127),Z6718,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨(R u76 Z605 76),Z4352,Z7720,(R u76 Z605 76)⟩,⟨Z1450,(R Z5292 u79 79),Z1450,Z1450⟩,⟨(R u45 Z2334 45),(R Z6072 u104 104),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3384,Z6906,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3690,(R (R Z7137 u99 99) u104 104),(R u1 Z39 1)⟩,⟨(R u24 Z1000 24),Z4571,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1734,Z5447,Z1734,Z1734⟩,⟨(R u49 Z2586 49),Z6410,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u1 Z206 1),(R Z3984 u79 79),(R Z7355 u108 108),(R u1 Z206 1)⟩,⟨(R u24 Z1155 24),Z4801,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z1940,Z5606,Z1940,Z1940⟩,⟨(R u120 (R (R Z2889 u88 88) u104 104) 120),(R Z6592 u99 99),(R u120 (R (R Z2889 u88 88) u104 104) 120),(R u120 (R (R Z2889 u88 88) u104 104) 120)⟩⟩,⟨⟨(R u80 Z390 80),(R Z4231 u79 79),(R Z7581 u108 108),(R u80 Z390 80)⟩,⟨Z1355,(R Z5209 u79 79),Z1355,Z1355⟩,⟨Z2210,Z5855,Z2210,Z2210⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6793,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u80 (R u76 Z821 76) 80),Z4404,(R Z7742 u104 104),(R u80 (R u76 Z821 76) 80)⟩,⟨(R u93 Z1490 93),Z5327,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2386 45),Z6128,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3462,Z6957,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3741,Z7174,(R u65 Z71 65)⟩,⟨Z1029,Z4616,Z1029,Z1029⟩,⟨(R Z1787 u39 39),Z5476,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u120 Z2660 120),(R Z6446 u64 64),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨(R u14 Z265 14),Z4007,Z7490,(R u14 Z265 14)⟩,⟨(R u24 Z1203 24),Z4824,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u103 Z2019 103),Z5657,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u60 Z2959 60),(R Z6632 u108 108),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u14 Z478 14),Z4270,(R Z7612 u108 108),(R u14 Z478 14)⟩,⟨Z1385,(R Z5230 u79 79),Z1385,Z1385⟩,⟨Z2253,(R Z5998 u104 104),Z2253,Z2253⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z6829,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z906,Z4449,(R Z7767 u64 64),Z906⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5352,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u49 Z2490 49),(R Z6198 u99 99),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3506,Z6999,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3800,Z7245,(R u65 Z125 65)⟩,⟨(R u93 Z1077 93),Z4686,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1830,Z5525,Z1830,Z1830⟩,⟨Z2752,Z6524,Z2752,Z2752⟩⟩,⟨⟨Z300,Z4029,Z7517,Z300⟩,⟨Z1278,Z4850,Z1278,Z1278⟩,⟨(R u45 Z2084 45),Z5711,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2999,Z6674,Z2999,Z2999⟩⟩,⟨⟨(R u76 Z541 76),Z4318,(R (R Z7697 u99 99) u104 104),(R u76 Z541 76)⟩,⟨Z1415,(R Z5256 u79 79),Z1415,Z1415⟩,⟨(R u109 Z2317 109),Z6030,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3331,(R (R Z6856 u104 104) u108 108),Z3331,Z3331⟩⟩,⟨⟨Z936,Z4506,(R Z7789 u99 99),Z936⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5377,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u113 Z2516 113),(R Z6260 u99 99),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3574,(R Z7020 u108 108),Z3574,Z3574⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3589,Z7039,(R u1 Z5 1)⟩,⟨Z959,Z4518,(R (R Z7800 u104 104) u108 108),Z959⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5388,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨Z2522,Z6280,Z2522,Z2522⟩⟩,⟨⟨Z147,Z3823,(R (R Z7265 u104 104) u108 108),Z147⟩,⟨Z1095,Z4703,Z1095,Z1095⟩,⟨Z1835,Z5535,Z1835,Z1835⟩,⟨(R u120 Z2764 120),(R Z6534 u99 99),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z317,Z4042,(R Z7523 u104 104),Z317⟩,⟨(R u93 Z1293 93),Z4859,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2122 109),Z5720,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u60 Z3009 60),Z6684,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z554,Z4331,(R (R Z7705 u104 104) u108 108),Z554⟩,⟨Z1424,(R Z5263 u79 79),Z1424,Z1424⟩,⟨(R u109 Z2322 109),Z6046,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3351,(R (R Z6862 u64 64) u104 104),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3642,(R Z7106 u64 64),(R u65 Z27 65)⟩,⟨Z989,Z4554,(R (R Z7832 u64 64) u108 108),Z989⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5431,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2554 113),Z6380,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u76 Z181 76),Z3879,(R Z7325 u108 108),(R u76 Z181 76)⟩,⟨(R Z1142 u88 88),Z4786,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u109 Z1905 109),Z5575,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R (R Z2810 u39 39) u56 56),(R (R Z6570 u99 99) u104 104),(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩,⟨⟨Z357,(R Z4211 u79 79),(R Z7547 u108 108),Z357⟩,⟨Z1335,(R Z5194 u79 79),Z1335,Z1335⟩,⟨(R Z2184 u108 108),Z5777,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u60 Z3061 60),Z6725,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z4374,(R Z7731 u64 64),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u29 Z1468 29),(R Z5305 u79 79),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 (R u14 Z2339 14) 45),Z6084,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z3422,(R Z6924 u104 104),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3715,(R (R Z7145 u104 104) u108 108),(R u1 Z44 1)⟩,⟨Z1005,Z4595,Z1005,Z1005⟩,⟨Z1750,Z5455,Z1750,Z1750⟩,⟨(R u49 Z2591 49),(R Z6420 u104 104),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3992,(R (R Z7370 u104 104) u108 108),(R u65 Z232 65)⟩,⟨Z1186,Z4807,Z1186,Z1186⟩,⟨Z1950,Z5615,Z1950,Z1950⟩,⟨(R u113 Z2921 113),(R (R Z6602 u104 104) u108 108),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u1 Z420 1),(R Z4246 u79 79),(R Z7587 u64 64),(R u1 Z420 1)⟩,⟨Z1360,(R Z5215 u79 79),Z1360,Z1360⟩,⟨(R (R Z2237 u99 99) u108 108),Z5966,(R (R Z2237 u99 99) u108 108),(R (R Z2237 u99 99) u108 108)⟩,⟨(R Z3183 u61 61),Z6801,(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4425,(R (R Z7747 u64 64) u104 104),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1495 93),Z5333,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z6142 u108 108),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3488,(R Z6985 u108 108),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3762,(R Z7207 u104 104),(R u1 Z91 1)⟩,⟨(R Z1037 u88 88),Z4653,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1819,Z5494,Z1819,Z1819⟩,⟨(R u120 Z2673 120),(R Z6500 u99 99),(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨Z283,Z4013,Z7495,Z283⟩,⟨(R u24 Z1212 24),Z4832,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R (R u103 Z2027 103) u104 104),Z5670,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨Z2982,(R Z6644 u108 108),Z2982,Z2982⟩⟩,⟨⟨(R u76 Z499 76),Z4278,Z7620,(R u76 Z499 76)⟩,⟨Z1401,(R Z5238 u79 79),Z1401,Z1401⟩,⟨(R u45 Z2297 45),Z6008,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R (R Z3313 u124 124) u127 127),Z6837,(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨Z923,Z4464,(R (R Z7773 u99 99) u104 104),Z923⟩,⟨(R u93 Z1527 93),Z5358,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2505 49),Z6212,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3545,(R Z7004 u99 99),Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3613,(R Z7061 u108 108),(R u1 Z13 1)⟩,⟨Z968,Z4527,(R Z7805 u104 104),Z968⟩,⟨(R u93 Z1590 93),Z5403,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2526 49),Z6350,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z164,Z3854,Z7280,Z164⟩,⟨Z1105,(R Z4770 u79 79),Z1105,Z1105⟩,⟨Z1839,Z5542,Z1839,Z1839⟩,⟨(R u120 Z2772 120),(R Z6542 u108 108),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R Z324 u39 39),(R Z4191 u79 79),(R Z7533 u99 99),(R Z324 u39 39)⟩,⟨Z1309,Z4866,Z1309,Z1309⟩,⟨Z2151,Z5736,Z2151,Z2151⟩,⟨Z3041,Z6694,Z3041,Z3041⟩⟩,⟨⟨(R u76 Z593 76),Z4342,(R Z7709 u104 104),(R u76 Z593 76)⟩,⟨(R Z1434 u12 12),(R Z5271 u79 79),(R Z1434 u12 12),(R Z1434 u12 12)⟩,⟨(R u109 Z2326 109),Z6058,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3357,(R Z6882 u64 64),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3649,Z7122,(R u65 Z31 65)⟩,⟨Z993,Z4563,Z7846,Z993⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5436,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2558 113),Z6388,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u76 Z185 76),Z3883,(R Z7345 u104 104),(R u76 Z185 76)⟩,⟨Z1146,Z4790,Z1146,Z1146⟩,⟨(R u109 Z1917 109),Z5592,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u120 Z2820 120),(R Z6578 u99 99),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R u24 Z365 24),(R Z4218 u79 79),Z7555,(R u24 Z365 24)⟩,⟨Z1344,(R Z5198 u79 79),Z1344,Z1344⟩,⟨(R Z2188 u108 108),Z5800,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u60 Z3068 60),Z6737,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),Z4384,(R Z7735 u99 99),(R u14 (R Z696 u13 13) 14)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z5316,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R u109 Z2360 109),Z6094,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3451,Z6948,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3722,(R Z7152 u108 108),(R u65 Z64 65)⟩,⟨Z1009,Z4600,Z1009,Z1009⟩,⟨Z1755,Z5462,Z1755,Z1755⟩,⟨(R u113 Z2612 113),Z6428,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u14 Z249 14),Z3998,(R Z7380 u108 108),(R u14 Z249 14)⟩,⟨Z1193,Z4814,Z1193,Z1193⟩,⟨Z1969,Z5633,Z1969,Z1969⟩,⟨(R u113 Z2934 113),(R Z6610 u104 104),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u65 Z452 65),Z4254,(R (R Z7597 u99 99) u104 104),(R u65 Z452 65)⟩,⟨Z1369,(R Z5222 u79 79),Z1369,Z1369⟩,⟨(R Z2241 u99 99),Z5980,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3206,Z6808,Z3206,Z3206⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4431,(R Z7751 u108 108),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1499 93),Z5340,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6168 u64 64),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3495,Z6990,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3769,(R Z7214 u64 64),(R u1 Z101 1)⟩,⟨(R Z1041 u88 88),Z4666,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1823,Z5510,Z1823,Z1823⟩,⟨(R u49 Z2694 49),(R Z6508 u108 108),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z292,Z4022,Z7499,Z292⟩,⟨(R u24 Z1222 24),Z4839,(R u24 Z1222 24),(R u24 Z1222 24)⟩,⟨Z2043,Z5688,Z2043,Z2043⟩,⟨Z2992,Z6656,Z2992,Z2992⟩⟩,⟨⟨Z512,Z4292,(R Z7631 u64 64),Z512⟩,⟨Z1408,(R Z5245 u79 79),Z1408,Z1408⟩,⟨(R u45 Z2303 45),Z6016,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3320,(R Z6841 u108 108),Z3320,Z3320⟩⟩,⟨⟨Z927,Z4490,(R (R Z7777 u99 99) u108 108),Z927⟩,⟨(R u93 Z1533 93),Z5366,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2509 113),Z6224,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3555,(R Z7011 u104 104),Z3555,Z3555⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3618,Z7085,(R u65 Z19 65)⟩,⟨Z979,Z4533,(R Z7815 u104 104),Z979⟩,⟨(R (R Z1629 u16 16) u64 64),Z5419,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2530 49),Z6362,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u76 Z172 76),Z3866,Z7309,(R u76 Z172 76)⟩,⟨Z1114,(R Z4774 u79 79),Z1114,Z1114⟩,⟨(R (R (R Z1866 u99 99) u104 104) u108 108),Z5549,(R (R (R Z1866 u99 99) u104 104) u108 108),(R (R (R Z1866 u99 99) u104 104) u108 108)⟩,⟨(R u120 Z2776 120),Z6550,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z332,(R Z4198 u79 79),(R (R Z7539 u104 104) u108 108),Z332⟩,⟨Z1321,Z4874,Z1321,Z1321⟩,⟨Z2159,Z5754,Z2159,Z2159⟩,⟨(R (R Z3048 u124 124) u127 127),(R Z6708 u64 64),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨(R u76 Z599 76),Z4349,(R Z7714 u108 108),(R u76 Z599 76)⟩,⟨Z1444,(R Z5279 u79 79),Z1444,Z1444⟩,⟨(R u45 Z2331 45),(R Z6066 u99 99),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3375,(R Z6894 u108 108),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3668,(R Z7127 u64 64),(R u1 Z36 1)⟩,⟨Z997,Z4568,Z997,Z997⟩,⟨Z1723,Z5443,Z1723,Z1723⟩,⟨(R u49 Z2577 49),(R Z6400 u64 64),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z194,Z3931,Z7351,Z194⟩,⟨(R u24 Z1151 24),Z4797,(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨Z1934,Z5601,Z1934,Z1934⟩,⟨(R u120 Z2871 120),(R Z6586 u99 99),(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨Z380,(R Z4227 u79 79),Z7578,Z380⟩,⟨Z1351,(R Z5203 u79 79),Z1351,Z1351⟩,⟨Z2199,Z5838,Z2199,Z2199⟩,⟨(R (R u60 Z3078 60) u64 64),Z6746,(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z4401,(R Z7739 u99 99),(R (R Z748 u13 13) u16 16)⟩,⟨(R u93 Z1487 93),Z5321,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2382,Z6106,Z2382,Z2382⟩,⟨Z3456,Z6953,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3737,Z7165,(R u65 Z68 65)⟩,⟨Z1023,Z4604,Z1023,Z1023⟩,⟨Z1761,Z5471,Z1761,Z1761⟩,⟨Z2628,Z6438,Z2628,Z2628⟩⟩,⟨⟨(R u14 Z262 14),Z4003,Z7390,(R u14 Z262 14)⟩,⟨(R Z1198 u88 88),Z4819,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R Z1974 u104 104),Z5653,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u60 Z2947 60),(R Z6624 u104 104),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R u14 Z466 14),Z4262,(R (R Z7605 u104 104) u108 108),(R u14 Z466 14)⟩,⟨Z1382,(R Z5226 u79 79),Z1382,Z1382⟩,⟨Z2247,Z5992,Z2247,Z2247⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z6813,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z883,Z4444,Z7756,Z883⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5345,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u80 Z2471 80),Z6192,(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3501,(R Z6994 u108 108),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3794,(R Z7240 u104 104),(R u65 Z115 65)⟩,⟨Z1065,Z4675,Z1065,Z1065⟩,⟨Z1827,Z5516,Z1827,Z1827⟩,⟨Z2731,Z6516,Z2731,Z2731⟩⟩,⟨⟨(R Z297 u78 78),Z4026,(R Z7514 u104 104),(R Z297 u78 78)⟩,⟨(R (R u24 Z1227 24) u56 56),Z4844,(R (R u24 Z1227 24) u56 56),(R (R u24 Z1227 24) u56 56)⟩,⟨(R (R Z2053 u39 39) u56 56),Z5700,(R (R Z2053 u39 39) u56 56),(R (R Z2053 u39 39) u56 56)⟩,⟨(R Z2996 u124 124),Z6666,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R Z533 u12 12),Z4306,Z7692,(R Z533 u12 12)⟩,⟨Z1412,(R Z5251 u79 79),Z1412,Z1412⟩,⟨(R u109 Z2314 109),Z6024,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3326,(R (R Z6849 u99 99) u108 108),Z3326,Z3326⟩⟩,⟨⟨Z932,Z4494,(R (R (R Z7781 u64 64) u99 99) u108 108),Z932⟩,⟨(R u29 Z1554 29),Z5373,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2513 113),Z6250,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3566,(R Z7016 u108 108),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3633,Z7089,(R u65 Z23 65)⟩,⟨Z984,Z4545,(R Z7824 u108 108),Z984⟩,⟨(R u80 Z1644 80),Z5424,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u113 Z2550 113),(R Z6370 u104 104),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u76 Z176 76),Z3875,(R Z7313 u108 108),(R u76 Z176 76)⟩,⟨Z1138,(R Z4779 u79 79),Z1138,Z1138⟩,⟨(R (R Z1870 u104 104) u108 108),Z5566,(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨Z2780,Z6562,Z2780,Z2780⟩⟩,⟨⟨(R u103 Z345 103),(R Z4203 u79 79),(R Z7543 u104 104),(R u103 Z345 103)⟩,⟨Z1328,Z4889,Z1328,Z1328⟩,⟨Z2179,Z5768,Z2179,Z2179⟩,⟨(R u60 Z3054 60),Z6720,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R u80 (R u76 Z608 76) 80),Z4362,Z7721,(R u80 (R u76 Z608 76) 80)⟩,⟨(R u76 Z1451 76),(R Z5293 u79 79),(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R u45 Z2335 45),(R Z6074 u108 108),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3385,(R Z6909 u104 104),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3691,(R (R Z7138 u99 99) u108 108),(R u1 Z40 1)⟩,⟨(R u24 Z1001 24),Z4572,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1735,Z5448,Z1735,Z1735⟩,⟨(R u49 Z2587 49),Z6412,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u1 Z207 1),Z3986,Z7360,(R u1 Z207 1)⟩,⟨(R u24 Z1158 24),Z4802,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z1943,Z5608,Z1943,Z1943⟩,⟨(R u120 (R (R Z2890 u88 88) u104 104) 120),(R Z6594 u99 99),(R u120 (R (R Z2890 u88 88) u104 104) 120),(R u120 (R (R Z2890 u88 88) u104 104) 120)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R Z4232 u79 79),Z7582,(R (R Z402 u88 88) u104 104)⟩,⟨Z1356,(R Z5210 u79 79),Z1356,Z1356⟩,⟨Z2212,Z5954,Z2212,Z2212⟩,⟨Z3158,Z6795,Z3158,Z3158⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z4414,(R Z7743 u104 104),(R u80 (R u76 Z822 76) 80)⟩,⟨(R u93 Z1491 93),Z5328,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u63 (R u45 Z2394 45) 63),Z6132,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3463,(R Z6958 u64 64),Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z87,Z3756,(R Z7181 u108 108),Z87⟩,⟨Z1030,Z4649,Z1030,Z1030⟩,⟨(R Z1788 u39 39),Z5479,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u120 Z2661 120),(R Z6448 u64 64),(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨(R u14 Z267 14),Z4009,Z7491,(R u14 Z267 14)⟩,⟨(R u24 Z1204 24),Z4827,(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨(R u103 Z2023 103),Z5658,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u60 Z2962 60),(R Z6634 u108 108),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R Z483 u12 12),Z4272,(R Z7613 u108 108),(R Z483 u12 12)⟩,⟨Z1391,(R Z5233 u79 79),Z1391,Z1391⟩,⟨(R u60 Z2254 60),(R Z6000 u104 104),(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R u63 (R Z3237 u61 61) 63),(R Z6831 u104 104),(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨Z907,Z4450,(R (R (R Z7769 u99 99) u104 104) u108 108),Z907⟩,⟨(R u29 Z1507 29),Z5353,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2492 49),(R Z6202 u104 104),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3521,(R Z7000 u64 64),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3811,Z7246,(R u65 Z126 65)⟩,⟨(R u93 Z1082 93),Z4687,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1831,Z5526,Z1831,Z1831⟩,⟨Z2754,Z6526,Z2754,Z2754⟩⟩,⟨⟨Z302,Z4030,Z7519,Z302⟩,⟨(R u93 Z1281 93),Z4852,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2110 109),Z5712,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u63 (R u60 Z3000 60) 63),Z6676,(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨(R u76 Z542 76),Z4322,(R (R Z7698 u99 99) u108 108),(R u76 Z542 76)⟩,⟨(R u60 Z1417 60),(R Z5258 u79 79),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u109 Z2318 109),Z6032,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3333,(R Z6857 u104 104),Z3333,Z3333⟩⟩,⟨⟨Z941,Z4513,(R (R Z7796 u64 64) u99 99),Z941⟩,⟨(R u29 Z1564 29),Z5380,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2517 113),(R Z6268 u108 108),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3575,(R (R Z7021 u64 64) u108 108),Z3575,Z3575⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3591,Z7042,(R u1 Z8 1)⟩,⟨Z960,Z4519,(R (R Z7801 u104 104) u108 108),Z960⟩,⟨(R u63 (R u29 Z1569 29) 63),Z5397,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u49 Z2523 49),Z6286,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z160,Z3824,(R Z7269 u104 104),Z160⟩,⟨(R u24 Z1096 24),Z4704,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1836,Z5536,Z1836,Z1836⟩,⟨Z2768,(R Z6536 u99 99),Z2768,Z2768⟩⟩,⟨⟨Z321,Z4043,(R Z7524 u108 108),Z321⟩,⟨(R u93 Z1299 93),Z4861,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2128 109),Z5723,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u63 Z3011 63),(R Z6688 u64 64),(R u63 Z3011 63),(R u63 Z3011 63)⟩⟩,⟨⟨Z558,Z4332,(R Z7706 u104 104),Z558⟩,⟨(R u60 Z1426 60),(R Z5266 u79 79),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 Z2323 109),Z6048,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3352,(R Z6863 u108 108),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3644,Z7118,(R u65 Z28 65)⟩,⟨(R u24 Z990 24),Z4555,Z7835,(R u24 Z990 24)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5432,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2555 113),Z6382,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u76 Z182 76),Z3880,Z7326,(R u76 Z182 76)⟩,⟨(R Z1143 u88 88),Z4787,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u109 Z1906 109),Z5579,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u120 (R u103 Z2816 103) 120),(R (R Z6572 u99 99) u104 104),(R u120 (R u103 Z2816 103) 120),(R u120 (R u103 Z2816 103) 120)⟩⟩,⟨⟨(R u24 Z359 24),(R Z4214 u79 79),(R Z7549 u108 108),(R u24 Z359 24)⟩,⟨Z1341,(R Z5195 u79 79),Z1341,Z1341⟩,⟨(R Z2185 u108 108),Z5781,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u60 Z3062 60),Z6726,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z4376,(R Z7732 u64 64),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R u29 Z1469 29),Z5313,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2356 109),Z6086,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3424,(R Z6925 u108 108),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3716,(R Z7146 u104 104),(R u1 Z45 1)⟩,⟨(R u24 Z1006 24),Z4596,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1751,Z5457,Z1751,Z1751⟩,⟨(R u113 Z2602 113),(R Z6422 u108 108),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3994,(R Z7375 u104 104),(R u65 Z233 65)⟩,⟨Z1190,Z4808,Z1190,Z1190⟩,⟨Z1956,Z5618,Z1956,Z1956⟩,⟨(R u113 Z2927 113),(R (R Z6604 u104 104) u108 108),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4247 u79 79),(R Z7588 u99 99),(R u65 Z434 65)⟩,⟨Z1363,(R Z5216 u79 79),Z1363,Z1363⟩,⟨(R Z2238 u108 108),Z5974,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3195,Z6803,Z3195,Z3195⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4426,(R Z7748 u108 108),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1496 93),Z5334,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6146,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3489,Z6986,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3763,(R Z7208 u108 108),(R u1 Z92 1)⟩,⟨(R Z1038 u88 88),Z4654,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1820,Z5497,Z1820,Z1820⟩,⟨(R Z2678 u124 124),(R Z6502 u104 104),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z285,Z4014,Z7496,Z285⟩,⟨(R u24 Z1213 24),Z4833,(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨(R (R u103 (R Z2028 u99 99) 103) u104 104),Z5673,(R (R u103 (R Z2028 u99 99) 103) u104 104),(R (R u103 (R Z2028 u99 99) 103) u104 104)⟩,⟨Z2989,(R Z6648 u108 108),Z2989,Z2989⟩⟩,⟨⟨(R u76 Z500 76),Z4280,Z7621,(R u76 Z500 76)⟩,⟨Z1404,(R Z5240 u79 79),Z1404,Z1404⟩,⟨(R u45 Z2298 45),Z6010,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3317,(R Z6838 u64 64),Z3317,Z3317⟩⟩,⟨⟨Z924,Z4470,(R (R Z7774 u99 99) u104 104),Z924⟩,⟨(R u93 Z1528 93),Z5361,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2506 113),Z6214,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3546,(R Z7007 u99 99),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3614,Z7066,(R u1 Z14 1)⟩,⟨Z969,Z4529,(R Z7806 u104 104),Z969⟩,⟨(R (R Z1604 u79 79) u127 127),Z5406,(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨(R u49 Z2527 49),Z6352,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R Z165 u12 12),Z3860,Z7285,(R Z165 u12 12)⟩,⟨(R u24 Z1107 24),(R Z4771 u79 79),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1840,Z5544,Z1840,Z1840⟩,⟨(R u120 Z2773 120),(R Z6544 u108 108),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R Z325 u39 39),(R Z4192 u79 79),(R Z7534 u99 99),(R Z325 u39 39)⟩,⟨Z1310,Z4869,Z1310,Z1310⟩,⟨Z2152,Z5738,Z2152,Z2152⟩,⟨Z3045,Z6696,Z3045,Z3045⟩⟩,⟨⟨(R u76 Z594 76),Z4343,(R Z7710 u104 104),(R u76 Z594 76)⟩,⟨Z1440,(R Z5272 u79 79),Z1440,Z1440⟩,⟨(R u109 Z2328 109),Z6060,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3359,(R Z6883 u64 64),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3651,Z7124,(R u65 Z32 65)⟩,⟨(R u24 Z994 24),Z4564,(R Z7848 u64 64),(R u24 Z994 24)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5437,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2574,Z6392,Z2574,Z2574⟩⟩,⟨⟨Z186,Z3885,(R Z7346 u108 108),Z186⟩,⟨(R Z1147 u88 88),Z4792,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1924,Z5593,Z1924,Z1924⟩,⟨(R u120 (R u103 Z2823 103) 120),(R Z6580 u99 99),(R u120 (R u103 Z2823 103) 120),(R u120 (R u103 Z2823 103) 120)⟩⟩,⟨⟨Z366,(R Z4219 u79 79),(R Z7556 u64 64),Z366⟩,⟨Z1347,(R Z5199 u79 79),Z1347,Z1347⟩,⟨Z2189,Z5802,Z2189,Z2189⟩,⟨(R u60 Z3072 60),(R Z6739 u99 99),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R (R Z745 u13 13) u16 16),Z4386,(R Z7736 u99 99),(R (R Z745 u13 13) u16 16)⟩,⟨(R u93 Z1484 93),Z5317,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2361 109),Z6096,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3452,(R Z6950 u99 99),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3729,(R Z7156 u108 108),(R u65 Z65 65)⟩,⟨Z1017,Z4601,Z1017,Z1017⟩,⟨Z1756,Z5464,Z1756,Z1756⟩,⟨(R u113 Z2614 113),Z6430,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u14 Z255 14),Z3999,(R Z7381 u108 108),(R u14 Z255 14)⟩,⟨(R Z1195 u88 88),Z4815,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R Z1971 u104 104),Z5638,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u113 Z2939 113),(R Z6612 u104 104),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z455,Z4255,(R (R Z7598 u99 99) u108 108),Z455⟩,⟨Z1370,(R Z5223 u79 79),Z1370,Z1370⟩,⟨Z2243,Z5986,Z2243,Z2243⟩,⟨Z3207,(R Z6810 u104 104),Z3207,Z3207⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4435,(R Z7752 u108 108),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1500,Z5341,Z1500,Z1500⟩,⟨(R (R Z2459 u16 16) u64 64),Z6180,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3496,(R Z6991 u64 64),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3771,(R Z7220 u108 108),(R u1 Z102 1)⟩,⟨Z1042,Z4667,Z1042,Z1042⟩,⟨Z1824,Z5511,Z1824,Z1824⟩,⟨(R u113 Z2708 113),Z6510,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z294 u78 78),Z4023,(R Z7500 u64 64),(R Z294 u78 78)⟩,⟨(R (R u24 Z1223 24) u56 56),Z4840,(R (R u24 Z1223 24) u56 56),(R (R u24 Z1223 24) u56 56)⟩,⟨Z2045,Z5691,Z2045,Z2045⟩,⟨(R Z2993 u124 124),Z6658,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z524,Z4294,(R Z7688 u99 99),Z524⟩,⟨Z1409,(R Z5247 u79 79),Z1409,Z1409⟩,⟨(R u45 Z2306 45),Z6018,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3321,Z6842,Z3321,Z3321⟩⟩,⟨⟨Z928,Z4491,(R (R Z7778 u99 99) u108 108),Z928⟩,⟨(R u93 Z1535 93),Z5367,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2510 113),(R Z6232 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3559,(R Z7013 u104 104),Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3619,(R Z7086 u99 99),(R u65 Z20 65)⟩,⟨Z980,Z4534,(R (R Z7817 u64 64) u104 104),Z980⟩,⟨(R u80 Z1638 80),Z5420,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u49 Z2531 49),Z6364,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z173,Z3868,Z7310,Z173⟩,⟨Z1120,(R Z4775 u79 79),Z1120,Z1120⟩,⟨(R (R Z1867 u99 99) u104 104),Z5552,(R (R Z1867 u99 99) u104 104),(R (R Z1867 u99 99) u104 104)⟩,⟨Z2777,Z6552,Z2777,Z2777⟩⟩,⟨⟨(R u103 Z333 103),(R Z4199 u79 79),(R Z7540 u104 104),(R u103 Z333 103)⟩,⟨Z1322,Z4883,Z1322,Z1322⟩,⟨Z2162,Z5755,Z2162,Z2162⟩,⟨(R Z3049 u124 124),(R Z6712 u64 64),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z4350,(R Z7715 u108 108),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u76 Z1445 76),(R Z5280 u79 79),(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨(R u45 Z2332 45),(R Z6068 u99 99),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3378,Z6899,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3675,(R Z7128 u99 99),(R u1 Z37 1)⟩,⟨Z998,Z4569,Z998,Z998⟩,⟨Z1725,Z5444,Z1725,Z1725⟩,⟨(R u49 Z2578 49),Z6406,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u1 Z195 1),(R Z3982 u79 79),(R Z7353 u99 99),(R u1 Z195 1)⟩,⟨(R u24 Z1152 24),Z4799,(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨Z1936,Z5602,Z1936,Z1936⟩,⟨(R u120 Z2877 120),(R Z6588 u99 99),(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨(R u80 Z381 80),(R Z4228 u79 79),(R Z7579 u99 99),(R u80 Z381 80)⟩,⟨Z1353,(R Z5206 u79 79),Z1353,Z1353⟩,⟨Z2205,Z5841,Z2205,Z2205⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z6747 u64 64),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R Z750 u13 13),Z4402,(R (R Z7740 u64 64) u99 99),(R Z750 u13 13)⟩,⟨(R u93 Z1488 93),Z5322,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2383 45),Z6118,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3458,Z6954,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3738,(R Z7169 u64 64),(R u65 Z69 65)⟩,⟨Z1024,Z4614,Z1024,Z1024⟩,⟨Z1762,Z5474,Z1762,Z1762⟩,⟨(R u60 Z2648 60),Z6440,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z263,Z4005,(R Z7396 u64 64),Z263⟩,⟨(R Z1199 u88 88),Z4820,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1975,Z5654,Z1975,Z1975⟩,⟨Z2952,(R (R Z6628 u64 64) u104 104),Z2952,Z2952⟩⟩,⟨⟨(R u14 Z476 14),Z4266,(R Z7606 u104 104),(R u14 Z476 14)⟩,⟨Z1383,(R Z5228 u79 79),Z1383,Z1383⟩,⟨(R u60 Z2248 60),(R Z5994 u99 99),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z6815,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z894,Z4446,Z7757,Z894⟩,⟨(R u29 Z1504 29),Z5347,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u80 Z2477 80),Z6194,(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3503,Z6995,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3795,(R Z7241 u108 108),(R u65 Z116 65)⟩,⟨(R u93 Z1070 93),Z4676,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1828,Z5521,Z1828,Z1828⟩,⟨Z2734,Z6518,Z2734,Z2734⟩⟩,⟨⟨(R Z298 u78 78),Z4027,(R Z7515 u108 108),(R Z298 u78 78)⟩,⟨Z1254,Z4847,Z1254,Z1254⟩,⟨(R (R Z2055 u39 39) u56 56),Z5708,(R (R Z2055 u39 39) u56 56),(R (R Z2055 u39 39) u56 56)⟩,⟨Z2997,Z6668,Z2997,Z2997⟩⟩,⟨⟨(R Z534 u12 12),Z4308,Z7694,(R Z534 u12 12)⟩,⟨Z1413,(R Z5252 u79 79),Z1413,Z1413⟩,⟨(R u109 Z2315 109),(R Z6026 u64 64),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3327,(R Z6850 u99 99),Z3327,Z3327⟩⟩,⟨⟨Z933,Z4495,(R Z7784 u99 99),Z933⟩,⟨(R u29 Z1555 29),Z5375,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2514 113),Z6252,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3569,(R Z7017 u108 108),Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3635,Z7091,(R u65 Z24 65)⟩,⟨Z985,Z4546,(R Z7825 u108 108),Z985⟩,⟨(R u80 Z1648 80),Z5425,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u113 Z2551 113),(R Z6372 u104 104),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u76 Z178 76),Z3876,Z7314,(R u76 Z178 76)⟩,⟨Z1139,(R Z4782 u79 79),Z1139,Z1139⟩,⟨Z1871,Z5567,Z1871,Z1871⟩,⟨Z2785,Z6564,Z2785,Z2785⟩⟩,⟨⟨(R Z347 u79 79),(R Z4206 u79 79),(R Z7544 u104 104),(R Z347 u79 79)⟩,⟨Z1329,Z4892,Z1329,Z1329⟩,⟨Z2180,Z5769,Z2180,Z2180⟩,⟨(R u60 Z3055 60),(R Z6722 u99 99),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),Z4369,Z7725,(R (R u76 Z615 76) u108 108)⟩,⟨(R u76 Z1453 76),(R Z5296 u79 79),(R u76 Z1453 76),(R u76 Z1453 76)⟩,⟨(R u45 (R u14 Z2336 14) 45),Z6078,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨Z3412,Z6918,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3707,(R Z7139 u99 99),(R u1 Z41 1)⟩,⟨(R u24 Z1002 24),Z4582,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1736,Z5449,Z1736,Z1736⟩,⟨(R u49 Z2588 49),(R Z6414 u99 99),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3989,(R (R Z7362 u99 99) u104 104),(R u65 Z221 65)⟩,⟨Z1161,Z4803,Z1161,Z1161⟩,⟨Z1946,Z5610,Z1946,Z1946⟩,⟨(R u120 (R (R Z2891 u88 88) u104 104) 120),(R Z6596 u99 99),(R u120 (R (R Z2891 u88 88) u104 104) 120),(R u120 (R (R Z2891 u88 88) u104 104) 120)⟩⟩,⟨⟨Z406,(R Z4234 u79 79),Z7583,Z406⟩,⟨Z1357,(R Z5211 u79 79),Z1357,Z1357⟩,⟨Z2215,Z5956,Z2215,Z2215⟩,⟨(R (R Z3179 u61 61) u64 64),(R Z6798 u104 104),(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩,⟨⟨(R u80 Z823 80),Z4415,(R Z7744 u104 104),(R u80 Z823 80)⟩,⟨(R u93 Z1492 93),Z5329,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2395 45),(R Z6134 u99 99),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3464,(R Z6963 u104 104),Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z88,Z3758,Z7202,Z88⟩,⟨Z1031,Z4650,Z1031,Z1031⟩,⟨Z1789,Z5488,Z1789,Z1789⟩,⟨(R u120 Z2666 120),Z6494,(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨Z270,Z4010,(R Z7492 u99 99),Z270⟩,⟨(R u24 Z1206 24),Z4828,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R (R u103 (R Z2024 u99 99) 103) u104 104),Z5661,(R (R u103 (R Z2024 u99 99) 103) u104 104),(R (R u103 (R Z2024 u99 99) 103) u104 104)⟩,⟨Z2965,(R Z6636 u108 108),Z2965,Z2965⟩⟩,⟨⟨(R u76 Z488 76),Z4273,(R Z7615 u108 108),(R u76 Z488 76)⟩,⟨Z1394,(R Z5235 u79 79),Z1394,Z1394⟩,⟨(R u60 Z2256 60),(R Z6002 u108 108),(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨(R u120 Z3304 120),(R Z6832 u108 108),(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩,⟨⟨Z920,Z4451,(R (R Z7770 u99 99) u104 104),Z920⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5354,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u49 Z2493 49),(R Z6204 u104 104),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3528,(R (R Z7001 u99 99) u104 104),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3813,(R Z7249 u104 104),(R u65 Z128 65)⟩,⟨(R u93 Z1083 93),Z4688,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1832,Z5527,Z1832,Z1832⟩,⟨(R Z2757 u56 56),Z6528,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z305,Z4031,Z7520,Z305⟩,⟨(R u93 Z1286 93),Z4853,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2115 109),Z5715,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u63 (R u60 Z3004 60) 63),Z6678,(R u63 (R u60 Z3004 60) 63),(R u63 (R u60 Z3004 60) 63)⟩⟩,⟨⟨(R u76 Z546 76),Z4325,(R Z7699 u99 99),(R u76 Z546 76)⟩,⟨Z1418,(R Z5259 u79 79),Z1418,Z1418⟩,⟨(R u109 Z2319 109),Z6034,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3337,(R Z6858 u104 104),Z3337,Z3337⟩⟩,⟨⟨Z942,Z4514,(R (R Z7797 u104 104) u108 108),Z942⟩,⟨(R u29 Z1565 29),Z5383,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2518 113),Z6270,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3578,Z7024,Z3578,Z3578⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41247 ok41247)
