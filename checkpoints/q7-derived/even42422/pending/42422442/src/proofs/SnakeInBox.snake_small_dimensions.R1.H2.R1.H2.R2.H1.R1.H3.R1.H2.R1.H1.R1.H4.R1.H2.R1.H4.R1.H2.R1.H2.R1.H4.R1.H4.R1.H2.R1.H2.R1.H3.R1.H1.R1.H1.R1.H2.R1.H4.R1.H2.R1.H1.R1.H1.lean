import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1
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
private def s20946 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1130512367651176462) (lf 57349) (lf 57349)) (node (lf 1482805) (lf 114362497499206) (lf 1482805) (lf 1482805)) (lf 123159866671304) (lf 3195149)) (node (node (lf 13490004101) (lf 936839992360697894) (lf 13490004101) (lf 13490004101)) (lf 1564843) (lf 15638241445) (lf 3490145)) (node (node (lf 7822230220957683957892) (lf 1130534362313244752) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 44535120453701) (lf 128658162942124) (lf 139649654702126)) (node (node (lf 15503581351) (lf 135249057988616) (lf 15503581351) (lf 15503581351)) (lf 5033746447) (lf 140204310323383) (lf 9371846805035894243374))) (node (node (node (lf 1409392645) (lf 882790749048438804) (lf 1409392645) (lf 1409392645)) (node (lf 9002857885867424759972) (lf 135254426697816) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 2056403) (lf 3227941)) (node (node (lf 13758603405) (lf 891813891691561016) (lf 13758603405) (lf 13758603405)) (lf 12953559213) (lf 6912794663) (lf 3342709)) (node (node (lf 253979) (lf 14496522328) (lf 253979) (lf 253979)) (lf 57730333810761) (lf 140203773452463) (lf 1572928)) (node (node (lf 101166211170440) (lf 118756785979406) (lf 101166211170440) (lf 101166211170440)) (lf 15101206733) (lf 13872496543863466033208) (lf 130852286586990))) (node (node (node (lf 1105927) (lf 882790749182656534) (lf 1105927) (lf 1105927)) (lf 135802505322663) (lf 1008927826794610844) (lf 3424567)) (node (node (lf 14026924173) (lf 1130512371275055172) (lf 14026924173) (lf 14026924173)) (lf 12953575599) (lf 13282196222757368004680) (lf 112160655638556)) (node (node (lf 1288063580369010702) (lf 1130538762775740532) (lf 1288063580369010702) (lf 1288063580369010702)) (lf 128107668906181) (lf 16577896691) (lf 136355548954736)) (node (node (lf 11611234469) (lf 134150485868566) (lf 11611234469) (lf 11611234469)) (lf 64327135043605) (lf 1040507) (lf 698139315498287116))) (node (node (node (lf 11208351879) (lf 828752501791981604) (lf 11208351879) (lf 11208351879)) (lf 136901614297269) (lf 1925349) (lf 3457357)) (node (node (lf 1220629) (lf 972886381565771846) (lf 1220629) (lf 1220629)) (lf 125907840344261) (lf 9150666052579048063176) (lf 100067101294636)) (node (node (lf 1315106070263537668) (lf 7674728314962298044424) (lf 1315106070263537668) (lf 1315106070263537668)) (lf 44535388872717) (lf 1117027414004498612) (lf 7379481350381815316524)) (node (node (lf 1071961176664260750) (lf 118759604551736) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 7986536471) (lf 9408965512754617893054) (lf 1130537656284774412)))) (node (node (node (node (lf 1161938600137375748) (lf 1044920335231418382) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 64325255864341) (lf 127556637229126) (lf 64325255864341) (lf 64325255864341)) (lf 1117015867454554312) (lf 3375389)) (node (node (lf 13624254603) (lf 1044926383417786406) (lf 13624254603) (lf 13624254603)) (lf 2056371) (lf 16443547845) (lf 3195235)) (node (node (lf 2080563219) (lf 1130538760359821392) (lf 2080563219) (lf 2080563219)) (lf 48933703852103) (lf 8523751535) (lf 105565330604086)) (node (node (lf 127005875364007) (lf 108861046964236) (lf 127005875364007) (lf 127005875364007)) (lf 1712209) (lf 1117028513516142774) (lf 7527172400960118521908))) (node (node (node (lf 4630683653) (lf 936833944576983060) (lf 4630683653) (lf 4630683653)) (lf 1499191) (lf 9224371956932425629850) (lf 3162407)) (node (node (lf 1171471) (lf 1130522266074546232) (lf 1171471) (lf 1171471)) (lf 864795044384964764) (lf 15638257831) (lf 3187075)) (node (node (lf 1269899) (lf 1099005862830047336) (lf 1269899) (lf 1269899)) (lf 114912455614661) (lf 1144046262788341934) (lf 136352864600136)) (node (node (lf 127555698196616) (lf 108861583835156) (lf 127555698196616) (lf 127555698196616)) (lf 16174948553) (lf 136905775456473) (lf 747682759421771784))) (node (node (node (lf 4764803079) (lf 936833944711200790) (lf 4764803079) (lf 4764803079)) (lf 9076653869361651925142) (lf 193520556802136) (lf 3391803)) (node (node (lf 1155209) (lf 1130522266879852612) (lf 1155209) (lf 1155209)) (lf 12819226783) (lf 132506789404873) (lf 139648446742556)) (node (node (lf 8191210140077751713934) (lf 16846340214) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 128107668906121) (lf 2007157) (lf 139654620758136)) (node (node (lf 1433647) (lf 108862657576996) (lf 1433647) (lf 1433647)) (lf 134704738771141) (lf 2056435) (lf 828747552983023628))) (node (node (node (lf 13356032135) (lf 972867689868099620) (lf 13356032135) (lf 13356032135)) (lf 12953526453) (lf 1990891) (lf 3539285)) (node (node (lf 10182981059645083369476) (lf 1071965573368102982) (lf 10182981059645083369476) (lf 10182981059645083369476)) (lf 1026937276964864197) (lf 1925291) (lf 131952938975276)) (node (node (lf 15369412773) (lf 7674737322161552801800) (lf 15369412773) (lf 15369412773)) (lf 13758980237) (lf 1117027413064843444) (lf 9150485875051465343020)) (node (node (lf 7583834157) (lf 8560181070686570725444) (lf 7583834157) (lf 7583834157)) (lf 1540295949652901910) (lf 3219847) (lf 16845471756)))) (node (node (node (node (lf 1204359) (lf 1098963530759962638) (lf 1204359) (lf 1204359)) (node (lf 103916265447589) (lf 8560262142076933308496) (lf 103916265447589) (lf 103916265447589)) (lf 1810643) (lf 3359007)) (node (node (lf 42333143932933) (lf 1098969578946330662) (lf 42333143932933) (lf 42333143932933)) (lf 9224227824150015983770) (lf 7449944167) (lf 3228009)) (node (node (lf 819742003734659206) (lf 1071975468972752984) (lf 819742003734659206) (lf 819742003734659206)) (lf 48933166964745) (lf 8523735143) (lf 131953610063926)) (node (node (lf 15637733541) (lf 101164599672846) (lf 15637733541) (lf 15637733541)) (lf 7583965257) (lf 66528440393833) (lf 9150485880549023481910))) (node (node (node (lf 13221568645) (lf 1098963531162615828) (lf 13221568645) (lf 13221568645)) (lf 65424633159703) (lf 6241820749) (lf 3309863)) (node (node (lf 11745222795) (lf 1130534360702631992) (lf 11745222795) (lf 11745222795)) (lf 8523358271) (lf 16577781959) (lf 3383707)) (node (node (lf 10478164998020038606860) (lf 16846225512) (lf 10478164998020038606860) (lf 10478164998020038606860)) (lf 119311039013063) (lf 7584211049) (lf 136353133035596)) (node (node (lf 11611234443) (lf 91269531746326) (lf 11611234443) (lf 11611234443)) (lf 696403) (lf 136905641107641) (lf 1044920334828765192))) (node (node (node (lf 2617434119) (lf 1130534358420930582) (lf 2617434119) (lf 2617434119)) (lf 1515577) (lf 15101305049) (lf 3440961)) (node (node (lf 114358739894408) (lf 1098986071620747332) (lf 114358739894408) (lf 114358739894408)) (lf 4362575929) (lf 136905372803301) (lf 105563719991326)) (node (node (lf 1843359) (lf 6124994647185017716744) (lf 1843359) (lf 1843359)) (lf 8560262142083443769480) (lf 136905641320661) (lf 7379481341585722294300)) (node (node (lf 7449468943) (lf 101166210285606) (lf 7449468943) (lf 7449468943)) (lf 9003002018649834406084) (lf 1720444884832141374) (lf 936833944040112140))) (node (node (node (lf 1188989884648439812) (lf 1107975678689460260) (lf 1188989884648439812) (lf 1188989884648439812)) (lf 1116998273120780468) (lf 7047258181) (lf 3539287)) (node (node (lf 99516339626117) (lf 1107994370387132486) (lf 99516339626117) (lf 99516339626117)) (lf 1630279) (lf 16175112397) (lf 100067235512366)) (node (node (lf 1368103) (lf 7969930263337716285448) (lf 1368103) (lf 1368103)) (lf 14832738501) (lf 8121147447) (lf 8855256906177794457646)) (node (node (lf 3691421747) (lf 114362363281476) (lf 3691421747) (lf 3691421747)) (lf 8120901717) (lf 3482023) (lf 738675560569667598)))) (node (node (node (node (lf 872488965) (lf 1130485979774369812) (lf 872488965) (lf 872488965)) (node (lf 134702591025301) (lf 134154378182736) (lf 134702591025301) (lf 134702591025301)) (lf 1827019) (lf 3490079)) (node (node (lf 13758472331) (lf 11141341222) (lf 13758472331) (lf 13758472331)) (lf 4094074925) (lf 7986864231) (lf 3285391)) (node (node (lf 100066162565254) (lf 1108004265991782488) (lf 100066162565254) (lf 100066162565254)) (lf 44535120437257) (lf 140203907735783) (lf 109964048269376)) (node (node (lf 12416491657) (lf 8781541969884674048014) (lf 12416491657) (lf 12416491657)) (lf 123709085556937) (lf 66528440164409) (lf 139650862661696))) (node (node (node (lf 11074183301) (lf 738675561106538518) (lf 11074183301) (lf 11074183301)) (lf 101717107859607) (lf 15101305037) (lf 3211569)) (node (node (lf 96217938911367) (lf 1130538758749208632) (lf 96217938911367) (lf 96217938911367)) (lf 4228243487) (lf 1908841) (lf 3539327)) (node (node (lf 1302559) (lf 1130538762373087342) (lf 1302559) (lf 1302559)) (lf 128106595147913) (lf 16175194321) (lf 136353669906516)) (node (node (lf 1053937981860438154) (lf 114359276273686) (lf 1053937981860438154) (lf 1053937981860438154)) (lf 1744981) (lf 1121531563521802424) (lf 10402988040))) (node (node (node (lf 10134560903) (lf 10403102742) (lf 10134560903) (lf 10134560903)) (lf 1405189058262908980) (lf 942183) (lf 3195205)) (node (node (lf 14161191059) (lf 13154607172) (lf 14161191059) (lf 14161191059)) (lf 11953868503918762827780) (lf 136905372803273) (lf 131951999451166)) (node (node (lf 123158188507292) (lf 7305658325498614562824) (lf 123158188507292) (lf 123158188507292)) (lf 15772262603) (lf 136905641205941) (lf 112160655638556)) (node (node (lf 131403384938639) (lf 118758396592166) (lf 131403384938639) (lf 131403384938639)) (lf 7986683975) (lf 1148555360443678942) (lf 1044920335097200652))) (node (node (node (lf 145140366778372) (lf 882796796832153638) (lf 145140366778372) (lf 145140366778372)) (lf 1548459) (lf 6778560549) (lf 3318163)) (node (node (lf 810733704834072708) (lf 972891879123910736) (lf 810733704834072708) (lf 810733704834072708)) (lf 126457260597382) (lf 131957100675276) (lf 116559910174766)) (node (node (lf 1324114368627269638) (lf 118756383326216) (lf 1324114368627269638) (lf 1324114368627269638)) (lf 5436432399) (lf 140204444672231) (lf 7527172397661583638574)) (node (node (lf 16308936883) (lf 130855037943876) (lf 16308936883) (lf 16308936883)) (lf 123709622493385) (lf 3211529) (lf 1130504671069667342))))) (node (node (node (node (node (lf 90119) (lf 936833944174329870) (lf 90119) (lf 90119)) (node (lf 31339638579221) (lf 8560262136579375169606) (lf 31339638579221) (lf 31339638579221)) (lf 136354476007636) (lf 3162383)) (node (node (lf 13490004101) (lf 1130517866820010022) (lf 13490004101) (lf 13490004101)) (lf 1564827) (lf 2007269) (lf 3514795)) (node (node (lf 954862087519248516) (lf 1098992668690514000) (lf 954862087519248516) (lf 954862087519248516)) (lf 48933166964805) (lf 131956697825452) (lf 112162266251316)) (node (node (lf 12282290311) (lf 82472767504396) (lf 12282290311) (lf 12282290311)) (lf 7449665551) (lf 1144050661371822310) (lf 8855355985369596788782))) (node (node (node (lf 2483134469) (lf 1130511268542185492) (lf 2483134469) (lf 2483134469)) (node (lf 9002857885867424759956) (lf 130857453863016) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 1728667) (lf 3260709)) (node (node (lf 13758734477) (lf 1130512370469748792) (lf 13758734477) (lf 13758734477)) (lf 12685058221) (lf 16040927463) (lf 3252619)) (node (node (lf 1286299) (lf 16846094424) (lf 1286299) (lf 1286299)) (lf 48933703852041) (lf 1144046262788374758) (lf 139650862661696)) (node (node (lf 127555698213028) (lf 127552879132686) (lf 127555698213028) (lf 127555698213028)) (lf 16174948557) (lf 136905775554793) (lf 698134917183275016))) (node (node (node (lf 1006706695) (lf 1130511268676403222) (lf 1006706695) (lf 1006706695)) (lf 135801968320663) (lf 17114603743) (lf 3178809)) (node (node (lf 1171593) (lf 936856485035114564) (lf 1171593) (lf 1171593)) (lf 17114341567) (lf 13282196226605860044872) (lf 131951865233436)) (node (node (lf 10671546511) (lf 16375832692) (lf 10671546511) (lf 10671546511)) (lf 119310502109321) (lf 16577880275) (lf 1966192)) (node (node (lf 12684992677) (lf 135249997512726) (lf 12684992677) (lf 12684992677)) (lf 102762974726248130400632852) (lf 1007731) (lf 698140415009931276))) (node (node (node (lf 13355835527) (lf 882795697320525860) (lf 13355835527) (lf 13355835527)) (lf 12953526455) (lf 1990885) (lf 3359055)) (node (node (lf 46731190509587) (lf 1130522267014070342) (lf 46731190509587) (lf 46731190509587)) (lf 112713432342661) (lf 13355992209000575352874) (lf 112161729380396)) (node (node (lf 12148121765) (lf 7969876220142187741192) (lf 12148121765) (lf 12148121765)) (lf 12249052440094493458444) (lf 1117027414004367540) (lf 98967589650476)) (node (node (lf 1071961176664227982) (lf 134152767569976) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 1540295949653000262) (lf 3162371) (lf 1107970729880502284)))) (node (node (node (node (lf 1106053) (lf 1130531059349127182) (lf 1106053) (lf 1106053)) (node (lf 64324987297813) (lf 130855172161606) (lf 64324987297813) (lf 64324987297813)) (lf 761939) (lf 3391773)) (node (node (lf 7453250302387237781643) (lf 1130531060959739942) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 1400987) (lf 16443547813) (lf 3309923)) (node (node (lf 3691241495) (lf 13959913552) (lf 3691241495) (lf 3691241495)) (lf 57729796874311) (lf 69826572574767) (lf 109963377180726)) (node (node (lf 1035927981531652230) (lf 114358605185036) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 5436448841) (lf 1144050661371723958) (lf 8855337974269622157364))) (node (node (node (lf 4630814725) (lf 1044920335634071572) (lf 4630814725) (lf 4630814725)) (lf 31339772698647) (lf 6510321749) (lf 3211559)) (node (node (lf 2080497675) (lf 1044936279022436408) (lf 2080497675) (lf 2080497675)) (lf 4362592311) (lf 16577847527) (lf 3219847)) (node (node (lf 1286173) (lf 1108013062084804712) (lf 1286173) (lf 1286173)) (lf 119310502125765) (lf 1144045712696983726) (lf 1638472)) (node (node (lf 3154485291) (lf 118757188632596) (lf 3154485291) (lf 3154485291)) (lf 16175079633) (lf 136905775456441) (lf 882790748243132424))) (node (node (node (lf 1543626759) (lf 1130522263792844822) (lf 1543626759) (lf 1543626759)) (lf 9076626847213796245654) (lf 193520556802128) (lf 3350935)) (node (node (lf 14026907785) (lf 1044942876092203076) (lf 14026907785) (lf 14026907785)) (lf 17114325167) (lf 16175145191) (lf 94568603549726)) (node (node (lf 1302685) (lf 76974940848136) (lf 1302685) (lf 1302685)) (lf 8560262142083443769540) (lf 66528306159701) (lf 2080894)) (node (node (lf 3154468903) (lf 114360215797796) (lf 3154468903) (lf 3154468903)) (lf 119311307415701) (lf 2056427) (lf 882790748511567884))) (node (node (node (lf 7305658333200028598407) (lf 1044925283906158628) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 136902151184565) (lf 133056612319460) (lf 3359063)) (node (node (lf 99516339626131) (lf 1130534361642156102) (lf 99516339626131) (lf 99516339626131)) (lf 1026932878649892996) (lf 16175161549) (lf 136350985551916)) (node (node (lf 99517413499013) (lf 7969885227341442498568) (lf 99517413499013) (lf 99517413499013)) (lf 14027432133) (lf 2023543) (lf 7379508373079091216430)) (node (node (lf 167130062766124) (lf 108864805060676) (lf 167130062766124) (lf 167130062766124)) (lf 1777753) (lf 3260675) (lf 698139315632504846)))) (node (node (node (node (lf 1204363) (lf 1107970730014720014) (lf 1204363) (lf 1204363)) (node (lf 103916265447573) (lf 118761215164496) (lf 103916265447573) (lf 103916265447573)) (lf 2056413) (lf 3408159)) (node (node (lf 42334217805837) (lf 1130537658029604902) (lf 42334217805837) (lf 42334217805837)) (lf 4362575925) (lf 7986815079) (lf 3309929)) (node (node (lf 86871553228934) (lf 1130534362850115672) (lf 86871553228934) (lf 86871553228934)) (lf 57729259986953) (lf 8523735087) (lf 136351656640566)) (node (node (lf 12416508041) (lf 8781532962685419290638) (lf 12416508041) (lf 12416508041)) (lf 7584096337) (lf 66528440393785) (lf 109963377180726))) (node (node (node (lf 10000375941) (lf 1107970730417373204) (lf 10000375941) (lf 10000375941)) (lf 93694038668630720082395158) (lf 6241820701) (lf 3326247)) (node (node (lf 11745222791) (lf 1098979474550980664) (lf 11745222791) (lf 11745222791)) (lf 4228309039) (lf 16577781927) (lf 3408255)) (node (node (lf 10537312397) (lf 1099009161364930670) (lf 10537312397) (lf 10537312397)) (lf 128107132035271) (lf 7584211025) (lf 1671244)) (node (node (lf 15772000427) (lf 101165136543766) (lf 15772000427) (lf 15772000427)) (lf 16309199059) (lf 136904835801273) (lf 1071941932593037320))) (node (node (node (lf 4764917767) (lf 1130537656955863062) (lf 4764917767) (lf 4764917767)) (lf 35737953558581) (lf 15101272273) (lf 3506497)) (node (node (lf 1543675923) (lf 1130537660042870852) (lf 1543675923) (lf 1543675923)) (lf 1441187619047702584) (lf 16175145189) (lf 109961766567966)) (node (node (lf 1581213) (lf 7305586267904576503816) (lf 1581213) (lf 1581213)) (lf 8560262142083443753096) (lf 136905641320629) (lf 105563585773596)) (node (node (lf 61026049777679) (lf 107763280150566) (lf 61026049777679) (lf 61026049777679)) (lf 8117540287063797563540) (lf 1720444884832075838) (lf 1130517865075179532))) (node (node (node (lf 1188989884648439812) (lf 11007123492) (lf 1188989884648439812) (lf 1188989884648439812)) (lf 94905178124558540946620442) (lf 7047258149) (lf 3359067)) (node (node (lf 117108525670533) (lf 1130538759688732742) (lf 117108525670533) (lf 117108525670533)) (lf 598087) (lf 16175112365) (lf 105564793733166)) (node (node (lf 30239724199943) (lf 8560226073697495678984) (lf 30239724199943) (lf 30239724199943)) (lf 121509793800333) (lf 8523800631) (lf 9150404811357684154414)) (node (node (lf 3691405331) (lf 8560262135479863541828) (lf 3691405331) (lf 3691405331)) (lf 6510288969) (lf 3547567) (lf 747682759824424974)))) (node (node (node (node (lf 1409359877) (lf 738675560972320788) (lf 1409359877) (lf 1409359877)) (node (lf 103915996881045) (lf 135253889826896) (lf 103915996881045) (lf 103915996881045)) (lf 2056415) (lf 3522847)) (node (node (lf 11610988677) (lf 16845684774) (lf 11610988677) (lf 11610988677)) (lf 4094074909) (lf 7449927751) (lf 3482023)) (node (node (lf 819742003734659206) (lf 1130538760896692312) (lf 819742003734659206) (lf 819742003734659206)) (lf 57730333745221) (lf 132507192058031) (lf 112163071557696)) (node (node (lf 15637880997) (lf 108861181181966) (lf 15637880997) (lf 15637880997)) (lf 132505178579145) (lf 66528306077785) (lf 9150666034429723279432))) (node (node (node (lf 13221666949) (lf 747682760361295894) (lf 13221666949) (lf 13221666949)) (lf 135802102669479) (lf 14832804045) (lf 3244337)) (node (node (lf 783713206178758790) (lf 12349300792) (lf 783713206178758790) (lf 783713206178758790)) (lf 8523341871) (lf 66528037642313) (lf 86871887822876)) (node (node (lf 10551816850382935736334) (lf 15973179502) (lf 10551816850382935736334) (lf 10551816850382935736334)) (lf 119311039013061) (lf 16175145169) (lf 1736788)) (node (node (lf 1417261) (lf 118757322850326) (lf 1417261) (lf 1417261)) (lf 64327403610181) (lf 9187586568371679461560) (lf 9127813128))) (node (node (node (lf 11208302727) (lf 10067337238) (lf 11208302727) (lf 11208302727)) (lf 1405189058732695604) (lf 942187) (lf 3227973)) (node (node (lf 12013723795) (lf 16845930564) (lf 12013723795) (lf 12013723795)) (lf 11953940561512800755716) (lf 16712081641) (lf 136350046027806)) (node (node (lf 1351717) (lf 91268592222216) (lf 1351717) (lf 1351717)) (lf 13758980235) (lf 136905641074869) (lf 8855392004271011168284)) (node (node (lf 855780147877691534) (lf 107764488110136) (lf 855780147877691534) (lf 855780147877691534)) (lf 5973270551) (lf 1148555360443678910) (lf 1071941932861472780))) (node (node (node (lf 1122439) (lf 1130511269750145062) (lf 1122439) (lf 1122439)) (lf 1548443) (lf 1908965) (lf 3375457)) (node (node (lf 954848892909928580) (lf 1130522267685158992) (lf 954848892909928580) (lf 954848892909928580)) (lf 126457260597382) (lf 131957100675244) (lf 123156980039726)) (node (node (lf 1324114369164140550) (lf 127552476479496) (lf 1324114369164140550) (lf 1324114369164140550)) (lf 7449747527) (lf 140204444672183) (lf 8265042160611307880494)) (node (node (lf 12282388627) (lf 134153572876356) (lf 12282388627) (lf 12282388627)) (lf 136904298930389) (lf 3227913) (lf 882790748645785614))))) (node (node (node (node (node (lf 155655) (lf 1130517865209397262) (lf 155655) (lf 155655)) (node (lf 31339638464533) (lf 8781623065464292442182) (lf 31339638464533) (lf 31339638464533)) (lf 136354006204616) (lf 3211535)) (node (node (lf 1646729) (lf 972868789379727398) (lf 1646729) (lf 1646729)) (lf 2056383) (lf 1876165) (lf 3539297)) (node (node (lf 1237015) (lf 1130537660848177232) (lf 1237015) (lf 1237015)) (lf 57729259987013) (lf 1957999) (lf 123157382692916)) (node (node (lf 15503515783) (lf 7674584201973245181964) (lf 15503515783) (lf 15503515783)) (lf 1504246260973486094) (lf 9372063017957968363702) (lf 7379517383576880857140))) (node (node (node (lf 4630618117) (lf 891797948303196180) (lf 4630618117) (lf 4630618117)) (lf 9002839869819446395028) (lf 2056395) (lf 3309861)) (node (node (lf 112711552835717) (lf 936849887965347896) (lf 112711552835717) (lf 112711552835717)) (lf 12685058205) (lf 16577798375) (lf 3424633)) (node (node (lf 1302683) (lf 1071984265065775208) (lf 1302683) (lf 1302683)) (lf 57729796874249) (lf 1080995317913796782) (lf 112163608428616)) (node (node (lf 127554490237064) (lf 82473304375316) (lf 127554490237064) (lf 127554490237064)) (lf 132506252353737) (lf 136905775554777) (lf 698139315229851656))) (node (node (node (lf 1543577607) (lf 891797948437413910) (lf 1543577607) (lf 1543577607)) (lf 7010591510958326464662) (lf 17114587295) (lf 3211577)) (node (node (lf 14026924169) (lf 1130517868833275972) (lf 14026924169) (lf 14026924169)) (lf 12819292335) (lf 13282196226605860028488) (lf 136349911810076)) (node (node (lf 14966579351) (lf 16846323828) (lf 14966579351) (lf 14966579351)) (lf 128106595131529) (lf 16577880243) (lf 139654083887216)) (node (node (lf 11611185293) (lf 101166076067876) (lf 11611185293) (lf 11611185293)) (lf 119311307530437) (lf 1007723) (lf 738675560435449868))) (node (node (node (lf 11208417415) (lf 891802896575283236) (lf 11208417415) (lf 11208417415)) (lf 136902151184567) (lf 1925351) (lf 3457359)) (node (node (lf 46732801122323) (lf 1044943975603830854) (lf 46732801122323) (lf 46732801122323)) (lf 125908377215173) (lf 1958123) (lf 116559775957036)) (node (node (lf 11611185285) (lf 8560172030501967134728) (lf 11611185285) (lf 11611185285)) (lf 13758980293) (lf 9150688575524852891828) (lf 7527172396562072010796)) (node (node (lf 4362461229) (lf 7674737355146901635140) (lf 4362461229) (lf 4362461229)) (lf 1540279456575832086) (lf 3187075) (lf 1130538755796418572)))) (node (node (node (node (lf 1204357) (lf 1071941932995690510) (lf 1204357) (lf 1204357)) (node (lf 101716973740197) (lf 134153707094086) (lf 101716973740197) (lf 101716973740197)) (lf 12765696388744587329562) (lf 3473693)) (node (node (lf 1155085) (lf 1071947981182058534) (lf 1155085) (lf 1155085)) (lf 2056363) (lf 15369543845) (lf 3178857)) (node (node (lf 100615985488019) (lf 16846028880) (lf 100615985488019) (lf 100615985488019)) (lf 44535120453641) (lf 7584210991) (lf 112162400469046)) (node (node (lf 12416508069) (lf 118756651761676) (lf 12416508069) (lf 12416508069)) (lf 6510223437) (lf 1144050111280365750) (lf 9150485879449511854132))) (node (node (node (lf 10000343173) (lf 1071941933398343700) (lf 10000343173) (lf 10000343173)) (lf 65424767508519) (lf 6510321741) (lf 3227943)) (node (node (lf 3154370575) (lf 1130531062167699512) (lf 3154370575) (lf 3154370575)) (lf 4362592303) (lf 16040911047) (lf 3416479)) (node (node (lf 10478164980977407000588) (lf 1130538761970434152) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 128106595147973) (lf 1974385) (lf 116561923440716)) (node (node (lf 10994736874783114616842) (lf 134150351650836) (lf 10994736874783114616842) (lf 10994736874783114616842)) (lf 1080987069898653896) (lf 136905775325369) (lf 891797947497889800))) (node (node (node (lf 2617368583) (lf 1044920335768289302) (lf 2617368583) (lf 2617368583)) (lf 9076653869361651826838) (lf 193520556769360) (lf 3375425)) (node (node (lf 1712269) (lf 1071964473856475204) (lf 1712269) (lf 1712269)) (lf 17114325151) (lf 16712016103) (lf 95668115193886)) (node (node (lf 12953313437) (lf 78074452492296) (lf 12953313437) (lf 12953313437)) (lf 7969930299079227113608) (lf 66528305913909) (lf 7379472334386467536924)) (node (node (lf 3154436111) (lf 118758262374436) (lf 3154436111) (lf 3154436111)) (lf 134704738771093) (lf 2089087) (lf 891797947766325260))) (node (node (node (lf 1122313) (lf 1071946881670430756) (lf 1122313) (lf 1122313)) (lf 16711622837) (lf 1876069) (lf 3424599)) (node (node (lf 117108525670547) (lf 1098987171132375110) (lf 117108525670547) (lf 117108525670547)) (lf 1026937276696404100) (lf 16175161517) (lf 1409068)) (node (node (lf 125906229436549) (lf 8560181037701221892104) (lf 125906229436549) (lf 125906229436549)) (lf 114912724033677) (lf 8523817079) (lf 7379517380278345973806)) (node (node (lf 167133283991596) (lf 7969930296323065118788) (lf 167133283991596) (lf 167133283991596)) (lf 6510288981) (lf 3350935) (lf 698140415144149006)))) (node (node (node (node (lf 80273610948740) (lf 1130538755930636302) (lf 80273610948740) (lf 80273610948740)) (node (lf 101716973625493) (lf 127557308317776) (lf 101716973625493) (lf 101716973625493)) (lf 1810587) (lf 3440927)) (node (node (lf 9887797121270128132100) (lf 1107976778201088038) (lf 9887797121270128132100) (lf 9887797121270128132100)) (lf 4362575917) (lf 7047274567) (lf 3342697)) (node (node (lf 100066162565266) (lf 1098997066737025112) (lf 100066162565266) (lf 100066162565266)) (lf 48933703852101) (lf 140203907735787) (lf 1490998)) (node (node (lf 15637880999) (lf 107761669537806) (lf 15637880999) (lf 15637880999)) (lf 62128917192781) (lf 66528440295513) (lf 9150485886046581620800))) (node (node (node (lf 11074117765) (lf 1130538756333289492) (lf 11074117765) (lf 11074117765)) (lf 93696104730989123407855638) (lf 6241755165) (lf 3162411)) (node (node (lf 11745353871) (lf 1130537659237564472) (lf 11745353871) (lf 11745353871)) (lf 4228309023) (lf 15503777959) (lf 3441023)) (node (node (lf 12684861589) (lf 1130537662861443182) (lf 12684861589) (lf 12684861589)) (lf 128107668906183) (lf 7584161873) (lf 139651667968076)) (node (node (lf 11745452171) (lf 107762206408726) (lf 11745452171) (lf 11745452171)) (lf 14295916691) (lf 1121531563521933528) (lf 1098963530357309448))) (node (node (node (lf 4765048839) (lf 1107970730551590934) (lf 4765048839) (lf 4765048839)) (lf 66524816023607) (lf 1013431976714764496) (lf 3522881)) (node (node (lf 10134659219) (lf 1107993270875504708) (lf 10134659219) (lf 10134659219)) (lf 106115624304824) (lf 16712016101) (lf 112160789856286)) (node (node (lf 1843357) (lf 82472499068936) (lf 1843357) (lf 1843357)) (lf 630859) (lf 134706483601589) (lf 7527172387765978988572)) (node (node (lf 131403384971407) (lf 108862791794726) (lf 131403384971407) (lf 131403384971407)) (lf 9003002018649834406036) (lf 14093884496544902529086) (lf 972862741059141644))) (node (node (node (lf 1188989884648439812) (lf 16845668388) (lf 1188989884648439812) (lf 1188989884648439812)) (lf 1564861) (lf 7852564549) (lf 3391835)) (node (node (lf 117110136348821) (lf 13288824902) (lf 117110136348821) (lf 117110136348821)) (lf 15436677319) (lf 16174915757) (lf 109962840309806)) (node (node (lf 1324087980348203014) (lf 114358336749576) (lf 1324087980348203014) (lf 1324087980348203014)) (lf 13758931085) (lf 140204444672243) (lf 9371765740242601426990)) (node (node (lf 12282405043) (lf 118760409858116) (lf 12282405043) (lf 12282405043)) (lf 8120967257) (lf 3383707) (lf 1130494775464869902)))) (node (node (node (node (lf 2483101701) (lf 747682760227078164) (lf 2483101701) (lf 2483101701)) (node (lf 134702322458773) (lf 130856380121176) (lf 134702322458773) (lf 134702322458773)) (lf 1826971) (lf 3178789)) (node (node (lf 13758472325) (lf 882806692436803640) (lf 13758472325) (lf 13758472325)) (lf 4094009373) (lf 7449927719) (lf 3195253)) (node (node (lf 1269787) (lf 14496235547) (lf 1269787) (lf 1269787)) (lf 48933166948361) (lf 140203907735727) (lf 116561118134336)) (node (node (lf 15637717129) (lf 114358739402766) (lf 15637717129) (lf 15637717129)) (lf 14027432137) (lf 66528306077753) (lf 9372063014101892137072))) (node (node (node (lf 13221798021) (lf 1130494776001740822) (lf 13221798021) (lf 13221798021)) (lf 135802102669463) (lf 14832803997) (lf 3309873)) (node (node (lf 9597722761) (lf 16845832248) (lf 9597722761) (lf 9597722761)) (lf 8523341855) (lf 13282196226605860044900) (lf 94568469331996)) (node (node (lf 1288046537603203086) (lf 16846274670) (lf 1288046537603203086) (lf 1288046537603203086)) (lf 128107132035269) (lf 132507124957392) (lf 131956428636256)) (node (node (lf 3020251149) (lf 127553416003606) (lf 3020251149) (lf 3020251149)) (lf 48933972254741) (lf 1121531562716496056) (lf 16845438984))) (node (node (node (lf 13355786375) (lf 16845553686) (lf 13355786375) (lf 13355786375)) (lf 106115288719541) (lf 1594336947366314084) (lf 3293509)) (node (node (lf 14161207443) (lf 936857584546742342) (lf 14161207443) (lf 14161207443)) (lf 11953940565910847266820) (lf 16175145161) (lf 1294366)) (node (node (lf 1315079681447600132) (lf 101164197019656) (lf 1315079681447600132) (lf 1315079681447600132)) (lf 128656552321162) (lf 134705544077493) (lf 116558702215196)) (node (node (lf 1071961176664260774) (lf 108863999754296) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 7986683927) (lf 1148555360443547838) (lf 1130534357749841932))) (node (node (node (lf 13490004103) (lf 891803996086911014) (lf 13490004103) (lf 13490004103)) (lf 2056381) (lf 16443580645) (lf 3408225)) (node (node (lf 954862087519248530) (lf 1044949473161969744) (lf 954862087519248530) (lf 954862087519248530)) (lf 15436669062) (lf 1080992568731861164) (lf 136351119769646)) (node (node (lf 12282355879) (lf 130851011411976) (lf 12282355879) (lf 12282355879)) (lf 5436399631) (lf 136905775440055) (lf 8855337970971087274030)) (node (node (lf 16308953267) (lf 7969930297422576746566) (lf 16308953267) (lf 16308953267)) (lf 136903762026697) (lf 3293449) (lf 1130511268139532302))))) (node (node (node (node (node (lf 155659) (lf 972862741193359374) (lf 155659) (lf 155659)) (node (lf 64325255864357) (lf 118760544075846) (lf 64325255864357) (lf 64325255864357)) (lf 136354476007624) (lf 3277077)) (node (node (lf 1006739467) (lf 1130522264866586662) (lf 1006739467) (lf 1006739467)) (lf 1466539) (lf 1876133) (lf 3162467)) (node (node (lf 30238650327059) (lf 1107999867945271376) (lf 30238650327059) (lf 30238650327059)) (lf 40136939708425) (lf 69826572574827) (lf 1474612)) (node (node (lf 100617059360903) (lf 101164465455116) (lf 100617059360903) (lf 100617059360903)) (lf 1504262754050588686) (lf 1144050661371822262) (lf 9150404814656219037748))) (node (node (node (lf 2483200005) (lf 1130512368053829652) (lf 2483200005) (lf 2483200005)) (lf 9002857885867424645268) (lf 1663131) (lf 3326245)) (node (node (lf 7527046286980775231620) (lf 1130517868027969592) (lf 7527046286980775231620) (lf 7527046286980775231620)) (lf 12684992669) (lf 15638257863) (lf 3449251)) (node (node (lf 1269907) (lf 1130534363923857512) (lf 1269907) (lf 1269907)) (lf 57730333745161) (lf 1144046262788374702) (lf 131954818023496)) (node (node (lf 127555698213000) (lf 101165002326036) (lf 127555698213000) (lf 127555698213000)) (lf 15101206729) (lf 136905775554745) (lf 738675560167014408))) (node (node (node (lf 2617319431) (lf 1130512368188047382) (lf 2617319431) (lf 2617319431)) (lf 9076653869361651925158) (lf 1843297) (lf 3277113)) (node (node (lf 1712271) (lf 972885282054144068) (lf 1712271) (lf 1712271)) (lf 17114325175) (lf 136905372803303) (lf 1277980)) (node (node (lf 122606218043535) (lf 16510050422) (lf 122606218043535) (lf 122606218043535)) (lf 128107668971721) (lf 9224480056519836713138) (lf 2031736)) (node (node (lf 846771849111306380) (lf 107763145932836) (lf 846771849111306380) (lf 846771849111306380)) (lf 117112149942421) (lf 2089211) (lf 747682759690207244))) (node (node (node (lf 13355901063) (lf 1130512369127571492) (lf 13355901063) (lf 13355901063)) (lf 16711622839) (lf 1990887) (lf 3244369)) (node (node (lf 46732801187861) (lf 1130531063107223622) (lf 46732801187861) (lf 46732801187861)) (lf 117111747289221) (lf 1925323) (lf 123156845821996)) (node (node (lf 12148056197) (lf 107761266884616) (lf 12148056197) (lf 12148056197)) (lf 112713566560397) (lf 1103514964915290292) (lf 7822320301741961707564)) (node (node (lf 7583834159) (lf 7969885260326791331908) (lf 7583834159) (lf 7583834159)) (lf 1540295949653000214) (lf 3195139) (lf 10403020812)))) (node (node (node (node (lf 1138823) (lf 1130534357884059662) (lf 1138823) (lf 1138823)) (node (lf 99517816152213) (lf 135253218738246) (lf 99517816152213) (lf 99517816152213)) (lf 1827037) (lf 3522845)) (node (node (lf 24740957888523) (lf 1130534359494672422) (lf 24740957888523) (lf 24740957888523)) (lf 2056347) (lf 1892455) (lf 3211625)) (node (node (lf 100615985488007) (lf 1044953871208480856) (lf 100615985488007) (lf 100615985488007)) (lf 57730333745223) (lf 8523735147) (lf 123157516910646)) (node (node (lf 11208532105) (lf 82472901722126) (lf 11208532105) (lf 11208532105)) (lf 7583965261) (lf 2039929) (lf 139650057355316))) (node (node (node (lf 11074084997) (lf 1130534358286712852) (lf 11074084997) (lf 11074084997)) (lf 65424767508503) (lf 6510321693) (lf 3260711)) (node (node (lf 9961448981879698046982) (lf 1071957876786708536) (lf 9961448981879698046982) (lf 9961448981879698046982)) (lf 4362592287) (lf 16040911015) (lf 3359103)) (node (node (lf 10478164998020038606868) (lf 15570526312) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 110514274869385) (lf 62129856913489) (lf 131955086458956)) (node (node (lf 11745468587) (lf 7305658333195195957270) (lf 11745468587) (lf 11745468587)) (lf 1728595) (lf 136905641238745) (lf 936833943771676680))) (node (node (node (lf 4764852231) (lf 1071941933532561430) (lf 4764852231) (lf 4764852231)) (lf 9076653868811560468630) (lf 15101321433) (lf 3408193)) (node (node (lf 1712265) (lf 1130534361507938372) (lf 1712265) (lf 1712265)) (lf 1581121) (lf 15638257865) (lf 100066161770526)) (node (node (lf 1581215) (lf 81372987424776) (lf 1581215) (lf 1581215)) (lf 8560226109437932765320) (lf 112434528969722038816768052) (lf 94568469331996)) (node (node (lf 7449468967) (lf 130852890460196) (lf 7449468967) (lf 7449468967)) (lf 134704470204565) (lf 1720444884832141422) (lf 1130512367516958732))) (node (node (node (lf 145136138895364) (lf 1098968479434702884) (lf 145136138895364) (lf 145136138895364)) (lf 16711688377) (lf 7852597349) (lf 3490135)) (node (node (lf 117110136283283) (lf 1130537660177088582) (lf 117110136283283) (lf 117110136283283)) (lf 1026937276964839556) (lf 15772262573) (lf 139649520484396)) (node (node (lf 1026919682631049348) (lf 108860778528776) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 14027432077) (lf 69827109511223) (lf 8264961095818015064110)) (node (node (lf 167133284139054) (lf 8560226106682844512324) (lf 167133284139054) (lf 167133284139054)) (lf 5973385289) (lf 3449251) (lf 1130485979371716622)))) (node (node (node (node (lf 1089541) (lf 16845488142) (lf 1089541) (lf 1089541)) (node (lf 134702591025317) (lf 130855843250256) (lf 134702591025317) (lf 134702591025317)) (lf 1827027) (lf 3473695)) (node (node (lf 11610988683) (lf 1130538757541249062) (lf 11610988683) (lf 11610988683)) (lf 4362575901) (lf 7047274535) (lf 3391851)) (node (node (lf 100065692762246) (lf 1130537661385048152) (lf 100065692762246) (lf 100065692762246)) (lf 57729796874309) (lf 132507192090799) (lf 139650191573046)) (node (node (lf 15637733513) (lf 7969885230639977381902) (lf 15637733513) (lf 15637733513)) (lf 12396716473473078755400) (lf 66528440295481) (lf 123158187999296))) (node (node (node (lf 13221601413) (lf 16845537300) (lf 13221601413) (lf 13221601413)) (lf 93696104730988573316399126) (lf 15101305045) (lf 3178801)) (node (node (lf 96217938911371) (lf 1107986673805738040) (lf 96217938911371) (lf 96217938911371)) (lf 8523341879) (lf 9076870068535266164902) (lf 3506559)) (node (node (lf 8117414155484147122316) (lf 1108016360619688046) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 119310502125705) (lf 16175194345) (lf 131955623329876)) (node (node (lf 15772016811) (lf 108861718052886) (lf 15772016811) (lf 15772016811)) (lf 16309182611) (lf 1121531563521933496) (lf 9127026696))) (node (node (node (lf 9597689991) (lf 1130538756467507222) (lf 9597689991) (lf 9597689991)) (lf 66524816023605) (lf 843877) (lf 3547567)) (node (node (lf 12013707411) (lf 1130538759554515012) (lf 12013707411) (lf 12013707411)) (lf 1613893) (lf 15638241481) (lf 116558836432926)) (node (node (lf 1843393) (lf 90169080578056) (lf 1843393) (lf 1843393)) (lf 7181279307) (lf 136905641205973) (lf 7822338307344378200092)) (node (node (lf 131404458746023) (lf 114360350015526) (lf 131404458746023) (lf 131404458746023)) (lf 9003002017000365523092) (lf 140204310388927) (lf 1130522263121756172))) (node (node (node (lf 145140366778374) (lf 1130504672680280102) (lf 145140366778374) (lf 145140366778374)) (lf 1548467) (lf 7852564517) (lf 3473755)) (node (node (lf 117110136283269) (lf 16845946950) (lf 117110136283269) (lf 117110136283269)) (lf 13423403142) (lf 15369609389) (lf 112161863598126)) (node (node (lf 1324114369164197927) (lf 8560262102494514708488) (lf 1324114369164197927) (lf 1324114369164197927)) (lf 8117504253868195217548) (lf 136905775538359) (lf 9371810776238875213870)) (node (node (lf 12148170899) (lf 127556503011396) (lf 12148170899) (lf 12148170899)) (lf 8120901705) (lf 3178761) (lf 828747553117241358)))) (node (node (node (node (lf 4630585349) (lf 1130494775867523092) (lf 4630585349) (lf 4630585349)) (node (lf 6936804533563976614036) (lf 134154915053656) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 1728715) (lf 3195173)) (node (node (lf 11611119757) (lf 1130511270958104632) (lf 11611119757) (lf 11611119757)) (lf 12953559221) (lf 7986798631) (lf 3277173)) (node (node (lf 237595) (lf 14496784472) (lf 237595) (lf 237595)) (lf 57729259970569) (lf 140203773485231) (lf 136352327729216)) (node (node (lf 15637880969) (lf 8781623034677966864398) (lf 15637880969) (lf 15637880969)) (lf 132506252353741) (lf 66527500640313) (lf 85221547401228))) (node (node (node (lf 7231862348606289805445) (lf 1130504671606538262) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 135801968418983) (lf 14832738461) (lf 3408183)) (node (node (lf 1171597) (lf 891820488761327684) (lf 1171597) (lf 1171597)) (lf 12953575607) (lf 13282160193960349040712) (lf 100066027552796)) (node (node (lf 1288063580369010710) (lf 1108019659154571380) (lf 1288063580369010710) (lf 1288063580369010710)) (lf 114912455598217) (lf 7986913395) (lf 1835104)) (node (node (lf 3020201997) (lf 130851950936086) (lf 3020201997) (lf 3020201997)) (lf 64327403610133) (lf 1121530463204868280) (lf 698136016963354636))) (node (node (node (lf 10134610055) (lf 747687708499165220) (lf 10134610055) (lf 10134610055)) (lf 12416639157) (lf 1892581) (lf 3342661)) (node (node (lf 7748434236364146507923) (lf 1130517868967493702) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 117111747322053) (lf 16712016073) (lf 139648580960286)) (node (node (lf 1315106069726666756) (lf 7305793433487435923464) (lf 1315106069726666756) (lf 1315106069726666756)) (lf 1679437) (lf 1117027414004498644) (lf 7379481342685233922078)) (node (node (lf 1071952929991475342) (lf 114361557975096) (lf 1071952929991475342) (lf 1071952929991475342)) (lf 7986634775) (lf 1148555359906676926) (lf 1098963530625744908))) (node (node (node (lf 1122437) (lf 1130512369261789222) (lf 1122437) (lf 1122437)) (lf 1564851) (lf 15638241477) (lf 3440993)) (node (node (lf 954862087049461892) (lf 1071971070926241872) (lf 954862087049461892) (lf 954862087049461892)) (lf 1646665) (lf 131957100478636) (lf 1425454)) (node (node (lf 11745419399) (lf 134149546344456) (lf 11745419399) (lf 11745419399)) (lf 7449747471) (lf 140204310421687) (lf 9150485876150976970798)) (node (node (lf 16308920467) (lf 8560226107782356140102) (lf 16308920467) (lf 16308920467)) (lf 136904298930377) (lf 3326217) (lf 891797947900542990))))))
set_option maxRecDepth 524288 in
private def p20946 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x48409d414182420502098c11f026104b608f812c827f048409f413d824204f22eac5c10ba917462e085d08b9f17042e745d38b82174a32bc31b1681186e32b861a8c1f195c307464b8d061a022ffc64b0bfd198634d866089c71ab427145eb8d5a17aa139c6ad04e5192635886488ccf1a8c33346018d5618022f1c6a90bc5138e34b84e288bb1a2c22e440d8cee1032324c673081917ae33a840c84e7192413940098bd600222f1c5e300112d5625682f495f7015457d4ac18b922b02535c06714d5037e09380de8a8f17242a345d98b8e17622eec5c70bb9177e2e385de826f048c09b4149824a05225a9c4b105f52a662e38a9894ab01a452a436d86da0baa5a8c2870502091a5a7c52d0a452d2618d8b48968b125c5a2817a968300a45a04b4d80ba2d2e25682f894fb0cdc56a4629892a18a453e8ace962b121458a4a39858a28e2583c0d5169518a63148b0702f52d2e12181169563073c2988ab0969300a454f8a4d16812d1e2cb8079168b2abc2604b4389620bd255fc5a7157d2d062388ae0967f007c03a4763896608ec3b14b3d8b622be259dc06504861a9a59cc46f0b362b3a59bc01b00e92cd624b8af69667018c17e4b3188e2124429884be957f15042448abe965f01a452b4ac3958617fa33ccab700dd17f62fe81ed0cf218f2596c06715fd2ca62538b2885f7019c17d4b2b88760f52594c2ff05f12c9e1168a9d00f1180e35486028c6f18dc0f64b25817607240f64b23802602ea57cc3c908091a8623f8af88c6718cc2a7864b0d412be61e58af8964315042c14b1f88f6139429b84fc963b08ac57d4339894e0ce417c46378c6e18a258dc457163308ac0bd4b15806e2c5232cc6590d562c3a58bc47b006e0cb458ac37505d50dce1b9836708512c4e2528afc848315d4235423f847e09041484b118a6e2c2a344c6ab0d121172587c5f900e12afe1e782190ac901e624f8abe80ef139427e400180ee000403c4b0d803e0b72585c4e50a492c2629b84a30a492c1e1148116960b14dc5314ae995d213e2581c1b705212ace55986589603007c5734231893e08c40bd4aff894e2bf619a82f895f300ec57c4afb894205ea57cc34105d92bce115817b15e618a257bc1cd02f12bd60e480ba95e71aa42fb8076950f08ac2ce8209153a2a1a578c00b09120f241764aef879603ea576c4ab0b1a11a42954aeb839e05e2574c4690abd2b9e23a83bb05b92b960348a6095c71504244846a95c30ef416e4aad89120f245564adf84622a1a4c2c01d0032261256ecacf15b7012456cc69300ea2b5e33c85fc95ab12c4126c05d05f5092e125827f04992b4e116817b155e130a088c00d00160442568c00b02252a1e24b805102f51d8e2a085a70b1115a603182f8844f059c07b8225844e09dc112411985260a543b141158232004408a45638af62a1a281c0d501f113fe2b484630ac51186281846109fd2b3e24a84c0959b15042b04acb89121582564c2c504892b1e06a8112958b0edc2144ac38c961a522c5c5410ac9161e2c384670b151a9e259818a846b08d435a86418d4e190238bc5710ada1c5a560c3b30a8d1a76355869c957f08b40bd4abd8392149234fc6230d331a6434f4abb84f60a2c0e34ab9895e11aa55bc5290bed2aa61868aa8956b01cc30fc61f15671aac2fc46918d2218ee351863a956312fc0bc8aaf8a521a3231bc6a90c6d2aa655480730d5217da556c34300620bb2555c46b0b92150c2144aa98c5215c40bd46a5868213822f7c5ef0d492a9e20a842706ed2a960ed8524954711c418b82da95430814239802702c12a7e238831b09812a7612c86290d52190a54dc0d501f52a6622282cd0bbd2a5e21d82df06ed2a5609082b9015a050230ac5c70aea17722f4c6810d06194a1f3c3e7020719b430a40fd81fa003408145e7801217a42f34a8d80ce2a32549c5c70aea177420b85469523112c2e98a8f8d5e19ea546c4b105f92a2e298849109852a26239815e950f0b1c2ed4a8583fa0a42541c55b0b752a060fa824694ff29bc3224a7d8d521a3253dc0d5022d17862e385e08c8f1a643234a79807a005253bc32d0c4d29d6407880d085129ce537868e94e3123401e82ea8cbb19e432e4a6f8d56187a536c20104e129ae19882f694d30ccc313c4a705f1035e06b82908bdb17b4313408b8252022a52ec4b503b9184652e861094cf14140f04a658be2185a2fac5f50c21298e272852294c312d417c4a5f81aa044252ec6b10cf5296e07980ed002929660d781e087a710ec1e94a57896a0bf252ac4b50315294e21c839906ed198e35886628c0f1a643034a518d561962335c6b10cd519962f2867c8be317c433245f58bea19ec225466f8d0619ba336c5ef0cd9293e32e86790c49176e2e385da949b1964355868e9497139427d4a498956148a523c1af03b9291625284e09487117c2c24a4188ce11a42914a3f88be1184291463589561612305c64f0bcb1ab430541ad8bca18d40d64a3d82c60a8c0e34a3b87620f9a51cc1f5146f06bc1518290946b122417646558c3a14a635486288a4f149c23285288be717cc32a46878bca1a1c22e4a2f8b8228ba519c64d14631ac43084a2f8242142415e85d3028228b635b86198d061862357c6b10d5d28ae35786b10c9928a61c9844a944f047c2178297025d289609082af027d) (ReplayFast.packedGroup 6 0xd8e19881250516048c141812907560e8c17c8c13096a077405d8c190ea21dec3bc81a502ce05943b5876105360d8a10ec0550d49009601287b9043a2364145812704f604a453c81c70f4a2eac094812714f21f1423984c315162b3c29a87db0f9a1f441948b4a8f4b1e94094812714f212140008ad70d26130c545853510da272c3dac36b00ed1e965e98bb8843b049c094859f0b36165446c8a790f4a08743ef88b310de2f345c18047008624cc448881104762df23d2c7e310e22f345c18047008624dc44a8c2710250876094812714f21f9c4398bcd1706011c49d4025804a1ee2080c101095e12ac44a4101926e12cc4464025804a000400f84710bf229441f882dc804b11c40938123189e13045a4868f0d2629445378ad700021e8c3d2802517b20b7457387a707721ed401c821d0201313e62785f900021ee2627ca51092e124c24887b9160231364a189471277120c2a0893b1132312e2728ab89893121461f4c47892616542604c45824e04940894c4382d6071a620c485067630fe1b582ea987b012403a4c3b88f614ec1a384e098730cc45a5406f808a01ba61bc087012930d623e85af09c130ce32f85ff000130c60248129024a02ec0ec87c7185f12845c74c2d919621e40238497171d30ae17f832516ca2392001c095000601ba614cc2911ba0c8c4704c29861a0c4447c4c2782520494612c1d90175308e420889d184308e40884c1f83a207b260ec0bb14e9306e06381e0983330640e881cd11193066213841d082a108c3f981cf14e9305e094812501752e3e0948125017607245c74c15956e01ca609c12702520052608c525018e076a328c17f03020bf2320c0930261183627584f108d50d8e1c6842d012604c4306836284670aac11982d30c821942607c1b503c10d8e216836297bb2f745478448981b119c22f856498170d4c1a684a705f92f7615b8bdc8ccb19942244c098282301e3088448980b27bc4b9830713fd01de29c8076980705f40ef466984f209d40bf866883c7122c0b741df83c60a040ef4bfd82fa092a3c8c51d17f91e163c8878d04aa1e123c8c25704a61e42600c17d0bdf2d440ee45a18ba217bc12b85a097ff110c5fec2cb0bbd2fee15e85d294cf02a45334bf98af61772285c50b0ba92fde26d81a886c70d541b14bf5830e2b225f9c4f309da11aa5f8c2b117cd025e04d809697df0af45f44097812e00525f6c48505d92fae28e82cb03ba01840f046698166076a307c60f0cd12fa628485d297cf15b42e845a18a9a16821c3c355070d2dbe2558b6e97cb0fd42264be3857a17445f0ca2d02811ad628985d28bdf17bc35a4bdf8ae617425eec56f0ba1198605a81e08c1b1984306466f8cde1ada5edc03b160d26be1e684fe92b304142b5824892a705f40ed495180ce0bda029c9af12a60154029895092a726bc4ac805112a526be0228047009226ba5ecc479004529fe5c9820714fd2f5e021806e97ab2e245e9c61f00012f462508178979f2ad40114b2380c22df208dc2290392050c02f8b2302352f3600e8ab517712f2e24b8473179314d425f4bc7859a11142ee4bc5888617725b2c06316950f061e08b649787021c0ba80af020e179a5e0c5f70a521a0a5dfc01b063a2b825dec20502b92ebe2468bae973711dc1058161173618925ddc38d0e792d8e1958b62977311cc0114bb78c7607b25dac495062600745d2c47317492e0e23984910a622e0c0114bb38032010c0394bb1865629825d7c03d05d92eb61af82da86db0ca41b64bab8d262ea656b8000974f085407c4ba595b212fa5d1c471081928d623f833d06d910c601d8a3486db00dc1b6440d85ba0b6c21883b106c619842064aeb893a2baa5d0c5f700dd2e7e0348a76973b12743404b93840e2e4a5cdcad700dd2e660338626972f0d7c5cac47905b50cce25383329723127400c8b90972711dc0b04b3988f22ce253fca7f04b12e460e98b8f80e62adc0bc4333866615a25c6c535061612fa5c5c453080d008e01181bf02bd2e26014820502c1096e323825a9633014458c4b8780560c140b08a73159d2e160fa82c504911a460f6869109852e0e537868f097d2e0623c815f149e0b7219cc05d06712dfe0238b36877b00a41de4b7d83b22dee257818a966b2cd458d43b7876e151406f4b798cf611225bbc2bf05a917ae22485eb0cf92dd60fa821e96e706dc235474187ea1d02569c4ab15a52dc62238158877b0ef416c4b6f948216325b6c48509f12b1e02c8ac696d712b417e44c5964e14d429484c495c713945714b6981de037a5b3c46f0b3a130258dc02516352d9623a82dc96c70f2c1764b6188e21a925afc03108fe0baa590c4a50b462c825aec45705b52d6e333865a898b1a34261c4c508ae130a51ac3cf14692d6602e82f68d57165c3554b5780ba189a5a3c44502912d061ad808a90cf21944338428849f0a1c1274b3986c20b6a59aca4d04052c9e0268b34963b125c0bc420388e212fa0dec1bd040609ca58dc36115452c1e24282ea95bb13542d485af0a8e11aa569ca410b052ac6114858c955308a408a46b1893e2aa2356c4b30b051aae24b8ad28d530c4c56e46a5892e2ac2351c497168d1a6e0238b268d2f0194583468b861e2ce2341c04316691a060238af68cef014458d467580aa2c72339c47f0d4904be08f812e8277)) (q (ReplayFast.packedGroup 6 0x44e3e488a1113a21840248479179d014e00b8127024604940ca819b1832056408982cf00a601cc2fc85fb14de18ec0f58b4b17221f541ec87cc972306fc43687f11722217a5a5c7e311aa2f644384adb8a760dac230487384c2088a11cc4e50a7208e446c887294bb29741888307118d297645f831d11c1261600e80190f89236623d84fa90e708e43da80250fb21ec4465801910e621ac5ec84790c4a2b5c46c8bcf1766011c4048c271111236617f830716962392439c4e50a721eb624384fa8d2b14a4340880884730094497827b0516071c0c8853909ca128c145828318210096145812704f604a401282390d2a1dec53c81c70f691dee17f8b4b0ef60c9c18f831317691dee3d683050f551a5611c802505fe1a543d7830b18a21eb234ac129024e00943b58a7904720bfc19283130fa226144e588dd17722d94312880315ae2f5a11cc025024e04a411c869514f21dae3b5831f064a230a3b5c7af062e1eaa34ac239004a1ee4193831f064a0c4c46188f90fa223fc4e588dd0a6206fc5dc86210c7607b40e78bb111010ba603788488473009417f86950f720c9c18f83130ed61f543e287cb0f9a0074242836b17b60ba411c87c107921efc3ef804317351dae39384b918491c9e00c8427083a10542118867117e23a447081bf08e62ee4242836b05d214c424886210c4a29bc1e4863b15ae1a3c47681ed00de12f42c881c9039e21144788b3b10f91a5601287b90252049c53c831f11b108e614582830252049405d8a5d0ad100960938129004a1ee4393823914f221cc00c8adb0d2a313c24a804900e617e456b8a510d26314c063875f119a11c416e84c10772114c2c784028ebf2cc43a8c3830ff51a5656d87b9004a1c9c11c88730252049c53c876b0ea2314c34a85ff018e31123a8c3890516048c20e8283025204941988b4305f2178425a81dd0176306422987810ef61df43af87510b82142415e842f1521314e4888b31118d311600c8bb300e6011462287ec989f04a40938a7911d222fc5e9cbab16612b6e012872715b62f4c5b588e097a730e447a4bb5918e30e445f4adb847204a40938a7911b21ee40128727047221cc00c804900e617e452884870ed611c416d835f09ca13e2439c129024e29e43ea87cb15b621cc3ed4adb8a622f4a439c01f071230e443987cc84731c9c1c487b9004a0a2c13d81c715b614c411c87d50f8a1f6c00e8c390f9a21cc3e587b5890a1ed2439c0490f3e047403985f9186229443df8381174508e656d85310e4e1ee40128bb5047201245e68872976b109c20e84150846314c61c886d179a010c0638a7495b71c9c3dc802509722b6c00c8bb50472313c629cc5d10d1313e1988c2594c206925dac495009224ec039886915ae1a4c25f820308da11bc431886f06760dac59ac3c905d12b6e3ea87c508e6007456d8c390fb6124425f8ac3189d1c9e3dc87270fa214d45da8bd30f8a11cc00e8c4f15ae1a4c62c84be8e4f1ee43938b3518ae309259ac427082a04a4093872714f20ddc24387b90ed62cd427284fd037631542fd863b18a6315e29a890a98a707b40688c338392305a59ac7b90e4e2cd429a8129024e0054213841514f20ddc3b581230e5e1b0c0b280930dd12cd6094812714f223fc461853118b51c9e3dc872717722e0c3128c5315ae14d462a88fe8e4f1ee461982390ed6009443489cb0a6a315c4368491166a218c195872698af272c01288690f7230cc11c8c550bf2294458d8863065631465b280d0986700640948125092a01245e68c328ed71ee40128129024a14b43b58c510032315c6128239092a012449d8c3393960dec1be886d0fe22e3c05d81d910bd08e625c8427083a10542118867179a2e0c0238043008a23a443e87ff108a2df411c81a8985b22fc49d8862984b006425c81270252049453c8c33117e230c1bd837d119a1fec6128c2c9867006461988dd092a01243d24c3398662c6a62ecbcd1706011c0218911110a309c4034c57804a1ee43b58c510972315c29e4c5b8032316c347869314a22b5c58d806f188a212262dc20318b3123c17e4c578a5a314c00c8127025213942568c550bf22b5c528869310e6121c53c8c5708d6236458d82030782124c4818541120d315e093812914f2005401c88291636208262ac019176601cc0238045188a20ec61387ec98a706fc5dc8bcd0c42010c022863b03da07246228c170fd9314629687d5176a2f4c3e28473003a313c2fc8ad714a229bc349816118a212fc3e5849106562d2c3ed4c518a5a130c2c782010f8a007423982dd0772153427f87de989f01cc0228c4e97a7049c094848714f200543e5801700721f045e9806f189f31143e14bd38bf22b5c528869307822cc410187df0fb6124c24b84e50fc61f1c2a08ab8976b049c09487cd15b612540248a790f96007c3d2cad904051dae3dc876b0a7214b4213841d082a108c3d28adb176a219c5c188e8976b14b449d887295b71f143e6893b80922ed23d2c539024e04a453c87a50f961f6c3e6801f15b62cc23d2c129024e29e4296893b119a23a424a87a4927704a40938a790a5a12443d288bf0706031c3fd47a58032080c3498ad7176601cc02480c70ffd1dae29c852d0f72009425c812702521dac3ea891109222e0c4348a79118e080c3498ad71766031c403476b8a72) (q (ReplayFast.packedGroup 6 0x41c2f147b18166000a3d7c063182d1eae1868c2a8177018405d47a58ed61e9446147a991fe2bac44047a791d2213c1ed89108f47107414185de8f1328cc16947838ece0dfc3bcc37d11d11d9e213841d082a108c4018a7506f61ffa3aac12702462bba3a6c45302b118de0e7863715d518f60938123003626145d387c08c7300ac23c863917b10cfe2428031067e30fa31cca4f05b518865dc8bb70c4118b63aa88be8bfb109c20e841508461f340df8866877b20240e6888883db217c0e687f082d71394584416590be2c9c435400380060576093812900fe0052047c37d0fe1014e1458283148900961be87fa8007014c48587b902ba000c0128053077a023c1c581650bfa0d843e6816b03d917f645f804906f60df446687fb09ca14dc251852503b230bc43c416580061ee40ae838f0716014c1af8025077a023c213828b024e09ec20e8415084604a453c81c7163e07b42fe886711d206fc0b28ba90c7917f6213841d082a108c094812500920dec1be886d14ea06fc05d8073039217f20f6c62d0f9905760938129130a29e411c40038f72009402983bd011e11ec213828b024e09ec20e8415084604a40ae830d06321f3445f8a79038e219c0df800302ca1de44744165825204942998c1f03da2bd43ff4003803218e431e860115ae000a0aec053004a0ef4047815d02ca1f32316c37b0fb50596093812902ca1f1453c823906f61f6c0b5c37d18621efa0b2c47b051609ec0ad81c706f61de43ed415d804a014c1de808f084e0a2c13d8415003205940ad862d038e05741bb88bf163e1d520aec16b02ca09ec145815b038e1b8c0938129002a09ec145815b038e006402983bd024600ec17182e70e9a1d9c0688783104a039c000861f02b91e0e00c8129024a01241bd8bcf00e6115c2fc8a6f02ba02ec5c780e7103a20b40be8b7c82cb014c01283bd011e109c145827b083a10542118165038e219c23d837b0f0505960b5801900a600941de808f084e049c20a812914f20ddc3c4819110fa011c03985f90bee18042948c3715d605923c4c049084e014c20a8129024e29e41bb816b003200941de808f00e60dec2fc8601186e05960c8812702521d940b28b1e8ecb109c145841d050610542118129024a077460e475586f623320b5c0010bee14a42fc81bf0376014c01283bd011e11ec0b5875506f61d943c1c86d0ef3139429b84fa8ecb0dec52881bb0032109c093841d082a108c0948a7906ee2c7c46682db08ae0df453a8b8f032222323aac1bf0376109c09384150252219453c8377163e0b664748aeb032221f20b5c053004a0ef40478049008e21f40c8886481c70064038408f884e049c091841502521f643d888fd11ca006418680490ef205ac0df886b14f20ddc1a788cb0eaa023c00a803910562c3c52885e701c60b620b5c7d90f6223f4472877900920c3400c8427024e048c20a81290f0621ac53c8377069e232c3aa8765002a00e40b5882b0f12039c0388ab305b11e0e3bc8049061a0064094812506f601cc5e789250bf2115c3008c3710122e3c05d81d911111de6024830d0032049c094812506c2232c53c886b037e01cc2fd863b06fa0e3c59288088c5b0c6459c43bd804a24bc1de81950c591d863b088c7063223e23b0c31d0646230a316c0530c4e0cd413d828305aa105420e8455024604940ac43bd8c5a2ca4029862d084e049c20a8129077a1d8453c837714ed1d8631683bd0a6e1394029847b084e0a2c13d8415038e2f6c1bb84fc877b0ef43d480530f5e1e8c316828b024e09ec141812903ba1ecc0e785330ef229e419681c70f4e06fc3b047798f5e1e8c213841506ee1eac1b0877909ba1e0a1dec0530c5a11ec2138415077a1f1c0238c33184a0ddc11c80730bee14a45758c1b0fb5309661983bd0f8e011c3168127025229e41968c25130a1f6c622c073156e2baa619c3bd0f8e014c3e8812702520bfc18c87cb14f230944c28adb0fb50ef63168b29077930960298c5095b7011c33c8aea94ef11ec145812704f604a4272853715b613f21dec0530c5a11ec213841514ee0ddc1de8c1b89ca2bf629b84f8877b006409381291822005401c8afd008e01cc2fc85f714a214a457588ff119a20b41b083bd15fe244257ecc110252049c00a8039094e220443c881d06c200042fc8a51077a2bf44424c1180323044440887910be2ce65ec8a4f1671304600c804700e617e42fb8a6f0a522bac4368bd9119929de53b862c97b70cb4628462d85e2014c012812702521f643d888fd11120064023862d124a2f6c4658a7910d603446158bcf08ae2e3a5edc04700320d8418c80730bf217dc528852905b6115c340817918662022316c0470032049c0948533039e2bac31686310c762b5c0f68073037e0c644358a791195014e0128053125d2ed6610884c966b0cec59a4bb1911a21f45c8c3830fe52b6e0b281c680a709ec1458053038e049c094816582ca0052522c1dd182d21863e587cd0faa2c041ec87df0b461f8a11cc019003e1f2a029c23905160a0c60d8b9100a609ec141819505a9014e56d87b910c208e41ce83a114d2305c5d8853b00a6291413d828305a929162d9840680a711ec093812914ba00540d0826f148a014a5d8c27b0506066c16a4b9190c2048c09283a102b1218629d846083d723b449983831021) (ReplayFast.packedGroup 6 0xe2403684270246107420a8423025212141ba8b1505de029c1a883c903760714544886710de012424a846f00e62b0c5c64687985a22fc0ad85c3817e0df43aa440d89ca026c04e8035006600dc0468125081a17e40398049008e011445f882510ca21f4422847117aa3084450440d94de10344108c2d10c614b4239816109fa082c24188d0881b29bc528847105ba0ee408e882510ca2f541e0865702c2228447688e1040216c424180010aca13f456b85410a5a1a4c478849304050476238811d0092125403985f715ae1a4c20685c30b8a1a1a083c08f020e1d943af88e9092214c45e98127025222fc01b80150e4e01045d2475f811a04740918129009201cc2fc8ad714a229bc34987c30f421f1c20688cd0ebe0dd454481bb014d103624a8471171a103416d47c78f421254046811d006e00d4466886d08e22e545c6840d86aa10323e1c53107060dec598893b0f6200dc01a8c2c8f631e7c09181290eaa029c06087ab838a272a3cfc36f06ea230a3b2c1270252005c00f801d0ebe1c9c1c1875500c20052393c4270246107420a84230252219c39388be8ebf048c09488cd0e4e21b23aac12302521fec3f8872786ea18f60e280a68703011c0058017171d041e0838047011e0e0431e800b002e01cc5e087648c7b0e040238123025218f41b780a701820714406886d003a1ac65e080728c7b0e044748427083a105421188ff06fa02fc53a462d86ea0d3a1c0c047024604a42988aeb0d4a18dc318847103762b5c0398017014e0dbc1ba862d1185041e0478123025221f444685311276217c0e28035014e0dbc1bd8880811f000c0058041020e023c030805f0c7a0e0435887c710fa20ec446801906f601cc4408ad70d260f6c5928c4111091ac6001808f00c218f408383810d62017c02084970e4e08e400c801b0f9a1f0c3af87db0f820874579846f0f922afc3ef47278006010403985f70a522c740e780030082125c03985f70a5205ec114828300be1074474884f0f4e0f845798937115e16b42ef85868d63000c02087d91112249400c8c448703000c005872707022c24472438186260e0231ec08f018e18f42728003011e017c08387b10d62239442683e1149e24aa358c107011e1e7c001805f0082002c358863115ae01cc11c801900361f343e187c10eaa0f6c3ea46b1820e023c31e87b109ca000c02f80611616293c358887d108a2b7c47846b18006023c02f806100821ac429a884907c2241a3cfc7ab11fa0c4c46e463d89ca000c047805f00c2041c020879f0f9602cc31e47cb8006023c030806d08d6121c0d2479f8a7214b425586b111ca1f3443e884511ba23c400c8325182a2b7a358c75f00321ac442683e112551ac62478313127601cc56b8693098612fc101858f08de1e7c41d88490d6221523cfc48f07c20f6c43888951232235449f8af3079222dc10b8c0c8ebf1f0c1f087e28c7b000c047805f00c2041c020800b11ea1d7c00c87d90f861f1c189849515e618f43e4475f80060104083808f00c2017c47a800b024a1d7c5848889109a01cc2fb852915f6042c36e475f88ce14b42728003008210741418313092a01cc56b86930a5612fc2ee846f0a82250a047c107011e23d21c0c32511ba0bfc18f8ab7117d023e047810700060104005892f062629dc0328381003201cc56b86930f961fb41ed88070f3e1d9c4068c410ebd1e7e03287ed0a0a1e7a3e5c00300ca0e0c42c879f87c21e7a3dfc36b09f11e7e0b884950f3e063445d479f96ce31321c0c313023a1e7c3df87c3000217e452883db07020df43ea87d1188208e45d187ca94ef000c005828b0506076c53b823900321efc1c1837d0fb61f4427285391882293c3ea83d90fc529de036800300d60c4c020812500e617dc2948a7715521fca53bc3130006010403985f70a520a0c14581db14ed2aa65548afa94ef0df420e8283164e2ec444084e50a7229da4c2c47105b506160bf8524811f041c001804105160a0c4c2872700e617e45378185011e17f60bf81da830b23942fe8a8910c9023e001806d034a061402081070e4e2b8c0478aef12762f3429887da811f1394292852d0a7224ec04789ca95c7000c03681a5030a01940208985020e1c9c03985f914de21ac3ec8809109a2f645e7838307c2232c23b892512562aee57189288e4f2aec001800b0e4e0c4c584cb09061a23f2393c2ff11ca1f34192831f064e237445f87b50e4d2c261898311060e243c62088ca95df1fc41c1886c820f01b40018069020e0692194c3291891041e141800300c60a2c03481db00ce0104005806d034e2c241de8b0f020e2bbc40688090fe62d843fd4aef95de17dc56b85290d262c943418b9d12492c96444888d166221e2587c329156d0ef627284ad0a721492083c2ff156e08e45878107063e21e442086830c622b5c0374107961e08e43ec884d11120ef40834b0f90120c7c3fd4b0980da000c57ac06301a129160438a44820f021c0834a33900621243e8888115de006404381cd14652bbe0398bb30c792ade1b58a70907321a42138127083a1054211812900761ecc00a886700ca0f6c41c4a778a4e1774527c4ab0a4929160e68107820e2e82519c1070bed23e60e6822b17ae2adc0ba47c589122cd23d9c127025201a400a45e388f200ac55a815e820f180c2948175015e)))) (q (q (ReplayFast.packedGroup 6 0xc7c3b5879f117e040400580170ef6233456d8a6110f1040609181290f66029c43c80c10376071424b87fb10c61a0400e8655151102ae03b808f05fe2c544658319019a23f203bc08f020e0404465801f00ee222405588e5023a1284023807307021a542fb411d820e01dc4448047011e0404465801f00da0474039886b0bf2121c0e2816f14a2069c10a821710560f0449440ab820e01dc4448047011e0404465801f024604a4055800b00c60474404807310d617e42fb81c514a214a40538af701cb0d7c5ae40ab820e023c0938129015621ac01a8014815701dc036815b034901de083808f0202232c09281650f6600cc01a882b10d611e45ea8077115601145da4077820e023c08088cb02ca1ecc01a886b08f200cc4158069003e01b403985e317aa17e40dd88ab14a229bc16d82dd07822b840b0835f077224a4487820101ce039424185b10aca11a427e80ab00ee0d8a055c0690a7a309c055880882cb048c09488e502ca21ac0e28035014e0dbc47e80bf06fa20220b2c0490202232c08e8033105611e4024801f024a01cc5ea85f91156294453782dd07822b840b083b91252243c10084830b6215942a0892b07c22ed208ec1011196044623c801f024604a403985e30bf206ec5288bad014d040609381230252121401b8375162a0bbc05381bb038a21ac00e811111121ecc00a88e5008201840328073101221342fc8a6f02be0e0c1f08477124a24ac0808aba82230074036804700e617e42fb8a6f0a52057c22b84770d0205e4494880903920f2406087af06a1041e047806d024604a4083811102ca005c00f801d00361ecc3cf811d014e13143d541658222041c047816503da07bc2f381ed0f3e1ecc6138037006600d43fd88c31042218c02180730bf22e6c53782cf11a107be047810702ca07bc3d98037006600d446685310b1507be0478107022205940f68127025207bc53c84c5139623fc4408473092107be43c840d008e07bc03944c5890a0db20f7cc19098907b6005804100d2018c2f6832900e621e45e087fa82cb0444083808f0516048c141812905ae07bc0b2800b0082018c0ed85ed06de0ef405381bb038a01cc2f181ed098917b62f6888082cb07bc0888107011e05942f3c63b1102011c2f3463b85160a0c1de80c103b5179e24b85e7171e17b635888028bcf0a2c14183bd171e076a0b2c1ef08e20b5c088808f081a30640b2804300e613162fb8ad70a521a4c58e8b2482cb1fcc0b28491808e1a92206c06d0152059406084910a62220402387a483df023c08387b3006a00cc0348111175607bc40d882916620dbc4168c270a721fac02185e3037611820f7c1070f66023c01a8bab00d2044400085f914a229bc3b283c10cae07bc2728c27081a272c4818a89090606ec27e852d0bcd103661c8869122a0b3e5448483037601da0f7c06905ae2cc462988ff066229820b2c427083a10542118a75018223fa088c08f081a05940058037006600d426285350222309c2c5847117562cc410184c310da20b4249858f17aa24dc457823b0d4e0724341865b0cbe18ec2f681ef02c20b3c536468396620f043b189328b170494431882108e6233424884bf0d1e1a4c5378ad7154201bc61141118a6a00dc01a80330222218c41087fb08e6010c03985f915ae29bc3498161097e082c249849111a2235434188cc822314d401a80330b16049432f8a510bfe1a3c03982030086011424987ed1026090c088458b8a6a162c2fc80008b172eac537847105ba0ee410184c30926163c2f3881b10660584100854d1062120c2c545e78986163c1018493166211c416e83c10bce21b4438886f0d0713942a084831571179e53783b908e205845ea820101ce03942f384ff1165179e05588130ec62042055c123024a1aec02180ab0bcd1316000808f02ca00d40198037081a041c56b8693098a1a0c56b86930bf2294443c8b25103a14d427284ad0782080c4488493090622542a0846a8d072b5c3498bca898b218c42f84710a6a125c25f4165881a041c047812702521ecc0b2835f06ea131434380730bf217dc5288529154621e4341801500c61d52343c1270252010400a44c5811e10340b281070f6613141ba835f0bf22b5c528869315462f2c43c4165820e1ecc206808f024604a405381bb02ca2a243128ad7098b01cc0238043017e1fca0b2c1290246029c0e287b310be14d4023849700e617dc56b85290d261a0c58e820302c91036083808f00da048c0948017003e007400d87b30a6a04742428375162a0bbc053832b03760714434881b10be0f3c437859b098a1a440b2c75503921eba08ec8631042121c0e2816f042a069a083c08f00da041c08e8017003e007400d872702ca0e242068375004b02fc012440d824604a405381c510c6206c2428b1505de0f2c1a84165824604a43cf87b1014e07144e58863103612141778c41079e21a441c886f02ca2abc345411d8d0e10343af804900e617e4528811d0ecb0d7c4c2879e823b012403985f914de2944272808d024604a405381bb038a2a2408e89cb10c614e45b6475f824604a446e836f0182029c3ff81bb038a010c43280730c3e2a22343c40d0d0e17e40398049008602fc3ff46878a6a02342138123083a1054211812914a229bc3af868715460d7c05381bb038a2a2408e88668ebf) (ReplayFast.packedGroup 6 0x10bc224420b8a3a2a620f7c7d70faa10a20f6c3e7027d07ae2248185951e17420b2c3ed1475057e162895282bb0b2c28e85da82b715e41204129859a111454c85dd0a32090208ec2cd168d00d601a81c502dd044e1b28371085104462418c4a820f007423986a881d30efc10580e88203011c58e40e5868a2d5a063c05914f502ae27280a5895a148a04dc48315d1023e2498591098101de105816080a7166c2604003800601ec0ae4025894201542948abd02f1000e00187b8802f00ac23c815e8007005c01280c700ee0294001806d04f60a0c0ca82d518260184029809b01a1014e17f8b1501560dbc029400380ee009417f808f002e009406380770006029652e80331851000e00b8025018e039417f807700da02940558b150d42000c02080d100be041c3188ad70202006400d87c0820f2bac3d4830d10f90406174830d00de2112052c02500ee0bfc22980a5080d03964748307061a0c4446688ff18822442063c077004a129c17f82f4814b09ec14185b305aa026e09181250e99009600b80770516049c14181290136031c01287b30666076c1de80150082019c0668c1900e617e42fb85290c0602945758898814b109c20e841508461f6c4468a751786213a012c077002e026c06380330a76009423d88bf0202000c02080730bf217dc5288529014a018443e8aeb11d213942518525039213e40728178814b10740128415084e108c03b8017013600cc45f81010f9a031c001804100e617e45378bd910ce17dc29480a505b10406091812906de030405387ff038a010c08888648137009447a80170252049c00a809b00ee2c5c00b87b30516048c14181290082019c03181db020e306408081c50336029c1af8113003e01cc2fc85f714a214a416d845702f22262089c84110f2233444e849d15e5041e2538b108203041c08088c30f52007c60a4107824604a443688cd003a178c03981bb0bf2029c5288b968203048c0948533020206ec053835f020e2bac3188ad700e60dfc00f87fa820f217c43c801d0cb22e52080c63710be178c43c409b80da000c57a8017004a000c080809b008201dc23d806d0f9a006403985f70a520344030887d15d6306c4744101808223743e887b300ce018c00c8881109228cc40188f91149026e001806d02022bd40018041004a01dc3e6808f003201cc2fb852901350406553802500ee0cb447a409b808223a4575887d00c21e0a012c025013600643f3402580ee005c04d80c7003a007c01285c31395009600b809b003e048c09481c5014e0dd4012879e818f007400f8123025200cc11c886306de18f204dc049002e01dc09181290136031c080803306de030405381bb038a2bbc2f181ec8203031c04d82f1017e1d9c3c1838311fd031e04d807708f6139429b84f9014613ea04dc00300ee026c05280610946139429b804900e617dc294852503922f4444c40a58946139429b828b05062a94251853709ca0614001409b814a012403985f70a52000c03b80c701360194213841d082a108c0808a75109e0df41ed88ff068e2442080c37b0706200c3f6834707b6201a063c04900e617dc294800300c2017c063837b15d6220441d834707b62212063c04900e617dc0018061018e017c29482f1111a1e9c3ed884f16320d041a388af03363042063c49b09422232052c04900e617dc294800300ee01b404780a501a2018402f87a906f614a4092888d109e2bec08586d2814b01dc047804900e617dc294801708f614ec01980c7013612a4024807303222bbc2fc8a6f14a20bc4270819502262e4c0f58c350b4621845a58bd907b2231a04dc2f1176230645e8408f88f6139429b84a308d61384291841d05061852029c53b08a60eb2019c33d1891005e0058003006a00cc01b801700ee023c02980a5013604040ca811d0092056c0b281ed020e2bba0f6c751119905960058003006620b41c187ea82b722bc1c187f6820f2ad4083411d917e2094432811d1141040600580bf0005026e0058003006e02ac29d836f01361182052c077001605940014053814a023c005800300ee11ec0ad800b10fa22340298b90814b023c0058003006e01dc0b88047020229740f680a500a630640f785f70a522bac0bc84a111d107be00b8074814b14ec005800308f6139405241ed8016000c01b808f0202297403b847b03dd04060b8808f0016000c03b847b00da07b408081ef82b605c400b800b00a61d9c023817100e617dc2948aeb0ef21ea2080c00b000600d423d810083db002c0018035006e11ec03680ab020314ec1b781a10b6630ec232809b09f902ae055830706322372055c8bf061a230a047c00b000601dc04780ab15fe011c2538035006600dc00b800b08f61d8408081ed103601cc2f185f90bee06ec5288529172a2bac1af8b1f105907b601b8761008e00d400b8b370bf217dc528852915d607b45df82db10d224441af85e303762c7a0f6c03508f221b40b2c47b02b7139429b80a589f2029427d41018ec2011c4108863166e2b6c5cd85f7119a234429484e508d6150446a849f0d022e3c3fd408f8202023a08ec47917a9041e23c8b888203002c52b408f811e01dc0058003006a00cc01b801710f2207442f8479000217e45288ae115fe2212055c00b14d1023e0058b2900ef01b4047807705fe2c540558313064a)) (q (ReplayFast.packedGroup 6 0x197e038832d0bff129417a411b80e216ac08d89dd065a2d4a08dc5ab009217fc08d89d08bff01c42d585a313c6137c0c889c508ee00745e78b15130d046e03885ab0bfe17dc29484a10b56124457d8415023626422ffc0490cbe277c51a85fe8cbf01241be8991017e17fe071898680e316ac4ed85a913c2168c4f1874d12ba103432f85ff003e22140388049008a27744d984df16a5225602380728e9b16ac3a689df067227741be80c313211d3644285a30b5616a44f0874d13b606744e2849b037e032c4c348858b56276c2d489e1094a0bfc442489193e20c0c500488d8a9e116458c469f8d3e0582444c05d14d11d363a689e2910b0c0c18e895d049a2772440c43707a221f620b845490f3272c50c820713bd21ce4e48303138d21c625382f490df0af45f3480d85262032436c3f508911ad614d812e8c070984301468784da1a1a29dc01d0a7504ee15a813a85770aec35a4363854a0d8a03bc02700ed18a602a862890d7133456e45a185621682305c2970c1507fe09381fe90d3258c18b89768c17182c09848678cfa112a308c611089517d625a846a806f0dd401b41858bea0f5a07dc1850895036606c80fa90cb0ff41a8458b8562162a431ca55034d03d615280f490ab0ed442a484d83f221321b7c31f13d90a7614e836e90c30a5c098485f87da1cea3abc42f085a10ac3ab45f594e2089209ec5f50279027604e801490ab07dc5b4484f8aba08823acc42f085a1d62426c55515811d76217842b0eb921262f28370904327f4508831312e100de24280368aff0b1c2bf88208e9f0a5c14a874e8c23184409f4845980e04fa39cc22b14fd08461fa8738841b0844106473987da1ce232cc65905212106233845f0abd20ee1578839889618440a048338f120502418c3f50dd5155e1578c0880270fd41f98728801f003c00945518aa2155a2b0c48b0ac120b6133817d16a2057a0b7c48702dd1ae613686b89057120c2b34235821608d22eac2a1057d0ade15b85d48fe30b143f840398072071a0fdc1fb103520a62588aaa835706ac14c82729037099c17442bf857e206a412c267048d037606e84288ed7134c3b54367887610a41b383d6904307f4123475582fa0b143aa481d82fa0b1452345d38562174a119c1f104a608ca0ffc5c903fe0a4234aca310d5e1a5240dc26505a9204e24b817a90230ac4406c25705a5202632686af17cd201e253846a900709dc12447ff89be069a2f7c2c502fa098c3ff86190d6e0cf45fd856b0a0a17ba3ffc263057a1f5c09f80a9020a1fee0af828705d108d615b8573046a108a3fbc1fd0fe7154456047f194621abc35882870d291f563ea841f152d1fb614d843301ce04ba3f5c2ab05a51a5615e86948bcf0ad42f347e788fa15822abc55708d51ec63d8864c8a43147c29047e389ca12bc29147df88e605823edc22300720882016c02d03410a0e15b82830c111f6615e813e8faf0af40a0441d85fe10722c4c37d132111a623484650b111f5616f83d28fa3043c5fa47cd890613ea0b6c16d04491e8625985888bdb131c3d045d38bda174a3e5cbfb057a2f823e4c18103bd1f1e28285ce8bab15cc2ea47c38b962c0a3d4c2c10f511f06087810d002918f62e4863c8f731504521855e8d630af451886af0d611ece1638bf8837306e414847b18d5e0cf23d7c48714951eae26c85be8f530a7c16a47a7896216123d2c5190bb5178625185e08f4312cc2db460b8c160b4a285c3b103d90ace159850a8f3f0b0416a478385860b523bdc56d17c51b4e15e86d317f51de618289688eab0af43aa476b899611aa2f0c4a50bc11d9e25285848ecb0af4211810b0da51d8e15d8be6841f083c148476180b2045a3aac1af03b6291c05485050eaa0502353c1a90346016c353475f80b62dea3aaca2d17f51d462bd8bc68e9b0eec4ed4727859228da07ac43d01e9142e2b7850a8d7315640b4822482532a6428a81288bdb17b435c46d3945a04fa358c33d12b204fa34acbfb14ce05020d9c5cb03660a42348c2830bd91a1e26d8163034503c609381f7146d03ae07580f10029180e16381f509b21a042b1857b0c06145455c82468d070a1c13c82208d0307e42a98a928cb307dc00a46038ab216da2c0c5810c050d660bf80b903bd06e61ac835b0371195e0b181a48c83136429e463d83f20a4209dc10b027518ee231845f0b1100de01b82ee8027004c08b420d841a0a4230ac445059a178207ac0f5026d1486290846a8c0715fc23545ed8be60b4a2f3c10b027d178e0b481a8831311ac2be8189048d15f62bb857d08d517460b181a88b8b145c28d846a8b87009c5cd458b8b822a42074c02701d1159602388f88a770c4461e452588f22e1a27cc49517190d8e2ad836284f710f413d408f88de023a03bc47700ed01be00d806e89c70c9c5bf44c5804e2ef224dc02b170112460268af688af17142714371853a0dc2211c2b717bd10760158b94882b01545e8440d863a2c021e0c02907810f9e01d8b62806b121c01a43bd868a2d7a1d6cbef151e28a21c0c42d072a112a1b8c4350c810dbe21a82d30c1619021b1c1f501ea21ca1a3c1d117f50cf615e85d085d305f456442d98aee15f430642cf88860b1c2ee428b88720e7c22a428394621abc09f822f0ba109ee07a855b07a909061518123013e28e420981368473) (q (ReplayFast.packedGroup 6 0x63c101852902e6030c194887f009e1fd2194cb2700aa2002168c8a300aa21da0b9c0c302e509ce0428b6482e709cc0c7828d050a076c0b980850de905ce0b985cb0b8e1fd40e8888f055712b42954273810a063c0cc8289050a091c3c9426b866e2d6211bc0c303b5080e0ce818f03321a3408d893083e712ac29541ad8b961724246846a823700bc2e584250b920a3c20d8413023607cc246882908d6123c25681ad16ce080c2cf859712362ab44a0420389862a2c29a8329120106b645c81ad011e22a455688b483e7172c2e381f310ee227c24b8b31040622c429680a483e7172c21285c9051e106c2098487105211ac24784ad03e6233c46b8597151507ce2388b310982165c49c411b805e172c2e3811b03e6096c45e826b10f608dc10184ab169d09ae47b88db00aa171c238820300e21a8c296858f15a6252212dc495092e21fa11bc87f10f6225c2cb807083e700bc2e585c9091a11ac24784ab03e621dc44b859709860cfc29a888283e707cc0d6859f098614d411b83d9067e237a11bc33f121106b645c8595098614d40d641f383e6015411b88a911722ab404788b4846f2d9c11b8147123614d4355423786862ab4175894106d61aac29a890483e7228c4718b67155a23ba08dc28d050a077408d88a310fe23ac24e8a8b16622d9c2cf88c111de2ab4471411b927a12545458531166212fc236846f11b6163c298811b06f6073c0d6859f028e0d0c55682eb0efa24141cf8406835b0cfc4534147867e23ea08dc8771126167c556888681d314a4593888f070621fa072c47108de234a00bc4a10922195400b40d384d61e7a038c471060a2b3a011c3bb08ea153a010c4970981001e12a87ea800b16a400280070042008c0cb80cf13ad008e2d4800500460db4439896e8047168c02182ff000a00842d4836d0b12008c199807115ca256a038c01f063a1d3450f89d917ae06442fc89cd14de2e4a011c9fb13a6259c4f581910666271c4ca801d17ae187c5c940218b520014010800713e20bfc067836d168627aa010c58f0b52168c0218005000e008417f831d0606008c5a9811b12de28340ce8475077601c401582071726187431185290d32153c22c8491018a266a011c58f0b52168c0218005000e0084181831d05fe034c011819d0cbd034e2c785a90b46010c002800700420c0c18e8a0d143222244bf40238b1e16a42d18043000a001c01083030776008c03889b7040e034a011c58f0b52168c0218005000e00841dd8475063a008c01582071726034c30e8623137214a434c83330a9e263c22c849080470bfc252824d12ad00860b882ff13ea287c509802106da25e45038b53066615943a64021833a27340158b930c3a14a40108b53140e128424880c51341008639c89ba800f0e242c48339023500162d48005000e008c01089d88047008c18480e5113a065c4ea40e581ca0c8c5cf895a8047275c010c197173e2272003c00505fe010c23d85ab0b4616a42c780e9113a00c40ce83bd05da0ee421d80211432272c43c8a0108ee001c06989b9018e08a457d862b14de008c064898a800f28641dc858f07aa0ed40698007110a26e2010c5a9000a03a444e83bd08f60bfc01882ed0876067402185a30042287c50389cd08ee051c30e852915f619d411489bb018e0f541da8760828f008c58a898c804316a400280e9113a0ef423d819d0042010c2d1858f06120bfc4e48a0d040e11dc0f9861d0a52227401882ed0772188c34c854f08b22c644db86470876051c1ea83b5110a09620a3c2ff1392081c23b81f3113a00c417683b9028e06b20f9c023162a26220a3c61d0c4614a434c854f08b22c6424889b71336051c56341ad85fe227401882ed078e044c48588f50612247a074c2ff0bfd034e11582590c86034c294867681a71914321869d0a522232010c0050b52248c486832306121ef419c88f6800b0bfc2ff80cf0b52168c2c78043000a16ac17f8ab70341001e54e8afa800b28d40cb819111322284002803b0065001644880d3000a253c4a5802100ee29fc311800704b5001600e80051725034e4bc8a07135601242e140078556188c34c86070c3a11dc0b8856b000a1edc3dd894f12960b441df80e9037e153c00380d303e6116c4aa8237167618fc0e481ad04e500163128ad70c46181c29d89a901d200142e148a1943e25fc1888a0c913b22744508a07061a284a450c3110646280244ec97912ea0c244b7489992ae273418889c88237046c50089eb062a281a448c205040e26b22b2c31d003e27642b289ba90e727ac18e8a068e9b268418e89948cbf2d0c4b745898b12259c4bc831512e916262c48323063a27c22c4c9f50632284a1b6c36d12f20c1c4fa436d86060c444b3411b823627d41808a1282370bc4184889080e321cc4e64043823601c42d585a913c211ec17f858912ba0c8c18889df13ba0db41998b53173e261c4c889b313a200640218a448b1303944ee8309067e277a08dc0710b56168c4f185a908f6046c4ae8031077a0d1407282ed13ba197c4d98059033a065c4e289d108ee1d3406a8589130e008c30e852915f6221611487608b1303944ee8a35017a16244ef474d93c6269c5958077076a045c30e82290a522bea32fc5ab00e2046c4ae80e513ba16a41ed89e0823716ac2d489e1023626cc32f83db13b9) (ReplayFast.packedGroup 6 0x125c2e5817305fe0cc446080e3003e26143e7835f090e0714280417381ca236c18f8b0d09820ee42c7845308110306023814701820bfc1928327063e0c4c0e58b2715d60acc07488c102e6233a159c90111be2d9440240e9807a3102052c52d01d2029447b421588de241458788ee8413172410b85b10ac1072e57581d08183051c01980c10396236c00f8214839700cc0a380c103960824023814701821a4c56b8aeb164e125c0bd8229020207243fe82b315be210c02f8a7b00e6006c41142b3919e172c2e381f311ad072e072804715d6125c0bd82290202072425f84c10a5a163c168808f0666007c08081e70396011c575849702f622542fc8ad714a226141598b0c866717242e388d70c6a233a168c5c70a4e24d2159c5c70a9a152c22e835708ae1acc159879904d21e3a10ac4710b92085c24585670ac20ee42c782dd149a0082060c047028e125c0198aeb01820ccc480853505a2085c10a8935105e11bc00d83bf897e2b0c44a42d1808e2bac24b817b0452171c1df893900022b5c34982d109850efe0238aeb0b9200d43ee80e315ae1a4c04784c3126a163c2b043bb891a172c10b81630fc20dd42804333828e00cc24b804702f606b425581010392000424b85c90b8e2b5c34985270a5a130c25f858f0ae211bc4a082170ac103060a38b27008e2bac1dd869315ae038c06081010392171c19940c1901e03043ee43bb808e2bac0d6848d007a051c019819b0052172c21285c9051e106c20983bb095620a44758c4106d6244c280868b0cae24d42d38560877706b41df84ad07750efe0d68b0f096d0eee0d681010392171c25b83338a72149a0b9c5cb051a0a142e384ad16ca076c29541478066066c49840338052069c19988bd005209f414282890776133425284cf0946091c01982d50e521c2c12a871880670a24142824709020be40a3803302e623ca019c30d007a00cc48643bb89020e7e2e585c908d50db62e485c70b050cce01487bc85f3172c2e4880684b7019c19582f68413011c101c69315ae0662052c5cb0b8e02920e8c8e31192244c25681ac83330c7c59f4173851a0a140ee85c710fe23ac11681cf0ee615b43ba414791ee031646d83070f7900a60c7819900520bfc062820304122b540b98289050a091417f802f051a17242e381d10b1a123417584ab03ba096c0a3887f108e23ac471822b0a62073c190877111be0e7c1f9876e84b722a418788a282e70bfc53e836d035a2ebc55683cb02e6228c43f8333108d05ce53e836d155a0c2c0b9825a85a3163c2c3425b851212ac12d8285048a0be43468529077621dc45882d115d50eee44d80550cea2bac428436d91ee0c1446d4329879a157a17cc5c90b8e161c2c6858f095603a425e42098406031401482ff0332063c17c832904120db447b830507c2210a1b6c8f3060a235a104cbaf155a0ee41e582091172225c42b8835150e2502104c209107e0f844514209841220f41f0887e8413165c116836d10a62064423846f041214fc3198afa86db0f84199c8ef150e209a194c1d1028e238c42383dd11e50be601482ff16b10aae45e82738b2e2522101c02905fe254406281790051051e187830b028d07460e88305061e23220e8c8e3063623020bcc8f7061605d6067890c82e711bc072833f120903a6298893c818b0674498404d8b96171c1554029833a00a4062804d11cd0316014819d040614a40c7888b0b8e0154250841515f62bac24881c904520eec5768926809b00a40ce82030a520664456818f111617242e380c510160734026849102ea01e424782290b1a24b2062c19d031e066401482030a5222b444585cb084a0a3c20d841304e6249c24e81cf02ee121c1168829125900a610185290332063c2e582850b8e0a240148245018a125c593817301d217242e3883f0fde015c0bc88570652211c02a858d15d612ac4284179909608b41ec8177108e073c5b5885082e72c9c24b8173107e1fbc0bc8857045a2bec0bb8847039e0cdc5b2885082f3171c53e884700aa105457581c915da21420b9c4970b96171c074c05116322b7c0bc8aeb116222e40e481f2818b063c1448285033200a412282030b92171c41e817310fe0f8444b858d095603a444787f506f6031444141738052063c41e819910ee0a241428245051a05cc25884ad112e0774447822f03a20f7444341d1866e1db40e8833282e7017408d889707ba0be419b8886823717242e3858c8053063c0cc811b0d1e2944014848f092e0db412d4029840614a40b98029164e0efc1dd43c1896216321dfc52915d605ec1148b27084a172420d84130b8e10842c684ab018629d21ddc1990776030c3fc43bb840614a403c80c3102900a60c7819904060a1414483bb077e08dc1238028846f172c14682850b8e12ac11b852a877f03a41994029831e031c40f887f033221dc08d868f0d3a294444b83d9110e045404283bf10f611c401482dd0772054420043bf8b2e2ebc55683b9112611bc29f82090a9d0eee0c7819910ee0a141448329048e225c2cb80c7103e0eec43d832f12a10eee5a4826b110d0db61448285031e066419482470b9617240d6846b10f6122c44983c1018e207a194c5cb084a0a3c20d8413090e20a20b9c173065202145a94329840614a41b680c306510db60c7887f009e0cce06187f482e7))))) (q (q (q (ReplayFast.packedGroup 6 0x26c00085c904fa171c1448585042e117c4208205959a0f3410f4173800221d41008207040a251441b85a5135d026e498804d022229f447b8495000221d42398173042e2ab446d802b060a05843128a6f0cba1a3c0e882db097e0ee41af852d0135085e498804d022229f447b88bd000209f4144894504421674038878d061624320b9c931009a044453e88f7000221d413e82890b1e169403885250442243446d8535061600c43c582d9160d0446498804d117a0aac08885b7042e2ab446d85c9046e20dc1e68173040220aa0b9c00102e621d211bc00110ea08140b9c52515ca23da088c001034624c4155827d050a0b542e48ae511ee01c448681110a6a0c2c3bf879b0f2a079429e876909e6312a038c17314de1a3c038823682e7000443a8bb901961fa2088c931000222f413e828505aa1724144890d0a6a0c2c3cd87950a7a05f43c2811104410136026889b15ca248c47b849102e6159e1ec8948892323dc49183db10b9082623f846a809b248c026885d04120f6c47b42098b96172410484b10922127e23d846a892305c410bc0010345082642e892307ba2522026c1710002013431381a282ef03243f4404d917a0134317864711ee082410b893d070605da11bc33f11b5001600085c90b8e1db435380050ecd08260b88923117a000443a828505122524123822d018e20dc1028208842f05c411b411b8956046a026c04d11ee128424881778186205a026cb531292127c116821702ee013449e4565800221d423985c90b8e29f447b805506f624f4255836d0b1e2ac45a24561850e09e410f454f837e188204ec099013915362438c4a8a970034568452b857628b454a452784a21fc2285c297000d13e62b685a089d302d41648a588987098435844b78706285a24ec2c90cc1125e22185d8891b0a5c15942c7858e177a245c09f038d11de1d4864084df09bc5fb447589b216f2238c30b064a257a194c329043d0efe14f83be88db259c4b7830512f5117604f813688b70ad422cc10b0a15115e1898960878f0b2c1e3441b8bd20b4a204c8490cf90f561c6844a879f0b1c132857b10060afa1e1c7ed0c1e0f0a1e5c0a101e90f1e28e81e0878310fc050813687770ac41dd43bf84ba2dda1ddc293101220421abc2b103d50cce22184548663028c1bb432f856a184216ec31f0ef1034e14f80d285a327ac061837d13290ace15882d2851f139427481e084e7117c23284fc842f08b40e78176804711dc015869f0045085623984be8413166412c420386c218e20f7c59d14fd074601582dc839722f42cf8930838b0cbc5ac41ad892e14d41df404d83920132029cae7149a014a0cdc5cb0946171c29141998b962bf20c6c4af0a55051e2e485c7096608ec2c240e9926216444a240338b92171c1e04001800200cc47b403d808a0662019c033090e00a62e585c90be9000601487bd000200cc0c88930800300cc2e585c90626000424681ad157212cc01e80e904e6172c261852d0a6a2a2c3df890081d30c4c5d5403d806600040d684b30b9617242468ab9007a063445888b907b20dec4548c41114d0006019818d117a03a4000894508e2007c02485c90916066435485f90b1e29442af83b90149000607488d3091600cc0a3884302e6235c2cb83130b92000456b86931516312c46741738b92171c25982430b19051e2e485c707b60f8446488d70b4a1ab2074c313092a00cc0c680e9113e2eac5b340e9806606341898049040612545b388bc806700cc44d40e58b92171c2d680c081c717242e387a6806700a401987bc818312c42c140538b362a7a019c147006603043158a5101d20acc0a380c10a521a34029831301d218c456b804701c6125c2e580e5097e14b40b9808f03361f820b9c147018214a434680530626125c25f852d159e163c02380330d4a18c456b80e30b8e05cc0e285870956097c01a87dc838b172c3f2819b838a1eb20b9c5cb0b8e148c1b6893881d300cc0a380c10c622b5c294868d00a60c4c0b9804701c603a434587e1077600d2074c147084a106c20984210396066c074803503dd066e2c781ad05e2051c019819b0b8e097c0b183bb0b0e11bc2c884b709f21ed448440e981d2074427c846f006a1f820e8c0350fa5072e0a38acf098611bc29a891701d224120b9c48d0b92085c2b38209079e08544914053818214a4346863115ae18ac5288147092e00cc2e4817300a60b4416b848d0396085c2b38561079e163c10a88fb03a20c94545421589c620da0e5c1ad091a172c212828f0836104c0e5846f042a23bc48b83250a6a20a426185951281014e02982d18566039402382d10332234c2cd88c885a3125c01084bd064e0c7c29881d08567172410b848b0ace0ee446d80a588e20c7c5864053871217240298215042e15842c780a509860bfc55b4053892e172402982170ac2163c05284bc80a7125c5878ab711de238c17f805282e70304294868d0c622b5c0a38497006608240b9848d035a0acc07481ca8567011c237821511de0c94071832b162a1f820e5c1cb064a2f220e5c5cb084a0a3c20d841311be241441484ad121224042c88531097905ce0198209018214a4346863115ae051c072817303960c9418f88c48397125c25f81cb0a6a23120e5c047167d05ce0198209018214a4346863115ae18ac5288047028e) (ReplayFast.packedGroup 6 0x96189800110ea012400e8ad88047252400280230326008447b889b00aa0014000887508e6172c146827d00521a9449e802711b6014c48680cb0fd2071c31c8bd90a720d7c30e82730049009e02c800110ea11cc25c8aad128a03a404786290d1e03545378027106d00a601081788047252401088f707c22172010c5cb0b92008c0108931094e0822010c0230066248c0108949000a000443a84b908e6124c014802b106e009c537868f007a243419287bd155a03a429a84bc807b001401989230046000443a8473005620dc0138a6f0d1e00844a4836b0926000443a84730972172c3e280e9097a14b45b6402b804600cc01e89228053000443a8473004600cc491802112920014015885d0052009c41b803d890a0f9a014c61d14de14a43478adf011e226c4a284890051009e0008875004e17240b08077040225142d88aca805700cc491802300422524002800110ea0bec22f8b3d07ce251441b808f14e601da011c033124600844a4800511b6010c02087bd00460114498802b14d62172015c03d0926000443a8479005617e456b8a5114de1a4c0e88161011e13041dc8201128a163c27f4045894e16cc61d402380821ef4021800110ea236c23c802b0066248c0118931165a217402280730bf2294416d835f0066248c00285b3094e172c23d84e1032a0664280852d113624f40dd8636804701043de890d0086000443a88db08f200ac0d680228083010c46d8041126201344868053800221d41018176809b000443a8b4d019624f45c187e88087236c0008875008624c418f83170f7a24345a6893d01961fa412684b5113614c40e7854e8087236c0198923000a129c2d980410f7a0c6461d890c8083067c0024033804225240208033004225240218b991261010e000887511b611e401580050b92124c2ca831b00a62d2454f8945106e1a3c10c8a5103a20ee441540338066129c4988043064e0c840ba87bc8087008401984b5094e015c033800110ea24c4239889b1292311c026868f0d1a1ef453785290085015e4a4804187ba2172019c0211292000443a8033126211cc0208c470d1a14a402b885d15be008a02bc021129200cc498800110ea11cc0208c470d1a14a43478a6f00ce010c3de804d11361214014404d800221d44a4893108e6311c3478a6f003a0584100869315ae1a34294849307d6001402384e302f620dc11484310076140c52f85b5029a09c2021c005000221d40c9889b164e2ee440b80bd0fd101060198931064e0c843de833f121900ce2e585c9041100860028251004224c402185c70b920302010c4b1004209343de402196a6217400280e51246000443a801d008a0c9c03a85f70a5200842c7814701c6226c114881280430014072892316a621740008875003a0c9c022807515ae1a4c239802100472b9444d40058046001400081a8804700cc02088bd000221d400287bd04fa0a24026892300ae252402d8945044216e4103853f0f1a1a6c01183111136236c47b847f0051016e02b8949009a248c23e82f907b223da02bc5cb0b92129424f404d806601344a485a9022101362e58289084221ac45e82170066010400280010b96172413e8289046e08843c68787045a08bc44d885d09520bec23588f708fe0312020c8bd0b1e010408889490b2616644a28237124501062c788bd0002172413e85c7051224c40e5859d0556248c4a285850f72117c1024033800a1ef401989310082013447b8029000221d445e801d045207bc24189448067010402688f7005212d401988bd000221d400287bd003a0a14144847d08fe251446d8b930c4a1974206892316260bec124404d8082172c2e4804d126212a424f404d8082000443a80050f7a172414285c70512013412481070b1e1ab2026c00110ea00143de804104860aac0834041845222f40008875000a1ef400e82850b8e0a2444d8247048a2d4c02b4033917a000443a80050f7a007414285c7051200cc1148041009a226c122806700af23dc57d862b0c6229bc56b8b930a7625144918b2102e61f7c498404d830600ca020c2850512091c032824880670014019806900ca23dc42e807100d223dc3de800110ea172c2e485c7096611ac2c2847b0b1e041c498403380822524026803311ed01360208949113622f42e585c70942013431884151632072442e805f102e074c0f9893c809b226c2508041129222f40008875000a1ef400e85c90b8e2b5c32e853b124601344a28b930c3a14a420a8b1910ba017c40b858d03a612ac49e404d8b8e16943dc8af102220ee446d80a51261010645e800110ea00143de801d1136010433c8078800b22f414682850512013402b805b00ba016440b81db113623dc42e8245039a08ac002807187c22522026c8bd050a0a240268071042e026c16a85a9032e091a16ac8bd009a01c410b809b032e172414285c70512091c2528582846f00042e4827d051208da10bc00110ea17241008207128a16bc3f3409b80e20134000827d0b920a2404d8217046f11f419487e6842f04444a488bd000209f414489450442065c44d8593045a1e1a088c5c90b8e1d9a04dc071009a172c144842110d501c60268001117a172413e85c7051224c40888a7d11ee05cc04d82170b1e16940388221121a14d418585650f16226c2f6858c842f22f4026811102e6)) (q (ReplayFast.packedGroup 6 0x1c7c37581e50df90e3e27982a30c7a17142744233886a21820ffc52b0de507762b7823283af06bc0bf81d703fe025a0e0c9ef14220c744b94141805612b457281de80e31cfc0ab83b90e421cfc0e08743067e0f34399874300e20abc0ba8217015205020e0c3cd0e861ccc038872102aa1b1c38a8733071e07043a3825503b9070616581390e2a110c5ff85dd022a147c0ad810b03ba26e423d8251074e033c3958b43038101c603886fe878707a437143b98e960ee43a187210e7e07a437683c3079b054436e43c383ce1d5437f43b985de054439f42ef8dba09be3a587650e29078e268826d02d21a9a097c7b3082e15ec13285d50ac6146428a83cf025e07ec2a581e305de09bc042840081eb03d405f8c02874b098c3cf43878af6158c30182610a2a14640fd840105dd0ade30c86b7056d0b0e16682150239084e16681250b8e06bc07880b51472047410981da854302d40ba427d89e604a2118c51d09d107be2e382cb01e206bc15183c717d602c40018097188619620ddc38d04f906660d782a10586171c28e81990f46176c0dd823101d102de133817d02f602dc0af81ef0ff508ee0be823b10590e0e03e80d085df136c2de422b84561c9209bc1b504f210f409b82ef0166296a1b6c5090da50dae0b381a886d30214068434783d21b2a19fc1e90dd90cde12887f10dc10ca60f4824d0e210bee37483710d850b7628d87c881e7146c16e40e5835e0392076c0f301da0be605880b30029093e0be824f02bd08ae133817d010a1ffa02ac2c502460a9c0d7809f04560152177c2c503be303c0c38a5a8483090410780e485c709845c241c1835229c40e0416d8aba03dc0b642dd899214f210dc67b0149077615a81dc841f086c107402987da00a2142c293050901a61628068807b0b1401e4059855e016216dc50b0d750b5604f80f4841310b4104427d857209f2155c1e50dd904f6054810502790a3623d84e08107020c171834e85172c8c0d34273866a0cdc4314127834e09cc0d040d7824e035a144c487038d0a1614d875285070c9c18d896084fb02b441c4107820e28a210cc26d043109ce24084e081d3171c0d780e884bb0abc406424d856219ec34886848493137432b424789ee13bc235420f8002083a122cc05029a115c4f2423f885a1cca0e0c1c108d908f6215842d0e5900861498020847715ac3e381de846f0e6416f83f90699085610a81da846b15d429042338f62142a118c23f0a8a1e82117c29b026100fe171803e845b136c2db422b8b922a12114c3ff0f55087621c839907fe0cca10cc4db150501c628680ad152a29940384217835e20740af8505015201c210ac0db0427019408b420d8b8a0782104c38d0a26162a103c3930a12162a102c4090701080e13487a8819710d415e80cb050621820fec4b105fa2a34031811c825f16dc268812f08d507ee2a885b709a21fdc23541ef836a1f020f6c25d0f51077614b810b00b1074e153845c828329940a041d18cda19fc22441cf890a0bba0e6cbfb06fe1f5a0e5c5e109c1040e08183e483870f7419e4079887201e20cfc10b07ca19c430d85e6826715c415a810b03d903fe0cf866f10dd00e6099803901fd07060e089f7060e28220e0c31f062627aa071ca310d5e038a0ddc15d0af215d45f941ad858a30020cfc40b0ada0f8a0ccc2cb148d064e05a81de831315cc1ab405180a208c20c1c7090dc207943784077886e01da05cc4e50a7902de05c80b7002a1f040fd417b89b600be0d3802f034505e625781d9161505de2bb81fd049101de1fc8076801b0034005811682eb06bc0af417384ae0442021c001008505860928726829b0c5c16e402586d2009209ac213026a03f20a3c293046504fe000820c825f07f42a3411b97ca2a3c437411188361122083c04d0cf503a6165829081cf02fc0e340e5854e122a071c3470fad03560f88234819710d430540c5852e10d409740c187e608e2034c25f00d102f6221828a814b10b41ea409b816a076a047c3a50c81022621b83fb08a901e61cc845480ef0e9422a407588861e42038c38f070d01a60be8a8080bf111c1c98bbb0e5d016e0f08c4b03b501663c4813e80af023451e4053835e014a02aca5900a7076c2a681c6809b28c454a40458866039c1e140438382070c1484041894a1514235403d88ca09840fa846708be0622019c57b059d00ae03182f6805310ac224402789b614f2012c4e701120d72011c023133e0df4502402386f60dfc4cb402184a61faa002c02111ee0bcc0118931000a00940ca889a804b008c49885cb0b92009449e84a3093d00962828171004624c42e5828d0b920a142e381dd039e1e04284876b0ef9008e01088f70046248c2b38025127a008447b80231246001401381471136008447b8025127a008c491830f000221d4239821c804f0c3c24a800110ea11cc2c785a7098225143478a6f00ee0f6c1c1883710ba205c06a823d00be045a012c02111ee008c49180050b92171c012889b095e009c11d858c804f008447b80230ace248a012c56700aa000443a830f08e612ac1b6858f168a08a408d4023800a008c2d6802111ee0db4255893d06f62e2c4864023804223dc01187bd0626000443a8949092a11cc25c8025159e08542c780e90a5a000443a85cb0b92120c3e6855f03760ee41e4849b11b5) (q (ReplayFast.packedGroup 6 0x7241db80e1089219f42f2812d0ea60d5c36441c9873a0fac0928105028a0dcc1a782f103a20fa20d9c09d0819059e03f836a82cb0a1c13c87da82c3080404882c9016a08042158090821f0e7426f80850c5a077204ac6e108461bba038c1e30e45013e2c3806700e1004e0278201012202d40a780130416052c0168094815f0b2409281af071d02562c38067047e02540868a20812b161c22383eb080e11241d48685143617cc1c6809680e3111c20182111441019e38b80710e91004e1008091016a004c016c02d0129004e02783a3040202440a580b50416111c2c38067109a043c0098407019602ba033c587088e100c108875d134224744908a131442112433d80af08360de417e864900ce0f7c4dd410f873603cc30640978d821cc4386850b0e35014e143838516e5013e1008091016a052c100809104060b24027811d029210d404a8587021e2154426816102ca09540d782a309d2014c2fe809682cb103c16484310849058622383e0821f111c20182110585025612f87fa809f0804048802d009e2a645e382130a3e18ec27d408787861c6a027c04f04020244164802d042a021c04a810d12460584230410d87ea1d1a04ac201012200b42c3884d059208541018125088e101c12a81af054613a451b81b303b62ae4210841302fe15741728a7b07ad021e02782010122111c1018431012a021c22682b70e8207a44184087805a161c42682c9080e021416f8435069e0a3c26784d708d5013e10080910592111c101802d042a041420182111246115c0b08bc703fa059c2b5867b0cfa19ac2f28165009e0bec1ea871c809f0d7c4d08a07009e2a6428f892302c204e40e48087015d00b60be815f021e097c08681b5005a005222bc211088e100c491820101220b2410a816108c2080404880950422111c201844d886a02ba1f0c013080e0b0e4dd8a0707c2288212ac23f00be112c33e85e505f608fc3a582070e410256223839d080e025211cc28703ea0b0a0b3c02904720954226402d82ce00b42b0443d8302133c0d34215850e085221ac0b505922cbc0c981db148228fc2568b72884b0b7c2124095816a0b2409c81c9073a032c1478094886302d41648125035e0a8c27480a30c7a014a215c28f0f9910961ce841906ee032414788d9069d033e0d782a3188502be4d08a0706fa284a04ac35f073a004c4d08a07009e021e06680cf131a25e40438019015e18143008095037e1eb44e641fd80ce07f220dc37f06fa28742568a06882b12dc4ce440d836a2d021dfc46308be16320b1c38b0db9024604883bf02c51026224886d0e820e04398416382c60bbc134809182c61bfc39083e7088e02440ac81e505aa1bb2048c85f01210f9e0b186dc81231cec215809087cb0b540ac43e38e121d9439143dd8da2179c38443d98e6e0f560f486e4879b1c343b28734879719941b8429f8a7a131c3064269853e09a20ddc42d03750a2e145853c871714ac3a54259885e1b1a084c42b0e750246056855680970f2c0ac4009852e10bc1578381072a19ec33e8685107628c42f285f3144a179c11982d30096042412c808701220022134c2690f0507f60fe8b6b0c290e160b4884e85f70bec39742b787ea1c7a127c3f5049d058e0b182ab829e1c820dcc4250371078e211870882c71c1c37f816303c509561c9875a82c7058c0a586c682c70ab4217829707ea0444224825104aa19f42f28a2701c20aac151871502c62dd2104c1e509ea1bb20f1c20903c60a0a13ec6c303d21af20f1c1e304fa1d1a0f1c3d90ea204a40f18bc6853b043442a42098e960aac14e82090e650a7627a828383ce1d0a127c56d03d506b62b980fa81b70a54376402f82fa0b14133857b0afe20b45fe81ad104a148405880b301b613540178014849315ec2b185b70a2a14642a8421f8a1e14443444081810207fe0ff8283038107fe18a8321064625920fcc97310420c3c4b4408190d225c203ec08100fa00520d1c4ab08d503e600580f882f702c4607416f82fa099c26d817b02de068a0eec085073a03420ebca41093906c60db8a4882830b1412740e3850e07e402d40098c8e0022049c257106501c62b98712808b01140ab873e809b15b43a340458e7e01c4049804d0e42011407140d5856e179a022c1550d8e054436e80750e960eac27984db004e02e402285c50e2a03540d782a3147a075c34340e380ea05440aa874b0dba1d543a587470d8e077438a404d8e66013439040c583fe1c8a026c73f00e2024c0628155075601341e684ed09e6009c36380450e2a038c06ac70704a60352022c4db04ce15f42de85b707d60fec2a4873b0762011438386870aa62ae2071c4db04da1a1c3af85d0818b01341e681550dfe1d1c36383bb0e0e0a8c0b1814104a2095438a81f5043e038407180c48283123432686af0ec502ee2c082ce809b1d2c1e681550d8e1bfc026813908861bfc1aa8a95015a184c30b85e50be202ec395838b05e60e1205dc1550d8e0eac042807701a21cec3f68707147a09240d880ba809b0234026823281271cfc03883d50e661c8404986ec8197050417a409382aa0f740a882b10d8e1b741b88093053a032c30482510fe21c521eec0750e950f6e22c86e481c7038c30443d983ca1baa026c04d0c110f5639083cf8dda079437f43b98da21b2c0f286cc874f) (ReplayFast.packedGroup 6 0x1b5436c86df0da21b3c1ca82b1035900b60268007040202440d7800d0eb2112c33d867d0d0a28c42f285f307ba025c01685e70d7e015c119404d800e080404882a3035e034c16087a9009a13cc0f7858700ce013c4a3884d027e039c02d404d800e0804048815304b2003403480130097017c038844a807b1b7c0c486ce80131afc0048710805b1b6c16d86ce8027171c16580f10546004c00180e880270a8c0d780a3007a033c144802d0029001e009800d04020244223804b009a001c1f5810d01a61e4420b827b02b1001e00380130096013411f820101220034224808b0cfa179428e80f5013101363a58007009601340348363001a1b7413081f50402024416286b1013b182404cc7330dda0dc43634069801a0bba026c10d000e003411f804c8097004c003800d088e08f40258069070e217c045c44900e319ec518808b0db901a6003801304020244025851d047a0034108806900e2026439085570152300a04cc00d000e01a411e8211089219ec518808b8bce1c52038c211013101a611e8211088e100c36a86d707620d5448e89210bd5012e3a5804b000e08f442f820101220034224867b0d5e1b7415e8845067a04142b582e304dd012e00682110115001e009800704020244034804b0026001c04e855b07d6003436e826f07e60984038872a813b217c025407189b20b642dd406b87da1b5a025c007088e0034100809101a6012c00982010122001c034800702120804048800d01a6112433d86dd0e9601ac36e86ed0e421d2c38a8295049a1122003c10d088e001c006804b04d2111c003800d009601c4053809d0e8d029e10080910bde1d2a04ec09d02a6096204ec71517ba1d2a003c7470212004c1008091001a022c22486dd01321c842ab80a90d0a17cc28e8c03000d0266006826901170424026c6dd0e960af402681ea800f1c5406d800680fb00340ac40698596147434083a3053d004e009806880e3003436e406b858a07d4261401384020244069801300d31c84032c33f0e85004e009823f001a102436e867b1462179c38a820103da0242029c2af056a1c22009c201012200f40068447002607b40ac82a501420f0407580b300ca061c05981df00d2097c03d84ab024d004e223800d022a0804048803d00a6056415283c101d602cc05080650166004a032c39d0705014e1008203012100fe01e807d073a0344059803f002900f60da80b106b60264045402d8166038a009c0cb00d500360068201012202d410980af09d20b24007c1af01b90036009826d0402024405a800d002600b404e823f04020244105855b0592003c0fa803d053a1f4402982e302ee052417e856b0832019400a81b502f6022c28285c5019a03240db819309a22194224838d07e61c92032c16d02ca0832029c00f03ea080404887d1002600b4006829d007a156c1648053002a06d40bd81db0a2e090c0fd405382da05940ed81e10486031a007c09d005a0034009814b04020244069820b0ab60b2411384db001e052420b840f00a608641e883bf05d60ea404287ff165e0d42029c23f0ab60fac1fe8449030a19ec33e80e10d5e17940388a270d8d003e1008091005a0b7400984db001a156c113809d029608fc10582c9001e085402980a703b6078403285050a2e045c07782250d72063c23580d10fe60e242b58192818f21342e2409d802609b401682010122004c006855b044e02d408780050196027442a814300d701ec0bf806a813b02d416e84db016e156c164821500a6076c0328117076a03bc1d18125044a063c068814506cd014e2ad827900a6088c3f980c70d2e069a016c461002609b410080910026003405a855b059203dc0b0802d023a08e454c86810a420e1435c866914f500b6164855b016a03dc0b0802d050e07dc10a81db029205fc20c8015013a022a016c2c90ab602d407b8161005a03bc112822304f2076c0f0819102cd00b605a802d0cd2050a016c2c9024a1f0c1118221041e06d400a807b0059058605a81f5053a1f440a1c1b3002903de21d82e701ee05b40b283d70766016a016c35902c2148a006c201012200b4009820b001a05a424e85050a36050c11f826d045a15ac0db814b039106de0db819283931d5c42f8448836f19ec35785cf071a1cd20c9c44b0cf61abc2e7874a82d300341008091005a02bc009826d016a0b740a1868302d206dc280402d8402024401682c9035e02d4274821301bb1f8c0ed402d8402024405a82c90326076c24e800d005a05fc0a7814b024a111c22082550b8e111408e851f001e045c1ae80dc8327080404881b7001a004c223826d03261a0c0b484fc832709b405a802d0ab2154c5b98181099a07240b08193010a2dbc20085bc839315e45e3416796de16da0b0c181099a069a006c01304020244223800d016a136c13682dd021e10042df81438ab2154c5b985c50939043e13684db010a069c328810e825b0c34501400d825a080404880b5023a0b240098681153214843a8800d02962a6c35c412d84020244009812d03ea206c0a1802c825b004c1368201012210c40a582010122004c223812d09be133420081610b7216340b381910d06075a0b3ca41032504b61008091088e080c05a80130eba0b240b3842b0b7e16dc1f584010ad602140ee843d0352069c04680990b1a00040bf80150a86)))) (q (q (ReplayFast.packedGroup 6 0x4a010c001043a0112009c2cb1789003611a8bfe801310e419840078102025c00381c1063227ca003c32506dd0006000804b085e1d0c004874b075a081c15586dc80031b1c01086dd0096013421f805700120004003826f00aa0192003c1530e4100060258039009a10fc003815300ae0024084872104de0b14000811900260f62000c0e500020032009c0570052004c33d405780421b7437f852b00731d2c004c007001100be0d782cb016a076c08e8243178d00263838021005e012c004400d854e00e40e94009801a0a4c02b814b0dba1d0c0048058801b00343904039835e035c01c405583a603b402a405780ae052c00687210e8e1b7412e86530c96012c02d8be480af0084017cb71001b00bc1c9800c805f012c3a1400d80ae00340a786dd02a60964225867b1462179c0178714801b012c006805b87261d0a006c057029e054c02d827704f21b7412c800d0e2a098c0af813d05d1016e02b814f001a0e9438a4057829e054c12c804b0e861bfc08386dc809f15e43d2402180d6052c025804f00ae09643a18a290d0a17cc155802100b3079c38a802f0dfd015e15586c70e8e096443686850be60a6c0258743014e00840f486ff0e2a0a84376404f8296053c02587210e861d2c12c82068097001c383804b009a013c02b814f00b2057427584f10b021c54006c6dd001a1d1a02bc04b009e01340a98007088e1b1c37f811f00ae13d4376814f0dba04bc54a82b9022a1c54309810b03e2216c0d540578096054c12c874710da19ec5188a9500e1013e025804f058201340a9825907461d2c3638087029e1b74137805704ca0afc3f6822f0d6a1fc413c873b011a038433d807d0182016a043c04b02a609643a3824f057a01c60a786dc809f012c37f814f02c5012e00387070e420134027804b00b2082437f4069818a1b42025c04f0096013402f80070dba09bc27a816e80bf1b741c586fe80b70fac3ea872a809f1c84025804f00be1bfc28e804d00b6028414987470dba0fd4006825701260abc38a81110152042409b83c680bf012c14987470dba02b4049405b8d8e1d1c36e82af013d013e025805b0e3e1c8c15b86d10ada0af408d8be303d60df407f404b809e082c027805f0e421d2c02580b70e29017e390805b8e960eec3a3404f8e420f3c27a804d8e660134048804f00b601a402f844b0cf628c42f38153012a175438a406980b6054c026804f0e8e003438a87430122102433d866300d2085c04a404f8e66013c02d80870332054c026821b1462179c038804f010e147402d80070122013409c8447025e11dc04583f30e1501c637686c70e8e0fd403840958d8e1bb41028742809f016c0a9805b014a01343a58095015e0274160809102721a540278279057e022a057c5d504dd0256048874b057a093c3a3405b8e42016c035c0070e0d016e026829300121c54026829301220abc0358747010e00bc02d40878e6601a602681bb0dfd016e3a5872100b6001c0268091010e1c0c1e6829307761cc4034867b08920fcc1154069809e1fc4128806880271d94027806900260cda043c04d071a10b415e85c1024202ba02dc04d012a0134062804d010e013402d852b012201342e08121016202be22580fb06aa19ec3248a3107be289204ac73503761c02043c52b0ded013636e814f0dba052c2238159000e013405787070e4202cc04a80c7010e1cba063c27d018e081437640c78eb20bec2f2864f0cfa008420487510e210256059827d016a02541e1872e812b1d6404a840907021d1417d804b0c121c44357823a812b19ec33e86af0bca0dc437780cd04760252059c0b5059206bc0ed8171001e0474082814702ea1c52007c4e9059202d400740af809a1c8414186fe809b001c05987070416032c05a8721015e031c3a5804d0dd9033637783bb0dd502be36480af0096141460186be819713a411885050e421d64063858b0e9502be3ac86c9015e162a059c75907ce0a1439080a50dfe02cc22580c7871a1cca059c6850be602cc05380210d8a1d4435f40b38cfa17943f686850be60ab401082d3101a094439d87150e8e136c12440a58166029439940b38cf61abc37f82bb0e9502c61c686f6815f0e3436040a7855a01aa04fc29b085e01aa049c2af012501f6217807c81330fc427c409787d607fa02fc05f0089016e157805a812308fc0224039807203f203ec69516f101c621683ca80d70fd40b940698562044202dc2bd05721dda02cc3a30a3a05742ba829e80af18242f2805710cd0136217811f089619f434285e50be6289c026886080af28c435781cc809f28c435781c30fb100261298008809b0a642e082b1037a0aca025c4231456008201ec427037100361fa800c805b000c0894013855e0a5422481110026149c33d4013852a0ca4224400d856a042c099840b108900260858058800f001c1008091001a111c00481ed02b20b140d7812304810026003820101220034026800909ea07bc11f804f05aa09bc368806b007900260038201012200340048013047e012a004c02d0b1e01340038201012206bc006805700b60022027c447009a01f2016c007040202440d7804f0026017c016805b813e28f2027c04d088e001c00683e5009d015e0038201012206bc0518a3c80131d6402b83cd07c600240858765065e0e543a240578eb2) (ReplayFast.packedGroup 6 0xa41d08a14802b0054017c04502aa1b1a00ac04502ae01c436e874b00d201c400a812b057a14b401a836d17d228bc08286b7015218641ee82c5028205f401740358e9e14241b68a2f03d2174c08280a904a21fec3b286e0802b1d2c0348029014606bc3908509145e0a5c2e980a902ea28f438a82530e0d004e0228029002a00241d08085000e004c0d3825100f2110c3a5804502a2055c0aa802907420dd406880a9145e1b4435d8509052e174a00ac04502a2055c009800907d60ffc1fc8039010a06940d3803504be195c0338014806b01140ab874b02a200a41d0803501a202a451786d70da2026436d4039808a113c1ff8157002600242968085034e0694243804100f600e2020c045058e139405d4039834a1ebc3d684690bb1004e01c801302fa01a2009c045002600e4227852d058e12bc0be8b0a807301140098b2f07f20ffc1f5800900520e8401f8151010a020c03282e1008a00a41d08b2f0012019421c852d06ea0d9400180d102f20184021839f031600e40204043808a12cc0c0849700d1010602280330052062c123801517fe019a01fc44f0089004e0428045001200a41d08b2f00990026022803f00260024014852d00f2110c07a403f808a004c0048029074200fc020804301920dd41a64043808a0e8407580d0808301140098029007e030c07680a9001201c426f804108861d2c28487cb143a1b5c1f886da80830114004807c807f03dc253801d96662cbc0ef40138a5a004c07b801d0b9a03d2009c01301ee14b4284801d808a1d2c000844301c5004e022800900520e844388a1d142e02bc5054009808a03dc01483a10012004c5ff874b0a12034c50b4013808a0d0419a83f907fe0d24004802901ee0e841af8bff0e96004c0c8803f0a1227e450589cf00921074559801c807f25f42998974802701145ff874b0a1201140ef80bf015200cc5ff874b00e21f2c07386d7035e28f40624009808a14b401480f700e20e84251819b00120a34339834907f203d4165851f01f2034455381d503b211ec00985210176010408a8291007e010c3d7403f834204d41db803e81f3011401480a301ee14b42518071001203d428f828d002601142b5803307f20fac00a84d70b010026022800901e903de02281570dfe079c39040e38596038a07ac4a314c501a6022815702a21bfc0f3806881e30554022405d80ba2daa077c453008903b611b80448103032c057809312bd013e040804e81d70e6421c834506921154064841914a503a632d866700b1037e05c80de81c711ec0e540dd8ef61d1a062c0330e421d1c04cc0990e0d007600e8072814f029c4f68961016e2792053c0c501ba029c4fe40c592d202844b840558a7a0154032408b93e225d406d8a148113285c4be8a23016621c450540818102027c0598966810325bc06789ea80a7134c2f1404f93e225d40538a00809710cc39d403382ae0112006c1330e1100063a58001008a00260148009006613dc006403380520e8400480130ad600a403a8443006610e4199808907d6012c0ab8015802a1c24368845b0e39012e38886d908b61cda00ac34700a607a41ed86e08013002400a803302ae060c2218029074202240ab821d00961bcc38e80ad0189012e014843907420ccc1f584430112087402586f90122038a025c0ad03ca031437240158012055c1dc4009888600a40aa83a1011200cc08a821d014613bc27b815b092e2f1413f82750502071c5d78009083e0d6c040816b00ca28f4045801480031d2c0a88029059a00040258129009e118c30640e7868e1b42072c0bb0a2a0b1a03fc1a703522b9403f40e38762067a070c39b0051002e00582ec818b03141d8810b0122040c09d40df8b7e16f406f853c811f023c1ff822909ca037c23a40238122008a06fc5410345008e01189fc80e70bfc039405985fe016206ec31d0e55036e18f872a81af0c6c39540d387221caa067c3190e55033618b872a81970c8c39540c787ee1caa062c3ef0e550306189872a816f0c4439540b5861e1caa059c30d0e5502c6185872a815f0c2439540a7860e1caa052c3050e550286181872a813f0c04395409d864a1caa04dc3210e55025e25d872a801f0c5c007409596b221c40034011802203e2049c3150e5501fe5d7806480f7195c138401580fe01ec00a4007800e0d4c395409185e61caa026c3510099022e07e80de809b0134395408782262c1a038c151008901961a780870e55009e1d5802680c7104443e405b874600a202bc3a906d101560318b6a809b022c0498091012a25aa017c1db0362077a007c36116362d6c02c40018002053c02d400180ca0004017852d001d00be05a802f00ca01340388000809b00bc026806500ae015405a811d020a0b240a38171000206bc04d406583d2015a017c057005e019202bc14f00ad0256049830b12ed024e045809106420c244b64091864a0c8c096408b83f22084193831113fd00261d08008810f021c122814d08e1021e122808706320c044b6408792ca0c344f4408185ea2d0c256849680fb00a4035c43900d5016e02b81e700b501c608e82cd0b8e049410a8a3680d70e8422a406583d2000600086e680b7000437d405980020e5a02bc0010f2d01560008704809b0004387404b80021cf2022c0010e7d00e656282f880530004022400d801a)) (q (ReplayFast.packedGroup 6 0x2416f804301e2016c002801f0022302a006c04b02610026002800910e20032004c00900b6022c0538096801b001403f8009801a002402d80050045003600a825b001d002e3578bf0801300040148009008200541e484cb0d4200fc23f839f0019002600c8014800b021402d8b59000a002416b809f004d00265ac800b16b20b44002c05b001200144f8400980b62d6450080a5142a06744e580c91316004c50080a5142a06fc00b819713ad001602d890b000a0022009c0c31339001e00080070a79003e0078b5900b6004c007801b004f280401c80010186266c29b837f1415006e02d8013001e01ac06180010a6e00b420a4013801e0714005c091000a23d4004c015001600c400483c5007e021a007c01501de004c00784b905ea008a00cc00b0809003e00984b900460054007848f095a12d425880990036036c04e89f1142e275c50d8019143201443a5846f0a7e164431580270a0e1a2200dc4b9004612c425a84ad12ea25f44ad8981019a14bc4b3801912fe11bc2c880268033002c57c4013802625ec4ba801500160064146809112de15a44a6837f0a6e25f200cc9750946129c4be837b12dd004e0098a1510e202445004013802a006400d800b009e004c25380cf0ad226541bf853713f1006e00a800f000202cc35088711352006c29b8a0b15b62c544ea8989032206544e4806f13ba06fc2fc8a6f09890066011802b16aa268c1bf8088801f003c02d89b8801f00a400c800f012226da007c00f003221c2007c019001e26d41c489bd013a02c404d8955136e26ec5568a7d00162d3401e89c1138626fc2378591093214fc29784bd0a7a1a3c10f879c8033003c4da801912aa07144db837d0186263a00cc35f001e26d416f803b00f201144de8035071201b40268b2f1362011c0248983003201cc2fb85fb0a52199c08080590a1a14b405589be8093003c01b89b4808b003c4da832d136e00ec03c803506f602844df400f801e011400782d70712033c049833912a9001e003805d0695007e021806307a5003e0078049003d003e4de800f1305012629a89bc803f03241c48095137a2554014801f06be03a4551400f8a6a003a01dc341137a0cac4db802906be0cec4dc834312aa012401d89a5003601cc2fd86670a6a016201dc0430076073c021803b007e216442e811301e2036201ec03514fa2d342ec402d813e0dec1be8992801b1834006802d07ad00ce264860c804b0d340404013894e0a32006c00b07661012004c4050029000e26e800d00660084033800300d209c4032400381c214f428c80b9000600d4078800d006601d42eb8029001213c427a860d15560aa42a2803c801b01c40338033006a01dc03a802101c21374042853d00a60194006807b14aa2c8c02b400d80ce021402984dd01c2000c01a83eb006601d42e38021002600a41d38025001a044a012c00300aa0094214800d875e1b741e7800c80cb021426e803500ee01d407082730516015e032803700ad014e01a80bb04be014a02ac05501a1019e04180288043008403382670146120c047406780e21d2c23b85050e2a035436e406180661c8201cca01141203344f54027892612f45578050801703bc03385b300720184013826b015a28544ba80db001627c2056c0a70016025a053c0cf019a25ea04bc967013a27da013c067007203bc2d9802680cf03bc04b8039014e018403340a784d600e4013c02700d502564dc80cd1379009e0308027012e03bc04a8039004502862518b04812f136c000409580c200e40054093812626da03ec04300f901ae0358095013e0334504406b93e201ac50a40238142008c04b80b312f5028650a8a01018225d204bc0b1004502564f889eb016227da03fc05b009d01ae0528a0080cf016c03f404589ba0002005c2f705ea117c0054027868600c45f64023941202744b740158052005402d806b008a121401a80c300e22d6401180010a7a02e404a80df00ce14143a58027020a1b4c36e406780ce161c05a40278ff607cc01340958046016c02280010a7a141427a80350e9603c401982510e421d3c2e940278ff60634125402380d6008c2518015077a14dc02d8009012e298a011c06b002a0ef400080c301061d2c0cb81df004e01c419c8023018e1bf436d8513015a02444cc402380d6030c19c805b0045009e013800080d7005402d806b162a0342035c02b00b601ac04a80cb016e280204ac96f015e25d2035c9790056281c059805b1425005600a805b01920204438806a802b016c00a802880d7016c04a806a80b7016c0004093936a027c4dc406b812601aa00ac00906ee106400a4081814e020405380a112c6027c4b540b59442286c0578a0e8143029c05980cf13cd024e049809b0169024e05080af012627a2050c9ef014227fa05ac06b016a035c4f2406b80d627b44f380b113e501ae03589fd014a2842035c09f019a280a022c06b008902ee0728044811f023c022407980f20112013c0270089018e03180448043008402240a38452011204cc4970089025e199804480ef01dc022407580ea0112041c0bd008901f6440804480d30b3c022406187f60112021c3f90089010621b804480730ffc02240358886011200ac4550089004e2288044801310e402240018e86004c06980130012025c00a85cd00021d1a004c0450012) (q (ReplayFast.packedGroup 2 0x16000800900421d2c038805b000a1b74003804300160234009400b801200040108297001a18240058746800f01c4000805b00121b7400280210e96003c0088007006e004e06880a901b9001e000800900b603cc0028007004a14dc00e401180e2017a007c0010012016c16f800f00fa001c2aa8032801f) (ReplayFast.packedGroup 0 0x148061005e002400280030001))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20946 : (runProg 6 (evenMask 217) (s20946,get4 s20946 0) p20946).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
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
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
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
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6025 := (m.poolC false [3, 63] [12] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [60] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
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
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6291 := (m.poolC false [10, 63] [60] 0 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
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
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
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
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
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
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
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
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h12 h20 h24 h39 h62 h64 h72 h76 h80 h88 h103 h107 h118 h126 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have u17 := (R (R (R (R Z4113 u12 12) u62 62) u76 76) u126 126)
  have u81 := (R (R (R (R Z4114 u12 12) u62 62) u76 76) u126 126)
  have u33 := (R (R (R (R Z4115 u12 12) u62 62) u76 76) u126 126)
  have u97 := (R (R (R (R Z4116 u12 12) u62 62) u76 76) u126 126)
  have u84 := (R (R (R (R (R Z4950 u12 12) u20 20) u62 62) u76 76) u126 126)
  have u43 := (R (R (R (R (R Z5045 u12 12) u62 62) u76 76) u107 107) u126 126)
  have u47 := (R u45 (R u43 (R u39 Z2393 39) 43) 45)
  have good : Claims4 f s20946 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z6136,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1307,(R (R Z7775 u64 64) u128 128),Z1307,Z1307⟩,(R (R Z2290 u76 76) u107 107),Z3373⟩,⟨⟨(R u72 Z180 72),Z6418,(R u72 Z180 72),(R u72 Z180 72)⟩,(R u93 Z1490 93),(R u113 Z2552 113),Z3762⟩,⟨⟨Z510,Z6616,Z510,Z510⟩,Z1819,(R (R u118 Z2785 118) u126 126),(R (R Z4978 u12 12) u76 76)⟩,⟨⟨(R u84 Z969 84),(R (R Z6883 u64 64) u128 128),(R u84 Z969 84),(R u84 Z969 84)⟩,(R u39 Z1990 39),Z3043,Z5550⟩⟩,⟨⟨⟨(R u1 Z40 1),Z6194,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1355,(R (R Z7832 u64 64) u128 128),Z1355,Z1355⟩,(R u109 Z2323 109),Z3491⟩,⟨⟨(R u72 Z288 72),Z6498,(R u72 Z288 72),(R u72 Z288 72)⟩,(R u93 Z1528 93),(R u49 Z2591 49),Z3849⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z6651 u64 64) u128 128),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,Z1835,Z2831,(R (R (R (R Z5010 u12 12) u62 62) u76 76) u126 126)⟩,⟨⟨(R (R u84 Z1036 84) u88 88),(R (R Z7157 u64 64) u128 128),(R (R u84 Z1036 84) u88 88),(R (R u84 Z1036 84) u88 88)⟩,(R u72 Z2071 72),(R Z3075 u64 64),Z5939⟩⟩,⟨⟨⟨Z88,Z6254,Z88,Z88⟩,Z1404,(R Z2381 u126 126),Z3575⟩,⟨⟨(R u72 Z383 72),Z6536,(R u72 Z383 72),(R u72 Z383 72)⟩,(R u93 Z1581 93),(R Z2652 u20 20),(R (R Z4912 u12 12) u76 76)⟩,⟨⟨(R (R Z748 u16 16) u47 47),Z6704,(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,Z1858,(R u113 Z2921 113),(R (R Z5051 u12 12) u76 76)⟩,⟨⟨(R u118 Z1128 118),(R (R Z7396 u64 64) u128 128),(R u118 Z1128 118),(R u118 Z1128 118)⟩,Z2156,(R u45 (R u29 Z3121 29) 45),Z6034⟩⟩,⟨⟨⟨(R u65 Z126 65),Z6358,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1443,(R u113 Z2507 113),Z3675⟩,⟨⟨Z459,Z6574,Z459,Z459⟩,Z1750,Z2675,(R (R Z4954 u12 12) u76 76)⟩,⟨⟨(R (R Z907 u17 17) u20 20),Z6840,(R (R Z907 u17 17) u20 20),(R (R Z907 u17 17) u20 20)⟩,Z1937,(R Z2994 u126 126),Z5421⟩,⟨⟨(R Z1198 u88 88),(R (R Z7717 u64 64) u128 128),(R Z1198 u88 88),(R Z1198 u88 88)⟩,(R u43 Z2209 43),Z3263,Z6092⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z6146,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z1323,(R (R Z7786 u64 64) u128 128),Z1323,Z1323⟩,(R Z2294 u76 76),Z3451⟩,⟨⟨(R u65 Z227 65),Z6426,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u93 Z1495 93),(R u113 Z2556 113),Z3767⟩,⟨⟨(R u43 Z525 43),Z6624,(R u43 Z525 43),(R u43 Z525 43)⟩,Z1823,(R u39 Z2795 39),(R (R Z4991 u12 12) u76 76)⟩,⟨⟨Z980,(R (R Z7008 u64 64) u128 128),Z980,Z980⟩,Z2030,(R Z3049 u107 107),Z5608⟩⟩,⟨⟨⟨(R u1 Z44 1),Z6202,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1360,(R u109 Z2328 109),Z3498⟩,⟨⟨Z300,Z6508,Z300,Z300⟩,(R Z1552 u126 126),(R u113 Z2605 113),Z3866⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z6662,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,Z1845,(R Z2838 u103 103),(R (R Z5018 u12 12) u76 76)⟩,⟨⟨(R (R u84 Z1041 84) u88 88),(R (R Z7264 u64 64) u128 128),(R (R u84 Z1041 84) u88 88),(R (R u84 Z1041 84) u88 88)⟩,(R u72 Z2075 72),Z3086,Z5978⟩⟩,⟨⟨⟨(R u1 Z92 1),Z6262,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1409,(R (R (R Z2458 u16 16) u47 47) u64 64),Z3591⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z6544,(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,(R u93 Z1593 93),Z2660,(R (R Z4920 u12 12) u76 76)⟩,⟨⟨Z776,(R (R Z6712 u64 64) u128 128),Z776,Z776⟩,Z1864,Z2946,(R (R Z5055 u12 12) u76 76)⟩,⟨⟨Z1148,(R (R Z7538 u64 64) u128 128),Z1148,Z1148⟩,Z2176,(R u109 (R u93 Z3150 93) 109),Z6058⟩⟩,⟨⟨⟨(R u65 Z130 65),Z6374,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u84 Z1450 84),(R u113 Z2515 113),Z3715⟩,⟨⟨(R Z483 u12 12),Z6586,(R Z483 u12 12),(R Z483 u12 12)⟩,(R Z1759 u97 97),(R u118 (R u113 Z2714 113) 118),(R (R Z4962 u12 12) u76 76)⟩,⟨⟨(R u84 Z924 84),Z6848,(R u84 Z924 84),(R u84 Z924 84)⟩,(R u118 Z1960 118),(R Z2998 u126 126),Z5470⟩,⟨⟨(R u24 Z1216 24),Z7735,(R u24 Z1216 24),(R u24 Z1216 24)⟩,(R (R u43 Z2214 43) u47 47),Z3320,(R (R Z6100 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z6158,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1344,Z7797,Z1344,Z1344⟩,(R u109 Z2314 109),Z3460⟩,⟨⟨Z265,Z6438,Z265,Z265⟩,(R u93 Z1499 93),(R u49 Z2576 49),Z3795⟩,⟨⟨(R Z559 u76 76),Z6638,(R Z559 u76 76),(R Z559 u76 76)⟩,Z1827,(R u39 Z2804 39),(R (R Z4998 u12 12) u76 76)⟩,⟨⟨(R u84 Z1019 84),(R (R Z7127 u64 64) u128 128),(R u84 Z1019 84),(R u84 Z1019 84)⟩,(R u39 Z2036 39),Z3054,Z5669⟩⟩,⟨⟨⟨(R u65 Z65 65),Z6222,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1380,(R u45 Z2334 45),Z3505⟩,⟨⟨(R u72 Z329 72),Z6520,(R u72 Z329 72),(R u72 Z329 72)⟩,(R u29 Z1557 29),(R u113 Z2615 113),Z3881⟩,⟨⟨(R Z695 u16 16),(R (R Z6672 u64 64) u128 128),(R Z695 u16 16),(R Z695 u16 16)⟩,Z1849,(R u24 Z2847 24),(R (R Z5026 u12 12) u76 76)⟩,⟨⟨(R u93 Z1076 93),(R (R Z7331 u64 64) u128 128),(R u93 Z1076 93),(R u93 Z1076 93)⟩,(R u45 (R u43 Z2084 43) 45),Z3094,Z6006⟩⟩,⟨⟨⟨(R u1 Z102 1),Z6280,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1413,(R u80 Z2474 80),Z3616⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z6558,(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,(R u24 Z1617 24),Z2665,(R (R Z4926 u12 12) u76 76)⟩,⟨⟨(R u80 (R u72 Z812 72) 80),Z6766,(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,Z1869,Z2975,Z5105⟩,⟨⟨(R u24 Z1158 24),(R (R Z7587 u64 64) u128 128),(R u24 Z1158 24),(R u24 Z1158 24)⟩,Z2183,(R (R Z3234 u47 47) u64 64),Z6070⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),Z6394,(R (R Z163 u8 8) u12 12),(R (R Z163 u8 8) u12 12)⟩,(R Z1462 u76 76),(R u49 Z2525 49),Z3724⟩,⟨⟨Z502,Z6594,Z502,Z502⟩,Z1765,(R u118 Z2772 118),(R (R Z4967 u12 12) u76 76)⟩,⟨⟨Z936,Z6856,Z936,Z936⟩,(R u118 Z1967 118),(R u43 Z3009 43),Z5528⟩,⟨⟨(R u29 Z1255 29),(R (R Z7747 u64 64) u128 128),(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R u43 Z2245 43),Z3335,Z6114⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z6172,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1349,(R (R Z7816 u64 64) u128 128),Z1349,Z1349⟩,(R u109 Z2319 109),Z3465⟩,⟨⟨(R u72 Z277 72),(R (R Z6446 u64 64) u128 128),(R u72 Z277 72),(R u72 Z277 72)⟩,(R u29 Z1505 29),(R u49 Z2586 49),Z3823⟩,⟨⟨(R (R Z563 u76 76) u107 107),Z6646,(R (R Z563 u76 76) u107 107),(R (R Z563 u76 76) u107 107)⟩,Z1831,Z2818,(R (R Z5002 u12 12) u76 76)⟩,⟨⟨(R u84 Z1029 84),Z7141,(R u84 Z1029 84),(R u84 Z1029 84)⟩,Z2067,Z3062,(R (R Z5752 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z6238,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1394,(R u109 Z2357 109),Z3546⟩,⟨⟨Z343,Z6528,Z343,Z343⟩,(R u29 Z1567 29),Z2628,Z3886⟩,⟨⟨Z724,Z6696,Z724,Z724⟩,Z1854,(R u118 Z2869 118),(R (R Z5039 u12 12) u76 76)⟩,⟨⟨(R Z1091 u81 81),(R (R Z7376 u64 64) u128 128),(R Z1091 u81 81),(R Z1091 u81 81)⟩,Z2136,(R Z3101 u128 128),(R (R Z6026 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z6290 u64 64) u128 128),(R u65 Z116 65),(R u65 Z116 65)⟩,(R (R Z1437 u12 12) u20 20),(R u49 Z2496 49),Z3633⟩,⟨⟨(R u65 Z441 65),(R (R Z6566 u64 64) u128 128),(R u65 Z441 65),(R u65 Z441 65)⟩,(R Z1734 u33 33),Z2671,(R (R Z4933 u12 12) u76 76)⟩,⟨⟨(R u80 (R Z826 u76 76) 80),Z6809,(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,(R u109 Z1905 109),Z2987,(R (R Z5163 u62 62) u126 126)⟩,⟨⟨Z1193,(R (R Z7617 u64 64) u128 128),Z1193,Z1193⟩,(R u43 Z2197 43),(R Z3258 u128 128),Z6078⟩⟩,⟨⟨⟨(R (R (R Z167 u8 8) u12 12) u20 20),Z6410,(R (R (R Z167 u8 8) u12 12) u20 20),(R (R (R Z167 u8 8) u12 12) u20 20)⟩,(R u93 Z1486 93),(R u49 Z2532 49),Z3756⟩,⟨⟨(R Z506 u76 76),Z6602,(R Z506 u76 76),(R Z506 u76 76)⟩,(R (R Z1814 u97 97) u103 103),(R (R u118 Z2781 118) u126 126),(R (R Z4972 u12 12) u76 76)⟩,⟨⟨(R (R Z959 u17 17) u20 20),(R (R Z6868 u64 64) u128 128),(R (R Z959 u17 17) u20 20),(R (R Z959 u17 17) u20 20)⟩,(R u39 Z1981 39),Z3030,Z5542⟩,⟨⟨(R u93 Z1287 93),(R (R Z7765 u64 64) u128 128),(R u93 Z1287 93),(R u93 Z1287 93)⟩,Z2279,Z3352,Z6128⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z6138,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1310,Z7776,Z1310,Z1310⟩,(R (R Z2291 u76 76) u107 107),Z3382⟩,⟨⟨(R u84 Z183 84),Z6420,(R u84 Z183 84),(R u84 Z183 84)⟩,(R u93 Z1491 93),(R u118 (R u113 Z2553 113) 118),Z3763⟩,⟨⟨(R Z511 u76 76),Z6618,(R Z511 u76 76),(R Z511 u76 76)⟩,Z1820,(R (R u118 Z2786 118) u126 126),(R (R Z4982 u12 12) u76 76)⟩,⟨⟨(R u84 Z970 84),(R (R Z6931 u64 64) u128 128),(R u84 Z970 84),(R u84 Z970 84)⟩,(R u39 Z1996 39),(R Z3046 u107 107),Z5555⟩⟩,⟨⟨⟨(R u1 Z41 1),Z6196,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1356,(R (R Z7839 u64 64) u128 128),Z1356,Z1356⟩,(R u109 Z2324 109),Z3493⟩,⟨⟨(R u72 Z289 72),Z6500,(R u72 Z289 72),(R u72 Z289 72)⟩,(R u93 Z1531 93),(R u113 Z2602 113),Z3854⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z6652 u64 64) u128 128),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,Z1836,(R Z2834 u103 103),(R (R Z5011 u12 12) u76 76)⟩,⟨⟨(R (R u84 Z1037 84) u88 88),(R (R Z7162 u64 64) u128 128),(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,(R u72 Z2072 72),Z3080,Z5954⟩⟩,⟨⟨⟨(R u1 Z89 1),Z6256,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1406,(R u109 Z2411 109),Z3581⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z6538,(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,(R u93 Z1583 93),(R Z2653 u20 20),(R (R Z4917 u12 12) u76 76)⟩,⟨⟨(R u80 Z755 80),(R (R Z6706 u64 64) u128 128),(R u80 Z755 80),(R u80 Z755 80)⟩,Z1859,(R u113 Z2933 113),(R (R (R (R Z5052 u12 12) u62 62) u76 76) u126 126)⟩,⟨⟨(R u118 Z1139 118),(R (R Z7397 u64 64) u128 128),(R u118 Z1139 118),(R u118 Z1139 118)⟩,Z2159,(R u45 (R u29 Z3124 29) 45),Z6038⟩⟩,⟨⟨⟨(R u65 Z127 65),Z6362,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u84 Z1444 84),(R u113 Z2508 113),Z3680⟩,⟨⟨Z466,Z6576,Z466,Z466⟩,Z1751,(R Z2705 u54 54),(R (R Z4957 u12 12) u76 76)⟩,⟨⟨(R u84 Z920 84),Z6841,(R u84 Z920 84),(R u84 Z920 84)⟩,(R Z1948 u54 54),(R Z2995 u126 126),(R (R Z5441 u62 62) u126 126)⟩,⟨⟨(R Z1199 u88 88),(R (R Z7731 u64 64) u128 128),(R Z1199 u88 88),(R Z1199 u88 88)⟩,(R (R u43 Z2210 43) u47 47),Z3317,Z6094⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z6148,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1327,(R (R Z7793 u64 64) u128 128),Z1327,Z1327⟩,(R u45 Z2298 45),Z3452⟩,⟨⟨Z244,Z6428,Z244,Z244⟩,(R u93 Z1496 93),(R u113 Z2557 113),Z3773⟩,⟨⟨(R u43 Z531 43),(R (R Z6626 u64 64) u128 128),(R u43 Z531 43),(R u43 Z531 43)⟩,Z1824,Z2796,(R (R Z4992 u12 12) u76 76)⟩,⟨⟨(R Z988 u81 81),(R (R Z7015 u64 64) u128 128),(R Z988 u81 81),(R Z988 u81 81)⟩,(R u39 Z2031 39),(R Z3050 u107 107),Z5613⟩⟩,⟨⟨⟨(R u1 Z45 1),Z6210,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1368,(R u45 Z2330 45),Z3500⟩,⟨⟨(R u39 Z315 39),Z6510,(R u39 Z315 39),(R u39 Z315 39)⟩,(R u29 Z1554 29),(R u113 Z2612 113),Z3868⟩,⟨⟨Z671,Z6666,Z671,Z671⟩,Z1846,(R Z2839 u103 103),(R (R (R (R Z5019 u12 12) u62 62) u76 76) u126 126)⟩,⟨⟨(R u29 Z1044 29),(R (R Z7277 u64 64) u128 128),(R u29 Z1044 29),(R u29 Z1044 29)⟩,(R u72 Z2076 72),Z3087,Z5990⟩⟩,⟨⟨⟨(R u1 Z99 1),Z6268,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1410,(R (R (R Z2459 u16 16) u47 47) u64 64),Z3613⟩,⟨⟨(R u72 Z392 72),Z6546,(R u72 Z392 72),(R u72 Z392 72)⟩,(R u93 Z1594 93),(R u84 Z2661 84),(R (R Z4922 u12 12) u76 76)⟩,⟨⟨(R u80 (R u72 Z805 72) 80),(R (R Z6730 u64 64) u128 128),(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,Z1865,Z2949,(R (R (R (R Z5056 u12 12) u62 62) u76 76) u126 126)⟩,⟨⟨(R u24 Z1149 24),(R (R Z7545 u64 64) u128 128),(R u24 Z1149 24),(R u24 Z1149 24)⟩,Z2177,(R u109 (R u93 Z3151 93) 109),Z6062⟩⟩,⟨⟨⟨Z139,Z6378,Z139,Z139⟩,Z1452,(R u113 (R (R Z2521 u81 81) u97 97) 113),Z3716⟩,⟨⟨Z491,Z6588,Z491,Z491⟩,(R Z1761 u97 97),(R u118 Z2763 118),(R (R Z4963 u12 12) u76 76)⟩,⟨⟨Z926,Z6849,Z926,Z926⟩,(R u118 Z1962 118),Z2999,Z5511⟩,⟨⟨(R u24 (R (R Z1222 u8 8) u20 20) 24),(R (R Z7740 u64 64) u128 128),(R u24 (R (R Z1222 u8 8) u20 20) 24),(R u24 (R (R Z1222 u8 8) u20 20) 24)⟩,Z2242,Z3323,Z6102⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z6162,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1345,(R (R Z7802 u64 64) u128 128),Z1345,Z1345⟩,(R u109 Z2316 109),Z3462⟩,⟨⟨Z267,Z6440,Z267,Z267⟩,(R u29 Z1501 29),(R u49 Z2577 49),Z3799⟩,⟨⟨(R (R Z560 u76 76) u107 107),Z6640,(R (R Z560 u76 76) u107 107),(R (R Z560 u76 76) u107 107)⟩,Z1828,(R u39 Z2807 39),(R (R Z4999 u12 12) u76 76)⟩,⟨⟨(R u84 Z1023 84),Z7133,(R u84 Z1023 84),(R u84 Z1023 84)⟩,(R u39 Z2038 39),Z3056,(R (R Z5670 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z6226,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1381,(R u45 Z2336 45),Z3506⟩,⟨⟨(R u72 Z332 72),Z6522,(R u72 Z332 72),(R u72 Z332 72)⟩,(R u29 Z1564 29),(R u113 Z2616 113),Z3882⟩,⟨⟨(R u80 Z708 80),Z6690,(R u80 Z708 80),(R u80 Z708 80)⟩,Z1850,(R u24 Z2850 24),(R (R (R (R Z5027 u12 12) u62 62) u76 76) u126 126)⟩,⟨⟨(R u93 Z1077 93),(R (R Z7352 u64 64) u128 128),(R u93 Z1077 93),(R u93 Z1077 93)⟩,(R u109 Z2115 109),Z3098,Z6014⟩⟩,⟨⟨⟨(R u1 Z103 1),Z6284,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1414,(R u80 Z2479 80),Z3618⟩,⟨⟨(R u1 Z408 1),Z6560,(R u1 Z408 1),(R u1 Z408 1)⟩,(R (R Z1629 u16 16) u64 64),(R u84 Z2667 84),(R (R Z4927 u12 12) u76 76)⟩,⟨⟨(R u80 (R u72 Z817 72) 80),Z6770,(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,Z1870,Z2976,(R (R Z5146 u62 62) u126 126)⟩,⟨⟨Z1167,(R (R Z7596 u64 64) u128 128),Z1167,Z1167⟩,Z2184,(R (R Z3235 u47 47) u64 64),Z6072⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),(R (R Z6398 u64 64) u128 128),(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,(R u29 Z1483 29),(R u49 Z2526 49),Z3733⟩,⟨⟨Z503,Z6596,Z503,Z503⟩,(R u43 (R u39 Z1770 39) 43),(R u118 Z2773 118),(R (R Z4968 u12 12) u76 76)⟩,⟨⟨Z953,Z6857,Z953,Z953⟩,Z1968,(R u43 Z3018 43),Z5529⟩,⟨⟨(R u29 Z1266 29),Z7748,(R u29 Z1266 29),(R u29 Z1266 29)⟩,(R u43 Z2247 43),Z3339,Z6118⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z6178,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1350,(R (R Z7817 u64 64) u128 128),Z1350,Z1350⟩,(R u109 Z2320 109),Z3467⟩,⟨⟨(R u72 Z285 72),(R (R Z6448 u64 64) u128 128),(R u72 Z285 72),(R u72 Z285 72)⟩,(R u29 Z1506 29),(R u49 Z2587 49),Z3830⟩,⟨⟨(R Z564 u107 107),Z6648,(R Z564 u107 107),(R Z564 u107 107)⟩,Z1832,Z2820,(R (R Z5003 u12 12) u76 76)⟩,⟨⟨(R u84 Z1030 84),(R (R Z7144 u64 64) u128 128),(R u84 Z1030 84),(R u84 Z1030 84)⟩,Z2068,Z3066,Z5783⟩⟩,⟨⟨⟨(R u65 Z70 65),Z6242,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1395,(R u109 Z2360 109),Z3547⟩,⟨⟨(R Z352 u103 103),(R (R Z6530 u64 64) u128 128),(R Z352 u103 103),(R Z352 u103 103)⟩,(R u29 Z1568 29),Z2645,(R (R Z4904 u12 12) u76 76)⟩,⟨⟨(R Z745 u16 16),(R (R Z6698 u64 64) u128 128),(R Z745 u16 16),(R Z745 u16 16)⟩,Z1855,(R u118 Z2878 118),(R (R (R (R Z5040 u12 12) u62 62) u76 76) u126 126)⟩,⟨⟨Z1095,(R (R Z7382 u64 64) u128 128),Z1095,Z1095⟩,Z2150,Z3102,(R (R Z6027 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z6291 u64 64) u128 128),(R u65 Z117 65),(R u65 Z117 65)⟩,(R (R Z1439 u12 12) u20 20),(R u49 Z2499 49),Z3635⟩,⟨⟨(R u65 Z446 65),(R (R Z6568 u64 64) u128 128),(R u65 Z446 65),(R u65 Z446 65)⟩,(R Z1735 u33 33),(R u84 Z2672 84),(R (R Z4934 u12 12) u76 76)⟩,⟨⟨Z883,(R (R Z6817 u64 64) u128 128),Z883,Z883⟩,(R u109 Z1906 109),Z2988,Z5174⟩,⟨⟨(R Z1195 u88 88),(R (R Z7696 u64 64) u128 128),(R Z1195 u88 88),(R Z1195 u88 88)⟩,(R u43 Z2198 43),(R Z3259 u128 128),Z6086⟩⟩,⟨⟨⟨(R u84 (R u72 Z173 72) 84),Z6412,(R u84 (R u72 Z173 72) 84),(R u84 (R u72 Z173 72) 84)⟩,(R u93 Z1487 93),(R u118 (R u113 Z2549 113) 118),Z3758⟩,⟨⟨(R Z507 u76 76),Z6604,(R Z507 u76 76),(R Z507 u76 76)⟩,(R (R Z1815 u97 97) u107 107),(R (R u118 Z2782 118) u126 126),(R (R Z4974 u12 12) u76 76)⟩,⟨⟨(R (R Z960 u17 17) u20 20),(R (R Z6873 u64 64) u128 128),(R (R Z960 u17 17) u20 20),(R (R Z960 u17 17) u20 20)⟩,(R u39 Z1983 39),Z3032,Z5546⟩,⟨⟨(R u93 Z1292 93),(R (R Z7767 u64 64) u128 128),(R u93 Z1292 93),(R u93 Z1292 93)⟩,Z2280,Z3353,Z6130⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z6140,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1321,Z7778,Z1321,Z1321⟩,(R (R Z2292 u76 76) u107 107),Z3384⟩,⟨⟨(R u84 (R u72 Z186 72) 84),Z6422,(R u84 (R u72 Z186 72) 84),(R u84 (R u72 Z186 72) 84)⟩,(R u93 Z1492 93),(R u118 (R u113 Z2554 113) 118),Z3764⟩,⟨⟨Z512,Z6620,Z512,Z512⟩,Z1821,Z2787,(R (R Z4986 u12 12) u76 76)⟩,⟨⟨(R u84 Z972 84),Z6951,(R u84 Z972 84),(R u84 Z972 84)⟩,(R (R u39 Z1999 39) u47 47),Z3047,Z5588⟩⟩,⟨⟨⟨(R u1 Z42 1),Z6198,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1357,(R u109 Z2325 109),Z3495⟩,⟨⟨Z292,Z6502,Z292,Z292⟩,(R u93 Z1532 93),(R u113 Z2603 113),Z3860⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z6658,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,Z1837,(R Z2836 u103 103),(R (R Z5012 u12 12) u76 76)⟩,⟨⟨(R (R u84 Z1038 84) u88 88),(R (R Z7187 u64 64) u128 128),(R (R u84 Z1038 84) u88 88),(R (R u84 Z1038 84) u88 88)⟩,Z2073,Z3081,Z5962⟩⟩,⟨⟨⟨(R u1 Z90 1),Z6258,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1407,(R u109 Z2424 109),Z3582⟩,⟨⟨(R u72 Z386 72),Z6540,(R u72 Z386 72),(R u72 Z386 72)⟩,(R u93 Z1590 93),(R Z2654 u20 20),(R (R Z4918 u12 12) u76 76)⟩,⟨⟨(R u80 Z757 80),(R (R Z6708 u64 64) u128 128),(R u80 Z757 80),(R u80 Z757 80)⟩,Z1860,(R u113 Z2934 113),(R (R Z5053 u12 12) u76 76)⟩,⟨⟨(R u118 Z1140 118),(R (R Z7521 u64 64) u128 128),(R u118 Z1140 118),(R u118 Z1140 118)⟩,Z2164,(R u45 (R u29 Z3125 29) 45),Z6046⟩⟩,⟨⟨⟨(R u65 Z128 65),Z6366,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1446,(R u113 Z2511 113),Z3684⟩,⟨⟨Z469,Z6578,Z469,Z469⟩,Z1752,(R u118 (R u113 Z2708 113) 118),(R (R Z4959 u12 12) u76 76)⟩,⟨⟨(R u84 Z921 84),Z6842,(R u84 Z921 84),(R u84 Z921 84)⟩,(R u118 Z1956 118),Z2996,Z5464⟩,⟨⟨(R u24 Z1203 24),Z7733,(R u24 Z1203 24),(R u24 Z1203 24)⟩,(R (R u43 Z2211 43) u47 47),Z3318,Z6096⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z6154,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1335,(R (R Z7795 u64 64) u128 128),Z1335,Z1335⟩,(R (R u45 Z2312 45) u47 47),Z3455⟩,⟨⟨Z247,Z6434,Z247,Z247⟩,(R u93 Z1497 93),(R u113 Z2558 113),Z3793⟩,⟨⟨Z550,(R (R Z6628 u64 64) u128 128),Z550,Z550⟩,Z1825,(R u39 Z2797 39),(R (R Z4993 u12 12) u76 76)⟩,⟨⟨(R u84 Z1017 84),(R (R Z7021 u64 64) u128 128),(R u84 Z1017 84),(R u84 Z1017 84)⟩,(R u39 Z2032 39),(R Z3051 u107 107),Z5614⟩⟩,⟨⟨⟨(R u65 Z63 65),Z6218,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1369,(R u45 Z2331 45),Z3501⟩,⟨⟨(R u39 Z320 39),Z6512,(R u39 Z320 39),(R u39 Z320 39)⟩,(R u29 Z1555 29),(R u113 Z2613 113),Z3875⟩,⟨⟨(R Z693 u16 16),Z6668,(R Z693 u16 16),(R Z693 u16 16)⟩,Z1847,Z2840,(R (R Z5022 u12 12) u76 76)⟩,⟨⟨(R Z1065 u17 17),(R (R Z7291 u64 64) u128 128),(R Z1065 u17 17),(R Z1065 u17 17)⟩,(R Z2077 u103 103),Z3088,Z5994⟩⟩,⟨⟨⟨(R u1 Z100 1),Z6270,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1411,(R (R (R Z2460 u16 16) u47 47) u64 64),Z3614⟩,⟨⟨(R u80 (R u72 Z394 72) 80),Z6554,(R u80 (R u72 Z394 72) 80),(R u80 (R u72 Z394 72) 80)⟩,(R u93 Z1595 93),(R u84 Z2663 84),(R (R Z4923 u12 12) u76 76)⟩,⟨⟨(R u80 Z806 80),(R (R Z6747 u64 64) u128 128),(R u80 Z806 80),(R u80 Z806 80)⟩,Z1866,Z2962,Z5092⟩,⟨⟨(R u24 Z1154 24),(R (R Z7551 u64 64) u128 128),(R u24 Z1154 24),(R u24 Z1154 24)⟩,Z2178,Z3211,Z6066⟩⟩,⟨⟨⟨Z141,Z6386,Z141,Z141⟩,(R u84 Z1454 84),Z2522,Z3719⟩,⟨⟨Z492,Z6590,Z492,Z492⟩,(R Z1762 u97 97),(R u118 Z2764 118),(R (R (R (R Z4964 u12 12) u62 62) u76 76) u126 126)⟩,⟨⟨Z929,Z6850,Z929,Z929⟩,Z1963,(R u43 Z3005 43),Z5522⟩,⟨⟨(R u24 (R (R Z1224 u8 8) u20 20) 24),Z7741,(R u24 (R (R Z1224 u8 8) u20 20) 24),(R u24 (R (R Z1224 u8 8) u20 20) 24)⟩,(R u43 Z2243 43),Z3328,Z6106⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z6164,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z1347,(R (R Z7807 u64 64) u128 128),Z1347,Z1347⟩,(R u109 Z2317 109),Z3463⟩,⟨⟨(R Z270 u8 8),Z6442,(R Z270 u8 8),(R Z270 u8 8)⟩,(R u29 Z1502 29),(R u49 Z2578 49),Z3800⟩,⟨⟨(R (R Z561 u76 76) u107 107),Z6642,(R (R Z561 u76 76) u107 107),(R (R Z561 u76 76) u107 107)⟩,Z1829,Z2815,(R (R (R (R Z5000 u12 12) u62 62) u76 76) u126 126)⟩,⟨⟨(R u84 Z1024 84),(R (R Z7136 u64 64) u128 128),(R u84 Z1024 84),(R u84 Z1024 84)⟩,Z2044,Z3060,Z5714⟩⟩,⟨⟨⟨(R u65 Z67 65),Z6228,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1383,(R u45 Z2338 45),Z3517⟩,⟨⟨(R u72 Z334 72),Z6524,(R u72 Z334 72),(R u72 Z334 72)⟩,(R u29 Z1565 29),(R u113 Z2617 113),Z3883⟩,⟨⟨(R u80 Z709 80),Z6692,(R u80 Z709 80),(R u80 Z709 80)⟩,Z1852,(R u24 Z2859 24),(R (R Z5028 u12 12) u76 76)⟩,⟨⟨(R u93 Z1082 93),(R (R Z7361 u64 64) u128 128),(R u93 Z1082 93),(R u93 Z1082 93)⟩,(R u109 Z2116 109),(R Z3099 u128 128),Z6018⟩⟩,⟨⟨⟨(R u1 Z104 1),Z6286,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1420,(R Z2482 u128 128),Z3619⟩,⟨⟨(R u65 Z434 65),Z6562,(R u65 Z434 65),(R u65 Z434 65)⟩,(R (R Z1654 u88 88) u128 128),(R u84 Z2669 84),(R (R Z4928 u12 12) u76 76)⟩,⟨⟨(R u80 (R u72 Z818 72) 80),(R (R Z6778 u64 64) u128 128),(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,(R u45 (R u39 Z1873 39) 45),Z2982,Z5148⟩,⟨⟨Z1190,(R (R Z7604 u64 64) u128 128),Z1190,Z1190⟩,Z2185,(R Z3237 u47 47),Z6074⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R (R Z6400 u64 64) u128 128),(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,(R u93 Z1484 93),(R u49 Z2530 49),Z3735⟩,⟨⟨Z504,(R (R Z6598 u64 64) u128 128),Z504,Z504⟩,(R (R (R Z1812 u97 97) u103 103) u107 107),(R u118 Z2776 118),(R (R Z4969 u12 12) u76 76)⟩,⟨⟨(R (R Z957 u17 17) u20 20),(R (R Z6862 u64 64) u128 128),(R (R Z957 u17 17) u20 20),(R (R Z957 u17 17) u20 20)⟩,(R u118 Z1969 118),Z3026,Z5531⟩,⟨⟨(R u93 Z1281 93),(R (R Z7753 u64 64) u128 128),(R u93 Z1281 93),(R u93 Z1281 93)⟩,(R u43 Z2248 43),Z3341,Z6120⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z6182,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1353,(R (R Z7829 u64 64) u128 128),Z1353,Z1353⟩,(R u109 Z2321 109),Z3488⟩,⟨⟨(R u72 Z286 72),Z6494,(R u72 Z286 72),(R u72 Z286 72)⟩,(R u29 Z1508 29),(R u49 Z2588 49),Z3843⟩,⟨⟨Z618,(R (R Z6649 u64 64) u128 128),Z618,Z618⟩,Z1833,Z2822,(R (R Z5005 u12 12) u76 76)⟩,⟨⟨(R u84 Z1031 84),(R (R Z7151 u64 64) u128 128),(R u84 Z1031 84),(R u84 Z1031 84)⟩,(R u72 Z2069 72),Z3067,Z5870⟩⟩,⟨⟨⟨(R u65 Z71 65),Z6244,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1396,(R u109 Z2362 109),Z3550⟩,⟨⟨(R u72 Z380 72),(R (R Z6532 u64 64) u128 128),(R u72 Z380 72),(R u72 Z380 72)⟩,(R u29 Z1569 29),(R Z2650 u20 20),(R (R Z4906 u12 12) u76 76)⟩,⟨⟨(R (R Z746 u16 16) u47 47),(R (R Z6700 u64 64) u128 128),(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,Z1856,(R (R Z2891 u88 88) u128 128),(R (R Z5047 u12 12) u76 76)⟩,⟨⟨(R u24 Z1098 24),(R (R Z7387 u64 64) u128 128),(R u24 Z1098 24),(R u24 Z1098 24)⟩,Z2151,(R Z3103 u128 128),(R (R Z6028 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z6292 u64 64) u128 128),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1440,(R u49 (R (R Z2505 u17 17) u33 33) 49),Z3639⟩,⟨⟨(R u65 Z447 65),Z6570,(R u65 Z447 65),(R u65 Z447 65)⟩,(R Z1736 u33 33),(R u84 Z2673 84),(R (R (R (R Z4935 u12 12) u62 62) u76 76) u126 126)⟩,⟨⟨(R (R Z904 u17 17) u20 20),(R (R Z6838 u64 64) u128 128),(R (R Z904 u17 17) u20 20),(R (R Z904 u17 17) u20 20)⟩,(R (R Z1920 u97 97) u103 103),Z2992,(R (R Z5176 u62 62) u126 126)⟩,⟨⟨(R Z1196 u88 88),(R (R Z7704 u64 64) u128 128),(R Z1196 u88 88),(R Z1196 u88 88)⟩,(R u43 Z2199 43),(R Z3260 u128 128),Z6088⟩⟩,⟨⟨⟨(R u72 Z174 72),Z6414,(R u72 Z174 72),(R u72 Z174 72)⟩,(R u93 Z1488 93),(R u113 Z2550 113),Z3759⟩,⟨⟨(R Z508 u76 76),Z6606,(R Z508 u76 76),(R Z508 u76 76)⟩,(R (R (R Z1817 u97 97) u103 103) u107 107),(R u118 Z2783 118),(R (R Z4976 u12 12) u76 76)⟩,⟨⟨(R u84 Z967 84),(R (R Z6880 u64 64) u128 128),(R u84 Z967 84),(R u84 Z967 84)⟩,(R u39 Z1984 39),Z3034,Z5547⟩,⟨⟨(R u93 Z1293 93),Z7769,(R u93 Z1293 93),(R u93 Z1293 93)⟩,Z2282,Z3357,Z6132⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z6142,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1322,(R (R Z7781 u64 64) u128 128),Z1322,Z1322⟩,(R (R Z2293 u76 76) u107 107),Z3417⟩,⟨⟨(R u1 Z195 1),Z6424,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u93 Z1493 93),(R u118 (R u113 Z2555 113) 118),Z3765⟩,⟨⟨Z524,Z6622,Z524,Z524⟩,Z1822,Z2789,(R (R (R (R Z4989 u12 12) u62 62) u76 76) u126 126)⟩,⟨⟨Z979,(R (R Z6991 u64 64) u128 128),Z979,Z979⟩,(R (R u39 Z2001 39) u47 47),(R Z3048 u107 107),Z5595⟩⟩,⟨⟨⟨(R u1 Z43 1),Z6200,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1359,(R u109 Z2326 109),Z3496⟩,⟨⟨Z298,Z6504,Z298,Z298⟩,(R u93 Z1534 93),(R u113 Z2604 113),Z3861⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z6660,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,Z1838,(R Z2837 u103 103),(R (R Z5017 u12 12) u76 76)⟩,⟨⟨(R (R u84 Z1040 84) u88 88),(R (R Z7247 u64 64) u128 128),(R (R u84 Z1040 84) u88 88),(R (R u84 Z1040 84) u88 88)⟩,(R u72 Z2074 72),Z3082,Z5974⟩⟩,⟨⟨⟨(R u1 Z91 1),Z6260,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1408,Z2435,Z3585⟩,⟨⟨(R u80 (R u72 Z388 72) 80),Z6542,(R u80 (R u72 Z388 72) 80),(R u80 (R u72 Z388 72) 80)⟩,(R u93 Z1592 93),Z2659,(R (R (R (R Z4919 u12 12) u62 62) u76 76) u126 126)⟩,⟨⟨Z768,(R (R Z6710 u64 64) u128 128),Z768,Z768⟩,Z1861,Z2942,(R (R (R (R Z5054 u12 12) u62 62) u76 76) u126 126)⟩,⟨⟨(R Z1142 u88 88),(R (R Z7530 u64 64) u128 128),(R Z1142 u88 88),(R Z1142 u88 88)⟩,Z2171,(R u109 (R u93 Z3147 93) 109),Z6050⟩⟩,⟨⟨⟨(R u65 Z129 65),Z6368,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u84 Z1448 84),(R u113 Z2512 113),Z3691⟩,⟨⟨Z478,Z6580,Z478,Z478⟩,Z1756,(R u118 (R u113 Z2713 113) 118),(R (R Z4961 u12 12) u76 76)⟩,⟨⟨(R u84 Z923 84),(R (R Z6847 u64 64) u128 128),(R u84 Z923 84),(R u84 Z923 84)⟩,Z1957,(R Z2997 u126 126),Z5466⟩,⟨⟨(R u24 Z1210 24),Z7734,(R u24 Z1210 24),(R u24 Z1210 24)⟩,(R (R u43 Z2212 43) u47 47),Z3319,(R (R Z6098 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z6156,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1341,(R (R Z7796 u64 64) u128 128),Z1341,Z1341⟩,(R u109 Z2313 109),Z3458⟩,⟨⟨Z255,Z6436,Z255,Z255⟩,(R u93 Z1498 93),Z2575,Z3794⟩,⟨⟨Z555,Z6630,Z555,Z555⟩,Z1826,(R u39 Z2801 39),(R (R Z4997 u12 12) u76 76)⟩,⟨⟨(R u84 Z1018 84),(R (R Z7067 u64 64) u128 128),(R u84 Z1018 84),(R u84 Z1018 84)⟩,(R u39 Z2033 39),Z3052,(R (R Z5652 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z6220,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1370,(R u45 Z2333 45),Z3503⟩,⟨⟨(R Z321 u8 8),Z6518,(R Z321 u8 8),(R Z321 u8 8)⟩,(R u29 Z1556 29),(R u113 Z2614 113),Z3880⟩,⟨⟨(R Z694 u16 16),(R (R Z6670 u64 64) u128 128),(R Z694 u16 16),(R Z694 u16 16)⟩,Z1848,Z2846,(R (R Z5025 u12 12) u76 76)⟩,⟨⟨(R u93 Z1070 93),Z7323,(R u93 Z1070 93),(R u93 Z1070 93)⟩,Z2083,Z3092,Z5998⟩⟩,⟨⟨⟨(R u1 Z101 1),Z6278,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1412,(R u80 Z2468 80),Z3615⟩,⟨⟨(R u80 (R u72 Z397 72) 80),Z6556,(R u80 (R u72 Z397 72) 80),(R u80 (R u72 Z397 72) 80)⟩,Z1606,(R u84 Z2664 84),(R (R Z4925 u12 12) u76 76)⟩,⟨⟨(R u80 (R u72 Z811 72) 80),(R (R Z6763 u64 64) u128 128),(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,Z1867,Z2970,(R (R Z5100 u62 62) u126 126)⟩,⟨⟨(R u24 Z1155 24),(R (R Z7563 u64 64) u128 128),(R u24 Z1155 24),(R u24 Z1155 24)⟩,Z2182,(R (R Z3232 u47 47) u64 64),Z6068⟩⟩,⟨⟨⟨(R (R (R Z162 u8 8) u12 12) u20 20),Z6390,(R (R (R Z162 u8 8) u12 12) u20 20),(R (R (R Z162 u8 8) u12 12) u20 20)⟩,(R u84 Z1457 84),(R u49 Z2524 49),Z3722⟩,⟨⟨Z495,Z6592,Z495,Z495⟩,(R Z1763 u97 97),(R u118 Z2770 118),(R (R Z4965 u12 12) u76 76)⟩,⟨⟨(R Z934 u81 81),(R (R Z6855 u64 64) u128 128),(R Z934 u81 81),(R Z934 u81 81)⟩,(R u118 Z1966 118),Z3006,Z5527⟩,⟨⟨(R u24 (R (R Z1226 u8 8) u20 20) 24),Z7742,(R u24 (R (R Z1226 u8 8) u20 20) 24),(R u24 (R (R Z1226 u8 8) u20 20) 24)⟩,(R u43 Z2244 43),Z3333,Z6108⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z6168 u64 64) u128 128),Z35,Z35⟩,⟨Z1348,(R (R Z7814 u64 64) u128 128),Z1348,Z1348⟩,(R u109 Z2318 109),Z3464⟩,⟨⟨(R u72 Z276 72),Z6444,(R u72 Z276 72),(R u72 Z276 72)⟩,(R u29 Z1503 29),(R u49 Z2579 49),Z3803⟩,⟨⟨(R (R Z562 u76 76) u107 107),Z6644,(R (R Z562 u76 76) u107 107),(R (R Z562 u76 76) u107 107)⟩,Z1830,Z2817,(R (R Z5001 u12 12) u76 76)⟩,⟨⟨(R u84 Z1025 84),Z7138,(R u84 Z1025 84),(R u84 Z1025 84)⟩,(R Z2056 u8 8),Z3061,(R (R Z5745 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z6232 u64 64) u128 128),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1386,(R u109 Z2356 109),Z3545⟩,⟨⟨Z340,Z6526,Z340,Z340⟩,(R u29 Z1566 29),Z2626,Z3885⟩,⟨⟨Z722,Z6694,Z722,Z722⟩,Z1853,(R u118 Z2867 118),(R (R Z5038 u12 12) u76 76)⟩,⟨⟨(R u93 Z1083 93),(R (R Z7369 u64 64) u128 128),(R u93 Z1083 93),(R u93 Z1083 93)⟩,(R u109 Z2128 109),(R Z3100 u128 128),(R (R Z6025 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z6288,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1426,(R u49 Z2490 49),Z3620⟩,⟨⟨(R u65 Z440 65),Z6564,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1712,(R u84 Z2670 84),(R (R Z4930 u12 12) u76 76)⟩,⟨⟨(R u80 (R u72 Z823 72) 80),(R (R Z6805 u64 64) u128 128),(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,(R u45 Z1879 45),Z2986,Z5158⟩,⟨⟨Z1192,(R (R Z7611 u64 64) u128 128),Z1192,Z1192⟩,Z2187,Z3255,Z6076⟩⟩,⟨⟨⟨(R (R (R Z166 u8 8) u12 12) u20 20),Z6408,(R (R (R Z166 u8 8) u12 12) u20 20),(R (R (R Z166 u8 8) u12 12) u20 20)⟩,(R u93 Z1485 93),(R u49 Z2531 49),Z3738⟩,⟨⟨Z505,(R (R Z6600 u64 64) u128 128),Z505,Z505⟩,(R (R (R Z1813 u97 97) u103 103) u107 107),(R u118 Z2779 118),(R (R Z4970 u12 12) u76 76)⟩,⟨⟨(R (R Z958 u17 17) u20 20),Z6863,(R (R Z958 u17 17) u20 20),(R (R Z958 u17 17) u20 20)⟩,Z1972,Z3029,Z5541⟩,⟨⟨(R u93 Z1286 93),(R (R Z7758 u64 64) u128 128),(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R u43 Z2250 43),Z3351,Z6126⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z6184,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1354,(R (R Z7831 u64 64) u128 128),Z1354,Z1354⟩,(R u109 Z2322 109),Z3489⟩,⟨⟨(R u72 Z287 72),Z6496,(R u72 Z287 72),(R u72 Z287 72)⟩,(R u93 Z1527 93),(R u49 Z2590 49),Z3847⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z6650 u64 64) u128 128),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,Z1834,Z2828,(R (R Z5009 u12 12) u76 76)⟩,⟨⟨(R u84 Z1035 84),Z7154,(R u84 Z1035 84),(R u84 Z1035 84)⟩,Z2070,Z3072,Z5879⟩⟩,⟨⟨⟨Z87,Z6252,Z87,Z87⟩,Z1401,(R u109 Z2364 109),Z3574⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z6534,(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,(R u93 Z1580 93),(R Z2651 u20 20),(R (R Z4909 u12 12) u76 76)⟩,⟨⟨(R (R Z747 u16 16) u47 47),Z6702,(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,Z1857,(R u49 Z2895 49),(R (R (R (R Z5049 u12 12) u62 62) u76 76) u126 126)⟩,⟨⟨(R u24 Z1107 24),(R (R Z7394 u64 64) u128 128),(R u24 Z1107 24),(R u24 Z1107 24)⟩,Z2152,(R Z3104 u128 128),Z6030⟩⟩,⟨⟨⟨(R u65 Z125 65),Z6350,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u84 Z1441 84),(R u113 Z2506 113),Z3641⟩,⟨⟨Z455,Z6572,Z455,Z455⟩,Z1749,(R u84 Z2674 84),(R (R Z4936 u12 12) u76 76)⟩,⟨⟨(R (R Z906 u17 17) u20 20),Z6839,(R (R Z906 u17 17) u20 20),(R (R Z906 u17 17) u20 20)⟩,Z1924,(R Z2993 u126 126),Z5225⟩,⟨⟨(R Z1197 u88 88),(R (R Z7711 u64 64) u128 128),(R Z1197 u88 88),(R Z1197 u88 88)⟩,(R u43 Z2205 43),(R Z3261 u128 128),Z6090⟩⟩,⟨⟨⟨(R u84 (R u72 Z179 72) 84),Z6416,(R u84 (R u72 Z179 72) 84),(R u84 (R u72 Z179 72) 84)⟩,(R u93 Z1489 93),(R u113 Z2551 113),Z3760⟩,⟨⟨(R Z509 u76 76),Z6614,(R Z509 u76 76),(R Z509 u76 76)⟩,Z1818,(R (R u118 Z2784 118) u126 126),(R (R (R (R Z4977 u12 12) u62 62) u76 76) u126 126)⟩,⟨⟨(R u84 Z968 84),(R (R Z6882 u64 64) u128 128),(R u84 Z968 84),(R u84 Z968 84)⟩,(R u39 Z1987 39),Z3038,Z5548⟩,⟨⟨(R u93 Z1299 93),Z7770,(R u93 Z1299 93),(R u93 Z1299 93)⟩,Z2285,Z3359,Z6134⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20946 ok20946)
