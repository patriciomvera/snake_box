import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1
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
private def s19104 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 13422411848) (lf 57349) (lf 57349)) (node (lf 101717107974313) (lf 738665108095631368) (lf 101717107974313) (lf 101717107974313)) (lf 778319) (lf 3293511)) (node (node (lf 3154239499) (lf 7896125292435443646508) (lf 3154239499) (lf 3154239499)) (node (lf 1153027620231151800) (lf 7305658333195195957270) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 15503777959) (lf 3441023)) (node (node (lf 88255274378863047984037892) (lf 1135019264605536332) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1053954476615417994) (lf 130855843250256) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 141303419347177) (lf 819750800632234030)) (node (node (lf 61026049810471) (lf 1130512369261789222) (lf 61026049810471) (lf 61026049810471)) (lf 134704470204565) (lf 210014640652350) (lf 94569274638376))) (node (node (node (lf 4630618117) (lf 16912449614) (lf 4630618117) (lf 4630618117)) (node (lf 516123) (lf 134149546344456) (lf 516123) (lf 516123)) (lf 1892581) (lf 3473749)) (node (node (lf 5436088329) (lf 7379562419573154644020) (lf 5436088329) (lf 5436088329)) (node (lf 97926090784102505085681668) (lf 140749836845088) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 7449976939) (lf 13087719478)) (node (node (lf 100617059360903) (lf 1130512367248523272) (lf 100617059360903) (lf 100617059360903)) (node (lf 8707854107422429315212) (lf 8560172056890246201400) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 68727329169461) (lf 100066497511478)) (node (node (lf 16308953267) (lf 16846340214) (lf 16308953267) (lf 16308953267)) (lf 1761493) (lf 3449251) (lf 105564659515436))) (node (node (node (lf 4764852231) (lf 7379517376979811090472) (lf 4764852231) (lf 4764852231)) (node (lf 8389140541) (lf 9395503116) (lf 8389140541) (lf 8389140541)) (lf 7852597349) (lf 3514795)) (node (node (lf 1237015) (lf 9298167918430513791028) (lf 1237015) (lf 1237015)) (node (lf 1035937878814244998) (lf 114360215797796) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 132507057627309) (lf 14362894422)) (node (node (lf 57727112224777) (lf 1130494775867523092) (lf 57727112224777) (lf 57727112224777)) (node (lf 6510223439) (lf 1153056760912593012) (lf 6510223439) (lf 6510223439)) (lf 7986667575) (lf 1135017070347386952)) (node (node (lf 134702322458773) (lf 1130537660042870852) (lf 134702322458773) (lf 134702322458773)) (lf 680011) (lf 3457321) (lf 117659421818926))) (node (node (node (lf 13490004103) (lf 9298077839840896450600) (lf 13490004103) (lf 13490004103)) (node (lf 532543) (lf 91268994875406) (lf 532543) (lf 532543)) (lf 7449944167) (lf 3424633)) (node (node (lf 1515657) (lf 8265060184905422045248) (lf 1515657) (lf 1515657)) (node (lf 128107132035271) (lf 9076626837863919976486) (lf 128107132035271) (lf 128107132035271)) (lf 131957436268718) (lf 107213658636328)) (node (node (lf 3154485291) (lf 1130538756467507222) (lf 3154485291) (lf 3154485291)) (lf 131956429430984) (lf 206716105719864) (lf 131954482479182)) (node (node (lf 7010591510958326464662) (lf 1130538761970434152) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 8389369941) (lf 3359035) (lf 112162400469046)))) (node (node (node (node (lf 1335429) (lf 131954818023496) (lf 1335429) (lf 1335429)) (node (lf 12416639145) (lf 6125057697579801018376) (lf 12416639145) (lf 12416639145)) (lf 1585320401457348688) (lf 3457357)) (node (node (lf 9597698182) (lf 7896026214343152943150) (lf 9597698182) (lf 9597698182)) (node (lf 140750441906360) (lf 1044925280483049504) (lf 140750441906360) (lf 140750441906360)) (lf 7047028777) (lf 11275624488)) (node (node (lf 6641602578041397330052) (lf 963886874261880910) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 44535388872717) (lf 134155988795496) (lf 44535388872717) (lf 44535388872717)) (lf 9445818464107210014928) (lf 918833285130903604)) (node (node (lf 11142328850567594819598) (lf 1130537658029604902) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 65426780905495) (lf 141304224686305) (lf 105564391079976))) (node (node (node (lf 11074084997) (lf 138552693194836) (lf 11074084997) (lf 11074084997)) (node (lf 1548467) (lf 7305739390291907379208) (lf 1548467) (lf 1548467)) (lf 1876131) (lf 3473751)) (node (node (lf 12013707411) (lf 9298023803242437673012) (lf 12013707411) (lf 12013707411)) (node (lf 8412670172896167502018) (lf 1107994367903711264) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 68727060930637) (lf 13087801408)) (node (node (lf 8486285992611741450374) (lf 1130537656016338952) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 44535523106831) (lf 9076689904751377694788) (lf 44535523106831) (lf 44535523106831)) (lf 1135041812513980628) (lf 918839882200670272)) (node (node (lf 31339638464533) (lf 1130517868027969592) (lf 31339638464533) (lf 31339638464533)) (lf 15101239497) (lf 3178761) (lf 116559775957036))) (node (node (node (lf 9597689991) (lf 8265006128515753967656) (lf 9597689991) (lf 9597689991)) (node (lf 12953559221) (lf 135249326424076) (lf 12953559221) (lf 12953559221)) (lf 6778560549) (lf 3178857)) (node (node (lf 12282159239) (lf 7896107283534492270646) (lf 12282159239) (lf 12282159239)) (node (lf 57729259987013) (lf 135250937036836) (lf 57729259987013) (lf 57729259987013)) (lf 9298240007368016167084) (lf 16107462768)) (node (node (lf 92919941079177) (lf 1130531059751780372) (lf 92919941079177) (lf 92919941079177)) (lf 62128917192781) (lf 135805928259766) (lf 954875284275494988)) (node (node (lf 9002839869819446395028) (lf 1130531063107223622) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 2056413) (lf 3457325) (lf 100067638165556))) (node (node (node (lf 11476770955) (lf 8855392010868080934952) (lf 11476770955) (lf 11476770955)) (node (lf 12953575607) (lf 127552879132686) (lf 12953575607) (lf 12953575607)) (lf 7986798663) (lf 3187075)) (node (node (lf 14765490324) (lf 8265096213702441074752) (lf 14765490324) (lf 14765490324)) (node (lf 128106595147913) (lf 108863999754296) (lf 128106595147913) (lf 128106595147913)) (lf 62129856946281) (lf 819749701120606252)) (node (node (lf 1417261) (lf 138001997414432) (lf 1417261) (lf 1417261)) (lf 14430134419) (lf 2056427) (lf 1008922871206674499)) (node (node (lf 9076653869361651826838) (lf 140754334613612) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1843421) (lf 3375425) (lf 123157516910646)))) (node (node (node (node (lf 1335431) (lf 117661435084876) (lf 1335431) (lf 1335431)) (node (lf 12953526441) (lf 91268592222216) (lf 12953526441) (lf 12953526441)) (lf 1585320401457250336) (lf 3457359)) (node (node (lf 95667109314694) (lf 8855301942174068244526) (lf 95667109314694) (lf 95667109314694)) (node (lf 680003) (lf 140748628738080) (lf 680003) (lf 680003)) (lf 128108608430249) (lf 11678277678)) (node (node (lf 8412526040113556504708) (lf 8855401042256591503444) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 114912724082885) (lf 135255768875116) (lf 114912724082885) (lf 114912724082885)) (lf 16577896691) (lf 954870335466537012)) (node (node (lf 1071952929991475342) (lf 16845832248) (lf 1071952929991475342) (lf 1071952929991475342)) (lf 14967038151) (lf 141304157569248) (lf 116559507521576))) (node (node (node (lf 13221601413) (lf 131956428636256) (lf 13221601413) (lf 13221601413)) (node (lf 1564843) (lf 8560172030501967134728) (lf 1564843) (lf 1564843)) (lf 1892515) (lf 3440987)) (node (node (lf 46732801122309) (lf 7896125296833490157620) (lf 46732801122309) (lf 46732801122309)) (node (lf 1630279) (lf 140751447654432) (lf 1630279) (lf 1630279)) (lf 139104396091627) (lf 13691805772)) (node (node (lf 31338833174565) (lf 16845471756) (lf 31338833174565) (lf 31338833174565)) (node (lf 100949364644900102929465358) (lf 8560226107782356140102) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 1135041811574325428) (lf 1135014321366990912)) (node (node (lf 93089501971846011145191444) (lf 1130537659237564472) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 123159665344712) (lf 3457297) (lf 138550008840236))) (node (node (node (lf 11208351879) (lf 7896107275837910876200) (lf 11208351879) (lf 11208351879)) (node (lf 12685058221) (lf 882783596853854222) (lf 12685058221) (lf 12685058221)) (lf 15638241445) (lf 3375473)) (node (node (lf 10134659209) (lf 8265105215404137693238) (lf 10134659209) (lf 10134659209)) (node (lf 57729259986953) (lf 101166210285606) (lf 57729259986953) (lf 57729259986953)) (lf 7584211023) (lf 16912449603)) (node (node (lf 128105521160357) (lf 1130494776001740822) (lf 128105521160357) (lf 128105521160357)) (lf 6510223433) (lf 1112522164304265398) (lf 1080976073842098252)) (node (node (lf 31339772698647) (lf 1130531063778312272) (lf 31339772698647) (lf 31339772698647)) (lf 2056403) (lf 3522863) (lf 12080234548))) (node (node (node (lf 3020005387) (lf 9298122875837170237480) (lf 3020005387) (lf 3020005387)) (node (lf 1441187619047702584) (lf 17181032462) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 16577798375) (lf 3416479)) (node (node (lf 303139) (lf 918844280381472840) (lf 303139) (lf 303139)) (node (lf 13490495625) (lf 130854232637496) (lf 13490495625) (lf 13490495625)) (lf 1657386792662171728) (lf 900827139401121836)) (node (node (lf 11068532857727317475340) (lf 138005219033120) (lf 11068532857727317475340) (lf 11068532857727317475340)) (lf 12544308438262509879364) (lf 1711436585662906428) (lf 1080981571400237142)) (node (node (lf 31339772813353) (lf 1130538762775740532) (lf 31339772813353) (lf 31339772813353)) (lf 16980353229) (lf 3547567) (lf 112163071557696)))) (node (node (node (node (lf 1597579) (lf 14227767374) (lf 1597579) (lf 1597579)) (node (lf 499755) (lf 101164197019656) (lf 499755) (lf 499755)) (lf 17248821469) (lf 3244369)) (node (node (lf 5436088335) (lf 8855446057362144362542) (lf 5436088335) (lf 5436088335)) (node (lf 1728707) (lf 16375513120) (lf 1728707) (lf 1728707)) (lf 1080992019110461608) (lf 12080144436)) (node (node (lf 88859811120682653817520134) (lf 1130494775062216712) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 130306155323533) (lf 135256305746036) (lf 130306155323533) (lf 130306155323533)) (lf 2007157) (lf 1135006073083625524)) (node (node (lf 3691421747) (lf 16846225512) (lf 3691421747) (lf 3691421747)) (lf 135804116066455) (lf 3187075) (lf 138549740404776))) (node (node (node (lf 1006706695) (lf 8264925063722461151272) (lf 1006706695) (lf 1006706695)) (node (lf 2056363) (lf 8560226073697495678984) (lf 2056363) (lf 2056363)) (lf 1990851) (lf 3408225)) (node (node (lf 1482901) (lf 8265096207105371308084) (lf 1482901) (lf 1482901)) (node (lf 98531217821732469624815622) (lf 8560036937906308562980) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 139104396091621) (lf 14228414548)) (node (node (lf 57728185999399) (lf 1130538755796418572) (lf 57728185999399) (lf 57728185999399)) (node (lf 5436465229) (lf 1153056757825585222) (lf 5436465229) (lf 5436465229)) (lf 974903) (lf 963880284506996808)) (node (node (lf 134702322573461) (lf 1130517868833275972) (lf 134702322573461) (lf 134702322573461)) (lf 761883) (lf 3211559) (lf 109962840309806))) (node (node (node (lf 13356032135) (lf 7822338313941447966760) (lf 13356032135) (lf 13356032135)) (node (lf 16980091053) (lf 1071934784021987342) (lf 16980091053) (lf 16980091053)) (lf 16443547845) (lf 3539313)) (node (node (lf 1515671) (lf 9298059838636526469184) (lf 1515671) (lf 1515671)) (node (lf 57729796874249) (lf 134151559610406) (lf 57729796874249) (lf 57729796874249)) (lf 132507192090799) (lf 900812289282998307)) (node (node (lf 8560118005452542083208) (lf 1130512368188047382) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 132505178579145) (lf 7852597305) (lf 117660831105102)) (node (node (lf 65424633159703) (lf 140754334384208) (lf 65424633159703) (lf 65424633159703)) (lf 6510321749) (lf 3506485) (lf 131953475846196))) (node (node (node (lf 11610988677) (lf 7896026213243641315372) (lf 11610988677) (lf 11610988677)) (node (lf 1441187618913452064) (lf 1153056754067488782) (lf 1441187618913452064) (lf 1441187618913452064)) (lf 16040911047) (lf 3539325)) (node (node (lf 1400995) (lf 9298113886230101524552) (lf 1400995) (lf 1400995)) (node (lf 15638012041) (lf 114362363281476) (lf 15638012041) (lf 15638012041)) (lf 141303419363565) (lf 1080971124496269356)) (node (node (lf 846771849111306380) (lf 140754334023716) (lf 846771849111306380) (lf 846771849111306380)) (lf 12544308438262509764628) (lf 9445872513900345000124) (lf 1135030259721961539)) (node (node (lf 4362543157) (lf 78074452492296) (lf 4362543157) (lf 4362543157)) (lf 6510338135) (lf 3293509) (lf 123158187999296))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 116561655005256) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12416639157) (lf 9127067656) (lf 12416639157) (lf 12416639157)) (lf 15101321431) (lf 3342663)) (node (node (lf 3154239495) (lf 8265105209906579554348) (lf 3154239495) (lf 3154239495)) (node (lf 1153027620231151800) (lf 135249997512726) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 1908841) (lf 3473791)) (node (node (lf 99517413531813) (lf 7896161338824648720460) (lf 99517413531813) (lf 99517413531813)) (node (lf 1679437) (lf 134154378182736) (lf 1679437) (lf 1679437)) (lf 132507057856721) (lf 107214061289518)) (node (node (lf 61026049777679) (lf 1130531060959739942) (lf 61026049777679) (lf 61026049777679)) (lf 9003002017000365523092) (lf 210014640521278) (lf 95668786282536))) (node (node (node (lf 4630683653) (lf 117661971955796) (lf 4630683653) (lf 4630683653)) (node (lf 417835) (lf 135249057988616) (lf 417835) (lf 417835)) (lf 1925349) (lf 3490133)) (node (node (lf 1225023081257484300) (lf 7822284277342989189172) (lf 1225023081257484300) (lf 1225023081257484300)) (node (lf 97926681079912863791333380) (lf 140750642249760) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 9224444023324234301610) (lf 12885426211)) (node (node (lf 127005875364007) (lf 1130517864806744072) (lf 127005875364007) (lf 127005875364007)) (node (lf 44535523139655) (lf 8560181064089500958776) (lf 44535523139655) (lf 44535523139655)) (lf 139104664576213) (lf 963877534855512118)) (node (node (lf 8929043885775664726162) (lf 2097403) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 15101255881) (lf 3482023) (lf 109962706092076))) (node (node (node (lf 2617434119) (lf 7527091329569755938856) (lf 2617434119) (lf 2617434119)) (node (lf 4094074925) (lf 90169349013516) (lf 4094074925) (lf 4094074925)) (lf 7047258181) (lf 3539297)) (node (node (lf 10256777044238822162438) (lf 7379562420672666271798) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 8486466154191170060422) (lf 127554355527716) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 139104127590605) (lf 15033720928)) (node (node (lf 57728185999369) (lf 16845537300) (lf 57728185999369) (lf 57728185999369)) (lf 7583965263) (lf 135805995245751) (lf 112155421147203)) (node (node (lf 6936804533563976614036) (lf 1130538759554515012) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 12765570287955020955674) (lf 3375405) (lf 123156980039726))) (node (node (node (lf 13490266249) (lf 963862685006020648) (lf 13490266249) (lf 13490266249)) (node (lf 4228309039) (lf 7674593210272011567118) (lf 4228309039) (lf 4228309039)) (lf 7047274567) (lf 3449251)) (node (node (lf 101165137297544) (lf 963875879145553984) (lf 101165137297544) (lf 101165137297544)) (node (lf 114912455614601) (lf 8781587019075087368230) (lf 114912455614601) (lf 114912455614601)) (lf 131957436235950) (lf 954870334661230632)) (node (node (lf 3020251147) (lf 137999849668640) (lf 3020251147) (lf 3020251147)) (lf 1080987069898653896) (lf 206715971502136) (lf 138546787237955)) (node (node (lf 9076653869361651925158) (lf 140754334580840) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 8389369933) (lf 3391803) (lf 12214452278)))) (node (node (node (node (lf 1597573) (lf 138551887888456) (lf 1597573) (lf 1597573)) (node (lf 106115288703145) (lf 90169080578056) (lf 106115288703145) (lf 106115288703145)) (lf 12986944728738600452128) (lf 3490125)) (node (node (lf 95667109314694) (lf 8264961095818015064110) (lf 95667109314694) (lf 95667109314694)) (node (lf 565315) (lf 140748494503968) (lf 565315) (lf 565315)) (lf 108807456308923179341512744) (lf 11544059948)) (node (node (lf 8412526040113757855906) (lf 1008923970718318670) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 100344237589254090412032012) (lf 135255500439656) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 1085498367919587536) (lf 918841538447507508)) (node (node (lf 131403384938639) (lf 1130538757541249062) (lf 131403384938639) (lf 131403384938639)) (lf 12618104422856248672326) (lf 141304224686273) (lf 109962437656616))) (node (node (node (lf 13221568645) (lf 123159664394326) (lf 13221568645) (lf 13221568645)) (node (lf 1548459) (lf 8560117987306438590472) (lf 1548459) (lf 1548459)) (lf 1925351) (lf 3490135)) (node (node (lf 945853788350218387) (lf 7822320306140008218676) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 8412634141899923931268) (lf 140750776483872) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 68727060930605) (lf 13423108168)) (node (node (lf 8486322021408760414342) (lf 1130538755527983112) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 61028331806735) (lf 8560226106682844512324) (lf 61028331806735) (lf 61028331806735)) (lf 1135041812513980596) (lf 954868679756505152)) (node (node (lf 64325255864357) (lf 1130531062167699512) (lf 64325255864357) (lf 64325255864357)) (lf 1843413) (lf 3211529) (lf 117659287601196))) (node (node (node (lf 10134560903) (lf 7527172394363048755240) (lf 10134560903) (lf 10134560903)) (node (lf 12953559213) (lf 8707800028486463782924) (lf 12953559213) (lf 12953559213)) (lf 15906709733) (lf 3211625)) (node (node (lf 14429642887) (lf 8855337975369133785142) (lf 14429642887) (lf 14429642887)) (node (lf 40136939708425) (lf 17181212708) (lf 40136939708425) (lf 40136939708425)) (lf 8855504637150434525356) (lf 16107044931)) (node (node (lf 128104447402149) (lf 1130534358286712852) (lf 128104447402149) (lf 128104447402149)) (lf 6510223437) (lf 135805928128694) (lf 963882476215304259)) (node (node (lf 9002857884217955877012) (lf 1130537660177088582) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 1827019) (lf 3522861) (lf 105565196386356))) (node (node (node (lf 13624254603) (lf 9298113868637915480104) (lf 13624254603) (lf 13624254603)) (node (lf 12953575599) (lf 130851414065166) (lf 12953575599) (lf 12953575599)) (lf 7986798631) (lf 3219847)) (node (node (lf 14765490316) (lf 9298113881832055013440) (lf 14765490316) (lf 14765490316)) (node (lf 14027399365) (lf 114361557975096) (lf 14027399365) (lf 14027399365)) (lf 62129856946257) (lf 878301994438541356)) (node (node (lf 59926403915789) (lf 138004279394336) (lf 59926403915789) (lf 59926403915789)) (lf 8929188018558074372242) (lf 2072701) (lf 1135023665269669972)) (node (node (lf 9076653868811560468630) (lf 1130537662861443182) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 14832804045) (lf 3408193) (lf 131953610063926)))) (node (node (node (node (lf 1597575) (lf 123158993305676) (lf 1597575) (lf 1597575)) (node (lf 864792845495992488) (lf 6789149491433807593480) (lf 864792845495992488) (lf 864792845495992488)) (lf 1585320401323032608) (lf 3539279)) (node (node (lf 2214715405) (lf 963865983540903982) (lf 2214715405) (lf 2214715405)) (node (lf 1614019) (lf 13959299104) (lf 1614019) (lf 1614019)) (lf 132506789388457) (lf 11677491246)) (node (node (lf 1368103) (lf 9298167936022699835476) (lf 1368103) (lf 1368103)) (node (lf 121510062301381) (lf 134156391448686) (lf 121510062301381) (lf 121510062301381)) (lf 16443662547) (lf 963877534721294388)) (node (node (lf 1071961176664260750) (lf 16845930564) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 16577650887) (lf 141304157569216) (lf 117659019165736))) (node (node (node (lf 11074183301) (lf 138553498501216) (lf 11074183301) (lf 11074183301)) (node (lf 2056383) (lf 7674737322161552801800) (lf 2056383) (lf 2056383)) (lf 1990891) (lf 3490139)) (node (node (lf 1220755) (lf 963869282075787316) (lf 1220755) (lf 1220755)) (node (lf 47834058006599) (lf 140753058463776) (lf 47834058006599) (lf 47834058006599)) (lf 132507057873069) (lf 1335374)) (node (node (lf 22542605918217) (lf 1130504670935449612) (lf 22542605918217) (lf 22542605918217)) (node (lf 1712209) (lf 9076734941847163109446) (lf 1712209) (lf 1712209)) (lf 2023543) (lf 918844288233209928)) (node (node (lf 93091568025198314593337380) (lf 1130538758749208632) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 778333) (lf 3277079) (lf 98967723868206))) (node (node (node (lf 13355835527) (lf 8265042157312772997160) (lf 13355835527) (lf 13355835527)) (node (lf 1548469) (lf 891790796242812942) (lf 1548469) (lf 1548469)) (lf 16443613413) (lf 3408241)) (node (node (lf 1237141) (lf 8855401025763917086774) (lf 1237141) (lf 1237141)) (node (lf 57729796874309) (lf 108862791794726) (lf 57729796874309) (lf 57729796874309)) (lf 7584210991) (lf 16913031292)) (node (node (lf 128105521160329) (lf 16845553686) (lf 128105521160329) (lf 128105521160329)) (lf 7583965257) (lf 7986913385) (lf 1135019267223158860)) (node (node (lf 65424767508519) (lf 1130533262801600592) (lf 65424767508519) (lf 65424767508519)) (lf 2056395) (lf 3375413) (lf 116560312827956))) (node (node (node (lf 5167751181) (lf 8855446054063609479208) (lf 5167751181) (lf 5167751181)) (node (lf 11806208975238779568160) (lf 9003083042754686468110) (lf 11806208975238779568160) (lf 11806208975238779568160)) (lf 15638257863) (lf 3441021)) (node (node (lf 319523) (lf 7822338331533634011208) (lf 319523) (lf 319523)) (node (lf 128106595131529) (lf 134152767569976) (lf 128106595131529) (lf 128106595131529)) (lf 1657386792662138960) (lf 918841537910636588)) (node (node (lf 11068532865973856059404) (lf 17180131355) (lf 11068532865973856059404) (lf 11068532865973856059404)) (lf 12544200348022960848916) (lf 1711436585126035516) (lf 1135024762163740739)) (node (node (lf 3825655861) (lf 140754334679156) (lf 3825655861) (lf 3825655861)) (lf 1810637) (lf 3178821) (lf 12885540928)))) (node (node (node (node (lf 7158066364012550996100) (lf 14362001486) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 499739) (lf 114358336749576) (lf 499739) (lf 499739)) (lf 17248821457) (lf 3375445)) (node (node (lf 2214699017) (lf 7379517383576880857140) (lf 2214699017) (lf 2214699017)) (node (lf 46734412161093) (lf 16509747232) (lf 46734412161093) (lf 46734412161093)) (lf 1049465172316979368) (lf 13087703092)) (node (node (lf 88859811120685952352403462) (lf 16845438984) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 130305886822541) (lf 17181868148) (lf 130305886822541) (lf 130305886822541)) (lf 8389566549) (lf 1135014320561684532)) (node (node (lf 12282405043) (lf 16846258284) (lf 12282405043) (lf 12282405043)) (lf 9076798001593970114710) (lf 3195139) (lf 95669054717996))) (node (node (node (lf 1543577607) (lf 7379508369780556333096) (lf 1543577607) (lf 1543577607)) (node (lf 1126004373065187498) (lf 8707800026287440527368) (lf 1126004373065187498) (lf 1126004373065187498)) (lf 1990819) (lf 3440993)) (node (node (lf 1745045) (lf 8265105214304626065460) (lf 1745045) (lf 1745045)) (node (lf 98531217821735768159698950) (lf 101166076067876) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 132507057823917) (lf 14227767363)) (node (node (lf 57727112241161) (lf 140754333827084) (lf 57727112241161) (lf 57727112241161)) (node (lf 53331750412361) (lf 1153055658985029712) (lf 53331750412361) (lf 53331750412361)) (lf 7986667575) (lf 1080973869248479299)) (node (node (lf 101716973625493) (lf 1130531062973005892) (lf 101716973625493) (lf 101716973625493)) (lf 778323) (lf 3260711) (lf 112161863598126))) (node (node (node (lf 4899282953) (lf 7896125290236420390952) (lf 4899282953) (lf 4899282953)) (node (lf 2072765) (lf 90169483231246) (lf 2072765) (lf 2072765)) (lf 16443547813) (lf 3252619)) (node (node (lf 12416360585) (lf 918839882334961728) (lf 12416360585) (lf 12416360585)) (node (lf 13490512069) (lf 135251071254566) (lf 13490512069) (lf 13490512069)) (lf 132507192058031) (lf 900827139132686376)) (node (node (lf 1044936279962468488) (lf 1130517865746268182) (lf 1044936279962468488) (lf 1044936279962468488)) (lf 132506252353741) (lf 206716105818216) (lf 123151745400899)) (node (node (lf 93696104730989123407855654) (lf 1130533264412213352) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 6510321741) (lf 3522869) (lf 138550545711156))) (node (node (node (lf 13758472325) (lf 8264961094718503436332) (lf 13758472325) (lf 13758472325)) (node (lf 141300197744825) (lf 90169885884436) (lf 141300197744825) (lf 141300197744825)) (lf 16040911015) (lf 3359103)) (node (node (lf 1466531) (lf 963882476215320652) (lf 1466531) (lf 1466531)) (node (lf 8560226109437932765320) (lf 114362497499206) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 132507192107217) (lf 1135001675037114412)) (node (node (lf 1062952877763674276) (lf 16845684774) (lf 1062952877763674276) (lf 1062952877763674276)) (lf 16443416773) (lf 9445872513899808129212) (lf 1135039058432458864)) (node (node (lf 3825639465) (lf 9076437670186895654920) (lf 3825639465) (lf 3825639465)) (lf 6510338127) (lf 3342661) (lf 131954281152576))))) (node (node (node (node (node (lf 1106053) (lf 117661166649416) (lf 1106053) (lf 1106053)) (node (lf 106115288719529) (lf 828737101985218568) (lf 106115288719529) (lf 106115288719529)) (lf 15034212566) (lf 3391821)) (node (node (lf 5301985295) (lf 8855401020266358947884) (lf 5301985295) (lf 5301985295)) (node (lf 140750441922748) (lf 11006148640) (lf 140750441922748) (lf 140750441922748)) (lf 7584161865) (lf 3506559)) (node (node (lf 99517145063557) (lf 9298113888429124780108) (lf 99517145063557) (lf 99517145063557)) (node (lf 59928551710789) (lf 17181573200) (lf 59928551710789) (lf 59928551710789)) (lf 141303419347153) (lf 864790095440904244)) (node (node (lf 11142328850567594852390) (lf 1130533259983028262) (lf 11142328850567594852390) (lf 11142328850567594852390)) (lf 1761367) (lf 210014103650366) (lf 98967321215016))) (node (node (node (lf 4630814725) (lf 123159530176596) (lf 4630814725) (lf 4630814725)) (node (lf 11584834534455200006170) (lf 17180983304) (lf 11584834534455200006170) (lf 11584834534455200006170)) (lf 1990885) (lf 3359063)) (node (node (lf 1225023081257467912) (lf 7896071253637961613364) (lf 1225023081257467912) (lf 1225023081257467912)) (node (lf 97926681115941660810297348) (lf 936857579513495584) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 1941613) (lf 12886237248)) (node (node (lf 6715398561535624495238) (lf 1130531058946473992) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 52232238784583) (lf 7674737355146901635140) (lf 52232238784583) (lf 52232238784583)) (lf 139104664461525) (lf 1135014320695902262)) (node (node (lf 1482805) (lf 1130511270958104632) (lf 1482805) (lf 1482805)) (lf 1843415) (lf 3547567) (lf 112161729380396))) (node (node (node (lf 4764917767) (lf 8264961092519480180776) (lf 4764917767) (lf 4764917767)) (node (lf 8389107765) (lf 114358605185036) (lf 8389107765) (lf 8389107765)) (lf 7315693637) (lf 3162467)) (node (node (lf 12282159251) (lf 8265006136212335362102) (lf 12282159251) (lf 12282159251)) (node (lf 1646665) (lf 130852890460196) (lf 1646665) (lf 1646665)) (lf 139104127393965) (lf 15033172035)) (node (node (lf 10920940896786378424328) (lf 1130504671472320532) (lf 10920940896786378424328) (lf 10920940896786378424328)) (lf 53331750395977) (lf 135805189939383) (lf 112163272900684)) (node (node (lf 9002857885867424759972) (lf 140754334285892) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 1827037) (lf 3391789) (lf 131953073193006))) (node (node (node (lf 900812293645844612) (lf 1008898681950814248) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 516151) (lf 8781397854696597929998) (lf 516151) (lf 516151)) (lf 7047274535) (lf 3506553)) (node (node (lf 12617678988) (lf 1008911876090347584) (lf 12617678988) (lf 12617678988)) (node (lf 15638012103) (lf 1153056755678101542) (lf 15638012103) (lf 15638012103)) (lf 131407344877742) (lf 810742501865848876)) (node (node (lf 11745468587) (lf 2056224) (lf 11745468587) (lf 11745468587)) (lf 5839167571) (lf 2072827) (lf 138551552344142)) (node (node (lf 9076653869361651925142) (lf 1130534364192292972) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 15101305037) (lf 3522875) (lf 116560447045686)))) (node (node (node (node (lf 1138823) (lf 13690847308) (lf 1138823) (lf 1138823)) (node (lf 12953526453) (lf 6789140484234552836104) (lf 12953526453) (lf 12953526453)) (lf 1585320401457348640) (lf 3539277)) (node (node (lf 11678113930) (lf 864786791201767470) (lf 11678113930) (lf 11678113930)) (node (lf 581699) (lf 11140382752) (lf 581699) (lf 581699)) (lf 132506789404873) (lf 11543273516)) (node (node (lf 8412490009117514285188) (lf 1080981565829988430) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 100344827939109294114947084) (lf 17181769832) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 1153054011731837136) (lf 954862087988478004)) (node (node (lf 855780147877691534) (lf 140754334040102) (lf 855780147877691534) (lf 855780147877691534)) (lf 12618104422856248672278) (lf 141304224555201) (lf 112161460944936))) (node (node (node (lf 10000375941) (lf 131955757547606) (lf 10000375941) (lf 10000375941)) (node (lf 2056381) (lf 7305793433487435923464) (lf 2056381) (lf 2056381)) (lf 1990887) (lf 3359067)) (node (node (lf 1220629) (lf 9298059832039456702516) (lf 1220629) (lf 1220629)) (node (lf 8412670170696942895236) (lf 1062963868517138464) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 62129722466349) (lf 13423370312)) (node (node (lf 8486322024707295297670) (lf 140754333794312) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 61028197523471) (lf 1153035866970128452) (lf 61028197523471) (lf 61028197523471)) (lf 1135041812513849524) (lf 1008911876090257472)) (node (node (lf 64325255864341) (lf 1130533261190987832) (lf 64325255864341) (lf 64325255864341)) (lf 1745097) (lf 3293449) (lf 123156845821996))) (node (node (node (lf 11208302727) (lf 900812289685913640) (lf 11208302727) (lf 11208302727)) (node (lf 1581245) (lf 738668406630514702) (lf 1581245) (lf 1581245)) (lf 16443580645) (lf 3309929)) (node (node (lf 14429905047) (lf 918834384776822838) (lf 14429905047) (lf 14429905047)) (node (lf 57729796874311) (lf 8560118002699601379364) (lf 57729796874311) (lf 57729796874311)) (lf 9298226494919463764140) (lf 16107724912)) (node (node (lf 101716168335497) (lf 140754333892628) (lf 101716168335497) (lf 101716168335497)) (lf 7583965261) (lf 1112522164304265398) (lf 1008918473160097859)) (node (node (lf 9002857885867424645268) (lf 1130538759688732742) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 2056415) (lf 3359023) (lf 109963242962996))) (node (node (node (lf 11476787339) (lf 8265105207707556298792) (lf 11476787339) (lf 11476787339)) (node (lf 12819292335) (lf 134149948997646) (lf 12819292335) (lf 12819292335)) (lf 6912794663) (lf 3375485)) (node (node (lf 120958896734348) (lf 8265105220901695832128) (lf 120958896734348) (lf 120958896734348)) (node (lf 128107132035269) (lf 127555697705016) (lf 128107132035269) (lf 128107132035269)) (lf 62129856913489) (lf 864785697394393132)) (node (node (lf 11068316684945203691532) (lf 138004547862560) (lf 11068316684945203691532) (lf 11068316684945203691532)) (lf 1744981) (lf 1711436585663037532) (lf 1135023662652096579)) (node (node (lf 1515577) (lf 1130538762373087342) (lf 1515577) (lf 1515577)) (lf 16980353237) (lf 3506497) (lf 138550679928886)))) (node (node (node (node (lf 1204363) (lf 131955086458956) (lf 1204363) (lf 1204363)) (node (lf 516157) (lf 7305658325498614562824) (lf 516157) (lf 516157)) (lf 15101321425) (lf 3178833)) (node (node (lf 2214715401) (lf 8265105211006091182126) (lf 2214715401) (lf 2214715401)) (node (lf 1630403) (lf 15570108448) (lf 1630403) (lf 1630403)) (lf 132506789159081) (lf 13087653934)) (node (node (lf 30239724216359) (lf 138005084799003) (lf 30239724216359) (lf 30239724216359)) (node (lf 130306155323589) (lf 135255903092846) (lf 130306155323589) (lf 130306155323589)) (lf 16443662515) (lf 1008905279020490804)) (node (node (lf 1071961176664227982) (lf 16845946950) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 14430036119) (lf 141304157438144) (lf 123156577386536))) (node (node (node (lf 13221666949) (lf 138554572243056) (lf 13221666949) (lf 13221666949)) (node (lf 1466539) (lf 8560181037701221892104) (lf 1466539) (lf 1466539)) (lf 1925315) (lf 3318163)) (node (node (lf 12147925139) (lf 1008905279020580916) (lf 12147925139) (lf 12147925139)) (node (lf 98530627489893313900199942) (lf 91270471270436) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 139104127639757) (lf 639043)) (node (node (lf 57727112241189) (lf 1130531059214909452) (lf 57727112241189) (lf 57727112241189)) (node (lf 53331750412365) (lf 1153035867104346182) (lf 53331750412365) (lf 53331750412365)) (lf 974963) (lf 109956397858883)) (node (node (lf 93091568025198314593337364) (lf 140754334187576) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 761939) (lf 3309861) (lf 100067235512366))) (node (node (node (lf 11208417415) (lf 9298059825442386935848) (lf 11208417415) (lf 11208417415)) (node (lf 16980091061) (lf 936826793187606542) (lf 16980091061) (lf 16980091061)) (lf 15906676933) (lf 3457393)) (node (node (lf 12416376969) (lf 8855446061760190873654) (lf 12416376969) (lf 12416376969)) (node (lf 44535120437257) (lf 114360350015526) (lf 44535120437257) (lf 44535120437257)) (lf 62129856700463) (lf 878296496611885096)) (node (node (lf 828755251310133384) (lf 1130504671606538262) (lf 828755251310133384) (lf 828755251310133384)) (lf 7584096337) (lf 7986913337) (lf 1135019269370642508)) (node (node (lf 65424767508503) (lf 1130537660848177232) (lf 65424767508503) (lf 65424767508503)) (lf 1126021967398977738) (lf 3391797) (lf 117659824472116))) (node (node (node (lf 11610988683) (lf 8264925065921484406828) (lf 11610988683) (lf 11610988683)) (node (lf 1441187619047702560) (lf 1153052356020912142) (lf 1441187619047702560) (lf 1441187619047702560)) (lf 15638257831) (lf 3473789)) (node (node (lf 1351843) (lf 8855355999663247949896) (lf 1351843) (lf 1351843)) (node (lf 15638077641) (lf 135252279214136) (lf 15638077641) (lf 15638077641)) (lf 1657386792527921232) (lf 94568939372588)) (node (node (lf 11068532865973856010252) (lf 17181925408) (lf 11068532865973856010252) (lf 11068532865973856010252)) (lf 12544308438262509879316) (lf 14020088509751603462204) (lf 1135024766928781398)) (node (node (lf 4362543159) (lf 140754334695542) (lf 4362543159) (lf 4362543159)) (lf 2072797) (lf 3195205) (lf 116561118134336)))) (node (node (node (node (lf 1409359877) (lf 15033172046) (lf 1409359877) (lf 1409359877)) (node (lf 516147) (lf 127552476479496) (lf 516147) (lf 516147)) (lf 1153045214564942032) (lf 3391829)) (node (node (lf 5435924489) (lf 7527091336166825705524) (lf 5435924489) (lf 5435924489)) (node (lf 46734412128261) (lf 2097184) (lf 46734412128261) (lf 46734412128261)) (lf 1080992019110232232) (lf 12215148598)) (node (node (lf 100617059377319) (lf 1130504670667014152) (lf 100617059377319) (lf 100617059377319)) (node (lf 8707854109071898132676) (lf 17181884534) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 8389566517) (lf 900827140072210486)) (node (node (lf 12148170899) (lf 16846274670) (lf 12148170899) (lf 12148170899)) (lf 15101255893) (lf 3219847) (lf 98967589650476))) (node (node (node (lf 2617319431) (lf 7822230227550390878248) (lf 2617319431) (lf 2617319431)) (node (lf 4362575925) (lf 1153035862943596552) (lf 4362575925) (lf 4362575925)) (lf 8929278100447367282850) (lf 3473761)) (node (node (lf 14295670933) (lf 8855401024664405458996) (lf 14295670933) (lf 14295670933)) (node (lf 1035945575462789314) (lf 107763145932836) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 139104396091597) (lf 14228676692)) (node (node (lf 31338833158153) (lf 16845488142) (lf 31338833158153) (lf 31338833158153)) (node (lf 5436465225) (lf 1153052362060709992) (lf 5436465225) (lf 5436465225)) (lf 7986896983) (lf 1080973874818842696)) (node (node (lf 134702591025317) (lf 1130533261996294212) (lf 134702591025317) (lf 134702591025317)) (lf 778315) (lf 3309863) (lf 11677581358))) (node (node (node (lf 9740205152082650513412) (lf 8265060171711282511912) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1564735) (lf 7305649321597894688782) (lf 1564735) (lf 1564735)) (lf 15369543845) (lf 3375481)) (node (node (lf 1220745) (lf 7822338327135587500096) (lf 1220745) (lf 1220745)) (node (lf 128106595147973) (lf 17181229094) (lf 128106595147973) (lf 128106595147973)) (lf 131957436268774) (lf 918826688060915747)) (node (node (lf 1044936279962452104) (lf 1130531059885998102) (lf 1044936279962452104) (lf 1044936279962452104)) (lf 123159329734856) (lf 1693418338862825528) (lf 131952334995534)) (node (node (lf 135802102669479) (lf 1130534363923857512) (lf 135802102669479) (lf 135802102669479)) (lf 8389402717) (lf 3359031) (lf 105565330604086))) (node (node (node (lf 13758734477) (lf 7896071249239915102252) (lf 13758734477) (lf 13758734477)) (node (lf 141300197728441) (lf 1153055654958497812) (lf 141300197728441) (lf 141300197728441)) (lf 16577781959) (lf 3383707)) (node (node (lf 1351717) (lf 1008918473160114252) (lf 1351717) (lf 1351717)) (node (lf 5302231115) (lf 127557308317776) (lf 5302231115) (lf 5302231115)) (lf 141303419363561) (lf 1135014320024813612)) (node (node (lf 1062952877763674252) (lf 1130504672680280102) (lf 1062952877763674252) (lf 1062952877763674252)) (lf 14295802005) (lf 9335178535360133824700) (lf 1135039055815114819)) (node (node (lf 4362543145) (lf 6124994647185017716744) (lf 4362543145) (lf 4362543145)) (lf 794719) (lf 3162439) (lf 138551351017536))))) (node (node (node (node (node (lf 1204357) (lf 123158724870216) (lf 1204357) (lf 1204357)) (node (lf 12953526455) (lf 1044909887320227848) (lf 12953526455) (lf 12953526455)) (lf 1843297) (lf 3440973)) (node (node (lf 95667109314694) (lf 8855446056262632734764) (lf 95667109314694) (lf 95667109314694)) (node (lf 140750441922744) (lf 828752495148040224) (lf 140750441922744) (lf 140750441922744)) (lf 7584161833) (lf 3539327)) (node (node (lf 125906229469349) (lf 8265105227498765598796) (lf 125906229469349) (lf 125906229469349)) (node (lf 59928820162629) (lf 130857453863016) (lf 59928820162629) (lf 59928820162629)) (lf 141303419314385) (lf 900827139937992756)) (node (node (lf 11142328850567594852366) (lf 1130534359494672422) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 65426781003847) (lf 1720439936224313406) (lf 100066832859176))) (node (node (node (lf 9463472261) (lf 131955623329876) (lf 9463472261) (lf 9463472261)) (node (lf 1564861) (lf 7231952413996934955016) (lf 1564861) (lf 1564861)) (lf 1876163) (lf 3408215)) (node (node (lf 1543675923) (lf 8265006135112823734324) (lf 1543675923) (lf 1543675923)) (node (lf 117111747322053) (lf 1071965570347876384) (lf 117111747322053) (lf 117111747322053)) (lf 68727060930667) (lf 12885450816)) (node (node (lf 8486322024707362447522) (lf 1130534357481406472) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 61028331806791) (lf 8560181070686570725444) (lf 61028331806791) (lf 61028331806791)) (lf 139104664330421) (lf 900827140743299136)) (node (node (lf 31339638579237) (lf 1130512370469748792) (lf 31339638579237) (lf 31339638579237)) (lf 1761481) (lf 3383707) (lf 11543363628))) (node (node (node (lf 4765048839) (lf 7379562412976084877352) (lf 4765048839) (lf 4765048839)) (node (lf 8389107757) (lf 129751768203276) (lf 8389107757) (lf 8389107757)) (lf 7852564549) (lf 3195235)) (node (node (lf 14429642899) (lf 7527172402059630149686) (lf 14429642899) (lf 14429642899)) (node (lf 44535120453701) (lf 134151425392676) (lf 44535120453701) (lf 44535120453701)) (lf 9298240007368016167116) (lf 15033983072)) (node (node (lf 101716168335525) (lf 1130511268542185492) (lf 101716168335525) (lf 101716168335525)) (lf 5436448841) (lf 135805928259798) (lf 954875276826345539)) (node (node (lf 9002857885867424759956) (lf 1130517868967493702) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 1810643) (lf 3440941) (lf 138550143057966))) (node (node (node (lf 9597722763) (lf 8265096200508301541416) (lf 9597722763) (lf 9597722763)) (node (lf 516143) (lf 101164599672846) (lf 516143) (lf 516143)) (lf 7449927751) (lf 3539321)) (node (node (lf 14765162636) (lf 1080969471202017344) (lf 14765162636) (lf 14765162636)) (node (lf 13490512009) (lf 107764488110136) (lf 13490512009) (lf 13490512009)) (lf 1974385) (lf 878300894926897196)) (node (node (lf 11745452171) (lf 138001863180320) (lf 11745452171) (lf 11745452171)) (lf 5704933395) (lf 2056435) (lf 963886874261880899)) (node (node (lf 9076626847213796245654) (lf 1130537662727225452) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 16980386013) (lf 3350935) (lf 117659958689846)))) (node (node (node (node (lf 1204359) (lf 116561923440716) (lf 1204359) (lf 1204359)) (node (lf 12416622761) (lf 8560027915313891016712) (lf 12416622761) (lf 12416622761)) (lf 12986944728738600452128) (lf 3359055)) (node (node (lf 11678113926) (lf 7896071250339426730030) (lf 11678113926) (lf 11678113926)) (node (lf 614467) (lf 828753594659684384) (lf 614467) (lf 614467)) (lf 132506789404841) (lf 13087637548)) (node (node (lf 8412526037914533249156) (lf 1080987063388209230) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 100344827939107644646129676) (lf 134156257230956) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 1153054011731804368) (lf 954862082686738484)) (node (node (lf 1071961176664260774) (lf 12348489755) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 14430134471) (lf 141303419248833) (lf 11274928168))) (node (node (node (lf 11074117765) (lf 138552827412566) (lf 11074117765) (lf 11074117765)) (node (lf 1564851) (lf 7674728314962298044424) (lf 1564851) (lf 1564851)) (lf 1892547) (lf 3391835)) (node (node (lf 46732801122323) (lf 918833285265195060) (lf 46732801122323) (lf 46732801122323)) (node (lf 8412670172895966150788) (lf 1071971067906097184) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 68726792233005) (lf 13690830915)) (node (node (lf 1384489) (lf 137998104789004) (lf 1384489) (lf 1384489)) (node (lf 100949364644900102929465414) (lf 1153055658179723332) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 1103514964915290292) (lf 1135012670153392192)) (node (node (lf 64324987297813) (lf 1130534360702631992) (lf 64324987297813) (lf 64324987297813)) (lf 1843401) (lf 3326217) (lf 131952938975276))) (node (node (node (lf 13355786375) (lf 7822320299542938452008) (lf 13355786375) (lf 13355786375)) (node (lf 16980123837) (lf 9529720846) (lf 16980123837) (lf 16980123837)) (lf 15638241477) (lf 3285391)) (node (node (lf 963870385950048390) (lf 8265060179407863906358) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 44535120453641) (lf 8781541981979301953572) (lf 44535120453641) (lf 44535120453641)) (lf 1957999) (lf 16912769148)) (node (node (lf 128105521160359) (lf 137998775877654) (lf 128105521160359) (lf 128105521160359)) (lf 62128917192777) (lf 135805122822326) (lf 1080976071694614604)) (node (node (lf 1499191) (lf 140754334302278) (lf 1499191) (lf 1499191)) (lf 1728715) (lf 3457327) (lf 112162266251316))) (node (node (node (lf 1155085) (lf 8855401018067335692328) (lf 1155085) (lf 1155085)) (node (lf 1581121) (lf 135249460641806) (lf 1581121) (lf 1581121)) (lf 16040927463) (lf 3391869)) (node (node (lf 6510092321) (lf 9298167925027583557696) (lf 6510092321) (lf 6510092321)) (node (lf 15638012101) (lf 129754720993336) (lf 15638012101) (lf 15638012101)) (lf 62129722695761) (lf 864785690951942188)) (node (node (lf 11068532865973856059428) (lf 138005084799008) (lf 11068532865973856059428) (lf 11068532865973856059428)) (lf 64327135043605) (lf 1711436585663037500) (lf 1135023667417153620)) (node (node (lf 35737953558581) (lf 140754334629998) (lf 35737953558581) (lf 35737953558581)) (lf 1810645) (lf 3522881) (lf 109964048269376)))) (node (node (node (node (lf 1335435) (lf 138552156323916) (lf 1335435) (lf 1335435)) (node (lf 499763) (lf 8560036922513145774088) (lf 499763) (lf 499763)) (lf 17248821471) (lf 3211601)) (node (node (lf 5435940873) (lf 8855401021365870575662) (lf 5435940873) (lf 5435940873)) (node (lf 1663171) (lf 15972810784) (lf 1663171) (lf 1663171)) (lf 1080992019110461640) (lf 12080930868)) (node (node (lf 88859811084653856798556166) (lf 1130484879457419272) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 114912724033677) (lf 17181818990) (lf 114912724033677) (lf 114912724033677)) (lf 16577880275) (lf 1080962877555081268)) (node (node (lf 1466419) (lf 16846028880) (lf 1466419) (lf 1466419)) (lf 16577650839) (lf 141303352131776) (lf 131952670539816))) (node (node (node (lf 13221798021) (lf 8264916056523206393896) (lf 13221798021) (lf 13221798021)) (node (lf 2056371) (lf 9076689871766028861448) (lf 2056371) (lf 2056371)) (lf 1925283) (lf 3375457)) (node (node (lf 1220741) (lf 7896161325630509187124) (lf 1220741) (lf 1220741)) (node (lf 98531217785703672605851654) (lf 6789149506826970382372) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 139104127639725) (lf 1597518)) (node (node (lf 31338833174537) (lf 1130537656284774412) (lf 31338833174537) (lf 31338833174537)) (node (lf 62127843434573) (lf 1153055658313941062) (lf 62127843434573) (lf 62127843434573)) (lf 974935) (lf 954873085252239432)) (node (node (lf 93091568025198314593222676) (lf 1130512371275055172) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 761931) (lf 3162407) (lf 105564793733166))) (node (node (node (lf 13355901063) (lf 918826688195428392) (lf 13355901063) (lf 13355901063)) (node (lf 1548461) (lf 1044913185855111182) (lf 1548461) (lf 1548461)) (lf 15906676901) (lf 3482023)) (node (node (lf 1237129) (lf 8265042170506912530496) (lf 1237129) (lf 1237129)) (node (lf 57729259970569) (lf 127554489745446) (lf 57729259970569) (lf 57729259970569)) (lf 7449731119) (lf 878297596123529256)) (node (node (lf 1044936279962468516) (lf 1130511268676403222) (lf 1044936279962468516) (lf 1044936279962468516)) (lf 101553901350691461298487368) (lf 7986815033) (lf 116553870327875)) (node (node (lf 65424633258023) (lf 1130538760359821392) (lf 65424633258023) (lf 65424633258023)) (lf 1810525) (lf 3424565) (lf 123157382692916))) (node (node (node (lf 13758472331) (lf 7896017206044386557996) (lf 13758472331) (lf 13758472331)) (node (lf 1441187619047669792) (lf 1153055654555844622) (lf 1441187619047669792) (lf 1441187619047669792)) (lf 16577847527) (lf 3506557)) (node (node (lf 1368227) (lf 1080973869248528456) (lf 1368227) (lf 1368227)) (node (lf 14027399305) (lf 17181376568) (lf 14027399305) (lf 14027399305)) (lf 132507192107241) (lf 1008900880973979692)) (node (node (lf 130303739076749) (lf 16845668388) (lf 130303739076749) (lf 130303739076749)) (lf 12544308434414017740820) (lf 141304224719085) (lf 1080987063388209219)) (node (node (lf 3825655849) (lf 76974940848136) (lf 3825655849) (lf 3825655849)) (lf 1826911) (lf 3227973) (lf 117660629778496)))) (node (node (node (node (lf 4630585349) (lf 16107044942) (lf 4630585349) (lf 4630585349)) (node (lf 516139) (lf 130851011411976) (lf 516139) (lf 516139)) (lf 106994141370981130044981282) (lf 3424597)) (node (node (lf 5436088333) (lf 8264961099116549947444) (lf 5436088333) (lf 5436088333)) (node (lf 97926681115943860034904130) (lf 1044936275599491104) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (lf 1080992018976014504) (lf 12214362166)) (node (node (lf 100616656707719) (lf 1130511267736879112) (lf 100616656707719) (lf 100616656707719)) (node (lf 8117504253868195217548) (lf 7305793459875714990136) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 7852433461) (lf 918841538581725238)) (node (node (lf 12282388627) (lf 16846323828) (lf 12282388627) (lf 12282388627)) (lf 14430150857) (lf 3416479) (lf 100067101294636))) (node (node (node (lf 4764803079) (lf 8264952085320225423400) (lf 4764803079) (lf 4764803079)) (node (lf 4362575917) (lf 9076870015751124008968) (lf 4362575917) (lf 4362575917)) (lf 7315726437) (lf 3490145)) (node (node (lf 12147925125) (lf 8855446060660679245876) (lf 12147925125) (lf 12147925125)) (node (lf 963880284776317062) (lf 108862657576996) (lf 963880284776317062) (lf 963880284776317062)) (lf 139104396091565) (lf 14362001475)) (node (node (lf 57728185999397) (lf 1130531059349127182) (lf 57728185999397) (lf 57728185999397)) (node (lf 62128917192783) (lf 1153056760509939822) (lf 62128917192783) (lf 62128917192783)) (lf 7986896951) (lf 1135017065582231619)) (node (node (lf 134702591025301) (lf 1130534361507938372) (lf 134702591025301) (lf 134702591025301)) (lf 778267) (lf 3326247) (lf 116559910174766))) (node (node (node (lf 11342520455) (lf 8855355982071061905448) (lf 11342520455) (lf 11342520455)) (node (lf 4362592311) (lf 8781388847497343172622) (lf 4362592311) (lf 4362592311)) (lf 1892455) (lf 3408249)) (node (node (lf 1515669) (lf 7896125303430559924288) (lf 1515669) (lf 1515669)) (node (lf 14027399367) (lf 8560118003799113007142) (lf 14027399367) (lf 14027399367)) (lf 1080995317913796782) (lf 918841537642201128)) (node (node (lf 1400875) (lf 1130534358420930582) (lf 1400875) (lf 1400875)) (lf 131956429430988) (lf 206716105818168) (lf 131948912164931)) (node (node (lf 135801968320663) (lf 1130537662458789992) (lf 135801968320663) (lf 135801968320663)) (lf 6241820749) (lf 3424567) (lf 109963377180726))) (node (node (node (lf 918828891447050372) (lf 8265006130714777223212) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 106115624304824) (lf 90170020102166) (lf 106115624304824) (lf 106115624304824)) (lf 16577781927) (lf 3408255)) (node (node (lf 29140078370853) (lf 1080976068271784012) (lf 29140078370853) (lf 29140078370853)) (node (lf 15772262603) (lf 129756331606096) (lf 15772262603) (lf 15772262603)) (lf 141303419363537) (lf 810743601377476654)) (node (node (lf 1433647) (lf 1130511269750145062) (lf 1433647) (lf 1433647)) (lf 16443416725) (lf 210014640652382) (lf 1135039060579942512)) (node (node (lf 106115288719541) (lf 7305586267904576503816) (lf 106115288719541) (lf 106115288719541)) (lf 778327) (lf 3211591) (lf 112163608428616))))))
set_option maxRecDepth 524288 in
private def p19104 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xa3415c411781e6045a15ac28d05690aee14682ba8c5f190431746238c8218fa305c6410c45179e320860a8b5f179c2d746018c6a1802304c6570c11170632b85c08b63195c2d845d78cc6175a2f1c6710bc5089633882248c0b19c4302462d8cfa18b22eec67d0bb9186632d8618878718c41e1462d8c5a0f0a317c6330785178e31783c2844b178c1124bfd808e2ff20e6c29503992fb607a8bec97b7011c5ed457b8aca15ea5bdc26b16f52eae1498baa8a9b015c2a6412981ee04a2093c0f7024d0c0614b8300822303d4088410f81ea043a085c0f50215043607a810c824b03dc09242af85260aba251c569094515e62b2857885870a5416141a381f6068a1b5c29906d5042607a81088afb15942be42ab85260aaa154c29305510e6623e8398974301645d04bad85262eb25b8c3f116e1305e18b82aa982b11e45d341e985ce0a541c981e896cb09b45b245bf8bce16fa609c4770a8d2f465e8848a976f0ff45db4bf597ea122a1e7c3cf073530460ea83891191301607b8c04940b11f45024c0f8c721876338861c854b0a2c152411981e60462602c47f1809303623f8546950f015c5434399852a015c1cc82c28c9f010c32742ef889e0df417745e18cfa17841124c0b84a2072a174c1d117f90b0614a847305d20b02503c0f7140d0ab614982ac98130fbc0734c07849a0392235c1bf06fe14ba061c0f308d5029e05380c2950f11cc14a82e5150d2fe614681d917362ff4335cbf90c01191e28a823a883f19ac323841e825703dc09542dd88e60b74227849a97bf03cc01e846b88d62f7a602c1dd0255300e145801f05490bbe14982ee980303cc23581d902312ffe288854685df00d41774bfd81e611b408c42ef85de0ab25fdc5f50bfd2fe631a85bc87970f2c18e4bf78866137a5fac1010c912d7602c8b5c97e711641bd866889c70a4c2714b9b88d20e2415c4a9f8c9a01742d6c6350b5907a623e804f0585079e0f3822f03d12a260138bea950f0e5416142bd852a0af2327c0f3014e074408c80c30b7616ce32785b2839b014c16041c9839a08a40e44a0780b22e6a502c393057928065008a05151204f454f4a058282050c5434a01940e281409f8a008a6303d401781088a5b14c4212852c97e30f8c0398bbd095e05cc5f7c6750b93195c2e445f18a3a147c47545cb8be2172a5f6c45d0221169e1a185a697cf09b40f048fd86860d541a688fc8b8b2f9c2e2408780ce021a5f5c06700fd153e2b285948a97152c216854e97d32bfc58084e915f92f9e338867e8b3b0d342ce468784ae05ea2f2c687044a17c42f24be58d02177e33185de97c709ac26f4be180ce02225efc1d302312f76135827e97b711b415bc28d056d2f6623c84dc97af0a3402382b897ab066c11d4bd381ee11ec21e4bd189c2192230ac1010c2919ee33d867d0c352f3e2a989a0979b154c4eb4bcb85b20b34490466f86e219cc30fc6630c3d19a614982f100560ab228bc43d0ace145c1ea459f8cde167c31c840c8cc319cc2af85a18b4219822fec3dd0ad90a8e14582a2820319a42fe40f181e204025e4c09b014229125e3c2450add2f16145844305a60a8a036c16500da021a5e1c5270af12f061f582a7063d148e292852308792efe29b857e977b091c25785729777103c13a8bb98c7e19042f6459d87c612a45a9457b87e215ea144c5650af215ec288845308790a1e1448227050d166e00a800f0111000e2d580030b3a166a5dbc40f176b16145d9cb4f0c6d2eae22782a88a9b0a545d541df83be15325d8c1a104752ebe0cd81e2975b117401b82aa8a9b14442a64bab872a0b7c1614ba98726153215fc295057d2e9e14a82c096bb0a545d3461196ba18425d3c481058104b607b812c96870fa45a14ba584ae09e2307c60f0cfa18da13cc3ef04f12e8e5cb840e974303dc240812c973f093c14245db8cfa183a2d2c5a50bb52e762b2857a8beb19ac2fa4b9b890204aa312c67d0c49168e2d18610973319c42e24b9796a218e25cac6250cfa19b2315c6410c552e4e1f985f9849a03aa2dac5f90c6a16d25a2c3f316892e3e1fa8b8e972317d4335864a971f096c0754b8d8a3a09142b84b8b849a09fa5c4c48701fe2b0a5c0cb8109e12e1e2eb86630ce5144e2b3851307a92e1633d867d0ba5127e0b2818e893b1274210849e970710b421984dc96af10045ab4b818cf619f432846558b4619525bfcb4f0cd92df620084d10afd2dee125827e96f3084413f4b77841a2d225bac0f901f608ea5b9c16502f92dc62b28259098a15f25b7c48709e52d365a6827296db2d341384179820609440bc45d58ce217525b5c29705320f525b4c36506e90e361b2838c96cf12ac0b94b6583360594128823a969b2d442f545a7848e12ac27886510ca6169c2cf860f0cde15cc1d98b4c96c71f345b0c25316bf02e407445b7889a125a271c4590559138633485b688572d1c13b408f89c210ac271408d811a003404746458d0e09c42f7c5a50bdd17462d285d08b331664322841e96bb195c3414b5b8b0a061c5acc6830b9f195c2e74b5789a216125aac1870ca2173633e85cc96a713c42b9865316a319c43374b4f8cfa19ea5a6c3b706612d2e1058b49849209fa5a3c67b0cfa17a25a2c07d1687095c075441387f6103a13cc0bb01d109de13c821504ed104620983b30821) (ReplayFast.packedGroup 6 0x1f7c62fc3fd18bd32160cb87a319860afc3f78605198216342c5880710120f6c2568349190933260b0817299830afc3f7824f19820fd42bc4cc187ea0afc3f7824f1981330e0378b8e998314642ea82bf0fde0a1c0f680e9015a06fc3e681b50332330215fc19701de201c1f48b6303f20afa2bac4af07c615d2333c25b173912ee1f18bbc857f1e8c66183e9047e0afc25284bb1016096c3338b9c897708fc13082710bd217ac5a78b5118de2e3440183b3073a332215fc4bb00de2e3c15f4cc38a3a147c4058803178f096c13c44bb87d2087405680e904b60afe40582bf178d087611f84bb0bd609c410f821d02e606d4655c5d70b8d12ee5cc85d50975321618682fd100131ee17e830c8d57146c2af46678b12199a25dc173044606d21b1c40117010afe11f86730cea19e42eb85c90bde09c410f821d02e601bc15f8a5f04a602b43e6851d0369065e1b1819701de201c12b8b45174a0fa43ff880301d22d8c1ef80ad0d56202c290823d03da12ec63d46ab847a07b4642866784c21aac40445a58b4a199a651c61f06e91aae13885e9169e330a0cbcca3101609641b18ccd10121ab435580ef100e2e941f48cab10062d8c074823d03f2147c056826104e217a42f58b4f0b9a17540da8223032e06643ef80c9199e1ee426981850b02044c29981e6999f04845f34ccd999a328c4054ccd86c6096464280ef100d328e1b1824101de201c12b8b45174a0fa43ff880316c603a41f1851b03f22e3405684bb8cf2328c2f7821d04e112ce25d84b30879332e1308ca587fe3292664c5830a6e2012663c537198b09842c14cc396ae2002618c269186133064ff87de86c70d8c3f74cbf969231843ef4c7b848a14842b84653970213c41de8c7b0ca532ee102827e86c72d143ff8ba510060f7c1b181a516c60fa4403834b034a2d8c1f48807169232ec3ef8637197b2d3c65cc3fd18c10d8e5d288030f9a0d8c405852119710d8e3e68b450ffe092c1fa80e901be09fc14382690b1a162c3ef880706c607cc1a58aea99731f345a287ff174a200c1ef824b048a15c433b8cb90c4602b407483e9100e0d2c65dc3fd081132e61ef86730c3e0dd41b28805074a201c1a586730cee187c31183750776102265bc3650a6e0dd433d8582996b09646424cb38206070a658c4d30b0932be22a82ac995b2db42b84c5b87c2157c62d857099570fa45a180e9005a01d4059801a994709146514c8587ce3212654c47b024d199629c858318d61572305c60b0cc9329e0998ad6990b16246424ca58a6e160a651c1b50bae19cc2b84ca1890e13d264fc0b9038d32760818c9b0aee05ea64dc103038932661258c68992f147c2af4c95822a076a649c1990a7204540ed85df0d023182648c5370a722322647c2fd0661323605e81c69917121c2ae4c8980a2006a643c4d3170122ae28d851d1155321625f8b9c990719dc3118408990314e463fcc6d18c131f61f08b8c97032e042c24c7b8c0a0c3263cc2670f7131de1278c6898eb135c2c24c738cfe31c65a88b8c8c231614308833098df0f8428d857098bb31741854c6d8abe31ae2d0868098d309ac1424c67815a31961f48c1698c715042c14c6184ca317e29c858298bb01bc50a461384220a1a2e8c5d10c25316e2d086728c5718ac3424c598bce19da62bc6730b42158a62ac6750c120c325a4c26903fe2d22084c03302112a0608e818c942b0fa42fc42bf87d203aa02bc057057d27fe1348207050527f654089ff008e01144fe49ff9502285402189fe950300ec01e803f1501314e2e7818698a311b408b4c4f8152068a60ac053182930761b78c1c8c7f1174175863e825301440944c4d8ba606d2625c4330a5d2fde2168bf6989300bc086439188ba0e42621c0331885145628a81a2983700cc22d81c1021d0b6e16d8c1a988f007c02e44238866108c2974391806e0ab21c7c391071e0f525fac46109da0c9c5fa4c45889e0bb431f44e3806a138a31fc0310c7d310e0a88451094706ec087444988920a8a0e6c47303990bfe17f84a29883074442042e185ea12720e6c2e1039930fe1348b4a86c30be41b04bf597ea0ada61ec2a31722122a0a4c14900c90f0e30f83c29877116c0874c39833609b40f240ab818e02aa2dac26b169503c622480f10b6a0a9261bc45d021d30d622e810c8583013c1604c338172094c5fcc3f301d104a60c58128959f2fe456741df88fe077a618c20704fd30be20685e30c7130b62768ac49857066c0e14c299576155c564438187020aba613c46f089613dc24c4c2587e6305a611c30717893086181829e959f00845674c1f8a22304a60ec4470549306e1be82ac983311c424d46638cc62b0404c8a84982f093407446639582198c5264bff88e22ffa338c67115752fee1f980e691e70dbc479461997f60ae22fbc6190bed138e1c084e297f32e445df4bf1977e110c011864b0bea0a925e1c463056d2efe221848a8cd719ac5fe4acf86122f1252ec26b171519f633e8a5d06562b3a5cdcb8318252d9e2c7828694bf0fa4073467d86520c9c52f4671958604e455a412988f604a2161c4810585198e04c8a5a8cb711cc1614657848e2fc2320c24716cd18fe1498c168c6b011c5fc4633851a2e6a174c04705d118c62b28bc285430ffc5df429f85160a7a08dc28b054103ce079811a8573)) (q (ReplayFast.packedGroup 6 0x2a72694c1fd04ed346e1eb8b6083af075c0c2407d80fa34a20a2c08d149d016e02d848902890606111818103b5316e28d8c5a98b312ec62c8d1a9a63299c5af8ad097d7021c0028bea9a5f14a40e34d1d892a347268dc3e3095e346a696c1f50fd134a61f980ec81d7063c6948192805b03a401680ea9a57097c3f44c0580a23012694c051025500b6016807e9a4f03ac074802d17d505e608a8a8c80db01b40438178948302745204d25949e0abe3e18085103900c601882ae95630fcc558831901d5348e1af8a929a43013409248fd86be23f45824d1f854e0c7268ec11d00c6056a68dc07318f70ce463d4d1984ae01f40be4d1784ae01f45b94d158bde09d21f5c4a907d5344e12980e889b705940bd44d989b2136c21e4c8784ce321a332c2650cc933de2328cf69a230f641ba4bf5859a2fd2567c2d3159d05d622c81749963099c658419580be0652672c33519c92d6e2008b5a82df07ec0b74c9b84a2326a078c02501e10aa613282a8889300942244c51808e314260ec0231839077e1cb81de85b700d416d4a05852a2812319c0450c6506e61268278815306e4054438188b20e0261ac03718691076127841c99bb0fd466e42c380b20b0a5f6c03717d9317e62f816c98c703ac674807e97cf04745f342a987fe318a0bac2a907e605d2687c3fd0819075e5a785850b020efc0eb85e09a1b094c13c4b9f8b162e7a685c40d1766160a540c26d150132260c7819300ce3222684c24118dd341e260817c8a2b13142bd40a9815214521c0c0350701298652d8a61026627e2682c3930a95340e2bb8d01883616425e8c5f519fd045e5e8811685db0194070815685570bb41554cff88860a8a5d1cba30ae533ee0178cfa99fb112c67a4cfb88ae05dc0864cf983060cb43de4cf388b233ca013c02700c933de21f813b091533d6280849899e70bac1bd82a899e300fc15c42ab88aa0aaa677c1dd0a910c5622a82eb05570c5415540a78076029a676c39303c918c61f682550c6133ae07c80f7031933a65c7802d1999339e1498297063933961ed8c7a99c70ff465c8bb308192d6e0b0808516b5338621684210a5d2d6e13384d716b52cae08e8be702b608d427e818e82eb116427182ad00f603b20b8c175043205c251ccb2b14720b2c5984191823a064266fc11f03cd337612d85788ccf0fd43334ccd87ea333266dc0b90391336611f8cc899af19cc2eb81b699ab116c0884cd187ea33420cac209023e05520c8c19504620642641c0bb1811174612985d0977b0f6c6418bbc992f12f418e489b83f207d444d4c6b8b0631ac0fc8c9699a70fa45b04cd18172333612d80e8998701bc0cb4cbf84b62e3c18c857a9957135c0c3416f8a3a091c255856f0ce619d42eb85c902dd23e628e851f11f110761f3841c9947133c089826b031d327e03780e498f3058432b4b7984d62de2629c24f0b1a27fa625c24f17392e1e1088a5c96c709346184b5f80a20492585cca30ce52bce2c8828695df07ec0b747ff8b4a158a3efcaef0aee2bca0dbc24301fe07ec0db47a38c0a187418683c106e9174605c80e48aff061c2e883308aeb09ac5bb456188a6312c265441d8b1a2e721f5c3e30ae50afe29c81990bca160a0d8c06f18a5065e121819903e203fc0d88cab02e9042e1f581ed0ac2202415f87ef16160fac0cb87a30216202c12382bf0fde0f740f683fd083a1f341248cbf16ee19fc1178b510ae2146464f441d83da2e340f981fb0cda1f7c3c58b4f04d230c4114822b0ffe160c2bf8c79099e2d7a1f5c5611012065c3d1810b10160afc3f7841d100e15d41fe83eb0cda2d3c63087df100709a45c547ff8a6614dc0f280cd10090fae2b08809057e1fbc0cb87a30216202c20e880707ba091c5c68bbd18de1ffc40183eb16c515d61ee8247041a084410387cd0f161f7c0cc80ff0a3a2e345c381b2883b1e8c123858f16ce083410882070f9a1e2c3ef819901fe14740d985d30bae2d3c33985750ffe0d6c1f2841d07ee3182585cb67100d15860cb87a30216202c12382bf0fde12ac58581ed19861f340ff820b0fbe1e2c29c8487199a16842b04ccd8d0219cc63083b30ae5330e0f684ab048e14742b786730cea175c2e4816f04221e2a642c30d077a10220b7c0ff02de317e11181b298a702b40724b0b857e1fbc629827f04d62c2a629c2bf049a1fba5afc11d031d2cf612682829617065c3d187b902c2042c40584ab048e134c63c8b0b076615cc5a9866d013217340c34b0b89a616145c086830132314a085c2bf0fde065c3d1824f0216090c3e683f516bd08962c58286821732141f88b63190a0afc3f78b3d0b1a201c1f8824f032e1e8c08582110449263e1ec8408844b09fc618825d04d61f7c3dc8c5f033207cc0b0867f131e0892085c1a50b16202412787a30f1612740fd848701fe2c2c566810b1983116c22b857c9617081c56187df021614e421284210a922c2a63bc20d050d2cf664282bf0fde093c2bd84bd07e215e428c8c770f72330c63c82bf0fde2cf414382bf0fde07b410287df0a7231b42c04b3d90121ee4661878b093a121c0478b3c98ef31dc3f74c85857e1ffc642867f1982201c3f7858d049e27fc3ef82650a720a1413587b90b02330e26b88009983321431c867f057e1fbc12783db07fa10241a488090b1631a41428c7904d2) (ReplayFast.packedGroup 6 0x241621684210a51235607a80fb11a923f61208d151a71235621d842914d123166848241169923060778788917f1e240fb87dc91731ac434784bb0da522660fa879e910f0f741ed83d9120921ce0e3851110cf2944697484587f20e2a322c2610c8a3292309c439084e14ba2e2ccc90b8a32c21f5ccb116fe0faa2cec0c90242079a084c52d06622c6a072c531021203922c3c2790a5d145622d852a86630cc446288c08663147445c428380f202dc072421d9792286a0abc1a30475049e0ab815500c6125a049c093024e145447e8830831310040428330824f024c5c7806f199a02b433384a519ba14646688189024e1eb43eb8d350439075e13285410b0e2f9464a41898ff2049e049824f031227fc0eb85151932184c66e8667037233a46668b8f19a2114c25282871876036c0378ce1024e12641c0883910ba2bc44334055824a348402a80e283af024c1278ccd03ae09ac06f8282843314e442241d78126337412789ff199a199c6748cd119aa114c0dc8189050e084406d8ce10a5e049c24c8bf707022c5c26988388313024c12789ff11aa09941438211041a21cc29c81d71932226408a8189121d075e45f8873049e27fc46a88870cce33345c784a5015a330a049c8330126075c4184093812620c43fc82610f5a12ac6ac41ff818a32720ebcb4511f9024e4198287153a075c64c883103fe32a45a287c31026134c1a683e30952194c2ce84f1012608645aa41ff83fe1f0c2698b451026167412287d683af20c454e87ad10660a1c0eb87951a321fa43d68833095609946ac4d1983fe05bc3eb41d7850e091c12682050fd2075c63487c283af134c255816103ae170c3288cc9013e13c2649c1f104ce324a03ec25700f922e628d88b8836b12ac68c4163847a06d2038c16300e205ca1dfc2410ae506065a78181077e318228bc47d0a2d35761b2829b06e1356e10882249a3314742b744c189823462198c4d7066135661b1881c8a2b096428a4ba1802e00445d04d4984b208ea249c4931a91355e22b84c6922714ec2af48c58a3e244a44fc8c5113e229a462c1f903e623126aac1a103c506ce0cc81b29aa70474136849e9aa3164464c4d4f847a329a65dc2691975161e1ff8586830306640c0433185fa0ce41984d4b833e07926a3c24b0509060629c8180994f09846534d458bd234f65a78ca48447055c111815a9a6b07e43fc4d258a3e06d2675c4730879333e1b28372913f07d444f4cab8a2233842a44ca984ce09944454ca783f209ca64ec19f17cd088e0148cd4834f088c0d3816c993711440874c5b96fe329261bc037186d315e226852a973f14e46a54ad784d62e7a036ccd100d9295e1308b56832708fc0b9400d8326063c0288be0800b0034002807e8a4f095429383ed0af928fe1298a3e80db20cc0368d32947f02e456b85d080db2d240364145848e121c51f8c6e80db05143f4806d0f5a091c0f68d0d14ae2092624c24917b9051669a825317ba051251fc51b18ad27ee51f832b13f523964728c5911c12fbe07c80f7031d190612384ab0c822fbc2b74ba1811233aa5afc1c314a20432583c04917c12a5622b84c88b0f15042c346598b9619621b1c4d106860d8a095c193031a11ec095462b8aa62a522fbc5f706ad0416315838a817f094c05f810495e708fc13a4af187be194a56bca511892070a547cb5118dd295e29c8c5a94a3070c22d81c68aff099c04284d708020ce417e857e949b181430e830b07820dc250fc24718dd285e0ab815d009a04b2131c3f1097a15f20ebc2670b9a075a0c0c263169e17740c085e09427099c0428caa88930c1c224418789a6061a001c00300b904fe09f8ad69413284c504813f142d287619c80850145194e1a6826709a6194a508c597173906fe1fa8ccd037e15f2308c53915350e061c08ac3194e28721c0c3810276050455a4251880218420bcc0c9199d01b669a825100da05e4105827f041609441178231193a0a1a0bcc20d02f127e65128add02662b2a1c0ca0b026a28420bccb7b02f10abe217843509b905e603687c3044a20c426981790f2a1f0c0e781151a8e049c6548d2108ea287c5788143160d05e65a487e882d3162c078c4bf0ccd01b669e8d4500da09ac3fc406d9a663514134806d041603c45af8d2481e301b41058d4504d205e2036caf31a8a09a45478ba1046208bc128816913f204bc0818c9b02f6070c260845307020a1c280850502ba0134036812d085a0abc2948a5714a6293452a8a5106da0b3407849f99a8a09a45478d2113f12a3e6a2823104a22bcc547810302f635360ab8501050d2a3e6a282690fd22a3c3ca406d809201b26a5c53711a128ce1648a329a8b35141068d3282f31f0c3ca81790fd12a5e12880bf00f20392546cb4f0551293e5468a4f03062a5a698c91b1322050c4cc49f98226049c5af84750f2a0abc4fc4a698a5207124fcc9f91a62050c5344d49891e10f26a3c1f715a1351669e825104fe1fe26a1c4710a912a3e54787c29a830d4c69fc48509e52d661338ca4951f0454547418989ae10040c48b590b0d2a3e0fb8a8e9a7b09bc69a4d159a2a19e269dc3ff1961062626b8085031134e612085709a6b02e46668d349a6f0efc2c14145855e05120c0c1810b0134d669a8832820b04140e1457b897a15ea63ac40118e934d62b58d338b2a))) (q (q (ReplayFast.packedGroup 6 0x19240dd812f0502030a0bbc5690aca2c4449c817715290a06168803d08ca06f44cf855309220a044d0444188860b5c60141bb820e1384324815108ca030c097822d079203d40de848f0526117468184410b7a0aac31f81bb01d91106220899e8b7b16f416c8d15091516f62b483d3079a0f244e389d50a2e2f32247c0c3037a041c27086490b7217d40a8812f0bee123c2de82d905ae26e22dec99308ca122c00f8cff069a265a247c0c3037a041c2de85ad007a054409786350aca26dc4e08553138a270c20d8d05040a1652083c1510186123c16c82d705a206f4335810713260a4c07a88669187154c4e6489b8aa627b2433c56907a60f341e48995133e145c5e7466b9326265c155cbed006f00dc11c822d0555123e09780c302a2123c300c465007a04640e78567132606f44cf86010aa626842a48d0509222652300c64d0b5a18d20dec5670aca06f2248c5650882154c24589a109ce11dc4d1899d0b222fd420d8996891f123c2368996891f18fc498809b12c911b60508964837b06f428a43158ad208e41198479182a06342724151818605444cc42ab8c7e0c540be42818ace151c2a48385039e1802061c0c31ab2056a061cd431322030c6ac822d046608dc236848f08e212440f182ab1136359c140866b0ace08b42b282370742034c433489b9ace226c46488a18a6e27d244dc53913e919ae44d88c303e62282155c0f508a233ac6b48391132a0b3c6b38037047208b411b89d905de0dec1558c45038e05f45f6446d81ea11446758d431322030c2b485671a0610f44ca846d059619ac4d082370466078c0978bdf1a02125429c871c9a03359c4c64bdf83a614dc300466b8ace3402300c66b17ad11b62b3846d1a02270a236c97f08da04bc5ef85bd0c0200fc29b89c50572359c16785071371350e6ac891a9a030e5c2a34ceb8ad2159c14a8cea988f15a41e983cd0792270c4db82950a2d259e08589669823159c2b2852897b311742b38565119527f62ac892892c3155c49549058aca154c4d8837b1209252e2b28d0091a715544ef88cb86f614a2444c56917b118d616b8c4688e70a542b4856701ea10f422d84731752358a239c5671752278215dc2d105ae26da061c237046607846ac812f079a0f440ad8d4312c2117c247849108de11cc1cd80c31ace27d2061c9fd047208cc0c7823703c226444ca80c31ad20aec60889508577074c31a88cb0c9e134c4af40c3847208cc0c780c312a2261c0ea83890c9e134c46940c3818616f430082bb12a5193e29b88888577074c1c482bb11a6193c26882ef129535a66b389cf1acb2714165892c92c303d411b823303c235640ad84511a8615a42b38d03087a056c1e683d1052a0e6c11b823303c235944b08d691ad624ac4e682cb138535ae39181d303b225526b4c91913020b2c4bf4d65852a08dc11981e1025e0b1424a8d651ace26341e683d1052a0e6c4fa81d30e4714dc3914d67845a08cc2b2827f0b2535964be8955134e18d44d94961879a0f4414a839b046e08cc0f0871d0e7215044d9898b03a225826a1c5671a850dfe1bf85289987330c4d98d638ab227c2661c557198535864eb89a98aae26a26afc5571349356611683c91a6b03740744057872a015a697cd2f059a0b4c4db4d2f938e0b244dc4d2188b614a268ec10b12c534664d3804712f9345627689951a1711e44ce4d038ad2159c07a829308ba10f2671c17f09c933562ab89ec9987154c4d84cb7939226ec16589248bef110c22089c08893112418385f6991b093c646414d809a05340324149809a00a40a442bb808a0e2415d42b7858e0c1c22282b700020a8a08bc465022d322613083dd191132a61ec8d0e993b134c5db4b55848e12ac5aa4c95803e111415248c191821e52013c2f7004d2a7e00f814308c62a7c5df4c2187620d741b68c2094fb073c5fe41a9835206ac53e4bd788da2f5a646c58d0af132261208d0f13ee18e43218b510bde34e42aa82728ae3066c1018c8c8adb198469c43058a360f8c1b283f9131e18dc31c861d16a20dc42b8856d04360c143164c758caa18f2635cbb90821317e127858b0af514962088bb9194d12d60fc864485ff12d417f44c3898614942be45e582c217946584b0b98fa14845854c3b84ce27da5fbc2091a392fbe2828d0283ff08240ff4be584ce31d25e4cbef19112ed61218c5e97470ffc65b42bf84ca0afa577c24315dd2d561ee8ba2965709b45954b4d84c231aa591c3fd176a103256ac2470ae102d615487dc815702d40554a1b943604cc56a4b2199721f9a514c481087900c618d8030944f289c1648a28962f2c841658b2295e30ff4662401587fa09845dd4007802a001c03f48dd81ea237256fc3f50af92b3609d897a957309845db4ab7897e149a46ec0f902f50da61ed83d911b902ae1b480aa84ab0fd45c7806718c506fe12a81be9407338c3ee474987b60f643a449f787fa342a10eca03043a2f2404f89f694d30fcc18e445581ea1152528c429086e1332055c19d0155115607b81548063115401848bf917e07f40fa8786941f013c0148064941b0fe42064a09941e2944506813502822822528ca0f028604e45044a0d941a04ec55b4a0f941e2944098813d1411294656f81331455283e5668ab9026e283a520c4610915280e5498a411405243e1ee83db102d) (ReplayFast.packedGroup 6 0x252408781ad06de002c014883d087a249423f81371305007600e81071331007600e8443087e17dc4de8bef13890076170864b0c9219342fa85ad133e04043358049018603d422d8c1b03be11044e1894709460bdc48f803f003a0172251c10109c215a42b386db087a11fc23b897f137e2f6c26b8c508883030c60d845b08c601242b385650a520db415284410002008c15c8917070a0bdc1d58c2085c3118c02480c30ace15944cf845b1836077c24584e7129614a41b689c5129a008c15285fb0b5e0b8449682f7021625d2170c03f0c69077e0618c1b08b6118c079866b0092159c2b282e1136626944a280230a520db415285f30202128c0ef848f12aa0e1402282b88947118c1588049046608dc68c897d057204ec1c2891d0a96035c0f042e18092050c09c82e112320bdc68e42e188b6159c2b282e1125614a41d0848e85c30124170415182162592079c1bd133e19ac4d0810701e626640a8849d92f6159c23f8cee82a306f42fb84e7009212744c9815101be250a24ec4630bea192c245813b12360b864b282f7021503ce08380490ad2159c06f88c308c60b842a38549070a0e5c0e781dd093a011c0798bd709be180c0bf8514893b25fc4a08951183a011430c42e1929611fc4c6847708fe06f402481071296037c46180f3039e152c1c2849d17ad03ce0de894b05c2011c02480f31786127624e85fe85c312742dc40f3808e06f42fb84631296012407984a305c2192c24ec5f50939128e26a89ee85c3128c17b82e113dd230e4dd8949183a17cc270810111a6117c23f8477130627740238bd717b60e14461854a91a7159c2a38549070a07745eb89828947128c24548c3839e135c079466b8cd606f408389990aa6267a335c66b020e18fc4f14867809234c43b8c2f7092119ae2ab89908b7f15942c844a3925a04ec4c6449d93e627140a8894c872300cc251437b8ee213443ac410785ea041a1adc9431836267a170c4d709a623da083c1070a0e268a083c0c309390126162804906f60b845d6810706b615c46b2435b86b60b3c16589b886b7248c163891e820f012416282e1175a041c1bd8921136e0b544e38571139d0b861bd8049020e0b1406182e1093a0e44622899512360b3c4cb42e186f6041c1168233063e0b841ad82850ae3106c2b8435b8aca273c283859285c3030c1bd831f0b7e0d6c17045bf80920dec18f8d650ae315942b8431f81860f4c1e4831f19f60c722b8c5070b210e4606183d307920e4461a831f0a060c821c8c239045a341a1bdc9990092041c16280c3045a0aec61b83910b7e0b441bd83a1139615c42a588c28b7f0aec116837b074224a42b8854b0aa624aa15dc2bb12420b2448f404d8a0a0a12025cbcb12460b444e34049820e030c01485bf0092326c43389c9009a012c4ac8981046608dc070866b134d219e0618049186e00a464d899305922662024c10700922652335c1ed027207440f08786809316fc119804b009a030c11b80490592219c0f681e1120a234c11682370cd6255a482c22d046e25fc335c0dd0cd5234e0e881390f0d219e116823701c203744d2866b97e6071a024c5bf046601240268239031a19ac4cc846f133a24f467c897a8cd716fc00985690ace03d421e8451133116fe01482c501860192161c9c913760b1c4e84107858a041c2df8866820f0b0c33582d90186041c61a8d0311a6155c2a98905037a00dc4ea48d3879a0a5407a83c90ad20f4c22e8517018630d401b89d6820f159c4648107138523262ab8553134a06f44e0486781ea19ac48f845d079a0a541e4856907a6145c49581c1124a0b141c8837b0aa624a2335c2c305ae0b1448d85bf8186283a28ac5bf01e50b0e4cc81c181ea1144675414b8ace11f45d44147940e33b416140c3818607044ca40c38186051c0a580f50556116c28a403b807618d228ac999132215644cf4491821625aa234c01f18450aae2b48567052a28a20e0c4691ab2124448f82ab0186052c4928463028e247409785670aca19ac2ac8929125a145429481c11ace0db448b84e717e119ae061814b1ab211a44928147123a116c4fe44918186052c6ac8469124a051c48e8d0308fe2582155c0c30296356423489250562051c1168237058a0b245e5891f12460aac1c844698562030c0a3814b1ab208b411b849108d20b141678cb707222744155c37b06fa071c155463f845a08cc2dec41b04fe153a0c5c56908f6139426e818b127e0ca44e884ff13c511a6061814b092215a42b385bd08be11a423389e113ba152408e84e48b7b030c0a58147092226ac01f812f0b7a116c22e89df1376155400f866a8b7b030c0a58147092226ac01f812f0b7a26ec00f863f13be1554335c9e1091e0e1467886030b5e017231fc01f0186052c09785690ace159428a852902060db402e85ab0bea325408d89db060613322dec0c30296051c4d585670aca340c23f88d313c1124606184911a0611fc2de85590aae2f644f845bd81861244681847f028e24144d944918186051c4c884910186051c4c985bd05a200fc54f84e71ace27ca2dec03f025e159c2b2845b0c6a16ac2fa852906da1102248c0c3028e15644c8448f8ace3032140c1bd131206ec2a9898a8377159c08340c3818625ea0a8c2c91839030e6ac80c31235041e23e83930a8d030e0a8810709c2)) (q (ReplayFast.packedGroup 6 0x5dc0c68993123634c414581d3091619342d6803b12a60b7c1ca86d90732214420f853d1341074e23084e9087e0124325848b19ee050c08d897c831b05dc09b802109d2063432484e10092246c08d897b027618020c6c0210092246c08d818b99ee25ea0bbc01d132904de00e8995008b030c022411b8902016416f8ba6804300744ca81c113320a542b4856701ea008423c843d09ba115c27f89e8820f2d7418a40f393ce154c0dd8b10804303d401080f3064a0aaa079c0c312f604ec48d804585c6283a010c021003a03d4020c9bd08ae00a64648c4680430084024899d08c22efc273894b1345008602480c30c9617d44cd8cfb1262008467f8303008e14144d14023803a271c0e089d1004600744e381c113a20a542b483d3079a0f2407a845b0a2e06f46b0402393aa154c0dd89d6803b077c2b48029003a11bc26e84fd13450076014899300460c1c184801d0186010467d84f9127501064c98023060e266a00ec01d063e011c4ed80450ad208e411984dd011e11ec0c64023933200a44c9801d063e012406185650886011449e8329008224042ff85f519fe0a7c011851b06b50116061812912f6011409d81391236017607089908053267400e831f13260c9c014805d1336011e2b485651aad00a600e831f1326011c27380f30a1e264c0618cfb0052040618489308053264c19380c3003a0c7c22b899908860ac402488f105f6041c01482a3021e17d40804107818633ec010893082030c9c02482330aca185c1ab840716ee1652079c01d063e264c285804788a20c9c2b48565008e131c4cd805d860e13ac47f404788a201242b4856701ea139c02383070612266c0618cfb026d011e47f88f10e8a123421e4045808a264a020c04106522f0a022c01d063e0a3402480c30ad2159c2b280f5008a008c023844501e6114402e83071096218436f86dd054610f42f9845f08de11c4246885f09d6129c4f685350b3101760798451008e11140228023003a0c7c02480c301ea041c608836d054a17cc2fd81010b5e017449182f901ae30644ad863313ad017601f805c820f02b42b48567079215941e8838313aa0adc1b781d310d61b8c254843d091a21a2079c047008a008c056801d063e012406183c90aca0f44079845b0706041c231811b13aa0dbc435885909522fc208dcc2317220e42083c9d113be0c1c1b7885881e7011c22280450046007418f828d0092030c2b485670aca03d4079810713a20c1c43086df0dba0a8c42f84a7087a17cc275845f09c227742cc8bd308ee260c4f0853f17f9041e0798047003a0c7c06181df060e13bc42f40f3808e11140228023003a01242b3856509ce2664231848b17e2192c1b6836f0bea308c0794047808a007418f80490ad2159c2b2804713a6115c26384e7031627442318bf106da0dbc079c52913a9011e022801d063e03cc08d8177020e030c184885906de279c0238c2713bd05de00e831f01e6046c02280c302ee0c2442c836f133d05de022801d063e03cc08d8463015a0124061822d0aca08dc1918c1d06de154c2f9886b10b22fc4080851d09ce0cdc41e817717b612740e3411b8ace159469040f3808a02b400e831f0092030c1e483d10706116c0de80f302360e7c1ce884b10a60cd4426411b8092030c08d82b90a6e21441d4886d066a218a15cc53710b5046e4d08bff133103ce1b685690aca118c5f884e709da131c4f489ad13ca16442ab839d183e2c42022c01d063e0124061804506da077c07980210612212c36f811b073e0ea42f985f510b62174270864b0a6e0ae417482e108c62b3c19f885685d315a42b3856501ea114421e8471091a131c58842b980920e4415c82e193c2123c2a58a7d130503ce0ef80c31286306c022836d003a0c7c02485670aca0b8417480f3094a0c1c425829f073e0ea42fa885b0c9614dc1c889e313c21644609850a8723118c2778bbe81e7030c0798391064b115c4cd40f38186306c19182e1064a33ec0794325935a15644ed43238186279c67d893685d3110c22389de85c3041c15cc4510092030c2b485670aca03d4183884b0dbe0e7c1d4843d10b611c424685370b2227d215bc565109e0ad628d8854808b01140efc01d132d074e430851b10b1062e28089d8808b01141838309020d04de280893a820f030c4988cfb133503ce49989370ab224d2022c943003a0c7c15880490186212c42c80451886036c17d4045803a0c7c061856510c2146c4a180c3003a0c7c2b2886107c2012460d8569122a01144ef846301e6279c67d8457098e24dc2738ace81e7110c23184ef0916192c32485f50202308c15b8001064a0c8c15c836507862da2023c9eb064e215a022c9b101861b7c2b48567046608dc07a8451087a11d423881e3131227c40e98842803b011400e80f3008e03cc31f40478ab226d2022c66b020e27844dd80f30092159c1198237008e10842a38549070a0e5c4ae81e1008a1dc44924045808a012400f886700ba16a408082b9056a119c0c589dc808f19ac08389e101e626ec00e8049018615a42b380f503be011c23f848f087a219c1d386da808f26ac02480c3046608dc4c18047124a0bdc06b895d03c2219c6204047808e007c09b82e10b520172170c4e105d2034c4ae41df935626ec28c80c30ad2159c11683c9046e0f4407a81c70706) (q (ReplayFast.packedGroup 6 0x15441be8106808f0d6c5b58415080600a412680e9007a10bc14a84390526143c143828501c2310c1348547008e12541be809116522aa45998a3705aa042a048c03d162a004c00c809114de0cb435b4107802610bc0968019012200f414a8b3f167229e467c8ae4808f004c00c80910d6e011c36b8b5b0da9011e009842f025a011c01e8295055e19f401e82950266041c56942af885e10e42a3803d06fa27ea023ca1b158100f621a842f055e011c363803d0b1e0e520a3c5890af600b201ec0470d8e0e941d58cd30c260e6401e8cdd028e1cc43b78775072e1c6a0a3c1470733011c3638cd3075e0eac1d287270e6e1c1c39c83978a6e0ffc5a64147808e1b1c1d58cd30c260fa401e81470277105402ec05d027500f602386c707d20abc14a829309fa00f41168d350575051e02386c70756334c30982950526051c5978b3b058e2cda1adc233045a0a1219fcad1026a2bb2023c0470397072c05d8ccd0549011e1ad8441008e133c3a4833f07310d6e1ad82af15ae0e5a1adc39704d611041fe804700260064044835b049a111c0b28b7902550d6e170835b0811111e1038b7a8883011c01b443f86960d44399443d845e2dda1bfc37f0385107e5968b35059628f21e1c29505260d1457e8af905922bea1cccab90d510a661e2839a83970a4c14c80bb03950e5e21a842f09c90e5601484e4808f00ec15782970526011c53484f91609011e157803b086a10bc27f835909ca011c014833e808f0abc27f842f086a139401482af09fe13ec33384cf072a0f745db8261008e1c9a1cac0470e8102760a3809c87231a3c25586d281e703cc3bf86fd095a1d521bec5390e450dbe00e817a85770aec65b435b8c722d4445c433f81de1aa2023c293008e2a8a192c35506a21cf218fc29505260c7c51c82c906470b44517431f852a0a4c592804116610c56304863c84e72ee4139430788120ba6638863885c712f433342e187ba0f6c3aa42b987f61ada15bc3410ec90ad61f98b6a8557199c12d8355156103c60788b8e854b109c21c852b1a1a14a214fc51f16d10a061fa825b0cce15ec140411787e2045a140c4bf18c507de12d83f50032318a0e3c1c7162e28aa0f2c4bf1895077e25f84da83bb02b460b41bd84c206f2078c00b0032317c2c580f100fd074e12d80ec83970fbc1c141c7944e0b4416b8b1e8383146c0c541bd847a351465341bb8b2e024a0d7c1f7022a2b820c6c5391631062e1208cac82fb09145b68c7c82ef15941fa8b6a828f146c0a34047852a2aac02382c91565017602e8b6a828f1474388405d846e08b400e8177028e00744bc8293138a0a644a6838300b9051e00e8979052a273c14980dd01be35944da89750356042c1d3814682ef072c06f81c4828f10bc21c854711421c4a09dc297053227cc1ea41398c722d4463e41378696103a08dc4e706bd04665d98408822f0a5c1498c96820f041c196832714c5041e571832914c904065a284c881e703cc3a884af0df103ce25484ab0de5030e6078372813b1dbc28f871a80bb0dbc0d7871080930f946734047953a0b142178427092e141c5494045885e109c24b404185ae28ca01ec419082e2daa01dc3410d6d00de1a586b0805309346344023891212143cb402187ce323200ec021003a030c61a8037132d008600e80c3186e08b411b802100462fcc1be80e1038d008e00e845d0cd2008648d80c30042266c67d809d12610086236891b0186007461a84a5047208b40be8b07127a02644b2401d82ee07044cc80f502ee0074155845b133e154c0dd89a0803b264c010801d0092008c0bb81c1133213bc23485f50c96062a00ec99b007600840618cfb020203d40bb84570382007401489ba8077264c0bb81c11332008c00f817700420ccc18f804908862f142f985f509c2192c01d803d008e01042738a40807b00ec0bb8023008a2614232803d0232073c29c814b162101160bb80f50556116c079403b82ee070401180f51332266c09d8457055625ea011c01d004607044ca402382ee008c4cc803b1235010614a85690ace03d422b8d0b087900ee00e80f500820084199831f0092030c119823705ce07a402e803b01ae042c5038309129e231c4b181d912e100ee02480c305ce042c4b68cfb125d008e0248023007601141738490808b012402282e712cd01160618233046e0114503805d83d2035c07081e4808b0084183829506660c7c02485690ace03d44ce8479087a116c022898907920f4417380dd12820e0c4794045808a04e402e404588ca11e4277843f0ad2122c32585f51846000467181168077008c14a85690ace03d4492892708f210f422d89290aa606ec4954023923601240108333063e13ac26784a50666264c285830705ce23d2010c17703822664011801d007600844db89bf111213fc4e240218076008c0108569020e0114493847909ba13fc4964107803a248402482f7021625a2010c1770076008c010843f0092030c08381bd023627ac09b84e7129627ba09bc565026e261c09d8cf70c9617d416f82b5192904de50381dd1135046e2b4847909ca13740bf84e702362b340248281007a045a083c03b00460b7c08382df090601240618233046e26bc0a181370a9a051c0f0895f10820754239413788fa335201dc023004210fc2418049018612842748461026e) (ReplayFast.packedGroup 6 0x2c26c41378016148a06bc00b0511006e005801a80af1644049404b934607dc09d813702a218fc0258057009608cc11b81e10296035c0e5817713ae0b4c4e1417782ee0b4c4d441778396357a06bc04b046608dc0f0814b1985012e11b822d0096120c0c18bf30ace08cc13f80d70a9e078466185490a9610841ce8668826f268c0fb813b16ba08b4119813702ee16f40254177826e04ec24181f7003a0574698856510aa268c116823304fe153c423826107560e94427885118b6342209bc9a303ee04ec00e822d046608dc31f817704fe153c06e81c30756042c09b417796ba05da0d5c365027b0f84585413b933207dc4d185690ace15946ac813b18ae15c46b38251003a26444bb81ab1236265c09e81c484a3002c22a8492838b20ec16a82cf13260b744ca413b803a08b411b813b038908e61d28546835700744c889770356267a0b5c01d12ee24c40b5899a843b205c12387a483ef08b41e480df01d1072e2b3856508b2232a0c1cd2f058505de4cb82cd132905c600e8976829b053426b84d1112d053644984d3121905062388546827f14e4420413b803a159c1168565046e11341bf8c56826f1594296896f11f222ac4564117844e03a2044c341082501361aa8bba807b03fc0b84013817232ca005c03d0026002c130813b0d8e04dc35683a10d7a0f6465489f70c6e14cc0a68b4f019a1adc19d8be50d2a013434d823d0a4901361018c38807b050409d86c700160ae466286850c46004c130813713ee10441ee8333087e0c9408b82b680330d442084013827e05dc02683a702761b1c15c800b00261d640c18b47198d004e00c8013011204dc01e4183801604dc69486e082ef04fc09d86c7057204dc199835902ee103c31b8b4f074e002c09d86c702822bc209fc13f02761b1c1ec83ad0d7905de09d86c7075a1d220a6c5390d4104fe005826102761b1c09b83a71a1e2c8c31b8b4f027d050629b86c0827f04ec363800b0572331c1bd4137826e04ee66983a50396002c35e86c1072e1a6a09bc6c701de002a024c61f0c0d00f601e80488263146c1f08ba2825b01bc0b8400b80161aa2086c631156e165a023c34f006f0464658400b8372002c5a280470d8e2d8c01b410787fa32c2079c35504ce327204dc26b093d00de01b86a119722ecc04d40f195b6060c58a409d87fa04da048c11919710176338833f026204fa01dccb9004b2ecc4c7400b8016109c012810d00760ccc02386c7037201741528091013a1b4c1ee868f15aa19dc311809b8d7a0ff44c74091841a336a012cb870076011c217842700160064012807f0ba20444048835e804b2e1c01d842f084e002c6198111004a02461088b63050e141c50b4025804a0ad41fb805d170e00ec19986cd0722321c34a405d8372093401d800b00322e3c1fa8cd100fe0c64309857c808b099c2f2403b808a00ec0128047056a0e9c202404d852a0a4c24a806305f501260248091155e0cb452a4049807a0244193832914b10116356804900ba0114026831e80bb00ec06e8c24809b011c363833b069e1d82024c03b00920a5c1498a69049a0fcc02386c701d203741a8829505260c7c280841e8093011c363803b18be0a5c14986f10e820f741238a69094a15cc3368b4f008e1b1c1fe8c6116c61c7201dc0470d8e013421f803b15fe10d42138049099500ee04d84a5007a2fa404d804d007a129401d80f100ba011c36383c30ea103c62c585088077026c01d80f28137129402680470d8e00f42178427013614342c582e1093603c437e83fd081218dc31c8b4f16a231845c686eb187e1b9a078c0470d8e026c252803d0a1a162c0268427085e126c17080f10eaa0ff420486370c722d3c5a88c61171a1c7c61f870a81e3109c026842f0136129401e850d093612bc2c580470d8e0b841fe84090c6e2d3c65c8725040a200a04dc04d008901763788733095a1cf2026c435084e013402e84cb01362bfc08380f115f9041e01e8b0081e3002c00c807f09d21d4437c80731489026e005801900fe0be421a842700ba132c02681f701e6292c51d809b1559017602e800b003201fc10e405d85f200ea026c047006e1b1a024c0f1099900ee01e8435084e143c285858b0999009e13384d7010a0942012c3cd079210bc01d802505ea15c409685b700b9009601d822d0466159421a84270092041c01d801d045a08cc1e482950026002c14b82930642266c01282c500990096181829313260a544cc8995088a007401e801308c625dc4ce802509d230f40978141004e246a083c107079217e2096c22d0466141c14241078016006403f404d85760bb40a6827e80930134264403b932e011c01d86c6808f10d421380470b1e163420c84170836041c264804901e6266c5b541078496011c20b84190b1a163c21a8427020e2d14263410796d608e41b7404787d2011a080c2cd05b228b2048c03d052a2a94529832b154d022e06f8286808f10d4213824d01d2011c04580910202131a048c10702ee100c2138439004211ac59e8269085e0242083c435084e10e41358c99167a13242358020811709340748a15084e002c21c8019020e011c36680130032022c09686b70276021434a413b807a29d2096c4d309a21c0a083c26b19322cf403f846b02760122023c02906b62dac201842f0872011c6a382690123))))) (q (q (q (ReplayFast.packedGroup 6 0x3de1fe840e81eb099c1a084d7176d02761ed809c81af096c12a40d5847e005205ec1610afd0026004814a80ff002409d4065801204da021c00901ad006e004801a802f010c60040118c8e15e2004c0f7017a03d406a805d025e0024008801705da0be40324017802e07f405e401781ee02f407a80d500ba10ec03f80170e5e03e412b825302661bb207cc0d5017a04bc00480fb01f20cac07b80bd01ea035402e807f002e1cbc07c86ed087604ce3828c5701fe0cdc56340f981ee02f407a80d500ba03e446e407f81ee02f407a80d500ba051c03f824b044a140446e40f9828e02f40978431085233d206ac0d5058633445d2820a81ab03540a380bd025e10c403f824b045a05aa06ac147085210ec099852b01aa02f4097843101f203d43978705026a33f419b8ac701fe1a1c376413581aa04cc3978429087614ac19b80bd01ee03d45638ad9026a2c220b5c14704f60a92099c0df199903560a380bd025e10c421480f7087603d406a838119fa05ac0f2852b026602ec15741e5885210ec05d852f05c1078e07f8bb482d703d407b80d5017a04bc1c084310852126c21d8ccd0a5604cc1d682ae81ab05ac13780bd025e084c06a80db04de051c21880f7087603ec2ca83e901d2089c11c81ea82d7036c6664147817a03dc07a89f9028e04bc218842905f2126a08bc3db047a0052068c3dd07f60cec18340bd8d1205ac19982690d1202f421480170876079429583ab055e2c6a05ec689067e03dc07a8155066610c421d80fb002e02f42ca83e9074a151c15381e703c6034408b42a787560a9a19fc6890666005c2ca83ab002e082410782a7887610a429584310876152434e8697054e1ae20b5c0170d120794214843b0a561b3c0b58a98866f1474382433380fe0894108807f0496237407b80f51a990cb629d8a9a865702e45af4325956604d4548408987ba0222190c35516a9082e214843b058602e4294820a838307f40e0431f9a1219b45a78cca8587094c05c82c30ba1079612981e4831707e40c540bd84a602f2176c0f701ea0bb218ec3f10af90c6e21984ca814f0e14053431987ba14743308b8c85c3096c56f42d3840e152a15dca8f0c710106169804085730fc4261421783e631b20dac2430369069e10b81a6856f02ec03e429587ba1e62142c165098109ce139840c844b005c17041ef8aca35220f2c20f0179051e07b831915ba04d45864017802e0794352401783ca051c134801682c707bc0cc8162802f051c3618225050a096c1fa8017052a00b425f88dc852b2d1415c82950e021ba45ad8720852b07d42158cb8844b0a1415b825d01ea077c136868b0d3a08945794285856e0a1411f814705760d0414a868a8577051c3ae86f506aa0a565a28d22850b0974142827483bf09640ef41e5802e0a542c58c5f049e0fd40f2802c852b051c15b86c304d609741fa824f085210ec34886c907fa134c1aa827919a22e042528294856b0ff464342958a5e15f20a3c01707ce096c14a8cb5028d0a162f48b4f050a1aca153c51f03190a56669869704b60a5415384370862137c13c86c90d221ae4269851f16250a9e15b826d19a6096c13c86970d7210ec12d82950862152428f818d0d390a56214843b19a6161a142ca570d9109a635280ef0d8508b646e8cfd063d089665e85e8841703ec07a8c0a8403080414a40bd81f603d405e41d387c2146c2b640bd838602f446a41c587ba34e20c3c3dd0819049e1ee88fc81e30fd40e9407f887601fc13484310a92049c078826b030e082c344853901ee2b6c08a8690830f10ec03f82690862152409380f1044e03ec07a81c301ee14e457a81c501a62a0a093c07f04d21a72078c1270ad603c403f82690d3a10c4214843b0a92061a093c07f04d609a434586cf0d2e1a7434882250d120844218842901ee03d4093422581ee03d408a80ff1569061e295818c824f089409340f18d1608b421d807f04d210c42a4851919ba09a4135851900421b0c12e84370862162c13d8be30d3a14e465c86830b9e0a1407b86ff0e2e05840788186850b14e40f98af4845b1b3c0b5c51d0d2d01fe21480090876005c1528565079208b41e983210a560aec15382850b22012c4cf82af063605ac15a807e86370c841528565085210ec295822d050a0a9c2c8899f055e012c13f83d307920f44528850517820c6c06f8382856b0d6468f42a7854a08b414282bb064210a421d82a50aca14ac1e983c9086e163c02584c913360ad420d831d054e0abc4cf42bb864210a421d82a50aca14ac15d899e86430a94116820d04fd0c7e07b80f5133225dc09a897a856b0ad43bd84ad0ea50ad625784ab0e9d0abe15a851d055d04ce5638ad90266288218cc0f515950bb655d8a1902662b420c9c6750cf217242f78193043e09c2170c43708522d1412b84c711b90ade2b282b68587002400b8bf900fd0aee372851d0df50ae615c868b0d222d6c35942b984da2e8215bc25b16e90ad638c851f0ed50abe28d870c854b09345ba4297866e323a14ac11d175d0a4e1aa8341103d0a2618583c106e5094611e84b4846f147c5d1423398fa2e5c4c741f787f205da0eac4c51a2d07461fe83d90b3e31f20e5c3650816303c1ba41c583aa074456d4183859a0d5c30a8bc282ef0f642064151999a21c2005c00b1791052e00584b28277) (ReplayFast.packedGroup 6 0xa1401480b716c62de410982e915260d2c10542e982ca13fc28280eb02f6108408741e583ca01b445d851d042706e417441e59aa2084c0f242a587ba103c5cb84ba81eb0a9407a882b049a30cc61887d501f21f9a176c53910f103d647683dd01ea223a161c7c1010a206a152c2c305490ba62968a9885872d8c2a581c515350abe29c864e854f091c1fe814a854b237c476888f06960f7420886390c7a2d442d88b8d114a17440378a1d11c50a463e0881118f21eaa05bc0b700f2301a010c5e9169e0082147c5671761008652b881a80070084001428d8f82206c5ad87aa851721f45ad88e284732d1446f813511c508b626a80850b4d03d607a88e2826704cc4684189912a08b45a28907121604d609a8188845b220c5ad890a844b0d041a588fa84372e34459421590c603fc45940278682009a109c3fb1035082e28e88b083cb1eac190882c838b14e43f341158a720454572418b8a3a062a0cfc487036e07ec3ff4137801204da0c3cc6f16fe32e20bac34f1a7d05ae5a881b4829731bc5cb8176828f0cd426b8ab881cb0394542413b8b1e00a2099c54b0c210416061852e806b030c24c403184b600d40ba803101e101ee065807a81db018403dcb8f00ef01dc03d801a8187113422582e0804303b409980210d7e0ff41ee828b051e030c07786a703721aec09d869918661744357806f0459030e1ee840d0c720e8430e810481770ba42064035806a138c65782e08043008409983fd018602b405d828b05221b4435d83d906e6187431c840906960792061cccd0da10086099826f07fa03b40108291051e051c0a580c3199a0e843b683d9185e16544b940c387fa02b405c80bb01861c3c11e826104ea17b4311841106821d5a061c28b0522030a0a5c28b05221dcc6668bc7015a1d9c061c3d9018605da0a3c0ef026504d62d1868317c904ce01086c4806300c41704105828e1aea076c10501da052c0998bc7026904ce010874d02d60fd4010828b051e06e460b85f90ed202b40c3806f0c4204cc304834d061e1ddc252819e830f00841458291015a02ec1b98768829704140768225199a0fe41458291015a02ec09a874706e6187431c82af081103b63688215042603b41fc823905160a3c0a58729069610245de86390dde181412b8c9f0615052e1fc8291051a03bc0c3821b0c6e18e43128b51108a15540e240ed84260854368823900421d34010872d02961da41f780ed041612bc5d286f684170a2c147820b077d03b6010806f00e603b412b86f684270854368823900420a2c1478c0700de0a9c3a68213054a0c2a109c0210372084c3b442a7842a1b4411c82a70d5d0abe1a08742854f0fe4603806f05160a3c116c34b04590a9619c875a84ab187431c834b0811085605c80bb0da208543a3813b0e11085605c80bb0042095410a876884ab02ec1a583050d7508e601083dd07c61d3209ac021026a1da41ef874c842b04ec38a42138c0e187c0a3419f8b16199a09ac3d907b61d1a082c1350da2067c1ee810483d717bc579419f80421de40108c330e2a04ec3b481b902d504ee1f08212826b067c0dc83f316c233340568135020a0f6435d413580420a2c14687690e2a147c082813503d604ea0cfc02102d608540cf83d90209086e148828f081a08e431b821b0c5908e6148828f04e60884617422d88120c54185422587b604120f2c6af0d4e317c1aa86ca82d70854396414b804205ac396413385160a441478254804304cc1f28021054e0ffc11682ae82671abc0108225054a0a2c14881330c0e187c11c413382660894145828f18b9008615283df0d5e089415283e10042317c3684021854a0f841ef822d026608941b681e50516052c3b18743049e008465f81751659052e15383ff02660a34147814b0c36176c19784d10d95052e15382a507c20ffc0998225051a0a3c16186290b460cbc268814b0ef90b0e153828d026908b615382a5045a0f84082422d85860892099c225054a04cc1f0822d05871634368422d854a04cc1f081e5045a1cfc19e8762845b08940108519049e04cc1eb82a507be0e940f2828b051a305c056813b0c36189411681350e9508b62bd822d0e760cf43af4133874a1afc082c13304420412157c225054a0a2c148828d182e093405689ff06e6186c312838b0a821a7a153c3a50d7d0a9611281b90d7509a6242855a82670a44146828f07fe04ca12ac3df00930c2c02483728473319c1b9414785160a440a34225844a1a9a116c35306861cd2109c28b052231f4290866e839f073c1094225874a1afc10ac2610209084e2a5832c83cb079413083a30d7e0416148828d0a6e32941ff8104841719d4304830e83cb0794368820b07c20ea435d420b8d6a0a441478401044a18b4317866d0d0a082c10a8212844b088410d820b0cda2d3c109c3a3194a1afa105cb8d18de1a6468686ba83cb1a9c35a81e5196a317c34686af017a2b5c34941e58d6a1b2c1a181e483d7189430d41e58d961074252828d051e1004268832f0bb61944278419f978e1caa0b5c28b0522146c1f0866f1a1104ce2f1813282970a2c010851918ce04ea0a3c51b07c20dc2099c627026504ee1bb83b506f104de0b28229033e05ec5b9802f0035009e07a83b7004d04d61da83b3026714dc1c5405380a6196a07dc23f04e103e61ee8c731971)) (q (ReplayFast.packedGroup 6 0x136077804c832708fc0c941cb87b2072a0abc259097e15f20a3c3fb0f7904de15284bb095e0ef462a411187b6051a078cd09172e055a019c4d311cd00be0888033005e03c2087c165026d03ae0b2810f01d50a362a18d548507030c24b415b8422056a09bc121026e08ea087c10f09f205ea0d0c123050504de0d08123026d078e1d381e285170f141e5428589a21ef2141c54503cd09fe29c889c84e72e3441440f986820d2c466890101f222ba0f1cb45080e0d7400581e3152509c63e28027103d02163f980850f6d090640c8d09104108e61aa82b4844f09841394225960a29c404b8a24843712dc21182e0842b08541ee87fc842b1f2c5c687fc842717c4454851b1145082e1aa8341069623fa0f7ca3900820c8c59241e386a20d041a588f08317032c0c5407980ea01e20e2c4bf16e5070e66e82e1097e165a0d8c3410696236a0d3c3d907b6203a012c34106962032005c1a704ae09e40128b45036215d40e1800b038a20a2005c4470aea09ac0c48165199a2e3c0f780b30015071620388350a5a1f6c1aa851f06be2c0a0e1c4070ad614b4149835f1606146c28e87d2836303bc0d3825704f22d143fd87f50fe20d540b187fd199a2e3c66880ad00de1f2c28f83d9080e0ff42cb898f0cce18e425287a2834f095c0128279168a069c5bd8575088e05a40f681b10077205c41487ed069600ea0d8c25704f206c43e980f90fc906c61fe8b450a3632043e487e1069608ca0d3c0ef04ae009413c8165168a1fd43f883d906960ff420481a70c6e1ff45a78cd103be12fc65c82e10fba116c136828f0a5d069e12b827901de1fd45a287f106960f641fe823308121f2c31b8b61169e0f2465c8b650fb9062e063801a82c70d241ed851b095217f433986750cee187c304862308120ef41dd830d036234420a6c51f01f732e429c8216804b05340128a971a1a095c5b08cd10172083405585d1078e0f1403a801b0196038c027839b006f10f44394025829a2d140dc816302d200943dd880f102a0ff407d8106804b06e41a583db004a209c1fe80370f7d00961a5818b034e1ecc1fe8025020d069e1ed834b199a02b428f83fd131e18e430e8379053606361d3810a83171f1409a881e82c72d140a681b9110e058c0bec81706960ff42048637169e32e45b187ec82c705345a281630f9e03e45b187e082c705340dc834b07fa058c3df82330f65058e0a681b906960ff409a881904661f420abc3fb066a263a0a8c335004a2f9204dc34b07f6026c307898e829b2d1407787f10f6e050609a87f2827b0eec09e401384ae004a054c00d015200840458ccc815300845b180a8822f06840a040a9801a00842c5858d0372045a034c02d00d208ec0548c4f05c2109418d411790560ff44168b21104603ee1aa802481cb059411d800b80162e0c627406788222ecc083402181ca00346668b8f015a01bc08b80210b120a04171866719ba019c03484a50a321fdc3d5881b1022334c5e387d510460f7c63d86070c1a175c2e5816319b200f43f387c115021e4a010c11701ca1fdc41687ab19a61f540fc8261004203ea08bc00d01ca32d43fb882d19a61f5411e81f904c2008413841038b120b8a07bc51f0ac50396072882a81eb2e640d340e581ea040c07b87f701ca003413087ab15e617b43118ca9022d04ce1a08410822f12f43d58823047e0eb429388050faa0d442924103968a03de3fb80f7001a089412d8cd104f2045c09980d481ef1fdc11280f707b6204207bc00d04b215ac07b80150c6e190c11e8b4f0bde2bc413b81ed0faa071405c81fd0336070c081815082670f641ed8902822f220408b887681cb0394415407980f2006a072c0e501eb03bc3fb40e5905a00342cb82ab06aa348a04dc3fb010a135414b409184222d9a028c3fd0121003641780e5001a03d402881b919a6093450a8c6502762d140c58b7900de02b404d88bd12222214437824519ae31ba04dc18b0f56091c25586410ade087c33983630bae22cc0db886280a3039400680f504d606e41f48cd3049a2854632813b031614b4059813317c2349c0288165088e026c4cf8b8302ad04ce0dc818b026606e42968b7b042629b406d8095144103d6072800d0372334c2968cd30372062c04682c314ee163c047814d14e500363fb80e501ea0984669824110361f5420081f902fa09c441185e904f2320c5a7822704561614267800c8267206c4088c590f5503d607a80e519a604cc5d2828c8267098409983e11045049e0fd81e281cb082c093826f01ca09ac0dc824d04fe2d8c5bb82d311a20cc4296818c8417049c13780e504d6093413f8b6316ee07b40e283190fa9062e28e851b116d049e41587f704c203bc120812704ea17b40c586231a1a022428d890883170f742f585ed16a2188c044821a8313095c141413383161f52072c0e501ea06240dc81330f821eac411824702c2146c63782910cea19dc1f98b93186617243118c1700de1f54296816d015a02cc09e80ff00ee0eec3c9898f00be0284510403b87fa00ea0f2c21102b104ce1ee8b4510220d2c1fe84090c6e2d3c65c8b630fcd03d6447828b0472223a072c0f51a6603945b1813281cb0794105826b049a00a45c58b6316ee2de4169821301ca2a6c176828506820852142c2d315362a4c283862a841707942ba824b04d6) (q (ReplayFast.packedGroup 6 0x1fc2082c019002a2e3c5e38ccd015a1fc404d80f70fea02b40378049031903de3fa87f1004201941ed87cb04aa0a7a076c51f03f6122407b81b681ab0f6c03287cb0fee1fec3fa83490525034628f8d5c811331643f9406587f21fda01cc0a30072000a00ac06500321e94077809b0f3a08f41ed801480cb019407783db056901261ed83450536022431c8409077a0eec02440898c0a1874144406580ca006404d87cf02fa07e413b85ed0c460e8440782d302ed019601080ef0635016e00c809b080e0cba00cc0d50f42026c06880d50032016c3fe80890fe5016e31c8b510429006607680d101aa0ff402d81770fea0eb400c87ee80b703543f980d504b6098c113802100f618dc5a78cb90fba18f42e0809b0f9600bc1a08b5b0f6e09b402d8209023a04140d0828d03c20ae4032807f05fd016e3c4805b01fe1fbc1ac8ac0820b09b4104811d051a0414111405b8f1203fc0fd805a844f18dc5a78cb90fba18ec2d0809b0f96146429b8b590abe156c3db81ed03f6120c3c4811d044504ce10482a481db03541fe80d10136101c3e587fb06aa0c843fe802f0b2e199c66e84a50a32321c3db84110c6e18e431e8b4f1732175432a8cb915de13d43ee87890906121410481ff023a056407687ee81ab0354068822702661e9a113c0d501a2190c2f7809b1a9e1e7209cc13903ed065663787da81ab034404d80d5032a034411f826118d609d206ac3fd047e0f6406a83410fa207e411340d587b203520cac34106a220641d6880081a3034407787a081a303bc1fe809b0f961fcc1a081950ffa08cc3fa83ad01a2042a0cac0ef0682026c3e58407178e33345c7802f0fea02b405983d90812147c03b863900a217543ee81b7032a2302157c7bf18fa03c20f8cb8d0fd9041e3ec810701e100563d383410029075e0f881d6852b0ff41ec8293843a102212fcccd015a0a7a10ecc0f053d07ae28f81ea8403099c11b41eb83e6244a04dcd1b0135072e1068bdc83631f740e587f282fb03bc3f8409b813607ac6688c331a1a0ff40be80ef036105f607787fd0f420a4c3fa409b986634340be856b034a097c005809b070a0fe45b18295040210241a0821c852b0abc3d3425f8ad6101c12f417d99a230cc0be4293848e0aec204428b8cc22b52120c241131d097e10682c3050d09262568349052610220f5cd0d03d5090663a84f483d706940f5809b07f233440a3840d0c6e2d3c5ac800a83d734340f540bf84a6083c05f801d1855080631b8639169e2d4410084bb0fc20aa440842018fda0aa441741eb99a2092405c82530482083c10081eb19121fb20f5c24919a2090412980b9041e080412f828b04be07ac0a38d0e83d707ac321428b8f621ea444c88c4817f083c129819b03fe0c340bc80bf00350926668857504921ff2100c19b10e60802120ccd1052a0a2c10681ed07421744619806f04821ff43d087f1069604da14accd1051608340f682951a1a00341fc8147081a18e43218b510bde34a43fe87f5143e1e82120c24104ed0a5614a83fd081a190c2f782770f110b0e62485948517312419a8cd1080e165445f8aa0819f29a414583ce800f17446198007000a033a153c1a7057909263d082a70fe904661fc8355023234ea0b6cb4f05d904463fa83d905d1026e054811101e205b404d81e301e2092409a87a6849303c41a18c7916b620820b1c98f104e2dbc3c8409b837233440f18249013631e40b1409b906a20a404d8820830f1e7c0c387a882db04440b680f0843b1e9c3f182c3103105b60f1820d049230cc3d2816119a206e405c85d1102e0874407806f18de19d42e4816d01fa061c61587e0855f0ff41ee833e82a3135c269881e822300840a880ef186603c40a88c8901de334440b81111041054661980f10fe20e841fe87f502a21fca120c5eb0bda2d4431181330481052e1aa840e828f0f741ec882881e31ecc005c35b01e2052c61981b90f761efc1a583050f82051c0058bbd0f35052e1ad80f1055e051c123814b03721efa078c35b0f6e343461987bf0f7603c43de435b99a21f1a157c79b03c62d24157435387b60af21a7c267026100ce26b8032867f2f941a0811886770fec19d8408855f152c1578a9a83a714ec0e942bd941a34f431b407d815a01f2062c0c51a9508d63d6833f0fad08c621082bc83c308c411a820903c106ce11e853903662e14662434d8cbe158a07bc5a501ed0d0e2c58c76867f03fc3ca432d83f20cb20aec15d005f096c1fa8cc1005d0cf629b8c6d16b10ce625c852e866f080c19a432f8b2e0cba19ac19b147d0cce1fa8b61178e0cbe333856119b90cb60fe883e86570ffc29b838d172a31ba191cca50cf6333a18ac34d062908ae1ef823682cf08ac0b3802c863709846a28af2861f01cc256830f0b8900f6650865900790c661ef829e862b321c187c3b30ca5058e3d781630f510c360b38296861715945b24293852618f217ec7dd151a18da110c2fd09a22df45ab832f070e08842f142ed85522d643da42e98a6e30ea169c3fb10190b0e1238186856b0d2c06a42ab880e3542152c11d02b10a5e1368bd4821f007408742938caa328212cc3db0c46179c64241cb866a0142033c35500cd04de1ed8136818f0fe40e54013841e004a03dc0c700f5073e1c281ce838b09640e2429183c602a2100c26d0401) (ReplayFast.packedGroup 6 0x84005826100a2009448782bc804b0094005826104de000c203802707b6069c08687ce804f0af40284025804e002e0018b450016000c0288025006a00e42ba81cf0f9100d60b2825716c61f2c00ec0b9040630ac00e8296804b019403e8051004a00e40dc8049039e00d201cc7f1016a2ecc04e402580a22d8c3fe802500710196010800b000601f4033806515ae1f2c1858a0280cb019c005807d00a20fe41058065081e18dc5a782a9016a15d43e440678016000c03e83f504ae01fc56b81df02ae07143f8845b00ea0d2c004806680ff01f4105806500cd01f61ed81a703721fc2033c05107f2103c31b8639169e187415480b50372097c3f2406580a20fe45b187fb0fe21fcc04e83db0c6e18e45a785db044100260b2826d051e01fc0b2826d051e127c091810f001205ea026c2ab000500f644884d11119009e00181bd0521002e013800b0f8e00f4078400b8006009c078800b052206f40b487b6809302740fb880e807b0f741fe80ba804f002c0018291004e02040dc803d121e0ba201ec29104ce2adc01e83530f9d00f617483db037a1fc2013c003168a000c13382a70521002e138802700160d54054804900ce104431e865502ea0e7c3dc402786aa104431b8b4f007a0a82005c0510016051c07980f10f8e04e43df400b8016000c1aa8b710a32009c3df807d018d009e079802707b22062005c04d00160142026c3fd009a03cc032890e809b03c43dd83db009a06e43db406587da101c11c84a50372096c508400b87fa069c0a586370c722d3c5a8806501e6002a032c10700ca32c415787c680cb32c43df83f500c90136130804c80cb06f403281dd0f6d020615b8002809b08f4026407b87f208ca032c3d9043a05da02dc209018a01e40648cde80a30a44001403987ba00e2021c0ef0f6d00f60a880490f8900e61fc8306806b2e5c0f840238332075a010cb450005005605c80be8023159c0084003800606e400a87a9002a000c04d879d0a3e00843d8824516c6061a010c01501361e74001824f186203ec3cf40158136005400180230fa6051c139866d169e2d8c0384015802a000c126802301360fd45c7858b1ab62b5c5ce8cdd13fe0a04229806b0a5e144c1fb80210fa50056001824d0046026c01a87d3028e209c414824306aa12ac0b78b53002a135440c4035800633340598b8f013600bc01187d3104e090c1aa80350f7e0584413835507fa099c65884d3061e1a0c342880f0b9e19543118077030a13cc0b1805f0226120c0f24035904e1f4c5c7806f049a05fc5bc8015007a12941708ce1006a2e22011c023074e010c001809b001a0fe401c8051035608cc05683410696305c1f9880c80a3091c1fc83d9032a146c33986770c3e188c5b48409015a0d2c60b83f30f9d00e601c87da8093054414240438006093c021858b18be33345c78d5b00520a044ff80ad00de0014092806b19ba0fd404d8667097214bc28983f719561464252804900b60d2c4c782590c72176430281b719ca1e3a024c78501e204543e440438006026c02180490a3e03ec5b187ea80930d5404d80030046010c66680ad052a011e1d380a880871f641aa83d900a22d8c3e440238136008c021810b0f9a074440540438046042c001824d01360fd40178b8f008e162c6ad8c5f15ae199c66e89ff1516001425c84b119c20494021849b064a04fc54d4047999a02b4085824d07b21f34404851f06aa104431c85d5010206dc5bc878a8047026c01183510006012428f8047015a305c60383f300de0ff41ec8409046618e40328816808f011c01ccb63007101261ec87db048e31bc33b862306761f42023c13d0465008e0018ccd015a2e3c03780490136008c6ad8c5f0f9e03b43c6402380063334056809b005e0d441ec808307fa102431c80230c3a0a7c054402387b2093466680ad171e01bc02480ed008e147c31d85a10045011e40a878d008e2de43dd4023999a02cc5c78351049a01dc03d8051004608445bc805f01121fac08f815903ce11c41414089808e09a43da853319bd008e01187970f0e156c02382070a6616743c14083999a02b45c7806f009202cc1a883d90fb21f3c24283fd008e014403b8241081203c43e484a50c76048410380c905c216840f385190a6609a2040c10b0f7203cc404407199721f9202dc80f029a1f82023c3fd01e6011c0854039905205343f640218f221efc64987e4802b1efc5bc8790800700543d080150112000c0828073069604dc00ccbc70ff9000e00a801906d2022404d81050042000c1098073069604dc20888eb0c72293414d83a711b1000e00a87f5020a026c00a808900320da4017805b07fa01c4206863d0b6218e41a58073058a18742ea8b990f96147c01c8a4d053a02bc0978063092a000c09981b080071a8c3db80a5014602040418002815f049c3c44071881a18e43fa834b00e61f2c3f7851f00cb0a6c52640398a3e0d9c0578d108043022400a801906d2041404d80d100720194206863b0b4200843e587f503d61f7428f81110f6e14dc5fb855f03f61e2201cc09b00320054044810501a20b141b48065081a18f42d8863917321f2c35187fb0fea03541218073069612b412480b1015e01c401c80a481a30da4032840d0c72187401087cb0fde03443fa4105803200543f84089802a04143fe80190112)))) (q (q (ReplayFast.packedGroup 6 0x77c0e280fd08b601d4004889f178e14641fa821b0a5e0c0428983f700061f5c0d987e8803b2d14008401980060422008c0030f86012440940078022094c00381cb002b00446698007070a006400e8025002a0cda00ec0190022334c1298007070a059400e8025804a152c01d401999a20046003804d0022009c09d81b9142a319403780ad003201445a287db0fb21e743e981310a36087c3204051800e0134013801900220144003804d004e319406f8b7a804f0044026806100ca01840268027168a00445e38b8f020600bc3ce823f0c8a07d40fe87c900b61e12013c011009a009c030805700cb0eac3ed831f0fa5015e0088bc7199a02b402b406180221f2a02bc7cf0fa61f34130829b07be0c8a028c7db0f3a1f4462c87ce804f0ebc0264011802206e4003804d003214b41268b7902760e145b1854b004e147429b8b18804f20d441487990fda0ffc28f848703f6199200ccc6504d6163406f8b3c8023094401380110a3a0ffc3ee81f3190100463fe8007009a00645e38ccd020600443fa80ad0fe20974115402784a2001c02683e900a20eac29b851d048a009c3fa87a103560f8419580ad0516030407481ed03f608a45f3878880a3001c026801904da1ff4008c3e904b62f1c65a81030b12059c0088cdd0672199a00cc537009a0e1400c854b00a215ac2c9851d16820eac296405184a2006429b87fd178e1fd402b87dc8033094402683ab003215ac2968593042609141f480270ff61fd43d0853703560f8463784ab051602b433a81a914be1724096402784ae009a00cc25100321fec028804d0ffa1fd43d08ccd171e00bc28f80ad00b6067c3c4405b800e0e140ff820900b601dc02f81790b3a045c099405b800e07fc12d856504da0fa41c28167005a0ccc147806b06d6105c1ea4051809a0fa40038b430ff60e14028825701d202b45a287f50fe21e2429b851f07be07ec645860b053d01461368d531736016a026c04300a201340dc8003070a00943f4882500af07cc28f83ff18fd015600187ac804716fc2c880231999003e007859b025501465b1804d84a200ca010c4af00e6064c25d40078042001c66987b3009a001c66980210f3a2d6c3e8404d800e00845a28cd30f9e04d43e84049826a2072003c003000e1f0a01dc5951639001e0018021009a01240dc8043041a30cc05c8057070a152c0128061000e038c1d8803b00c6015402840618006083405c83850a9600945bb822f002601543f48051835e1e52024c05700a20124019404d96c6000c01080570086094c0cd8203009a008402180b904a615ac1b688730ad6165429b8b1c80a3000c02840578086000c668883280a3010c129804d84f22092024c0030fd234b40e94045800601b2021c0030fad00f60f981808077000c4678c7910f5008e5c7825b07ea01a2010c251004200f40118c6501be2d9a010c7b700421e845ad87f28043008401d803d806606940108003037215ac1c283310a5a2d8c2a58b19004b000c5cf40238042008c01e87b70372319401287be807b008c010803d0372319405680450086319405681b900420ffc65881ab0cfe05ac3d4404398ca02b40dc8021008601161a7882680872d140108c65015a06e412283ff04ce0fac098880e807b008c01087fb00761e8411687f280770fa412b8ba5004f03a43fa8025815a06aa011c003004215ac02b402184a2009401380210f8e00940138021049a00e42c789ff0fda208426b802301221e6201cc003106500861268b8f199a162c6ad816900de02b433389ff094a00843da8783032e1e6a01ac003107221d40cb888a80433334126858b13fe2e3c3338d5b18be05a425280ad00de06e4010824302c205cc2e185c70b9a187c509880d06322062010c7a70f3e00843c04027804a009c01d80350f8e099c0128027007600d41f98c17015a2e4c0378b4503720ffc41a882900721ec201ac3f3006a305a01dc025004e000c3e1800304ce0fcc60b80ad172601bc5a281b907fe209441887ad007332c428f8237048619fc19e83b901ea0112013c025004e00e43e38025004e00e463280ad0372099c40b822b105100e663280358b1a022a013c003004a20cc00181b90f86000c66680ad04ce204c1158824804b0094013803302061ff2013c08d011e009c0428a6a8067000c3fc40258ffa2f1c66680ad0fe21fd43db83df0401002e0498003801603bc001402189ae008a001c003168a009412580210ad600cc5ee857516c607b407c8003174a078c5a2856b001a0fe41ee84090c6e18e431d8b4f16a216840388c7d060a09fc35540338016000c01280210ad6078c0068033013e028404c835102162d8c29b854b1492288c5378061010d00ce001856b03c600341fc83dd081218dc5b1816c804b00842b5800303c600341fc83dd174a2d1401987f50fe20d2c01240338006002c5a287f10282010a012c07b081200d417e4021804200940018ba5168a1ff45b1803a804b33340568003174a33445a2816903c603da010c02100062e945a281e3110e02a43fe804d106a04643e34021804a33a46668b8f049e15940018cd101660084135844701c90086666802103723344056800303c602a41fe820b00fa102431b8b4f020e2d6414a87be804b33340568003174a33445a28024804f00cc01e40258006078c06a87f08017) (ReplayFast.packedGroup 6 0x296c6028ac8800300341d7800d00022afc17380168003009c55e8ac100060ac401a8663000e000452180e101ba2aec0078009184a2a22000c03700062b0c184802b025230b45628327000100ae00180e100b9001e015802700060ac401a8037000e017a01bc063001900ae1d3800c804f003417880179416014c560400d80062b0c0068ac1009a00dc013400d801a2af400b83170626000c561802b157e014450580dd01cd00ae00b800d157a0c4c1888171071e00ac11882da8057003455e801706260c5c073400d80062b0c0068049004f282c55f80e10055005e00b8a0b01c2000c5618027157a012455f802b83d230a2013c0171416038455d800315862fcc2ac8ac6802f000c5618051001a00dc55f8abd158233cc56380031586154c03b4003802e2afc0258a0b05f2000c0138ac100762af41d5802a804f015c001c04b1416000c0708abb004e141c143800e804f012c50583610007012c50580e10096282c17c8017157e2b0401d8abd17e62b1c1778a7b00562aec0e481ad0742018400180268097014c5608017157e0bd40258abd188a0bbc5fd8c091755015e20d8aca80a70284542401785ca0b0450580531582015c00b82dd1579014e16080751415005e0978a8714fe0b941608073029e2ad40358ac9002e16ec2d981d91416015c0348abd14b60bbc02980a714f501de5028ac880eb073452d8095150901ce5ae815480d70b94502406982a6025c505402584de009403d406798660052032c2c50915016e16282a2801b0b5c006405785aa0032028c2d100190136166800c80970b2c00640498592003201dc2c7001900de16c800c80030b34000402b889e00aa010c04300da00dc00480550486008401d40378b2e16542738036807701b402181f30332174c336804900760ee45c680390022096c1fa81b901d201ec0568d2480931004016403b8cda01b402181f30332099429c82bf0b061a042ef81db022600ec2b58c6f0b2a06e403d403b82be1974328806d008607cc29c800509ce165c004805502c201f4135818f099e3504006803b19161574027848300c6056a01dc51f075a01ea010c2650a722d3c69b804a802b015400a820d19a201c401c8c4918f201f200ac0b91a26334400a803900e20154007802080070acc00640018092000c30b800117a100de2b58004806b0bec01a800c805f0154686807b006e01f42da826b1716013c0f6802f028a00e2017c03700fa09ac5c58b4900da06fc252802e806f01545ad802c803701bc5c98030801b00dc02b801b000e314c1d2800c8037015c08583a5003500de01280568037152c6488a9a801302dc0dc824b0012001c66880b90ba2083405480750156062c00d80e3006e00ea025c53904ca07cc0cc8b4f0bba00f42f0858103b601f40af8ca2800b01ac01c804b19a2002466880110b1600a40028286809700e40358d5b009500c60398070802b0f5c03483ef07e601e40338051002a01bc03b800f0a3600c4009804d074e01941a3829b091229341a6403187e600c202cc203010101462e880108097334400840418a3a2c3a01ac03503de0104080404787c2070201ac1ef006a0b541638a34806b28c41678b26805f09941b1802c800b021412683f50b162e742588579094a317c0178279040e2e3c66680d700de001467080ad01b60494272803500b6012c02c80bd008d00d65308043006a293c04a8050810b037c632405180a2282a041c539042e2df4016400f8066003c0fa806c801f003c0f680818336001c05c82531a1a33440548c2b10e603340f380e3074e0522015c2f300560ab2001c003030501fe0018d2a80fb000c3e1407b8006209203cc00311d101de00188ec80e3000c409406d80061fa2035c003106101a600188ee80cf000c47040658006235a030c0031175017e001886c80b7000c41c4059800620da026c0031091012e001885c8093000c1ab404780062192016c0031039009e00188b4804b0fa45b0801080270024003820f002602e4054819d0ba2062403a80790316017c0714019800e0e940544011800e02a41d2800f800e02a4007802701ba3332007c0070152003c0128595001f00640048ccd171e030c5e38047001e33743338ce10506126c171850309ee035c06f8003009a064444f8af6801f006400782e10a02165a007c019008e2f1c67082830a0e030c2978511093615dc28c8ce9055a33340598009005e2e3c00380a901be034c0aa800f00ee0164067400f8006139c5c7802f04b60fd42b280d7005a01ac1c780111656227c0074031800621fc47288ee8033001c05483a1009200c400c40498b2a00c666680df199a037400380a9001233340598047178e00c4674802f171e0fd42b280d302ba012c02d81c707260e3c035801b00b228240f388c100922a6a02dc003021628044294047800e011a02bc003100d01460018234809f000c3ca404d97d60892025c003065a229c0fd8848801f2bac533800f06522ba2007c0030fbe2aec5758ae714320b5422440098012013464c8b7b16c6095c5bc826b02ca02dc00380a9074a0e9c06f804b199a164411d804f001e068a027c425085a03aa026c00701520e9400e40498006086201dc0cb01ba013c07483c70531002600380a9074a001c0548009004f1654012c3a100310026001801d03aa095c01981bb0386)) (q (ReplayFast.packedGroup 3 0x1e02a80070016006c52384ab171e00e2003c055001e00e4255804100aa003c01c84ab048614642b786750b9200340378cc9000d00365c9800c801f0154127802d16b62f7403e400d80aa01c401884ad062a001a005c001034a0154273800b04f60814011820500da139c005827d001a1464041400d863a00e42558040800f297403e400180aa0694027853101fe0002001c01300ce0042000c0031586003400082f705be0bac5058abf157a00fc221801f000e0ebc31a85ab0bea016c181844308c616b4326811b00c9001e006800105ee282c0018ac302862aec1c0812f05be2afc1d380d901522a1453f80950712) (q (ReplayFast.packedGroup 2 0xc002ccd1008a34346198059002a00244608039006601fc0238024800301540b0800116c601b40028247000e195c6128070800f02b400380b90085001e0cc803d0a3a07cc626400180aa058400d824d005e010c1218007094a05cc2e185c90cea002c01c8b8f000200f465d806c801700bc02181b500a9) (ReplayFast.packedGroup 1 0xc800500fa0014001801d00010016001802904d6001c5a58004800f2d8c01040038022))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19104 : (runProg 6 (evenMask 217) (s19104,get4 s19104 0) p19104).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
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
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h15 h24 h60 h63 h64 h76 h78 h79 h80 h88 h103 h108 h124 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u12 := (R u76 Z565 76)
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s19104 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R Z5269 u15 15) u79 79) u103 103),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1441,(R Z6779 u80 80),Z1441,Z1441⟩,(R u63 (R u45 Z2396 45) 63),Z3649⟩,⟨⟨(R u8 Z303 8),Z5475,(R u8 Z303 8),(R u8 Z303 8)⟩,⟨(R Z1654 u88 88),Z7323,(R Z1654 u88 88),(R Z1654 u88 88)⟩,(R u113 Z2617 113),Z3883⟩,⟨⟨Z906,(R Z5794 u103 103),Z906,Z906⟩,⟨(R Z1920 u103 103),(R (R Z7663 u24 24) u88 88),(R Z1920 u103 103),(R Z1920 u103 103)⟩,Z2877,Z4374⟩,⟨⟨Z1161,Z6416,Z1161,Z1161⟩,Z2182,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R Z5193 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z5290 u15 15) u79 79) u103 103),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u29 Z1475 29),(R (R Z6826 u24 24) u88 88),(R u29 Z1475 29),(R u29 Z1475 29)⟩,(R u113 Z2506 113),Z3712⟩,⟨⟨(R u8 Z371 8),Z5598,(R u8 Z371 8),(R u8 Z371 8)⟩,⟨Z1734,(R (R Z7443 u64 64) u80 80),Z1734,Z1734⟩,(R u49 Z2682 49),(R (R Z4208 u15 15) u79 79)⟩,⟨⟨Z979,Z5996,Z979,Z979⟩,⟨Z1975,Z7691,Z1975,Z1975⟩,Z2965,(R Z4482 u103 103)⟩,⟨⟨(R u93 Z1293 93),(R (R Z6488 u24 24) u88 88),(R u93 Z1293 93),(R u93 Z1293 93)⟩,(R u108 (R u76 Z2272 76) 108),Z3333,(R (R Z5211 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z5353,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u29 Z1504 29),(R (R (R Z6934 u24 24) u80 80) u88 88),(R u29 Z1504 29),(R u29 Z1504 29)⟩,(R u49 Z2524 49),Z3763⟩,⟨⟨Z512,Z5645,Z512,Z512⟩,⟨(R Z1814 u103 103),(R (R Z7504 u24 24) u88 88),(R Z1814 u103 103),(R Z1814 u103 103)⟩,Z2776,(R (R Z4232 u15 15) u79 79)⟩,⟨⟨Z1005,Z6184,Z1005,Z1005⟩,⟨(R u8 Z2039 8),(R Z7852 u64 64),(R u8 Z2039 8),(R u8 Z2039 8)⟩,(R u63 Z3018 63),Z4584⟩,⟨⟨Z1353,Z6560,Z1353,Z1353⟩,(R u45 Z2306 45),Z3512,(R (R Z5229 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u76 Z176 76),Z5388,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R u63 (R u29 Z1557 29) 63),(R (R Z7095 u24 24) u88 88),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,(R u49 Z2576 49),Z3860⟩,⟨⟨(R u108 (R u76 Z611 76) 108),Z5720,(R u108 (R u76 Z611 76) 108),(R u108 (R u76 Z611 76) 108)⟩,⟨Z1850,Z7586,Z1850,Z1850⟩,(R (R Z2837 u103 103) u127 127),(R Z4284 u103 103)⟩,⟨⟨(R u29 Z1044 29),Z6288,(R u29 Z1044 29),(R u29 Z1044 29)⟩,(R (R Z2081 u72 72) u103 103),(R (R u60 (R Z3077 u44 44) 60) u64 64),(R Z4636 u103 103)⟩,⟨⟨Z1407,Z6668,Z1407,Z1407⟩,(R u45 Z2335 45),Z3589,(R (R Z5249 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5273 u15 15) u79 79),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u76 Z1447 76),Z6793,(R u76 Z1447 76),(R u76 Z1447 76)⟩,(R (R Z2456 u44 44) u64 64),Z3675⟩,⟨⟨(R (R (R Z348 u72 72) u79 79) u103 103),Z5526,(R (R (R Z348 u72 72) u79 79) u103 103),(R (R (R Z348 u72 72) u79 79) u103 103)⟩,⟨(R (R Z1658 u80 80) u88 88),(R Z7405 u80 80),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,(R u60 Z2648 60),(R (R Z4190 u15 15) u79 79)⟩,⟨⟨Z930,(R Z5817 u103 103),Z930,Z930⟩,⟨Z1937,(R (R Z7675 u24 24) u88 88),Z1937,Z1937⟩,Z2887,Z4435⟩,⟨⟨(R Z1173 u24 24),Z6440,(R Z1173 u24 24),(R Z1173 u24 24)⟩,Z2209,Z3304,(R (R Z5197 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5296 u15 15) u79 79),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u93 Z1485 93),Z6830,(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u113 Z2510 113),Z3721⟩,⟨⟨(R u65 Z440 65),Z5606,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1759,(R Z7459 u80 80),Z1759,Z1759⟩,Z2748,(R (R Z4212 u15 15) u79 79)⟩,⟨⟨Z985,Z6020,Z985,Z985⟩,⟨Z1984,Z7739,Z1984,Z1984⟩,(R Z2993 u124 124),Z4519⟩,⟨⟨Z1321,Z6504,Z1321,Z1321⟩,(R u108 Z2279 108),Z3351,(R (R Z5215 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5368,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u93 Z1527 93),(R (R Z6980 u24 24) u88 88),(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u49 Z2532 49),Z3793⟩,⟨⟨(R u76 Z546 76),Z5666,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨Z1821,(R (R Z7510 u24 24) u88 88),Z1821,Z1821⟩,Z2782,(R (R Z4238 u15 15) u79 79)⟩,⟨⟨Z1018,Z6212,Z1018,Z1018⟩,Z2044,(R (R Z3047 u124 124) u127 127),Z4596⟩,⟨⟨Z1357,Z6580,Z1357,Z1357⟩,(R u109 Z2316 109),Z3531,(R (R Z5235 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z5399,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u93 Z1580 93),(R (R Z7112 u24 24) u88 88),(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u49 Z2589 49),Z3866⟩,⟨⟨(R (R u78 (R Z720 u77 77) 78) u80 80),Z5733,(R (R u78 (R Z720 u77 77) 78) u80 80),(R (R u78 (R Z720 u77 77) 78) u80 80)⟩,⟨Z1854,(R (R Z7634 u24 24) u88 88),Z1854,Z1854⟩,Z2841,Z4322⟩,⟨⟨Z1095,(R Z6316 u80 80),Z1095,Z1095⟩,(R u109 Z2122 109),(R u109 (R u93 Z3151 93) 109),Z4655⟩,⟨⟨Z1411,(R Z6688 u64 64),Z1411,Z1411⟩,(R u109 (R u78 Z2359 78) 109),Z3614,(R (R Z5253 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5279 u15 15) u79 79),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u76 Z1456 76),(R (R Z6806 u24 24) u88 88),(R u76 Z1456 76),(R u76 Z1456 76)⟩,(R (R Z2460 u44 44) u64 64),Z3684⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z5538,(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z7422 u64 64) u80 80),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,Z2664,(R (R Z4198 u15 15) u79 79)⟩,⟨⟨Z934,Z5839,Z934,Z934⟩,⟨Z1951,(R (R Z7680 u24 24) u88 88),Z1951,Z1951⟩,(R u113 Z2921 113),Z4444⟩,⟨⟨(R Z1197 u88 88),(R (R Z6452 u24 24) u88 88),(R Z1197 u88 88),(R Z1197 u88 88)⟩,(R u108 Z2220 108),(R (R Z3311 u124 124) u127 127),(R (R Z5201 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5303 u15 15) u79 79),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u93 Z1490 93),Z6842,(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u113 Z2514 113),Z3737⟩,⟨⟨Z479,Z5619,Z479,Z479⟩,⟨Z1765,(R (R Z7467 u64 64) u80 80),Z1765,Z1765⟩,Z2762,(R (R Z4220 u15 15) u79 79)⟩,⟨⟨Z991,(R (R Z6056 u24 24) u88 88),Z991,Z991⟩,⟨Z2001,Z7770,Z2001,Z2001⟩,(R Z2998 u124 124),Z4548⟩,⟨⟨Z1328,Z6524,Z1328,Z1328⟩,(R (R u108 Z2289 108) u124 124),Z3395,(R (R Z5220 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5376,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u93 Z1531 93),(R Z7072 u80 80),(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u113 Z2552 113),Z3826⟩,⟨⟨(R u76 Z593 76),Z5693,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1828,(R (R Z7567 u24 24) u88 88),Z1828,Z1828⟩,(R u63 Z2795 63),(R (R Z4247 u15 15) u79 79)⟩,⟨⟨Z1030,Z6244,Z1030,Z1030⟩,(R u8 Z2048 8),(R Z3051 u127 127),Z4608⟩,⟨⟨Z1368,Z6608,Z1368,Z1368⟩,(R u109 Z2323 109),Z3543,(R (R (R Z5239 u15 15) u79 79) u103 103)⟩⟩,⟨⟨⟨(R u8 Z250 8),Z5406,(R u8 Z250 8),(R u8 Z250 8)⟩,⟨(R (R Z1628 u24 24) u64 64),(R (R (R Z7117 u24 24) u64 64) u88 88),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,(R u113 Z2603 113),Z3875⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5753 u103 103),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u108 Z1859 108),(R (R Z7639 u24 24) u88 88),(R u108 Z1859 108),(R u108 Z1859 108)⟩,(R (R Z2864 u24 24) u64 64),Z4332⟩,⟨⟨(R Z1118 u24 24),(R Z6344 u80 80),(R Z1118 u24 24),(R Z1118 u24 24)⟩,(R Z2157 u44 44),(R (R Z3181 u61 61) u64 64),Z4680⟩,⟨⟨Z1415,Z6704,Z1415,Z1415⟩,(R u109 Z2363 109),Z3620,(R (R Z5259 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R (R Z5285 u15 15) u79 79) u103 103),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u29 Z1470 29),(R (R Z6818 u24 24) u88 88),(R u29 Z1470 29),(R u29 Z1470 29)⟩,(R u108 Z2473 108),Z3691⟩,⟨⟨(R u8 Z362 8),Z5577,(R u8 Z362 8),(R u8 Z362 8)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z7431 u24 24) u80 80) u88 88),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R Z2676 u124 124),(R (R Z4203 u15 15) u79 79)⟩,⟨⟨Z960,Z5980,Z960,Z960⟩,⟨Z1966,(R (R Z7685 u24 24) u88 88),Z1966,Z1966⟩,Z2946,Z4462⟩,⟨⟨(R u29 Z1255 29),(R (R Z6472 u24 24) u88 88),(R u29 Z1255 29),(R u29 Z1255 29)⟩,Z2235,Z3318,(R (R Z5206 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5335,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u93 Z1497 93),Z6857,(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R u113 Z2518 113),Z3759⟩,⟨⟨(R u78 (R u76 Z497 76) 78),Z5633,(R u78 (R u76 Z497 76) 78),(R u78 (R u76 Z497 76) 78)⟩,⟨Z1789,Z7495,Z1789,Z1789⟩,Z2771,(R (R Z4226 u15 15) u79 79)⟩,⟨⟨Z998,Z6096,Z998,Z998⟩,⟨(R u8 Z2034 8),(R Z7796 u64 64),(R u8 Z2034 8),(R u8 Z2034 8)⟩,(R u63 (R u60 Z3006 60) 63),Z4568⟩,⟨⟨Z1343,Z6540,Z1343,Z1343⟩,(R u45 Z2301 45),Z3500,(R (R Z5225 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5383,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u93 Z1535 93),(R Z7078 u80 80),(R u93 Z1535 93),(R u93 Z1535 93)⟩,(R u113 Z2556 113),Z3832⟩,⟨⟨(R u108 (R u76 Z601 76) 108),Z5715,(R u108 (R u76 Z601 76) 108),(R u108 (R u76 Z601 76) 108)⟩,⟨Z1837,(R (R Z7575 u24 24) u88 88),Z1837,Z1837⟩,Z2817,Z4273⟩,⟨⟨Z1039,Z6260,Z1039,Z1039⟩,Z2068,(R u60 Z3067 60),(R Z4628 u103 103)⟩,⟨⟨Z1380,(R Z6628 u64 64),Z1380,Z1380⟩,(R u45 Z2330 45),Z3569,(R (R Z5243 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u78 Z290 78),Z5448,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R (R Z1632 u24 24) u64 64),(R Z7172 u64 64),(R (R Z1632 u24 24) u64 64),(R (R Z1632 u24 24) u64 64)⟩,(R u113 Z2613 113),Z3879⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5772,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u108 Z1864 108),(R (R Z7644 u24 24) u88 88),(R u108 Z1864 108),(R u108 Z1864 108)⟩,Z2868,Z4356⟩,⟨⟨(R Z1142 u88 88),(R Z6400 u64 64),(R Z1142 u88 88),(R Z1142 u88 88)⟩,(R Z2162 u44 44),Z3207,Z4703⟩,⟨⟨(R u60 Z1426 60),(R (R Z6736 u24 24) u88 88),(R u60 Z1426 60),(R u60 Z1426 60)⟩,(R u45 Z2383 45),Z3639,(R (R Z5263 u15 15) u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5270 u15 15) u79 79),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u76 Z1442 76),(R (R (R Z6781 u24 24) u80 80) u88 88),(R u76 Z1442 76),(R u76 Z1442 76)⟩,(R u109 Z2409 109),Z3651⟩,⟨⟨(R u8 Z306 8),Z5494,(R u8 Z306 8),(R u8 Z306 8)⟩,⟨(R Z1655 u80 80),(R (R Z7341 u24 24) u88 88),(R Z1655 u80 80),(R Z1655 u80 80)⟩,Z2628,Z3884⟩,⟨⟨Z920,Z5796,Z920,Z920⟩,⟨Z1924,(R (R Z7664 u24 24) u88 88),Z1924,Z1924⟩,Z2878,(R Z4392 u103 103)⟩,⟨⟨Z1167,Z6428,Z1167,Z1167⟩,Z2187,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R Z5194 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5292 u15 15) u79 79),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u29 Z1477 29),(R (R Z6827 u24 24) u88 88),(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u113 Z2507 113),Z3713⟩,⟨⟨(R (R u8 Z377 8) u24 24),Z5601,(R (R u8 Z377 8) u24 24),(R (R u8 Z377 8) u24 24)⟩,⟨Z1735,(R (R Z7452 u64 64) u80 80),Z1735,Z1735⟩,Z2731,(R (R Z4209 u15 15) u79 79)⟩,⟨⟨Z980,Z6000,Z980,Z980⟩,⟨Z1978,Z7699,Z1978,Z1978⟩,Z2978,Z4492⟩,⟨⟨Z1304,(R (R (R Z6492 u24 24) u64 64) u88 88),Z1304,Z1304⟩,(R u108 Z2273 108),Z3335,(R (R Z5212 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z5354,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u29 Z1505 29),(R (R Z6947 u24 24) u88 88),(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u49 Z2525 49),Z3764⟩,⟨⟨(R Z536 u12 12),Z5653,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1815,(R (R Z7506 u24 24) u88 88),Z1815,Z1815⟩,Z2777,(R (R Z4234 u15 15) u79 79)⟩,⟨⟨Z1009,(R (R Z6188 u24 24) u88 88),Z1009,Z1009⟩,(R u8 Z2040 8),Z3041,(R Z4591 u103 103)⟩,⟨⟨Z1354,Z6564,Z1354,Z1354⟩,(R (R u45 Z2312 45) u61 61),Z3527,(R (R Z5230 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u76 Z187 76),(R Z5391 u103 103),(R u76 Z187 76),(R u76 Z187 76)⟩,⟨(R u29 Z1564 29),Z7099,(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u49 Z2578 49),Z3861⟩,⟨⟨(R (R u76 Z612 76) u80 80),(R Z5726 u103 103),(R (R u76 Z612 76) u80 80),(R (R u76 Z612 76) u80 80)⟩,⟨Z1851,Z7608,Z1851,Z1851⟩,(R (R Z2838 u103 103) u127 127),Z4288⟩,⟨⟨(R u29 Z1050 29),(R Z6300 u80 80),(R u29 Z1050 29),(R u29 Z1050 29)⟩,(R Z2082 u72 72),(R (R u60 (R Z3078 u44 44) 60) u64 64),(R Z4643 u103 103)⟩,⟨⟨Z1408,(R Z6672 u64 64),Z1408,Z1408⟩,(R u45 Z2337 45),Z3591,(R (R (R Z5250 u15 15) u79 79) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5275 u15 15) u79 79),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1450,(R (R Z6794 u24 24) u88 88),Z1450,Z1450⟩,(R Z2457 u44 44),Z3677⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z5527,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z7410 u64 64) u80 80),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z2651,(R (R Z4194 u15 15) u79 79)⟩,⟨⟨Z931,(R Z5823 u103 103),Z931,Z931⟩,⟨Z1946,(R (R Z7676 u24 24) u88 88),Z1946,Z1946⟩,(R Z2889 u88 88),Z4436⟩,⟨⟨Z1193,Z6444,Z1193,Z1193⟩,(R Z2210 u44 44),Z3305,(R (R Z5198 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5298 u15 15) u79 79),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u93 Z1486 93),Z6833,(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u113 Z2511 113),Z3722⟩,⟨⟨(R Z455 u77 77),Z5610,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1761,(R (R Z7460 u64 64) u80 80),Z1761,Z1761⟩,Z2749,(R (R Z4214 u15 15) u79 79)⟩,⟨⟨Z986,Z6024,Z986,Z986⟩,⟨Z1987,Z7742,Z1987,Z1987⟩,(R Z2994 u124 124),Z4527⟩,⟨⟨Z1322,Z6512,Z1322,Z1322⟩,(R u108 (R u76 Z2281 76) 108),Z3352,(R (R Z5216 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5373,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u93 Z1528 93),Z7011,(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u113 Z2549 113),Z3794⟩,⟨⟨(R u76 Z547 76),Z5668,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨Z1822,(R (R (R Z7511 u24 24) u64 64) u88 88),Z1822,Z1822⟩,Z2783,(R (R Z4239 u15 15) u79 79)⟩,⟨⟨Z1019,Z6220,Z1019,Z1019⟩,(R u8 Z2045 8),(R (R Z3048 u124 124) u127 127),Z4599⟩,⟨⟨Z1358,Z6592,Z1358,Z1358⟩,(R u109 Z2319 109),Z3534,(R (R Z5236 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z5401,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1581 93),(R (R Z7114 u24 24) u88 88),(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u49 Z2590 49),Z3868⟩,⟨⟨(R (R u78 (R Z721 u77 77) 78) u80 80),Z5736,(R (R u78 (R Z721 u77 77) 78) u80 80),(R (R u78 (R Z721 u77 77) 78) u80 80)⟩,⟨(R u108 Z1855 108),(R (R Z7635 u24 24) u88 88),(R u108 Z1855 108),(R u108 Z1855 108)⟩,Z2843,Z4324⟩,⟨⟨Z1114,(R Z6328 u80 80),Z1114,Z1114⟩,Z2133,Z3158,Z4666⟩,⟨⟨Z1412,Z6692,Z1412,Z1412⟩,(R u109 Z2360 109),Z3615,(R (R Z5254 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5280 u15 15) u79 79),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1461 u124 124),Z6807,(R Z1461 u124 124),(R Z1461 u124 124)⟩,(R (R Z2461 u44 44) u64 64),Z3688⟩,⟨⟨(R u8 Z355 8),(R Z5560 u103 103),(R u8 Z355 8),(R u8 Z355 8)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z7426 u24 24) u80 80) u88 88),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,Z2667,(R (R Z4199 u15 15) u79 79)⟩,⟨⟨Z936,Z5845,Z936,Z936⟩,⟨Z1961,(R (R Z7682 u24 24) u88 88),Z1961,Z1961⟩,(R u113 Z2927 113),Z4448⟩,⟨⟨(R Z1198 u88 88),(R (R Z6456 u24 24) u88 88),(R Z1198 u88 88),(R Z1198 u88 88)⟩,(R u108 Z2223 108),(R (R Z3312 u124 124) u127 127),(R (R Z5202 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5305 u15 15) u79 79),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u93 Z1492 93),Z6848,(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R u113 Z2515 113),Z3739⟩,⟨⟨(R u78 (R u76 Z486 76) 78),(R Z5626 u103 103),(R u78 (R u76 Z486 76) 78),(R u78 (R u76 Z486 76) 78)⟩,⟨Z1770,(R (R Z7478 u64 64) u80 80),Z1770,Z1770⟩,Z2764,(R (R (R Z4222 u15 15) u79 79) u103 103)⟩,⟨⟨Z992,Z6060,Z992,Z992⟩,⟨Z2030,Z7774,Z2030,Z2030⟩,Z2999,Z4556⟩,⟨⟨Z1329,Z6528,Z1329,Z1329⟩,(R u45 Z2297 45),Z3427,(R (R Z5222 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5377,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u93 (R u78 Z1532 78) 93),(R Z7073 u80 80),(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,(R u113 Z2553 113),Z3827⟩,⟨⟨(R u108 (R u76 Z595 76) 108),Z5694,(R u108 (R u76 Z595 76) 108),(R u108 (R u76 Z595 76) 108)⟩,⟨Z1830,(R (R Z7569 u24 24) u88 88),Z1830,Z1830⟩,(R u63 Z2796 63),(R (R Z4248 u15 15) u79 79)⟩,⟨⟨Z1035,(R (R Z6248 u24 24) u88 88),Z1035,Z1035⟩,(R u8 Z2049 8),(R u60 Z3054 60),Z4614⟩,⟨⟨Z1369,Z6612,Z1369,Z1369⟩,(R u109 Z2325 109),Z3563,(R (R Z5240 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u8 Z263 8),Z5408,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨(R Z1629 u64 64),Z7167,(R Z1629 u64 64),(R Z1629 u64 64)⟩,(R u113 Z2604 113),Z3876⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5754,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1860,(R (R Z7640 u24 24) u88 88),Z1860,Z1860⟩,(R (R Z2865 u24 24) u64 64),Z4336⟩,⟨⟨(R Z1119 u24 24),(R (R Z6345 u64 64) u80 80),(R Z1119 u24 24),(R Z1119 u24 24)⟩,(R Z2158 u44 44),(R (R Z3182 u61 61) u64 64),Z4687⟩,⟨⟨(R u60 Z1417 60),(R Z6708 u64 64),(R u60 Z1417 60),(R u60 Z1417 60)⟩,(R u109 (R u78 Z2364 78) 109),Z3632,(R (R (R Z5260 u15 15) u79 79) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R (R Z5286 u15 15) u79 79) u103 103),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u29 Z1471 29),(R (R Z6821 u24 24) u88 88),(R u29 Z1471 29),(R u29 Z1471 29)⟩,(R u108 Z2478 108),Z3707⟩,⟨⟨(R u8 Z364 8),Z5588,(R u8 Z364 8),(R u8 Z364 8)⟩,⟨Z1723,(R (R (R Z7432 u24 24) u80 80) u88 88),Z1723,Z1723⟩,(R Z2678 u124 124),(R (R Z4204 u15 15) u79 79)⟩,⟨⟨Z962,(R (R Z5984 u24 24) u88 88),Z962,Z962⟩,⟨Z1969,(R (R (R Z7686 u24 24) u64 64) u88 88),Z1969,Z1969⟩,(R u60 Z2958 60),Z4464⟩,⟨⟨(R u93 Z1281 93),(R (R Z6476 u24 24) u88 88),(R u93 Z1281 93),(R u93 Z1281 93)⟩,Z2241,Z3319,(R (R Z5208 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z5342,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u93 (R Z1499 u77 77) 93),Z6858,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,(R u113 Z2519 113),Z3760⟩,⟨⟨(R u78 (R u76 Z498 76) 78),Z5638,(R u78 (R u76 Z498 76) 78),(R u78 (R u76 Z498 76) 78)⟩,⟨Z1791,(R (R Z7501 u24 24) u88 88),Z1791,Z1791⟩,Z2773,(R (R Z4227 u15 15) u79 79)⟩,⟨⟨Z999,(R Z6100 u64 64),Z999,Z999⟩,⟨Z2035,(R Z7816 u64 64),Z2035,Z2035⟩,(R u60 Z3009 60),Z4575⟩,⟨⟨Z1347,Z6548,Z1347,Z1347⟩,(R u45 Z2302 45),Z3503,(R (R Z5226 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u8 Z160 8),Z5384,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨(R u93 (R u78 Z1536 78) 93),(R (R Z7083 u24 24) u88 88),(R u93 (R u78 Z1536 78) 93),(R u93 (R u78 Z1536 78) 93)⟩,(R u113 Z2557 113),Z3854⟩,⟨⟨(R u76 Z605 76),(R Z5717 u103 103),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u108 Z1846 108),(R (R Z7576 u24 24) u88 88),(R u108 Z1846 108),(R u108 Z1846 108)⟩,Z2820,Z4276⟩,⟨⟨(R Z1040 u88 88),Z6264,(R Z1040 u88 88),(R Z1040 u88 88)⟩,Z2070,(R (R u60 (R Z3073 u44 44) 60) u64 64),(R Z4631 u103 103)⟩,⟨⟨Z1382,Z6656,Z1382,Z1382⟩,(R u45 Z2331 45),Z3570,(R (R Z5245 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u78 Z291 78),Z5449,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1639,(R (R Z7203 u24 24) u88 88),Z1639,Z1639⟩,(R u113 Z2614 113),Z3880⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5790 u103 103),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1867,(R (R Z7652 u24 24) u88 88),Z1867,Z1867⟩,Z2869,Z4362⟩,⟨⟨(R Z1143 u88 88),(R (R Z6404 u24 24) u88 88),(R Z1143 u88 88),(R Z1143 u88 88)⟩,(R u108 Z2176 108),Z3208,Z4714⟩,⟨⟨(R u60 Z1428 60),Z6746,(R u60 Z1428 60),(R u60 Z1428 60)⟩,(R u45 Z2384 45),Z3641,(R (R Z5264 u15 15) u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5271 u15 15) u79 79),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1444,(R Z6782 u80 80),Z1444,Z1444⟩,(R (R (R Z2433 u79 79) u103 103) u127 127),Z3672⟩,⟨⟨(R u8 Z310 8),Z5495,(R u8 Z310 8),(R u8 Z310 8)⟩,⟨(R (R Z1656 u80 80) u88 88),(R (R (R Z7399 u24 24) u80 80) u88 88),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,(R u60 Z2645 60),Z3885⟩,⟨⟨Z923,Z5800,Z923,Z923⟩,⟨Z1930,(R (R (R Z7666 u24 24) u64 64) u88 88),Z1930,Z1930⟩,Z2880,Z4426⟩,⟨⟨(R Z1170 u24 24),Z6432,(R Z1170 u24 24),(R Z1170 u24 24)⟩,Z2189,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R Z5195 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5293 u15 15) u79 79),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R u29 Z1483 29) u61 61),(R (R (R Z6828 u24 24) u64 64) u88 88),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,(R u113 Z2508 113),Z3716⟩,⟨⟨(R (R u8 Z379 8) u24 24),Z5602,(R (R u8 Z379 8) u24 24),(R (R u8 Z379 8) u24 24)⟩,⟨Z1736,(R Z7453 u80 80),Z1736,Z1736⟩,Z2734,(R (R Z4210 u15 15) u79 79)⟩,⟨⟨Z983,Z6008,Z983,Z983⟩,⟨Z1982,Z7733,Z1982,Z1982⟩,Z2989,Z4508⟩,⟨⟨Z1307,Z6496,Z1307,Z1307⟩,(R u108 (R u76 Z2275 76) 108),Z3339,(R (R Z5213 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z5358,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u29 Z1507 29),(R (R Z6974 u24 24) u88 88),(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R u49 Z2528 49),Z3765⟩,⟨⟨(R u76 Z541 76),Z5658,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨Z1818,(R (R Z7508 u24 24) u88 88),Z1818,Z1818⟩,Z2780,(R (R Z4235 u15 15) u79 79)⟩,⟨⟨(R Z1015 u24 24),Z6192,(R Z1015 u24 24),(R Z1015 u24 24)⟩,Z2041,Z3045,(R Z4592 u103 103)⟩,⟨⟨Z1355,(R Z6568 u64 64),Z1355,Z1355⟩,(R u109 Z2313 109),Z3528,(R (R Z5231 u15 15) u79 79)⟩⟩,⟨⟨⟨(R Z190 u72 72),(R Z5392 u103 103),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u63 (R u29 Z1566 29) 63),Z7103,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,(R u49 Z2579 49),Z3863⟩,⟨⟨(R (R u78 (R Z718 u77 77) 78) u80 80),(R Z5727 u103 103),(R (R u78 (R Z718 u77 77) 78) u80 80),(R (R u78 (R Z718 u77 77) 78) u80 80)⟩,⟨(R u108 Z1852 108),(R Z7632 u64 64),(R u108 Z1852 108),(R u108 Z1852 108)⟩,(R (R Z2839 u103 103) u127 127),Z4318⟩,⟨⟨(R u93 Z1070 93),(R (R (R Z6304 u24 24) u80 80) u88 88),(R u93 Z1070 93),(R u93 Z1070 93)⟩,(R u45 Z2084 45),(R u109 (R u93 Z3141 93) 109),(R Z4644 u103 103)⟩,⟨⟨Z1409,Z6676,Z1409,Z1409⟩,(R u109 Z2357 109),Z3596,(R (R Z5251 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z5277 u15 15) u79 79) u103 103),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u76 Z1451 76),Z6795,(R u76 Z1451 76),(R u76 Z1451 76)⟩,(R (R Z2458 u44 44) u64 64),Z3679⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u103 103),(R Z5534 u103 103),(R (R (R Z350 u72 72) u79 79) u103 103),(R (R (R Z350 u72 72) u79 79) u103 103)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z7411 u24 24) u80 80) u88 88),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z2660,(R (R Z4195 u15 15) u79 79)⟩,⟨⟨Z932,(R Z5824 u103 103),Z932,Z932⟩,⟨Z1948,(R (R (R Z7677 u24 24) u64 64) u88 88),Z1948,Z1948⟩,(R Z2890 u88 88),Z4442⟩,⟨⟨(R Z1195 u88 88),(R Z6448 u64 64),(R Z1195 u88 88),(R Z1195 u88 88)⟩,(R Z2212 u44 44),Z3306,(R (R Z5199 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5299 u15 15) u79 79),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u93 Z1488 93),Z6839,(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R u113 Z2512 113),Z3733⟩,⟨⟨Z459,Z5615,Z459,Z459⟩,⟨Z1762,(R Z7463 u80 80),Z1762,Z1762⟩,Z2750,(R (R Z4216 u15 15) u79 79)⟩,⟨⟨Z988,(R Z6028 u64 64),Z988,Z988⟩,⟨Z1996,(R Z7747 u64 64),Z1996,Z1996⟩,(R Z2995 u124 124),Z4535⟩,⟨⟨Z1323,Z6516,Z1323,Z1323⟩,(R u108 (R u76 Z2283 76) 108),Z3357,(R (R Z5217 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5374 u103 103),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u93 (R u78 Z1529 78) 93),(R Z7068 u80 80),(R u93 (R u78 Z1529 78) 93),(R u93 (R u78 Z1529 78) 93)⟩,(R u113 Z2550 113),Z3799⟩,⟨⟨(R u76 Z548 76),(R Z5672 u103 103),(R u76 Z548 76),(R u76 Z548 76)⟩,⟨Z1824,Z7516,Z1824,Z1824⟩,Z2785,(R (R Z4240 u15 15) u79 79)⟩,⟨⟨Z1023,(R Z6232 u64 64),Z1023,Z1023⟩,(R u8 Z2046 8),(R Z3049 u124 124),Z4603⟩,⟨⟨Z1359,Z6596,Z1359,Z1359⟩,(R u109 Z2320 109),Z3536,(R (R Z5237 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z5403,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1590 93),(R (R Z7115 u24 24) u88 88),(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u49 Z2591 49),Z3873⟩,⟨⟨(R u78 (R Z722 u77 77) 78),Z5738,(R u78 (R Z722 u77 77) 78),(R u78 (R Z722 u77 77) 78)⟩,⟨Z1856,(R (R Z7637 u24 24) u88 88),Z1856,Z1856⟩,Z2846,Z4326⟩,⟨⟨(R Z1116 u24 24),(R Z6332 u80 80),(R Z1116 u24 24),(R Z1116 u24 24)⟩,Z2136,(R (R Z3179 u61 61) u64 64),Z4667⟩,⟨⟨Z1413,Z6696,Z1413,Z1413⟩,(R u109 Z2361 109),Z3618,(R (R Z5256 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5281 u15 15) u79 79),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u29 Z1468 29),Z6809,(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u108 Z2466 108),Z3689⟩,⟨⟨(R u8 Z358 8),Z5572,(R u8 Z358 8),(R u8 Z358 8)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z7428 u24 24) u80 80) u88 88),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,Z2673,(R (R Z4200 u15 15) u79 79)⟩,⟨⟨Z941,Z5942,Z941,Z941⟩,⟨Z1962,(R (R Z7683 u24 24) u88 88),Z1962,Z1962⟩,(R u113 Z2928 113),Z4451⟩,⟨⟨(R Z1199 u88 88),(R (R Z6460 u24 24) u88 88),(R Z1199 u88 88),(R Z1199 u88 88)⟩,(R u108 Z2224 108),(R (R Z3313 u124 124) u127 127),(R (R Z5203 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5308 u15 15) u79 79),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u93 Z1493 93),Z6850,(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u113 Z2516 113),Z3756⟩,⟨⟨(R u76 Z488 76),(R Z5627 u103 103),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1787,(R (R Z7489 u24 24) u88 88),Z1787,Z1787⟩,Z2768,(R (R (R Z4223 u15 15) u79 79) u103 103)⟩,⟨⟨Z993,Z6080,Z993,Z993⟩,⟨Z2032,(R Z7775 u64 64),Z2032,Z2032⟩,(R u63 (R u60 Z3000 60) 63),(R Z4559 u103 103)⟩,⟨⟨Z1330,(R Z6532 u64 64),Z1330,Z1330⟩,(R u45 Z2298 45),Z3495,(R (R Z5223 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5380,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u93 Z1533 93),(R Z7074 u80 80),(R u93 Z1533 93),(R u93 Z1533 93)⟩,(R u113 Z2554 113),Z3829⟩,⟨⟨(R u76 Z599 76),Z5698,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1831,(R (R Z7570 u24 24) u88 88),Z1831,Z1831⟩,Z2797,Z4256⟩,⟨⟨(R Z1036 u88 88),Z6252,(R Z1036 u88 88),(R Z1036 u88 88)⟩,(R u8 Z2050 8),(R u60 Z3056 60),Z4616⟩,⟨⟨Z1370,Z6620,Z1370,Z1370⟩,(R u109 (R Z2328 u77 77) 109),Z3564,(R (R Z5241 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u78 Z281 78),Z5426,(R u78 Z281 78),(R u78 Z281 78)⟩,⟨(R (R Z1630 u24 24) u64 64),(R Z7169 u64 64),(R (R Z1630 u24 24) u64 64),(R (R Z1630 u24 24) u64 64)⟩,(R u113 Z2605 113),Z3877⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5757,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u108 Z1861 108),(R (R Z7641 u24 24) u88 88),(R u108 Z1861 108),(R u108 Z1861 108)⟩,(R (R Z2866 u24 24) u64 64),(R Z4338 u103 103)⟩,⟨⟨(R Z1121 u24 24),(R (R Z6348 u64 64) u80 80),(R Z1121 u24 24),(R Z1121 u24 24)⟩,(R Z2159 u44 44),(R Z3183 u61 61),Z4688⟩,⟨⟨(R u60 Z1420 60),(R Z6712 u64 64),(R u60 Z1420 60),(R u60 Z1420 60)⟩,(R u109 (R u78 Z2365 78) 109),Z3633,(R (R Z5261 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R (R Z5287 u15 15) u79 79) u103 103),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u29 Z1473 29),(R (R Z6823 u24 24) u88 88),(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R Z2485 u80 80),Z3708⟩,⟨⟨(R u8 Z366 8),Z5589,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1730,(R (R (R (R Z7433 u24 24) u64 64) u80 80) u88 88),Z1730,Z1730⟩,(R Z2679 u124 124),(R (R Z4206 u15 15) u79 79)⟩,⟨⟨Z967,Z5988,Z967,Z967⟩,⟨Z1971,(R (R (R Z7687 u24 24) u64 64) u88 88),Z1971,Z1971⟩,(R u60 Z2959 60),Z4476⟩,⟨⟨(R u93 Z1286 93),(R (R Z6480 u24 24) u88 88),(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R u108 Z2269 108),Z3320,(R (R Z5209 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5345,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u29 Z1501 29),(R Z6862 u64 64),(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u113 Z2521 113),Z3761⟩,⟨⟨(R u76 Z501 76),Z5639,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R Z1812 u103 103),(R (R Z7502 u24 24) u88 88),(R Z1812 u103 103),(R Z1812 u103 103)⟩,Z2774,(R (R Z4228 u15 15) u79 79)⟩,⟨⟨Z1003,(R (R Z6124 u24 24) u88 88),Z1003,Z1003⟩,⟨(R u8 Z2037 8),(R Z7839 u64 64),(R u8 Z2037 8),(R u8 Z2037 8)⟩,(R u63 Z3011 63),Z4576⟩,⟨⟨Z1348,Z6552,Z1348,Z1348⟩,(R u45 Z2303 45),Z3505,(R (R (R Z5227 u15 15) u79 79) u103 103)⟩⟩,⟨⟨⟨(R Z165 u12 12),Z5385,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1553,Z7086,Z1553,Z1553⟩,(R u113 Z2558 113),Z3858⟩,⟨⟨(R u108 (R u76 Z606 76) 108),Z5718,(R u108 (R u76 Z606 76) 108),(R u108 (R u76 Z606 76) 108)⟩,⟨Z1847,(R (R (R Z7577 u24 24) u64 64) u88 88),Z1847,Z1847⟩,(R (R Z2834 u103 103) u127 127),Z4277⟩,⟨⟨(R Z1041 u88 88),Z6272,(R Z1041 u88 88),(R Z1041 u88 88)⟩,(R (R Z2078 u72 72) u103 103),(R (R u60 Z3074 60) u64 64),(R Z4634 u103 103)⟩,⟨⟨Z1395,Z6660,Z1395,Z1395⟩,(R u45 Z2332 45),Z3572,(R (R Z5247 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u78 Z293 78),Z5458,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1645,(R Z7291 u64 64),Z1645,Z1645⟩,(R u113 Z2615 113),Z3881⟩,⟨⟨Z883,(R Z5791 u103 103),Z883,Z883⟩,⟨(R u45 Z1873 45),(R (R Z7661 u24 24) u88 88),(R u45 Z1873 45),(R u45 Z1873 45)⟩,Z2871,Z4364⟩,⟨⟨(R Z1145 u88 88),Z6408,(R Z1145 u88 88),(R Z1145 u88 88)⟩,(R u108 Z2177 108),Z3209,Z4715⟩,⟨⟨(R u60 Z1431 60),Z6766,(R u60 Z1431 60),(R u60 Z1431 60)⟩,(R u63 (R u45 Z2385 45) 63),Z3642,(R (R Z5266 u15 15) u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5272 u15 15) u79 79),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u76 Z1445 76),(R Z6787 u80 80),(R u76 Z1445 76),(R u76 Z1445 76)⟩,Z2435,Z3674⟩,⟨⟨(R (R Z347 u72 72) u79 79),Z5499,(R (R Z347 u72 72) u79 79),(R (R Z347 u72 72) u79 79)⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z7400 u80 80),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,(R u60 Z2646 60),Z3886⟩,⟨⟨Z924,Z5802,Z924,Z924⟩,⟨Z1936,(R (R Z7674 u24 24) u88 88),Z1936,Z1936⟩,Z2883,Z4432⟩,⟨⟨(R Z1172 u24 24),Z6436,(R Z1172 u24 24),(R Z1172 u24 24)⟩,Z2203,(R u63 (R Z3237 u61 61) 63),(R (R Z5196 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5294 u15 15) u79 79),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u93 Z1484 93),Z6829,(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u113 Z2509 113),Z3718⟩,⟨⟨(R u1 Z408 1),Z5603,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1749,(R Z7457 u80 80),Z1749,Z1749⟩,Z2736,(R (R Z4211 u15 15) u79 79)⟩,⟨⟨Z984,Z6016,Z984,Z984⟩,⟨Z1983,Z7735,Z1983,Z1983⟩,Z2991,Z4516⟩,⟨⟨Z1309,Z6500,Z1309,Z1309⟩,(R u108 (R u76 Z2277 76) 108),Z3341,(R (R (R Z5214 u15 15) u79 79) u103 103)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5363,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u29 Z1509 29),(R (R Z6977 u24 24) u88 88),(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R u49 Z2530 49),Z3767⟩,⟨⟨(R u76 Z542 76),Z5663,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨Z1819,(R (R Z7509 u24 24) u88 88),Z1819,Z1819⟩,Z2781,(R (R Z4236 u15 15) u79 79)⟩,⟨⟨Z1017,Z6196,Z1017,Z1017⟩,(R u8 Z2043 8),(R (R Z3046 u124 124) u127 127),Z4595⟩,⟨⟨Z1356,Z6572,Z1356,Z1356⟩,(R u109 Z2314 109),Z3530,(R (R Z5233 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5398,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u63 (R u29 Z1568 29) 63),(R (R Z7107 u24 24) u88 88),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,(R u49 Z2587 49),Z3864⟩,⟨⟨(R (R u78 (R Z719 u77 77) 78) u80 80),(R Z5728 u103 103),(R (R u78 (R Z719 u77 77) 78) u80 80),(R (R u78 (R Z719 u77 77) 78) u80 80)⟩,⟨(R u108 Z1853 108),(R (R Z7633 u24 24) u88 88),(R u108 Z1853 108),(R u108 Z1853 108)⟩,Z2840,Z4320⟩,⟨⟨(R u93 Z1082 93),(R Z6312 u80 80),(R u93 Z1082 93),(R u93 Z1082 93)⟩,(R u45 Z2090 45),(R u109 (R u93 Z3150 93) 109),Z4651⟩,⟨⟨Z1410,Z6680,Z1410,Z1410⟩,(R u109 Z2358 109),Z3613,(R (R Z5252 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5278 u15 15) u79 79),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u76 Z1453 76),Z6800,(R u76 Z1453 76),(R u76 Z1453 76)⟩,(R Z2459 u64 64),Z3680⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u103 103),Z5536,(R (R (R Z351 u72 72) u79 79) u103 103),(R (R (R Z351 u72 72) u79 79) u103 103)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z7412 u80 80),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,Z2661,(R (R Z4196 u15 15) u79 79)⟩,⟨⟨Z933,(R Z5828 u103 103),Z933,Z933⟩,⟨Z1949,(R (R Z7679 u24 24) u88 88),Z1949,Z1949⟩,(R Z2891 u88 88),Z4443⟩,⟨⟨(R Z1196 u88 88),(R (R Z6449 u24 24) u88 88),(R Z1196 u88 88),(R Z1196 u88 88)⟩,(R u108 Z2217 108),Z3310,(R (R (R Z5200 u15 15) u79 79) u103 103)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5301 u15 15) u79 79),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u93 Z1489 93),Z6840,(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u113 Z2513 113),Z3735⟩,⟨⟨Z469,(R Z5617 u103 103),Z469,Z469⟩,⟨Z1763,(R Z7464 u80 80),Z1763,Z1763⟩,Z2754,(R (R Z4219 u15 15) u79 79)⟩,⟨⟨Z989,(R Z6044 u80 80),Z989,Z989⟩,⟨Z1998,(R Z7767 u64 64),Z1998,Z1998⟩,(R Z2996 u124 124),Z4546⟩,⟨⟨Z1327,Z6520,Z1327,Z1327⟩,(R u108 (R u76 Z2286 76) 108),Z3359,(R (R Z5218 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5375,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u93 Z1530 93),(R (R (R Z7070 u24 24) u80 80) u88 88),(R u93 Z1530 93),(R u93 Z1530 93)⟩,(R u113 Z2551 113),Z3823⟩,⟨⟨(R Z564 u79 79),Z5675,(R Z564 u79 79),(R Z564 u79 79)⟩,⟨Z1825,Z7535,Z1825,Z1825⟩,Z2787,(R (R Z4246 u15 15) u79 79)⟩,⟨⟨Z1024,(R Z6236 u80 80),Z1024,Z1024⟩,Z2047,(R (R Z3050 u124 124) u127 127),Z4606⟩,⟨⟨Z1360,(R Z6600 u64 64),Z1360,Z1360⟩,(R u109 Z2322 109),Z3540,(R (R Z5238 u15 15) u79 79)⟩⟩,⟨⟨⟨Z247,Z5404,Z247,Z247⟩,⟨Z1606,(R (R Z7116 u24 24) u88 88),Z1606,Z1606⟩,(R u113 Z2602 113),Z3874⟩,⟨⟨(R u8 Z797 8),Z5745,(R u8 Z797 8),(R u8 Z797 8)⟩,⟨(R u108 Z1858 108),(R (R Z7638 u24 24) u88 88),(R u108 Z1858 108),(R u108 Z1858 108)⟩,Z2852,Z4327⟩,⟨⟨(R Z1117 u24 24),(R Z6340 u80 80),(R Z1117 u24 24),(R Z1117 u24 24)⟩,Z2156,(R (R Z3180 u61 61) u64 64),Z4668⟩,⟨⟨Z1414,(R Z6700 u64 64),Z1414,Z1414⟩,(R u109 (R u78 Z2362 78) 109),Z3619,(R (R Z5258 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5283 u15 15) u79 79),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u29 Z1469 29),Z6812,(R u29 Z1469 29),(R u29 Z1469 29)⟩,(R u108 Z2467 108),Z3690⟩,⟨⟨(R u8 Z360 8),Z5573,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z7430 u24 24) u80 80) u88 88),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R Z2675 u124 124),(R (R Z4202 u15 15) u79 79)⟩,⟨⟨Z959,Z5964,Z959,Z959⟩,⟨Z1963,(R (R (R Z7684 u24 24) u64 64) u88 88),Z1963,Z1963⟩,(R u113 Z2933 113),Z4454⟩,⟨⟨Z1254,(R (R Z6464 u24 24) u88 88),Z1254,Z1254⟩,(R u108 Z2225 108),(R (R Z3315 u124 124) u127 127),(R (R Z5204 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5322,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u93 Z1495 93),Z6854,(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R u113 Z2517 113),Z3758⟩,⟨⟨(R u78 (R u76 Z496 76) 78),Z5632,(R u78 (R u76 Z496 76) 78),(R u78 (R u76 Z496 76) 78)⟩,⟨Z1788,Z7490,Z1788,Z1788⟩,Z2769,(R (R (R Z4224 u15 15) u79 79) u103 103)⟩,⟨⟨Z997,Z6092,Z997,Z997⟩,⟨Z2033,(R Z7795 u64 64),Z2033,Z2033⟩,(R u63 (R u60 Z3005 60) 63),Z4564⟩,⟨⟨Z1333,Z6536,Z1333,Z1333⟩,(R u45 Z2299 45),Z3498,(R (R Z5224 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z5382 u103 103),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u93 (R u78 Z1534 78) 93),(R Z7076 u80 80),(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,(R u113 Z2555 113),Z3830⟩,⟨⟨(R u108 (R u76 Z600 76) 108),Z5712,(R u108 (R u76 Z600 76) 108),(R u108 (R u76 Z600 76) 108)⟩,⟨Z1834,(R (R Z7572 u24 24) u88 88),Z1834,Z1834⟩,(R u63 Z2807 63),Z4260⟩,⟨⟨(R Z1037 u88 88),Z6256,(R Z1037 u88 88),(R Z1037 u88 88)⟩,Z2051,(R u60 Z3061 60),(R Z4623 u103 103)⟩,⟨⟨Z1375,Z6624,Z1375,Z1375⟩,Z2329,Z3566,(R (R Z5242 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u78 Z282 78),Z5437,(R u78 Z282 78),(R u78 Z282 78)⟩,⟨(R (R Z1631 u24 24) u64 64),(R Z7171 u64 64),(R (R Z1631 u24 24) u64 64),(R (R Z1631 u24 24) u64 64)⟩,(R u113 Z2612 113),Z3878⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5764 u103 103),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u108 Z1862 108),(R (R (R Z7642 u24 24) u64 64) u88 88),(R u108 Z1862 108),(R u108 Z1862 108)⟩,Z2867,Z4351⟩,⟨⟨Z1140,(R (R Z6356 u24 24) u88 88),Z1140,Z1140⟩,(R Z2160 u44 44),Z3195,Z4695⟩,⟨⟨(R u60 Z1422 60),(R (R Z6719 u24 24) u88 88),(R u60 Z1422 60),(R u60 Z1422 60)⟩,Z2382,Z3635,(R (R Z5262 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R (R Z5288 u15 15) u79 79) u103 103),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u29 Z1474 29),(R (R Z6825 u24 24) u88 88),(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R u49 Z2505 49),Z3710⟩,⟨⟨(R u8 Z368 8),Z5593,(R u8 Z368 8),(R u8 Z368 8)⟩,⟨Z1733,(R Z7438 u80 80),Z1733,Z1733⟩,(R Z2680 u124 124),(R (R Z4207 u15 15) u79 79)⟩,⟨⟨Z970,Z5992,Z970,Z970⟩,⟨Z1972,Z7688,Z1972,Z1972⟩,(R u60 Z2962 60),Z4480⟩,⟨⟨(R u93 Z1292 93),(R (R Z6484 u24 24) u88 88),(R u93 Z1292 93),(R u93 Z1292 93)⟩,(R u108 Z2270 108),Z3331,(R (R Z5210 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5347,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u29 Z1502 29),Z6879,(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u49 Z2523 49),Z3762⟩,⟨⟨(R u78 Z502 78),Z5643,(R u78 Z502 78),(R u78 Z502 78)⟩,⟨(R Z1813 u103 103),(R (R Z7503 u24 24) u88 88),(R Z1813 u103 103),(R Z1813 u103 103)⟩,Z2775,(R (R Z4231 u15 15) u79 79)⟩,⟨⟨Z1004,Z6148,Z1004,Z1004⟩,⟨Z2038,(R Z7851 u64 64),Z2038,Z2038⟩,(R u63 Z3012 63),Z4583⟩,⟨⟨Z1349,Z6556,Z1349,Z1349⟩,(R u45 Z2305 45),Z3506,(R (R Z5228 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u76 Z175 76),Z5386,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨(R u29 Z1554 29),Z7091,(R u29 Z1554 29),(R u29 Z1554 29)⟩,Z2575,Z3859⟩,⟨⟨(R u108 (R u76 Z607 76) 108),Z5719,(R u108 (R u76 Z607 76) 108),(R u108 (R u76 Z607 76) 108)⟩,⟨(R u108 Z1849 108),Z7582,(R u108 Z1849 108),(R u108 Z1849 108)⟩,(R Z2835 u127 127),Z4280⟩,⟨⟨Z1042,Z6280,Z1042,Z1042⟩,(R (R Z2080 u72 72) u103 103),(R (R u60 (R Z3075 u44 44) 60) u64 64),(R Z4635 u103 103)⟩,⟨⟨Z1406,Z6664,Z1406,Z1406⟩,(R u45 Z2334 45),Z3575,(R (R Z5248 u15 15) u79 79)⟩⟩,⟨⟨⟨(R Z296 u72 72),Z5459,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R Z7308 u24 24) u88 88),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,(R u113 Z2616 113),Z3882⟩,⟨⟨Z894,(R Z5792 u103 103),Z894,Z894⟩,⟨(R u109 Z1905 109),(R (R Z7662 u24 24) u88 88),(R u109 Z1905 109),(R u109 Z1905 109)⟩,Z2874,Z4370⟩,⟨⟨Z1148,Z6412,Z1148,Z1148⟩,(R u108 Z2178 108),(R (R u63 (R Z3232 u61 61) 63) u64 64),Z4716⟩,⟨⟨Z1440,Z6770,Z1440,Z1440⟩,(R u63 (R u45 Z2394 45) 63),Z3644,(R (R Z5268 u15 15) u79 79)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19104 ok19104)
