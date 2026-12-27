import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1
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
private def s35846 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522833) (lf 90170020102166) (lf 57349)) (node (lf 855771350710796430) (lf 14362632278) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12684992669) (lf 8855355976573503766558) (lf 12684992669) (lf 12684992669)) (node (lf 761885) (lf 891802896575283236) (lf 761885) (lf 761885))) (node (node (lf 13745036271623) (lf 3227973) (lf 17181491270) (lf 13745036271623)) (node (lf 8633859947400709554314) (lf 100065222246416) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8486466154191170060422) (lf 8265060173910305767468) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15638241477) (lf 1130533264412213352) (lf 15638241477) (lf 15638241477))) (node (node (lf 17043571204103) (lf 3539321) (lf 8560262118987189125158) (lf 17043571204103)) (node (lf 12148170899) (lf 963869282075574296) (lf 12148170899) (lf 12148170899)) (node (lf 1062970472097464516) (lf 8265105220901695832128) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 132507057823917) (lf 8560117987306438590472) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 17044108140563) (lf 918841536971112478) (lf 140753058463824) (lf 17044108140563)) (node (lf 9076653868811560468630) (lf 7084369465202851627036) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 119311441649815) (lf 10403037198) (lf 119311441649815) (lf 119311441649815)) (node (lf 7986896951) (lf 828739302619283468) (lf 7986896951) (lf 7986896951)))) (node (node (node (lf 1597579) (lf 3522845) (lf 8707908120375079010326) (lf 1597579)) (node (lf 88253503491431971867082756) (lf 918813493921251344) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12819292319) (lf 918833285130780712) (lf 12819292319) (lf 12819292319)) (node (lf 1827031) (lf 1071947981182058534) (lf 1827031) (lf 1827031))) (node (node (lf 900799099506311300) (lf 3178833) (lf 134155988795496) (lf 900799099506311300)) (node (lf 12684992653) (lf 131951059927056) (lf 12684992653) (lf 12684992653)) (node (lf 48933166948361) (lf 109962840309806) (lf 48933166948361) (lf 48933166948361)) (node (lf 6912794663) (lf 76974940848136) (lf 6912794663) (lf 6912794663))) (node (node (lf 10671480971) (lf 1080971122617221136) (lf 140749837041720) (lf 10671480971)) (node (lf 134702322573477) (lf 918844280247222296) (lf 134702322573477) (lf 134702322573477)) (node (lf 62127843418185) (lf 131955086458956) (lf 62127843418185) (lf 62127843418185)) (node (lf 16175194347) (lf 1153030365385375752) (lf 16175194347) (lf 16175194347))) (node (node (lf 118209782210711) (lf 1335336) (lf 118209782210711) (lf 118209782210711)) (node (lf 3825639465) (lf 117658213859356) (lf 3825639465) (lf 3825639465)) (node (lf 6510288983) (lf 1130522263658627092) (lf 6510288983) (lf 6510288983)) (node (lf 7852466233) (lf 1153051256375050252) (lf 7852466233) (lf 7852466233)))) (node (node (node (lf 10000343173) (lf 3375401) (lf 101166210285606) (lf 10000343173)) (node (lf 88859811120685952419553314) (lf 7084261372214724771856) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 565315) (lf 963880277192015912) (lf 565315) (lf 565315)) (node (lf 140752589652184) (lf 138001863278660) (lf 140752589652184) (lf 140752589652184))) (node (node (lf 24740152582149) (lf 3318163) (lf 8560036937906308562980) (lf 24740152582149)) (node (lf 11745419407) (lf 900806791724777496) (lf 11745419407) (lf 11745419407)) (node (lf 128107668906181) (lf 8265042163909842763828) (lf 128107668906181) (lf 128107668906181)) (node (lf 7584161865) (lf 82472499068936) (lf 7584161865) (lf 7584161865))) (node (node (lf 1225023080250834952) (lf 286744) (lf 7969885260326791331908) (lf 1225023080250834952)) (node (lf 9002857885867424645268) (lf 6420178592157042720796) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 679955) (lf 1130511267736879112) (lf 679955) (lf 679955)) (node (lf 141303419363565) (lf 6789041407241773760524) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 48932092846101) (lf 11678277678) (lf 48932092846101) (lf 48932092846101)) (node (lf 499739) (lf 7084324430306089467934) (lf 499739) (lf 499739)) (node (lf 15034163414) (lf 11141341222) (lf 15034163414) (lf 15034163414)) (node (lf 17248944320) (lf 90169885884436) (lf 17248944320) (lf 17248944320)))) (node (node (node (lf 4764852231) (lf 3424567) (lf 134152767569976) (lf 4764852231)) (node (lf 31338833158153) (lf 94567664025616) (lf 31338833158153) (lf 31338833158153)) (node (lf 918844288368394372) (lf 7527082324569524437036) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1925283) (lf 1130537660177088582) (lf 1925283) (lf 1925283))) (node (node (lf 112709673787525) (lf 3342697) (lf 9002902910864219226148) (lf 112709673787525)) (node (lf 16174817453) (lf 810742494416699416) (lf 16174817453) (lf 16174817453)) (node (lf 44535388921925) (lf 109963377180726) (lf 44535388921925) (lf 44535388921925)) (node (lf 15906726059) (lf 17180983304) (lf 15906726059) (lf 15906726059))) (node (node (lf 1220629) (lf 918841536836894748) (lf 1044943972181082182) (lf 1220629)) (node (lf 105015777091751) (lf 6420241642551826022428) (lf 105015777091751) (lf 105015777091751)) (node (lf 52232775721031) (lf 1130484879725854732) (lf 52232775721031) (lf 52232775721031)) (node (lf 16577880275) (lf 135249326424076) (lf 16577880275) (lf 16577880275))) (node (node (lf 10478164980977407000588) (lf 918844280247222339) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 2056371) (lf 98966650126366) (lf 2056371) (lf 2056371)) (node (lf 1810587) (lf 16846225512) (lf 1810587) (lf 1810587)) (node (lf 3547567) (lf 7305739396888977145876) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277079) (lf 10066984982) (lf 77978150488493595035746308)) (node (lf 8191210140077751713934) (lf 15033172035) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4362592287) (lf 123155906297886) (lf 4362592287) (lf 4362592287)) (node (lf 14832738461) (lf 1130533259848810532) (lf 14832738461) (lf 14832738461))) (node (node (lf 40133852274697) (lf 3211591) (lf 15972810832) (lf 40133852274697)) (node (lf 59926403915789) (lf 8265006115321614434320) (lf 59926403915789) (lf 59926403915789)) (node (lf 57729259987013) (lf 123156845821996) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906676901) (lf 1108013062084804712) (lf 15906676901) (lf 15906676901))) (node (node (lf 9961376916589078724614) (lf 3359103) (lf 1153056755678101542) (lf 9961376916589078724614)) (node (lf 8929043885775664726162) (lf 864791188308672536) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8707854107422429315212) (lf 131954281152576) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1080994218402152620) (lf 7305793433487435923464) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 30238650343447) (lf 10940039198) (lf 1153049062452035672) (lf 30238650343447)) (node (lf 31339772813337) (lf 8264961085922410414108) (lf 31339772813337) (lf 31339772813337)) (node (lf 135804116066455) (lf 1130504671069667342) (lf 135804116066455) (lf 135804116066455)) (node (lf 135805928259766) (lf 1153022669072302092) (lf 135805928259766) (lf 135805928259766)))) (node (node (node (lf 1089541) (lf 3473695) (lf 91270471270436) (lf 1089541)) (node (lf 99517413499013) (lf 5829873768000938803216) (lf 99517413499013) (lf 99517413499013)) (node (lf 1441187619047702584) (lf 864791188308672552) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 12986944728738600517712) (lf 140754334040102) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 1138699) (lf 3391829) (lf 134156257230956) (lf 1138699)) (node (lf 8707709974640019669132) (lf 810733698323546136) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 57729796874249) (lf 112161863598126) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638257831) (lf 630578719991365640) (lf 15638257831) (lf 15638257831))) (node (node (lf 11745222791) (lf 89620666875928) (lf 9076770962947600744504) (lf 11745222791)) (node (lf 101716973625493) (lf 13422362648) (lf 101716973625493) (lf 101716973625493)) (node (lf 62127843418129) (lf 137997836312584) (lf 62127843418129) (lf 62127843418129)) (node (lf 16040911023) (lf 1107960283043332104) (lf 16040911023) (lf 16040911023))) (node (node (lf 963870386419851410) (lf 819749701120606252) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 4362543129) (lf 774706000279437342) (lf 4362543129) (lf 4362543129)) (node (lf 5973401625) (lf 1107970730417373204) (lf 5973401625) (lf 5973401625)) (node (lf 1693418338057388088) (lf 101164599672846) (lf 1693418338057388088) (lf 1693418338057388088)))) (node (node (node (lf 11074117765) (lf 3391789) (lf 127554489745446) (lf 11074117765)) (node (lf 100617059360903) (lf 774698303698042896) (lf 100617059360903) (lf 100617059360903)) (node (lf 1614019) (lf 1008918473160097832) (lf 1614019) (lf 1614019)) (node (lf 106994141370981130044981282) (lf 1130531062973005892) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 24740957888517) (lf 3473761) (lf 7969822192339821985828) (lf 24740957888517)) (node (lf 96218744414351) (lf 1080950779503951896) (lf 96218744414351) (lf 96218744414351)) (node (lf 1044953874296258756) (lf 8855401024664405458996) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 108807456308923179341512744) (lf 9076473698983914684424) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 9731940489) (lf 734173611149213724) (lf 972885277557784644) (lf 9731940489)) (node (lf 31339772698647) (lf 8264852999531353325596) (lf 31339772698647) (lf 31339772698647)) (node (lf 1089988771729391762) (lf 1130522262853320712) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 17248952559) (lf 675616915288408076) (lf 17248952559) (lf 17248952559))) (node (node (lf 10330573028832560988180) (lf 918833290969448500) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 417835) (lf 8855211861385427648542) (lf 417835) (lf 417835)) (node (lf 778333) (lf 13153894427) (lf 778333) (lf 778333)) (node (lf 141303352131776) (lf 9932767252) (lf 141303352131776) (lf 141303352131776)))) (node (node (node (lf 9597689991) (lf 3473723) (lf 13153992772) (lf 9597689991)) (node (lf 10920724715757726105608) (lf 8264925050528321617936) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 1630279) (lf 7084369473998944649260) (lf 1630279) (lf 1630279)) (node (lf 1876069) (lf 138004279394384) (lf 1876069) (lf 1876069))) (node (node (lf 95118293049477) (lf 3211631) (lf 1153049058962374692) (lf 95118293049477)) (node (lf 131954281660588) (lf 963864884028997656) (lf 131954281660588) (lf 131954281660588)) (node (lf 44535388872717) (lf 112162400469046) (lf 44535388872717) (lf 44535388872717)) (node (lf 9224444023324234301610) (lf 8560027915313891016712) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1946361877) (lf 10940022812) (lf 1153040265150922822) (lf 1946361877)) (node (lf 135802102669479) (lf 94568469331996) (lf 135802102669479) (lf 135802102669479)) (node (lf 52232641372183) (lf 1130494775330652172) (lf 52232641372183) (lf 52232641372183)) (node (lf 16443654372) (lf 7231862344203410636812) (lf 16443654372) (lf 16443654372))) (node (node (lf 846763051944411276) (lf 13422362659) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1548349) (lf 8264961087021922041886) (lf 1548349) (lf 1548349)) (node (lf 1826971) (lf 16846274670) (lf 1826971) (lf 1826971)) (node (lf 3326217) (lf 891794095449096212) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1335429) (lf 3473689) (lf 134150485868566) (lf 1335429)) (node (lf 417827) (lf 16107724912) (lf 417827) (lf 417827)) (node (lf 516151) (lf 963864884028997672) (lf 516151) (lf 516151)) (node (lf 794719) (lf 1130538757407031332) (lf 794719) (lf 794719))) (node (node (lf 79791760605864921497911300) (lf 3342663) (lf 127557845188696) (lf 79791760605864921497911300)) (node (lf 11068532865973856059404) (lf 8855337954478412857360) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 44535120453641) (lf 7084369475098456277038) (lf 44535120453641) (lf 44535120453641)) (node (lf 7449944167) (lf 1130534364192292972) (lf 7449944167) (lf 7449944167))) (node (node (lf 96216999387275) (lf 3473791) (lf 9076680890955053170744) (lf 96216999387275)) (node (lf 64325255864357) (lf 1008906378532012056) (lf 64325255864357) (lf 64325255864357)) (node (lf 16040648847) (lf 8855401035659521736776) (lf 16040648847) (lf 16040648847)) (node (lf 1080994217999302828) (lf 8707745983091911983112) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 84022336846697872777953286) (lf 107213926793256) (lf 1153052362060709992) (lf 84022336846697872777953286)) (node (lf 4362543159) (lf 8265006121918684200988) (lf 4362543159) (lf 4362543159)) (node (lf 9076770979996205891734) (lf 1130533258372415502) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 7986913385) (lf 891789697402585100) (lf 7986913385) (lf 7986913385)))) (node (node (node (lf 4630585349) (lf 3195173) (lf 11006509092) (lf 4630585349)) (node (lf 1026915284114751620) (lf 6641530507245635469328) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 175926223011896) (lf 1008906378532012072) (lf 175926223011896) (lf 175926223011896)) (node (lf 1585320401457315920) (lf 1044936279022436408) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 13624254603) (lf 3539285) (lf 17181818990) (lf 13624254603)) (node (lf 11142112669538808283150) (lf 963856087935844376) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 99135754527527676485877768) (lf 131953073193006) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16577781959) (lf 78074452492296) (lf 16577781959) (lf 16577781959))) (node (node (lf 9346855575561) (lf 94568939094040) (lf 9003056044246666379320) (lf 9346855575561)) (node (lf 134702859460773) (lf 1008923970718318616) (lf 134702859460773) (lf 134702859460773)) (node (lf 62128917192721) (lf 10402988040) (lf 62128917192721) (lf 62128917192721)) (node (lf 62129856946257) (lf 1153040260990173192) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 13745439023113) (lf 918841537910636588) (lf 13745439023113) (lf 13745439023113)) (node (lf 105565532897460) (lf 900806791724859422) (lf 105565532897460) (lf 105565532897460)) (node (lf 729161) (lf 738672804676984854) (lf 729161) (lf 729161)) (node (lf 7986864191) (lf 127552879132686) (lf 7986864191) (lf 7986864191)))) (node (node (node (lf 13221798021) (lf 3457327) (lf 17181229094) (lf 13221798021)) (node (lf 1035927981061849222) (lf 900799095143464976) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1613893) (lf 1080987063388209192) (lf 1613893) (lf 1613893)) (node (lf 1876163) (lf 1130537660042870852) (lf 1876163) (lf 1876163))) (node (node (lf 81000834017446539126980612) (lf 3162467) (lf 9076626836764408348708) (lf 81000834017446539126980612)) (node (lf 8781505959233624260750) (lf 100059182333976) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1044953874296242312) (lf 131953475846196) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 1080992019110461640) (lf 107761266884616) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 3422724115) (lf 107212853018652) (lf 140750642348100) (lf 3422724115)) (node (lf 65425170161703) (lf 810733698323644444) (lf 65425170161703) (lf 65425170161703)) (node (lf 7852302357) (lf 1130534357481406472) (lf 7852302357) (lf 7852302357)) (node (lf 17248952553) (lf 107761535320076) (lf 17248952553) (lf 17248952553))) (node (node (lf 253979) (lf 12214362166) (lf 253979) (lf 253979)) (node (lf 1548459) (lf 7527055295275178770462) (lf 1548459) (lf 1548459)) (node (lf 778315) (lf 13288824902) (lf 778315) (lf 778315)) (node (lf 3219847) (lf 130851816718356) (lf 3219847) (lf 3219847)))) (node (node (node (lf 10134610055) (lf 3408193) (lf 134153572876356) (lf 10134610055)) (node (lf 1400875) (lf 7527082309176361648144) (lf 1400875) (lf 1400875)) (node (lf 98531217821732469624815622) (lf 7527136367765052981292) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7047258149) (lf 17181139024) (lf 7047258149) (lf 7047258149))) (node (node (lf 6346382602072256233604) (lf 3457393) (lf 7969822193439333613606) (lf 6346382602072256233604)) (node (lf 131954281644176) (lf 900815587817930776) (lf 131954281644176) (lf 131954281644176)) (node (lf 100344237589254090412032012) (lf 123157516910646) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 62129722466349) (lf 7969741112153366380552) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 99516339626131) (lf 774708756708950046) (lf 1044953867785797712) (lf 99516339626131)) (node (lf 105015642742935) (lf 95667980976156) (lf 105015642742935) (lf 105015642742935)) (node (lf 103367511432038939215151126) (lf 1130512367516958732) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 134706416615604) (lf 8707601870102859120652) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 8117414155484147122316) (lf 1008918473160097827) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4094074925) (lf 8265006123018195828766) (lf 4094074925) (lf 4094074925)) (node (lf 2056395) (lf 16510050422) (lf 2056395) (lf 2056395)) (node (lf 3162383) (lf 140747421122580) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 1335431) (lf 3391773) (lf 828744800177422358) (lf 1335431)) (node (lf 1466531) (lf 774698303697911824) (lf 1466531) (lf 1466531)) (node (lf 12953575607) (lf 1008901980485435432) (lf 12953575607) (lf 12953575607)) (node (lf 778271) (lf 1130522264866586662) (lf 778271) (lf 778271))) (node (node (lf 110510650499207) (lf 3293515) (lf 135254426697816) (lf 110510650499207)) (node (lf 15906218155) (lf 112159850332176) (lf 15906218155) (lf 15906218155)) (node (lf 48933703852101) (lf 7896071250339426730030) (lf 48933703852101) (lf 48933703852101)) (node (lf 7449927751) (lf 1108016360619688046) (lf 7449927751) (lf 7449927751))) (node (node (lf 96217938927759) (lf 878288798419763216) (lf 972878680488017976) (lf 96217938927759)) (node (lf 93091568025198314593222676) (lf 963875879145439256) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 130856783528078) (lf 131954818023496) (lf 130856783528078) (lf 130856783528078)) (node (lf 7584210991) (lf 891787498379329544) (lf 7584210991) (lf 7584210991))) (node (node (lf 118208171532435) (lf 109955995164712) (lf 1153056760509939822) (lf 118208171532435)) (node (lf 35737953542185) (lf 7896125283639350624284) (lf 35737953542185) (lf 35737953542185)) (node (lf 6510288983) (lf 1130493676355878932) (lf 6510288983) (lf 6510288983)) (node (lf 7986815033) (lf 140746884251660) (lf 7986815033) (lf 7986815033)))) (node (node (node (lf 2483200005) (lf 3162407) (lf 130852890460196) (lf 2483200005)) (node (lf 30239724216359) (lf 711647908646338576) (lf 30239724216359) (lf 30239724216359)) (node (lf 141300197728441) (lf 1008911876090232872) (lf 141300197728441) (lf 141300197728441)) (node (lf 1153045214564942040) (lf 1130537659237564472) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 7453250302387237781643) (lf 3359067) (lf 6789149506826970382372) (lf 7453250302387237781643)) (node (lf 11142328850567594819598) (lf 774706000279355416) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 110514274869385) (lf 7379562419573154644020) (lf 110514274869385) (lf 110514274869385)) (node (lf 7584161895) (lf 7305577260705321746440) (lf 7584161895) (lf 7584161895))) (node (node (lf 1224988445433233416) (lf 112163272884248) (lf 9003083065844430651448) (lf 1224988445433233416)) (node (lf 9002857885867424759972) (lf 15033171992) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12396716473473078722576) (lf 747682759421771784) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 1657386792662171728) (lf 1153049057083326472) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 48929945346057) (lf 819750800632234030) (lf 48929945346057) (lf 48929945346057)) (node (lf 12886417588) (lf 1080950779504033822) (lf 12886417588) (lf 12886417588)) (node (lf 53332287234073) (lf 1107970730551590934) (lf 53332287234073) (lf 53332287234073)) (node (lf 210014103650366) (lf 828740402130911246) (lf 210014103650366) (lf 210014103650366)))) (node (node (node (lf 2617319431) (lf 3391797) (lf 118759604551736) (lf 2617319431)) (node (lf 57727112241189) (lf 9664004112) (lf 57727112241189) (lf 57727112241189)) (node (lf 112713432342661) (lf 7527055302971760164908) (lf 112713432342661) (lf 112713432342661)) (node (lf 1892547) (lf 1044943975603830854) (lf 1892547) (lf 1892547))) (node (node (lf 95118293049483) (lf 3342691) (lf 8707745998485074772004) (lf 95118293049483)) (node (lf 12953444497) (lf 123151745089560) (lf 12953444497) (lf 12953444497)) (node (lf 13758980235) (lf 8265006136212335362102) (lf 13758980235) (lf 13758980235)) (node (lf 7449976939) (lf 127552476479496) (lf 7449976939) (lf 7449976939))) (node (node (lf 14161191059) (lf 864780749122306076) (lf 8707908145663846449220) (lf 14161191059)) (node (lf 93696104730989123407855638) (lf 963856087935942684) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12544308436063285182484) (lf 1130538755527983112) (lf 12544308436063285182484) (lf 12544308436063285182484)) (node (lf 7986896947) (lf 127552744914956) (lf 7986896947) (lf 7986896947))) (node (node (lf 1269907) (lf 12885426211) (lf 1269907) (lf 1269907)) (node (lf 1564843) (lf 7379508364282998194206) (lf 1564843) (lf 1564843)) (node (lf 1827037) (lf 14496235547) (lf 1827037) (lf 1827037)) (node (lf 3350935) (lf 7231862348601457147924) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13355901063) (lf 3522881) (lf 118760544075846) (lf 13355901063)) (node (lf 11611234443) (lf 7379517363785671557136) (lf 11611234443) (lf 11611234443)) (node (lf 127008023060679) (lf 105564659515436) (lf 127008023060679) (lf 127008023060679)) (node (lf 7852564517) (lf 1071975468972752984) (lf 7852564517) (lf 7852564517))) (node (node (lf 7527046286980775231620) (lf 3375481) (lf 882796791798988838) (lf 7527046286980775231620)) (node (lf 7717953587) (lf 819754091852234776) (lf 7717953587) (lf 7717953587)) (node (lf 112713566560397) (lf 8265042170506912530496) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507057873101) (lf 7231952413996934955016) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 98966046916740) (lf 878307491057238046) (lf 140751984590928) (lf 98966046916740)) (node (lf 9076653869361651925158) (lf 7896017197248293535772) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 119311441748119) (lf 1130531059214909452) (lf 119311441748119) (lf 119311441748119)) (node (lf 974951) (lf 1153011673955860492) (lf 974951) (lf 974951))) (node (node (lf 10551960982613777399830) (lf 13690830915) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12953559213) (lf 8265042151815214858270) (lf 12953559213) (lf 12953559213)) (node (lf 794717) (lf 747687708499165220) (lf 794717) (lf 794717)) (node (lf 3408145) (lf 1153049057888632852) (lf 3408145) (lf 3408145)))))) (node (node (node (node (node (lf 90117) (lf 3490067) (lf 91269531746326) (lf 90117)) (node (lf 999886538786652302) (lf 14362001475) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1564735) (lf 112160789856286) (lf 1564735) (lf 1564735)) (node (lf 6241755165) (lf 1130512369127571492) (lf 6241755165) (lf 6241755165))) (node (node (lf 40133852209159) (lf 3293509) (lf 14496235600) (lf 40133852209159)) (node (lf 1417261) (lf 7379562399781945344016) (lf 1417261) (lf 1417261)) (node (lf 1646665) (lf 112161729380396) (lf 1646665) (lf 1646665)) (node (lf 15638241445) (lf 1130534363923857512) (lf 15638241445) (lf 15638241445))) (node (node (lf 25840603766799) (lf 3187075) (lf 8707908129171172032550) (lf 25840603766799)) (node (lf 16308936883) (lf 1008905279020367896) (lf 16308936883) (lf 16308936883)) (node (lf 990904631520952460) (lf 8855401031261475225664) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 132507057627309) (lf 8707691939896383438856) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 30238247673875) (lf 963877533244899358) (lf 140753863868496) (lf 30238247673875)) (node (lf 1515577) (lf 7379517370382741323804) (lf 1515577) (lf 1515577)) (node (lf 135804250415255) (lf 16845488142) (lf 135804250415255) (lf 135804250415255)) (node (lf 7986798679) (lf 7969822179145682452492) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 1335443) (lf 3359007) (lf 1153049058022850582) (lf 1335443)) (node (lf 88255274378863047984037892) (lf 963849490866044944) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12819226783) (lf 963869282075574312) (lf 12819226783) (lf 12819226783)) (node (lf 14967038111) (lf 1130534359494672422) (lf 14967038111) (lf 14967038111))) (node (node (lf 109960357789828) (lf 3211601) (lf 135255500439656) (lf 109960357789828)) (node (lf 15906349229) (lf 85764591550488) (lf 15906349229) (lf 15906349229)) (node (lf 57729259970569) (lf 7896125293534955274286) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040927463) (lf 6789032397843495747592) (lf 16040927463) (lf 16040927463))) (node (node (lf 11745222795) (lf 10939924496) (lf 8560262128882793775160) (lf 11745222795)) (node (lf 103916265447589) (lf 963880277192015896) (lf 103916265447589) (lf 103916265447589)) (node (lf 44535388905489) (lf 123159664394326) (lf 44535388905489) (lf 44535388905489)) (node (lf 16175194343) (lf 972852292208951304) (lf 16175194343) (lf 16175194343))) (node (node (lf 118209782145159) (lf 548904) (lf 118209782145159) (lf 118209782145159)) (node (lf 3825639449) (lf 8855446047466539712540) (lf 3825639449) (lf 3825639449)) (node (lf 53332287348761) (lf 1044920335634071572) (lf 53332287348761) (lf 53332287348761)) (node (lf 7047159865) (lf 1153055654421626892) (lf 7047159865) (lf 7047159865)))) (node (node (node (lf 11074084997) (lf 3424553) (lf 108862791794726) (lf 11074084997)) (node (lf 88859811084653856798556166) (lf 7526983229984559317008) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 581699) (lf 1008916274136809512) (lf 581699) (lf 581699)) (node (lf 843877) (lf 972885282054144068) (lf 843877) (lf 843877))) (node (node (lf 24740957921293) (lf 3375457) (lf 1153012775078117412) (lf 24740957921293)) (node (lf 16040452263) (lf 918821190502694936) (lf 16040452263) (lf 16040452263)) (node (lf 119310502109321) (lf 109963242962996) (lf 119310502109321) (lf 119310502109321)) (node (lf 7584161833) (lf 6124994647185017716744) (lf 7584161833) (lf 7584161833))) (node (node (lf 79724190736521) (lf 1335320) (lf 8560181070686570725444) (lf 79724190736521)) (node (lf 1499191) (lf 6641539521041959993372) (lf 1499191) (lf 1499191)) (node (lf 16309215443) (lf 1130512367248523272) (lf 16309215443) (lf 16309215443)) (node (lf 16175194349) (lf 6051198665889813790732) (lf 16175194349) (lf 16175194349))) (node (node (lf 48932092846089) (lf 11677491246) (lf 48932092846089) (lf 48932092846089)) (node (lf 516147) (lf 7379472335485979164702) (lf 516147) (lf 516147)) (node (lf 14564376776) (lf 16845684774) (lf 14564376776) (lf 14564376776)) (node (lf 17248813248) (lf 101165002326036) (lf 17248813248) (lf 17248813248)))) (node (node (node (lf 2617434119) (lf 3359035) (lf 135252279214136) (lf 2617434119)) (node (lf 57728185999397) (lf 7084333429808762830864) (lf 57728185999397) (lf 57728185999397)) (node (lf 8412634141899923931268) (lf 7896017206044386557996) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990851) (lf 140750777180230) (lf 1990851) (lf 1990851))) (node (node (lf 95118293082253) (lf 3195245) (lf 9076689887159191650340) (lf 95118293082253)) (node (lf 16174653585) (lf 819749693805658136) (lf 16174653585) (lf 16174653585)) (node (lf 44535388921869) (lf 7896125297933001785398) (lf 44535388921869) (lf 44535388921869)) (node (lf 16040943819) (lf 6125057697579801018376) (lf 16040943819) (lf 16040943819))) (node (node (lf 15944596496403) (lf 963856087936163868) (lf 1062958370958999622) (lf 15944596496403)) (node (lf 105015777091735) (lf 6715389547731715719196) (lf 105015777091735) (lf 105015777091735)) (node (lf 65426915254343) (lf 9395462156) (lf 65426915254343) (lf 65426915254343)) (node (lf 9224480056519836713138) (lf 17181016076) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10478164998020038606868) (lf 918844288233209928) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 2056363) (lf 7084369466302363254814) (lf 2056363) (lf 2056363)) (node (lf 1827027) (lf 15838961772) (lf 1827027) (lf 1827027)) (node (lf 3178761) (lf 828743700665794580) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1106053) (lf 3375385) (lf 118757322850326) (lf 1106053)) (node (lf 303139) (lf 15033983072) (lf 303139) (lf 303139)) (node (lf 532543) (lf 131951999451166) (lf 532543) (lf 532543)) (node (lf 123160135041180) (lf 1071946881670430756) (lf 123160135041180) (lf 123160135041180))) (node (node (lf 40134926016521) (lf 3227975) (lf 16375513168) (lf 40134926016521)) (node (lf 11068316684945203691532) (lf 105562780467216) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 40136939708425) (lf 131952938975276) (lf 40136939708425) (lf 40136939708425)) (node (lf 16443547845) (lf 1130538761970434152) (lf 16443547845) (lf 16443547845))) (node (node (lf 9961448974183116652550) (lf 3383707) (lf 882806687403638840) (lf 9961448974183116652550)) (node (lf 1482805) (lf 900819985864507416) (lf 1482805) (lf 1482805)) (node (lf 1062970472097415308) (lf 8265060189303468556360) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 8855504637150434525356) (lf 882780299124572168) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 47830836387863) (lf 10603749406) (lf 1153055659521900632) (lf 47830836387863)) (node (lf 3825655861) (lf 100066027552796) (lf 3825655861) (lf 3825655861)) (node (lf 9076798002144061571270) (lf 1130511268139532302) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 135805928128694) (lf 7969876222341210996748) (lf 135805928128694) (lf 135805928128694)))) (node (node (node (lf 872488965) (lf 3490079) (lf 101166076067876) (lf 872488965)) (node (lf 125906229502117) (lf 702640709391581200) (lf 125906229502117) (lf 125906229502117)) (node (lf 1441187619047702584) (lf 900819985864507432) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 12986944728738600517712) (lf 1130511270958104632) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 1006739467) (lf 3424597) (lf 135255768875116) (lf 1006739467)) (node (lf 1433647) (lf 864776894657298456) (lf 1433647) (lf 1433647)) (node (lf 57730333745161) (lf 117659421818926) (lf 57730333745161) (lf 57730333745161)) (node (lf 16577847527) (lf 7969624018563054534664) (lf 16577847527) (lf 16577847527))) (node (node (lf 11745353871) (lf 85766403489816) (lf 1153040264211398712) (lf 11745353871)) (node (lf 134702591025317) (lf 963882476215304216) (lf 134702591025317) (lf 134702591025317)) (node (lf 62128917192777) (lf 1130480481410842632) (lf 62128917192777) (lf 62128917192777)) (node (lf 1080995317913796782) (lf 140746615816200) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 963870385950048390) (lf 864785697394393132) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 3825541145) (lf 783713199668396062) (lf 3825541145) (lf 3825541145)) (node (lf 6510288969) (lf 140754333892628) (lf 6510288969) (lf 6510288969)) (node (lf 1693417238545760312) (lf 108861181181966) (lf 1693417238545760312) (lf 1693417238545760312)))) (node (node (node (lf 13221601413) (lf 3457325) (lf 129753513033766) (lf 13221601413)) (node (lf 819750800901554310) (lf 783705503087001616) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1630403) (lf 1080976068271767592) (lf 1630403) (lf 1630403)) (node (lf 1892581) (lf 1130533261996294212) (lf 1892581) (lf 1892581))) (node (node (lf 42333143932933) (lf 3490145) (lf 8560118002699601379364) (lf 42333143932933)) (node (lf 131403384971431) (lf 10603446296) (lf 131403384971431) (lf 131403384971431)) (node (lf 972888033719779464) (lf 117659824472116) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 132506789404873) (lf 90169080578056) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 79724123619464) (lf 711654507528044572) (lf 1044942872669454404) (lf 79724123619464)) (node (lf 65424767508519) (lf 8855148809891132719132) (lf 65424767508519) (lf 65424767508519)) (node (lf 5570600981) (lf 1044920334828765192) (lf 5570600981) (lf 5570600981)) (node (lf 141303419347177) (lf 90169349013516) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 10330573028832560988168) (lf 12080930868) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 11584834534455200006170) (lf 94568603549726) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 761939) (lf 13154607172) (lf 761939) (lf 761939)) (node (lf 3162371) (lf 118757188632596) (lf 3162371) (lf 3162371)))) (node (node (node (lf 10134560903) (lf 3506491) (lf 118760409858116) (lf 10134560903)) (node (lf 10920940896786378440740) (lf 8855220860888101011472) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 12027736550504451858498) (lf 7527091331768779194412) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 7315726437) (lf 138004547862608) (lf 7315726437) (lf 7315726437))) (node (node (lf 112710479093893) (lf 3285391) (lf 1153051257985663012) (lf 112710479093893)) (node (lf 131953073684624) (lf 1008900880973791256) (lf 131953073684624) (lf 131953073684624)) (node (lf 59928820162573) (lf 8855401025763917086774) (lf 59928820162573) (lf 59928820162573)) (node (lf 1941613) (lf 1153011673687425032) (lf 1941613) (lf 1941613))) (node (node (lf 1677893637) (lf 10469531676) (lf 8707908146763358076998) (lf 1677893637)) (node (lf 135802102669463) (lf 7527055294175667142684) (lf 135802102669463) (lf 135802102669463)) (node (lf 65426780905495) (lf 1130504670935449612) (lf 65426780905495) (lf 65426780905495)) (node (lf 134706416615604) (lf 7305649320498383061004) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 990878240020267148) (lf 13423108168) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4362575925) (lf 100066161770526) (lf 4362575925) (lf 4362575925)) (node (lf 1728715) (lf 16375832692) (lf 1728715) (lf 1728715)) (node (lf 3195149) (lf 8560181044298291658772) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1597573) (lf 3490073) (lf 135249997512726) (lf 1597573)) (node (lf 1351843) (lf 702640708586242064) (lf 1351843) (lf 1351843)) (node (lf 4228243487) (lf 1008900880973791272) (lf 4228243487) (lf 4228243487)) (node (lf 6510338079) (lf 828753601303609382) (lf 6510338079) (lf 6510338079))) (node (node (lf 79791760605869319544422404) (lf 3375433) (lf 129756868477016) (lf 79791760605869319544422404)) (node (lf 11068532865973856010252) (lf 109960827043856) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 57730333745223) (lf 8264961095818015064110) (lf 57730333745223) (lf 57730333745223)) (node (lf 7047274567) (lf 1130537662727225452) (lf 7047274567) (lf 7047274567))) (node (node (lf 9731956875) (lf 3506559) (lf 1153029269094957112) (lf 9731956875)) (node (lf 64325255864341) (lf 1080963973643681816) (lf 64325255864341) (lf 64325255864341)) (node (lf 130856783528134) (lf 117661166649416) (lf 130856783528134) (lf 130856783528134)) (node (lf 1957999) (lf 9002893888271801679880) (lf 1957999) (lf 1957999))) (node (node (lf 84023517546404981246148614) (lf 95668450738216) (lf 9076897090125446414440) (lf 84023517546404981246148614)) (node (lf 31339772715033) (lf 8855301932278463594524) (lf 31339772715033) (lf 31339772715033)) (node (lf 9076798002144061472918) (lf 140754333843470) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 7986913369) (lf 972854491232206860) (lf 7986913369) (lf 7986913369)))) (node (node (node (lf 1409392645) (lf 3227941) (lf 118758262374436) (lf 1409392645)) (node (lf 1026919682161262724) (lf 6715317483540607893520) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 12953575609) (lf 1080963973643681832) (lf 12953575609) (lf 12953575609)) (node (lf 1585320401323098192) (lf 1130531062167699512) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 11476787339) (lf 3359063) (lf 135256305746036) (lf 11476787339)) (node (lf 11142328850567594852390) (lf 1008892084880637976) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 99135754527527676485861384) (lf 7084369478396991160372) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16577781927) (lf 6789041405042750504968) (lf 16577781927) (lf 16577781927))) (node (node (lf 44531361898509) (lf 109955995164696) (lf 9076843020541638803512) (lf 44531361898509)) (node (lf 134702859460757) (lf 1080981565829988376) (lf 134702859460757) (lf 134702859460757)) (node (lf 12396716473473078755400) (lf 16845438984) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 62129856913489) (lf 8707908112678497615880) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 31337759301653) (lf 11544059948) (lf 31337759301653) (lf 31337759301653)) (node (lf 105565532897460) (lf 918821190502776862) (lf 105565532897460) (lf 105565532897460)) (node (lf 5973286937) (lf 738675561106538518) (lf 5973286937) (lf 5973286937)) (node (lf 210014640652382) (lf 129751902421006) (lf 210014640652382) (lf 210014640652382)))) (node (node (node (lf 1105927) (lf 3506479) (lf 107764488110136) (lf 1105927)) (node (lf 8486322024707295297670) (lf 918813493921382416) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5167980613) (lf 15033172008) (lf 5167980613) (lf 5167980613)) (node (lf 1876131) (lf 1130538759554515012) (lf 1876131) (lf 1876131))) (node (node (lf 86321394720907) (lf 3195235) (lf 1153022670682914852) (lf 86321394720907)) (node (lf 12953444525) (lf 105557411561496) (lf 12953444525) (lf 12953444525)) (node (lf 1663051) (lf 7379562420672666271798) (lf 1663051) (lf 1663051)) (node (lf 128108541542600) (lf 108860778528776) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 82814444134824463330082835) (lf 783715955829489692) (lf 8560262135479863541828) (lf 82814444134824463330082835)) (node (lf 65424633159703) (lf 864776894657396764) (lf 65424633159703) (lf 65424633159703)) (node (lf 12544308438262711205956) (lf 1098963530357309448) (lf 12544308438262711205956) (lf 12544308438262711205956)) (node (lf 1153054011731837160) (lf 108861046964236) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 221203) (lf 13087719478) (lf 221203) (lf 221203)) (node (lf 1548443) (lf 8264925058224903012382) (lf 1548443) (lf 1548443)) (node (lf 778267) (lf 16845946950) (lf 778267) (lf 778267)) (node (lf 3227907) (lf 134150351650836) (lf 3227907) (lf 3227907)))) (node (node (node (lf 11208351879) (lf 3440961) (lf 135253084520516) (lf 11208351879)) (node (lf 3154485291) (lf 8264952072126085890064) (lf 3154485291) (lf 3154485291)) (node (lf 14430052551) (lf 7896071249239915102252) (lf 14430052551) (lf 14430052551)) (node (lf 7315693637) (lf 1044953871208480856) (lf 7315693637) (lf 7315693637))) (node (node (lf 7526974222789667537028) (lf 3482023) (lf 8560118003799113007142) (lf 7526974222789667537028)) (node (lf 1466419) (lf 963865983540641816) (lf 1466419) (lf 1466419)) (node (lf 100344827939109294114947084) (lf 131953610063926) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 59930162339885) (lf 8560036922513145774088) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 99516339626117) (lf 783715955963707422) (lf 1062968266563715152) (lf 99516339626117)) (node (lf 135802505322663) (lf 6715425576528734748700) (lf 135802505322663) (lf 135802505322663)) (node (lf 103367511432038939215052822) (lf 85221547048972) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16443539636) (lf 8781388846397831544844) (lf 16443539636) (lf 16443539636))) (node (node (lf 1302559) (lf 1080976068271767619) (lf 1302559) (lf 1302559)) (node (lf 4094074909) (lf 8855301933377975222302) (lf 4094074909) (lf 4094074909)) (node (lf 1663131) (lf 16846340214) (lf 1663131) (lf 1663131)) (node (lf 3211535) (lf 9002983966861419020308) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 1597575) (lf 3440925) (lf 7969876227838769135638) (lf 1597575)) (node (lf 1351717) (lf 810727101253746704) (lf 1351717) (lf 1351717)) (node (lf 12953575599) (lf 11677319208) (lf 12953575599) (lf 12953575599)) (node (lf 15101321431) (lf 1044926383417786406) (lf 15101321431) (lf 15101321431))) (node (node (lf 110510650499205) (lf 3375437) (lf 17181638744) (lf 110510650499205)) (node (lf 12684992677) (lf 8265105194513416765456) (lf 12684992677) (lf 12684992677)) (node (lf 57729796874309) (lf 8265006131814288850990) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449927719) (lf 1130538762775740532) (lf 7449927719) (lf 7449927719))) (node (node (lf 10671497359) (lf 900827137522073616) (lf 1044936275599687736) (lf 10671497359)) (node (lf 101716973740197) (lf 1008911876090232856) (lf 101716973740197) (lf 101716973740197)) (node (lf 130856783495310) (lf 8855401037858544992332) (lf 130856783495310) (lf 130856783495310)) (node (lf 7449960495) (lf 7969885227341442498568) (lf 7449960495) (lf 7449960495))) (node (node (lf 118209782145171) (lf 109964249595944) (lf 1153056760912593012) (lf 118209782145171)) (node (lf 35737953542169) (lf 8265060165114212745244) (lf 35737953542169) (lf 35737953542169)) (node (lf 5973401673) (lf 1130504671472320532) (lf 5973401673) (lf 5973401673)) (node (lf 7986683961) (lf 8560262104693537964044) (lf 7986683961) (lf 7986683961)))) (node (node (node (lf 4630683653) (lf 3211559) (lf 134151425392676) (lf 4630683653)) (node (lf 25841275035655) (lf 6346391609265000529936) (lf 25841275035655) (lf 25841275035655)) (node (lf 17248559293) (lf 1080969471201902632) (lf 17248559293) (lf 17248559293)) (node (lf 123709958095064) (lf 1130538758749208632) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 1155085) (lf 3391835) (lf 7231871364596804927524) (lf 1155085)) (node (lf 11745452199) (lf 783713199668314136) (lf 11745452199) (lf 11745452199)) (node (lf 128107668906183) (lf 7527136372163099492404) (lf 128107668906183) (lf 128107668906183)) (node (lf 7047274537) (lf 666607517010395144) (lf 7047274537) (lf 7047274537))) (node (node (lf 10035389073414974177288) (lf 117653516083224) (lf 1153055657374416952) (lf 10035389073414974177288)) (node (lf 9002857885867424759956) (lf 16107044888) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 101553901350691461164236816) (lf 1130494775062216712) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 1657386792662138960) (lf 1153051256106614792) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 48932092846103) (lf 918829992434565166) (lf 48932092846103) (lf 48932092846103)) (node (lf 516157) (lf 10603528222) (lf 516157) (lf 516157)) (node (lf 6510288921) (lf 1130538756467507222) (lf 6510288921) (lf 6510288921)) (node (lf 1720439936224313406) (lf 140747018469390) (lf 1720439936224313406) (lf 1720439936224313406)))) (node (node (node (lf 4764803079) (lf 3424565) (lf 127555697705016) (lf 4764803079)) (node (lf 31338833174537) (lf 6420241635954756255760) (lf 31338833174537) (lf 31338833174537)) (node (lf 125907571875973) (lf 8264925065921484406828) (lf 125907571875973) (lf 125907571875973)) (node (lf 1892515) (lf 1130531063107223622) (lf 1892515) (lf 1892515))) (node (node (lf 112710479093899) (lf 3178857) (lf 8781532974780047196196) (lf 112710479093899)) (node (lf 16174817455) (lf 131948911853592) (lf 16174817455) (lf 16174817455)) (node (lf 1925323) (lf 105565330604086) (lf 1925323) (lf 1925323)) (node (lf 7449960523) (lf 129751499767816) (lf 7449960523) (lf 7449960523))) (node (node (lf 12013723795) (lf 900805692213452828) (lf 9076843027138708570180) (lf 12013723795)) (node (lf 101717107957927) (lf 1008892084880736284) (lf 101717107957927) (lf 101717107957927)) (node (lf 12544308438262711091220) (lf 140747891343368) (lf 12544308438262711091220) (lf 12544308438262711091220)) (node (lf 16577896691) (lf 129751768203276) (lf 16577896691) (lf 16577896691))) (node (node (lf 1269899) (lf 12886237248) (lf 1269899) (lf 1269899)) (node (lf 2056383) (lf 7896017198347805163550) (lf 2056383) (lf 2056383)) (node (lf 1810643) (lf 14496784472) (lf 1810643) (lf 1810643)) (node (lf 3449251) (lf 7969732111551181389844) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13356032135) (lf 3547567) (lf 127556637229126) (lf 13356032135)) (node (lf 15772000427) (lf 7527091316375616405520) (lf 15772000427) (lf 15772000427)) (node (lf 118210990497927) (lf 7527172396562072010796) (lf 118210990497927) (lf 118210990497927)) (node (lf 6778560549) (lf 1098997066737025112) (lf 6778560549) (lf 6778560549))) (node (node (lf 7527046286980976582788) (lf 3408249) (lf 8707745999584586399782) (lf 7527046286980976582788)) (node (lf 7717969971) (lf 864790088797028376) (lf 7717969971) (lf 7717969971)) (node (lf 130306960629957) (lf 109964048269376) (lf 130306960629957) (lf 130306960629957)) (node (lf 132507057873069) (lf 7305739390291907379208) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 810733704834072708) (lf 900806791724818462) (lf 1062977062656868432) (lf 810733704834072708)) (node (lf 9076653869361651925142) (lf 8264952078723155656732) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 122610110881991) (lf 1130533258238197772) (lf 122610110881991) (lf 122610110881991)) (node (lf 974935) (lf 7231871351402665394188) (lf 974935) (lf 974935))) (node (node (lf 10551960982613777399822) (lf 13691805772) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12953559197) (lf 109961766567966) (lf 12953559197) (lf 12953559197)) (node (lf 6510321741) (lf 1130494776941264932) (lf 6510321741) (lf 6510321741)) (node (lf 3440913) (lf 1153051256911921172) (lf 3440913) (lf 3440913)))))) (node (node (node (node (node (lf 548871) (lf 3162391) (lf 101165136543766) (lf 548871)) (node (lf 999903581552459926) (lf 14362894422) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4362592311) (lf 8855401012569777553438) (lf 4362592311) (lf 4362592311)) (node (lf 15101305037) (lf 1044925283906158628) (lf 15101305037) (lf 15101305037))) (node (node (lf 13745036271621) (lf 3342661) (lf 15570108496) (lf 13745036271621)) (node (lf 59926403964965) (lf 7527136352371890192400) (lf 59926403964965) (lf 59926403964965)) (node (lf 44535120453701) (lf 8855401020266358947884) (lf 44535120453701) (lf 44535120453701)) (node (lf 16443613413) (lf 1099005862830047336) (lf 16443613413) (lf 16443613413))) (node (node (lf 25840603750411) (lf 3219847) (lf 1153049059096592422) (lf 25840603750411)) (node (lf 12282388627) (lf 1080962874132037656) (lf 12282388627) (lf 12282388627)) (node (lf 1062962225558880396) (lf 117660629778496) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 130307497500845) (lf 9076626821371245559816) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 47830433718291) (lf 1080971123556745246) (lf 8707908156658962727000) (lf 47830433718291)) (node (lf 35737953558581) (lf 7527091322972686172188) (lf 35737953558581) (lf 35737953558581)) (node (lf 135804116164807) (lf 738675560569667598) (lf 135804116164807) (lf 135804116164807)) (node (lf 7986667575) (lf 8560117989505461846028) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 1597587) (lf 3408159) (lf 1153051257046138902) (lf 1597587)) (node (lf 88255274414891845003001860) (lf 1080943082922508304) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1581121) (lf 1008905279020367912) (lf 1581121) (lf 1581121)) (node (lf 1826975) (lf 1130537658029604902) (lf 1826975) (lf 1826975))) (node (node (lf 109960827576454) (lf 3244369) (lf 17181769832) (lf 109960827576454)) (node (lf 15906218125) (lf 774704900767711256) (lf 15906218125) (lf 15906218125)) (node (lf 57730333810761) (lf 8265060175009817395246) (lf 57730333810761) (lf 57730333810761)) (node (lf 16577798375) (lf 7231754255613330292744) (lf 16577798375) (lf 16577798375))) (node (node (lf 96217938911367) (lf 9664225296) (lf 8707836081472738623544) (lf 96217938911367)) (node (lf 103916265447573) (lf 1008916274136809496) (lf 103916265447573) (lf 103916265447573)) (node (lf 62128917192781) (lf 131955757547606) (lf 62128917192781) (lf 62128917192781)) (node (lf 16175194287) (lf 1044909887320621064) (lf 16175194287) (lf 16175194287))) (node (node (lf 819742003734659206) (lf 1597480) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 35737953443865) (lf 123155772080156) (lf 35737953443865) (lf 35737953443865)) (node (lf 5973401673) (lf 1130533258775068692) (lf 5973401673) (lf 5973401673)) (node (lf 1693418338862825560) (lf 90169483231246) (lf 1693418338862825560) (lf 1693418338862825560)))) (node (node (node (lf 13221568645) (lf 3457321) (lf 11140726822) (lf 13221568645)) (node (lf 88859811120682653817520134) (lf 8855148803294062952464) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 614467) (lf 1080973869248479272) (lf 614467) (lf 614467)) (node (lf 827427) (lf 1130522266879852612) (lf 827427) (lf 827427))) (node (node (lf 42333143965709) (lf 3408225) (lf 7231952429390097743908) (lf 42333143965709)) (node (lf 16040583343) (lf 963857187447488536) (lf 16040583343) (lf 16040583343)) (node (lf 128106595131529) (lf 8265060178308352278580) (lf 128106595131529) (lf 128106595131529)) (node (lf 62129453998121) (lf 7305586267904576503816) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 9731956877) (lf 548888) (lf 8707755023276515573828) (lf 9731956877)) (node (lf 31339772796967) (lf 7526983236581629083676) (lf 31339772796967) (lf 31339772796967)) (node (lf 14430134419) (lf 137997836746760) (lf 14430134419) (lf 14430134419)) (node (lf 141303419363561) (lf 82472767504396) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 10330428896601853558792) (lf 13087653934) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 516139) (lf 7527046288075924013086) (lf 516139) (lf 516139)) (node (lf 123159866687688) (lf 12349300792) (lf 123159866687688) (lf 123159866687688)) (node (lf 141303352131776) (lf 107762072190996) (lf 141303352131776) (lf 141303352131776)))) (node (node (node (lf 4764917767) (lf 3391803) (lf 17181376568) (lf 4764917767)) (node (lf 57727112224777) (lf 7379481334988652527632) (lf 57727112224777) (lf 57727112224777)) (node (lf 1026930679425286276) (lf 8264952087519248678956) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1990819) (lf 138003205521488) (lf 1990819) (lf 1990819))) (node (node (lf 112710479126669) (lf 3244397) (lf 1153030367264423972) (lf 112710479126669)) (node (lf 16174817425) (lf 864785690750451736) (lf 16174817425) (lf 16174817425)) (node (lf 51132727140421) (lf 8265060179407863906358) (lf 51132727140421) (lf 51132727140421)) (node (lf 16040943787) (lf 6789140484234552836104) (lf 16040943787) (lf 16040943787))) (node (node (lf 1946329107) (lf 963877533110681628) (lf 140750776565830) (lf 1946329107)) (node (lf 135802505339063) (lf 7895981168451274506268) (lf 135802505339063) (lf 135802505339063)) (node (lf 48934106488855) (lf 10403020812) (lf 48934106488855) (lf 48934106488855)) (node (lf 2007157) (lf 6125057699778824273932) (lf 2007157) (lf 2007157))) (node (node (lf 10478164998020038606860) (lf 963880277192015939) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 2056347) (lf 7527091324072197799966) (lf 2056347) (lf 2056347)) (node (lf 1827019) (lf 16846258284) (lf 1827019) (lf 1827019)) (node (lf 3211529) (lf 9002839851673342902292) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1138821) (lf 3408153) (lf 127553416003606) (lf 1138821)) (node (lf 319523) (lf 16107462768) (lf 319523) (lf 319523)) (node (lf 4228309039) (lf 900814488306286632) (lf 4228309039) (lf 4228309039)) (node (lf 1826911) (lf 1130534359360454692) (lf 1826911) (lf 1826911))) (node (node (lf 40134926082057) (lf 3260743) (lf 16509747280) (lf 40134926082057)) (node (lf 11068532865973856059428) (lf 7527172381168909221904) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 48933703852103) (lf 8264952088618760306734) (lf 48933703852103) (lf 48933703852103)) (node (lf 16443547813) (lf 140753058881640) (lf 16443547813) (lf 16443547813))) (node (node (lf 9961448981879765196806) (lf 3408255) (lf 7969876246530466807864) (lf 9961448981879765196806)) (node (lf 29140480991253) (lf 918834384642424856) (lf 29140480991253) (lf 29140480991253)) (node (lf 13624729743) (lf 8855355999663247949896) (lf 13624729743) (lf 13624729743)) (node (lf 1080994218401956012) (lf 7969876220142187741192) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 47832447000599) (lf 13087522846) (lf 1153056759033544792) (lf 47832447000599)) (node (lf 35737953558569) (lf 7527136358968959959068) (lf 35737953558569) (lf 35737953558569)) (node (lf 8191327264458147414166) (lf 1044920335231418382) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1112522164304265398) (lf 8560172032700990390284) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 1409359877) (lf 3522847) (lf 107763145932836) (lf 1409359877)) (node (lf 810742502000967812) (lf 6346382602065745772560) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 175926223028284) (lf 918834384642424872) (lf 175926223028284) (lf 175926223028284)) (node (lf 1585320401457348696) (lf 138001057972280) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 9597722763) (lf 3473749) (lf 17181802604) (lf 9597722763)) (node (lf 61026049810471) (lf 900805692213133336) (lf 61026049810471) (lf 61026049810471)) (node (lf 99135164195684672269221896) (lf 8855446057362144362542) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16040911047) (lf 8559919828922833928200) (lf 16040911047) (lf 16040911047))) (node (node (lf 6420178585566483398790) (lf 107212852920344) (lf 8707908139066776682552) (lf 6420178585566483398790)) (node (lf 134702591025301) (lf 1080976068271767576) (lf 134702591025301) (lf 134702591025301)) (node (lf 53331750363153) (lf 1130481580922486792) (lf 53331750363153) (lf 53331750363153)) (node (lf 1974385) (lf 8560262102494514708488) (lf 1974385) (lf 1974385))) (node (node (lf 963870386419851398) (lf 900827139401121836) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 106115288719541) (lf 810734797835272222) (lf 106115288719541) (lf 106115288719541)) (node (lf 794713) (lf 10403102742) (lf 794713) (lf 794713)) (node (lf 2056435) (lf 9530114062) (lf 2056435) (lf 2056435)))) (node (node (node (lf 11074183301) (lf 3506477) (lf 130853024677926) (lf 11074183301)) (node (lf 1035927981531652258) (lf 810727101253877776) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1663171) (lf 13690830888) (lf 1663171) (lf 1663171)) (node (lf 1925349) (lf 1130534361507938372) (lf 1925349) (lf 1925349))) (node (node (lf 42334217805837) (lf 3514795) (lf 8707691955289546227748) (lf 42334217805837)) (node (lf 131404458746023) (lf 94560953106456) (lf 131404458746023) (lf 131404458746023)) (node (lf 1044945627757707400) (lf 8855446060660679245876) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1080992019110461640) (lf 91268592222216) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 1204243) (lf 878288799225069596) (lf 1062957271447371844) (lf 1204243)) (node (lf 65424767508503) (lf 86871887822876) (lf 65424767508503) (lf 65424767508503)) (node (lf 7852466245) (lf 1130531058946473992) (lf 7852466245) (lf 7852466245)) (node (lf 16175177961) (lf 91268860657676) (lf 16175177961) (lf 16175177961))) (node (node (lf 10330573028832560971784) (lf 12080144436) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 1564861) (lf 7084333437505344225310) (lf 1564861) (lf 1564861)) (node (lf 761931) (lf 16845930564) (lf 761931) (lf 761931)) (node (lf 3187075) (lf 127553281785876) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11208302727) (lf 3350935) (lf 127556503011396) (lf 11208302727)) (node (lf 10920940896786378440712) (lf 95667175669776) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 12027664485213765386246) (lf 8264961094718503436332) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 7852597349) (lf 138005084799056) (lf 7852597349) (lf 7852597349))) (node (node (lf 112711552835717) (lf 3309935) (lf 1153055656032239652) (lf 112711552835717)) (node (lf 1080969475363537040) (lf 11543085080) (lf 1080969475363537040) (lf 1080969475363537040)) (node (lf 59928551661581) (lf 117659958689846) (lf 59928551661581) (lf 59928551661581)) (node (lf 62129722712109) (lf 6789149491433807593480) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 3556974613) (lf 13087506460) (lf 9003056051943247773766) (lf 3556974613)) (node (lf 100617327796375) (lf 7895990175650529263644) (lf 100617327796375) (lf 100617327796375)) (node (lf 103367511432038939215151174) (lf 882790748511567884) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16443654324) (lf 7969732107153134878732) (lf 16443654324) (lf 16443654324))) (node (node (lf 990895282651873428) (lf 13422362691) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 4362575917) (lf 7527136360068471586846) (lf 4362575917) (lf 4362575917)) (node (lf 2056403) (lf 16846323828) (lf 2056403) (lf 2056403)) (node (lf 3244301) (lf 972858889278717972) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1138823) (lf 3522841) (lf 17181098006) (lf 1138823)) (node (lf 1368227) (lf 711647907975200784) (lf 1368227) (lf 1368227)) (node (lf 516143) (lf 11543085096) (lf 516143) (lf 516143)) (node (lf 778327) (lf 1130504672680280102) (lf 778327) (lf 778327))) (node (node (lf 79791760605869320014209030) (lf 3424585) (lf 130856380121176) (lf 79791760605869320014209030)) (node (lf 11611234469) (lf 8265060158517142978576) (lf 11611234469) (lf 11611234469)) (node (lf 48933166964745) (lf 100067235512366) (lf 48933166964745) (lf 48933166964745)) (node (lf 7047274535) (lf 1099009161364930670) (lf 7047274535) (lf 7047274535))) (node (node (lf 87420906365063) (lf 3539327) (lf 891813886658396216) (lf 87420906365063)) (node (lf 64324987297813) (lf 12214255640) (lf 64324987297813) (lf 64324987297813)) (node (lf 122059348295822) (lf 8855446071655795523656) (lf 122059348295822) (lf 122059348295822)) (node (lf 7584211051) (lf 9076680864566774104072) (lf 7584211051) (lf 7584211051))) (node (node (lf 84023517546408279781031942) (lf 100066497314856) (lf 1153055660595642472) (lf 84023517546408279781031942)) (node (lf 3825655849) (lf 105563585773596) (lf 3825655849) (lf 3825655849)) (node (lf 9076798001593970114710) (lf 10403086356) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7986913337) (lf 1044912086343876620) (lf 7986913337) (lf 7986913337)))) (node (node (node (lf 2483134469) (lf 3309861) (lf 127554355527716) (lf 2483134469)) (node (lf 8412526040113556504708) (lf 8264843985735028801552) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 17248559295) (lf 918839882200645672) (lf 17248559295) (lf 17248559295)) (node (lf 141302345490649) (lf 1130533261190987832) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 13624270987) (lf 3424599) (lf 17181868148) (lf 13624270987)) (node (lf 11142328842320922066958) (lf 10469212184) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 119310502125765) (lf 8264961099116549947444) (lf 119310502125765) (lf 119310502125765)) (node (lf 15503777959) (lf 81372987424776) (lf 15503777959) (lf 15503777959))) (node (node (lf 44531361898505) (lf 109964249595928) (lf 1153049060304551992) (lf 44531361898505)) (node (lf 134702322458773) (lf 14362001432) (lf 134702322458773) (lf 134702322458773)) (node (lf 12396644407632368042000) (lf 738675560167014408) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 62129722695761) (lf 9003056017858387312648) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 48929945346069) (lf 11543273516) (lf 48929945346069) (lf 48929945346069)) (node (lf 12416630964) (lf 963857187447570462) (lf 12416630964) (lf 12416630964)) (node (lf 729113) (lf 828747553654112278) (lf 729113) (lf 729113)) (node (lf 210014640652350) (lf 135249460641806) (lf 210014640652350) (lf 210014640652350)))) (node (node (node (lf 1006706695) (lf 3277107) (lf 108863999754296) (lf 1006706695)) (node (lf 31338833174565) (lf 963849490866176016) (lf 31338833174565) (lf 31338833174565)) (node (lf 97926681079912863791333380) (lf 16107044904) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925351) (lf 140754334285892) (lf 1925351) (lf 1925351))) (node (node (lf 95117487743115) (lf 3260771) (lf 7305793448880598712356) (lf 95117487743115)) (node (lf 11745468561) (lf 109955994943512) (lf 11745468561) (lf 11745468561)) (node (lf 12175328511995280900106) (lf 7527136373262611120182) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 131957033582792) (lf 9127460872) (lf 131957033582792) (lf 131957033582792))) (node (node (lf 10134659219) (lf 819744752848519196) (lf 8707836088069808390212) (lf 10134659219)) (node (lf 93694038668630720082395158) (lf 900805692213231644) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 12544200349672228290580) (lf 1130537656016338952) (lf 12544200349672228290580) (lf 12544200349672228290580)) (node (lf 1990771) (lf 9395896332) (lf 1990771) (lf 1990771))) (node (node (lf 1286299) (lf 918839888039215168) (lf 1286299) (lf 1286299)) (node (lf 2056381) (lf 95668115193886) (lf 2056381) (lf 2056381)) (node (lf 680011) (lf 1269840) (lf 680011) (lf 680011)) (node (lf 3293443) (lf 135249863294996) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13355835527) (lf 3473729) (lf 17181474884) (lf 13355835527)) (node (lf 3020251147) (lf 98965710602256) (lf 3020251147) (lf 3020251147)) (node (lf 15503794375) (lf 8265006130714777223212) (lf 15503794375) (lf 15503794375)) (node (lf 7315693605) (lf 1130531064315183192) (lf 7315693605) (lf 7315693605))) (node (node (lf 7527046280383705464964) (lf 3539313) (lf 8707691956389057855526) (lf 7527046280383705464964)) (node (lf 3691421747) (lf 1008901980485435416) (lf 3691421747) (lf 3691421747)) (node (lf 100344827939107644646129676) (lf 7527172407557188288576) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 13429734148749317144652) (lf 8707610875103090622472) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 85771907383428) (lf 878297595452440606) (lf 1098997064119550032) (lf 85771907383428)) (node (lf 135801968320663) (lf 7379508363183486566428) (lf 135801968320663) (lf 135801968320663)) (node (lf 103367511432038389123694614) (lf 137998105182220) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2023543) (lf 9002749775282748817420) (lf 2023543) (lf 2023543))) (node (node (lf 10551816850382935736334) (lf 1080976073842098252) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 4094009373) (lf 105563719991326) (lf 4094009373) (lf 4094009373)) (node (lf 9224371956932425629850) (lf 2097307) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3244303) (lf 8707908119275567382548) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 1204363) (lf 3473693) (lf 1062931982679932950) (lf 1204363)) (node (lf 29140078370853) (lf 819734300642705424) (lf 29140078370853) (lf 29140078370853)) (node (lf 12953575583) (lf 819754091852234792) (lf 12953575583) (lf 12953575583)) (node (lf 1843423) (lf 1130531060959739942) (lf 1843423) (lf 1843423))) (node (node (lf 79174032212100) (lf 3391821) (lf 129757942218856) (lf 79174032212100)) (node (lf 11611185293) (lf 117657408552976) (lf 11611185293) (lf 11611185293)) (node (lf 44535120437257) (lf 105564793733166) (lf 44535120437257) (lf 44535120437257)) (node (lf 7986798663) (lf 140753864188020) (lf 7986798663) (lf 7986798663))) (node (node (lf 11745239183) (lf 918841536031588368) (lf 1098979471933440056) (lf 11745239183)) (node (lf 101716973740181) (lf 1080969471201902616) (lf 101716973740181) (lf 101716973740181)) (node (lf 1071978770662473870) (lf 117661435084876) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 7449927727) (lf 8560181037701221892104) (lf 7449927727) (lf 7449927727))) (node (node (lf 100615985488007) (lf 112161125400616) (lf 100615985488007) (lf 100615985488007)) (node (lf 4362543157) (lf 112160655638556) (lf 4362543157) (lf 4362543157)) (node (lf 729175) (lf 137998642053140) (lf 729175) (lf 729175)) (node (lf 7852597337) (lf 8707836057283482812428) (lf 7852597337) (lf 7852597337)))) (node (node (node (lf 4630814725) (lf 3309863) (lf 135250937036836) (lf 4630814725)) (node (lf 56628003282983) (lf 6420178585559972954128) (lf 56628003282983) (lf 56628003282983)) (node (lf 17248559289) (lf 12885426216) (lf 17248559289) (lf 17248559289)) (node (lf 140752589668572) (lf 1130512371275055172) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 24740152582155) (lf 3440987) (lf 7305658340891777351716) (lf 24740152582155)) (node (lf 11745452175) (lf 810734797835190296) (lf 11745452175) (lf 11745452175)) (node (lf 119310502125705) (lf 8265006135112823734324) (lf 119310502125705) (lf 119310502125705)) (node (lf 7584161893) (lf 8559955857719852957704) (lf 7584161893) (lf 7584161893))) (node (node (lf 1225023080250851340) (lf 117660831105048) (lf 1153056756886061112) (lf 1225023080250851340)) (node (lf 9002839869819446395028) (lf 711654505716105244) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1728595) (lf 828747552714588168) (lf 1728595) (lf 1728595)) (node (lf 1657386792527921232) (lf 1153055654153191432) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 31337759285257) (lf 963865988708352046) (lf 31337759285257) (lf 31337759285257)) (node (lf 499763) (lf 6420241643651337650206) (lf 499763) (lf 499763)) (node (lf 123709622509769) (lf 11007123492) (lf 123709622509769) (lf 123709622509769)) (node (lf 141303419248833) (lf 82473304375316) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 1543626759) (lf 3359031) (lf 129754720993336) (lf 1543626759)) (node (lf 57728185999399) (lf 6641602564839673528336) (lf 57728185999399) (lf 57728185999399)) (node (lf 125907840311429) (lf 95669054717996) (lf 125907840311429) (lf 125907840311429)) (node (lf 1990891) (lf 1130533262130511942) (lf 1990891) (lf 1990891))) (node (node (lf 86321394720901) (lf 3211625) (lf 7969885242734605287460) (lf 86321394720901)) (node (lf 16174669969) (lf 327704) (lf 16174669969) (lf 16174669969)) (node (lf 1663115) (lf 7527172402059630149686) (lf 1663115) (lf 1663115)) (node (lf 7449960491) (lf 134149546344456) (lf 7449960491) (lf 7449960491))) (node (node (lf 14161207443) (lf 900827138327379996) (lf 1153049061109858372) (lf 14161207443)) (node (lf 101717107957911) (lf 1080949679992406044) (lf 101717107957911) (lf 101717107957911)) (node (lf 1761367) (lf 140754333794312) (lf 1761367) (lf 1761367)) (node (lf 16443662547) (lf 130851279847436) (lf 16443662547) (lf 16443662547))) (node (node (lf 1286173) (lf 12885450816) (lf 1286173) (lf 1286173)) (node (lf 1466539) (lf 8264952079822667284510) (lf 1466539) (lf 1466539)) (node (lf 1810635) (lf 16846094424) (lf 1810635) (lf 1810635)) (node (lf 3482023) (lf 8560027921910960783380) (lf 3482023) (lf 3482023)))) (node (node (node (lf 7305658333200028598407) (lf 3178821) (lf 130855172161606) (lf 7305658333200028598407)) (node (lf 11745452171) (lf 8264961079325340647440) (lf 11745452171) (lf 11745452171)) (node (lf 15503909063) (lf 8265042159511796252716) (lf 15503909063) (lf 15503909063)) (node (lf 15906709733) (lf 1130537661385048152) (lf 15906709733) (lf 15906709733))) (node (node (lf 1171471) (lf 3424633) (lf 1062940778772955174) (lf 1171471)) (node (lf 92487031301390908245950482) (lf 900818886352863256) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 121509793800333) (lf 7896125303430559924288) (lf 121509793800333) (lf 121509793800333)) (node (lf 130307900154029) (lf 828737103596027912) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 98966516703364) (lf 900806791725080606) (lf 1099005860212703312) (lf 98966516703364)) (node (lf 9076626847213796245654) (lf 8855247889082935050268) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122610110881943) (lf 1130537656284774412) (lf 122610110881943) (lf 122610110881943)) (node (lf 974903) (lf 747674509326467084) (lf 974903) (lf 974903))) (node (node (lf 86441664369572064459407374) (lf 1080981571400237142) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12685058221) (lf 7896125284738862252062) (lf 12685058221) (lf 12685058221)) (node (lf 6510321693) (lf 828752501791981604) (lf 6510321693) (lf 6510321693)) (node (lf 3457297) (lf 1153055654958497812) (lf 3457297) (lf 3457297)))))) (node (node (node (node (node (lf 155659) (lf 3211543) (lf 108861718052886) (lf 155659)) (node (lf 999903581552459918) (lf 15033720928) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 4362592303) (lf 117658348077086) (lf 4362592303) (lf 4362592303)) (node (lf 15101304989) (lf 1130531060825522212) (lf 15101304989) (lf 15101304989))) (node (node (lf 22541666230281) (lf 3162439) (lf 15838576720) (lf 22541666230281)) (node (lf 59927477723173) (lf 7896071233846752313360) (lf 59927477723173) (lf 59927477723173)) (node (lf 48933166964805) (lf 117659287601196) (lf 48933166964805) (lf 48933166964805)) (node (lf 15906676933) (lf 1130537662458789992) (lf 15906676933) (lf 15906676933))) (node (node (lf 25840603750407) (lf 3416479) (lf 1153051258119880742) (lf 25840603750407)) (node (lf 16308953267) (lf 12080021528) (lf 16308953267) (lf 16308953267)) (node (lf 1062970472097464460) (lf 123158187999296) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1080994218402152652) (lf 1153022668803866632) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 17044108140551) (lf 10603487262) (lf 9076843038133824847960) (lf 17044108140551)) (node (lf 31339772813353) (lf 7896026204447548293148) (lf 31339772813353) (lf 31339772813353)) (node (lf 118211661586583) (lf 1130494775464869902) (lf 118211661586583) (lf 118211661586583)) (node (lf 135805928259798) (lf 9002839847275296391180) (lf 135805928259798) (lf 135805928259798)))) (node (node (node (lf 7158066364012550996100) (lf 3440927) (lf 1153056754604359702) (lf 7158066364012550996100)) (node (lf 88255274414894044026257412) (lf 9663873040) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1441187619047702584) (lf 12080021544) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1843297) (lf 1130538757541249062) (lf 1843297) (lf 1843297))) (node (node (lf 109960827576452) (lf 3375445) (lf 130857722298476) (lf 109960827576452)) (node (lf 130303739076749) (lf 783712100156669976) (lf 130303739076749) (lf 130303739076749)) (node (lf 48933703852041) (lf 8855355985369596788782) (lf 48933703852041) (lf 48933703852041)) (node (lf 15638257863) (lf 7305541231908302716936) (lf 15638257863) (lf 15638257863))) (node (node (lf 10671480967) (lf 13087408144) (lf 8781623057767711047736) (lf 10671480967)) (node (lf 134702859493557) (lf 1080973869248479256) (lf 134702859493557) (lf 134702859493557)) (node (lf 53331750395921) (lf 131956428636256) (lf 53331750395921) (lf 53331750395921)) (node (lf 16040943791) (lf 1062924286098538504) (lf 16040943791) (lf 16040943791))) (node (node (lf 963857191810515078) (lf 783720904101576748) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 4362543145) (lf 131951865233436) (lf 4362543145) (lf 4362543145)) (node (lf 48934106505241) (lf 1130537656821645332) (lf 48934106505241) (lf 48934106505241)) (node (lf 1693418338862694456) (lf 91268994875406) (lf 1693418338862694456) (lf 1693418338862694456)))) (node (node (node (lf 10000375941) (lf 3375405) (lf 118758396592166) (lf 10000375941)) (node (lf 88859811120685952352403462) (lf 86871082516496) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 680003) (lf 13422362664) (lf 680003) (lf 680003)) (node (lf 843843) (lf 1044942876092203076) (lf 843843) (lf 843843))) (node (node (lf 42334217707533) (lf 3440993) (lf 7305739405685070168100) (lf 42334217707533)) (node (lf 16040452239) (lf 1008893184392282136) (lf 16040452239) (lf 16040452239)) (node (lf 128107668906121) (lf 112162266251316) (lf 128107668906121) (lf 128107668906121)) (node (lf 7047028777) (lf 675614716265152520) (lf 7047028777) (lf 7047028777))) (node (node (lf 9731956873) (lf 1597464) (lf 1153030369411907652) (lf 9731956873)) (node (lf 34638441930791) (lf 7895918118056491204636) (lf 34638441930791) (lf 34638441930791)) (node (lf 16309182611) (lf 972862740790706184) (lf 16309182611) (lf 16309182611)) (node (lf 16175194345) (lf 6051207673089068548108) (lf 16175194345) (lf 16175194345))) (node (node (lf 10330573011789929414664) (lf 900818886352986164) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 516123) (lf 8264916051025648255006) (lf 516123) (lf 516123)) (node (lf 15034163400) (lf 16845832248) (lf 15034163400) (lf 15034163400)) (node (lf 141303352131776) (lf 108861583835156) (lf 141303352131776) (lf 141303352131776)))) (node (node (node (lf 4765048839) (lf 3440955) (lf 108864805060676) (lf 4765048839)) (node (lf 57728185999369) (lf 7527055287578597376016) (lf 57728185999369) (lf 57728185999369)) (node (lf 1026932878448541828) (lf 98967589650476) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 8929278100447367282850) (lf 127553751547984) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 112711552868493) (lf 3309933) (lf 8560262117887677497380) (lf 112711552868493)) (node (lf 105564794618000) (lf 918828887084204056) (lf 105564794618000) (lf 105564794618000)) (node (lf 59928820162629) (lf 8855355989767643299894) (lf 59928820162629) (lf 59928820162629)) (node (lf 15772246187) (lf 7969732104954111623176) (lf 15772246187) (lf 15772246187))) (node (node (lf 29139004497941) (lf 1008892084880957468) (lf 8560262136579375169606) (lf 29139004497941)) (node (lf 101717107859607) (lf 8264916049926136627228) (lf 101717107859607) (lf 101717107859607)) (node (lf 65426915254295) (lf 16845471756) (lf 65426915254295) (lf 65426915254295)) (node (lf 958517) (lf 6789140486433576091660) (lf 958517) (lf 958517))) (node (node (lf 103914386137229) (lf 963880284506996808) (lf 103914386137229) (lf 103914386137229)) (node (lf 9224227824150015983770) (lf 7896026205547059920926) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 2056415) (lf 15973179502) (lf 2056415) (lf 2056415)) (node (lf 3293449) (lf 7969876226739257507860) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1204357) (lf 3424537) (lf 129752439291926) (lf 1204357)) (node (lf 352291) (lf 16107044931) (lf 352291) (lf 352291)) (node (lf 4228309023) (lf 918828887084204072) (lf 4228309023) (lf 4228309023)) (node (lf 6510338135) (lf 1130537657895387172) (lf 6510338135) (lf 6510338135))) (node (node (lf 79791760533807327459983364) (lf 3293511) (lf 2097232) (lf 79791760533807327459983364)) (node (lf 11068532857727317475340) (lf 8265042144118633463824) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 57729796874311) (lf 98967723868206) (lf 57729796874311) (lf 57729796874311)) (node (lf 15369543845) (lf 140754334580840) (lf 15369543845) (lf 15369543845))) (node (node (lf 87420906365067) (lf 3441023) (lf 8560172056890246201400) (lf 87420906365067)) (node (lf 31339638464533) (lf 963870381587218456) (lf 31339638464533) (lf 31339638464533)) (node (lf 14966907023) (lf 112163608428616) (lf 14966907023) (lf 14966907023)) (node (lf 1067481769849749676) (lf 8560172030501967134728) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 47832447049751) (lf 94568939094056) (lf 1153051262549065832) (lf 47832447049751)) (node (lf 35737953558553) (lf 7896071240443822080028) (lf 35737953558553) (lf 35737953558553)) (node (lf 9076798002144061571222) (lf 1130531059349127182) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 135805122822326) (lf 1153029266142167052) (lf 135805122822326) (lf 135805122822326)))) (node (node (node (lf 2483101701) (lf 3178789) (lf 108862657576996) (lf 2483101701)) (node (lf 1026919682631049378) (lf 6420169578360718196752) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 175926223028280) (lf 963870381587218472) (lf 175926223028280) (lf 175926223028280)) (node (lf 1585320401457348688) (lf 1130522266074546232) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 11476770955) (lf 3490133) (lf 135255903092846) (lf 11476770955)) (node (lf 61026049777679) (lf 918820090991050776) (lf 61026049777679) (lf 61026049777679)) (node (lf 99135754527523827993837576) (lf 123156980039726) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 16040911015) (lf 8707493781512778776584) (lf 16040911015) (lf 16040911015))) (node (node (lf 1187857) (lf 107212987154456) (lf 8781695115361749106744) (lf 1187857)) (node (lf 103915996881045) (lf 13690830872) (lf 103915996881045) (lf 103915996881045)) (node (lf 62127843385361) (lf 1130485978969063432) (lf 62127843385361) (lf 62127843385361)) (node (lf 62129856946281) (lf 8707836055084459556872) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 7896026205551422750854) (lf 918828892922937388) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 105565532897460) (lf 864777994169024542) (lf 105565532897460) (lf 105565532897460)) (node (lf 6510288921) (lf 16845553686) (lf 6510288921) (lf 6510288921)) (node (lf 2056427) (lf 118756785979406) (lf 2056427) (lf 2056427)))) (node (node (node (lf 13221666949) (lf 3359023) (lf 135251071254566) (lf 13221666949)) (node (lf 1035923583015338118) (lf 864770297587630096) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1728707) (lf 14362001448) (lf 1728707) (lf 1728707)) (node (lf 1990885) (lf 1098986071620747332) (lf 1990885) (lf 1990885))) (node (node (lf 81000833945388945089052676) (lf 3539297) (lf 9002839860469435924516) (lf 81000833945388945089052676)) (node (lf 131403384938639) (lf 98959536488472) (lf 131403384938639) (lf 131403384938639)) (node (lf 1044953874296258696) (lf 123157382692916) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 131957033582820) (lf 101164197019656) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 1543675923) (lf 89620666974236) (lf 1107993268392165444) (lf 1543675923)) (node (lf 65424633258023) (lf 774704900767809564) (lf 65424633258023) (lf 65424633258023)) (node (lf 5973254165) (lf 1130533257969762312) (lf 5973254165) (lf 5973254165)) (node (lf 17248952557) (lf 101164465455116) (lf 17248952557) (lf 17248952557))) (node (node (lf 237595) (lf 12215148598) (lf 237595) (lf 237595)) (node (lf 1548467) (lf 7379481342685233922078) (lf 1548467) (lf 1548467)) (node (lf 778323) (lf 13288128539) (lf 778323) (lf 778323)) (node (lf 3195139) (lf 129752305074196) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13355786375) (lf 3375425) (lf 129755526299716) (lf 13355786375)) (node (lf 10920940896786378424328) (lf 7379508356586416799760) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 12027736542807803314182) (lf 100067101294636) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7047258181) (lf 138005219033168) (lf 7047258181) (lf 7047258181))) (node (node (lf 112711552966797) (lf 3375473) (lf 1153056755543883812) (lf 112711552966797)) (node (lf 131954281660560) (lf 864786790262095896) (lf 131954281660560) (lf 131954281660560)) (node (lf 100344827939109294114947140) (lf 8855446061760190873654) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 62129722662989) (lf 7305658325498614562824) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 3557007381) (lf 89620801191966) (lf 1153049061244076102) (lf 3557007381)) (node (lf 135801968418983) (lf 8264925057125391384604) (lf 135801968418983) (lf 135801968418983)) (node (lf 103366625961301253300994070) (lf 1130511268005314572) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 134706416615604) (lf 8560027917512914272268) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 990895282651873420) (lf 13423370312) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 4362575901) (lf 7896071241543333707806) (lf 4362575901) (lf 4362575901)) (node (lf 1728667) (lf 16509747227) (lf 1728667) (lf 1728667)) (node (lf 3293453) (lf 1044916484390387732) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1204359) (lf 3375389) (lf 7305658333195195957270) (lf 1204359)) (node (lf 1400995) (lf 79167521751056) (lf 1400995) (lf 1400995)) (node (lf 516127) (lf 864786790262095912) (lf 516127) (lf 516127)) (node (lf 6376054815) (lf 1130511269750145062) (lf 6376054815) (lf 6376054815))) (node (node (lf 79791760605869320014209028) (lf 3457353) (lf 134154915053656) (lf 79791760605869320014209028)) (node (lf 11611234445) (lf 8855355968876922372112) (lf 11611234445) (lf 11611234445)) (node (lf 57729259986953) (lf 7527136368864564609070) (lf 57729259986953) (lf 57729259986953)) (node (lf 7986864231) (lf 1130537662861443182) (lf 7986864231) (lf 7986864231))) (node (node (lf 9731956871) (lf 107212047581200) (lf 1153030368606601272) (lf 9731956871)) (node (lf 93091568025198314593337364) (lf 918839882200645656) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 130855441318030) (lf 123158724870216) (lf 130855441318030) (lf 130855441318030)) (node (lf 7584211047) (lf 1153029265873731592) (lf 7584211047) (lf 7584211047))) (node (node (lf 100615985488019) (lf 105564055535656) (lf 1153056760107286632) (lf 100615985488019)) (node (lf 3825655833) (lf 109961632350236) (lf 3825655833) (lf 3825655833)) (node (lf 1777753) (lf 16845537300) (lf 1777753) (lf 1777753)) (node (lf 7986815065) (lf 1062926485121794060) (lf 7986815065) (lf 7986815065)))) (node (node (node (lf 4630618117) (lf 3326245) (lf 129753378816036) (lf 4630618117)) (node (lf 1368103) (lf 85771570872336) (lf 1368103) (lf 1368103)) (node (lf 12953559225) (lf 963875879145439272) (lf 12953559225) (lf 12953559225)) (node (lf 141302345474265) (lf 1071957876786708536) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 13624500363) (lf 3490135) (lf 17181884534) (lf 13624500363)) (node (lf 11142328850567594852366) (lf 86864103194648) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 128106595147973) (lf 100067638165556) (lf 128106595147973) (lf 128106595147973)) (node (lf 1908841) (lf 6789068426640514777096) (lf 1908841) (lf 1908841))) (node (node (lf 44531361882121) (lf 112161125400600) (lf 1153051259327840312) (lf 44531361882121)) (node (lf 6936804533563976614036) (lf 1080987063388209176) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12396716465226405969936) (lf 1130493675550572552) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 1657386792662171752) (lf 9076842994153359736840) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 31337759301641) (lf 13087637548) (lf 31337759301641) (lf 31337759301641)) (node (lf 12886417590) (lf 1008893184392364062) (lf 12886417590) (lf 12886417590)) (node (lf 6510288969) (lf 1044920335768289302) (lf 6510288969) (lf 6510288969)) (node (lf 210014640521278) (lf 17181032462) (lf 210014640521278) (lf 210014640521278)))) (node (node (node (lf 1543577607) (lf 3309875) (lf 12348686392) (lf 1543577607)) (node (lf 22542605918217) (lf 1008885487810969616) (lf 22542605918217) (lf 22542605918217)) (node (lf 125907840344261) (lf 7379481350381815316524) (lf 125907840344261) (lf 125907840344261)) (node (lf 1990887) (lf 138001997496390) (lf 1990887) (lf 1990887))) (node (node (lf 112709673787531) (lf 3309923) (lf 7969876235535350530084) (lf 112709673787531)) (node (lf 16174669997) (lf 117653515862040) (lf 16174669997) (lf 16174669997)) (node (lf 1679563) (lf 7896071254737473241142) (lf 1679563) (lf 1679563)) (node (lf 131957033566408) (lf 118756383326216) (lf 131957033566408) (lf 131957033566408))) (node (node (lf 12013707411) (lf 819740898585133084) (lf 1153040265016705092) (lf 12013707411)) (node (lf 93696104730989123407855654) (lf 918820090991149084) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12544308438262711205908) (lf 1107970729612066824) (lf 12544308438262711205908) (lf 12544308438262711205908)) (node (lf 7986913395) (lf 118756651761676) (lf 7986913395) (lf 7986913395))) (node (node (lf 1302683) (lf 1008911876090257472) (lf 1302683) (lf 1302683)) (node (lf 1564851) (lf 7084360459103108497438) (lf 1564851) (lf 1564851)) (node (lf 12765570287955020955674) (lf 2056272) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 3326211) (lf 17181081620) (lf 3326211) (lf 3326211)))) (node (node (node (lf 11208417415) (lf 3506497) (lf 13288210502) (lf 11208417415)) (node (lf 11745468587) (lf 7084369458605781860368) (lf 11745468587) (lf 11745468587)) (node (lf 13490512007) (lf 8855301941074556616748) (lf 13490512007) (lf 13490512007)) (node (lf 7852564549) (lf 1130533263338471512) (lf 7852564549) (lf 7852564549))) (node (node (lf 7527046286980976582794) (lf 3252619) (lf 1153022670817132582) (lf 7527046286980976582794)) (node (lf 3557187603) (lf 11677319192) (lf 3557187603) (lf 3557187603)) (node (lf 130305886871749) (lf 7896107289032050409536) (lf 130305886871749) (lf 130305886871749)) (node (lf 110016382146554406048989228) (lf 1153012773199069192) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 98966516703378) (lf 819744752982736926) (lf 1108004263508508752) (lf 98966516703378)) (node (lf 7010591510958326464662) (lf 7527082315773431414812) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 119311441748167) (lf 1044920335097200652) (lf 119311441748167) (lf 119311441748167)) (node (lf 974963) (lf 9076536751577721241612) (lf 974963) (lf 974963))) (node (node (lf 10551960965571011592206) (lf 13691543628) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12953559221) (lf 7896107270340352737310) (lf 12953559221) (lf 12953559221)) (node (lf 1810525) (lf 2097403) (lf 1810525) (lf 1810525)) (node (lf 3375377) (lf 9003056024455457079316) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 1335435) (lf 3490077) (lf 140747555340310) (lf 1335435)) (node (lf 24741763391493) (lf 864770297587499024) (lf 24741763391493) (lf 24741763391493)) (node (lf 12819292335) (lf 864790088797028392) (lf 12819292335) (lf 12819292335)) (node (lf 15101321375) (lf 1130533259983028262) (lf 15101321375) (lf 15101321375))) (node (node (lf 900799099506311300) (lf 3457357) (lf 130857453863016) (lf 900799099506311300)) (node (lf 15906218149) (lf 123154966773776) (lf 15906218149) (lf 15906218149)) (node (lf 57730333745221) (lf 7527172397661583638574) (lf 57730333745221) (lf 57730333745221)) (node (lf 7986798631) (lf 140754334679156) (lf 7986798631) (lf 7986798631))) (node (node (lf 96217938911371) (lf 963877532305375248) (lf 1107986671322398776) (lf 96217938911371)) (node (lf 99517816152213) (lf 12885426200) (lf 99517816152213) (lf 99517816152213)) (node (lf 53331750395977) (lf 123158993305676) (lf 53331750395977) (lf 53331750395977)) (node (lf 13503521126143666995246) (lf 8707754990291166740488) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 118208171532423) (lf 112163272884264) (lf 118208171532423) (lf 118208171532423)) (node (lf 31339638497305) (lf 8855401011470265925660) (lf 31339638497305) (lf 31339638497305)) (node (lf 5973401625) (lf 972862741596012564) (lf 5973401625) (lf 5973401625)) (node (lf 7852597305) (lf 8707908114877520871436) (lf 7852597305) (lf 7852597305)))) (node (node (node (lf 9463472261) (lf 3326247) (lf 17181212708) (lf 9463472261)) (node (lf 88858040197222780681601030) (lf 6641539514444890226704) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1153027620231151800) (lf 918844280247222312) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 140752589668568) (lf 107762542051396) (lf 140752589668568) (lf 140752589668568))) (node (node (lf 42333143932939) (lf 3539291) (lf 7969741127546529169444) (lf 42333143932939)) (node (lf 12819226791) (lf 864777994168942616) (lf 12819226791) (lf 12819226791)) (node (lf 128106595147913) (lf 105565196386356) (lf 128106595147913) (lf 128106595147913)) (node (lf 7047258185) (lf 9002677715489687502856) (lf 7047258185) (lf 7047258185))) (node (node (lf 1225023080250851336) (lf 131954482479128) (lf 891820483728162884) (lf 1225023080250851336)) (node (lf 9002857884217955877012) (lf 6346391615862070296604) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 712787) (lf 1130504670667014152) (lf 712787) (lf 712787)) (node (lf 132507192107241) (lf 78074720927756) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 48929945329673) (lf 1008901984982138926) (lf 48929945329673) (lf 48929945329673)) (node (lf 499755) (lf 6641602572536254922782) (lf 499755) (lf 499755)) (node (lf 123159866687688) (lf 16845668388) (lf 123159866687688) (lf 123159866687688)) (node (lf 17248944352) (lf 675621313334919188) (lf 17248944352) (lf 17248944352)))) (node (node (node (lf 2617368583) (lf 3408183) (lf 130854232637496) (lf 2617368583)) (node (lf 57727112241161) (lf 6715389541134645952528) (lf 57727112241161) (lf 57727112241161)) (node (lf 1026932878649893058) (lf 7379508371979579588652) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1925315) (lf 1130534361642156102) (lf 1925315) (lf 1925315))) (node (node (lf 95117487743109) (lf 3309929) (lf 8560181053094384680996) (lf 95117487743109)) (node (lf 12953428113) (lf 783720896249823256) (lf 12953428113) (lf 12953428113)) (node (lf 1679437) (lf 7896107283534492270646) (lf 1679437) (lf 1679437)) (node (lf 16040960235) (lf 135249057988616) (lf 16040960235) (lf 16040960235))) (node (node (lf 7748434236364146507923) (lf 918823944650850332) (lf 972886377069412422) (lf 7748434236364146507923)) (node (lf 135802102669491) (lf 10469310492) (lf 135802102669491) (lf 135802102669491)) (node (lf 48934106587207) (lf 1130481581190922252) (lf 48934106587207) (lf 48934106587207)) (node (lf 16443662515) (lf 134149814779916) (lf 16443662515) (lf 16443662515))) (node (node (lf 10478020865789331144716) (lf 13087801408) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1466523) (lf 8855247890182446678046) (lf 1466523) (lf 1466523)) (node (lf 2056413) (lf 15570526312) (lf 2056413) (lf 2056413)) (node (lf 3514795) (lf 7231952420594004721684) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1122313) (lf 3195205) (lf 135253218738246) (lf 1122313)) (node (lf 15772016811) (lf 8855256889685120040976) (lf 15772016811) (lf 15772016811)) (node (lf 14430036103) (lf 109962706092076) (lf 14430036103) (lf 14430036103)) (node (lf 16443580645) (lf 1130538760896692312) (lf 16443580645) (lf 16443580645))) (node (node (lf 17043571204107) (lf 3449251) (lf 140748629082150) (lf 17043571204107)) (node (lf 12282405043) (lf 918833285130780696) (lf 12282405043) (lf 12282405043)) (node (lf 130305886822541) (lf 112163071557696) (lf 130305886822541) (lf 130305886822541)) (node (lf 132507057823949) (lf 7969822176946659196936) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1237015) (lf 900827138461597726) (lf 1108013059601662032) (lf 1237015)) (node (lf 9076653869361651826838) (lf 98966515908636) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804250415303) (lf 1130538755796418572) (lf 135804250415303) (lf 135804250415303)) (node (lf 7986667575) (lf 8707610877302113878028) (lf 7986667575) (lf 7986667575))) (node (node (lf 105014031999119) (lf 14362001443) (lf 105014031999119) (lf 105014031999119)) (node (lf 12685058205) (lf 8265060166213724373022) (lf 12685058205) (lf 12685058205)) (node (lf 761933) (lf 1130504672546062372) (lf 761933) (lf 761933)) (node (lf 3490065) (lf 1153056754470141972) (lf 3490065) (lf 3490065)))))))
set_option maxRecDepth 524288 in
private def p35846 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xdf61be83d706fd4bee01f81430f1d4be633f86d2a497082c92552f7835606a4007811b013d1fd647b87f4a5eb160424052f3801e002c0d252f18016069a977c20d04b6090c94480929013199432b82c100e6093a1e7c8eb10110d0626380a4867b0d041e7833ca5db1884239858aa3fb01ec8fe52eb8c3a18f2974ccbf25cf0fac1f68c66a5cb00fc04e801501e906b60d68fc3037e41620d6c1bd03863f2a0d4c1ad002e06a2971d2e325ca40d4130905aa5cb0994133902aa5c73b6476782631d954b8685a903f062a3f5a96fceb51dba0c5476552dd8426012411652db8812184c92352d987560e9c57d477389ae14520ddc1bb1f9641640d9900a83771dcc7e181bb1f791dce0e081b520091db63b9864f0ed91c4600e80db238d1c36388864d0e19212e479884aa5af146c28980b502594b5613982b6a5a71a3c11a52d18dbe1caa967c0ad01e1081e1e983cd0c3e081a966c121004d4b2e1b2835f07cd4b260638f9684a710842118252a58f107c1bb52c582aa069a961c64b2583193439552bf8bce14528ded1bd056d4af60638b9a91c321b447051758d0e47b288ed11d22fa45c43d0911a8447082c01a82890445447688e91750f3e446288ec7a30f3a447295dc15502f14ae6056812ca56f18842fa478f815a03d23c5c78b0cae1e3a8ebc1d723ae17d295ac6b304a54ace302924ea55f176495752b18c3a18ec957c5dd0a251906224860508cd081631282048c7f19042ec863ea55b243c430c8ff10c14aae224868b08cd481e211920683df07540f752a988361caa953c61f0c754a9605680f2a547076c0ea80f2a543085c13c8026a53f354c3c98d46a4f3016c93c48878fc61f363e6888708dd4a7600c8666a53704dc84552998d4211be221846e88bf112422f5297858a1caa94ac44300ce11c2949c2ff07cd4a4619f83b8a51f013c0ba528d842a1abc333528b848a4a2641c87e2a50f05742bc8548a50b1abc036824ea5071d9c53a5281812220c6418927f920a1f9293ec83911b549ee92e88a0a4f3110c237809124ef221c48187e2a4eb12a42478d42a4e738e41878da6915723fc45552718892130c937c04508c949b633387ad0ec217d2934c6850e821c2493487c0a4d7130436652698ed2195c169872aa4cf1a8c367475f8ebe1da2932c3970752334a931c009105e240c3e55261880e10a292fc8c50c5923f63d387db8fb623f222ac44108a911ae221846aa4bb240c443525b8bc217cc28152598416088a92bc06b013d495603d8514a49b1eb49265253888219bc24d8454a4a31a143b4524f8c3a18ea926c75d0be9492e187867100720892924c277016604b207dc15502e903de07b800d01f5491e920862ca48b0744207818903f11ece3bd87b2a48718bc920c42d247f232c4668876a47b075c102523b8c2e07440c581f7247315c40bed1f7104d05de0bb800f02f9029e10980430d1a0cac11940a5814e002c052523780d6029291ac04f08c11f463f287cf80121f443e752338c5e48c63dc922fa35a230a407c8ff101d4026340845e9f57015c02c805b00aa014c8048fab200e410c1608215245241ec91786b320fe1e6482a8367049548be914907b042a48ac129905506ea1e6483f522d8ce2088a804c13700ae402409b805900aa014c7d6904505821ad49149205245642141ba90570f324232915c21506ce0942914c2150d52093a164c0b3059204b2913c67f0d9d489617f8378a447013c0bc5177a2ee446488d8797223d45de8bb91710f3645fa8bbc7a30f3245da910c1550355487e34384fb08bd4876347805108c5220e4608882a4372414418521986160eca41bc15707cd1e362bf878c8fb31f6441b40b983b602e290bc2bf05760f9a90ac605241b135c28147e1905a18bc3f088ce9047483441152138d660942908c21504a5483e0aa81a4a34b181c8d2520d9216230a905c65d0ed548262889076a40f18940eb812b040d47d60ea91f4a40b085435a82528fdb23dc3f651f383aa47ca472c8f711c9480e3ad8768a403181428151ff920a21fa8fec6b504a147ee47288f7110122ce48588b2a3f320644624849920e212245bc8cd116d47de3ed88b4a3eb18248f9c3fb03dd47c644188c11069469e30491a6a3df21fc48288dca3db1b7c38451eb91e21ce28f4c6a50d991b5e32587888dab1b5432586d692131aac3c448f19212242c47747dd8fba23c28f3c38107ba0b428f2c0eb03dd478e10b821907cd478626c85f4a3bf1e4c3c89090a3bb1f743fe813ca3b721c440cc90710311ffe43b813d0fbf1f7c3ff51d987da31fa8ebc15d040921664838858a3ab113422785f4a3a7167429f8556a3a314fc2b851cf81da08a415451cd85fe47228e5c3ef172d472613b83fd07cd471e0f781eb07fe05e28e2c68b08c9470e4178839920620e28e0d1a9085d46fe48a842910f31f8443c48d18f9a234432451bda3721ee28ddc2b723732444428c8f310a1213e485884ea36f055401351b583ae081a8d9c86f2363242c41151af922620ae466882aa35b242c48451ab885a46a6484890b10dd469e0ea80ef234b10040f751a387de073c21680c310ee079440fc7df103d10c640c89070ff107b60ea81ec885f10c41dd842ea343073c2fe83ef03c518ce0e88613081207e2318c6330b9218c28cfc38f080a10ba8cec4db0a25) (ReplayFast.packedGroup 6 0x23fe0ea91c691ef1aac9a748f380ce4d62475c6df24d1236601f93c091af01a49db48d58d464de2466c06326a1232e33e933a9183051498348bf80ce4d8245ec749252d22ee105922c8f6718543d948b98d0249aa0f1c1cf03c507d60e881f483f707440fd487b8c124792113c20b044d08861058220844b082c11241e5839e07920efc1cf03bd07860e781e083fb07440fe41f983a207e20fbc1d103ed091e1068246847f083411f4471888611c2121c20d048509061068240905b21ec416482190f6208240ac87b1029200643d880082a723340a948af919a232a436c8cd115d204e46688128faf21b43eb47e990da1fa226ac8c109a91f5646087d4911f230444747ef91821fba44fc8f3113d225e4798896908b23cc42247fd91e61ff244ac8ff1129216e47f885a908723fc4214865920e2192401c90710052276483889c90cf242c433485d921621723e9c8eb0fa5229647b88a48fd724143f547cb92061f2a324c8d90c91226646b864890d7235432445d7917e175a434c8bd0bad219e45c85d690cb22ec2eb44d5913213521e5c86b0795215e43383ca90ab21a41e5480390ca0f2a17ec85705f91f4e42a82fc82a7200c0a940098fa600223e5c7cb00111f563ea80088faf1f5c00453058d0a4c129e6c65d0e114cfe030933ea797181c953532580ce4c9298ec4952639094e10a8252a5a7084c96942238cea088a943c44f250d4a660339298a497098c9255235889248d290fc449243d40262249008859301cc16451a583aa46920afc1d902bd1d8e3d687628503085c140424f842a093a126c215049907a60ea81e883d707540f541f183aa07c211ac213046908ce1098232845f084c1174231842608c2125c21504951186224846088cf112423346e98f5e1ba2240c44b09010c2610c83088a93113c2a4422d842608b2101c1d7040508260eb82088403075c10044638892118a1bac07706e94df6358937ca45701dc91546e1842e1b829a3c073268d481603d9204a43b112490e53c987ba0f641bc53c7842a092c0d0812ca78b009c32c824ea787051c91b53c1829202729dfc10f004d4ef603682150582093a9ddc5dd0a314ee63458592a76f051c04e53b5828e02929d9c01d01e10dfe25e844b0afe0dfa9a1c5d9250b177428a51cd8d0e4d0a166c2ef23920bc2165c41f239909460368215250a1abc16582cd04a10c9621c8324a7630c2c0bc53af80da4cba41fc86d107d4eb621e83b8a67b097499e53ab815604229d4c4d90a0d094612893a786b60f9a9d2c12d05ce4ae417780b327471d3c15453a189ae141a9cfc6ab0f0d49f693e86c8a467011426192fca42718449194375842a0dd49095309a6121b229cec5eb0b294e6e310858e86d308541b486b304994e66312939789ae144a9cac21504a2093c1ad92168e231824388532f842a4cba454c90711514e4e8ed8426a70f110c9c3524da49a17d40ae8548a7230a94178534fa61a1e1a8fec21500f61ad48fe824f06b6485c193876c848b0834122533d841a1a549a746e18dc24cf29c7c367076d221e3498886a56b01dc10a837525694e36349846ea70708549c1538b805a06fc04953898246009a9c3c56508e14e162b688b58bae22d447f88bca7070d9c8fe532f8d664cba470c7e911c21b2228dc6050a354e060a781b503254bd603c92f4a6ff143c2fa537d889601e42c48480a6f7001c08553798e8e1b42471c90511c54dde3a385168a37135c2fa45178a2e179428d537583e6069a3f8c9030fe14dce02080a2a6471a0499144658892012c23253718152042a431c90b10c60f2a998c6a726614dbe150814aa6db0ff419f4365841a0d0c1b283ad048e0aac173536b8eb61e1a9b4d355267d4d9e9b1808ea6b315949ac53658cfa1b7c39f870a8c87190c23753638fd221b4448846d888611b29acc44304b61a849ac936186924c9298fc067263e4c929afc21523f94d76020809ca63f4c7c41f535b889211929acd31108e14d5e237935582161fd444553538d4a1b3a990c5eb0bca162a43fc87f120a019c9904805920620129a8c6450c864d3e1a48244a68711240259342864b0c941dc431d864a0c741f3534d89ae14629a5c6d90ded0d961af83650541081610292b8a693053c0c952f58d4e112c25d92f4a68f0b0491453458cb2196c0135311a622223a9a1c4ff08c54d0627e84f90be94cc63409330a67f1a64237533d857a0a640598280a63b016c98e533b8e9a1b3a1b9c36f06e60f9a469c90511a6192299cc21504a14cde35384b7266b1a043695333865a1dba990c8892531025e990808e812b02540008096a66312dc366532f86d20942991c44926454cb69378706a6571d1c36a527fa4fe21fa994c1e702f54c8e0279322a64f1aa43a886cea64b08343508244a4571aa4915532389821192945c20d036e0d249458094a6431fa498fc86d11224a6298ec4430d3a158c238531b858648a298cc343076d0a86150829707cd4c5e8ff8888a62b002c00b9313865a05e2988c8c110791f363e6887ca61f1aac484930d8cba1caa985c2a509fe03d22bec57d0af315e42fa5309a4ba236a983c2a103ce4b3a982c70924df19743b44593889612e493745918b22178c2c953038b8e11cc2e053018d1649c28e2c44923894bfe04987e791821f9a97ec06b01450dfe358806f0901)) (q (ReplayFast.packedGroup 6 0x3d2a0c2c14d08d2000c003902b0a72131c81987a10f36061229cd02b206a1e643cf903d108640ea21cc5e90be61452193d317267d094632a8706829b000c00385390f9a05347008e0314aa4ebc871879121c2439428b8251064e10e41dc4a55a18e1e643cf90e321c2210e359936a8dcb1b942b0c0af050114e629c8561205d1f363e690df098e43723e6c4bd097e439a0a6c14d000d139627290348e7f065427481048ac3001c25f90348a73000c35b84e5a7f61e5c9d7903c86cb16ec2d08b32829b12f4819410d883a49aa085c6a30cfa1cfc36740039f4a40a40038003098e40cc00384832062043400184c506ca05242d6812f2532224441f888b114a1fd4350805f21aa14e426f872d029a042c27484e71ee219f493386cf1ee61954157870b048e0b7c98c410b80be3da405584eb02164364157867d24ce436a0a6d02d218a13a4273814c86cb001c0868003097e131c1b287cd09ca4ffc9bb90310b6a2ccc8f28531166113961b28007098a12fc26386b7090601fc816838309ca1684984884289cb40c486a8a5509ca13841378841150e15942b0855f1b62219a543d1e515351f369bb87cd20561e840c247cd8f361e4c86785170cfe499a0a6cf710f3619f49a98f76821b001c00184bf205d000e5918003021a40a48199035000e130c24190312532224441f88890d42018422187cd025e04cc9f3902d20022a1c01f88d9267a005c815931302991f3600384c3090640c494c888923fe40b40ca87cd02923d2a3e6c007090640c494c888923fe0184448883f098640b40ca86a108861f348158bb10082027498a814d9b7a36fc7a5903b0f2240f481f843d02992ec68188a87a3fe50047e0803b24a6137c2738fda8faf139c92947cd84ba4c7c1cb8a16821b001c08684bd205d04365919032820b501429b40039646001c241903100d623649f38a8700c21f5c00190c10f9a3d92001c00708d2114426480612062110c03588d927ce120c10686a125322224445889123fe1fd441f8f6f020a3d1c084810d00060abc9298f7309ce3dc42e093c71e8615447bc88eb1ee91f5e3eb90bf098642ea3ebc061088601ac46c8483041a1a8494c8889111622443fa883f1ede1f5c2618f69020a4eaa543ca87217a12f485f4a87976201ac106805f17ee12f454390de97ef017c10690e71e8e3db25d8cbb1097a2fda5d8d0dd0972435a591d27b1762001c2cb8451099240d43ce8797207a2c8c81d4a558b3a295293dc469206a1e5c3ce8185830a145a5d8d02d000e12e486f87970f3a2ec487150d5a53249ec29a4fdd8e8e499a7edd0371fb30a94972436580d643520a6c3b706ca0ee2082d1ff00be08340f981a703524b140a68343048e04143e78fd91ed200ec7a14fd9832a00cc7ec4f6b887a1d241774a879e8e3daa3ebc06b11b23db4055810903e6069c962814d0fae3f6a421ca55150e09bc4218873085d3dbe03588d91ede02ac08481f3034e4b140a68fdd0faf00cc3eb4185a07a061481d435d86ba06aa99dc06326794c2621e903e9e8f11040558195006e3d1c43e50d5a7d202727a3c7f10f9604240a6937497ef130c86a4bb1a1c2061428b4b238d624daa4f2c46f0e664c224bed25d253125ee30285008b8b07048194007800e01b4934933a832b00dc9ec41858eb64e7a003c00727ee505a003cfa5205240c49f593d3030a0294097897d12f6052481785c500ba4a64445888d0fea0f3c4f28109021a001c0558239032a170c7a349e5a7a640c494c888b114a40d40c58f4b0a2e1b0c29b8d1109d61d0c81b45c59646159481a902920664a6444585c5114a1b0c313853892fb4fac8004185a7a64fac818806f27ba0294051812f0052011401f8041030925eea0e9411176106169f8900100ba507c4f28bf712fa06144bd80ab1e95279602e9035205206040c58f4b205a08344f280ab27d9507e02e893320523d2c81c940101560abc3f9810a97632b54620818b1761507656a8c41031a30aa004c0090215506e3408462a7a7170c9e954198c9649c29edc6a50da54f4e81893d300de49349ed5417a656145aa0ac3fb03d9504e20e8200a8231084100540f8602057aa06c06d0141502e30481eaa7db4fb49ec497b821225ec004c7f5001150262f2863a8f9b00dc9ec86930f99501e0369306a80b22944404f479e8e15947b654038c3e080aa00c05f041a3f047a59001029e00cc05587cea7ff40bc819856520014ff634393a0a7f740d43d1902aa7f31d4436a53f780de49329fac6a30a2d4fce340935a91ab235428b44d989b202e28f3c41f23cd4fc63128202a7df13a422a46438c8611529f6c7cb10f94fae03592fd27d3003c94553e79f4a04cc7a553e5a3de4f7a862d0c509d23d9a9f1c61d0b894f8626e8518a7bf19bc36453dd8d5a12029edd035094a40ca988d31126494f662749252a6b34d6494c53d782aa4a2a9eac5e30bd614529e9d033091a40ba9e8c74905d14f3e0698026a78f055496281ab278310849dbc61f23694de630383ff03dd4d8630381eaa6b3224441f8242a6a31d1436a534fa49e18749dd533b8a2e4c1e16192f78d5e093a977c61d0ee54a2e0d381ab250b1084935c625236949a635a8480a49b1a9c240522d820a1f3a8f2d24f0c3a4a128e3d1d52499242e03b93c6920f01c497b490580b24bba481c25b2515) (q (ReplayFast.packedGroup 6 0x21c0a055298842188c0d0923caa4f195c325876eaa4b10840ce8200aa4717f4a85551589ae545428055218bfa542c8fc862caa3f17f4a8591f90c5d54764118630aa3718c409e95199002233aa8bc08b0281545634593fb26b6544e07581f0aa2317ac2f2858eaa1f07ec149c8230c590a3e14983bf051d54368d691b1082e534c0fd871301fa14729cec621273a1472a85c3f501860792a84d14b1e4a122c8b04efb890a127477d5507893a126c79c5505a2a23c5c254915caa07045c23f8516aa03507428a54ff8a7e167c2ab41fd882e07f2a7ec75f066d175603a8594846b1a3411a44e18baa13842aa54fb8c4211fc28e54f98f6e51bca7bc39d290152b63bd94aca9eb1df466954f3885253c68d487b6a9df03940f554ed8f7a18faa75c6b3049953a62a2815ea9bb040c38c94dca9cf106c17554e588fe1dcaa71c041014153860668fa0a9bf1b0c62354dd856e214448894d2a9b701cc12551918d864642a6cc27304720acaa6bd37d24d20de2a6ac71929a7105c30c87b8a9a3137405c54cf8d1208c2905c68524161c2a986c65726195336303924ea99709cc11f47618ec21522a64c7a728de1eda0fed1af03f9531e03b824aa98b1a2411748539056214aa61c2390561530630392eaa97f1c643da54bd87f610faa5dc5f90b5a18a2a5cc0e523e952de1398290a96b135c28054b388520f0e1e18316a9631c9408e8518a95f05fca56c53f0b3a15c2a55c61b0c79526626e94988e031c0437d8666a90f1854a4354a98ef6529e20587b6a94b51842b854a38c2251a2a50c6050c75527e1cc8428a93b04749a7549b8e321ee2a4cc1130171525e17f833aa92b1f0431f54938d0e4d6aa48c77502fe0df2a47c61928d15236357824ca917181c0f6548588025212410c8211161522643c8900a90f1dec3db54858c0e517aa41c6c30e7952063b387a699bf1df466f51eb8e3247aaa3fc60728f947ae8f587b8a8fb1ef49754bcf882a105c5e7546588465192a3dc5a10c6151e620b87b7235e07eaa3bd1ad0f6d51d60b381e2a8e74bcc97e51998efa4662a38c7a728df1f6c487546d8c0e5052a35c7850f6d51a6208877d0f6d519e17a8862a8cb04649db54638d520932a30c8b71225517e07181eea8bb2064406545b8d0a1dac32e8706a8b30134116545782fe1dd41bd54558d0608ba80bc60723e53bbe117822d0c96002c1274ec58c0e07ba761d0171d8a019c0328ec29d8b405c77780631d89405e02b805900b6405aa29c059092a1a84049927708e15146341804304614fde25f93f6a89f06f41878831012951360238178a38f176c8e351b780e246daa25c6a104850b3e03982cea89319c401787e50fc6486c41c88bb044a2c8c1f882732889511e311923c9f57024c7d58094a88b1a5402c8b23048a0bd420682b710a22152a21c8df0d915106260935aa65304bc93c48a180e62282916c6831fb9191e023932902f6478c9e7423f90c6211c14841918fc6201441c87e5041a43841a4814f0c8e08fc9168190a87f10d41f3543d89761b529f6c04d27d92ec633d8bb0a877188c8da5439801608ca994c047265140be3478051205d50de026868d066a08caa1ac4fd2867012c2305431896a4d6aa17c68f00a2119aa16c871085550ae14083e6a85300c404954278b0212d49345425865608caa11c02b0d2204dca10c73311c32384048541f8d1e01449ad541d8af615dc2fa5417855e2c8aa00c1c30129279634889e4a7ff014481d53fb809e47129f7c4b726b54dfe286937ea7db1a0c9f5c32904654f9618893e4a7d319fc36653e78cf611529f2c67904494f6633d93eea7a71a64015813724f14f1e35386d0a77f0bfc1bd53b192fa1f8a9d7c68109821b4a9d5c07b27294a2634d8059026a0abc048928904854e7e353938789761b4a9bbc07720754dd61b183b6a67b4c9c9ca864b046608c418d8295242e0f9c1b0824aa64f0a6c191822ca62b1ad41275313852a0f9a984c055267e49dc047527b80da028a908c34915a1439622a91ef0d910c3e01d830f0449438e263804325f943860318349048921a64558868a1bf1a3411950dd9eca237286dc2ff083e0dea86bc683097e1a9c36950c7808601b481d50c58d0608c285ec6810b25088611090bb92fa20ba81dc6a90d0640be99c824f04660b2c118502d8d1e08c2800d4070a2d3f6e02284609ef30a741184f7780d602727bac04304593dce310934c9edf486c1c582249edb01b404e4f65a43608927a3c06f097e02827a1c6252479380602284c5014136c61ff860903d92fde01e86710d9223748ff921b08aa496426f828325f52ec601e93b104492c8e34a825f04850c363f287e3243620e41129259048609141f8830d04e61034401885f06b12a6e31387c68a17016412f938a8a0b14142ee850a950f1ad408e824e94ab483426b85d90a250b3e16786af2421228e0aa93bf2589228616792f69087009c0cb812c8f9b4f940ca4191829e06cc0c8479b80ca4e1a001c0031f4914e601b84e90a71190e3168865118914e629b88a3114247fc92e864289cb0554911427f85fe0cda0c2c6b3049d053613f8666800f178c2f585188007000c0039031029a06149d7903d09ca131c8198793207640fc33f932689cb018424193af207a1a74237888923fe01b481a84e52066130c816819511b2) (ReplayFast.packedGroup 6 0x18b494ed22f0f6d49f62cc91d0a4ab14a409e4e7b9cf614628f8c04f29253a6630481ee9d2b1f840fd4e89818a079273dd2b900ea144a73cc5fb0c5d13ee2028273084e0f2c1a282b089ef13dc27d85f484a7094c91e4b2380b22c8a5d8d21b176139ce02784669ccf15fc3c54e598d0a4cb2727c3150449391e03389e49c8749f41214e379b96376c2438dd09c1719ec7054e31831236b2702c0671c09382e01e8e0a9c4300f433d92589c37006c94e4e0b88aa47c492c430f861e06f497f88349c0b1a849ac4dfd8e0e03b43844df98e964c126d9c67b289d0c3e33d830e9b5336a450d8169146136a60b7816d1425368e343804b09fe119a6c2c66f08a910e6024934486eb378c21c83748f2710f43e044398f2617a446586a708721c4c6bbc5f30a25355e6de82571b811e4e3a6867d26a510e608586fb087219f492a8e211c1639e474c825b053e38dca9c87931d29354e026958a9a970144ac544398e9a10e433e86cf1a8f195c3b44439887249543a6867d26a64a7c6ab43759bc6495421c8df906ea1a2414f95391aee55c46a58d470f3a354a6bbcde306ea1a2414f8df92a724954ac58051009a002c9978d771c86553c73d4d779b0a35dc6d44d859aee1e5c6d14d778a9e391c3ce8e4e86eb563421c8d8d1bfa386c00580731b0a0dd4097813126ae35da1bad2551bf210e46c683751b6637f47398e1b00f639642b284951c0a00bc0dc805726cd386e92a8df9087236341ba8db31bfa38140178e730372015c2f485ef265e3a242c78e1b1c621f8c0478483092a49a472c4e318ace06e402b925d0fe2201498e8e59262a4d7c15582c1068636149bd81929c3710e46c68dfd025e4f1c6c281351ccd0dd60ec85e90bde075c03b837506ce4e0c2c581ae9bfb09946de4df9887237e46fe95551c6137f669e955d1a9537e621c958b1a72002c9838e1a9a7337f46a58d3904ba34f269acdf91a6a34e412a8d3ca4ab10e42f985e92aa6495433e9548aaa717cc2f0958b053e012402885032aa549562f985e91b1a55acac085e90be649546c6535783aa076c9ab4e0b9c42095c7055553aad21c32aa4d39f2aa5386e2f485f32ad614626dbc04f2a91363670d95911a9536166c682651b0936ce6db82651b65563621c8d309c2710f46fa4dfdab1a564a6fccdfd04c2096c6fc4dfd9c26095c6fe4e319c6209946fe555584ce555270dd5951c36095c702559584be09946fc55939c62097c70955919a72096469a558f8d0e117aac6c26704b6386aaaec26304ce34d2aaacd4b04c23812a2dc74d0d5255729e3c1db03ae0b040965357854a03c29a2c689054e08c221cd3450872370437dc6a9119510e621c8dc504aa1bea9a2c4391b8a377c13186fba4b636f221cd25b087207640eb8dad00d6069c0d2836b06ce36f4ac7874d0df5496e021958a8df71b542f485ef097e131c2c54439887200a40228043007e010492d864d0caa4d1414186fb0dfa35946de8dcb0cf637542749357044e20d444193e7032a120c3688ddea6af3654185831528b637aa9a2d3450871496e21c925b268b55a42f980450bc200fc281870ca5231d3433e93c6a4b710e4005804100860114948925b26ae0b4c12780a51b7a4d14263958ea6af0294241800b007e0104022956905de0aac6b29345097a131c6e88ddf2afe375403286931b0204cc9ab525baad2192c21c803f008a496c3835345ab1a376a948c439007e01142f985e105be0b8c28184390082010c1e983df0e0e1a14948443982fe17cc2f0958b11ae10e405188d9013a4d14ac895692aaa140caac870b05aa1b3c9a2824f2b1e36f2aacc1d903b65562aaac5e90bde131426195550972163410a958f000556460ec81db0cbe1984013443980de235c21c558f9b8209646ef558d9b2a153c6e5558b853e533aa12c68d2849562643e82ab1072090aac3c9530186269aac2c831249529c652e80cd14e1470e8e19258ab07122c2375581a60e1462940c67b007a4a0492c557f8be617a40ed81d7025a0b1c289557d8be607542f081db01ee03c40258500aaf703f428a409584ce06dc04a556b858201cc983956aaaf3095c0485575aaea2922abbc07706ce092aabacc0f01862d5aab9c61903f555c66e0825f1bbd55bea028454aadb19ac12f86c8aad717cc2f493150a2555a63a78df4aacf09648185565897a144aab1d1b308554c5603d9314aac312a433882652845557e30c948f235e49129e9c49127a5557633e86d091e71254479555b83721594a2955598ca2194c01355578896144aaaac1d903b611240228026949328ac52980cd1491554e085851282cb05943e754798c3251e2aa8c6a90d9d553e2a8854d1b3d08d60268234a6af02ac9ab4a5b819a296aaa6c65d0e1d552e030935688e3016c238433583b20754026817482f70cd40bd528d8dbe4a32aa4c1d903aa05d2aa3c1d903ae16040d3554584b6070c049534583b2076c9a255438caa1c3a1a5c34b183955060828454aa7f184ca87553d8aba0d0c02b934983624d2271fc57f06f535ce204842a9adb35cc27584e71ad935ce6b984ed1c7d54ee0c581f6a05f1ad403d902eaa730cac1175537819a079237cc6f90dfe199a371c7af0dc617d2a9ac5fd28e954ce22c84d0aa6306640cf8026846b0cd411a552f88921134280552d8c22528c917862caa57)))) (q (q (ReplayFast.packedGroup 6 0x5ab611c87c320a15aae96693f0ad531deca3c4c9388ea145a5e9cc9317a6557c57a56a78e021ba433356a589ae5a22b51c23920a1571e08195c6a47314fc91c561f882e1864b0f94d2ad43177cad0569f89123c62b4ec2ff06ed5a6e40781caad331894b4bd23d00e246d2b4ac3fd02e603a40f45693813a5a3c02081e8ad2346b4a35568f807e0272b46c06b034930666188c19176e5a2e3be9478ad1311ccb43c6210a255a1601f809eac97592c77b568380d20274006812cad0315242fa567f8c2e105ca35818f2c3d59f6b3e826104b640a2b3ececd04aa3b2ab3dd67b04ba096c76c567ba092099c7665679882a521ab3bc31f07cd59d618083e6ace7217440b5665a1ee3bdc13090c2acc7098c8145647ac8e4b32af8c4132cc523d603581aa908357c46839665075a2102400c13f0e76200447a484198a62ce40438cf107060b4c1708caf2c52349c20686c304da21048d694beace31dd43dd566f883210fab36c2c907cd5996b328c092be2341c1698caf08260b84b35d6631a4d59a600781aaaccb57c4683966505c21efa99cc06d2671599e1ca9040accb10741fe843eacc71c64adf91af29a557c621295f0acc31dd438987b4acbf1854a4d51d18b3e4742b2ec82902062144158565b83420deab2cc17f24795936a46964cacaf1864922565580ee4e72b29c00b0495594607795eaac9f4f542c6564da40a536c28b564b9dd6096479c5649880a0e3c21555f1825e57c43e28df51bee592416582eeac9357c43e295fb076e4192af8c2d7081657c459c8caf278e53c44378d23236254a4adf8c08abe30edc3e195f120c956be59c8caf181256bc67856478602055419b5629ac5233c2b22c7c31bed590e2e987b6978f2f1cadf8c5aac8321bc217563faa9e2f1ab1ec3d7060258ee96691b4ac4b1c4cb1256398f8e4192a5fc77d297d0d5e1ab87b4ac6f0fbcb1356358c4249a2b08c84905e658b4b08828aac671bc484355178a46545ab18d5f92a9d58beafc8e88ac5b058430081e2ac57109caa983ef16cd58a66298239195d589e30081e4ac4b03f49a64c199832040c5db562388e6145aaf0d5e118d911ee23d8590ac435554b0fd1af03f1515eaaa945703f1586631287252c315876145821b0679586e1d3842eac3304ac9a656178432578ab0ac7af04f60f9aaf0d48f178d56fe30c95be869f0d3c15951dd81de5782426d1dd10511f7e3ef884ca59b049c966435787920ab41ab5389882607ea092c1292711047e092811eaa2705cca8956138726583ab08c21b066d583e11c9040ac1b212c40e560ba4060ce2b04d2b900161e3ab03c7690671581603b824eac07076c2f985130a3211dc09656018ed20ceaaffd1fb0ded57f60b88173004d57ee1d48391162157e68ed842cabef46cc21655f58d1a1da2af9d1b303f557c61d383a915b157be203840917a557b6a98923cabd718249d055e987ba0f4419c411f823e009a3b1c3030ec5579e19c833b009a08c2af2c1c91027204c43b46e989b61ba2af1c301004d578630481f0abbf05c401355dd8a7a15c2aedc5e10be655f428355d9a10a40c412c90449f633e9c7d282591f61575e02584d0abab07b4ae681ee829b478c0a683e6aba710242028be8aba3012486255c5880e5712997c073265d573e0399338ab9b011c07a55cb83de07b4023878eab93476c21755c784723e9aae2c4051925570e18183e6ab83112422584c8ab7f040c0fd41f5831e07d2adec303067d5696ad2833e906723944195557889a555aab3c09d099943f6ab390fca6270ff418d9312ab7700740d555b980da092aadbc0b3050156d618d83e6ab670ea483255b1818e04f2ad7c103031207d2ad6c42107cd3de60248f78ab57063c30b81f8ab5321e49e355a7874a10baad2c3dd0551568e154827705dd1c8639087230ccd56861ff81ecab3f188428c559d818e54aaac1c4730b2106460318190a3d710548f551c78bd6471aa11c4a9284514e624285389c8f123c723556d8e9e1e4a2e6c6952ad913862e684e0aa8b0164aa253ab8d6a4eaa9b4c06126d1279624789e48f9b126c3e6490380b2240a388c00d0e21526e20a949aa7fb135c9fe527d8c1e49f2727c6791c9d54ee02d9582a8eb185ca9d541787e651d27d5c02b1f55142e255850a950f01ec54353d980b2505a1aec03527b1056e0ad835ca617012c985415383a6054a17ec21105f91f4e10887d289ab111426a559b87ea54daaaac6192aa951ae208946aab3318749a655978c3a4d62acac60527414f9e01e93e6a897019ca25554780f2551aac9c06b2589517e200945eab23013ca18542780f2509a460c0471181563620e93b690f7075443d55498c4a5522ac0c68b1ce540b6028902ca4d301ec93452d380a24b4aab8c417236246b430c955503f21dd40bf858eaad717ec292862eaa6f180ca9b55698bfa55761f985bb0c5a47e4a9a5555882e1edaa35c61528d553c630a840b0ef653c49e3555387da109aaa7c6012a150d3630c91b1235a07e41a687b69d13180c7445549884604ac10455398d621614240544f8c2218b29fed3fd0a05504630785fd0c594f1e1d4842ea6f70684a0853598c0a18e291cd23903f10d3e8d687b90f6a174c1a78862a6af0e3421753538a32177431c53458c2e062c0fc532d8c3e1ef431e531d8c4a4bfe08d91b4a53f) (q (ReplayFast.packedGroup 6 0xcda7d7d0831dae04d47d74fb981ee3d8a7c0cf811dfa04c47dc56fb87da0a32b7cc5b5039159a6b76966901e95bde1f68290adeb002c0ba56f18676013419c56ed802a002c07a55df8042004c078434d88220d3440b55738c32105c0fc51af807e5032420c4172ae51b2e3658475099902d605a9207235e341c59c8c090812210464483ed2bbe0e0c213886f23624d1469191ad182602d409796f10f861864ab987251dc255540fc80fd014a1dd40bf84732739577e05a96ed083e0bfc8d78d0716723024a2b95deaddb46bc6838b39181210244208c8907da33c41c796ecadd750140218336a35f0fdc05a841b235e0eb4b7551af981233c42078b390c32595c3be91aeade7120c9f356f1908204bc17856ef871e554ab76c42b2366595ab75c43f05b61efab74c72526993bde12e8ef689b309f406d84d8880b1014213564f88e6570e310964eab5f46fc3dc54d184fa53428d7d1af0f6d50ae3ee8736a80b0cdcb6b8230a57b1a243844ecd8f0a1eea393c7270e52199a60cc6550e112fa638994d297a706740cb802697231eb4ae144db808e012419e40b5908204bc05a84db075a0b9a5a4ced91d9a09647654aeb8bba1374aea44db816a136c1fb83b6958f04dc84744db816a0edc60c80b5158e136c09b843d211d136e60c84db083a210405a8aeb0bb248f4563812f087a0bac770872d014a3ddc2418043008a40fc83a908f09d214cca02835c95d72b1c0f78b4915d6030c559808716b52d260f7841d158e04bc21e8ee11e863ddc0229075241a423c95e84e919012b1e21e8f6289b721045f484db17a6030c0638ac7172247d4678955f1691306605d8c19285602d4097841d2b5e10f4b73cc131dc150ae1db80b4982750ac59c4aeb95d6021c60955af9e8601acb474c1997d2210409782e697d302d45e98c19158e56bc5f4877d047210f485b836920a14af606192bcaa2718241ff951289b7136c62d4d01963616a468056e5a8c215b2b71c5450be9596e17f84212cb558ee31291d52c755b861f6842cabbf21bc9e35285904e214e40781c8838b0ffc0ea860910f61c44aef95a0816b4a143df8853250a0714420812f0f86189420e96970ea21d2462980b519e258a41259666adbf1854a6bc78528d6167c29f818d294902d6a9482ff07fe0754312923d2d2e46d42e09693016a144c98a94d706f2134423a8787205a1d6c19c4853a50a214c3e154578c32105c8d891ad28ad136e20a84daadaf0cdc346833aadab1dd42ca56cf88420de2b1ec6252c795b0e03c81aaa50b4a14b6f55ad85fe56b291cc6170b3e48e2a6ec41529b959be3358e46acbb0ce434495e6ac7f02ec8fa542b810e314a942d42b195e07141ff96bb2cde09cc20a9284ab5f040c20a96d718321fdc0438138a50b3024ad796292cb92e46672955f17fd2b1e58896c3158d0d3e020817485f7244c415934485e7583414841c5838a2e92158c415109e0d3a0e2c1c510823bb45c88caf084a101c1f78841191209cc94291b1039e0c2cadf886318120bcc31282fb079a46d407e82b089f70fbc27d962cac632064b63562d881610b20d2c071034958ae1d5808703990d5e20691ad10ba0d5c431562784e60a2ab0ec069013957ee02592ce9723341c1fb81cf038a32bca1583f504e62e44179841510c6030c942c3f5102e211cb16961c9723030c17dc3f506720cec10d8bc72c5907164208765038a0bec5c88b6f080e2acc1d485b52c56416443788730b8246c43ed84072b7e1e9c5a4877d2da90bee0e2884106160becb18928501860fd40e782b18562553a942c2fb07ea03f408196cf080e58fc94280c32bf6589ab1fcac72c7e476c9e356cf96365b3c5f885b52d8e18949f8881b236a05fc407842103920e5c66c563190820bec63a83ef080e2bac4ebc42d09f7476cb6342fb9936316c1f7840b2c610ac620a8273102e207440c881f109e218c3fe884b10e20adc158821102720a44145871d0e36016412b8675005e08944178839048a0bec27d89d711a15b7e59c95b31a0d46ee38c84152376526ab6ec4e727cd5b6e20a8719056d5b56a948b88ac2310748da48558a5e05020e2cba5195e0fdc0e7942b04e60fd406181c51672314c20a808702721ff43fc881d2c222152b45d3150a2d59ae312934c838b03f4429942b083a1d9459c8c53010e080430081692a9e05fc40d880f11560714a7f83930eff1dfc69156218d621e223bfd37b19e115c63bf853f0b3a063c2b855e1903e244a3e8c7d101253bce20a966b1811214e65784152daa3bcc20c942b04e63024b1095bf046e214aa15c84119113bce6578cf12daa5a2c6044bc7ac1a0a2a26dcbc71056244caf040b58be202d426d942a90a7214c1584eed9912030c5d24ee39dda3b8c1318ef29d6704dc75956d9882a5b5e8d895beadab040c604567bacf63b3c820825f20b55b4e2e788a90aad5b46b5f886e91fb23f4439562787de10ac43888192c4d5b3e58d816917215176a2e81ccad8f1804b6356cda572002c95256cbabf65ae461c56c98c020fbcb63c16903c55b1612c9040ad87040cb45548fa35a523ab60c77d0f4d5afe8d694bf881a52fab5ec013004a05d2b5dc41d087d5ae61ca83ab16215ade357872aad6b005412556218c32105c17f83792d3a1dd40bf9620ad6703140f056b181b202e2b57d69b104d) (ReplayFast.packedGroup 6 0x170222dc3010ea2133422d804f00a25eac1fb843d29f9182e31688c3118a46c440c884125690c06bd487510e9e189cbd5843d05b60b841fb84352c0e54cc180930309a10c06239847500ea143c286902d2c8e04b4b0180b30dd22e4470d84570d16182c1808338ac8f143c2259647247954ce1fb84730a1e1434313979f03ae4c0ca9984d0af57189c3e1529f8c224a7abd4c3ff0ea21d3c31387c3087a0b6c17096072f515e0ebc1952d18595ea698a80750896189c98185ad09a23b9477397a7284607143c757a787fe05cc02581e88ebf08c43af568197221da2180c3012d015536327954caa83139c3399540aa67003ca99804f00a2182c19b968187c20c0cb4057a587fe585c19d8339042657f2a02c6090a011d7ea02875f067953f6a7e833cacdf105ca9f5095a10642548239093212259bc83c52b5af4a28ea129c6b3256a094abd2ca292b36290a59fc0c5167d550e0708026982f104c60b42938c96550a0fbc613052607dabd1c5fd0bf62e72bd0c5fb15315b16b62902aaaeb55d4aec813716915e7e006800b025955d6aba80c5018e2d3abcec52719e944368918eff21e2097c886515fa2be45c424b8f22af37424476b942304be411abccd58106715e5e815828920b95e5612f87ccaf270c0419f579180820cfaadac3ef07da2da2880cfa920ae04cc7a750f3880e52da758ceb121e63d540988ed4a1e704cc09a8ea0a1cf01bc02180a09047208c0fc4eb19f5a3cfc09b8eb0a197184c14981f8a183031c0618b44a17f1024af94ee9864656d2568cad107222b4a772d02d2e5a1342771cee921723b9412c82651dc542e6774826704ba3b8a772cee504be42e2774cee9217e09541308ee2a17f43cc12b8f009dd3432c860825b1dd13bc6296851f14a53b9e8738ee704b209947784ee79dce097c85f50e7a1ce3cb412b9100af1f16ec2db8ad4af1b1a2c3b455a587fa012c02795a4a8473d5c8489083212a411c8498ed70cd60164a115641a3625902b4ec07100e65a72bc5c5fb18055e262fd8cfe91fb23f421755e387fe07548f195e307cd5e1e457862eaf0b195c3258768ac0f084c10c9606aca31c0cb2857838a4e546abc0c0e51d31581e33286532c0d5dfe30984091d295df61ff81d50cba56dc5c8510da1e2449c7c191192246443434d87ccaef7558c0fd5779882654fabbbc527187d543e30984092a1d5da62f5851cae1b0cec3ad9600943b0e4450e56d787da2982b00d6d72c0156ee1cb8a76aa6f0054add54b7ab36476cb7051bf881646fca434ccdae1a52da5eec42126392ace06686f12a6d29ce18b8ab32ed233346128a7325fe52e45ee8cc505b2323438c82df0d863194bb9d4d30de250aea158910aed35dcc16f9768aee72acc1fd976929725d9462997732eeb08746445773ae821c3487557718e325362559cab3199d5dbe1fa96c6ae1b5c34423576da14a42c4960d2670d464b02bb5c18b250a4d1297fc625083a4bfabb4c317153d5d9e17a9748aecb4b74a2c81e8aec70dbc90b56af83165ababb0c68d0ed55d7e3b38cce861f00c41874e1bae72386c333575dadce0692badd70111e95cb6021809cadcf007400b812cabdb04dc7b14e1b9c36008409652e1871644ea8eed46f0f513bce31195ec982710048ee4317816a0c5c6674b1b90e22064b828ba4862f3bcc18b80b5025e4b8420082ef0556304c77080a52d26120c029847700da42048288e050d424a6458d889120ca20fc1d78343048d4b8605a8ab382ee2acc7eb4b1b87320e7c58d4ef3862e0b4c7798c53062e0fe405a812f083a10fcb7383b51e860d9c7bb90510082010c970903f04b25d6aadfc41d1e853b362088ecc9ddb1054adf4ab382da05bc5594387870e583a18bd72d025e3bb4178831719115d6eb8390a4aeb3087481f4317816a314c10e83170176031c8fa8d1ea9cf539c21f4eed9912314c10e80b51dda0c5e7b192dd207d0a461f5831684eb09d405e8290aeaf03f4acf575583425522b21c2a505d90d5e8d6964306ad3bce7798caeae43012c3c745d3a35a5c842e99468aea7150c2fa56edadda5a12ba8c52308a6442a936c6b124d95d3e3bd918cae9b1db485a574b8a460502ba4c27307e2200a17dc41705f6521aba3c389062d5d168f686df2e495d0e90382ecae83347c64486f11a4d58ee31281d523c6182443d84d723ae58eab9fc39b2e7b5724a0b476f8d161dbab9dc6890e0d5ce600f801902595796af2842eae6f0e241ac5467881a519a202c38508090c1e1838378a77717649dd55af881656bab9ac01d001e03cab99c01d01e55cc60bf9548ae5f0facb854ecd8c2a3b32b96c0b5199d5c8617a9720ae5711cc267562f87de58bab94c17702d23f0ab93c03f01e55c96325872aae470c141bd57218efa0d5ab88d71108555c7e15c886eae17102cb85571d90de5c6e8d6948685a346c48d6884129a603f416847ff8ffe10ba482c4950d422412b8cc4d705861462168c71305a15c5e07e9478ae2b1d6c3c457138d4e199ab88c8712e1f2064b82570da35a526aa9bd4b72c1a54da429c85310355c2e1ce842aae1308dc15953c98d0608ca15dc2bb27910ae68d88840856b0ae41e282b4ae0f19fc36786570ed55c161f9860102de078aad5c40f2b555c0e40c81e2ae03003c00b809cadff012486f56c5ad8a416ab7ec049008e))) (q (ReplayFast.packedGroup 6 0x192441f8246b06b3784c19c2130d065c4a3c6c7ad0d621e3271fd35f1c7e49a2c18c057036e50a26f6cded0f3e371ac0cd8191c721e74717582f80621f5a7d7c7af0f5a112c7d748e391c61bd2c16d363012560a62c18e26abeb1eb4afa4e278f5a1ace35987869c3360a470c97611c4a60ac3c88e26b0571eb4c13582988961ebc2f883e50bce177c10987971c4e49b4346879d1c4958863d69620b04f1ac42bf8786b04b39443ce8e44b047128c720418383061f3abb0c7ad06565d8295ec74325794e2e9d8938a83fb555430c81fca6234c4494a57138f5e1eb42259712b043012414e981f828a1e3ac0ec7af0be20f942f385df1ca638f4c0dc44b24d960663d1879f1cf9605e3d6876882f701440bd5815805604dc048581389da115295ec7af053e4af2ab7c483283d50a625194289ceb153473a4e3baade38ec3cf8e9aaadf1e64ab758119cde38b63cc8e2cb01f1e64715580db01a123c24d8e3cb01b395c2448e40b01718ec3e14907897a160448358098f3e3a4aab7c7911c7114ee27386732ade14eac03caa10de22a62c02c3fb03d111be24284e70ce611bc0008454b0071cc436c82890ded4f4621e93d09c871a54721580189363b42bffcb4904ca097c814485382d2214cb6357fd8c0a4baabfdc5ad0bf2513abfcc71924255fde204861324855fd630f841d24795fce0c4924507124a12b7fc0390cf2089ab32c32b2dfd4f960359372906320c49f24eebacca096c12a8eeaafe3039428257ef80d2027aabcc02f2af15fb614e902caba30a74ae852958d424a52bc3d02b2082095c76751a1abf2468259bd787294d2a5e309862f245e5552548cb371522147c54b4b378a5a149c6864b27966e16ac593529d8c224a72546c52b0a622a32b7ac0172de95fae1fb97a7087d5fa63788c14afcf16ec3184ef3883a3bcabf2c189081e432abf1c60703e15f8639c87dd11915f7e20b9486afbb183c2d0862cafb701cc91445738ef615cabdbd7b70a2d5f6620a929e8ae3185c2b856b38c065acabe1c3ef2f8507d620781f4a35f05248d756bb87f65aea727c0391c9d5f5e33f9550aa6b0fcca9a54d182465342186c0390619511612f9444a893097ca24416588820592a80c6212a01543630c950c914701c4451484380e2210aa7cc40b29f15a860ea83292d423ba2beac6510da55f4e2088c90ac830fbcb2057d1918a513abe7c5f924631844918862caf9b1604bda4f0d9e1a126c79657cb8b762ae2be4c33927f60cdabe3d52d17155f161fa81e4abc357848d057c387ea31e2070c0e126b55f0600a800b01f102ce31380b30f854f1610a93c4af7f566c6345641a72607923afd641108102ce17280b30e92145c3af862726055ef6309862d118646b4a69577982065de2bddc40926895e6e03b92c4a713040c9c44ee58c4e171a3afcee505ae1d240598517262a1d443a7872d061616b4bcd829d0ebd5ee62f385f10a311636310858cabd35604af457698bc65da2bdac0790901573e00a800b01e1208e411862e9f5f1ad43334ee58e9216b4ae780b30616145c3a897ab1dca145c16d93151f5e5ed2bdbd59f09015ed68488ed7210659ec2548a509dcb1d3c39682db262a3b92bd9ca4f0752285a772c4771dca16b43af46e98dd21182b53c66704f65a9a823cef1208d5ec6308840b07de490a823cf0d208e3cb2bd7c64b09015eb61fa81e2af0f5e1c489529da53a18ba575caeb0a295ea630894a6af4f0f5c1e68338af4b48149bd9268af1f184420583ed24855df6308840b24855dde91f842e803b007400780f4ac8f13b47aa55ada85e1332059c749016555d62059212aa2b179c2f88512a847128c8a4540583ae56b23afcee70ebd4b3ea0f829d0a09182e48e851f123502ce30580b2a28357f40f6510d87de0792778cef122a6122c8b350b9903221c484ac40b0855411e2448f1a9de3125c251914092f354b466948098d121c3a3afd0831dae4244254904689b7136c3c74711881625e2287c3ed2c590c061f79574816702cc3a8874f2b9e0c0439686270f860fdc16d84350ebe143cb3d978e8a1f0c2c28787108ebf2024b2347118c4e171cbcd92cf00923b9c52c90830a5a411a287d5db09ae189c2e395130e221824a8a977d280a54bcbd29647283e01d4773909481671d443a795cf06021cb431387c307ee0b6c21a85ad0c4e171c05992af2b9603dc287979f2dce05d43af864f2c8e5e6a287c0b3255e572c07b86270b8e049cbd3979a8167581cbc186270b8e4c5405980f72f3502ce98a807503aa143c95c812d221a07bc0f49423016642e42ef96768a1f01d4287844b024248f4afe937d03d21e3c0248ee722ee3bc4bbb8a50af4f093c32b9646af07487422f92350d160cf2b23c073049e536c32582ff0ed2579a937c68524de1c3a6a3cd472bcd58f633f86830671580e2d78b20ab9f189c21e87c2ab4b5e9c23055758c22102c92355338b5e166458c50dd8b5e166459a5047a1223b5c8499047206619ac2e6802f21b921b643688768dd30144ad243018602182e17097aa88b71df45c343018e9e189c18092af08b61ba49678751099a1f0c1fb85f9099e165c816844901fa4e8421e84672c0e192c345833905fe58f4ae78ee30c1655d4bc1460b8c2217e430554fd8bf654b2374c45b06024abc31383ff0ea2133c0f7878f2d4a) (q (ReplayFast.packedGroup 6 0x199c3468e93053a08b42a8879f1b4a0ca471a46b1b082361c3588e1f262a1c4c6b546b1b08235a43518e4b09d235ec6c398331d02057c01898370eae097c94498211b211a8ec1b86a31d06392a351cd87306660dc6a4815f006201fc6c398331ad21a8c268925310fa20e4c2086b11b0e057c3808e1f0d2a016412283430efa1e3485547019b0e084c7d7868d1ae91ac66c3815f306e099c7418e352ec235d2351cd873066057cc1b87570be230fc7418e8104be387c98a86b500f64c1c16097b682bf057c68698331a8651441418e3d0d0635a4c1b87570f5e17c42f382131d063de472e8d710ce6139c6ce888111ca1a8c39687313026397a351c7af0f5a4d2c72f86a30e8e27d4333415f9a1a374cc1b815f1aba1ac47418d4e8d63358422598370f5a084cafa8d930f3a1e5c7498e9b2e76202435887009b27112c3d785f107ca179c2ef82131cee39f4344879124da39fa6b0c0431ac135760af98371a933a0c740415f82be35246f08dcd00de357498a8d7fa60e35ae16097b89ac301bc6b04d5d9bd235a42738dc3306e357412e8c4c9abb084c3d687af08961ab4333868d00de010c6ae8d61897a028a6aecd5d0a9e154473e4d5d9aba1e74c1f98091b4d357671798091b4135260af844b0f5e1eb41098d4d1aa21ab4333868d110735543c8879d1ab260ac6a4415f9ad21b64398815f1a9a350433584e7110634ac0ca86f59102239437a48838e2660dcc1097b882bf057c38988830c961a346b084bd1aba60926b0c06f0be2439c24081472b3d3576441868d02be1c4c37585e70bbe12f46ae87531ac260fc21e980a9ac339f42a88da1301260f26aecd6909ce60dc3988d209107057c0218231053a34341098d6b008608c414185e70896084c2ef87af0be20f94936866b00de35a427386f711ce220c0ca87d71afe00ec3cb8e411ac212f49b9415f808635a439886d90eae392433984e702be08c47bc82831aba35e20afc06f0086112c1f183e10bda084c3468d93097a057c8738027029252626c9ce871cea39226c4c25f00b2390a6c3cd0d1ba535d67498791305642aa6b5ce2b303935a66868e57306639a46af8d0d1cae60cc734844b0f5e17c41f285e70bbe084c346926d2ec26042404c7af1011357e73687910f3a39bcc158e649abb57fc6ce4d0d9bae611491698451b9a343427384e91aba35acc1b84690be2179c74187491aea3a046bd8e1f053a3de412e92dd0d1a38d41948daa9abb60dc23485f10bce5cecc218d7a9a1b61146e698371aba3434b9d8e810ce61d5c74f8e1d257a60846c98d789a1b3574c1b84690eae357c68684cd0086235c95e4d5fb08a357474f98372e7635ac23485f10bce1cd470f825f1a9e39ac28a4d5d9aba61146b5983708d217c42f38d75308e55ec6af98211ad2097c7358d2a9abf0f8c1ed8d871abe097c12e829d1a5a362496e81492d4203daabdc4690be2179cabd584788d217c42f38d793087012414e981f0a29357639698451b9a11a43ab85f10bce61043a48d751aba3a0470e86731b2721fc6ce4d5d8bce17c423498451aea3734c13819523fe23746e6866f0d261d5c6c98e6b1ab96106c1b8e82b04f01840998538ae771ebcb9d58138d461cac95fc2c70a294af623485f1257d3a0e3d78689053e1c3a735c04311ad35ae6b58dcc9afb01849c64d75914214526b5d8371afa61046b586831ae935ae6be8d6b00761d5c735868d1d0647bc2a88e6ca3df1f5c8f798129d0715447434e6b9afa60dc73598411cd139ae7358d7d306e35d42738735189535d66be98371ef235d42768c4c9cd735f43398d6b00761d5c3d6872d1cd61a4c36488dd0aa247fc3eb92bc9cd71cb46be86731ad600ecc1b84690eae1eb41098e6909ce30fc4cf8455099a220402188e504620a0c9a587211d0535f66b587ad1afa39ac3448551257b1da47364d7d9ad657d46be85511d2661140858e869afb57d46b586931afa1f3439985511d2e4af47494d7d9ad657d42a88d7cb0271a4c39a93de9afb3a4c21c8d7c9ad735ac6eb580987aa177c194982702ee05240f74d9d806e604a6b5cd9d3086139c2748d6b009a1a0c7bc958b1af535ae27484e7286e611c6b59437087238d4c048e809ad735ac6be879f1af1611e234875727d60ca434494591af6311c266982701c605dac22c4692a29610ec1b8c4c9b3b60dc6ce8c4d09ce13a46d284391ac161062738c4cb07f1e743d18e38b07b1e7c717583b8d2654eac1cc05b005a06f40494d5d9aba1b22c13c0430652605eb8081788f031e044694e9f8f5e0b0cb5b4d5d9aba097c7144dab9d3e39542a88daaa7d701349f54e418f22605c73e47578906609cc1c921d0eae60ec248848b1c8160ee6a284851a811d5ec138483307248743ab8d431c7a127472b58398906507cc1bc5f10bbe140c21c8500a4eb49d46a284971cad609ec1380690bce1d5c2f88514b06b179c2f8851cb04f010c24180a29cb7396c72484851cd11d5e24183e30be20f842f6821308961d5cc1a804321ce01bc0a481470172009c0afd2fd26e6057a728c5f10bbe352cbf685068eaf3944c1987572ade3922728c757090612aca0f8e458f5a391471598271ca538ae3cc87911c565d8472846f78db21cbc37b58358eae55bc6a04757b06a126c25184831a8a010c324c06f0145091e106875706a6) (ReplayFast.packedGroup 6 0x1d14227896d13de251c1f784cd075201fc7c74951889e27ba49ecf8d1ef609647b44939927224f412c90d909d23dc249ed15909d23e7a49cd0fb09d23dfa49ac013004203e44cf895129c22642496c0130ca208c48188449134a24b414489b109da43e412c914a925b3df412c8f948f6725d4493892f141624b41f78d930e26258449c85231d1224d440b85bd235a1ecc49e4961925a26044ae44e18a7e05a4270886692bb102c1d49640925b24bc5058d9312c2148c4ae85bd125a53c44b2498193f603144b6492f925e25d63888749211d24be89f8d6f138a1c4438987251d0626044ba85fb082a48c42dd892e9d071844389844b089a534c20b8913105607ec07e85150c423a0cbe7513f938a182c388844b0036004c22487472acd182e30585270a5a278a897c17903e13906293908e9b4b3904a9a49c5889a112489789c50a01046608c8da4938b17dc38887130e4a271420a85ad246144be3a18710a17313a42738f5a9cd711342248e6aa04f1024b704faf9f5e409c8cb87952269409e3c8879f22793ebe89d919b0f32465270cc65f0ca21c226dcd087142328444db86f113f535d6203842c93eb1964328844b0036004c22490b8930b41a4b239086922f039c90a47119422196432f872b089611344c287110cb2197c39589f51c32165c3898917141527f6bf08630922f14c47d747118e22196432f872b1c321c4c48b49838bf218b248bc9f50b2e112c2268449122e04749a185150a06188430e80e51416260c20b89fd246217f44964983929a260c3d9922f282127f620b82fb246217f44b249179232534c489882b1232112c22689170c42145407e8840922f245c48c8659004a006c3318787123e069c3bd818b1b72409c6dd8d750f7d1c4632c865f0e56112c2268711130b187495f493f930a24fc17d89fc8e23196432f872b1c321c4c3df8a0b0e222474847471193ea112c226811d0a2a18342cb82d914163a4c3884d8b9b1625b2873d5072a0942e636795668e2318b446191ad2462534c388500782d25aca7d7cfaf0c612ace1fa8ab29f5f230c8d694d3131927d6225844d0c4a04ac28a49218cbe194422495df0e12141248ec91d1242149c4fa4e6b8c1239aa48ec52512393e86bdd91b31ae536766ce844b089241a483b848921092a462fe83ef2fed2a3654885251519363e22584491b1e542424484971e15363e2258449227e363c8b04f8fad8e05a4a2e4ef1928e5eec50246d3a47e10aa2dfc5bf0da53a6e2e0909a9d2717ec4fd4e9182da5fca747c3ad087d3a0e2dd85a1127939fe3b391d29cfb42e40f14e778ece3f4a410d7051042155a73ac5b3011a0732735c0e50a0539a6361912e9ccb182407281f09cbf52243d54e518816394219dc3f70675397630494ee9caf4154767849720b539562458ed89ca30facb8e970a9c9b1f1c18b4e49a3b6078a19dc2ff075a0cea722c2ff075a10641bb4d8b93f6197c32880130892008407c870f136e0334acd8f8f1f4220642738d8a9c8347e4318491d8a62247271ec415246138de205929e9c673b8412b90509c5f05fc3ba85909c5759f4bc34e298a4e18ba70bd22f0c51364e70c8e171b2618fa70cce170cb219443674e178da657044f74dd5883a50ea369c5b1089641e424186590ca21b4c2249091091241aa6e8c6592fa9372e7788495095612848a14dab890e124c7874da7893e3c72411c613081e208a6d2c4232369364e3a28d789aff1814a974d798c3a555a358c61d0be9113e22584491af21ac42278e371ba212146bf46b18896374c24484850d9a3782227cd931af2113422786b10c6a18dc2fa46b18896369436686b09b2735e422590811b26121c6bf909a9af335e422584491b9a41d48338dcb091a35d483546cda11e120c32c86510ea21b326d2c499090a41e26cec44b08923674833848f20d93676242849b20f5364e225844920ea12148404d9182d23f2a6c7c4a32d3d362e46286309b0f083c10888029aff37546eb8d75211d35ee2d686309af311248344d758c6e18d48ea4d6f889611343128d6e9ae3206c45585549adf046c28a4d6989d641ba6b0c5ad0c59357601f95d69a930d849d34d1596a205a45674d0d80da4dca628c055026a12a4048480980ae2022472c735188921fe33886c8901300bc0db826101251d5e3398d9c8d631ac48489083091e41e22b3c6c70d822ee22b1c563200e159c83f45638aca158c8094701829e498a358c6b1210a124c83b46b1894a123483d46a3890a21fcb6e468d8dbe5c9438345378a6e31443608c428a6f1b0c3638d148a6b1304a0f415f82be3944a17415f9b0e057c98a807b1afd057e3468d873066057c6b487570d46392470e80310ce6139c02c84551102221445287e90d62024412d8e330a6a14dc313872d1d1e10f43e246b19b0e60cc0af8d69306e04d409b8d8f304235e2351c68d02be35a4c1b87570f5e1cd433586a31c2e097c2e68d8911b60aac41c86b109d635bc7bc98210c96362c9ec8e4d0e561d2472a46b19b0e60cc0af807f306e1d5c61f84d10b2e3912351cd690d1a1cd46c3815f0eae60bc8ff88dd0b9a1a8c1338e191c291a8e3ab815f0d1a35a439a982f23fe23742e684e7306e312c9ef86911c521d24711468d9b0e60cc2258d690f5e1eb410986a33082392c74084e91af601243588e910d5a))))) (q (q (q (ReplayFast.packedGroup 6 0x4338866b2ada3822000c0011bee27ec44189e3047e018c6e1834302be090400288dd11b6486c92e843d06a20ab4708435182be58843c5855d252a380c156c02f24320892002c695000a1b22120c9fb13c6000411f877d00c508fe0af825f04ca37ea031c00113c6220c6fb89fb1416057c0318e0d1c4610f434a8059048a20e43e088db0e5a21fa031c00113c6220c6fb815f0d2208fc02c824500c620e481888db087a1ccc2e687c10e9e382211fc9fb1b85018e34882451072236c43f80058e5a1e4a000c01316ce278c4418df713f6282c1c1815f1a8a34ec6a88d371a5210f410686950e6619c412c887f1c8e237446d8d4323fe486c41c8c1f1a5a01d44c880bb015a051469580050002018c11288bb1a5e0fc4141937d1ab208fc12082ad06a20aac95c82ed03421d3c2408d4f0cb65b74421804b1a810d4666987b10e3610a4469886f0eb2218a11fc3f1000a08341a882f50f021b7436c823e9a57057c69b82590d2a21fc46d8839048a0d0c680c43d076d26460af8d370f5e17c42ef8d2b006a088c45d8d4f05061d3c4c8870896cf278c4418df713f6282c2f885e716ce146260fc2af00be390a5b3c15f07aa179c1ed80692786051c21e8daf247a370c6eb8de91b7e018c9d287330ce209641558e4293c7278c6f0488393c637846fb8a0b16ce220c5088bcf979e12a424d8d40979f608c6a24883a4ea220c2548d5e96cf17c42f393b50a312b4e0a480a494231eb4bc64a0b887a1d243e049fb9bee27ec3a48e9e940b603472d49fbaa2a35ac98a49f58d2621fa4f7c7412e89279e0af8dbe93c74fe46fb49df8efa30aa4e9c04124ad27163258786936f1d9c66149b182b2475c1e681ec8af3075c30393cb0af248f24d6c40907de17f40f2d5f903c926961cd8fa083c305a40f045078a0e47c4906499f8a62490a1e8c3dd07a20cda4cdc0ab26d1264638686870a05035e00980d72a85263600980dd279d26068028ecf03623f0a4bfc97f15a60e74567497f87460ea460f497582da34524b6d5331a01259600792f0860f1d6c183496192c225947c984e71f15259627584ed229125868b98f9d09d245524a8cb670de22e8a4a6c3a70ebd24fe30894a8889f0faca4f40138026113c50540138026277c49f97fa928f56a4467493f919e21e49e38946927b102c3bd85f9253d24d61d48531126924e61d48935aeee5f9a331c3eb0cc518ce8d891ad0c6638bca534663873610aa08cc6230231197e3e092ea8cb358c4462465187de4252226c0b30f8d0c3e130830e81f3177c2f3863c8027004c16f80f88897105c9a285a32a3903e632880f9089a112c31285128ca3004c16980f90cbe1964328844b0cc6386c28b460b8832182a497c3ad244924b6308949a924f1844ab449218a62247e20a97f89237413c85782af1f6924662d6952c9047062441147b38c2238a2388c5bb2a591b3670b94a28c170eb49df45bf882e4d1229dd64b04ae099488244499c6640fa010d22f2975006e0618f62802726dc07c844b255e112400d94b50a2e03f4226939900425a24009844f141616fc29d898d140a251c0c5859703ee172c3bd923a8b7f03e4225801b089a4e640109689127d004e4a3801b0042113c50580f90896113400985310b7e39acb449399123e0bec48c45bf80361cb43058021124202ec07c844b08921b342df84ca8d9b11342278a0b01f2112c2cb96892732145c07e86cd0bfa259417d894c8d9b1b34be2966f12991b3640c97d080271cb401089f500361cb430580210906137c07c86510896004c224906920ee4224366823120611b369f3887d24ba4cfc0a28fac8043008400d865f0ca2113422486cd0e121402366c0f908964aba305c4491c321412010c2e5004116fe0a18516804316fc00d80f90896004c224802101e229522dfc01b1cd627bc2278a0b124e14b43668d9c804b16ec316401b889e282c38880250c163a4c32c801b089a03e4bdb80fd0896144c310811d1ade16fc5e7897f13ce1684a9f40258e22374432f86510e1e1ecc388844b0892458c8a6917b0912246c2259163089245342448651004a006c009802105b24f1411890fd1335246e4f189ad0026008407a92c912351ece3d987110036004c50889ef05ca02846c747b39ba21c4632f86510f661c2c3888db8923b1844a9047b385ca1ecc00d801301391ece3d9844f1416112c22484cb099a165c3a88d8a8f67008417283fb01f2112c95795d48e2303e4225844d0a2618944c6844b01f2145c07e87110b2e113c5058e932cdd1c46225844f141603e432f86590ca2113433185130a2e1894388891d05b6386a388c0f90896145c2248147099514ee3a695c0889f35e407cc711125e282c07c860728fa24bc5058d93089e277c4a389ef081616f450286150ef6521c487891323ee20ac8e88ef102fe06344c689d30c3e108491e444f925e113c50540f9925e282c07c86050e2235fc3a092ea81f327ec388853b05c224bc505896d0e2214ec3de86510036004c224802101f21ecc3a393070462249c0628935125a139c49e89a4926b004c32882310cbe1c3c01080f908923e5c49c89348f670b94388453b93f614ec301896c8a77277c4ba87b3125e282c4a889612d7a1c44241892f025e1cb422490751fae00ec29d8743215925864978a0b1b26165c388844b0892) (ReplayFast.packedGroup 6 0xbc410a80190426267446c967c933b085410996c50ea2419249bc21504263d2c7a682551e9d05362e2812f042a004400c8213029a359c7a58f4d1aca268412c82571efe0bc47ac8ea11e8e38043a68f531ea23d543518f5a829b26840978011003e03c4387801904260bc40a6893711b23b2a49bc213042a40a412f90350ea240fa0a6c12f0022007c078814d07fe08744e5414d825e004400f80f10e1e075432d8653042a0064332821904262684173841f029a36fc6e1825711b234ca387c1d5042a004410b80190432084c20c83fb07ce02746df8dc31ed234ca2e2c12f14aa1c3c06385c5129e3a641fd82e68b8b1c3c2e28a55083e481c06380bb042a085c4a7899d12de47d420b89972aa60b444374929a17e10ba387ca55131d17164d980bb0022085c01182190426031c0618f8b0e1e36f47bd8de5051236fc1f389372062141409b8ecb139205d426189290b8a3f026f2c0bb0022085c01182191bca0f9c49b90870a0a04dc76d89c902ea130c4948fcf0382424a7bdc12f0022006404f8f7b05123b6c09b90869ef7084c7bd4dbd9b7a0a246f149c98022008c7cb493792be24dc1ff83fb13920e6c4ea470f94aa02ec33086530022008c387894f1f2f182447f4f8b825e3e2a74cc0bb129e3a644ce4f8b883e10641734f7b9d9604dc8184f6f8ece272a52acf6f14aa26cc06389f69ee310641fd91e29edf26cc3308653042a084c7b7902b2d8a0a2482e874d0e113dbe063812f0022006404e8f6f0772106421b8f71010e34cc69891e29ee302ec49491f5126d3dbe0618f71075a3dbc7bd89589eff10647bec43723c5295609780110032084c10a967d01763df409780110032084c10a967d017609541318a5520913df6814825d206a29567a38e010a0a042c52a4f6f884a3dc40978011003202747b74f7b825e00641ff96931edf3dbc7704f718176021c494893107fe07bc0638609126d3dbe10a821316921d44178494f931e030c4a74f6984ae2682494c929018624c27b2c2f52e6d3c26038807926853bcec038a609d8f3bcc7639019037a3efa779cef31d7606dc7f14ef3836606c477e4ef1816a2a3a749cdab1e1103ce00a800b01e53a0e31084730ee539f6ab181f89cf3180c06296409cdf187c6944e6b881257dc9c44e5b8b5e5ddc4c14e538316168c8654e4382364fc271dc8792dc138ce2938e789c5f108c6cd4e2dab86145c0bf87132c3d38a62aa81612b41388e33f92029c3316b44c14e1784ca429270ac5c721353846a8c813e9c1b168c3164e0387f6181c7628dd703d937fe30789829bf71d9c2ab4ded8b4650426eed23f0c59375ebfa8d5f2b19374e30993889b1f53fc6c793449ba311cc2c64dcd8816198a6dcc8c3235a5f7a6d7c3ef1cf9204e0e68813085536763e0863c9b37187c9db80132479366694281f893af0fbc4eb4d97a7265b1a410c60102de20826c9c18b2471363e45588269b1705247714d7f893a018a6bcc3672b7135be017825700b2470c1224d6ba7aa4bb26afc0ad008e004a6acc4a1280135468da8d45879a07ba6a1c167073657240ef4d4180721b2446e816d1ec91e060d887809a7f1b7c35686669a5f42347da81351dbd34b630c8d2a8a07116407585029a57105c8d891ad10821ee407e87132b3134a6302863c8d5f1abc1618d490499004e00991b69847004c7794bd3802645025e7c0132d4d2d9e00996169423004caf14a0b802657f2502c01317a527ee00996aa8e4f004c39341c580260712390c0130e410496009812493c7004c966411f8026047a0a6c01302992646009928c920f004ca9846f980261be2323c0130c8d228e00988a2920b004c95046678026199a013c013004d220e24e96dc90771a5402c8261005e20ec1228883072e024a441c6711ede1f9241dc0590ce20984017883b107a486c3f382250746024a421c2a5303d1ec63a693908f1b0164a2480048eb31efc18b4351826a49e2188c04d2075000600089e30eb21ec4421835102be17c41ea85e707b60f84441878d26fa5f342c083790c961ab428c8907179e564419b8a11048230741888c2309521e14737478d91060f6c1f083770f1a241450889911cde126c72949919322126c71649919422603a482c88307b60f841bb878d1c75220e1f092750d6e2814980804507b64bf41bb8e3b0f5a50643c448438002278c3d88351188d1ec642180010eb21ec41ed83e1110601b4a038793278660d2441c001120a220c4f18759132209044fd98291c7527ee0af83e107aa0cdc6d78afd1a6606c46cb499182be0f841ea83370f621adc3d6876b14222642482c8830002278c3ac87b10d6e057c3d683d507c23434482833927f61da44c8c68525c6057c6e98dbf1a6637346eb8de5005e47ba482c00113c61db46f64883908600044f187590f621adc93a83db07c201b43c992331409210e00087590f620b0c16098348f630f841ed86b52f9a38fa3c9c18506f6092a3c0c02f00ae024a1a8c15f0f020d446ff478182be098c12e8dfa8eb3278c0008ddd0f46371a36ec4250f810d4613182591c290d2e0af8e391c1e09547124313998e319c3788cd0862335640af8d371a7e0f6c1f08d3b06f209541a542ad83862412120c15f048237fc70783131b3109069398311062a366a031c35d24fe6052002c0592af100066fb815f13c6)) (q (ReplayFast.packedGroup 6 0x6fc016828502fe01fc84c84fd207a14d4827807d04ae12dc56a84a7211914d67da805500fe01ec83f85631a5e12549b344fd80fe42647da95d11ec204c442b85910ac6052c51142859faa0a14038806900ea01cc8098edf20fe413c0d8802d09fa40f429a909924c612544609277252914d626093f9216d0a16142903d100614d484c48039be20a1481e885720fe47c48278fd510063b7c01681bf092a4ec4460d5d11ec2016404781372119215e25b941e90071314a0f42859faa0a149a3904e8f1b368c8554285840a3b7c12b878d20fe12dc28890af211a0a140a28f6110664a44855478d807242342e6c6a1040a3b7c12b828509224ca227ec2051dbe095c0178681001601c403a901320fe556ca209098850f25f483f428580ce428c1028edf04ae00bc02c86811be60a1414384b7098241fc84c955b202613f47ea804f02aa17342ae9311252a0d0c448920f0fd207fcc0a8f611182119cb1d81748b9b019c85182051dbe095c0178287096e41fc26090992ab6404c14284fd1faa055402c8df11be617343f1981501263d8492b88c1258a06ac21091e28b9b019c85182051dbe0a1c25b907f050a25f227ec0672146081476f8257213201649c5428780ce428c1028edf04ae0a143408a51026e11947b042858d021244253907f273e4262102c069028e3802033c0671ec2012c0568145261642ac39a82051dbe01a4142848301410a1603481450096096434a86710d92236c4be90df20fd08160338f61028a02b498590ab0e6a012c12c86950ce203f46f78df11be6016401784a9107617346c4906311ba236c46f82ab243620e43f388bb044a09140498283050e0a1417a840d0f1e215c401944509f213f443088711c8e3d94213907f02fe06e40c68075040a426421984b5283a33da033c0fd1bde019c76f8059095204dcab0878c80cf09643388069028e47ec83f806713ca42bc16392a10986426412c907f00ce19c44f290af0f46418c7b590b6a54301140505297a6024a363cf90b2a3f701140a3806921bf12e405048e384ce3b7a237c4e70db21ccc348866f0dee11bc47188888def1b6437a4331a80e42bc8318263207a010c92d90ab250a130c839908d09ce1e7c859943721be0cc41908fd52dd600ec14187d723f61bda942c7a3213149fe0368043232147f684c8df11be61e8c3ce90632166029c81e8259209e47f435b84c8a4eb1e8c831527380c60c3c7b0926d9abe3f52931c07100ea158a92bc1bf03723f546af90129a8b080c10085d91a89494e007800b035520ce2758675044620ccc01523faa6a47e46f6523987de491a916c39d0da548663898f728ae718542b945038c12140a4d2c3eb134940be0af902e83c318040f0431182be0c426d5c4951b55466613398308def19ac37b45e38bc646628f8c15f27fd47be0af9376a3b701047bb492f883224ba8ebc4c71a1935f62478d7c862b0c54b7f50c782be431a704c15f1c11383e0af8e0e9a6f057c69b4e0782be381a8eac0592891059601d8164a3a754dcb3446e9ab1e1ba25e9c3ff17a52f3e3908bcea38f0a7c96751c3881a5dc28e0c2c12e3146de0af9312a343031ca8b4db384c236ca8ccc5ef238d46460af933c9dd3057c77451438c425ba28a0cdb928f51b4e369862c982f102460b49bd842a4144109903f055e3edc1718147028a3b847b1908f04ae0164ab0898f214a0a243a690ac835f26e44b98019004606bc4de818f2029413682690b1086a1f0289fc6610cb64aa2826c6610cb64a5a45ec6610cb6085482888bd209944263019640a1df198432d872b0ca6085433282130f121b3c89f877d21de442412c9196a27f26e438c91909327264c4ca87190f12466287ed1c129a90d5e3be8356a1f70fb42fc977ca1f30e448e094a295230fbc2048613152210b409995f29ebb14c42fe97b09e7f08541098f4b1e9a3cfc7ac8f5d055e09644c950e587de46824cfc3eb133d26a61f68e6a92ab255406189a8a1b3102cb1750bf87e63a2284fc5bd2b0535ae2398d6aa07716f492749318752102c4984d4387de350a7d4c4331f5140e60818928a0330854109904d2072096484f4fe3a7e20064011814b0a2e06ac008801908e6028a7dfd42b29a53eb61d391be9f3f085410b82191b8241446e1943e9f3b10f48284f9792860ea42058d9712d137a630081691b5d379e10b82191bce37a41f34f8b82364d3a7bfc61f24793dee30292a69ee3085410989c89a77096469d4f698b7a18fa6cbc3ef1b2d3d1e2da88529d3318443dc4de58186077a6eec5af130536fe3be89ce9b6b36d44d94dbd8cb6194c3674db5941a1bc44fb4d91893643925a4c7bd2ff929562d78d909423085400c80230432069cb6781aa8da3196c32982150022006410980a10da22726bff8b492092095c81a499d8f0a3d92498c3eb2e211ec6401942c8e1f06246da45c59bba10ba0a6c5c5025e085400880190426007c0a6898f0e1e03c47a58f4d04ae0274750470f825e17140a687b1131e004410b8019003e1c3c173841f1262027404383b91a6628423d8c98f042a004400c8213003e24dc07880f50c1227246e396c52f0e267470087b1296927264c782150032084cb47967c933b07547b8414d934205342e2812f042a004410c8213003e24dc07881d5133a10641fd837723c63ddcb3e8dc6933b) (q (ReplayFast.packedGroup 6 0x25a033d08d005e00b402890a326464264aad86a120260d447da80710b990146028908d00ce50bc81e405180a2413c0c1907f00fa120c03f802d08ae4234033903d04864fac039807720c63ed469790131afa49dc04a406780a2413c0c1907f0d26099401783511f6a01cc121405180fa08d422b817b005a01449f5903c80a3423411a80510fc620e459182ab0fce237c3f2921b02f6097c34a807d090601fc01788bb10fe019c141872d0e6a42dc855843d09fe052c176423584be01f4016958121661e7484c84b5285e41fc84682452079014603e848300fe014481e8005211a019c697405182f60144016417b84be01f4241802d20c620ec81e817b050a3d8414e8235251905ee01687e310724cec3cf901321660554ac08235234e05ea142c05909060ec20c1c07b0305090e016804f1be2090c133826520c6464481e424384864c1c8574243830641fc02d908d13ca4f4c3358284830701f42418df1211a4c1c85786910e6640bc81e8265005e21fc46f87e718a23ed4160931480fb090c0c18edf118201f4623430d8f3a4262122c695005e1e8a0c1c20b00fa00b40278d0d25fa4dcc827901300a601a403780a51f6a41fc2218149211a3d842478d7d015600d456a888903064c7a03ec02d048a418c028903d04ca096476f8d0d209d014634793ea805b01f4851802d20c60c34028824584c6090a028c02d20c601f4851928d061a014483f802d20c6091403e90a31faa4c0476f941f092e60e4ac2903c861b014483f802d20c6091403e90a31faa120c2618edf04ce016c2384051848a12d40288243a83e40f2028c245005a418c03e90a300a24a5c76f4223a11a1ccc8574051805a418c03e90a300a2413c2b2883a80a300b48318fd500fa428c92588350fce0914a13901311822022016c07d214600b401cc693110e41fa016c24500fa428c7ea8df11be6090c827830d1dbe00e4016903d00a21a3c993902f23223de4118907f00e601dc7b08295092e3ed480986af026206c446a4039848a090c827830d1dbe01f4851867104ca142c98390af044600e425a907f211a016c4f2422380fa428c122830d11823b7a01cc243209e09141868edf0a164c1c857807d214609941118f61239a42ac36c872f0ce23f5401c820b133221fc46e921b11a6393c112875521660c2c3b7450b80fa428c1328fd5007201cc03d8fb520fe0d44846430d808a130c93d42238486413c1228fd50a1642cc9808edf0aca088c186450b8486413c03e90a31faa393c41788050cda142c241849720fe4e0c9af92692a7a404a336cfd51c9e20d43f3820b0486413c3808edf061b1e0485b9013087a4e3a121c07d21463f54106830d207a096433687011dbe0164121804b1ec225f447290b292fb090c0258f61041a0c3481e807d2146096433687011dbe01641d8822380fa428c3388fd500721f943f3921b11be22ec11186c9050642ac396930484870834186903d00fa428c12c866d0e023b7c02c8fd5007209146f782431ec225f4859868b26b612d483f908d27a60d448ea981492fb016403e90a304b23f54472ce4f106a1f9c1d8d8152119090e106830d207a01f485182590cda1c0476f80590ce23f5447290b31c9e20bc41a921b10721f9c46e8243000a1b24155812f0e5a42dc21e9643076242aa472c07d214609647ea8039048a1a2c9ad84b5211a41fc3d1c06706a23ed2380cfd50072091402284c326024ed491980a315a626648598fb52026014c7b08e4f01561c02336c07d21461594285cedf008a142a2b2c07d1182428a186d56f0619142e24180a300de4234247907e861b1a3c122807d21460c3412f92711dbd0c36028868f046237c411991b70866562c8558f791ec25094859824500fa428c7ea830d1dbe130c05282e311ca4232186c66d061a3eac3f388df0d920ec639a908c861b06c41db83632025091603e90a321321e8c83183b100fa428c186907f0f46418c44390990aca3b7c7ea802d0ce209944be904f00b2142c3f287e3243620e4112824506160d0c1d9843d216d25f603e90a30aca3b7c1328671061a41fc3d19063110e3f5484c84ab005a4e0c03d9013260e4c5402b90af058242346979420910f1a54348904f215e01ec98347a380fa4a14851430d9faa42642b28edf00fa428c255805b061a418c1338471910e60e2186c07d21463f5484c85651dbe0c341d8d03d00a250944be430d8706016c3498469037e12ac0168def0ce2099404987e50fc642dc90d925d087a0894238879b0616158c186904f06ce0ec22b2d09900fa428c7ea8cf7207a36244fa907f0f46418c85b8e01087a223444883cf107e1594809938f076e413c1a1825926491596032856526324e02700c07d21461a4c022879b20263ddc0a38da3a11a35f47da49f5a13201f44fa90a29b1301f485184a5211933de03e90a3213249d4053897c94474a6482749f5a77225f63ce90b2918312a4846478d892e27d2142c78d1ec101f6142807d11824fd49d748d5a61242ba460c681273d0d46248835080fb0a1403e8edf100742f434084c511a901f684c82851faa00b40df807d1f6a01fc8468d2f094e025c83f93310ea242da04bc055011e1f8c92e92992612413c98d90ae80fb3f5484c81bf005a0a147da805500fe01f4809807900ee41fc82784951a5e025a03ecfd52132) (ReplayFast.packedGroup 6 0x4bd484c854d216650dc068c54f1fa90146026907f012e40f4016904f04b600ac8398511215e1a6c87090132ba24bd47b090990eae153c8558d531fa9013604b903d042600b4827825b00b200ac8398031117e512c992901305560d0c06888910fd201440488fd5025e01340aa810513c65d72082c07f1a5d03460168a22812f00b4827825b00b200ac839808f061e3f5404b87e523fe486c710828301524232067d29920fd02a6015907327ce137c016904f00b200c403188831ec242ac0239365108642bc9448fb4812f00b48278059005641cc047830f1faa096c1c1803100fe551440480912132404c0aa92f520fe42346979273002228445d8855d11124a52047c02b20e6015624e908c80a3122cc1c402d805a3f540159073012e3b7c846849d01a201448318db3207a02a401d93472ba23ed47b08055015613a404787e523fe1fac22a80cf0c8a0592068d3471a5d014604b8edf2456404c02b802b20e61274054802d1faa00ec04787e523fe154485980d11ec25994028903c81a300ac839835d207a0cac3b640a9812e3b7c0168fd5037a06c4831922b2025025e0159073005a3f5401d8df1218e01b481e92290556025c7b093471f6a02ac84684e90266501c85780a901a20a24855945b090612fc4cd907e815313a433d87ef0fda239c440980306ba42ac241945a812f00fc015907300da00b47ea854f2132131c051407d8a9e4262033d407215d00b635482151be237cc016855d00ce3b7c8eb806d267201049fb90992452107c2b1815523b6564c1b68027114646d413e85e507ce02e40f380fa80cf423401590731be201fc018849d00fa404c02b8067207a4fb4188943720c601cc85981b71a5e19dc04787e523fe115427384e9215610e47b0406780fa404c0159073211a127403f86a91be237cc04b9063268e3ed46978105049a0d841ad86fb2156019c85790b727a24dbc7b54097805641cc33d849d00620984088880921661f948ff921b110649648558283015101f684686a9042a37c40aa922b00ee581483183110556025c81e815320fe4bd484c81c300fa00ac839849d0062015409a8d7f01263d843f180470fe24dc401341539be201dc188903d2456418c3549605012e05540159073211a1274018807f042a016c6bf92731ec234bc023809117621f92088c80904c220c2029c54d216500b60159073005a4fb481e908d022248a498a805300da41fc76f848b08da22248ff805191060142088c02b20e600b40888edf23ae42642a690b32fae0cb416d83b8822300b49f6903d00fa4234082c135005641cc24e82c3215e0144033c4e72dba1cc4082402d8d5200ac8399063005a3b7c03393471f6a4234697849d0222025c52882dd28b60b0c62290ab0e6242ba088c02b20e6127402a8031262a581483f9013036e4d9a033c02d1dbe418c6f8848300ce41fc25d807b262a42641888097207a4d1c01590730a9a42cc76f908d1f6a34bc02a8d5925021f9414191ff110642ac054cdf9216d019e241802b20e600b476f803120c61aa402d80672fb6581480981b71a5e4d9a033d34720c600b476f80970906019a04bcdf11be6098481e804d218a4f2415f831f2391019e76f805b005641cc0188d2f26c60242016c21500da010491482ab005a4f940aa91db090612fc013812f022241fc0548fb500c24d54236402d80da48a43549339083e37c4863903d2026436c1bd802d090612fc846907f00ca019a03ed3471f69019e015907308da22248ff96dd00a31bec855402d8082085403686a926720c1401383dd2452107c6f88df3281a191ca4c402b805a428c0158edf040a200a016c05120fe00ac76f802d00fa120c033903d012e222c3fa81531f6a01840c1806b23b623640978f61015604240f99593241e15741a1817b209e0964988417b80a241fc349807d0906054c7da802b1dbe00b40c191db025e42340358067207a23647b080ab2a960aac0308671280e35e40bd418380563b7c028815303064004827418380a200ac76f807d098642642b19013012e224441f8067207a120c83f802d04b24cec988879d20c60d0c859832d076905ee857833113c9054e0158edf005a013c46b409780563b7c03e908d09864264241805120fe1a4c016879b1afa404c7da814723b5019e0168067286e42ca033c07d00563b7c261830c80a300ac76f90bd097201f4851402b80a2428c033903d0056215c83f402b805a01448518067207a4fb48318df1009e025c80991ef209e096c02c820d264642640e1821302c237bc221849502f63ed46af80131ec202a40158fab0fa20ab4a2987e50fc6157c3f58839264a0d1c1a28153285e137c8468137019e03441fa8273079505ee033903d00a2428c6f8802d009e025c80991ef209e1a849f6906304b657447b0908d00560d4204bc02d00a2428c991909900ce40f49f69063038637c40bf809720fe23cc827831100e613f204bc02d00a2428c9918067207a4fb484c9063096e4fec04ac7a12165019e016805121461a04027806727de41fa033c02f005a01448519323213201fc24a806704ae09848279063268e48ac7da90131a5e06e429a809680cf00b402890a32646426424a805b08d200bc03390130ac606e4c16406780ce413c016805121464c8c84c8495005e01fc915807720c6070c9a38fb51a5e)))) (q (q (ReplayFast.packedGroup 6 0xac839925b207a005401690a30cde1a44029908d0f9a3d8401f814917ee3ed460f80559eda413a029c02d00fa428a00ac037005a428c00a90ab00f642bc02a8edf00fa014a02ac08f209e00b48518df11be6099c132906300aa40f2029c0152156023c8278037005a428c015907300da014c81e826320c647f425e907f211a23647b0835d304e21f47da925d05824e346bc80652025014e00a8052811f00b404790a280f700b4851807b209e023e12f82591dbe496c81e407b805a428c6f88df300f60154a03903d04ca3b7a00ac037005641cc01690a3002a413c12f825904ba3b7c81e906323fa010c05384bd11ae42cc83f908d1f6a1cd4c138f61053a4b742a883291fa9005601b802b20e600b48518015207a099476f91fd280e12f4857907f08de423200ac03700f600ac839802d214619bc6f88015260e42bc39786d9232201247b0875709da1bd203dc02d2146418c19888e2802b00b4851802b20e637c46f98015001601cc036807b1f6a3b7c83f826720c64c9c04a829d052a3d84357808f0ead0256993822d04620c6c325864d242e09341408d4880ab1a2414f958b045e0034005832306364e5490b8655050235241254051805641cc01690a30cde015cc108843285240f40238d411fa900de85b80371dbe00ac839802d214600c402a91ff1b0a42342748f610fae42ac04a80a909be19bc06890af0d221b2446f87e718a23ed402898212079014690d802b20e600b4851866f044a1d9c02890b2812b00b404a90a281a300ac83980371dbe00c402a91ff005a428c84687d7215602a43a08d18815300b4851802b20e600dc76f803100aa47fc6c284df243619bc39686c3211a13a439987d71ec242bc85590b7054a1b7c475870b21661a243b382252079025e01690a3005641cc141829f207a0994710409584ca10e481e4055806e3b7c01690a3005641cc44488e900aa099c12f82650d861aec831904f207a02546f88df3262a4eac15582c305360c8c85794c50e3e1b64855405780b2015c827938320250256a9d907e80c700b485182ab05862c8c8274039805a00e4851405591ba1f940159073005a428c33780550d921a4c348907f00c642ba02ac7e5005a428c35c805520fe018c111407d8e664232031c02b20e600dc76f8031005a428c2888fb518a2423202ac889005641cc01b953b1dbd01468ff921b27ce388426f828324dd00de01b907f00a2413c01690a3005641cca0391af215e3d849da8fb5211a1cccc13403780a2413c934963500da08540159073235e4c54a6880372132034402093e5004e05642c74037a35e4c54a6882bf05564d7c1a186b5277a3ed4934855d00da085401690a31a1a16047ea9013029e017401b90631c7e06cc1828193004e201c021921b249640f201bd1af1ec202ac0159073006e11046f8927f014a40f4097820b00110146028903d00860154324907e80ab00ac8398051207a00b4851925b21562b4c7b0875710fa49749da8da280a7496c8554051805a428c12c8c46809b00ac839803d005a428c12c86950cde222444791ff2436237c6c288bb044a4f7c26f82830de20c2c3b3872d2156482c859402d805641cc016904f009a3b7c0298051207a01547ea806326e602940378149211a41fc7b09299262e0d72031c02d209e014481e804d1dbe014c0159073097e423483f929911121a8c8ff90ab27ce0d7426f8f6102923f6202ac02b20e601f40168053009a3b7c0159073098e0d0456993b50daa42343a382dd0e9a42e448d8505193d01460268edf005641cc0318fd500aa029c028408f864e42ba02ac04d1dbe015484c90e32026131ca288053005a413c831837d069230ac36a82e1074e334a031c04d1dbe015484c90e32026131ca288053005a413c9f6906306fa02941a48b0b18560e9416f8cd280ab018c7ea93ed00a9018e015854f20e5015683194370129014e241802b20e6014c83f84852119014e0159073009a3b7c03786a726e64be47ea80518aa242ca026c02b20e60154026805100a619fc7ee40538056014c839404d80a200ac839804d0cfe014a026c02b20e60144029802d209e0134831808f27da40f4857806321561b6401590730ce61a6c106844126661d54468887d11064232047c05100560344839406380a20134831802d209e00ac839806304ae023a031c051009a418c015907300c6023e81e93ed01a1018e857908d00a200b48278059005641cc2a78fd50e9a1a6c018806325123d847da82a5028a02a4ac482ea80a300b48278059005641cc018909900a240f412b908d00c63d8404790af25123ed40a28097273e41fc70286a3055642ac3a682a505d5025e01590730cf619f4855888309ce1cc437b408fa13200b48278051207a4234015907302161d1c85586d5110612ec143887c80a34264341939f20fe013483193ed1faa1a0c016904f00b200ac83995d11ec2423409b8fdd215e14e439687310d9e42ac2a8865724a242ca026c02d209e016401590730062096c047804d107a1f9c4479545012642640db901325ea033a026c02d209e096c02c802b20e600c4026887d110a1fa4aa28093213206dc80992f5050d013604b903d005a413c12d8059005641cc018807f00a23ed48468d2f0122013480988cd032211547ea84e71aa642aa026c02b20e6013483f8097207a) (q (ReplayFast.packedGroup 6 0x8160088a0483cf00444fd41c580221c9a0e1c011038906ce0088720824b004409241af8022278a08fc011023d065600889068323004437c41838022199a013c011004d05ee2ec923c82cb10548de4153918637720a6c5bb248d04461ff9780820b49148d9919e81a309ccb6d40a9a1723d42053cf89224213ac89b40a1aa0a439c8c084a31e55024e07286090c4a046c6a840578b5a54fa026c0e52bd5004600889a0803346b4a6a4011802200643308653042a024c0508149014e02a416f843b086a1c2402693a11b6a378c02b91e2819f261485c8d68815300443e08092814f024c21e80110f8102860088215042636f44e440959dd643dc86982571e0d024e0088215042636f403ed03f00f7429412c905080ab481c97f82e880a30954882403987424b62011d13521ee0964869401180320b744e080111342006410a821320a240fc4de825921621d1c85240118072268402a801905ca0b8c16e821504261d243a78751277601ec0a493a11e7e4064aec8fb10022008c03e8093012a014415784eb20520a244d74095934e52dc4dd4093880e10244b9407d80320b744af895309d60142011c9ab12b203344ea40118022008c47f407b8ea23dc44d0403980322f7498e89a100aa084c01c81491fc61c4c3a48747117a40fc12c90a480ab01ec00c811b01fa0b9417182dd00aa263c4b78c172e3e5b8203dc01905ca01544cb40598a76592c861825f21d1015600c814700730854109803880a71d444e4404d8bbe17848f1401fa35a46c430c804d03f1006632982150cca014c03d8019087a1d4421d84350e92007c0ea91e30002120cb0387711ede38e47438e6d1c1e38941a58e97107619c47238d551cc212f4c0c401f80a601ec1708011003e03c400c8435087610f44918f9f00aa075c8f189e71b8e359c12a894e80ab248c029807b05c20534008801f01e200643a48751087a0b6c330865b0ca6199470d89a11e7e44041ca89548033014c03d82e105b6248c330865b0ca608540088665003e025470d89a1029a0064078805500b22554ae3958680b3359402c8433126d01560a6821512e225cc4a4809312ed0066491805300f60b840a680950cca194c33082db0cb6386c4d0821507f60154a60801902065a8c4bb40198cca194c330865b1c3608540088019042626e44df81af089201f474180a080ab08541098fa71f4a015412a8fa8812b014c03d82e11246196c332814d012a26543c480978efa005204ac92300a601ec170814d083a075c16d82150022007c04a80f100b22554ac382391b86478c21b9666812b10740eb821500220fec8f185e713ce370c91e82571eee34ca049c0c304723d32047c5272ef901f610a9051047239044dd407b924601f450380530f8601ec84785270a5a023c4fb89eb0e4a3a0c04995292e71023e293852d13ee5a944f5407d80a6248c32980110032276c03e808f0ea201ec2de8943013e4d6c4f580891daa600476c40938cb619943c48dbf002901ee32d866500f5023e4ed94c11f2d01f67cb86070cb6199431d861b00f728043c380678ef60052029ca0d00a6198432d80671312481c4e0872b0e321f04858406780a6276c2058923042a085c10c82132be227044d086d100ce273c20f82d110de10bc216844f070659f41f489cb06ee476c19b40678c32085410b838d26ae59fc494886f140203f48d891ad05a218842399573294e0b14bb4806382fe5b52029c92300a6281c03182eb0836019c903898880cf18442988215042e0b4446194ba80c70fe4169806280a7198432d8653042a007c02981d507f6181c031841b05a626848f187092baa179c2f889e71b86140412c863b11723782031c6610cb627043958719209a379a02ccd671efa24da029c92300b237d46fb806307f2014c8f1406392d2004400f89b301e2006a02cc43d08763e7c32d8653042a084c4d086cf0d865b1412a903480af382470f82551c6901566c08d8323c5014e332865b0836106489f843521de264a028c215042640dc8258fb304b20abc84e8747214d0136a489554807327243a88448806f1deca4385a923b900b61148b6680570dc41b683e6801301740558008802b00ac839802d2146005424d908c802b00ac839802d2146013476f8031211a00543f291ff1b0a60bc0ca84df21563d8485b82a50e9e1c3200ac03920c600b4015804d006e133484690731dbe00c400a90a318a246647da901300a2016482786b505825812028c02d006e00ac02684cd09a23b7c01c906320e6428c8cc90130b0200c400a908d18a23ed40499815037a3d84508926c807300b401b802b009a133484690731dbe00c400a90a30072015c02988dd11be47fc3f38d85305e065404884df21563d8429480511a5d014e0268edf005a00dc01584cd00ae00e48469073002a428c9ef872d0e661cd485790ab216e10f402987e50fc6486c41c809700c60ba2029c02d006e00ac02684cd20e63b7c018801501221444697404d802a00ac839802d214619bc02690ab211a1cd427380530d9236443e688db005200ec01e8f6110723f5481e8149053a3dd48ed83292026418c99d805480a700b485186950d22019c827404da4b640f402990af280e413c026802d214600dc03d90b30f3a426425e80ce80f71d0c36f802b20e6005434291ed0e0e0a0c26f8e0a80a7) (ReplayFast.packedGroup 6 0x190a1e0c447088a18b41e388c30782219a285c4211e850f1e22384450da60f1c32144ff8ef613fa262c4c509df0d1c50444c58a9e17e427744b7898a12d425c84b71e5913162628f1b09823c72262c4c3098a459a256c8a924bd11560b68564868f0d1c25684550b4a18044b58a030462142a2d2c4ad14061674277854f878e153a285c9ed1316105c28544ff87461e9a277c4470886111430a877b270912b6256892509de0d1c30081cf088e11142f288a710ce186497f898a89df25ac1a384ff09de52e44fc44ff895a2492277c34709fe165c30d896b0c0e505431e81610f7a110422385ff0aaa22b444f84ef141d12b62eb89f9068e13fc2cb8441088e17fc25688ad0aaa0584a3685e512d512b62d28657068e13fc2cb8441088a225c44f84ad09e202ec06290171255195e2eb85a50a4627e22ebc5d70bca22c440a84ff0b2e25140b4962b1345179630084ff0b2e1104223855502d225122ebc96b0c0a0d1c30d84550bae18f43de89ed0a5e283a2ebc347202e02ec27f859708aa27b42f289448ae7160c00a44ff89fe0d1e1a389dc89ff169427f844108aa175c26f86570f7a1b042d885728caf426c83a900908c2429402284ab1dc1175e31f87bd0cae4acc3de845513c21b042b984550b6227822b9c4410886175a27fc63f0f7a283a1a3c3470ae616921a3c34713f213fc39684250c8f1f04bfe43b190da0ec227fc66d09fe283a2b2c767076113fe30385a508aa159420584ff128a0ea4323874f0cdd191e8d389b507da568472e89cd124a05b4323466f8b4a102c4a283a908aa13fc8d389b507da0584323804d1249159630385a50c7a186c2b28a028cdb0d1c4fc45a588aa27b22b2c5a50ac9199e02591c48ccb0654a01466189ae18140eb861d2a9204acacc87730e525ed42c380010be9196e1e68ec48caf4acc4f94553a46a50ccbf1450b8b4a153a257c401234a03640f680e904890d1e2a9850b095e0d1c9e544af895e154e22a84ff8b6216d449944af88aa27b44c585ff081611042238443088a074430c886710ca251444988a7121a154c2aa9555095e13fa32ac767212d12b62208443011212b2329c78b00291926230845f00165eba323c08910250d1e1a3859709be109422a84410886170c4c589450a160ea4a9489d10efa0054733906720aa56941d9464590d215522f2c0890882110c0a084ad112a1fea1a3c61903a2102c2cb8441088e11141a386070bfe219c43788a70aaa05840f683e908590d1e2ff85e50c320744223844510ce0d1c43788a7121a55542cb8441088e24ac2a987950ca1179630c81d1088e11142f286450c06219c43785008c8b11542b9895a8bcb115430c81d10816165c2208447088611142f285ff10ce0d1c27f886f1126229c48686632aaa271c2a98555095f1e440d884ae8bcb17fc30c8445088e074443388a70c0e165c2208e288baf41ac848933120f113be22a89ed0a42110422284ef09e21bc405d91a513691736b68842c8aeb16c48414573928a16cc285455f8b7a5252285c50b12d515361c78d968a17157c4a244558a9a115408d850b0a7716f423991e48a1714ec20584551c8605fc5018615290e518428545598c0e10048d2801103d9115622a85590ae6262c9e5896a8ae711544c589250a7615642b98f7b13f115ce062860312ba25122b2c40b0a9d158e3b388208abf1104223860102d235c4b64455b82c205b4ad089cc8ab314ec20585bd0b2e280c2a7c44708861deca4386152dc914ee29d89250a9a4bfc4ee454d88aa262a29dc45513ba262c11897f512d605fc0e786010a7611544c5861f088e110c2228605294240ec2cb8a030c2a22d42b9453b93ba11544c5823112d618040e797f5025e27e4062853913f2262c2208447088a283c29484f11136481c8d68867138652fc30a89d10342280a29cc7bd05c23ee229ac61f0c0e18f2285c44708861dec2ba45018752194227fc1d1088e11142eb882d03f111c623880fd03f651e4415877512262fa427ec47326425a2225fc6070c75115625f84550b3a280a22ac455249e176c23992ed23ca1dd4b8b44bf897e280c22a844308e641e2238c4731c590cc6238833088ab165c2de8455127612fe30b844708861dec238856c88ab16f450185970c2e1154238d1f7121e5f7a237cd2d10dd11562238443031615ba227c087073e073221bc3f725250ec62ac85cb0ab50d4e1a98d6e86e302d454f435d8c625464a95435b881609cc1f687b086a344d479c825b22090d2e18691f9217d0d26a0b96731ec90d1e222844710c90d1623492ee8663172c2e4877b0ad90cb64578ddc864f1cec47894d286470e441cb838b15f5033e829905b09124152054c0cf0151091e023973302e9081630f82052479017636180870756520c39d81cb027e09bc13687ab0f521b6438b805d0cf2091a18fc28904dd0c4631284d70c1206bc18783db07aa48f400981ec861f07544d885f4861b17ec3d94305a77618f2162cef119810afe20081ee855b18749cb42878a62547a142cfc304fb09f40b6816f155909f65ba816915f909860a1968e802300446af424d802234fa122c0111c5d090e0088d9a846b00446eb42318022380a117c0111319035e00880d680270044009422d8022308a111c0112e2508660088bd2842f00445e742158022282a109c0113035))) (q (ReplayFast.packedGroup 6 0xbdc1ad43b1873616d40b683b0907716b474d41e587de079241cc3a9207120d62dd93c710ee22bc4c1483181d2009a416d20719311a8e2da86a29043102c2fe91a2902b10246cb4809a90630da148c76702da0a42377c6bd0dde1cf2402c77d19ad1f863be8c2e8f6318644d440218a4e00823cfcdd32362230c3098e328ebf17f41f786110b5a491a39dc91f19551ca632793cc8e431db47d146df88b2141229cc44323e90bf63ea87ee84e3184c6e991b11186386202bc4130206015a11ac2671ded08b62ec95ca843f184c3f08dd2820b08b46828655166a041410f8c070c3234ac437842f074a313a10fd207043d08b610f82db153a19540828b35043e34949038c070c0a186430e8d2b11de08b407e95990ee61c4c2348c4f010e1b0c39d87370a5e1bac68994b50b6a12da116c6191a561fdc6278087027202ec80b82d31742030c643421f99562a741168c070206087c3af8b34845b08b4655821f166a19542038535046908b610f8cab020a19542038b350dba08b411ac9d71741087e6828655020a087c54e97fd0f7a1b7a10fc655020a2cd454e97fd2b1a03f43478d2504622e84bfa8cab0e421c640cb879f1a2605a4ac68605035e1164a5a9215046a03b44f78fd0820b14e46828729180e10240e88b35153a34744ff962f174207544028619020a33b420f87b1190e0fb4b70886f10ea46c48d68845108255cca69955501fa040407f817f03021c4c3ba91e7046e313cbdc8087074a09a410e821f19961f541ff82ff07ce1ddc13882fd10c51ec659a8a9d0c320414676841f04ee313c04383a5085e21bc43a82d1108a0b5c11b87b11a4920166038cab02061d7e1d4875e8e532a7432a8b351a3a14e468287290c3e16945d093cb0b2e0ea49e38873101e1c8421086af247a0ffc0bf8ccb100705b40e445399a3a2a7432a8b350a72200c68e82db1a4a14a41698c870e1a58ca401cc0719561b7c7768825103251fc8038ba090030efc74445399a3a195454e82312b1a2e8407e80c50a72349459a80c524aa1fe440c81e08feb029477146738ce62c3a3f8c38f1cf11e7622b94b4895f181c257446f88de10b2116c4d70a6a1e7428183110e92566202ec22d00b9002611680088f9708b43e547ef845a22623f6c22d11a51fae116886a8fcf08b446847d5845a1f523e7c22d0f9d1f8e07e817f28051f5e20086ae8fa34ecc0d347cdab2a524c90a47b38f7a3d8a054c0a913091ec6361826c8f3f14bc3cf47a79a5a205a3d1c0892e951e8604488548f3f022436088008f3b170c959479b909a21023c0cd5d01ea1e3c9f04771a86648d49b0476f8eda422a393c3ff0d5d1c2e91192148cab348c54e876f166a1954682870b0e4d1c5e26e96b08e17341459a840b0c221c2c38b8c868e1759443858d1c8e031844380476f8caa34145d085fd081618441f790dd248d195632a8d228eaf1db484b46f58c221bd23aacb910f0d1bee2e090828def5a640e14655953a1bdc32a8d250df61ca69038caa8df714c420a85f92ff1195659a86fb0b76332c3b685c10ca91bee37d82e1190d1c863398cec8df72cd437b85bb07ee184454e841d2a422e8431296970b82426cb4980b28def348c60386f71a0a2cd454e86fb0e421c9e49a8d248e431c8416b8c868e4334142048613166a1c5eb70832d10ed1c2e29389388df71bec54e4709952226b2380c40b02991bee3088c071a0a32ac7358dd30dbe0fbc1f691b11742321c4619651061a347237bcd23166a1bdc1698a9d0dee301c16d86fb05b6184c6928c870a62313c38087fd11923772380d52b2b3a02ec8fa8d1c8df70b4c3098a9d174234941438c868df316b4a9046f7966a2a74603861119563bb48d881528deb16bca9046df980e32acaf88d248da31df45f346c9a9b6092c03b94128d77182cbcd892e8d5f181c76281ed008e08162108205015a4eda1e2d4b70de20334acd83c52c1a5bda351c16d1bf51a5620591ab29351a3e302932c8d13251ca27467f880e490a33cc3eb09dd19ce3c580968cdf105cb708877115e5fea277c5ad25b50d36301841722120d348864447904a2434aaa95730eea05fc30544458b2e12b2116c4ef0c2208b42fe8447088a073c2d686428cdb02ec37593a08caf189408d934c8bcb1024b2045a5880e58ba2adc0b1004d08b611684ee822718240ea84d70c423a0c28185f50226045c2a280268aab107431186571ba908263118195041113f677182e32059131623f8442895b5444acf444381b603ac013422d8b5a08b2220c7b70f721dd438984fc82cb09cc0b2431182420c421e0c623021e080c2f28d50868f05cc0d7422d898a280c1a383c109de1844116898b0bf21692116c4410886188c20e822d1baa48f40b080110aaa47d46e48dd90cda373a1e0c4ef0c220d1c4ee8945095a27e42fd83c0895b1844304855b09590f061d483c0895b110422384ac845b188c22084431baa1074c0280ad247a08b4025906b0b02419a1d8c3eb0ece0ec4215466d896a48d232bc0112479179606981948baf5a540d745a5888e11140e886130c850f1e2a2819902e2503a1a3c34712ce17e41a389670c22111c22283c7098a258c1a38967129654a4a9689568acb3514087c115021e009a100c423023e08022aac441088e11142fc8644895b17e425685548a9f0454a9243c783a2) (q (ReplayFast.packedGroup 6 0x48c420a8bcc9233015c2fc80052a52246429689232d4a1c4c2d6892b916a48c2491c5ad12f12466bd5908e80af00142fc89191246149c64b805717d9248e48c80050b5a248a48cc5f92f560014a94908f0a4e246466a403b85de24ac2d680050bf25eac01d86272c8a37d4a9682cb14ed24aebd58005124b423c2988d08924718c446191b117ea374c64e48918a4a247a3f4c7132ead0d1e2648045099d00161a3803b000a37dc6fa82cb11211c161fe91ce868f001416b8a9a8043016c0924005868e00842cb80050bf2189c2e388ad0fd23a0a010c3470b2e00142fc8021115a1c143f4d52901fa1fa2448c3470b2e00142fc8890923706cc23e93968dd3117c34586e890d7173c70c431587de58b42fe831510ed1c268d68e9886030654a744005800a0fbc2059241000a17f43194005800a21acbfd88c300760c0416b870916e10c063139645235a0c043e38df5059617e42d697c6911b5a941638e8290d75fec4678879118646b401d80050bf216b4435430186022e9a435d7a90eea10bc1c1952d2cb62e2a384c8c32362374c5a64301925a2dc2047c5ad0da501963088b36807700ec032808f06025a943928e8301fa189c2fc876d0f8642d446885ad2a1e21aca27408f8c4e1f0c0474301800a22343b680050c4e1f0c18088d10e1233ea180c6270f861db42d683010ece42d2180c5f906022dfa384c52d23050c564578632811f54a41d9832320c901963b697ab216a4a0cbd5876d000a023c85a82830e12120c23990810b5a426c032817711120c547eb47098e12423a047c005011e223644688c52ff5023ebd5876d011e234485a47098a5a1c2467d490782ee36a47eb408f8bf254a4047470997f61c245cb48f3a0ee4214244849720d2011476a48f1a36246b4477c8412c4a534a46cc5af15810186236929908d6018482886991f6e0b3c858488d903228dcb828a74879f2a3484741f783ee0f3c2448e54879f41ec2518ed283ef419c83684971da1016e0ec96e2807700143138177007636a43e38fd6807723bc2398483000a05dc313855d11e6165c3e388f11fae42041a1952900ca222444691ff079e00ec770805b2692236474180fd211e17e40fb8531181500ee24184c3098e41d4852908f0076149c6c248d98c4e23bc47987c7000a0a0c24181771fae11cc840806511120c54ba640658aba11ac236869d00ca236218ad21b0aa20c5483a942f207d240e2d78ac891e7189c3e3886c91df189c2e3800502ee189c3e2909b11de3f5a478c3b3064658e2477c5ab04f923ae72b8045019d236e46d8c1291d34a0c83048e7943a287a472c3a92b75238e3098e9491b7182407784d70a0d1a8e45486a286470c8c469486b919e21e45ea840710d610b246ac8d123150c8e19188d491b300542c1901491ab0ea41ce8af891a70c8c58483a3196523463b38cbe919b0e5c6144005800a00862d686270f863852002c021000a07548d386270f865e8445696450e0a0b2c15f4705af4222b49bd85ad0c2218b452388c3235a46c4382877508e655cca69886982fe21a2456c5ad112354b454040058b5a189c3e18e1508e600141a347e98c2218b446191b11082291a002cee5000a0d1e31387c310d9001631387c30042001415fc76d068d001607e8597004217e415f889101d2036424186270f8610042ae800503da1fa42ed85d92da92246010817f115a23423f4c70511022332002c011042a420480a806900e63b8482886a1252a240c44890650fd20ca4002903e857f0afc3b686270f8600841a3d28321690afe20081e9004217e42cb80fd057e176c2ec8347119a1dd42ca817f11a307dc52348cd8c2218b44619477082e38dc520434782e20d1a460c2ff07011c1671b97d914c51bf638286fd030508d611a8350917f38443184707ac2a1c1a45ec15f2ced22e620588b5882a5f4a456c0d9115922c62ed8545225d22b60748194914f14b4bce48a38bba02e243fd3d510fd023e0478b070b7654b465b489fa60612b243fc58d0b2a165c3ba8e3690634dfc2ca46338b5a513a202c3eb0809113606c883080430084226887f0bf25a5420b86130c4e16b4a87862d253e48c486580fd11861dd4389817f273a4c0c319487f8bf2188420b86130c4e226c2d6862d253e432c461877502fe55c49818594889b008420b862710fe5a542d685f9253e48c4865953f0eea1c4c0bf80fd273a4c0c23f847310da027c226487f8bf2105c8d386270b5a226c43f929f2462432ca9f88c30eea1c4c0bf80fd0c424e74981957090d31c4c9ce46338c42184cab886330bb6151423f8868913710042ed8545057e07b40748178804300845fa85ad0bf2513c4678879278e2b2a44cc07f0165008601088990e2e54a431383b30f8656cc5834899804254a4313830b07661f0c832839b070a2c52010d529234e1c5c31387c307661db4010408f8bf20fac2058611011e2cbc44ac39b0b5e1b4a047c3eb011d221e1ec9697120922063118423236a48f40cc811e90ff1844186862d0b5e2c5a436c5ad213521ae1f58be090d3009c06c82be8e2f0f1cb4a81e7035e067c0ca89050e2d175e1e385d68043336c30888692946008465d48698ece4b8237cc6110df1215ea51922f2fcd21560209816909b16b42da8b30908757eca5a483f8b6220f63b387aa8903005c24041d383a6) (ReplayFast.packedGroup 6 0x43fa371d5290bad1b36a968cd48d575efc5c046a1832a48f22c5c3ed24c1159631183c70aca0374069810f032a080a2b2c623078e1a7c2b28195021e162a34fc3ff02e607a2346c5bb0ceb184436645d78046175c33a868d018e22d42fd830d253a484c46487130ffa04f407e869f0f46588c491469f8efa2c22346c5d719aa215c58b467595ca31a463885bb29f9175e01190fb0bae0c3446191ad1272528c57145d792722b9a2c7c58f2f1e175a338c02305d9163e2fd858e8baf24e4576458f92722cba2c5d1b507b2228c6a844338b8e12b2126d2c304990f76981858e8047001416980228703291c513955f1501008e00282e10045089ea6d822686df02347c743698e26588a1a9c5eb10610afe91894d3082a28f2080c43d12b101ee20c8e8e8047258c011800507f201ec1258419087e0da41d6889b120d01ee4b18023000a0fe431385f90b5a296484d85c700f6106421f83ad057d01ee4b1908f004604044b183532d4a4b04852807b0e6a40fc14f90ac86d3092c310931506d20d9c2ca436d882a1c642dd97ce86a754b4080852514f50b262fd8890844f4decb5a896e84431c6471e4101aa5a29fa05cd3d50dc6145a03ec69f06a5008e00282d3004500d6795901f03623fc2011c03500465a9474188a101fa11cc00282e112ce02e403f961d01da11640218505021613242cb88bf0a6201f462a40b9806a008cb528e83114211cc00282e112ce25dc2cb80b9211e14c462a8ee120ca096c82840b985c20a0c2198f9d1dc2256c84790810bf20a7415280ed0a621a8481f8449215a098c56d8bb90cea5f946b7403592ce189c2e3886c8047001408080b9014a11cc034802312ce0fe404e972d2f3e010420e9529087e0ed401a84c72d124c843528220806b001408080b900d20274bcf841d12ce0fe4b96843f2a520ed4185826105c200d2110c7892e2a56f201ad0a5207e19c401a41319dc2097c82840b9820203f4002896701724d1c098979f05c237d477090510442096c2249065052a4f242198ee8844324cc4aa4131800a0b8405c86d508e6120c080934712ce0fe4141841d2a52098c21f83b500520c2c114905121021124110903e81730404002896705c20fe405c82272d9a37d477095ed0261089e080800512ce0b841fc8283083a54a4131843f29b600a41da822913920f3c8528f9d207e120c23988bb21764202098c0fd1bee3b84852895504be099c828906529b60b246a440b9800a259c08081310c420b844b883cf017211cc266942f139104c6b5d95290bae0ed2080c00505c2008c4b3851708e60f3a011c023000a0b8428880fd25824b0c080807f014a235cbcf80452a5213242cb85f912ba22fa080c96702021334233804b12b5040600282e112ce0f3a05cc933211d018608080ff0fa900b605c802d0551008e00282e125863f740308023053a03cc98382268047001417092c31fba008c20e84190866092c098432188e61652098c00505c2259c83283cf1f6e42948288f6308e6097409988688047001417092c312ce0fe4011843f1bea3edc7b191b7046604c40218ee08047001417092c31fba4c3401183f90552264400282279baa089a030c00505c24b0c7ee86212c22018420c824b07020a741134061800a1884b0881d505c24b0c7ee930d0046259c1fc8061053a089c1258e9f1a920dcc21b876b1f5d089e00282e112ce40fc1e7807b08e624cc434406183aa0b849618fdd07f20184154815f07ce0c84113824b262a0dbc1b6897886434facc02422783aa057c1f3930d2586089c17f832112123eba113c233008608d448c406185c21a32011c29505320a5c13d800505c2259cb5b802306164b0c3958fdd0d5624bc85680350cd6429201ac2830aba3d8c81f83cf006a120c2398227210220bc92e806087030014170896723e60d441e74023852a09ec00282e112ce4b0c3958fdd08fa1aac4ab8023207e01ec4a94023852e09e41ec83dd000a0b844b383f900460e040d1819b03d20f3cb498027009e1332011c621052a0a5c00282e112ce0fe41da858b004624cc4b5458b8b22162c97988b0804702541a0802290d317e4434497984964e749df9307258650e2434c6110c5e230c8d891ad128a2a5cab994d30eea21a24bbc4cf09961a049334973a85e57a24b8d315114201cc96b46d78c9e1b5a4b7d37b2ca608224b5c5f91836087c5dd4969872e0e8c60e4967800a0b844b1c6270f7d257ea03968a827718c4a8c813a92bb14c4293952d19cd1b8e37196b686a311cc9a142638c4248f40cc81ae84ab16442a1890880a35b14028825d2cc5014681a82552091008e011805104ba098c861423586a208d4783825f21ed014602890e892b73b845638f6292b3421482b825d208906b60d68eb51d9e070476b49579baa00124a9c93312a50946325825092ab17e44a2841711c5254ebd18945043e306a41bc1d9106d253e2fd8b2e84974814a6d948d049653acb2a494b8b562bc24a4d4932419251e2c09342928b2eac48f8bb892875b9cbcf8178923317e44998919183524ee2f89689000124de2988527194d24d60af83f9052a50fa499c5310a4e312a48cc91f18a90c2617a81672e8d015e255849f1e1500ee0cc8308800b0014545803b05ae5eac00280570bf22464847852d0c2216b431688c3235a33ecb52871329a6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1430992451256255c29384172ae655540a6817f0eea149c31387c310d21a34b6b90db070642524acc41f2525053652f814d14ed255e313892b0f86423a4aad30300c5254e51480cd147524e651980c716c524ae16d80048c6717ec31949039256240c00285fb05aa24ce308840b029a2f2a495c9030a3e2fd2481c6130bf60094458c8c30c4e227e8d695550eea534c38991b12ae605fc42080fd113e018a3a0c6110e81226616a80048e8317ec3a047d58c2617ec0124741aad6240c316469d85ba0012346c3b920ca19d64bf839f25b1147e16c800486bb1bc4a4143538e260474b1141f98c2607e21a5d56917c10bce20694d8859f14942938a6a857f06241cb8d98855f566c06682f2843f0fd47c741f98b5e3a4200fc4152ecd001600f8ca90bf2007c59785bb003e0014bbc8c032a5254b46744005803e001454c413b9bba231440c976e820306843054005803e32a42fc8415000a4bfc49c801f020230043668ac2820324e400f8101165a24b448f89130da620ac45781f8820324e400f84150d9a348200fc101003e149c5368101003e149c28f85fb144e2a4c2398621082a16ec2eb97d90d1a54b43898775148e04ec5404101803e149449c8cb11272007c292851f0bf6001420a92ff020107e6309841303f607e431680fd02fe24ca09dc93b2c465a2495781d703420d4a080cd1916761f54605401f803e040409d821f018e2bdc65886f1196217ec2dd97e72a3623144fe80fd113a1c4c27984d32b3d087e080895314d904ee080895300463172080c00512a6007c01185fb0c22247c550821f1816188c64585fb0c5e23243fe80c71161007e00f81010b762bda080c9530046007c5368c5d018e2bdc1ae8c1a803f16b484180050c421cb44a980230aba189c2cb801f083a04ec1fd96112b96171c981923d2a5217742418583211e5a2483b80150e8a1d04167869d08d642148438101111e19aca21413b804604ec31888c90ffa231440c85fb2fb21dd415f82af2a165f1a15fc1a126f6182c07e95b116d20d2c63342af8bf654b4637413b8c62231440c80230bf6289cbec87750cea2a040d0860b0276566c51b413b945a369452e401f803e00141fd862112a6008c31385c72606423c57595cb2c124abcc028741128602a426180b2803f165c0028953004617ec07b801f043e24ac20a97d924261dd438982bf055e0e047b1889902750e060638b3e855f0abc1259044857f188430581a30b024b5a00fc9530c62231440c88c3235a46c400280230bf64ad415f806310820abc1c08413262a3e7400f49539272189c3df908e929711cc031493985ca0012499c5972c9d23662db88d8803f230c00f931500c524ae5658be11b4a2d32491c73d12331bc4576490d8de231ba45ec6270b5e2c9a45dc5bb129522d616f889080c746b48d886212a1a55ccaaa85eb00c522c609e88ad81fa5842418c831018a031c5b0483194b628ba1e0c415157500161e0800510622cba453c3ed190506660cc8aae80cb16cc032429187520a42002c4df00090936986824c86130fcc18448a3875625a2197c32f1179226e2cc8dfe88ab16d422a4437883210da3c6c2650f1921b6208886c9123008c082426180d209822f1c5ed0bc50d5e206835690ff102473e45798c3615e2436c18d1339215e30e935290630ea4bbb97fa8da72c842958b2c8d9b1c642eb4689880e10245e84005800a0f042dd85fb0d1100162fd80050a3e1b343698af1158216b441846d38bf61b341e086d30b5a184431688cf10f2586c55b46d388161b8a366c5fb000a149c28f83c10d9a289c59484730816188408d96230a2a21fc38984dd032a48c404d85970e8e133a366c0050a4a149c512811b26f62c4c87c83c0829b0fb40a645b98bfa0fbc369443387360fac36943c190ae0f043668c9717da2c5c67a85b908265e24313953f219603f40bf85d72fb21c4c3ba84328d9b001442b86cc888b184c4868825118a5554a699573108218b43ba871302fe03f422246cd8a3e33ea1e0c00510ae229c1e08b17150a33d42dc978902364dec36643c1800a215c45397890a3e2a0c08d937b12450666311811b1c860d446a8819901ba0f02434c5271515215e67f978910ae18442d6862d11862fd43b5c4170ed5215e00285272f12215c08d95291159215e2d6978926f6588c389892a9063105431397d9246254fc865871301fa05fc3ba889f0a2d1f562dd868c8ed711cc31091b1235a07ec0fc80fd02fe588c9ea87132ce21652371c5ad0d1b54fc918836981fa0da22ebc5bb24611016496832d865a244a002c005080a24e457b4405800a3272032c45308a9001600289390bf21844313862f118646c4032841311c607e407e817f0f86484c94e8713055e1dd49ce931521fd01962028bf4800b17e42eb8405000a101c309862f118646c40fc817f2efe03f431386212aea019443f87130eea227a002cac30bf6184448f862f1592233c43c850f000a2ae22ebc4050c222c5c55f86210bf61054909862f11c61c4c46180fd2c46001c7729570800b0b8c00244058bae101401186e32f425b5cbbe4405880a24e42eb44058bf2175c08d937b162a184431788cf10f25df420283ef160e159455a45d7993a5e243b595290bae29dc3468a1e8ed75e24313811b26f61f0c20a92130e263eec28b9205055e) (ReplayFast.packedGroup 6 0x169455a41d383a62bb45138607018e101c287886f10e2493c8d6889d2cf20414a9485bd162a2ca42ff877d0a46114c3db85d109e1074e5768a270f622b2a0c9c86f0a1d041e59c8107163e2bb457b8b2f080e143ca5b886f156a2f7472191ad27962c54b3c877d0ae62cd2083cb39165e041c58f8aed15ee2b2c583840907da186421694b710de2ad48d6860707fe59e43dc95a11d8a2cd4389817302e2034ca818026820f0c2c58f8aed15ee250456592e703a20e7472886192e5e0d6c1c281d3125256bc43f8b3510de21cc17c81070e3a1c6c3b587db03262ca4403883f0d7e1fb2453c0cd178e566a1c2c38505ea0d6a44fc5190a2e137423b8214855f0fd415745cd81ee17347b148998c064432434d42f055120ee8a5917109423c92400d0471b963a4a01cc03912fd1cbe8898f8909d24482168c76d2151050659c82d1028117362e680c7018a2a922e6ca13019a28621a6d2c121490b465978b3b05a20d343868aed123217345138529210d173659d82d915ee1c6455990a7156a4b0c80b8f79087a3f740a492e315b90d3659d8b2f05be289c2e68acb0462563455a80fd069a481c57b92550fee1fe4427881910025b6a2e6ca272be20b4c57b434d817603148d28ab485a30b445138b3b069a2cba218c0c524aa10c485f434d8a52423a168c2df16762cbc386891921590a3e1db960e82830d3459d8b2f163e2ce42e6883b02822b2c35784012e850506513852908160b445768919018e5b84438887510921ff43ee828f0282248c1328adc85a3289caf88af7083e09dc56e961b10de21d48d891ad05a221143ee95732aaa534c11b817f0eea520c397877b074e0414136909f01162ca22e6cb2f290a1c3448c85cc90772c5458f886915965d0c2578af72d7e20ea434cb15291e20ee437935715b917363e090ac869b0d3459d8b2f163e2ad459c840b07de58bc51394b715da20ec56594652a522bdc2e68b349077186434a82d515ed173630a8694869b2cbc1a68b1f144e436455a434d869a2cec58f8ab516722c5420583ef28ca173457b434d965e2b2c1a68417163e289cb178ab4869b2b2c58a8b3b163e2ad430c83ef069a1a540668af705aa2bb2416c18d03162f92413c69f021d172e49b8a668b8b16ec1d485c48b47168c30884110f0a16dc2e5929e904717f40cc456f8bf215bc1ae86d3000a34743ea88c3235a34844969207195115be1ae86d30c22001441185cb2f16348468e818b0b7e168cb0f882723621c4c38c91f7118632a42b7863108d214c428b811d2f41208e411819906ba300a411c00506ba3472369c5f90da516dea35818d0b6d1b4e411835d000a1b4c68e482386ba001468e87d5118646b4b3c8cff05b632a210fc3ab010e087a322ca7b018631aa271c4e909c61912270c81709c2206a404c11b1c864eec28b95372b4201e410a4803831a1e148e844e1915613823f9c11b277513860e784e08fd72f7466d47e98a1e321a3eac60f1c191f4e1d6827e8f9f00143a0c62710751cee0b4816d16f11ce614a83d08df70edc802451f8fa61faa1aec35d000a16ec212851e8da7168c3bd8e368d3b0fac3804633918e1f6c2d1877b0746520228fc6270a3d18a695d972302f1149e3a780a886bb0d7429345b78f0a5292293c005020a16dc29385a30c4e1bea2dbc5fb000a04142d18199148e18442fd862d118646b4903967914d90d762db85fb000a18441ae86d30d3a1ce4292873b0b4618a446191ad125a51ac319473b905a149430885fb0c4e24b448988af12da18a239cccf329ae340a371c90f23ee474234ec6110bf61a7429286e30b4606643148be32d22230a371cbef1046335a369c35d0b6e00145ee86110bf61a7429286d30b46066431488c3119246b43ee892d179a0b545e086f129062eba369c5250c2217ecab5891f119232643ee82d518e61bc4404469d97e60664681435d8b6e4bfc1ae466f8f9e1fca1aec0050cde0b64308956b11921f7429285fb123e0b7c34e8199177a0d744a2469d8a4a17ec39d466f800a17ec6928199181518ce9038c908b6f189c00282e50b76147e3e18e9a89e71e2c0334199882e394a02ec77b2fb100162fc805d079e147c58b800500462b9c1f68a21081610b443791ad0c22491cbc785970a5a110459040058d3a17e428f805d079e2c5c2058005161a1df4a96839129464a742db9603122a21e427986510331001628f805d000a0f3c58b975505aa2b0c3378ae68a3f147c369805d004618ca369c51f00ba2264319c8a70b1f17e4380451f879e017467f43cf879e017459744f380ba2b0c27986d2879f0014903805d1806147c49585bb079e2a342fc84f2879f24ac31888c32362018c1e7957308e610f4052858e89e7105c371413d8712200a02ec005240e04f402e8aca829b409c576413d8c2617ec313889f1186358202ec14d00ba1f543a0405d89e6149c46487dd0ffa231444e85fb0c6604f431980051206008c46487fd108a1f74463880f0fb622c4279852705560172319c9030046053446487fd116213cc2938bc92b3a2ee202ed7cb00ba2ea2279c8b111921f740a689030046291451d85250de2520c51c413d818e1bc4279813d0e72134c3f443cf92960f3a2c7d057036e3b520a6c6331206008c0a6892b148e149c2c78bf4829b233c43c88c3235a46c448180230bf6)) (q (ReplayFast.packedGroup 6 0x109431387c300be1f3a08ac2e3084a189c3e1805f000a1b4c08a8ab50b8216b45ee88090f160edc3a3918d22561e648c4405f822256d402f41518ade00145978ab516762cd429283ef02a1045659790f315d9043e08a810f01ae1b7a0a8c60f0cfd00b607383fd084a046c31284d7269a1dcc35682e30c1a1944961930d0e5614142ef827b21ca5014382816126b611dc01683b72c0102ae55a8565166a2f747218b1509e205fc15a405f8c4a046c20384d70a321c4c10640338bfa101c139850f21ca21bc438884f02a2206496a910d015600cc02f41c18bfa184491895af1d320704af0420d885a1c24437405f85660adc106805e82a3073c0a88862833f067c64782ed033e29b2135c26b10ed0bb60cf82ed0a11163e2d0893c8a1314245b8842504ba0414a788af68a13208462e419f833e1424448889b119e21e421783a9160d14260cf842525d2163c58342ed8046041430785f90a1218b417688c28a131684082450782fe52b2262c5f908535f741ccd71b11850bb68d6893e833f067c1cc425d800a544c1e38005035e0bb47b9874304b9067e21286270f86067c3a04399884a189c20387c30732008c3a043998c2216b413342b5a8d6518493e426b915e226a133d5b50bf2491a0f3c5fd2471067e00283c72a2600140e1819f03cd0976304862309ae06bc9d084c50a2908f61fd97648143028417287bf14e502866838ccf073a08f469383eb0142097416a91a7195e2e94930886f235a2ce4a4d85c92e7d097612e920704ba028404983eb195e4984437884f235a21c4644825d047a349c5d281cf01a2007cb2f80fd0efd09761f580a11812102421488711032099cb82825d1749099e1f58c09081210a443791ad047a349c0508c8904ce0394304826b195e314c10e87c529a61c4c26b811d241a145c284933120621ccc874426ba9aa349a133c3eb1812102458d842884bb1824a2f425b8c121f8a089c609022508f66678d0705c6322417192e7047a0b740508c53195e0e6410e8273212a21c44248b390126141c5d285f72e7908f66838c5305c64b9c16e80a1073242544378871236246b44248c89195e302410e82730a0e176447741fb847a0acc348826a8143314c12d80a105be3222050cccf04b6028416a8c888143028400d89031a0e09745ee840b07d642544378d27195e07ec678425d9a4e341c60490fd195d096e05082830e1a5d0412e82d904b6333c14197410e1a08743df90ea84b73dd47778a7328aa10f412d425d85065d04386801b0f8a240c89b83af04ba43ac10e8cce84bb5164a2a8f751ff6463c79d81b104be40941b391068143314c17180a128aa1d4412e82e504ce333cbba90d28143314c1728267014205241718f7504ba333cbba90d31ece1d3c15a8d1e84cf341c1cc8cce84bb0b941dc40a185ba0b9417180a118a63bbc3e1876d2ebe465487682651e79028613382e505c6097496992dd0f860282149c057126d028605087530526345a12ec2e50f860972149c6bf0999099e16e82e30e860a4c1338073a62a093c039851684cf0b8ca62874f04bb0164629425b9282096c12e82671de9096e881825b1e65015e4a680571075253624c84a5094e3c3a4a2d0931db606fc7e74941a25a3c0c12f90f483733f2c7de81b91d69124e792915f09263c6249bcf0d1e45240e49b8903187101e603c81a6926f0e7c1d28cbc92575d7c89d492982aa4a3a491d3151dc5200e40194611d9921a6a1780a88cdf1a246cb4109ab1e21a202fc05f0cde042248fc8710a1d200e30a88029233540c0e943498c060d22481c39b184922c68e191b929a921fe1d58e6890c30eac361912c90bb0eb417f963d0d9e5544352892e907b16d441e403787561b0c01b483f8b520d52403c17f1222391442897088fdb1c6436197728fc7044c73247b183121dae1cb8f468cdb16a4426460d823618943064651823618949d0860da69a09343b94509a5a653142844507adf619b4145420981fa4862089c0e509ae044c28341f589ba08220bec57102fa07d21aac77b28e259e215ad03109d64332158c117004d080e1fa8ccc83f7217442791ad0e32526c11c82b10c1a0ad41e480fd06aa05fc10140cb83a2032a0f2c60303c9032e1f7840b0ca221c46c3861907de180c20586512c8221fc6d7886f0196053c8d8800903f51afe288814a8d4305149dd427984f25262108c53f0b3a158a107c20f0422218a1e0c4170781174623992af207517361fa80cd0c3233322b9ce4302363c249dd93dd26850ef629a86070c3e4c74721811b17ba0f346a881ed01ba034c0aa81952d861d2428b43918b7a13221acc391297e245443c891110a2243c430877d24c20efc1de96db0fc60d620a0c17103cd041e31186a08037050408382e1003513c658a87851669006e0838b39003605021c2cb2901162b7200dc7bd070a2b9c1728a2128fe2abc07b801a870b1ef4172947f0b990d6e3bd8b34820f050408382d7165e2c7c59c810706b62bdc1c2840b144e2b2c56e83a72c5e2ad420086af076e2c54b26960e870b2bdc5138add020625321adc14105c6041e59c8141020e2cbc58f8aed06b6102ca5b8ab486b7102c16e835b290e0414303840b2dc221d43fe8a2715ba468481d8b2886b738ec48a41d387fe56840b8822f03dd041e59c8107165e2bdc58f81d3144e) (q (ReplayFast.packedGroup 6 0x46b4ab988412aaa05fc07e8775029a2c7c3068db109b2085412485f92a5a2c52019c5bb0b8e557c09d80330b8d04ee2e3814d027617e46d881712a26105c18581e7219654fc94f817f01fa1dd426c802719b6092620f8249118104ee2e38613029a04ea2e3c5f9029a18c44998bf4829b053418582db03cd0ace2fc8198829b18c42e3856f129e1be4bee88cf10f22b2c159814d163d0ace2e3856f129e18c437c97dd118646c456595ab162a0bfc18581e7083e0aca37cc56f000a2cd2339c6710ce51bde07d94968deb047474146df9c56131c02845c78c4e171c369c5c10b5a258c84d45c78616079c313888d0b8e16b43df909a8d9b06dc90840218c42135c01041c18816070235fd70311891ab682388011b9636ac6d346918922459a33fc0432f2119c62ae84f283c70fd42fe81e28cab0bfc1fb92171c891946b648b54868f0d1cb0e46318616481c0f345a3842a07a203dc3f700f50eee58b835d8bf610a20f3c1e7041a040218ac86f2b4d096e9a291b10775079e0f3831504b60b94082431583ce22d4080825b062a0b246924315805a04040f3825b062a0d721b2d4b902090c562eb85a30bfa184c3188365166618b4bf288c3062a33aa318c5fd0c4e213411045a388260414a5c8b9f16ca2ac4139955f0e3224b45c388072c3d0d76602835d05922ff21aecc050b5a0414a5c85a3168d096e1ae825a8b73135c31093971cf611f4277c19127410d762e2800484b7079c080802d06ba0b9412d435d805a2b2c0168101000a16ec01183f7148e2f2c3089521169a07542fc87112fb238f45f587750e26106417f892f1ee624ecb36425b8bf216b41108c0a83cf16e412d81e7005a18c4328835d158a17ec08284ef05c62ba2277c3ed09dd19462dc8d048c6316e412d8d1c8baf15bc59545b9800a096e2eb825b03ce040431886510826184c5d085ad0b720e9c62746518c26189c42685f90c5a233c43c96510fd118c62eb8d048c5709cca61404d8c12013407289488c1b17e4ada92da8baf096c2e2c6210c2617e46b0826791e2230a12dc1e7020200b460382670b5a096a133c2e31121096e12d8bf50c22101c133425b8b5a171412d804d0f5a24ec37f81b28b8b135c310860907fe0754313964503de17d473d87c30a861c8c84d81b303221e742e345938ade2b1209dcc79163e04ec5ca425b87fe096a284c7191f7d141e2b78b1883cf04042c9802d0a0e14242eb85ad082617e430981e70b8a2ad22ebcd090b5a04045ca85a38bfa08822c9c02d0202141c28485a3080e164c3af8b4a8b9717e411045a3805a04045f985938bf214962d682208a1314943098509022215bc5958b33163255ac46788792c362b5a2aac62129c91496603850982220012283c671020913c66dc97dc879f16ac296862a859f0b3c2e543bb9186226a0e1c53122810406647802d038604021ccd7bd041254fa0e1caf703862f5218ac41905fe0ace1d694568387184caaf8c9508320bfc1d6945702a5067e3c98e44820300b464e8af717aa00ce3098834805b00cc97f802c806700cc0168c8f020215bc57b41018c4e067c32a8af70b4632540808b710bfa37b421488c5077658c2080c1010385067e1fb8023033e29b45b88af70dea3172016c033005a3272019c2b325fe00cc0168cbe85db03140618c6085670acc448820d8bf2083215bc4150d990ace01982b314ea0adc57086f915510ade2dd8611056b2dfca908c66856700cc583802d006632fc2b7827b8c4a0fec43d83112c210976326828081671dec40240ab89e60412019c02d006602cc97f80ab0ade04445ca40b3806600b40594235872e5b02059c0b3163e02cc5ca823500460972059c3f7016609ec1e7819f156909ee20e8105082a1844a43890f23ee1894283923c82a3067c1e740b3883a15bc0a8827b0dee02ca080c41d075a5a74a9240b3846a28dc2dd84150ade040405985f900fe48c4389966b01fa22fa11ac235020909ee2b783f70c4e09ecb5d819f0b5a17041d681050f165d3a13dc627046a195451b85bb082a15bc13d8101882a184429684d70bf248c431697d90e26230c3ba9689235a0404a348b8284f7188c2b786270c62230c8d68e990e264e5c9819178846b10541cc85f90fa905462b7815104f628dc2dd82350c6109ee46191ad125a2e9a11ac531174d067e30494150aaa07ba0a8d1a705d500ce019802d02a215bc0cf4151806600b40a8819fa5fe2c7a0a8c033082a17f432b87130bad01764569254806700cc08285a10bfa0172019c02d004600cc2d685fd2fb254b43ba8c79020231ba019c5fd0c2216b43169521118a2064bb78a26805b00cc0168c8e822b1c4c32b4033805a067c019811502a100ce01685fd006600142b78b01041b168402e4151998e0d74583411581262dfa019c407006600b40cf811b0c4a4d3438983ef0bfa0704918805f8b322c02019c62307de0774203802d033e04bc21281f30c4e046c3b98e832a524d34bd287130066319c07382e30f8a183496185050b2643941d78d15266208d2016c19f005a0454002856f15e6183c3bd805f127d0456088831516e100b6016819e80bf243c8fb94af1c8500b608a802d0bf2017c2b780aa80bf07740a8402d80be469c0168ab5022a017c20380e702361894306934d27421c4c2fb85d6805b017c203802c80bf) (ReplayFast.packedGroup 6 0x35d44378877235a22bc3dc87132d4a0f3c594419381fe00b458f83eb04d635d20a6c0ff012600b40978005020a105472883ba812703fc0498a26820322a46fd40ff829a064c0808abb0c2203fcab48b4081ff05340c9861101fe2aec08087e308822f320c9c193029a079c0e18b4d124e2f820e1c193029a03fc0f38be10fc6105430885f903862fd20c9cacb029b064c0808613029a55a407f8193029a17e420b825b0c260b241048b6d0b5e0e62104c1010fc6070c64e414d832603fc0a68aa702020c44362970515e619e445d414d82021f8c0a68aee832703fc0c982090566079c10785630592184c15b826719950ade2fe83f32a6a059c35f8819088a4372107c563041d0ace2fe81e70b26083c15984451032505c15b8cd0841f17f459a820f160d0ace2fe873b05660adc66442b38bfa0fcc2d786be8413064c07f82090592158c55a861304ce2e82104c193156a17e415b8ba683870fac44a41938c26104c07f81c303ce08240c982b30592594431088f110de143c6e68c66856703fc2b182c903ce594497385f9112a332a0c9c1c30412158c1648b352ca2188457688f1032508262b187e30566341430982670591070e3f1861303ce070c1a5839d06da08242028cd08413104c30982c907d60e6cad782092ef50db626a836d1991135630984418736396a1cec6131676141c583434b8fc60acc1b68d0885671f8c58f41c383860acc1a583eb160d0d2e2fc839c83871574313896d0566172c58e414d87d6135207fc14d01fe2f520a6c1e7029a03fc3088b4d06962b2a0a6c0ff029a083408285ad0bf218240e1841503aa48c43898524829b10540a64271a34e15ba07fc1c309e2110413884df0e5a03fc082861315ee099e6ee862104cd09c613884f08a4b135c310893b2ea616e2278c441082e13c42e28a9c89e317e47298a26888317e400284f102090b3e9b580668387070c60582cf038617e44908bd4859f18440e18a45147a526c48988af1bba2852110c82b1226521a0e1c441038632c207fc4170c2607442fc85990a7e4a7ca9f92310c861e0c07f82208387110429282cf0386224408285310c2617e431788c5103217ec5b886130202105c2fc899f193a0fec30485310c5e230c909871311c603f426b8621129653ec000805b0fa917ee0809535050e2b7a0e1c1c30a4911062fc84410a4904b60ed812c88835de42cb8dd31056244caf891b11186104c30988bd113637742208b328a4b29b42fc852515410b3e402879f059e00142fd9141194517ee00285fb02091e7e00281030f3e57c4a3c877b1a3520160028a9d100a0b3c8a048058bf2104c002842915390c462cc86c48227044c72e40eb81d60c4236dc4090db5200609d8b068fd3477c00a47e3a9720b22019c03314351f5622181ee88b71dec22d470984e62f1a0f8d2dd28b207c2346d5cf2d0919e64a588168ce301ac0d3424984921c22306d2dd28b207aa2ebc11d228507e666d81f9163d163e2ec81ee8ac7158c2eb860d02760b2433894b90b1e0bec5eb46718ac6175c306813b17c2208c5bf460d8592175c30646338eda170446a435587460d52307c60f0c6637722ebc563247e0b242eb94b905f64bfc5a645d78616158c31387c30d19168617d8bf48ac70b9409d8b071ca22c7a1e0c7490cad0d765ee86708127024c16443318ac62ad2164c35d05b2175c16485d707820014278877b0b420cc4a3c846901fa005447b85168bf717ec27845d785ca0d761e0856f082e0d7409d80050ade175c57f8e511655175e09d80050ade19e42eb8b008cf317ec33c83c08baf17ec27883c08a0f0fac34a435d962e0d7428343c18bae0b643ea856f158617ec0028ac5078210a22ebc7d50ade04ec55e8abf000a394456242c9800a15bc5798b330592175a3eac0050ade2f7433947cfa0124292158c0d5056109260978248879f17e41e74507800a141a084d43302111e661d1883c8eff0fdc42e475f87ea229a2dbc6150b6d175e00285d68c571034315415187f605422aac6152959015e2cb8056822f045c2aa4741929e006a13cc1011919079e18581e681ab035413c47338de2449238fc07724511b161f9871e8b5714c42d586c48e57277c00a471f8bf205bc35f47119686247451f470992722e12362c08b0d8a12c235fc6130d7e18b2382d52d16e51be6251826511c113562d685f909a91b6e2038bd489ab102437c439d8b424b6a110c6db0e3e1354476420fae1e11120f1d70f1189000e7d28003026a3b2a0a7ce510209023e1ce808e8193184c2fe862d0442002646191b12ae6231440c85fd07ea078cbe280c9029e46c40e88417041e002237cc61324591aae1f58611081648b2322c6ab19a918c65ba8a6f2a46317a306d6190059158eb828819118a16b443585628b8f1df43d445938bfa104c21444d987da4b6a004d573001221021c0c38121822f12165c4770da909de90195e68493031432240338066008c18581e70c4e0924b2282770596189c2e085ad1bb509de019867111210926019830b05a6079a09dc0330616079c16b803307fa0c2c0f382770c4e1efc169813b112259143388df512b104ee019830b05aa079a019c0330ade18c400285ad0275053600284c50b2500ce2d68032827717e4565841706b64a7a019c0330bf218c418581e71596184c31688c32362)))) (q (q (ReplayFast.packedGroup 6 0x1274838400d800a341c9e581411a0a14fc0068597000a341c121820519b6050468285b7163d090e30f86071aa24d847628121079a090a006c005028234146839207193a4f2c2cb8607001a002c10c8cbf11a20d5458f4141800a341c30f860703aa40ec0a092b309ae00042bc830f2a020f3443d81ae8283001467f8d072a52336c303903b19f6187c3b884530c7618f458f83970f821df41de8a8b0a46096c044910b229e3c2c1d985832dda1a7c0a095a084b7001458f8d0708021abc66d8397234e33fc30381ed0b7a1c5c67d923507665d42106c0051a0e1814a1784510c0e2e5467f848308be1184a1990090c96002c022825b18f203347cd8eab0952083212dc2d5049e3b9c61e4249916e2c7c107c18b0aa908368a494331f2508263d687af030507e61f78fa083e307c45a780c716ad07c606180c5181d078e097824883871434a0e41c18c0e56820ccc7132939028600280a0822b1c3467f811519f6114c83741538ece2f820a8d09721421e5c00a40578526015c0a8883b093a454a0a8c4a928450536002876d125504f63b38c26827700143b6975f0f8642d208cc59b19f504566848c790de233fa080d7fd0e1903fe00287588193102ca7940b5800a0dc2049c0050169023ea01923d079a572a02fc38b0ba500ce0028e4c804b1d742a44023800a341a004c4ff11f223ec8d6885907861eda002c13b004a008c16480050ac6023c2eb8cca800b008c00292ff0012001404980230592023c65f83ef022a0702004c0050046023c012835d02322c02002c08f00662f7c004805f0126008c164808f000a0094313811d0dea18840bb8bd911b21dcc0b4852b26063fb202fc093011e009401182d5177e0fd45ed86591bd900ce00485af0066024c2fe80090332008c097808f004a332416a8c630b760322004c08f160a2af4011808f012617f430882c9025e009415582d515c20024064862f0a562bf437a805e812700140478b7e8067105c01181510591008e3088023011e00140198b070b760ad2019c08f14e9008e07f86110126008c04785af0b3222445828033050e2b82011c093011e001409e814d020205dc3138711177e295401185c0829b04f40028177012617f4308862d1186023c0cc8891029a54846318a550c4e25520a6c08f004a0aac0048a5c827b024c308808f004a2c1401982871eba2b841698afa8127023c00280930b5e2aa2049c08f000a2df40498005011e17e4012813d16865d54382413d800a023c2fc8a310a62008c308862f1192225c46288191186252c031863108d216ac5a84093811e001455486110bf228c45be85310c5e230c8d88b790b7e04045a1408f8b5a1844049808f027a0b64012413d8c2217e4355862d000a0824555408f8bf2184431688c510325c1400285f90c2218b4463880f118a20640a68a3702da113c04740938bfa078c316408f96be00160a9800501261f8c047813b0bf204f4974870082a7024c3f1808f027632fa049c101011e04ec5f08093000a15bc01282fb02a5024e04780050ade04ec04991a717c2070c63341e789ae4ada0e1c5f90b5e1362049c1c3011e001409d8cd1197e2f84298844b0126332a0e1c08f027629d2047c08f000a18442204153820a00b60ea87250059024e308800502a61884002856f09ae18244a58063000211fc02d8538811f16b42fc80050ade18240ea84d703860004047860f06ca18842fa853d0c22024a0e1c08f000a15bc012860f111a0d9209ec2710009023e00286110b5e05b46ee88c7101e023c545844f1879023e01280050ade023c2b185d71a09023e04786270f8a2492047c1c3027a001401281e703e218440128a770b5e023c6ee41e7838607e45fa41c3827a04ec01281e7038507c608c8d0483cf189c3e385ad03ce046431941e7aeaa2a720e1cbf5000a04ec2b785ad0c4e1f1c20b863302a317e41cc413d8c1e0012047c8c7101e5cc409e400582a200142058611011e04bc57696e110de21dc8d688af294e1ee41868713165e35ec2968b2909ae5a24082855d06b50016002802505b62c7a0a8c02505ae001600288011676102c308808f0bf2267a002c80102a22c7c1fd80050c1204ec31387bf15da07c4bac8adc82a3469c002c0050c4e1b4a080d207004903fe16b8024811f289c09d8b070fc618442fc8b1f07d6102c047402d8c423dcc09481e6804b03fc01681010c2255a40a8802516e1054607f81010ade09ec012802d0bf21a7464e4101804a2bda049c16d1bba04044624025812616ec012809301fe15bc13d85f90c4a054409784150c2200b43169231118a1c4c40c934d2a6a03f426281052d4a2e5c2968089117d009604981c30c2203fc01685f9004a082646288cf103221e4a9a8dcd1729070e04986111bba184420a88c3235a1ee438980ff012615bc3128151025e075c0e1934d024e079c106810483cf4e5c30484d71276016c23e85f50886150c27741c3918646b407f802d0126233c43c8dcd125a34220c9c3a3107d0546049856f0c2203fc016815104f64bfc2fc955d146d0546049856f082a184407f81510cae1c4c1968e9882a3024c20a861101fe00b42d68a8b0bf210ca049c09301fe0cc4016414dae0a2ad2049c093025e03fc0a68151020a105413d8741085105360a680ff012604bc20a8611005a064c0828b1f07d6) (q (ReplayFast.packedGroup 6 0x75c0ec81a502f617cc07e815b02fa0984034809d008a48042e8870d020d05f66e28d311b821b346d6415b83aa075c0528dc51a6236b40db8a1715aa2a8c55b8acd0a5e056a0bdc1d715b633446198bb907121c3a083c1d71bc655f4aed81051ada041a06cc0d9076a02942f985e90bc205ecab2924e82f716bc6e240d9876a03620adc0c30f35041e616817d176503be69a90c51a71036669a94551a71004e1f0815f066d0046008823125fe0cc2008c01300223754118812b0ae5004e118801305c203fa009c41d002237541318013008200fcc024013802208c400980d907f604bc6ea841d02420aac311923d087a0e2c48582eb2eca03a63a88ee281b30044a9483b52d75004e118809280234bfc08395bf2a6e00440bd83fb04f618948e9801303d10046083841d07f6004492980e90b1e48f2008d2ff234e006c90381070462004436495bf2a6e03642cc85932c260d5206cc3fb01b2055400986110b1d036611880d93009004620e8f4307f6107408380ef03aa04340088071282a056c2ef82a082f7041c97f841d07f6494c43d9413045a48f2077c1ef01de1764b4b4107883a3d0c0cb819d2516065c0ce8539003608c40839805089a4bec0bd41bda0ba3b6c0de8fce82f717040d683ad0c25041e0ce81970a72006c1188121042a184a077c1e903de48840bd4013883a5844009923c81b303bc06c841d01d2041c00d80930c27170433685bb0ead184620e96990899183e22285fd87520e8c23885fb012614c22fdc3a9001917e63e28ee11c2e40fa1aec39907760d6c1ae840903c917de36792671925175e36a8537214916ae3e485ab20a1174e02088d68b971274aa045c583ba5ca2002c0052bdd006e002801a858b001416245bf800a254229bc0050a6d0c5e00283168b770014baf45b9800a5d022d8c0052d9516be00296b88b5b0014ae945ab800a58a22d0c0052b89166e00290d48b33001453e4593800a29a22bcc00518b515d60028af48ae70014657456f800a349a2b1c0051a3d14ce0028ba48a630014544452d800a27c2295c005152914960028b888a3f001465a451b800a3392286c00519b1141e0028cf089ff001469144f1800a2fe2277c00517fd138e0028bf089c3001467c44d9800a319226ac005198913160028b0288e3001465e444f800a333a225c005162111160028b38888300145924433800a31b2214c005191110160028c80879f001463a43cb800a2b621e1c00518490eee0028bb6873b00146184399800a30e21c5c00518a50dc60028b9a86db00145bd4365800a28d21aec00516b50d6e0028c4886ab001452b4351800a310a1a5c0050a650cc60028a9e865b00146524311800a2dba187c00519590c360028c9a859300145d142b7800a33ba15ac00518110ace0028d16855f00146854293800a2a3a143c00518f909c61fa8de484d71b5c8f442678c3211c20a8c7e902a109265ca80c519fd06661dc897f028725d47e14119a2460964878411582d22e72056cfc91f9a123c7e340659dc206c47eb404d815a050cb93400d800a341c58f800d19f6013468487c100ca52145ca8169022a2fd47378fd7033233fa08ac0051a0e0194a428b95163e05a40068cfb022a202c1248c3c822b0134684861900ca46b416a949b19390196002800d19f6341c08c8d05009a342436087c10c3634a43e78114809b04646828b1f001a33ec0268b9500ca2fd4a948e4305c6336c0bf97c30ed501960028d07001a33ec0268b95039e2c7c4ec8619082e557c16e8c9d05c631e4be1976f04e6205c40d881f079646c48d68d2d115655cc3dc87b719fe0abc03281810e3a1c6c3bb86f30a3d096e30d8e430236251c31e42058c3e15cc6ce41198aba081408c42438ef61eea106c72d0f8106662908453246a41a208cc20d048634140068119033108360bf82431a0a390c5fa818b163d0666002800d19f601345ca8d070c3a090ca50863b19fe08342b984532292406c7848005163e05a45fa8d070c3a341496281a71b42367c0ae81990a3633fa124c3ab1ce9090e0028d070c7e00140068cfb1a0e186ca508cff0c76090c2d8820d0e9e1d24350896084870014683861b001a33eca508cff1a1214842ba41fd8b7a186ca50400d800a341c00681fd207505060b481991f9100360a08d05001a14fc2cb8b1f0b6e1faa006c00d1a0906660b486010b3e14fc30b81d109c2138c0f0400d800a00346848d0704862fd412489132cbe534c0cc8c9c8487001458f800d1a12341ca328c9d0e32200c3f5400d848607f4682800d17ea2f743f98cdb0e26200c58f400d800a090c0fe8d051a0e18742ee94b1193a00345ca8413163e05a412d41fd800a176c68383510b7a374497680fd023605fc3ba81fd17e9096e2fb86170316167c6c98d8f0f2a3662121c0051a0e40ec92782059a0a165c58f853f0b6e336c5ee85a0801b00146838607001a40ec0a0cbf5040a3412026c0051a0e521463c81410c0e120c0268cff08c2114c1218d09249e53042e18b1f27f21d2461e95030d8e02340518f0e809b120c0a0804c84871cb429086f10e1a45320a0c1411a0a00345fa820585f62c7a0a0c0051a0e181c30d863b000a341c0a08173038105060028d070b7a2c7c65f88d10eda05b40028d070c0e3f4c67d804f0082011c0a08f1308a6483467f4141a116) (ReplayFast.packedGroup 6 0x12f4261908120ea0356274859a814f029c16f835c814f037c06a801b012a001417182df290a029c1db81e50b7a07e45d7955f185107e636a83a9085e415c82d886f10e246c440c86510a42159cb2b8c3283cb1e2c0cac0150ef61f82053c2df05c6001406f80d505aa59340ca801b0756029c1db85c30dbe06fe14e829f10d1029e2de86d5076e014414e829f014d06560028195037e0b7c1db82d52c9a01440ca800505be037c06a82d52c9a0edc0a481bf03ca130c92d80a883cb014492d921d015106fe26393f8832b0b7c1db82d52c9a38ac00280df05aa593416f83b7032a035414e829f015106560ca942f1dc5037e07180df05aa593416f857507965ab422540df81be0e2c071c2df05c6191a06fc2d52c9a039c00282df01be038a0cac4c127f1038e071839305aa59348d3809505be06541478310832b104c01183931b2d038e16a964d234e039c04a800505be037c2d884130a1a365c29240dfaffa4854aca83b7053e38ac02884c327f1035604a80050b2e0b7c00d80b301aa037c071851b19aa52142de8b8519ba0fbc1b740e3812a035406f82d504960b7c00d80b301c60a3c19640e3800a025406a80df05aa092c16f801b01660b8ca4285bd076e1b540718bed0cde2d12071c01b0166062480294732cf5037e00d82df186a2ecc1ad8c2d290a17045ab40d585be006c0598095035203542b1948501be338c5c281f917c9037e04a82df0036038c0d480de81c720b40c48bfc81bf006c05986fa81ab006c04a82d505be30d464b8cd517da062411c964d200502ce05983a507263352059cc35071e30b204ac2df05aa0b8c00280d50b5652140ca8e4317ba494c06f801b01c60a740a4931d079a0f5ca6383b701660cdc3e0809481c7046c5ee85970296163c03f871301c60c6c1f783a91f1d065629b85aa81bf046c31280e70ee64d340a5806f097a4f7206ac1bf09be006c98e840317ba390c06a82e305be0edc2d59485075216b405d80df032a1e2c0f2845b0f8244f219bc3a9076e03ec19b81428b5b0b7c1718bdd09be006c0df83a9076e390c08d8005029648cc3e0872e8b570b7c5ee835d876e0b8c2d89638837f2f7472180d505be06fc06f819501671e2c0594337876e0cda0dfc1bf06b9163e08d8e430296145c25e92fc837f14dc16a8bdd02360b8c16f87c5037e052a29bc2e305be163a1aec11b1c862f7400282e305aa0b7c929814b25fa12f428b930f01650c6e66a880319f907a62048baa800b16b400240e39732200c5c2400581c60b8c16a82df000a2f74adc85aa837f56e418683992d461432002c38b05be008c0718149028e02840df844505aa00141d28d970a6506fe1fe80d528be07a410a806f2685038e07181b980364acc22240e38b5a06fc0dc80e305c60b7c18d83290daa17e41c5431b8daa17f43e4853722690ac619f82ff076d06fe0da81ad03720ff416f81bf02be0a7414a82290636052c15881d926ea0f9a0dfc0e305c606fc31f85d6837f0ff407182e305be000436a83b7271e1f244e482ff06c64acc927833f0dd2178472c8057054202a461f41b985be0284a4281b881c70b7c07180a1290a4acc00d81b982ee0ee40d641b5837206d40d881bf201506d676b81b51d81038e1fe82e305aa0b7c2d687c90c1e038c0a585ef1dc2426c832835d1fae06fc222435d865211241c540e385be183c17187c90176039c0718297053a41943e483b717ba0d742248df52c8a3522308c3fd0552396419f45efa62a5f6c26745ad8c7e138e17182df0f81104e2d6830d0826138a151c2a30e0d02ce05980148bbb1774a04402b8056531a1ddcb9307762e7a2f4c64b1a8d17061f787b087770eec59d45b78222006a1ddc3bb0b5f0bec605459f8812088611097ba8b3305b466843bb8b3e1dec13d83bb02fe33cc2108f7f0add164e2a28178876316d40b68767073610241f586192e5e53e46cc887110e60ec44098779030e21643ed803106321e6433d86f884cf099ca43420585664bfc39687c104b608122c7c7c104b7096c31f43bb8a7e16da1cec70d0f8a16e4856435988220d621aac3a9237d09ee30a86e3294d099ea308554849b16f4133422d8ae608b416d80fe846300543bd8104845b15cc16c8330823f075c15e9675023d07be715922925c506de9e4871f1c55067626b861d25de093428c417d8c0a210caca417b9062030c5b54075ab9614e403a82ac82b7192c60c412d83ae04b2083c605296903be6ca8d31036236b206cce1302520b6416082d305b6036420d82c702b603bc0ec83df03ae069c963878a81df0f4c1ef9225020e03bc005819d07be0f4c077800b1a7258f436786d508ea55fa077d61d01dd041e0eb81d9034a05ec0db81072c3a05f2083c5f307a617a42f083df01fa5bc49278513096a4c14083415b81b20b6c16382c105b217cc0ec83d30bd20f7c2f781db03ae106c0ad9225034a165403a80272d125bc423e80a527d234e40dbc0a502f9056e16d82c705820b641ef81b7258e07bc2bf82c702b507be2f985e90bc25a2405286d51a7218ec0bd41b78b12056a0ced35d2dd5056e2f48d7681b30b1c16085f303b20f7c0eb841b01b2384c1bb837900e2069c2c4968681b30b4c16382c105b207640eb80d9034a05ec1da815a82f7075c1e583bb1c620e720adc2db05b20b0416382d301b2))) (q (ReplayFast.packedGroup 6 0x31fa113c43b0f8100eea2381a100760174156801b0c46145c9578513233a046c090812b0bba56dc15385d1061a160c9fc80a5044e340412581f7246a507c37487f512ea02b2125c2950fea1caa084d0571df6414a01dd51500ba0ab431192072a524c749db923d0ba20484153803b056e4abc9758109087a4fe4052824b03ee59ec62342b7a55e0174156931d276e188c91e8121054e00ec15b843d061b4bac02e42b780ba4c7421f87bd240e0baa153c6070ab2575201dc05d276e188c91e826301fa1744b4b931d2a52075c1f382ad0036157418692af25624bac2c187c10e5a00ec15b926520ae005482f905520a61a5c23588891116486c452834b09d2139c7a7905d01ee0134153874b050640ac9718e208077117cbc1864f00750ade3e082b700860c3a15bc7c1061e5a149d1831100fe006c472814d056d0c463e0875111d50c3e3a881f6861b54a41db4309a55e4baa17ac523011204547f08eb7090a01147ef42e38eda05dc6d492831fc90b7e291852f1a410ade09c87f910320ea41cb8644829b0ea41cb81e314ed00ee0d0803a80bb0174008860f05be0ee40a642a59ebe4a6c96f42798dfe246c0c8405d80ba14ca0efc5b50ece0e8c208877d046a532447d85c90d4501760ef805d06360b7c16982e1045a0c5c21e95290d9205dc13c84c50a3e0f0c1c985c484f309e42258387079509e60b388a31f85077ea94920705be077c26282790a3e11c4203854c83bf0fcc9038445004615cc0b382e280bb0c6c02e80c308510176214805d063604bc16f81df0e5a0c5c15b801b09aa03dc6a182a507460bce21e8f4e856f0c6c0ef84452a9e205c40e884f0ffa1e841598e8301fa04ac068857283bf111415b856f05be113cb0c83f502ce077c40e884b0ae609cc145821d07150ade2b1805d863604bc26f82f300ba03dc16482f509be006c18d831705be481ca9482b7086613642bc83890b4a3d3c21e83ce856f073c1fa959b102e0c2415b830f04e6519c668430995660f14116830c85eb0c6c02e82c909be04bc07b82f316d216fc16f836d07e2481ca948d630622149420682f529950b2606280c716d10176179805d2a520c2407e812b059200cc18d42c98636137c00d8623083a0cb4b2c82c8865b149421882b685930b2418884110efa0d22164c38905ea0b241f990bf06ae205a164c40d059252fc3be92ad1ec90c26179831b0c465844019405d85e654a418d82df06da0314311830905a6147c6688279297e24443fe805c86130b7c28f836d09be006c18d920708e216843f842f389be006c18d82df06120db417982d72a5209e428f841505c21fc423842f385be0bcca94851e85e70b7c1b684df00361364acd881910e2104417996ef08e10bce16f836d09be006c18d84d92b3620743fe8817109e0314097822d0f460f0c16282f306d218aa184c4df00360c6c16f853307e63a2440d885b2a52141c2dd830886370b7c050833085bf02d42b292ff025e0b7c08d937b081614cc283854d08890b8e30082e2829b1f0c0a642e39c9235d216fc00d0a610a9602a85310e5a00ca02ac0050e5a0152065d0fd019507a620381e8853f1b0c72f961a853344b488d84eb1f090a3e8118f3903623fe2119c1bf091e3cb20dfc0e7036e12942468f1c836f12a4253869081cf124c8af84ab092a458206fd0850e624272053c3b9014d03561d488cc814f19d44c04095a0764d6a03ec4c10da9001606f80d5000a006c073860527f9001606a807d05be0ee40538095000a0b8c16a81b7028e257c14792c30a2d06de0db807d01be521416f819902ee19d406a864b07720b544c096052cf506de03e80df290a0b7c0cc81770cea035432583b9000a0b8c16a86d5098e1a0c4c096051c55035603e82df0772037ca4280a7012a001417182d501aa1b5426084c70d9e55442de89170d4a006c1be819912ca06da06ac07d05be037ca4280a7012a001416a812f01aa0a6411984cd037d08ce16f807d01be0a6448b801b05aa001404a80a7290a035498a8675077205dc0cc89811dc616044b28232833305dc0cc429985be0b541718005012a029c06f948500fa035432383b90036117c33a85bd02ee119c4b2898081ab0ee40a4814712be0a3c97780d5008a130c231428f897a0dfc037837d014616044b240d5a42a006c33a83b9025e414c8209055019e3d3c06a9056837f05dc0fb827d1f8a3f3475a8fc7006260ec3499279111209948ff8fc11b0a471c0df4131a01e04c476d423988fe11dc2e141f9aa8e03ba098c1b11f9d038e80681b11f9901f627180e3014e0bfc1fe80df05c60b5414192eb2ffa03e42f081f9054a0a6414f82511cb218449658d4907ce4b44098801506c64eec83a903f202a414485a85d30cee01f477041f981be5ff417182d503f23484856908f0e621cd4bb641f981be5ff49758005215a423c27384eb20ea3d8c37484b5028a4d0a071c0e305c60b7c3e0906481c70b7c07185fb0035079661a84fb16ad038e07180de826350bc19f86871ce5037e06f80a701420bfc17182d505be1f2430796451bea41941c5813106c246dc150814b2fb617e2098c2df05c61f2406f80a1000a04bc2eb844920a204c4241829d053e08ac852908f1ec642b49cf84eb0b36420206fc00505c60b5416f812f0292051c4af87c90bae423c8288f630906) (q (ReplayFast.packedGroup 6 0x3382042c0cb0192004480b808500021cb40ea8a9317f65214386816b0b6e557c67082d9086e0eb43bf8c4702361b9406f887e82d71db44db90a8819704bc396801b188e1b5408d80a5010e3b62064c20d29810216125948500c200445498bfb2be20b4c650406199f6017e0648ca100be4764205842d10de46b40309555240e2fea030c0851a32032465087250566032c2058a9300be31fc8ec842d10de46b4a4381050c3621cc4078875108a21c444e91b113d21dd43bc877d0eee3384baa8bfb03a21864420957329a623c407e817f1a1e311cacf84ad23ce031c2ff83a709a6165c11b886716521504b15808702d6152c136806109ea19ac36c87ee8193032c2058a9300be4764216886f235a521c08291b11dda2fec064877d2a523382064c05f01962a4c8ec840b085a21bc8d88eed17f646b4a4381050f6a03240efc71300750326065840b1526017c63f91d9085a21bc8d69487020a46c47768bfb16520ea415980c90b92468c5cb93cb0afe005202fc0851a3207d4594805f17f6186441c81e280bf017c66183fd0566077c5cb86af0e2e073a0efc1df010a34641598605234e1c0c16b8b97239632846ba887110324e8405d963680bf017c1f581e3010a34645fd86191cd607d616b8ca080bf0fac20582b31652198c4378931172e12bc3eb8ca100be3382042c1f5010a1cb406582b3084a198417741f597f607d45cb8085056634b446d886f204e31fa0facbfb08160fbc216886f03ea021213dc2ef095e0bc20facd2d056502160ef8b9703c6343c159801b010a14a45fd81f519c2108439386af276e330c20080fd073631fc06387fe83eb467c43791ad240e52fc65041e381962a4a0efc0cb08162a4cb178d0e819704bc0f1827b056e07d40ef82d518f6032c1d38c0c85ab0b540f1827b07de077c30c8695056e001462b41f5856e078c10281f5056609ec1f7840b08dd0ade0f1827b078a343c15981e308165b84437827b040a34b44eb8ac084f709ec0f1872d0db909ee15994c1172d078e0f181df856609ec30d855d08162fec594952919c2275c5cb84bf0aca26dc0ef41e38c3209ec159812f16520adc303948523b20ea41d895af03c6330a15bc40b13ae2e5a13dc27b056e170c1598d1317f62ca41aa93cb23950ade62082fb15a908d61cb877d046a532447d85c92da5077e1cb85971a261df411a94c91202173c43c89d703be59245cb8cc30e2e4762153cffd1ffe1e447fc428583ae390c26b857d0b8509f60b0946d04f909ee689840b290e245443c961a84d728c41648b7684c70bb453842538702254c5214233836a006a113ca39149a2694527418183020e941cf847083030e641cd83c2810b1cb421287c10a5204bc00d83a9085e21d43ee86ef10de46b48d889e90c322104ab994a729a61c543bb81810ef21fbc030811b0daa02940428f38823f047c15e940524a507fea0f97c883eb00145e141e38e2624620e7c6530ef6337a0cfc2ff0832067a0dfc3f70fa5008e0978022836f004415a401f803e11120b7c2e50add02de05b83e6813f16a489440238592027c202401f803e05bc15a85070046017427f818d0f0a09ea00fc16f0ade0ad428381b7089e004429981cf05c210a416d8573003e217c436805d09fd06de17280b482df557c2834033802200ca0a6c421280a48f40cb888681cf039c0df81b704663c6a093cbad02de2cf2090c64f13890476a93936a82371b04a6f41158c0a135c358410998aa5fa462640cf80aa0ad2056c023019e13fc05682b508120422056c56f00aa02b2084d34523620c52067c05d056a008c1d2856f019e00cc19882d5073a008c21483ed0ade0e940568055056a35cc43791ad1f4213fc31084d7021204745f48518821315bc01180cfa1fa15ca056c0330661027e04f852b019a0d9204fc0c701860dc201dc517013e00ec210841d08060f3402e82ad0036188c08d81ff0ba2033c28985eb0b2a02b493280a5076e2602056c2ad255e07b408d801b02120ab400d92af03da048436b81270a46053408a80ac829b4abc3a892ea824f4f6c479412184d60b7c47941099516275c51b40cf80ba00ec04f8047009e01040ff800b083a108c311855d0a2617ac2ca82530241027e01d83d70212027c067410980ba188c28e84dd0cc9027e01d8421083a108c201805d055a006c311811b024e07fc0d785d10a8a027c2c685950b2e48d43ba814d078e0ecc191810903ea078c5378a6514f20faca7b805f11f107d66698cb903be1d9c2e794c883c73b3c0438c46829b188c01d81ff035e15142ca805d024e108c12985d1055a48d408d809f083a157495281219d860c243e0830f0ea21cb4090904320ee41f483d8ed320ce3d4c34d979482431cb4236888b111e229446f8121211241a48228ed5210a1a6412f93de82431cb4293834a807700ec131803b0c4607d428e40cf82420c040d7403b8076017415686232a524c7491e85d1255e4bac9588583044e1ef406783ff0ee21db41d9832320ae418482a9053090a26da067c59702fe0fa400d828507fa053406780f7002a3d543be81e2829b23944298a36819f0ff42cb817f07d2006c00a83b701ee5e0c06794f524ca102c2158f4f10e604dcb4d40cf81ee033c0a68f53090a3d42067c751019d0a1600d817707660c8c14282e305ea415a125cd0f0de2) (ReplayFast.packedGroup 6 0x2a641708a6128fe28dc06680f7056e3ab4046801a81873c942758eac81832594ae787d0817b40b44bd84392401000e00190308047024c5a4802281270b8401182e508520e2c1168445010e024c00882b5020602d4227821d07e258fc09c87df2c4d024e22285330186024a011c1b701820b8417280bd01ee008c16d81d1087a02d416485bb0eda059c7c383a109b1074606082e1004602f417280f7016a07420b3c2c9089e08740b341d1859216ec39041b781820e2a0bdd25307ee50120b3cf4b1dde51547ba8f4d1eb2097c75040c185c2008c05e82c90f7a0b841728fb8817b006c172947f016a08b416d80bd020603040b380870715059e00881390176601442a89431d61030611696d90fed02f6a3f81b68047087c00d817b05c20b94202835b0a5a09cc04384150046004427781d102063bb405a88251052135442497490ffa2114428839f043a0fc414682f705f204e40fd826f04d24b5433580c1017a08ec17e4023880a008c1b8809387ea024c0b3821d0e1209c20bdc2db045a05eca3f8b6a82f707740bd421fa9da0d4c00d859705c2320c10f8c4c86a751fc5ce417b85c20b9407b82db02f61ecc11640cf81a202347c740ad88e60e42050c5bd014a0adc3a88ed880c71bc41b7401f856e1ea200cc7a72d8d001e0678425015a00642b180cf084a007c0508005000e0da41b64007819e0e1c00c82b50a1e21bc8d891ad00365eec27f8621108255ccaaa94d300c603f40bf87750e26001c1ee40cf800a006406785b90e1a028400f800d00360e2c1d6856f0efe2182067c12f05ca0a4a00fc353019e007a1a9c0c7070204bc149838101be001400c85b90ade0e1c20485630a0e0e2c1c6955310de21d445987dd0ae21b0ca4184ff0e6e0d4c11b4387800a10a21c0c005045a0b942b78055056a10a428388b1071500660508445003204441c040ad85ba02b21c0c00d088a001421485332d92206448f4019800a10a411682e5297215bc29980550c0205a415a97ad0032205a1bfc65d2b6d0dbe11b811b0e790db60068573085243cc29942fd8e360bf21b4c4210a9e074c2ec923d236a065c0a2882686cb38aca3192e286c3046c550435d86ba0c5c19b908286bb41ac15c906886af039484243558c7e1d249a74351856e046c5dc414f873254a40a740918906024202fc4b100bd0d2e259805e8693128402f43438946017a19bc49f00bd022e045805e865b148c02f43238a5e017a18dc49d00bd0c5e24d805e8107020c02f4315894e017a188c5a700bd0c3e24b805e861b125402f43018922017a17ac48f00bd0bbe246805e85db122c02f42e98912017a16fc48700bd0b56242805e858b12ac02f42bf8952017a15cc4a500bd0ade363805e833f0eb40cf417b825e05ea14fc3a7053d0926124829284f3188413c42b389361cfa157c3ff0b4500c601885ca84cf102c133425b84b60172149c00d1515004e1ea801285170e941cd838f1839063e3039361008223fa072c49900bd02b622280ad0715037e174800505dd03462d9805e812b01c42ea40898112017a03ac28b0e5a03441a1901700360394008860703aa4acc2cb8075207604140d4878b28d6243c8fb8acb0f0a18640c78dbb2bba045203ac4d72566469c80b80e528da011c30383fb03aa000408a81590b8614e4a80807502525d1496180952969034600d80d101be2c52068d01700360394303903b020a4acc2cb828b234e00443bd86150c3a006c29f8acb15da5f7c487891123ee21442b684690ee60ab407e80d1058e2bda145d47f167505ee0bd82c918b109ae320809484c7098c135416f9f0205bc7598f40850f01ac47a93c1034d09f60d6801a801f003c00b80a284db16d47e5424b8d6a1aa4078405780ae134402f4025a6fe070c01242378a42017a11ac2fb175d07de1d581f6840b105cbb541f7875230ea0fac68724e1024e049844e83c710244eb41cf8ef62a7206ac0d507560e9c1ca8b0881ab0354568416f826a04cc751416b91ca239a046c08d00bd039e26780e700bd03c626680c983ee017a04bc6ad00bd0186229805e80130e8c2d4877b0c2a002202fc05f00c10216208823480bf032415980972fea10740eb808500be2e5c594976f18fe0b841698d19188e046c36a82050756416c0529577236e2722064c16b0565025e5948097010a017c5cb80052ede31fa04bcbfb1526021402f8b9716525b1c1df976f18fe0b4c65082e129ba3462024c15f00920a7407881db015e10da042c085165205bc40c8cc301922fea042c2b3010a025c31f408585662ca4bfa817f1036203c02f8b97010a54a4670839702d25be2042c81711660acc3de80852fea05fc2aa409785665fd42e195290b06025c670416f85660c2c0b5c05f04fa05dc3b689b71fa5031e396801e810b04141028d1080bf031c030808500be037e00092b30b86032e30d841907f621eca36860903aa135c08a805b2a02164c29c83ad2d39031e030801117f63384207805f00c202140e7861b2942165ca3681610c320afc594408580be0184a5c829306a2110404380a501260b1430491a70c1a3b2c10e828680bf018402f947f010a346202fc05f09c208b402f84e1002213c4042856f055e032c14982c502060b841a88287043a031c1f8827305160ae442340cb80be13840b78085810a0aca064d55f088e))))) (q (q (q (ReplayFast.packedGroup 6 0x60e7ed80b986ba02e20aece4526fa24ba060c0c102ba41b416a907a82bb0c5c17a906682b7001c05a401f81a2007a09ac007066102162da8084825b05dc7f940c1a0ee41a4174908480b3111400d97fd003204143de805916761dec0609479003603f4acc871325de11a43028a2715ba1b0c1938fbf064604d437594b50b3a12da060d7f51595016600c805901fe0cc202cc0750036181430e924f025a016490382d90182565490a93fd0e52056c8ba928704124d3406c84f680b304b400d86052ffa493c03a8b3b166a006430a80592b1a05f437589ef02b60ab4bda84b5242a02ec55a8aed04062bda02cc6050182565402c819d055a5b9c03c412d80360b4c302924f0032060c2e18605249e0744038812d022a05740f781af034d060e00c801b05a60fe430297fd249e01d43d687af00020744038843d03f61bf43ce818283f7057c1ed83e10036192c23a9785055a0ce447b92f71fba05dc1bc82412eb63b8c56741ef8c0a11642a49215296a193c32e8dfc83a318743028773033a12d4a5a40c9814a03220dbc28307e24ba20bdc2d7040222048e9416782ba5a320a1c177028505961dc867520ad05060928115055a151c0e2411780c23b42084d05520ae0c0476740dd866e3b42064c6d50191035e76982df1da1034e842834320d102f615b8ed8817341b41ab9090806f048413b401980324bfc01b82e5000a02e405e80d31776305462681090b99034e17280bd01a610f400c82d901ae4b0400d86c30756416a06bc0bd01a6037421e801b0756417a05ec0070c0a037497f803705ca0b6400280bd1776305430c816501fa493c26b959925de06744bd80592586012ca1840bd800e1814069843d05ca0b6400280bd00b2035a05ec00701a610f417282d9000a05140a484d72b324bbc05e92c1124502e600380d3087a006497f803705ca0b6400280b90c0a52e45af8b69169a09cc30c86c32376142407e86eb09ae566497793a1017a4b0498a8d8a8173006497f803705ca001c00280b917762d7c626810929aa186430391eb121e08dc8fb903b0036083c62740b980324bfc01b800501722da45a687ed173902e617280d3000e10f421a843b05b207547628607036e05140a48e2b262a187405c40dd80321c6401b40d782ce001a069c019006e1c6400380d3006e00640028c1529822d7c55997fd1899034e00c90b10d860b64172834c80330b940028c8b05ca00646908007006e0b64002827318aa4bfc60580d7086a10f40a0801b022e05240bd8ba701ba06dc06981d10bee119c49184cc83a30eac36a82b7011a3c02069c2e5000e00dc00c92ff1816035c21a8d2118aa006c08b800505b209cc21e814902f62e9c0db80d328da050421d864d25860a04bdc8517106e4c5411782cb1dc506de069800728da075416c8005047a3de412e832e82f70774be0875f043607ba08bd017174e033408b414185ca001c00c92ff1816035c62a8d21028a405c5d380cd0036045e1d582f281af001c172801918aa53045d383f500360eac06b41019e6a45f4180916c81af0bec0678f691a49006697f817b020210f4003860505ca0b64002861d09ae00645998adb2076045c36a80010282016c06b80588033001c00282e5191606dc00c8c0a836f52e41728ba680330fd400c417b85ca2cec17285ae82035ff400340e1a7764baa01bc2e505b232c40038101087a0b9416c800525fe306c62e8bd5082e038457b83ab006e16d465581fd0b7a1c343998ca881c30b64003810118361b0c21e82e5000a1b540bd8237195218140a084d725865d1402c80e112f505ee16c92ff17aa001462e8c1b087a0b94193871302821c3465486f122f5059e17292b3055a50f40a0c00705b20014acc8147055a135c98a80bd1dc5040608182e5000e0b64002810118ba32c497f8bd518361b0c0a08cab0c3616f469486d519521bc48c74141882e32c460d803715ed04061728007000a0402081c63f000d0166ba293a080470b9416d82e100460cc43de810300b21c4c0a0958d01fa3da45368a61153a185420a92d510a22444121414185ca008c198810302ce006c0bd85bd02822a720bdc2e5004653b4198414185f6291a02cc2e500460cc43de863f05ca040c01183310f7a01643a984bb061101660b382e500460cc43de810305b60164343846702824cb495784b50c7d0506005861d25ae5e7c25a885680b31d34172802306621ef40a080590c7d0506172802306620b6c957851701e24cb4b41405985ca008c19881030b7a1d340b387bd28fe0b8423a80592b1a5fd437080f92a9a49bc3c3814102f605dc6d482a682f710740eb83f7280a5fac18e97932d850506a62817b299d0166172802306621ef430e8305020612f416d931505ca008c19885bd153a1d340b3801b0f7a51fc17096e72f3e05d4a678a4700b228ac0a08a5282cf040c172802306621874a3f87bd05c20b6c347935909ae059c3a182ad1cf612d490a41678c0a05f4a5a84b525dd040e172802306621ef4bfe82e500460cc4a3f82e101ee040c3a68a59036e2a6400d808d014a059c0e88f0b09d63c420e8c4e909da3c9a0b3c01b011a02940b38ea909ce3a920dbd0090205059e052801b011a3aba081c2e50046296417082e500460cc4a3f80f7146e2a6453080cd02063f6c15b80611f19040e17280230662) (ReplayFast.packedGroup 6 0x52a018c007299a097c007825b0482006461b8de916b1003e003861b001e528400780070c3600c425f82dd048200ac00c8005025e02f412f82932b6a07a4213887110325b245af40bd817a003c003861b006212fc16e824100560064002812f04e60a4cada86db084e365c437894b169902f60078031017a040c3a88182817b003c003863f0062001c007861b00321d4431d810f077203841db405585620ee2018c031001f097c05f800f041a001c2de82410056006400280c30222070c0fb95b500aa2d2c20480bc8187001c2de8001001e044c05f820d048205dc2cc801907723f0a05fc23d001d00a613b8f0722420c0415f9117266e44d2007c25f000a003c014870c8107080c05f8ed1062e3b62014c00f04fa001c2de80190e9e09ba007c02904fa001c30d80190106003c303863d01861d4413883b88187003c003861b0c0e065c31e40bf857e034a05ecd97174d003e0078029010602a405d80070b7a0904107842f10e2206444c8b5f011a045a041c00f00520524054400f84fa083400385bd0c3609040158019000a348416e83b707720384041807f0292003c31e8cff0ea21a2464195b5084e079443a82b7108a3d6418f909c8107001c13e8019076e16f41dc80e101064fe4a554083800e090413e8019077200a407881d30b7a079404680bc8053083400385bd048200648048fdb283e118422f800b0c961dc40148d2105ba093c4e481e48053001c2de845f2b1e09f4142941f246a0c2c3b8864b0cd2118401494331fb640241068241000a0a640619031036a023404181b1044a20bc90d88dd01c61e347ca80bf22f5038e2cb81af017e3d242c08f90817f082c1448b69017e058c3e540c3800e16f412080c3057e0bd407185811d4213ac09840e39d4e13ac78f40c3800e16f412080e301850a6600385bd05310a9e75e82f51d710a667e48fcd057e3ad2142c019077109f610680070b7a090413e90091fb65e0c91a846108be563ca19800b0c961a2c1538299056a3bf4763830f05090ad615f8ea309d63c0a153c2411a420b7412784fd184205b43b38fe484fb083400385bd000a0a9c690827d0292415c8298f4f062e0b5482d905519061d3486b979684fb001c2de827c851b0ad4146831b062e3c02153c0070b7a0a9c13e42b5a2163bf41a1911a84fb3b3c13e9056854f052482b905309d23d3a146cef9057e443a142c581222909f618d905284ef3c1c889831b2241038e84280e30602160483d427387560902138c0f103a711fc0e9400f800e0524007818e841b001c2de811b04be1cb436a8019041a44d4137c3b707720384a55426980c2452a0fbcb5d102a2ee20e1cc7718762e4c0fb83f5019d03be07781c281a741b418d80d283a7181c0e9425f803204bc149825d8752090212dc20f048200ac002859f17962eec1f68fac828b001c30e81c126f2051444f4243875256d48df4241803600640038647047b135c003861d2ffa1d3c3a49595028a146211dc019000e08be31f87512929087e10f82d506023c5a10fcf210636451a10dc77b290e51bc3d241b78ece2dfa0a3c0570c92039a0a1ccf3121a33a205bc0b70be9043e13e923500ad026e30e93430a2e1d2431e4031800e0064a4a402b97ba00640068019240e22e40158031003603546cb4055874a033a018c0070c3e34a400c92070782037a015c007000a00ac5b483bd000a00ac04d8b68805700ac003861f00620004a508605050900c602a80190062026c10f83ba8137001c0cb85348063001c1de8bdd240e2dc45af8031074e162c43987db00562e2c3be801f003500c600c8b948057001c30f920703ae0064002822f0062051c0a4809b2806081c8da8ec507ae0f641ed842101f600ac1db80d52dd63dd40db810f0036050c10d8f69047a2e5210dc75100a1043e00381472806052430f8d2929421d3c9198504806308bc003861f00aa0064002812f047634a40fe87510e9e043c1db80d50f16086c5af845b223e42ac782913300620994888902d21a1086e003861f2942086c25a97f0847708bc00383bd000e006411d85bd00362d7c5ca83ed074a08f68df8ba0847708bc003863f0e923e2a117c019000e01542af83bb0f8214d2116c30f1da9086e11680072f023974088821b040d08b600394031efe051432d421f84b6065e00c87c0821f187c21093b7247a065c087420d8032083210dc14709ca03c2107c0190019080e0698ed4840305a40b68b4283f705a45bf41b59fb63b520d7d17322c65f3480e40c381863cca0d3d189057e45e20a8d0091fcd0396072915722f20c6c79840e581ca454418a8f1681cb03941a48f2a8173056c30280e1017218dc05281ef034d02e60ad8605003602e4804815081bb3b6406e8ed68173056c05c842503f502e60ad8605003606d405c81af0c6e080490f923528663f6c4a280d119fe420c2758f568403034483541af836a06bc0ad40b982b618141d69783017106d60ad8451036a02e605c807a83a3008c36a40b98c6e1ef436a80b8836b056c302806119fd0386070815b0032181400d863f03a208040a8c45f246a3f6cbc1868b036a0dac0a8420181c2056c00c81fb8c7e02e40e8c7510f8103860ad863703a2423c0f78317028e429499580e083df423c18d8ee083a3056c31b81af8c0a069e83a908f20123f6c85282bf1dc1)) (q (ReplayFast.packedGroup 6 0x1e43bf806d0999033e090960a806f030c03a901728da031c09780d7020a033c075818b006e215402392bb1d8100de1fd80110d760bfc1d6803681d7030c303924f03aa00441fd812f018e030c80b946d0c0e035c06780eb075a10f43b6885502a63cf2075c4190046539c31a80cd0d760bfc01b40cf81ae00440d4812f020a030c03a946d202e011c06380db0f16033c31a80e301d603ce3bd8ec881d74b94b0e84bd0ee5038e0c6818b17d5033e061812f00460bac20d8607019e52f2070c78b201a09640ca40dba99a030a06bc0c30c0e40ea063c0c300ea181c044903b018d033e21e92ea818f031c3c5812f0461031e0448087202e51b40238607025e0fec00881d5083253342de8105018e10fc31a80cd05fe1aec09092031ef20ce2066c04702f218a495d815902ae0ddc71383730bea485c15086e70ac1031e1d6876d027a4aec5dd818b202100ce30d901728da011c30381d50bea00cc2c940c3804603fa05ec45f01e102ee11b8099154102de0ec8026816b15fc07840b38f16073c00a4093953228dc0668a6080f704bc049807a81570fac406880f10b221cca594097800a16f42cb8059020a19cc04b861f084248f40bf8267163d025e082853f1596105c30a801b0ef6521cb54890f01fa47dc1a2856c811f15441a5407b816a04ea024c049285e01b617f83ad07ee5e640df404980461dfc1988049015a008c17f83f700020744036870d1de6025c6f1815d242e4c52036c1d105a6030498a815c8093012419d83ad07ee01ec01182ff083201b400d97852c025c3472c83070c1606f4b0282d31de501b61d683f704fe004c17f80432dd61ce449a940503b219c47b68e4480bb02bc02e80c080930bfc1d683f70092023c03640978e1a3bcc05e406d80ba07442e1809729c64f940368e44811f4874be4405da4d20572024c33100a601ec024802305fe10641d683f700ba023c2f0863707ce25cc3bf802300ae132403780ab05d6476c32a40ab85a6476c0cf408f87ee014c1d6841905fe008c198804900ba023c169877f249e5bd40cf92c526ba055407d93d71252075c26680252de1023e1fb8053075a106417f80230662012402e870d1de6378c1f380ab2bce048404740ab85fe0fdc20c83e7075a02ac32681210c160aec2f182810c3a02da057c0230efd02ae17f83f708320f9c01183ad2406023e15d82ea80bb04141f287ad07c6057c19c805d0e1a3bcc3bd90ab02421da202ec2a90d0a0a8a024c02305fe10641d683f701e603dcb9a96fd0092009c48282d3254606fc19c80b1086e1dfc0cf96152b02177c2f3800123b6133498a892f0b12048410940538022291c198801b28fe2a84a368171202e181c17d8a9d2076569408d8053089a11fc06440538662181c81d870d1de61b5484e403383aa0fdc20c82ff086e0a8405795d4805700ac0198053022202d2029c033002204ea019c02b000a469c3048011006621ec76281ed01b6091417340338056081c075861f079a48f41ff802b28160554385402b8056056c002802b0e4e00441db861f00560ffc76281c102e200440b9872700a605ec173844d2d2e0a74067805d0036023cbd380332556022408b405d80560ffc00d80110ac63b140e0872702e205cc05983b7000a033c02e817b05ce3b3c047803301110176002856300a7004413d40338c0e40ec055402b8036014c01580330176021c00883b90cea1db402e40bb825e033c30f80110176030c21093b7247a4f2c07e817f0b2e04e43fd880f01ae072a061c3af1d9e0a2c469403380a6030c06380328187006c008818100a604bc01580c301c23b3c043814f0785038613095252d1d030e00883b8811f0cc406184af053a0d9202ec13d20c100ae0158053800a006c008876d077219d4474402b80564d848d28005011e0554911861f0c0e354407e817f02c21834067801b00220bc402e8ea11da20b9c9e582c10b2e071c40887fd027e13a429a8053189901760b283b90cea04dc7a7402b803601743094007800e00aa06bc0110ce9023e303861f011d034e1dc828c819f033c03591db2d1e4d82067c61f280648f403483cd2d25030ea428a58817f18149d440bd817a02fc8b582d522f502fe18b82e922c502f68ac914505ea453204cc323065a348200cc01920d1024606b8349061a419a018c0d11dad00ae015914c805f15ec9f1402ba2c60bb479340199daa0bb483b400f9da20c04833400d86363b6a003c00705aa0c047884007a28a0c6c78f400580320034015825b001e301c0078031017e001412e842f10de46b42e194d30e260512002c005001e096c6654005813210241208007017e181c0188597001e0064002812f02da0e6c331887110e6212442c88a9101e07240e681870c1a170c1dc9057205600bc10e80910fca115414891ff1afe0f2444196f681330264018800f04b600146428c631822165c3b3829e8133003c12d8ccb04821cb409783b08063001ca6680310482097c007825b0032001405e8c73171e0fd40678c36806309042da80bf00620524081825f0132001c00c80050c0e063c9bc8ec503d605540ab9495045e4eb47ba83cd05ba1d3c3a49119219244948938f830f2604644194031847600c205fc20f017b097c007825b048237a45d040318062001402b902d01ce001c4e4861d262a2a1c31d82c30d42) (q (ReplayFast.packedGroup 6 0x4bc10e8152825f04bc583872d02ee01dc17d8417199604f40cf86c3010e029436a8ebc843b04ac0864215820e10e409f4017aa72005c3b042138daa020a107c77b0da104768bb811d2239081e21e811083f704d404441f98a86170a099c7472581025e25e84c3098e04d42cb872d0072081c08288552e0219c40fd80971e9e415c82a81451f864014099856b03f1081e26184c70e5a04bc0fd42038036025c0b841fb9e9e416c82b82b320a507e629f816902da48ec5a141f1800a04120d4d6a917d9024e54c8093146e291c14986030bc906760f88a48826311cc07384cb009e0672061d2831532030c84584eb1ebd04263a88747035d038608080e0803304240b98179020242141169208801f003c00c410982ba4d440bc410182620c0415f907a81c341dc116908481933c5c15f915c811b0014052407782da07ea019c03301c248cc2e18581019100ce07092330b86160403b81a3033600cc0808005021202340458a26806748d449484e5009e085422180328213170c03b81a1000a05fc0b08109035202240b4816d1456065452641a98e26170c2c0817900350426084961f156d0426044961f1471040610381011fd60c047f74033a92600ca080c20704060afc7f440d782d228da03bc0e1246606a42c080eb00ee038406b81a90b0201dc00280e124664bcc680804f283e07e40848023041e1db494183610201083e3b6802b041e4b8c09e8975054a2b3a107c20701120e120fcc1d7009e507cbc1833d07a211740fc810981aa04220fcc41d07ee5a020d4c07701c2494c06bc4612926035a03bc00501c250d402594330cce13e49ad864f250e000403b81f92682045c0d441f983ae06a203bd35b283e15f41ef83d31b6e556419f8077076a1fd409e8dea81c3001491b80f10b0204149be877b01c106c61d597b2801b0ee400641319db20bd476940eb826207e407583011e7104c68c09165061e3caa075c2f503f1003e00782d506363b4a006c0391d9d001e075800d041e001a075c00d01d63c7c79382f51e6503ae07582bf060245aa075d17b061e458a006c0eb02620034793413181d60c6c84340eb9bc604c4109821d0362035c083804b04164fcc075420b820e135c079941d041508767408e4b0d02088a0d8d06f0c92084c098847d043a5f3491a801b20123fd40d89020843b4024075c0eb22f5084e0988f111e66083e340845f0d02119406b4131841e3c440988f2f05723c9a098c2130b02087491a81310035087610985771a9e378c08a42139a9e378c1058648841f0afc843420d8aee0452105c0d7022a012c9ad864f0c9612042a44207854e3aea101c30f05ea3aea0fed41f0d0603c20fcd16f057e3c820fbc3b911820eda0f4c1e903ee3c841778f2a83ef0c54186916483d345e4798830122d1037606e81e906860b14835403580fe00d415f828e81a700e406941ed83f2006a0f5c74f000a029403d86d52b1e080a0f4c0dd21220d2483641e5807e03cc0b994b500d24ae433e957f0281074e12a858c839f0ccc3b640b78276073c05b81e683a31d44088406d899601b20cec6810339073e07981db23c102fe00282f0806702fc0194107820e00ca04dc09b006502b60568032812f025c01941cb8a7600ca050c0a10065071e1aa80328283050401941c38fae00ca065c0cb006507060fe8032837b25ec01941b5a56200ca08ac115006506be184803282fb05f4019419f849a00ca0cec26b0065065e0ce8032832b0704019418f8cbe00ca0c6c5d10065062e3b8803283130d640194187895e00ca0c1c7cd006506062af803282f719840194179855a00ca0b9d2ef006505c6a50803282cb40ec01941639a5a00ca0aed7fd006503e607c803282b751b40194157ab2e00ca0a7cec50065052e80b803282934d3c0194145a6c200ca0a1d24f006504fe90a80328277186c01941358b7a00ca08cc61d0065045e30f803282271ef401941118c7e00ca087c63d0065040e31d803281ff18e401940fb8c0e00ca079c605006503ae18a918481c74acc01940e181c2038c79483171e6d038e1a1831b22fd03868ad8f15057e453a06dc0330c3a1dcc16382ac81af565401940c3a5060b4205dd48b006502c6975803281330b5c16987c101235304019407b813202ec54c40759a6e34ec6a6406d81223b5c83c82ed20d5011e3ba8320806f4934005941a806704d403d80fe8007008c063812f0022030ca368075000600cc082803703160294760815500f2035a01bc003018600cc0118075025e041418880c7002204bc05286d506a2170c79640338006030c01180c7025e004403680a50daa00dc09780a500ea031c76081890066469c04c8ed4806704bc05280c71a6651b480b80470c0e075406d870d01ea3b6c05880330285036e05286d51db234cc30d80d70c763b542bb831726823b4206bc0a50daa032676c8ed305ea3b52036c12f0006030ca3689d3202e186c3038023018e0fec699863b0c0e07542c0857d019213e42a9403786a23b62001c0c30c0e40ec00194c10185000e01180c3006e405c14e80db01ae0a5c16991a700ea51b40238607018e04bc1fd801103aa10d421e8635000601b40664003825e0414071878b2c9a03ccb0e84c700060384801406d8d7601b472287551eda092a06bd1a728da405c02380110ab2055414381a92576) (ReplayFast.packedGroup 6 0x7e071800503a200a402b800b0e4a046400d802f003e1e04a19402f800a03442d4972b0209007e00594d1003600a40e8801f0222044c017847308fe00dc1578030806f0ee433a91231dfe0afc88c402f8016534400d81d10052015c81681110226071c0948031055e19d40174031800a015c8168ed71eae42448198265033900be0028105077204748918eff21923e0c1328137044d00a60058725005203f40a44029800a02940e8801f097201bcb478111022611cc082874f027e006c2d4896129e206a200fc00500161c940738517068e0292005c023003e00a400d800b022e05c200fc03100aa007c0058029187a306c28091a9005d00c60148037000a0224052803080ab007c27d801f001600dc01585b500a900be0028415290e0414239802f007501b6b1196611ad5007e002800b00e6108403683a9085e21cc3ed886f235a00ac205802916be53c408281a1003e1dd42c88079262a07da00fc3a9003d01e61be93150b2101ce036800b075210bc43987db10de46b4015840b00520edc0398b5f003e1df45c5401f803e1ed423981de80e70014082878b08b6027a036c00b00562e52014c00b005601b40148b9480db00a461e80eb0052165c0058037005601560b4962b101a20640f0803f049100a601484fb01d62b72014c00b005600a400d803f154500a6002800b006e01540828135005600a404480a116bd0156a78800b00562ad201bc293000a002c0158a37001e102c6cb8035800a06c2014c005014a00dc03285c303420edc06a8028801f0014097400b8016038c002800b03661c0c07994b50232135c9d08e7b001e1c8c10480ed027600d42e180e108fe15dc05b4035800a002c08c815d007e044c101813500e60412007c7230e8a4cd426081568017008c03c800f003604ec0058749026600d4b3d93151142026a01ac00500e6069c77081fb02090036002800d0331002e04a81b307720ff41db8079001e01b409d81190e921d1c08780f90bb617840848055006a002c11c92ab01e100d60d9806d076e0ee4007874901f2046408785db0bc204243a38743012a0ff417f801b0276093c05e82a106c600d2084c3fd04560cac14a821725961d8a05ec005036604ec15489c924923ac40d34095800a0ee41db8383012a01e42cb800f00da006c0b096f50652093c05e8205020a04d405c8749016102f6007813b17761d1c4e440958282003a03cc00f005f1d24088400f800a04ec007802f031a050c0da814901f65e7cb73817500f100be0028023001e006c09a8105005e01ce11a840b04422eea017c005027600bc036807300ea003c09a8105004606ccb3d89c9076e0ee4194829b052a56b40f692cb00cd00be00784bb0211003e00781d10129003e04a813b001e4bd43a8802e801f01b404a93350276003a04ac1b30276025404180330046006c91a86e9014d025609d805708c20014bcf814880db04ec3258723012a01b405e847d0b86051a04ac0050e46192c09d8c930d965e7c233406d800a046435286a70a26145c96b85eb2f3e0254a0d806c8367008c0cf41a7800a29620cfc00505cd05063a4809082770014b4180a5027612f404d413b800a5a0c0e3407980f208ca025c0050be217cc2f59341003a012c2ad412f803600fc50b408f875210bc43a8873112e203c3ed85b501120c8c08d81cd011e1eaa085c417033d03fe3d68547022903ae01f801a81cb04ec2f687ad12121652032c005014a00ba01ac065202900be01b802f0d6e03ac77086b700020d0c15f91511ce200d410685c2805f032479c802f201207bc78b402f81923ce401b8d5b1e560004017821f0d0203fa017c02f006d032684780c901ca0c6c83a40e5860200dc00086812012039473180ff82f2045436a81f903650396804802f81e600bc08740c9863603240728035803648d401a40e5806e170c74680eb0002083201bc1e901ca00dc07f810b23020c5479c410b858a0ae479540ff83d2039401b81a71e6100de01b813b01fe03cc804403782ae00da081d6af28e901b62e1806c807305840ca400d8072003404382e2814721943fc407580ea08fc70382571c3901f621e810e80d310f407f403f823201a401f933701e601f425a810280fb0004034803f025e135c08c80f3020601f42e1941f1b1a507203ec06f043900fe034811901e6483403e806f007e028c25e810280fb01f40978215139101f6079810700d20464353867d270e040a034c17900d2041c085822480d305e40b9815d025e038c0ed807d00d2001406d8d4b1ed63b8a034c15d02f2038c03e800500d101f63a2807c80d305cc07181db02f20574097806902be3b8c06d8f6a80d303cc9d0817301c6076c09780692fda3b8a034c17902ba01a407993a1009607d40b981411ed507d60b980e303b605e40ae812f01e6115c0fe85c31dc600847b541db81e609840fa93a080d303cc0b983750dd64e840ec81db020e012c0138069025e34c400c8d5708ae3de2112c17301e6483413080f08413082422b8000843b12e402280a2825f04bc98a8119238104be0b988a102f1005610e8b0702ee01dc3b68fd319a205dc5838077044a2dfc0028a75025e0aac7eb843d0b8a3f2438c879506463f4400a813511ed0896583807702ee09b2111c2fb03e10876001800514e904be647812f05b24a0a097cc8f0006)))) (q (q (ReplayFast.packedGroup 6 0xec003813500322a740249283002a0fcc004401d801e006c01d801d000a4a0c096401d800a00ac007801b00922a041cb9059005610f40888005001e00ac00380190092106409a8a9d01f21db4941877b1d3a466c011814b07f652f4016835f05420072011c005120d006600381350045001e00580051542001c54e811b0b86003c015801b06222a64b6f806105f6009c5408049003236a40bb8150804f00ac0088026800f002c002800f1542046c00381eb0daa002c002800f00f62a648bd8ef3009609a2003c005000e00ac00780650b06015c0ad83fb00a60554016405780160014550811b0daa0014015800f232e00643be805580922a02003c0050016003c00d8aa1000e034436a811b2311001e002800b001e07ac00d8a991542034403080071de6046c02586d522a5012e007818b20121ba400c4007800a003c54c8061003603440038fdb22a900ae01582928077001406b402b80561094025842501320152015c02b001e006c0028a3703c6291a015c02b007604640028421247a54a40bf8267153900ee007801b240e002c0028aa10816275c5198189145d00ae002802b14c2061c0e1800b000a2a845368189150100ae015800b000a2a840078a9900360f1414183a90816090caa9810510de21d48d6884f0fba018c09a847300da00ec07e812b0e264b54517400f801e1094010c0f30121003e0058119001e008407987c1021d00ce09a81a308f5008601080e2804f00145234021823203cc03e800b000a2a8401086c3034d008608c800b000a009c079810f0042016454e877b087600cc175805700b601e425d80da80f304643b6841900323a140ad80cd0295016e08c800b000a0bac079810f08760bfc05785e900b64c149b595db05763a2c21b405ba3260484af340578016001417584190eca4a0c19d82ff2bce597419c81212bb60aec19740338876469c169803300320bfc02b876506760ce419a893480af00142d4821b082a29b2019c005015e00fc9418a4d0326292a013c5c30043002c0028aa101c604d4000811b0042032c002813500a2029400c83f705fe0eb430581ff016900660028da90031008609a80510065006600292830eda05dc7fb4017ab7e075c04d400f800a003c50f8a77002e557c5204017801600140078a1f002e034453b8aa102f6298c02d946f297d005e002800f012e29da007c0a100460084007817902e6074c0728135004e0062007c00b000a008c55084730daa000408d809f001e377c03c400f800a002c550811b0aee005c00780d1230d0086979802108e611fc2c380010125008600292f302f205ccbae81a50042151402b8001121201ca050c00503ae56fc04d80b2813f00143be8a808137070400080f309ae15f4071405b8016001453b805b1541025e00280f302ca287cb6f8a9c80b705ac08d85c68033001408c81c109ae038c02d979f2fde060c73d85110031016e08c800b000a135c0798515032e54042bb82392742576c0768092804f0464002809709ae03cc02d812501b20454a0e854302f207149fe845d01da1a3401340978232135c079805b03aa14e40949500812b002c109409381e602da048c00b031d008607980208107002c0c0407f80165c1a03cc0f303cd005e2c2801680ef002c9134073826a4bb2033c00b18a9015e0ec80fe80ab002c05f405180161b52025c00b01bd00de002800b059900d6211811e8063054c76e402d817651340a74029861601dc3b681771ced006609a8018804f04d426b81bd01e209e436a4025800a079409f4023800a02ca00fc005003603140b48f99048e3fc2006c0052e0219c2005c00b02321c9400f800d2dd24e5c26b8029024604a401281d5005a170c28184b508ea009c0118106804b00140be874f02b9008e07f8190801b002c16b80050036007c2cb800b0e4a046401a80fd0256009407b800d0706008c03f80a52e02012c09a86710a2604142698103148e094c6b18f531e8a04e460185ff0a7e15a40514023800a002c00f8037004600341db841f077200d40958025003600c4028810500aa03c402b89c9057a0ca40f68ee880af4cbc0334055a85e0b044e44051826a020c019800101c202e491a80ee8063001407b803100350036002800b006a04ac01b802501ee006c00f800d00a200c60ce80311eb23d547508135057d014600582c12cf500c6002810505f62eea006c005003e006c0058037004600d4095802501ee003409480a509865cb49ae833d24de02a4160805118990036002800d012e0292012c005001600d409481230e4a008c00d8055004a0abc33a814526ba5164048876d20ae1d3c16080e9027a44e48678f87106642a2012c00500aa03ec0ea800b006a048c09580370046006c00f82610f1e5c84ae680f10062001400e8013004a136a02ac0fb001600d40948123004608641dc403580161c9400f81192776145c0258035021d012e00284bd014900d6002800b003e481c39285170472046428c84dd006e008c00d80352b9a03dc07a804b032a00c60698031014d00d6002800b003e481c39285170472046428c84dd0046006c01a814f028a0abc19281cf0cea05bc3a780c2806b001400d8eb1006a024a01bc01f001600bc35b87250ea206bc77084bb25ea0322018c13512c900be0028340803f002c903800b05ae007a014c2d70015) (q (ReplayFast.packedGroup 5 0x7404681352b060014046816700e50076046800700661db4305819b000e0eb41fb800300a60d3c13f40158ca6007c107400f803e008c002c005000e00440144005800e0434002808d11ae09840124005800e0434008804d083a5a64adf808d00c2235c0298045002a00b40078057000a3d6a007c007021a0234adf806111ae1074b4c8053008a06fc9299207001d005600395bf00160b4c0df9253001f02b4099818c8017002c003c007001e005401d801f0b6a2d3401c801f075210bc439880f00b62eea00ac01f001e054c5fa801f0b6a0ea400a85ff00462f84217816d003a23f443880ab03921dd4454817f1cfe155c0f8853d026a4e6a00ac01f0046007c1d485b5085e0a7c00e887110e6212442c88a9101e1f6c3d5898717c21ae435e816d08aa0a441f58319039a0bdc17c96f3007a00ac43e88850f961f9c3ec92590dda012a007c015001d0076045808700bd00560108007011e00ec00e80370106005201dc007011e2e5201bc1f1011e075c00380670842142c935803b0eda5e1402483fd05fe01f4032827f06ce01dc031804d16be01d401b406582fe16a4047816100ca24a403c83a92bc901e600380a9171900ee285817f08425a642d4808f00760ff417f808106ce01f403c936c80fb0ff40af8229010901e61c183fd000e0584032807d06520724031880f00f2232c43989c9085e2d4a040c2ff2de21bda01dc08f02ee001c0db8b9d1fa6020401d876e80cf019c047c0fb0121019e003845b0ca5003e903819e800f13ec0108009001e077467f803b000d003e27d800e80bf023476a401f803e017c00d810b0445017e00f801b007f021c04680511db2046c15b8066804b116409f401f807e2b740f9816305f6224c0f8810b00020344043801f0116046c02f834b1daa11a422880250181007e01f8066800f007c0034015811e001a005c00b002901a608c8068812f031c00340038006001a049c00b1675022e19180068113022c00340878112001a002c00504c5021608c814c8103002c2cc407d800a4d7203dc0051ed901e6005825080db001442a4065800a091a031c00b000a568a030c00523b5016eb15800680af002c1894055800a5c02029c0052e59012e13a80068093002c72c4047800a027201dc529000d00b6005870c805702040034027810e001a011c00b181500760058ba68033002c5a5400f80163422004c00b0f81001e007801b0b6a002c00281190056001c007801b001200440ad83fb00a600b400a8a47250605540ac83a3082e186417d94c9008e2a72004c0050056003c00d803b001200743b2876d010a0152004c005001600ac51b800f0036) (ReplayFast.packedGroup 4 0x4b1419c8e45066a5d8c0c2402187ee0f842ef815f02ca00541d680cf0d75000e00180068023001c0bb8097003e003c002876d0061003e003801102ee001cadf8155021a01c400781ab075a07c41fb801101025e14167400f801e001400ec1350261003e00395bf02aa04340388011000a003c494801d00a203c42c080dc803b001c02e81aa801f001c0088176801b000c100400580aa001c006808d000a0074010800f06760054b4681352b05003e00f8005001a00740078153004600bc85086c31775008600f8005000e003400e815b001e0084015802f004a054c016803307561b0c9d691308067007c0028bba805b007c7fe91950d86049a012c01d004200140068025000d00ae0068007000a008c012c33b0029008e00f800702b600142da800d0045008600f8007003a056c00285b5001a023409a80210047054c1008ff2804301540028007003a003419d968d07ee023409a8021008619fc19e83030f1211e42c685db00d1008600280552d1a023409a801d008e01bc2c685db000e01a40dd401d800a001c046806d00c2010446b807b1c8a072c00a400d801a023400e8e230eb65e34056401d800e00343c5875b0eda00743598e44803b001c006876d0f160014035959300a606fa006c005003a00340038005003a0054305876c803b))) (q (ReplayFast.packedGroup 3 0x81c0d640038006001c000815b0052002a001c007000654a4adf810d03ae00041fb83ad037e0bfc0098437006a01f41bf96008007007c003800102b60014001800d001e00645a18b3d0d861d9c0138ebf00fe3af2007c01f001a16d400080051f963ad40438027026a2eb41088bb4801b007c00680068007003c0038419000200141fb833b075a0bfc00997852e1a0dec49780032c0a009c69e9216801f0eac001c01f177500060018087000a003c00080951daa34c4991804f292648d41058100801f000c04380d1000a3b5a001c005003a001c00780110042001c0078011002a1aec09082ff075a000c1fb96f52406) (q (ReplayFast.packedGroup 1 0x2c4004800100b2006c00b801f0002024c02c8003026a046c0458ab7011a01440448f24800706e4000c001007e04d40f8800309e5000600380050002) (ReplayFast.packedGroup 0 0x6000400d400381e6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35846 : (runProg 6 (evenMask 217) (s35846,get4 s35846 0) p35846).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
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
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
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
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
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
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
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
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4685 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [12] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6237 := (m.poolC false [10, 17] [12] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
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
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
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
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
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
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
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
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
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
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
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
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h16 h42 h60 h62 h63 h64 h76 h80 h84 h88 h103 h104 h106 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s35846 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3399,(R (R Z7293 u16 16) u80 80),(R u1 Z3 1)⟩,⟨(R Z771 u80 80),(R (R Z4686 u62 62) u126 126),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1534 93),Z5281,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 (R u42 Z2336 42) 45),Z6366,(R u45 (R u42 Z2336 42) 45),(R u45 (R u42 Z2336 42) 45)⟩⟩,⟨⟨Z146,Z3635,(R (R (R Z7460 u16 16) u64 64) u80 80),Z146⟩,⟨Z1091,(R (R Z4847 u62 62) u126 126),Z1091,Z1091⟩,⟨Z1815,Z5476,Z1815,Z1815⟩,⟨(R u113 Z2551 113),Z6656,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z305,Z3864,Z7612,Z305⟩,⟨(R u93 Z1286 93),(R Z4985 u76 76),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z1971 u104 104),Z5738,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2773,Z6833,Z2773,Z2773⟩⟩,⟨⟨Z513,Z4220,(R (R Z7807 u64 64) u104 104),Z513⟩,⟨Z1412,Z5127,Z1412,Z1412⟩,⟨Z2224,(R (R Z6110 u16 16) u80 80),Z2224,Z2224⟩,⟨(R u63 Z3012 63),(R Z6984 u104 104),(R u63 Z3012 63),(R u63 Z3012 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3458,Z7383,(R u65 Z30 65)⟩,⟨Z904,(R Z4742 u76 76),Z904,Z904⟩,⟨(R u93 Z1591 93),(R Z5343 u84 84),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6434,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨(R Z190 u84 84),Z3689,(R (R Z7476 u16 16) u80 80),(R Z190 u84 84)⟩,⟨(R u88 Z1135 88),(R (R Z4899 u62 62) u126 126),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1833,(R (R Z5549 u62 62) u126 126),Z1833,Z1833⟩,⟨(R u49 Z2591 49),(R (R Z6716 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u103 Z341 103),Z4036,(R (R Z7711 u64 64) u104 104),(R u103 Z341 103)⟩,⟨Z1342,(R Z5012 u76 76),Z1342,Z1342⟩,⟨Z2042,(R (R Z5812 u62 62) u126 126),Z2042,Z2042⟩,⟨(R u103 Z2816 103),(R Z6855 u64 64),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z557,(R (R (R Z4306 u62 62) u84 84) u126 126),Z557,Z557⟩,⟨(R u60 Z1428 60),(R (R Z5181 u62 62) u126 126),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u60 Z2248 60),Z6208,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R u60 Z3068 60),(R Z7030 u64 64),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3508,(R (R Z7412 u16 16) u80 80),(R u65 Z63 65)⟩,⟨Z958,Z4773,Z958,Z958⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5376 u84 84),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2487 u80 80) u104 104),(R Z6540 u104 104),(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩⟩,⟨⟨Z259,Z3756,Z7495,Z259⟩,⟨(R u88 Z1180 88),(R Z4927 u76 76),(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1858,Z5612,Z1858,Z1858⟩,⟨(R u60 Z2645 60),(R (R Z6764 u16 16) u80 80),(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R (R (R Z4113 u62 62) u76 76) u126 126),Z7734,(R (R Z379 u16 16) u24 24)⟩,⟨Z1359,Z5059,Z1359,Z1359⟩,⟨(R u45 (R u42 Z2090 42) 45),Z5992,(R u45 (R u42 Z2090 42) 45),(R u45 (R u42 Z2090 42) 45)⟩,⟨Z2868,Z6890,Z2868,Z2868⟩⟩,⟨⟨Z581,(R (R Z4414 u62 62) u126 126),Z581,Z581⟩,⟨(R u29 Z1471 29),Z5211,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u124 124),(R (R Z6298 u16 16) u80 80),(R (R (R Z2291 u76 76) u106 106) u124 124),(R (R (R Z2291 u76 76) u106 106) u124 124)⟩,⟨(R (R (R Z3312 u124 124) u126 126) u127 127),(R (R Z7188 u16 16) u80 80),(R (R (R Z3312 u124 124) u126 126) u127 127),(R (R (R Z3312 u124 124) u126 126) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3575,(R (R Z7441 u16 16) u80 80),(R u1 Z101 1)⟩,⟨Z1003,(R (R Z4811 u62 62) u126 126),Z1003,Z1003⟩,⟨(R Z1760 u106 106),Z5434,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2517 113),Z6592,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z286,Z3800,Z7536,Z286⟩,⟨(R u88 Z1242 88),(R Z4953 u76 76),(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨Z1925,(R (R Z5670 u62 62) u126 126),Z1925,Z1925⟩,⟨(R u113 Z2714 113),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z459,Z4156,(R Z7770 u104 104),Z459⟩,⟨Z1391,Z5088,Z1391,Z1391⟩,⟨Z2194,Z6036,Z2194,Z2194⟩,⟨(R u113 Z2933 113),(R (R Z6944 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z693 u16 16),Z4555,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1495 93),(R (R Z5245 u62 62) u126 126),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2317 109),(R (R Z6328 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3339,Z7239,Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3427,(R (R (R Z7299 u16 16) u80 80) u104 104),(R u1 Z18 1)⟩,⟨Z776,(R (R Z4703 u62 62) u126 126),Z776,Z776⟩,⟨(R u29 Z1556 29),(R (R Z5305 u62 62) u126 126),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2364 109),Z6384,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z159,Z3644,(R (R (R Z7464 u16 16) u80 80) u104 104),Z159⟩,⟨Z1114,Z4854,Z1114,Z1114⟩,⟨Z1821,(R (R Z5501 u62 62) u126 126),Z1821,Z1821⟩,⟨(R u113 Z2555 113),Z6666,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z322 u39 39),Z3880,(R Z7632 u64 64),(R Z322 u39 39)⟩,⟨Z1304,(R Z4991 u76 76),Z1304,Z1304⟩,⟨Z1975,(R (R Z5748 u62 62) u126 126),Z1975,Z1975⟩,⟨(R Z2782 u126 126),Z6839,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z518,(R (R Z4246 u62 62) u126 126),(R Z7822 u64 64),Z518⟩,⟨Z1416,Z5133,Z1416,Z1416⟩,⟨Z2235,Z6128,Z2235,Z2235⟩,⟨(R (R Z3047 u124 124) u127 127),(R Z6991 u64 64),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨Z35,Z3464,(R (R Z7398 u16 16) u80 80),Z35⟩,⟨Z926,Z4751,Z926,Z926⟩,⟨(R (R Z1628 u24 24) u64 64),(R Z5352 u84 84),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R Z2456 u64 64),(R Z6448 u64 64),(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z194,Z3708,(R (R Z7480 u16 16) u80 80),Z194⟩,⟨Z1146,(R Z4908 u76 76),Z1146,Z1146⟩,⟨Z1837,(R (R Z5557 u62 62) u126 126),Z1837,Z1837⟩,⟨(R u113 Z2605 113),(R Z6723 u104 104),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u103 Z345 103),(R Z4050 u76 76),Z7716,(R u103 Z345 103)⟩,⟨Z1347,(R (R (R Z5019 u62 62) u76 76) u126 126),Z1347,Z1347⟩,⟨Z2046,Z5874,Z2046,Z2046⟩,⟨(R u103 Z2832 103),(R Z6861 u104 104),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R Z561 u76 76),Z4322,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u60 Z1432 60),(R Z5193 u84 84),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u60 Z2252 60),Z6226,(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨(R (R u60 Z3077 60) u64 64),(R (R Z7071 u16 16) u80 80),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3528,(R (R Z7417 u16 16) u80 80),(R u65 Z67 65)⟩,⟨Z979,(R Z4784 u84 84),Z979,Z979⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5385 u84 84),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2505 49),Z6548,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z264,Z3761,Z7515,Z264⟩,⟨Z1186,(R Z4933 u76 76),Z1186,Z1186⟩,⟨(R Z1865 u104 104),Z5639,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2651,Z6777,Z2651,Z2651⟩⟩,⟨⟨(R u88 Z391 88),Z4122,(R Z7741 u104 104),(R u88 Z391 88)⟩,⟨Z1368,Z5068,Z1368,Z1368⟩,⟨(R Z2133 u106 106),Z6004,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u88 Z2875 88),(R Z6924 u104 104),(R u88 Z2875 88),(R u88 Z2875 88)⟩⟩,⟨⟨(R Z588 u16 16),Z4434,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u29 Z1477 29),Z5218,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2297 45),(R (R Z6309 u16 16) u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R (R Z3316 u124 124) u126 126),(R (R (R Z7194 u16 16) u80 80) u104 104),(R (R Z3316 u124 124) u126 126),(R (R Z3316 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3594,(R (R (R Z7445 u16 16) u80 80) u104 104),(R u65 Z115 65)⟩,⟨(R Z1010 u24 24),Z4821,(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨Z1765,Z5443,Z1765,Z1765⟩,⟨Z2522,(R Z6608 u104 104),Z2522,Z2522⟩⟩,⟨⟨Z290,Z3820,(R Z7556 u64 64),Z290⟩,⟨(R u88 (R Z1249 u84 84) 88),(R Z4960 u76 76),(R u88 (R Z1249 u84 84) 88),(R u88 (R Z1249 u84 84) 88)⟩,⟨Z1937,(R (R Z5678 u62 62) u126 126),Z1937,Z1937⟩,⟨Z2731,Z6800,Z2731,Z2731⟩⟩,⟨⟨(R u42 Z472 42),(R (R Z4182 u62 62) u126 126),(R Z7781 u64 64),(R u42 Z472 42)⟩,⟨Z1395,(R (R Z5100 u62 62) u126 126),Z1395,Z1395⟩,⟨Z2207,Z6052,Z2207,Z2207⟩,⟨(R (R (R Z2993 u106 106) u124 124) u126 126),Z6949,(R (R (R Z2993 u106 106) u124 124) u126 126),(R (R (R Z2993 u106 106) u124 124) u126 126)⟩⟩,⟨⟨(R Z718 u80 80),(R (R Z4581 u62 62) u126 126),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1500,Z5253,Z1500,Z1500⟩,⟨(R u109 Z2321 109),(R (R Z6336 u16 16) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3359,(R Z7257 u104 104),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3436,(R (R Z7304 u16 16) u80 80),(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z4716 u62 62) u126 126),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u63 (R u29 Z1566 29) 63),(R Z5321 u84 84),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u63 (R u45 Z2385 45) 63),Z6396,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩⟩,⟨⟨Z164,Z3651,(R (R Z7468 u16 16) u80 80),Z164⟩,⟨(R Z1119 u24 24),Z4864,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1825,Z5521,Z1825,Z1825⟩,⟨(R u49 Z2576 49),Z6676,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z329,Z3884,Z7695,Z329⟩,⟨Z1322,(R Z4997 u76 76),Z1322,Z1322⟩,⟨(R u103 Z2022 103),Z5775,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R Z2786 u126 126),Z6843,(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨Z533,(R Z4256 u84 84),(R Z7839 u64 64),Z533⟩,⟨(R u60 Z1420 60),Z5143,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2239,Z6152,Z2239,Z2239⟩,⟨(R u60 Z3054 60),(R Z7001 u104 104),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3489,(R (R (R Z7403 u16 16) u80 80) u104 104),(R u1 Z39 1)⟩,⟨(R Z932 u84 84),Z4755,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R Z5358 u84 84),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6510,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨(R u65 Z227 65),Z3715,(R (R (R Z7485 u16 16) u64 64) u80 80),(R u65 Z227 65)⟩,⟨(R Z1169 u24 24),(R Z4915 u76 76),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1843,(R (R Z5582 u62 62) u126 126),Z1843,Z1843⟩,⟨(R u113 Z2615 113),(R (R Z6733 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z354,(R Z4062 u76 76),Z7720,Z354⟩,⟨Z1351,(R Z5042 u76 76),Z1351,Z1351⟩,⟨Z2050,(R (R Z5970 u16 16) u80 80),Z2050,Z2050⟩,⟨Z2843,(R Z6868 u64 64),Z2843,Z2843⟩⟩,⟨⟨Z567,Z4336,Z567,Z567⟩,⟨(R (R Z1461 u84 84) u124 124),(R Z5198 u84 84),(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u60 (R u42 Z2256 42) 60),Z6237,(R u60 (R u42 Z2256 42) 60),(R u60 (R u42 Z2256 42) 60)⟩,⟨(R u63 Z3229 63),(R (R Z7076 u16 16) u80 80),(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3540,(R (R (R Z7422 u16 16) u64 64) u80 80),(R u65 Z71 65)⟩,⟨(R Z986 u84 84),(R Z4789 u84 84),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1712,(R Z5408 u84 84),Z1712,Z1712⟩,⟨(R u113 Z2509 113),Z6560,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z270,Z3765,Z7520,Z270⟩,⟨Z1200,(R (R Z4940 u76 76) u84 84),Z1200,Z1200⟩,⟨(R Z1870 u104 104),(R (R Z5648 u62 62) u126 126),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R Z2677 u84 84),(R (R Z6783 u16 16) u80 80),(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4128 u84 84),(R (R Z7747 u64 64) u104 104),(R u1 Z414 1)⟩,⟨Z1378,(R Z5075 u84 84),Z1378,Z1378⟩,⟨(R u42 Z2156 42),Z6016,(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨(R u88 Z2884 88),(R (R Z6936 u16 16) u80 80),(R u88 Z2884 88),(R u88 Z2884 88)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4507 u62 62) u126 126),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1486 93),Z5226,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2303 45),(R (R Z6314 u16 16) u80 80),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3320,(R (R Z7198 u16 16) u80 80),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3615,(R (R Z7450 u16 16) u80 80),(R u65 Z125 65)⟩,⟨Z1042,Z4829,Z1042,Z1042⟩,⟨Z1789,Z5455,Z1789,Z1789⟩,⟨(R u49 Z2526 49),(R (R Z6626 u64 64) u104 104),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z294,Z3829,Z7581,Z294⟩,⟨(R u88 (R Z1253 u84 84) 88),(R Z4969 u76 76),(R u88 (R Z1253 u84 84) 88),(R u88 (R Z1253 u84 84) 88)⟩,⟨Z1946,(R (R Z5700 u62 62) u126 126),Z1946,Z1946⟩,⟨Z2750,Z6811,Z2750,Z2750⟩⟩,⟨⟨Z491,Z4194,(R Z7797 u104 104),Z491⟩,⟨Z1403,(R (R Z5113 u62 62) u126 126),Z1403,Z1403⟩,⟨Z2212,Z6068,Z2212,Z2212⟩,⟨(R (R Z2997 u106 106) u126 126),Z6954,(R (R Z2997 u106 106) u126 126),(R (R Z2997 u106 106) u126 126)⟩⟩,⟨⟨Z722,Z4601,Z722,Z722⟩,⟨(R u29 Z1505 29),Z5263,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2325 109),(R (R Z6342 u16 16) u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3382,(R (R Z7271 u64 64) u104 104),Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3452,(R Z7345 u104 104),(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4736 u76 76),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1580 93),(R Z5335 u84 84),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u63 (R u45 Z2398 45) 63),Z6424,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩⟩,⟨⟨Z174,Z3668,(R (R Z7472 u16 16) u80 80),Z174⟩,⟨(R u88 Z1125 88),(R (R Z4874 u62 62) u126 126),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1829,Z5536,Z1829,Z1829⟩,⟨(R u49 Z2587 49),Z6694,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z334,Z3984,(R Z7705 u104 104),Z334⟩,⟨Z1333,(R Z5006 u76 76),Z1333,Z1333⟩,⟨(R (R u103 Z2027 103) u104 104),(R (R Z5784 u62 62) u126 126),(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨(R u63 Z2796 63),(R Z6848 u104 104),(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨Z551,(R Z4275 u84 84),(R Z7851 u64 64),Z551⟩,⟨Z1424,Z5159,Z1424,Z1424⟩,⟨(R u42 Z2243 42),Z6180,(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨(R u60 Z3061 60),(R (R Z7015 u64 64) u104 104),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3498,(R (R Z7407 u16 16) u80 80),(R u1 Z43 1)⟩,⟨Z941,(R Z4768 u84 84),Z941,Z941⟩,⟨Z1645,(R Z5368 u84 84),Z1645,Z1645⟩,⟨(R Z2482 u104 104),Z6524,(R Z2482 u104 104),(R Z2482 u104 104)⟩⟩,⟨⟨Z244,Z3733,Z7490,Z244⟩,⟨(R Z1173 u24 24),(R Z4922 u76 76),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1848,Z5598,Z1848,Z1848⟩,⟨(R u60 Z2633 60),Z6755,(R u60 Z2633 60),(R u60 Z2633 60)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R Z4088 u76 76),Z7727,(R (R Z374 u16 16) u24 24)⟩,⟨Z1355,(R (R (R Z5049 u62 62) u76 76) u126 126),Z1355,Z1355⟩,⟨(R Z2055 u39 39),Z5978,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R (R Z2864 u24 24) u64 64),(R Z6873 u64 64),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨Z574,Z4374,Z574,Z574⟩,⟨(R (R (R Z1465 u76 76) u84 84) u124 124),(R Z5204 u84 84),(R (R (R Z1465 u76 76) u84 84) u124 124),(R (R (R Z1465 u76 76) u84 84) u124 124)⟩,⟨Z2260,Z6286,Z2260,Z2260⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z7120 u104 104),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3564,(R (R Z7437 u16 16) u80 80),(R u1 Z91 1)⟩,⟨Z993,(R (R (R Z4797 u62 62) u84 84) u126 126),Z993,Z993⟩,⟨Z1751,Z5422,Z1751,Z1751⟩,⟨(R u113 Z2513 113),Z6578,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z281,Z3774,Z7526,Z281⟩,⟨(R u88 Z1235 88),(R (R Z4947 u76 76) u84 84),(R u88 Z1235 88),(R u88 Z1235 88)⟩,⟨(R u109 Z1906 109),Z5658,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2682 49),(R (R Z6787 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z441 65),Z4146,Z7754,(R u65 Z441 65)⟩,⟨Z1383,(R Z5082 u84 84),Z1383,Z1383⟩,⟨(R u42 Z2160 42),Z6024,(R u42 Z2160 42),(R u42 Z2160 42)⟩,⟨(R u49 Z2908 49),(R (R Z6940 u16 16) u80 80),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4545 u62 62) u126 126),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1490 93),Z5237,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2313 109),(R (R Z6321 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3328,Z7205,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3619,(R (R Z7454 u16 16) u80 80),(R u65 Z129 65)⟩,⟨(R u93 Z1076 93),Z4839,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1799,(R (R Z5462 u62 62) u126 126),Z1799,Z1799⟩,⟨(R u49 Z2531 49),Z6638,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z298,Z3858,(R Z7589 u104 104),Z298⟩,⟨(R u29 Z1261 29),(R Z4979 u76 76),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z1957,Z5712,Z1957,Z1957⟩,⟨Z2763,Z6829,Z2763,Z2763⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4212,(R (R Z7802 u64 64) u104 104),(R (R Z509 u76 76) u106 106)⟩,⟨Z1408,Z5121,Z1408,Z1408⟩,⟨Z2219,Z6080,Z2219,Z2219⟩,⟨(R u63 (R u60 Z3004 60) 63),(R Z6958 u64 64),(R u63 (R u60 Z3004 60) 63),(R u63 (R u60 Z3004 60) 63)⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4615 u62 62) u126 126),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1528 93),Z5272,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 (R u42 Z2330 42) 45),Z6350,(R u45 (R u42 Z2330 42) 45),(R u45 (R u42 Z2330 42) 45)⟩,⟨Z3393,(R Z7282 u64 64),Z3393,Z3393⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3408,(R (R Z7294 u16 16) u80 80),(R u1 Z4 1)⟩,⟨(R Z772 u80 80),(R (R Z4687 u62 62) u126 126),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1553,(R (R Z5283 u62 62) u126 126),Z1553,Z1553⟩,⟨(R u45 Z2338 45),Z6368,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z150,Z3639,(R (R (R Z7461 u16 16) u80 80) u104 104),Z150⟩,⟨Z1095,Z4849,Z1095,Z1095⟩,⟨Z1818,(R (R Z5479 u62 62) u126 126),Z1818,Z1818⟩,⟨(R u113 Z2552 113),Z6660,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z308,Z3866,Z7618,Z308⟩,⟨(R u93 Z1287 93),(R Z4986 u76 76),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z1972 u104 104),Z5739,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2776,Z6834,Z2776,Z2776⟩⟩,⟨⟨Z515,Z4232,(R (R Z7816 u64 64) u104 104),Z515⟩,⟨Z1413,Z5128,Z1413,Z1413⟩,⟨Z2225,(R (R Z6112 u16 16) u80 80),Z2225,Z2225⟩,⟨(R u63 Z3016 63),Z6985,(R u63 Z3016 63),(R u63 Z3016 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3460,(R Z7387 u64 64),(R u65 Z31 65)⟩,⟨Z906,(R Z4745 u76 76),Z906,Z906⟩,⟨(R u93 Z1593 93),(R Z5346 u84 84),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2421 109),Z6436,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3690,(R (R Z7477 u16 16) u80 80),(R (R Z191 u76 76) u84 84)⟩,⟨(R u88 Z1136 88),(R (R Z4905 u76 76) u84 84),(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z1834,Z5553,Z1834,Z1834⟩,⟨(R u113 Z2602 113),Z6720,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u103 Z342 103),(R (R Z4042 u62 62) u126 126),Z7712,(R u103 Z342 103)⟩,⟨Z1344,(R Z5015 u76 76),Z1344,Z1344⟩,⟨Z2043,(R (R Z5855 u62 62) u126 126),Z2043,Z2043⟩,⟨(R u103 Z2819 103),(R Z6856 u104 104),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z558,(R (R (R Z4307 u62 62) u84 84) u126 126),Z558,Z558⟩,⟨(R u60 Z1429 60),Z5183,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2249,Z6210,Z2249,Z2249⟩,⟨(R u60 Z3072 60),(R Z7035 u64 64),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3510,(R (R Z7414 u16 16) u80 80),(R u65 Z64 65)⟩,⟨Z959,Z4775,Z959,Z959⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5377 u84 84),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2490 49),Z6542,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z261,Z3758,(R Z7500 u64 64),Z261⟩,⟨(R u88 Z1181 88),(R Z4928 u76 76),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1859,(R (R Z5615 u62 62) u126 126),Z1859,Z1859⟩,⟨(R u60 Z2646 60),Z6766,(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨Z380,(R (R (R Z4114 u62 62) u76 76) u126 126),Z7735,Z380⟩,⟨Z1360,Z5060,Z1360,Z1360⟩,⟨(R u109 Z2121 109),Z5996,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u88 Z2870 88),Z6903,(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨Z585,(R (R Z4415 u62 62) u126 126),Z585,Z585⟩,⟨(R u29 Z1473 29),Z5212,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R (R (R Z2292 u76 76) u106 106) u124 124),(R (R Z6300 u16 16) u80 80),(R (R (R Z2292 u76 76) u106 106) u124 124),(R (R (R Z2292 u76 76) u106 106) u124 124)⟩,⟨(R (R (R Z3313 u124 124) u126 126) u127 127),(R (R Z7191 u16 16) u80 80),(R (R (R Z3313 u124 124) u126 126) u127 127),(R (R (R Z3313 u124 124) u126 126) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3589,(R (R Z7442 u16 16) u80 80),(R u1 Z102 1)⟩,⟨Z1004,Z4815,Z1004,Z1004⟩,⟨Z1761,Z5437,Z1761,Z1761⟩,⟨(R u113 Z2518 113),(R Z6598 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z287,Z3811,Z7537,Z287⟩,⟨(R u88 Z1243 88),(R Z4954 u76 76),(R u88 Z1243 88),(R u88 Z1243 88)⟩,⟨Z1928,Z5674,Z1928,Z1928⟩,⟨(R u113 Z2719 113),Z6793,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z460,Z4167,(R Z7771 u104 104),Z460⟩,⟨Z1392,Z5090,Z1392,Z1392⟩,⟨Z2197,(R (R Z6041 u16 16) u80 80),Z2197,Z2197⟩,⟨Z2942,(R (R (R Z6945 u16 16) u64 64) u80 80),Z2942,Z2942⟩⟩,⟨⟨(R Z694 u16 16),Z4556,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1497 93),Z5247,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2318 109),(R (R Z6330 u16 16) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3351,(R Z7240 u104 104),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3432,(R (R Z7300 u16 16) u80 80),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z4704 u62 62) u126 126),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u63 (R u29 Z1557 29) 63),(R (R Z5308 u62 62) u126 126),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R (R Z2381 u106 106) u126 126),Z6386,(R (R Z2381 u106 106) u126 126),(R (R Z2381 u106 106) u126 126)⟩⟩,⟨⟨Z160,Z3645,(R (R (R Z7465 u16 16) u80 80) u104 104),Z160⟩,⟨(R Z1116 u24 24),(R (R Z4857 u62 62) u126 126),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1822,(R (R Z5504 u62 62) u126 126),Z1822,Z1822⟩,⟨(R u113 Z2556 113),Z6668,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z323 u39 39),Z3881,(R Z7689 u104 104),(R Z323 u39 39)⟩,⟨Z1307,(R Z4992 u76 76),Z1307,Z1307⟩,⟨(R Z1976 u104 104),Z5756,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2783,(R Z6840 u104 104),Z2783,Z2783⟩⟩,⟨⟨Z519,(R (R Z4247 u62 62) u126 126),(R Z7831 u64 64),Z519⟩,⟨(R u60 Z1417 60),(R (R Z5136 u62 62) u126 126),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2236,Z6132,Z2236,Z2236⟩,⟨(R (R Z3048 u124 124) u127 127),Z6994,(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3465,(R (R Z7400 u16 16) u80 80),(R u1 Z36 1)⟩,⟨Z927,(R Z4752 u84 84),Z927,Z927⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z5353 u84 84),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R Z2457 u16 16),Z6496,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R u1 Z195 1),Z3710,(R (R Z7481 u16 16) u80 80),(R u1 Z195 1)⟩,⟨Z1148,(R Z4910 u76 76),Z1148,Z1148⟩,⟨Z1838,(R (R Z5575 u62 62) u126 126),Z1838,Z1838⟩,⟨(R u113 Z2612 113),Z6724,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u103 Z346 103),(R Z4051 u76 76),(R Z7717 u64 64),(R u103 Z346 103)⟩,⟨Z1348,(R Z5023 u76 76),Z1348,Z1348⟩,⟨Z2047,Z5956,Z2047,Z2047⟩,⟨(R Z2835 u127 127),(R (R Z6862 u64 64) u104 104),(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R Z562 u76 76),Z4326,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u60 Z1433 60),(R Z5194 u84 84),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u42 Z2253 42),(R Z6232 u64 64),(R u42 Z2253 42),(R u42 Z2253 42)⟩,⟨(R (R u60 Z3078 60) u64 64),(R (R Z7073 u16 16) u80 80),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3531,(R (R Z7418 u16 16) u80 80),(R u65 Z68 65)⟩,⟨(R Z983 u84 84),(R Z4785 u84 84),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5386 u84 84),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2506 113),Z6552,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z265,Z3762,Z7516,Z265⟩,⟨Z1187,(R (R (R Z4935 u62 62) u76 76) u126 126),Z1187,Z1187⟩,⟨(R Z1866 u104 104),(R (R Z5641 u62 62) u126 126),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2660,(R (R Z6779 u16 16) u80 80),Z2660,Z2660⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z4123,(R Z7742 u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z1369,Z5069,Z1369,Z1369⟩,⟨(R u42 Z2145 42),Z6006,(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨Z2877,(R (R Z6932 u16 16) u80 80),Z2877,Z2877⟩⟩,⟨⟨(R Z590 u16 16),(R (R Z4462 u62 62) u126 126),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R (R u29 Z1483 29) u61 61),(R (R Z5220 u62 62) u126 126),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u45 Z2298 45),(R (R Z6310 u16 16) u80 80),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3317,(R (R Z7195 u16 16) u80 80),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3595,(R (R Z7446 u16 16) u80 80),(R u65 Z116 65)⟩,⟨(R Z1011 u24 24),Z4822,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨(R Z1786 u39 39),Z5445,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u49 Z2523 49),(R Z6612 u104 104),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z291,Z3823,(R Z7560 u64 64),Z291⟩,⟨(R u88 (R Z1250 u84 84) 88),(R Z4961 u76 76),(R u88 (R Z1250 u84 84) 88),(R u88 (R Z1250 u84 84) 88)⟩,⟨Z1940,Z5694,Z1940,Z1940⟩,⟨Z2734,(R Z6805 u64 64),Z2734,Z2734⟩⟩,⟨⟨(R u42 Z474 42),(R (R Z4183 u62 62) u126 126),Z7782,(R u42 Z474 42)⟩,⟨Z1396,Z5106,Z1396,Z1396⟩,⟨Z2209,Z6060,Z2209,Z2209⟩,⟨(R (R Z2994 u124 124) u126 126),Z6950,(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨(R Z719 u80 80),(R (R Z4582 u62 62) u126 126),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1501 29),(R (R Z5256 u62 62) u126 126),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2322 109),(R (R Z6338 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3373,Z7259,Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3437,(R (R Z7305 u16 16) u80 80),(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4733 u76 76),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1567 29),(R Z5322 u84 84),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2386 45),Z6406,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z165,Z3652,(R (R Z7469 u16 16) u80 80),Z165⟩,⟨(R Z1121 u24 24),(R (R Z4866 u62 62) u126 126),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1826,Z5527,Z1826,Z1826⟩,⟨(R u49 Z2578 49),Z6680,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u103 Z330 103),Z3885,(R Z7696 u64 64),(R u103 Z330 103)⟩,⟨Z1323,(R Z4998 u76 76),Z1323,Z1323⟩,⟨(R (R u103 Z2024 103) u104 104),(R (R Z5777 u62 62) u126 126),(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨Z2787,Z6845,Z2787,Z2787⟩⟩,⟨⟨Z536,(R Z4258 u84 84),Z7840,Z536⟩,⟨Z1421,Z5144,Z1421,Z1421⟩,⟨Z2240,(R Z6168 u64 64),Z2240,Z2240⟩,⟨(R u60 Z3055 60),(R Z7009 u104 104),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3491,(R (R Z7404 u16 16) u80 80),(R u1 Z40 1)⟩,⟨(R Z933 u84 84),Z4756,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u88 Z1637 88),(R Z5359 u84 84),(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨(R (R Z2461 u16 16) u64 64),Z6512,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩⟩,⟨⟨(R u65 Z232 65),Z3716,(R (R Z7486 u16 16) u80 80),(R u65 Z232 65)⟩,⟨(R Z1170 u24 24),(R Z4916 u76 76),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1844,Z5587,Z1844,Z1844⟩,⟨(R u113 Z2616 113),Z6737,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z357,(R Z4083 u76 76),Z7721,Z357⟩,⟨Z1352,(R Z5043 u76 76),Z1352,Z1352⟩,⟨(R Z2051 u39 39),(R (R Z5972 u16 16) u80 80),(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨Z2846,Z6869,Z2846,Z2846⟩⟩,⟨⟨Z568,(R (R Z4362 u62 62) u126 126),Z568,Z568⟩,⟨(R (R Z1462 u76 76) u124 124),(R Z5199 u84 84),(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R u42 Z2257 42),Z6238,(R u42 Z2257 42),(R u42 Z2257 42)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R Z7077 u16 16) u80 80),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨Z88,Z3542,(R (R Z7434 u16 16) u80 80),Z88⟩,⟨Z988,(R Z4790 u84 84),Z988,Z988⟩,⟨(R u42 Z1723 42),(R (R (R Z5410 u62 62) u84 84) u126 126),(R u42 Z1723 42),(R u42 Z1723 42)⟩,⟨(R u113 Z2510 113),Z6564,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z275,Z3767,(R Z7521 u64 64),Z275⟩,⟨(R u88 Z1229 88),(R (R Z4941 u76 76) u84 84),(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨Z1871,Z5653,Z1871,Z1871⟩,⟨(R (R Z2678 u84 84) u124 124),(R (R Z6784 u16 16) u80 80),(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨Z429,Z4134,Z7748,Z429⟩,⟨Z1380,(R Z5077 u84 84),Z1380,Z1380⟩,⟨(R u42 Z2157 42),Z6018,(R u42 Z2157 42),(R u42 Z2157 42)⟩,⟨(R Z2887 u104 104),(R (R Z6937 u16 16) u80 80),(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z4508 u62 62) u126 126),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1487 93),Z5230,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2305 45),(R (R Z6316 u16 16) u80 80),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3321,(R (R Z7199 u16 16) u80 80),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3616,(R (R Z7451 u16 16) u80 80),(R u65 Z126 65)⟩,⟨(R u29 Z1044 29),Z4833,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u103 Z1796 103),Z5458,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u49 Z2528 49),Z6630,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z295,Z3830,Z7582,Z295⟩,⟨Z1254,(R Z4973 u76 76),Z1254,Z1254⟩,⟨Z1948,(R (R Z5703 u62 62) u126 126),Z1948,Z1948⟩,⟨Z2753,Z6812,Z2753,Z2753⟩⟩,⟨⟨Z502,Z4198,(R Z7798 u104 104),Z502⟩,⟨Z1404,Z5115,Z1404,Z1404⟩,⟨Z2214,(R Z6070 u104 104),Z2214,Z2214⟩,⟨(R (R (R Z2998 u106 106) u124 124) u126 126),Z6955,(R (R (R Z2998 u106 106) u124 124) u126 126),(R (R (R Z2998 u106 106) u124 124) u126 126)⟩⟩,⟨⟨Z724,Z4607,Z724,Z724⟩,⟨(R u29 Z1506 29),Z5264,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2326 109),(R (R Z6344 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3384,Z7275,Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3454,Z7355,(R u65 Z27 65)⟩,⟨Z883,(R Z4738 u76 76),Z883,Z883⟩,⟨(R u93 Z1581 93),(R (R (R Z5338 u62 62) u84 84) u126 126),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2409 109),Z6426,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z180,Z3671,(R (R (R Z7473 u16 16) u64 64) u80 80),Z180⟩,⟨(R u88 Z1132 88),Z4889,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1830,Z5537,Z1830,Z1830⟩,⟨(R u49 Z2588 49),Z6704,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u103 Z335 103),Z4012,(R Z7706 u104 104),(R u103 Z335 103)⟩,⟨Z1335,(R Z5007 u76 76),Z1335,Z1335⟩,⟨(R (R u103 Z2028 103) u104 104),Z5803,(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨(R u63 Z2802 63),Z6849,(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨Z554,(R Z4276 u84 84),(R Z7852 u64 64),Z554⟩,⟨Z1425,Z5160,Z1425,Z1425⟩,⟨(R u42 Z2244 42),Z6192,(R u42 Z2244 42),(R u42 Z2244 42)⟩,⟨(R u60 Z3062 60),Z7016,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3500,(R (R Z7408 u16 16) u80 80),(R u1 Z44 1)⟩,⟨Z942,Z4769,Z942,Z942⟩,⟨(R u88 Z1647 88),(R Z5369 u84 84),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R (R Z2483 u80 80) u104 104),Z6528,(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩⟩,⟨⟨Z247,Z3735,Z7491,Z247⟩,⟨(R u88 Z1175 88),(R Z4923 u76 76),(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1852,Z5599,Z1852,Z1852⟩,⟨(R u60 Z2637 60),(R Z6756 u104 104),(R u60 Z2637 60),(R u60 Z2637 60)⟩⟩,⟨⟨(R Z375 u16 16),(R Z4099 u76 76),(R Z7731 u64 64),(R Z375 u16 16)⟩,⟨Z1356,(R (R (R Z5052 u62 62) u76 76) u126 126),Z1356,Z1356⟩,⟨Z2056,Z5980,Z2056,Z2056⟩,⟨(R (R Z2865 u24 24) u64 64),(R Z6877 u64 64),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨Z575,Z4386,Z575,Z575⟩,⟨(R u29 Z1468 29),(R (R (R Z5206 u62 62) u84 84) u126 126),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u60 Z2261 60),Z6288,(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨(R u63 (R Z3237 u61 61) 63),(R (R Z7151 u64 64) u104 104),(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3566,(R (R Z7438 u16 16) u80 80),(R u1 Z92 1)⟩,⟨Z997,Z4799,Z997,Z997⟩,⟨Z1754,Z5426,Z1754,Z1754⟩,⟨(R u113 Z2514 113),Z6580,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z282,Z3793,Z7527,Z282⟩,⟨(R u88 Z1236 88),(R (R Z4948 u76 76) u84 84),(R u88 Z1236 88),(R u88 Z1236 88)⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z5661 u62 62) u126 126),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u49 Z2693 49),(R (R Z6788 u16 16) u80 80),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R u65 Z446 65),Z4151,Z7757,(R u65 Z446 65)⟩,⟨Z1388,(R Z5083 u84 84),Z1388,Z1388⟩,⟨(R u42 Z2162 42),(R Z6026 u64 64),(R u42 Z2162 42),(R u42 Z2162 42)⟩,⟨(R u113 Z2921 113),(R (R Z6941 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4546 u62 62) u126 126),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1492 93),Z5241,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2314 109),(R (R Z6322 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3333,Z7208,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3620,(R (R Z7455 u16 16) u80 80),(R u65 Z130 65)⟩,⟨(R u93 Z1077 93),Z4840,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1800,Z5464,Z1800,Z1800⟩,⟨(R u49 Z2532 49),Z6642,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z299,Z3859,Z7592,Z299⟩,⟨(R u29 Z1267 29),(R Z4980 u76 76),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z1967,(R (R Z5715 u62 62) u126 126),Z1967,Z1967⟩,⟨Z2764,Z6830,Z2764,Z2764⟩⟩,⟨⟨(R Z510 u106 106),Z4213,(R Z7803 u104 104),(R Z510 u106 106)⟩,⟨Z1409,Z5122,Z1409,Z1409⟩,⟨Z2220,Z6084,Z2220,Z2220⟩,⟨(R u63 (R u60 Z3005 60) 63),Z6961,(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4616 u62 62) u126 126),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1529 93),(R (R Z5275 u62 62) u126 126),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2331 45),Z6352,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3394,(R Z7286 u64 64),Z3394,Z3394⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3422,(R (R Z7296 u16 16) u80 80),(R u1 Z11 1)⟩,⟨(R Z773 u80 80),(R (R Z4688 u62 62) u126 126),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u29 Z1554 29),Z5299,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2357 109),Z6378,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z152,Z3641,(R (R (R Z7462 u16 16) u80 80) u104 104),Z152⟩,⟨Z1102,Z4850,Z1102,Z1102⟩,⟨Z1819,Z5495,Z1819,Z1819⟩,⟨(R u113 Z2553 113),Z6662,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z314,Z3868,(R Z7622 u64 64),Z314⟩,⟨(R u93 Z1292 93),(R Z4987 u76 76),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z1973 u104 104),(R (R Z5741 u62 62) u126 126),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2779,Z6837,Z2779,Z2779⟩⟩,⟨⟨Z516,Z4240,Z7818,Z516⟩,⟨Z1414,Z5129,Z1414,Z1414⟩,⟨Z2229,Z6114,Z2229,Z2229⟩,⟨(R u63 Z3018 63),Z6986,(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3462,(R Z7391 u64 64),(R u65 Z32 65)⟩,⟨Z907,(R Z4747 u76 76),Z907,Z907⟩,⟨Z1606,(R Z5347 u84 84),Z1606,Z1606⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6440,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3691,(R (R (R Z7478 u16 16) u64 64) u80 80),(R (R Z192 u76 76) u84 84)⟩,⟨(R u88 Z1137 88),(R Z4906 u76 76),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1835,Z5554,Z1835,Z1835⟩,⟨(R u113 Z2603 113),Z6721,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z343,(R (R Z4043 u62 62) u126 126),Z7713,Z343⟩,⟨Z1345,(R Z5016 u76 76),Z1345,Z1345⟩,⟨Z2044,(R (R Z5858 u62 62) u126 126),Z2044,Z2044⟩,⟨(R u103 Z2823 103),(R Z6857 u104 104),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R Z559 u76 76),(R (R (R Z4308 u62 62) u84 84) u126 126),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1430,(R (R Z5185 u62 62) u126 126),Z1430,Z1430⟩,⟨(R u60 Z2250 60),Z6216,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R (R u60 Z3073 60) u64 64),(R (R Z7068 u16 16) u80 80),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3512,(R (R (R Z7415 u16 16) u80 80) u104 104),(R u65 Z65 65)⟩,⟨Z960,Z4780,Z960,Z960⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5378 u84 84),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2494 49),Z6544,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z262,Z3759,Z7512,Z262⟩,⟨(R u88 Z1183 88),(R Z4931 u76 76),(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨Z1860,Z5620,Z1860,Z1860⟩,⟨Z2647,Z6770,Z2647,Z2647⟩⟩,⟨⟨(R u88 Z382 88),(R (R (R Z4115 u62 62) u76 76) u126 126),Z7736,(R u88 Z382 88)⟩,⟨Z1362,Z5064,Z1362,Z1362⟩,⟨(R u109 Z2122 109),(R Z6000 u104 104),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2871,(R (R Z6917 u16 16) u80 80),Z2871,Z2871⟩⟩,⟨⟨(R Z586 u16 16),(R (R Z4416 u62 62) u126 126),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u29 Z1474 29),Z5213,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R (R Z2293 u76 76) u124 124),(R (R Z6306 u16 16) u80 80),(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨(R (R Z3314 u126 126) u127 127),(R (R Z7192 u16 16) u80 80),(R (R Z3314 u126 126) u127 127),(R (R Z3314 u126 126) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3591,(R (R (R Z7443 u16 16) u64 64) u80 80),(R u1 Z103 1)⟩,⟨Z1005,Z4816,Z1005,Z1005⟩,⟨(R Z1762 u106 106),Z5438,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2519 113),(R Z6604 u104 104),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z288,Z3813,(R Z7538 u64 64),Z288⟩,⟨(R u88 Z1247 88),(R Z4955 u76 76),(R u88 Z1247 88),(R u88 Z1247 88)⟩,⟨Z1935,Z5675,Z1935,Z1935⟩,⟨(R u113 Z2720 113),Z6795,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u42 Z466 42),Z4168,(R (R Z7775 u64 64) u104 104),(R u42 Z466 42)⟩,⟨Z1393,Z5096,Z1393,Z1393⟩,⟨Z2198,(R (R Z6042 u16 16) u80 80),Z2198,Z2198⟩,⟨Z2946,Z6946,Z2946,Z2946⟩⟩,⟨⟨(R Z695 u16 16),Z4567,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1498 93),Z5249,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2319 109),(R (R Z6332 u16 16) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3352,Z7245,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3433,(R (R Z7301 u16 16) u80 80),(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z4714 u62 62) u126 126),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1564 29),(R Z5317 u84 84),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2382,Z6388,Z2382,Z2382⟩⟩,⟨⟨Z161,Z3647,(R (R (R Z7466 u16 16) u80 80) u104 104),Z161⟩,⟨(R Z1117 u24 24),Z4859,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1823,Z5516,Z1823,Z1823⟩,⟨(R u113 Z2557 113),(R Z6670 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z325 u39 39),Z3882,Z7690,(R Z325 u39 39)⟩,⟨Z1315,(R Z4993 u76 76),Z1315,Z1315⟩,⟨(R u103 Z2016 103),Z5757,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R Z2784 u126 126),Z6841,(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨Z522,(R (R Z4248 u62 62) u126 126),(R Z7832 u64 64),Z522⟩,⟨Z1418,Z5139,Z1418,Z1418⟩,⟨Z2237,Z6146,Z2237,Z2237⟩,⟨(R Z3049 u124 124),Z6995,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3467,(R (R Z7401 u16 16) u80 80),(R u1 Z37 1)⟩,⟨(R Z930 u84 84),Z4753,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R Z5354 u84 84),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6504 u104 104),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨(R u65 Z221 65),Z3712,(R (R (R Z7482 u16 16) u64 64) u80 80),(R u65 Z221 65)⟩,⟨Z1161,(R Z4911 u76 76),Z1161,Z1161⟩,⟨Z1840,Z5577,Z1840,Z1840⟩,⟨(R u113 Z2613 113),Z6725,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z347,(R Z4052 u76 76),Z7718,Z347⟩,⟨Z1349,(R Z5025 u76 76),Z1349,Z1349⟩,⟨Z2048,Z5960,Z2048,Z2048⟩,⟨Z2840,Z6863,Z2840,Z2840⟩⟩,⟨⟨(R Z563 u76 76),Z4332,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨Z1440,(R Z5195 u84 84),Z1440,Z1440⟩,⟨(R u60 (R u42 Z2254 42) 60),(R (R Z6234 u16 16) u80 80),(R u60 (R u42 Z2254 42) 60),(R u60 (R u42 Z2254 42) 60)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R (R Z7074 u16 16) u80 80) u104 104),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3533,(R (R Z7419 u16 16) u80 80),(R u65 Z69 65)⟩,⟨(R Z984 u84 84),(R Z4786 u84 84),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z5388 u62 62) u84 84) u126 126),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2507 113),Z6556,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z267,Z3763,Z7517,Z267⟩,⟨Z1192,(R (R Z4937 u76 76) u84 84),Z1192,Z1192⟩,⟨(R Z1867 u104 104),Z5643,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R Z2675 u124 124),(R (R Z6780 u16 16) u80 80),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z406,Z4124,(R Z7743 u104 104),Z406⟩,⟨Z1370,(R (R Z5071 u62 62) u126 126),Z1370,Z1370⟩,⟨(R u42 Z2150 42),Z6008,(R u42 Z2150 42),(R u42 Z2150 42)⟩,⟨(R u88 Z2879 88),(R (R Z6933 u16 16) u80 80),(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨(R Z591 u16 16),(R (R Z4463 u62 62) u126 126),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u93 Z1484 93),Z5224,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2299 45),(R (R Z6312 u16 16) u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3318,(R (R Z7196 u16 16) u80 80),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3613,(R (R Z7447 u16 16) u80 80),(R u65 Z117 65)⟩,⟨(R Z1014 u24 24),(R (R Z4824 u62 62) u126 126),(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R Z1787 u39 39),Z5449,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u49 Z2524 49),(R Z6620 u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z292,Z3824,(R Z7565 u64 64),Z292⟩,⟨(R u88 Z1251 88),(R (R (R Z4964 u62 62) u76 76) u126 126),(R u88 Z1251 88),(R u88 Z1251 88)⟩,⟨Z1943,(R (R Z5696 u62 62) u126 126),Z1943,Z1943⟩,⟨Z2738,Z6807,Z2738,Z2738⟩⟩,⟨⟨(R u42 Z475 42),(R (R Z4184 u62 62) u126 126),Z7784,(R u42 Z475 42)⟩,⟨Z1400,Z5109,Z1400,Z1400⟩,⟨Z2210,Z6062,Z2210,Z2210⟩,⟨(R (R (R Z2995 u106 106) u124 124) u126 126),Z6952,(R (R (R Z2995 u106 106) u124 124) u126 126),(R (R (R Z2995 u106 106) u124 124) u126 126)⟩⟩,⟨⟨(R Z720 u80 80),(R (R Z4583 u62 62) u126 126),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1502 29),Z5259,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2323 109),(R (R Z6340 u16 16) u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3375,(R Z7265 u104 104),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3439,(R (R (R Z7306 u16 16) u64 64) u80 80),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4734 u76 76),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u63 (R u29 Z1568 29) 63),(R (R (R Z5325 u62 62) u84 84) u126 126),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u63 (R u45 Z2394 45) 63),Z6408,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩⟩,⟨⟨Z166,Z3654,(R (R Z7470 u16 16) u80 80),Z166⟩,⟨(R u88 Z1122 88),Z4871,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1827,(R (R Z5530 u62 62) u126 126),Z1827,Z1827⟩,⟨(R u49 Z2579 49),Z6690,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z331,Z3886,(R Z7697 u104 104),Z331⟩,⟨Z1327,(R (R (R Z5000 u62 62) u76 76) u126 126),Z1327,Z1327⟩,⟨(R (R u103 Z2025 103) u104 104),Z5779,(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨(R u63 Z2789 63),Z6846,(R u63 Z2789 63),(R u63 Z2789 63)⟩⟩,⟨⟨Z538,(R Z4266 u84 84),(R Z7841 u64 64),Z538⟩,⟨(R u60 Z1422 60),(R (R Z5146 u62 62) u126 126),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨Z2241,(R (R Z6174 u16 16) u80 80),Z2241,Z2241⟩,⟨(R u60 Z3056 60),(R Z7010 u104 104),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3495,(R (R Z7405 u16 16) u80 80),(R u1 Z41 1)⟩,⟨Z934,Z4763,Z934,Z934⟩,⟨(R u88 Z1641 88),(R Z5364 u84 84),(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨Z2467,Z6516,Z2467,Z2467⟩⟩,⟨⟨(R u65 Z233 65),Z3719,(R (R (R Z7487 u16 16) u64 64) u80 80),(R u65 Z233 65)⟩,⟨(R Z1171 u24 24),(R (R (R Z4919 u62 62) u76 76) u126 126),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1846,Z5593,Z1846,Z1846⟩,⟨(R u113 Z2617 113),(R (R Z6749 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z360,(R Z4084 u76 76),(R Z7722 u64 64),Z360⟩,⟨Z1353,(R (R (R Z5045 u62 62) u76 76) u126 126),Z1353,Z1353⟩,⟨(R Z2052 u39 39),Z5974,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨Z2852,Z6871,Z2852,Z2852⟩⟩,⟨⟨Z569,(R (R Z4363 u62 62) u126 126),Z569,Z569⟩,⟨(R (R (R Z1463 u76 76) u84 84) u124 124),(R Z5202 u84 84),(R (R (R Z1463 u76 76) u84 84) u124 124),(R (R (R Z1463 u76 76) u84 84) u124 124)⟩,⟨(R u60 (R u42 Z2258 42) 60),Z6250,(R u60 (R u42 Z2258 42) 60),(R u60 (R u42 Z2258 42) 60)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R Z7080 u16 16) u80 80),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3559,(R (R Z7435 u16 16) u80 80),(R u1 Z89 1)⟩,⟨Z991,(R Z4793 u84 84),Z991,Z991⟩,⟨Z1735,(R (R (R Z5413 u62 62) u84 84) u126 126),Z1735,Z1735⟩,⟨(R u113 Z2511 113),(R Z6568 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z276,Z3771,Z7522,Z276⟩,⟨(R u88 Z1230 88),(R (R Z4942 u76 76) u84 84),(R u88 Z1230 88),(R u88 Z1230 88)⟩,⟨(R Z1894 u39 39),Z5654,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R (R Z2679 u84 84) u124 124),(R (R (R Z6785 u16 16) u80 80) u104 104),(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩⟩,⟨⟨(R u65 Z434 65),Z4142,Z7749,(R u65 Z434 65)⟩,⟨Z1381,(R Z5078 u84 84),Z1381,Z1381⟩,⟨(R u42 Z2158 42),Z6020,(R u42 Z2158 42),(R u42 Z2158 42)⟩,⟨Z2893,(R (R (R Z6938 u16 16) u80 80) u104 104),Z2893,Z2893⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4518,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1488 93),(R (R Z5233 u62 62) u126 126),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2306 45),(R (R (R Z6318 u16 16) u80 80) u104 104),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3325,(R (R Z7200 u16 16) u80 80),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3617,(R (R (R Z7452 u16 16) u64 64) u80 80),(R u65 Z127 65)⟩,⟨(R u29 Z1050 29),(R (R Z4836 u62 62) u126 126),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R u103 Z1797 103),Z5459,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u49 Z2529 49),Z6632,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z296,Z3832,Z7583,Z296⟩,⟨(R u29 Z1255 29),(R Z4974 u76 76),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1949,Z5708,Z1949,Z1949⟩,⟨(R Z2755 u62 62),Z6813,(R Z2755 u62 62),(R Z2755 u62 62)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4200,(R Z7800 u104 104),(R (R Z507 u76 76) u106 106)⟩,⟨Z1406,Z5117,Z1406,Z1406⟩,⟨Z2215,(R Z6072 u104 104),Z2215,Z2215⟩,⟨Z2999,Z6956,Z2999,Z2999⟩⟩,⟨⟨(R Z745 u16 16),Z4608,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1508 29),(R (R Z5266 u62 62) u126 126),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2328 109),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3385,Z7278,Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3455,(R Z7372 u104 104),(R u65 Z28 65)⟩,⟨Z894,(R Z4739 u76 76),Z894,Z894⟩,⟨(R u93 Z1582 93),(R Z5340 u84 84),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6428,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z3672,(R (R Z7474 u16 16) u80 80),(R (R Z188 u76 76) u84 84)⟩,⟨(R u88 Z1133 88),(R (R Z4892 u62 62) u126 126),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1831,(R (R Z5540 u62 62) u126 126),Z1831,Z1831⟩,⟨(R u49 Z2589 49),(R Z6706 u64 64),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u103 Z336 103),Z4016,(R Z7709 u104 104),(R u103 Z336 103)⟩,⟨Z1336,(R Z5008 u76 76),Z1336,Z1336⟩,⟨(R u103 Z2029 103),(R (R Z5805 u62 62) u126 126),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u63 Z2805 63),Z6850,(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨Z555,(R Z4278 u84 84),Z555,Z555⟩,⟨(R u60 Z1426 60),(R (R Z5163 u62 62) u126 126),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u60 (R u42 Z2245 42) 60),(R Z6204 u104 104),(R u60 (R u42 Z2245 42) 60),(R u60 (R u42 Z2245 42) 60)⟩,⟨(R u60 Z3066 60),Z7017,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3505,(R (R Z7409 u16 16) u80 80),(R u1 Z45 1)⟩,⟨Z943,Z4770,Z943,Z943⟩,⟨(R u88 Z1650 88),(R (R (R Z5371 u62 62) u84 84) u126 126),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R (R Z2485 u80 80) u104 104),Z6536,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩⟩,⟨⟨Z250,Z3737,Z7492,Z250⟩,⟨(R u88 Z1177 88),(R Z4924 u76 76),(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z1853,Z5603,Z1853,Z1853⟩,⟨(R u60 Z2639 60),Z6758,(R u60 Z2639 60),(R u60 Z2639 60)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R Z4100 u76 76),(R Z7732 u64 64),(R (R Z377 u16 16) u24 24)⟩,⟨Z1357,(R Z5057 u84 84),Z1357,Z1357⟩,⟨Z2083,Z5986,Z2083,Z2083⟩,⟨(R (R Z2866 u24 24) u64 64),(R Z6882 u64 64),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨Z579,Z4398,Z579,Z579⟩,⟨(R u29 Z1469 29),Z5208,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2273,(R (R Z6294 u16 16) u80 80),Z2273,Z2273⟩,⟨Z3310,(R (R Z7173 u16 16) u80 80),Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3572,(R (R Z7439 u16 16) u80 80),(R u1 Z99 1)⟩,⟨Z998,Z4800,Z998,Z998⟩,⟨Z1757,(R (R Z5429 u62 62) u126 126),Z1757,Z1757⟩,⟨(R u113 Z2515 113),Z6584,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z284,Z3794,Z7532,Z284⟩,⟨(R u88 Z1237 88),(R (R (R (R Z4950 u62 62) u76 76) u84 84) u126 126),(R u88 Z1237 88),(R u88 Z1237 88)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5663,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u49 Z2694 49),(R (R Z6790 u16 16) u80 80),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u65 Z447 65),Z4152,(R Z7758 u64 64),(R u65 Z447 65)⟩,⟨Z1389,(R Z5084 u84 84),Z1389,Z1389⟩,⟨Z2189,(R Z6028 u64 64),Z2189,Z2189⟩,⟨(R u113 Z2927 113),(R (R Z6942 u16 16) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z671,(R (R Z4547 u62 62) u126 126),Z671,Z671⟩,⟨(R u93 Z1493 93),Z5242,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2315 109),(R (R Z6324 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3335,Z7209,Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z139,Z3632,(R (R Z7457 u16 16) u80 80),Z139⟩,⟨(R u93 Z1082 93),Z4844,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u103 Z1808 103),Z5468,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2549 113),Z6644,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z300,Z3860,(R Z7607 u104 104),Z300⟩,⟨Z1278,(R Z4981 u76 76),Z1278,Z1278⟩,⟨Z1968,Z5719,Z1968,Z1968⟩,⟨Z2770,(R Z6831 u104 104),Z2770,Z2770⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z4215,(R Z7805 u104 104),(R (R Z511 u76 76) u106 106)⟩,⟨Z1410,Z5123,Z1410,Z1410⟩,⟨Z2222,Z6092,Z2222,Z2222⟩,⟨(R u63 (R u60 Z3006 60) 63),(R Z6963 u104 104),(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨Z750,Z4680,Z750,Z750⟩,⟨(R u93 Z1531 93),Z5279,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2333 45),Z6358,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3395,(R Z7291 u64 64),Z3395,Z3395⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3424,(R (R Z7298 u16 16) u80 80),(R u1 Z12 1)⟩,⟨(R Z774 u80 80),(R (R Z4702 u62 62) u126 126),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u29 Z1555 29),(R (R Z5301 u62 62) u126 126),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2359 109),Z6380,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z158,Z3642,(R (R (R Z7463 u16 16) u80 80) u104 104),Z158⟩,⟨Z1113,Z4853,Z1113,Z1113⟩,⟨Z1820,(R (R Z5497 u62 62) u126 126),Z1820,Z1820⟩,⟨(R u113 Z2554 113),Z6664,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z317,Z3875,(R Z7626 u64 64),Z317⟩,⟨(R u93 Z1293 93),(R (R (R Z4989 u62 62) u76 76) u126 126),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z1974 u104 104),(R (R Z5745 u62 62) u126 126),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R Z2781 u126 126),(R Z6838 u64 64),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨Z517,(R (R Z4245 u62 62) u126 126),Z7821,Z517⟩,⟨Z1415,Z5132,Z1415,Z1415⟩,⟨Z2230,Z6120,Z2230,Z2230⟩,⟨(R (R Z3046 u124 124) u127 127),Z6989,(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3463,(R Z7397 u64 64),(R u65 Z34 65)⟩,⟨Z908,(R (R (R Z4749 u62 62) u76 76) u126 126),Z908,Z908⟩,⟨(R (R Z1627 u16 16) u24 24),(R (R (R Z5350 u62 62) u84 84) u126 126),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨Z2435,Z6444,Z2435,Z2435⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z3707,(R (R Z7479 u16 16) u80 80),(R (R Z193 u76 76) u84 84)⟩,⟨Z1140,(R Z4907 u76 76),Z1140,Z1140⟩,⟨Z1836,Z5555,Z1836,Z1836⟩,⟨(R u113 Z2604 113),Z6722,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u103 Z344 103),(R (R Z4044 u62 62) u126 126),Z7714,(R u103 Z344 103)⟩,⟨Z1346,(R Z5017 u76 76),Z1346,Z1346⟩,⟨Z2045,(R (R Z5864 u62 62) u126 126),Z2045,Z2045⟩,⟨(R u103 Z2829 103),(R Z6858 u104 104),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R Z560 u76 76),Z4314,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u60 Z1431 60),(R (R Z5188 u62 62) u126 126),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨Z2251,Z6224,Z2251,Z2251⟩,⟨(R (R u60 Z3075 60) u64 64),(R (R Z7069 u16 16) u80 80),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3527,(R (R Z7416 u16 16) u80 80),(R u65 Z66 65)⟩,⟨Z962,(R (R Z4782 u62 62) u126 126),Z962,Z962⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z5380 u62 62) u84 84) u126 126),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2497 49),Z6546,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z263,Z3760,Z7513,Z263⟩,⟨(R u88 Z1184 88),(R Z4932 u76 76),(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z1864,(R (R Z5623 u62 62) u126 126),Z1864,Z1864⟩,⟨(R u60 Z2648 60),(R Z6771 u104 104),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R u88 Z385 88),(R (R (R Z4116 u62 62) u76 76) u126 126),(R Z7740 u64 64),(R u88 Z385 88)⟩,⟨Z1365,Z5067,Z1365,Z1365⟩,⟨(R u109 Z2128 109),Z6002,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u88 Z2873 88),Z6918,(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨(R Z587 u16 16),Z4431,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u29 Z1475 29),Z5217,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R (R (R Z2294 u76 76) u106 106) u124 124),(R (R Z6308 u16 16) u80 80),(R (R (R Z2294 u76 76) u106 106) u124 124),(R (R (R Z2294 u76 76) u106 106) u124 124)⟩,⟨(R (R Z3315 u124 124) u127 127),(R (R Z7193 u16 16) u80 80),(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3593,(R (R Z7444 u16 16) u80 80),(R u1 Z104 1)⟩,⟨Z1009,Z4817,Z1009,Z1009⟩,⟨(R Z1763 u106 106),(R (R Z5441 u62 62) u126 126),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2521 113),(R Z6606 u104 104),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z289,Z3816,Z7546,Z289⟩,⟨(R u88 (R Z1248 u84 84) 88),(R Z4957 u76 76),(R u88 (R Z1248 u84 84) 88),(R u88 (R Z1248 u84 84) 88)⟩,⟨Z1936,Z5676,Z1936,Z1936⟩,⟨(R u113 Z2726 113),Z6799,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z471,Z4171,Z7776,Z471⟩,⟨Z1394,Z5097,Z1394,Z1394⟩,⟨Z2199,(R (R Z6044 u16 16) u80 80),Z2199,Z2199⟩,⟨(R u60 (R u42 Z2962 42) 60),Z6948,(R u60 (R u42 Z2962 42) 60),(R u60 (R u42 Z2962 42) 60)⟩⟩,⟨⟨Z714,Z4568,Z714,Z714⟩,⟨(R u93 Z1499 93),Z5252,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2320 109),(R (R Z6334 u16 16) u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3357,Z7250,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3434,(R (R Z7302 u16 16) u80 80),(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z4715 u62 62) u126 126),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1565 29),(R Z5318 u84 84),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2383 45),Z6392,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z163,Z3649,(R (R (R (R Z7467 u16 16) u64 64) u80 80) u104 104),Z163⟩,⟨(R Z1118 u24 24),Z4863,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1824,(R (R Z5519 u62 62) u126 126),Z1824,Z1824⟩,⟨(R u113 Z2558 113),(R Z6672 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z328,Z3883,Z7691,Z328⟩,⟨Z1321,(R Z4996 u76 76),Z1321,Z1321⟩,⟨(R u103 Z2021 103),(R (R Z5759 u62 62) u126 126),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R Z2785 u126 126),Z6842,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z531,(R Z4254 u84 84),(R Z7836 u64 64),Z531⟩,⟨Z1419,Z5142,Z1419,Z1419⟩,⟨Z2238,Z6148,Z2238,Z2238⟩,⟨(R (R Z3050 u124 124) u127 127),(R Z7000 u64 64),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3488,(R (R Z7402 u16 16) u80 80),(R u1 Z38 1)⟩,⟨(R Z931 u84 84),Z4754,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R Z5357 u84 84),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6508,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨(R u65 Z226 65),Z3713,(R (R Z7484 u16 16) u80 80),(R u65 Z226 65)⟩,⟨Z1167,(R Z4912 u76 76),Z1167,Z1167⟩,⟨Z1842,(R (R Z5579 u62 62) u126 126),Z1842,Z1842⟩,⟨(R u113 Z2614 113),Z6726,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z353,(R Z4056 u76 76),Z7719,Z353⟩,⟨Z1350,(R (R (R Z5027 u62 62) u76 76) u126 126),Z1350,Z1350⟩,⟨Z2049,Z5968,Z2049,Z2049⟩,⟨Z2841,Z6864,Z2841,Z2841⟩⟩,⟨⟨Z564,Z4334,Z564,Z564⟩,⟨(R (R Z1460 u76 76) u84 84),(R Z5197 u84 84),(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨(R u42 Z2255 42),(R (R Z6236 u16 16) u80 80),(R u42 Z2255 42),(R u42 Z2255 42)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7075 u16 16) u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3536,(R (R Z7421 u16 16) u80 80),(R u65 Z70 65)⟩,⟨(R Z985 u84 84),(R Z4788 u84 84),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z5406 u62 62) u84 84) u126 126),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2508 113),Z6558,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z269,Z3764,Z7519,Z269⟩,⟨Z1193,(R (R Z4939 u76 76) u84 84),Z1193,Z1193⟩,⟨(R Z1869 u104 104),(R (R Z5645 u62 62) u126 126),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R (R Z2676 u84 84) u124 124),(R (R Z6782 u16 16) u80 80),(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4126 u84 84),(R Z7746 u104 104),(R u1 Z408 1)⟩,⟨Z1375,(R Z5073 u84 84),Z1375,Z1375⟩,⟨(R u42 Z2151 42),Z6012,(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u88 Z2881 88),(R (R Z6935 u16 16) u80 80),(R u88 Z2881 88),(R u88 Z2881 88)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4506 u62 62) u126 126),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1485 93),Z5225,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2302 45),(R (R Z6313 u16 16) u80 80),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3319,(R (R Z7197 u16 16) u80 80),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3614,(R (R Z7448 u16 16) u80 80),(R u65 Z118 65)⟩,⟨(R Z1015 u24 24),Z4828,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨(R Z1788 u39 39),(R (R Z5452 u62 62) u126 126),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2525 49),(R Z6624 u104 104),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z293,Z3826,(R Z7566 u64 64),Z293⟩,⟨(R u88 (R Z1252 u84 84) 88),(R Z4968 u76 76),(R u88 (R Z1252 u84 84) 88),(R u88 (R Z1252 u84 84) 88)⟩,⟨Z1945,Z5698,Z1945,Z1945⟩,⟨Z2746,Z6809,Z2746,Z2746⟩⟩,⟨⟨(R u42 Z478 42),(R Z4190 u84 84),(R Z7786 u64 64),(R u42 Z478 42)⟩,⟨Z1401,Z5110,Z1401,Z1401⟩,⟨Z2211,Z6064,Z2211,Z2211⟩,⟨(R (R Z2996 u106 106) u124 124),Z6953,(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨(R Z721 u80 80),(R (R Z4584 u62 62) u126 126),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1503 29),Z5262,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2324 109),(R (R Z6341 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3378,(R Z7266 u104 104),Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3451,Z7323,(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4735 u76 76) u84 84),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u63 (R u29 Z1569 29) 63),(R Z5329 u84 84),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u45 Z2395 45),Z6412,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z167,Z3656,(R (R Z7471 u16 16) u80 80),Z167⟩,⟨(R u88 Z1124 88),Z4872,(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1828,Z5533,Z1828,Z1828⟩,⟨(R u49 Z2586 49),Z6692,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u103 Z333 103),(R Z3976 u76 76),(R Z7704 u64 64),(R u103 Z333 103)⟩,⟨Z1330,(R Z5003 u76 76),Z1330,Z1330⟩,⟨(R (R u103 Z2026 103) u104 104),(R (R Z5781 u62 62) u126 126),(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨(R u63 Z2792 63),(R Z6847 u64 64),(R u63 Z2792 63),(R u63 Z2792 63)⟩⟩,⟨⟨Z550,(R Z4270 u84 84),(R Z7842 u64 64),Z550⟩,⟨(R u60 Z1423 60),(R (R Z5155 u62 62) u126 126),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2242,(R (R Z6176 u16 16) u80 80),Z2242,Z2242⟩,⟨(R u60 Z3060 60),(R Z7011 u104 104),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3496,(R (R Z7406 u16 16) u80 80),(R u1 Z42 1)⟩,⟨Z936,(R (R Z4766 u62 62) u126 126),Z936,Z936⟩,⟨(R u88 Z1643 88),(R Z5367 u84 84),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨Z2473,Z6518,Z2473,Z2473⟩⟩,⟨⟨(R u65 Z239 65),Z3722,(R (R (R Z7488 u16 16) u64 64) u80 80),(R u65 Z239 65)⟩,⟨(R Z1172 u24 24),(R (R Z4921 u76 76) u84 84),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1847,(R (R Z5596 u62 62) u126 126),Z1847,Z1847⟩,⟨Z2628,Z6753,Z2628,Z2628⟩⟩,⟨⟨Z366,(R Z4086 u76 76),(R Z7726 u64 64),Z366⟩,⟨Z1354,(R Z5047 u76 76),Z1354,Z1354⟩,⟨(R Z2053 u39 39),Z5976,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R (R Z2862 u24 24) u64 64),Z6872,(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨Z573,(R (R Z4364 u62 62) u126 126),Z573,Z573⟩,⟨(R (R (R Z1464 u76 76) u84 84) u124 124),(R Z5203 u84 84),(R (R (R Z1464 u76 76) u84 84) u124 124),(R (R (R Z1464 u76 76) u84 84) u124 124)⟩,⟨(R u60 Z2259 60),Z6270,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R (R Z7081 u16 16) u64 64) u80 80),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3560,(R (R (R Z7436 u16 16) u80 80) u104 104),(R u1 Z90 1)⟩,⟨Z992,(R Z4794 u84 84),Z992,Z992⟩,⟨Z1750,Z5421,Z1750,Z1750⟩,⟨(R u113 Z2512 113),(R Z6572 u104 104),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z277,Z3773,Z7524,Z277⟩,⟨(R u88 Z1231 88),(R (R Z4946 u76 76) u84 84),(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5657,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R (R Z2680 u84 84) u124 124),(R (R Z6786 u16 16) u80 80),(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩⟩,⟨⟨(R u65 Z440 65),Z4143,(R Z7753 u64 64),(R u65 Z440 65)⟩,⟨Z1382,(R Z5079 u84 84),Z1382,Z1382⟩,⟨(R u42 Z2159 42),Z6022,(R u42 Z2159 42),(R u42 Z2159 42)⟩,⟨(R u49 Z2895 49),(R (R Z6939 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4535,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1489 93),Z5236,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R (R u45 Z2312 45) u61 61),(R (R (R Z6320 u16 16) u80 80) u104 104),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3327,(R (R (R Z7201 u16 16) u64 64) u80 80),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3618,(R (R (R Z7453 u16 16) u80 80) u104 104),(R u65 Z128 65)⟩,⟨(R u93 Z1070 93),Z4838,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u103 Z1798 103),Z5460,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u49 Z2530 49),Z6636,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z297,Z3854,(R Z7587 u64 64),Z297⟩,⟨(R u29 Z1260 29),(R (R (R Z4977 u62 62) u76 76) u126 126),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z1956,Z5711,Z1956,Z1956⟩,⟨Z2757,(R Z6817 u64 64),Z2757,Z2757⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z4206,(R Z7801 u104 104),(R (R Z508 u76 76) u106 106)⟩,⟨Z1407,Z5118,Z1407,Z1407⟩,⟨Z2217,Z6078,Z2217,Z2217⟩,⟨(R u63 (R u60 Z3000 60) 63),Z6957,(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4614 u62 62) u126 126),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1527 93),Z5271,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2329,(R (R (R Z6348 u16 16) u64 64) u80 80),Z2329,Z2329⟩,⟨Z3392,Z7280,Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3456,(R (R Z7376 u64 64) u104 104),(R u65 Z29 65)⟩,⟨Z895,(R Z4740 u76 76),Z895,Z895⟩,⟨(R u93 Z1590 93),(R Z5341 u84 84),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2412 109),Z6432,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R Z189 u76 76),Z3675,(R (R Z7475 u16 16) u80 80),(R Z189 u76 76)⟩,⟨(R u88 Z1134 88),(R (R Z4896 u62 62) u126 126),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1832,Z5542,Z1832,Z1832⟩,⟨(R u49 Z2590 49),(R Z6708 u64 64),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z340,Z4028,(R Z7710 u104 104),Z340⟩,⟨Z1341,(R (R (R Z5010 u62 62) u76 76) u126 126),Z1341,Z1341⟩,⟨Z2041,(R (R Z5809 u62 62) u126 126),Z2041,Z2041⟩,⟨(R Z2810 u39 39),Z6851,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z556,(R Z4280 u84 84),Z556,Z556⟩,⟨Z1427,Z5179,Z1427,Z1427⟩,⟨(R u42 Z2246 42),Z6206,(R u42 Z2246 42),(R u42 Z2246 42)⟩,⟨(R u60 Z3067 60),Z7022,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3506,(R (R (R Z7410 u16 16) u64 64) u80 80),(R u65 Z62 65)⟩,⟨Z957,Z4771,Z957,Z957⟩,⟨(R Z1655 u80 80),(R Z5373 u84 84),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R (R Z2486 u80 80) u104 104),(R Z6538 u104 104),(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩⟩,⟨⟨Z256,Z3741,Z7494,Z256⟩,⟨(R u88 Z1179 88),(R Z4926 u76 76),(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z1854,(R (R Z5606 u62 62) u126 126),Z1854,Z1854⟩,⟨(R u60 Z2642 60),Z6761,(R u60 Z2642 60),(R u60 Z2642 60)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R Z4108 u76 76),(R Z7733 u104 104),(R (R Z378 u16 16) u24 24)⟩,⟨Z1358,Z5058,Z1358,Z1358⟩,⟨(R u45 (R u42 Z2084 42) 45),Z5988,(R u45 (R u42 Z2084 42) 45),(R u45 (R u42 Z2084 42) 45)⟩,⟨Z2867,(R (R Z6886 u16 16) u80 80),Z2867,Z2867⟩⟩,⟨⟨Z580,Z4402,Z580,Z580⟩,⟨(R u29 Z1470 29),Z5209,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R (R Z2289 u106 106) u124 124),(R (R Z6296 u16 16) u80 80),(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨(R (R (R Z3311 u124 124) u126 126) u127 127),(R Z7180 u104 104),(R (R (R Z3311 u124 124) u126 126) u127 127),(R (R (R Z3311 u124 124) u126 126) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3574,(R (R Z7440 u16 16) u80 80),(R u1 Z100 1)⟩,⟨Z999,Z4801,Z999,Z999⟩,⟨(R Z1759 u106 106),Z5433,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2516 113),Z6588,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z285,Z3799,Z7533,Z285⟩,⟨(R u88 Z1241 88),(R Z4952 u76 76),(R u88 Z1241 88),(R u88 Z1241 88)⟩,⟨Z1924,Z5666,Z1924,Z1924⟩,⟨(R u113 Z2708 113),(R (R Z6791 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z455,Z4154,(R Z7769 u104 104),Z455⟩,⟨Z1390,(R (R (R Z5086 u62 62) u84 84) u126 126),Z1390,Z1390⟩,⟨Z2191,Z6032,Z2191,Z2191⟩,⟨(R u113 Z2928 113),(R (R Z6943 u16 16) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z692 u16 16),(R (R Z4548 u62 62) u126 126),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1494 93),Z5243,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2316 109),(R (R Z6326 u16 16) u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3337,Z7238,Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z141,Z3633,(R (R Z7459 u16 16) u80 80),Z141⟩,⟨(R u93 Z1083 93),Z4845,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u103 Z1809 103),(R (R Z5471 u62 62) u126 126),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2550 113),Z6648,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z302,Z3861,(R (R Z7611 u64 64) u104 104),Z302⟩,⟨(R u93 Z1281 93),(R Z4982 u76 76),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1969,(R (R Z5723 u62 62) u126 126),Z1969,Z1969⟩,⟨Z2772,Z6832,Z2772,Z2772⟩⟩,⟨⟨Z512,Z4216,(R Z7806 u104 104),Z512⟩,⟨Z1411,(R (R Z5125 u62 62) u126 126),Z1411,Z1411⟩,⟨Z2223,Z6096,Z2223,Z2223⟩,⟨(R u60 Z3009 60),Z6966,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z767,(R (R Z4685 u62 62) u126 126),Z767,Z767⟩,⟨(R u93 Z1532 93),Z5280,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 (R u42 Z2334 42) 45),Z6360,(R u45 (R u42 Z2334 42) 45),(R u45 (R u42 Z2334 42) 45)⟩,⟨Z3397,(R Z7292 u64 64),Z3397,Z3397⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35846 ok35846)
